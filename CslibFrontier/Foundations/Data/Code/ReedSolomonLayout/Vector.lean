/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomonLayout.Basic
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
import Batteries.Data.Vector.Lemmas

/-!
# Executable systematic words in a prescribed order of roots of unity

These are original applications of direct recovery and mixed correction.
Use the first positions for known zeros followed by message symbols. Solve the remaining
checks by marking every parity position. To decode, pad the received word, mark the
punctures, correct a full word and check the candidate by encoding its message again.
-/

public section

namespace Cslib.Code.ReedSolomonLayout

open Finset BerlekampMasseyBCHForney

variable {N k n : ℕ} (p : ReedSolomonLayout N k n) {F : Type*} [Field F]

private def info : ReedSolomonLayout N k k := ⟨p.parity, p.fits, le_rfl, Nat.le_add_right _ _⟩

/-- Solve for every parity position and transmit only the selected part. -/
def encodeVectorAt (x : Fin N → F) (m : Fin k → F) : Vector F n :=
  let parity := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  Vector.ofFn (p.project (recoverOn x x parity (p.info.pad m)))

variable {x : Fin N → F}

/-- The transmitted message survives independently of the choice of evaluation points. -/
theorem encodeVectorAt_systematic (x : Fin N → F) (m : Fin k → F) :
    (p.encodeVectorAt x m).get ∘ Fin.castLE p.data_le = m := by
  rw [encodeVectorAt, funext (Vector.get_ofFn _)]
  funext i
  have hi : p.zeros + i.val < N - p.parity := by
    have := p.fits
    unfold zeros
    omega
  simp only [Function.comp_apply, project, recoverOn, mem_compl, mem_filter, mem_univ,
    Fin.val_castLE, Fin.val_natAdd, hi, and_self, not_true_eq_false, ↓reduceIte]
  exact congrFun (p.info.project_pad m) i

variable (hi : Function.Injective x) (hx : ∀ i, x i ^ N = 1)

include hx in
private theorem point_ne_zero (i : Fin N) : x i ≠ 0 :=
  ne_zero_pow (Nat.zero_lt_of_lt i.isLt).ne' ((hx i).trans_ne one_ne_zero)

include hi hx

/-- Any evaluation word with the prescribed zero prefix and message yields exactly
the transmitted vector computed by direct parity recovery. -/
theorem encodeVectorAt_eq (m : Fin k → F) {c : Fin N → F}
    (hc : c ∈ reedSolomon x (N - p.parity))
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) (hs : p.project c ∘ Fin.castLE p.data_le = m) :
    (p.encodeVectorAt x m).get = p.project c := by
  let U := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  have size : U.card = p.parity := by
    have := p.fits
    rw [card_compl, Fintype.card_fin, Fin.card_filter_val_lt]
    omega
  have eq := mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hx _ |>.mp hc
  rw [encodeVectorAt, funext (Vector.get_ofFn _)]
  apply congrArg p.project
  apply recoverOn_eq (U := U) (fun i _ => point_ne_zero hx i) hi.injOn
  · intro j hj
    simpa only [Pi.mul_apply, pow_add, pow_one, mul_assoc] using eq j (hj.trans_eq size)
  · intro i h
    rw [mem_compl, mem_filter]
    rintro ⟨_, hlt⟩
    apply h
    change p.info.project c = m at hs
    rw [← hs, pad_eq_extend, p.info.restore_project hz]
    have hn : i.val < p.info.zeros + k := by
      change i.val < N - (k + p.parity) + k
      have := p.fits
      omega
    exact extend_emb (Fin.castLEEmb p.info.length_le) _ ⟨i.val, hn⟩

variable [DecidableEq F]

omit hi hx in
/-- Correct the restored word and retain the transmitted interval. -/
def candidateVectorAt (x : Fin N → F) (E : Finset (Fin n)) (w : Fin n → F) : Vector F n :=
  let padded := Vector.ofFn (p.pad w)
  let result := mixedCandidate x 1 p.parity (p.erasures E) padded.get
  Vector.ofFn (p.project result.get)

/-- Recover the transmitted word throughout the mixed radius. -/
theorem candidateVectorAt_eq (m : Fin k → F) {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w (p.encodeVectorAt x m).get).card + E.card ≤ n - k) :
    (p.candidateVectorAt x E w).get = (p.encodeVectorAt x m).get := by
  let I := univ.filter fun i : Fin N => i.val < N - p.parity
  let q := Lagrange.interpolate I x (p.info.pad m)
  let c := fun i => q.eval (x i)
  have hc : c ∈ reedSolomon x (N - p.parity) := by
    apply eval_mem_reedSolomon
    have hI : I.card = N - p.parity := by rw [Fin.card_filter_val_lt]; omega
    rw [← hI]
    exact Lagrange.degree_interpolate_lt (p.info.pad m) hi.injOn
  have h (i : Fin N) (h : i.val < N - p.parity) : c i = p.info.pad m i :=
    Lagrange.eval_interpolate_at_node (p.info.pad m) hi.injOn
      (show i ∈ I from mem_filter.mpr ⟨mem_univ _, h⟩)
  have hz (i : Fin N) (h' : i.val < p.zeros) : c i = 0 := by
    rw [h i (by unfold zeros at h'; omega), pad_apply, dite_eq_right (fun a => h'.not_ge a.1)]
  have hs : p.info.project c = m := by
    rw [← p.info.project_pad m]
    apply funext
    intro i
    apply h
    have := p.fits
    change p.zeros + i.val < N - p.parity
    unfold zeros
    omega
  rw [p.encodeVectorAt_eq hi hx m hc hz hs] at budget ⊢
  have eq := mixedCandidate_eq (point_ne_zero hx) hi
    ((mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hx _).mp hc)
    ((p.budget_pad_iff E w hz).mpr budget)
  dsimp only [candidateVectorAt]
  rw [funext (Vector.get_ofFn _), funext (Vector.get_ofFn _), eq, funext (Vector.get_ofFn _)]

/-- Return the systematic message only when its re-encoding is inside the
transmitted mixed radius. Erased received symbols are ignored in this test. -/
def decodeVectorAt (x : Fin N → F) (E : Finset (Fin n)) (w : Fin n → F) : Option (Fin k → F) :=
  let corrected := p.candidateVectorAt x E w
  let m := corrected.get ∘ Fin.castLE p.data_le
  let c := p.encodeVectorAt x m
  if 2 * (disagreementsOutside E w c.get).card + E.card ≤ n - k then some m else none

/-- Exact acceptance for every received word, including rejection when no
message fits the errors-and-erasures budget. -/
theorem decodeVectorAt_eq_some_iff (E : Finset (Fin n)) (w : Fin n → F) (m : Fin k → F) :
    p.decodeVectorAt x E w = some m ↔
      2 * (disagreementsOutside E w (p.encodeVectorAt x m).get).card + E.card ≤ n - k := by
  dsimp only [decodeVectorAt]
  constructor
  · intro h
    split at h
    · exact Option.some.inj h ▸ ‹_ ≤ n - k›
    · contradiction
  · intro h
    rw [p.candidateVectorAt_eq hi hx m h, p.encodeVectorAt_systematic x, ite_eq_left h]

end Cslib.Code.ReedSolomonLayout
