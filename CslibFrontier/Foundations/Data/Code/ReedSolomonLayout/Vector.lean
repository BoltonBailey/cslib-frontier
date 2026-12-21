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
# Executable systematic words with consecutive power checks

These are original applications of direct recovery and mixed correction. Distinct
nonzero locators suffice for the consecutive checks. When all locators are `N`th roots
of unity, the encoder also agrees with the evaluation Reed–Solomon code.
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

private theorem card_parityPositions :
    ((univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ : Finset (Fin N)).card = p.parity := by
  have := p.fits
  rw [card_compl, Fintype.card_fin, Fin.card_filter_val_lt]
  omega

/-- A full word with the prescribed prefix, message and consecutive power checks
determines the transmitted vector. Only the parity positions need distinct nonzero
locators. The locators need not be roots of unity. -/
theorem encodeVectorAt_eq_of_syndromes
    (hinj : Set.InjOn x {i | N - p.parity ≤ i.val})
    (hne : ∀ i, N - p.parity ≤ i.val → x i ≠ 0) (m : Fin k → F) {c : Fin N → F}
    (hc : ∀ j < p.parity, ∑ i, c i * x i ^ (1 + j) = 0)
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) (hs : p.project c ∘ Fin.castLE p.data_le = m) :
    (p.encodeVectorAt x m).get = p.project c := by
  let U := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  rw [encodeVectorAt, funext (Vector.get_ofFn _)]
  apply congrArg p.project
  have mem (i : Fin N) : i ∈ U → N - p.parity ≤ i.val := by
    simp [U]
  apply recoverOn_eq (U := U) (fun i h => hne i (mem i h))
    (hinj.mono fun i h => mem i h)
  · intro j hj
    simpa only [Pi.mul_apply, pow_add, pow_one, mul_assoc] using
      hc j (hj.trans_eq p.card_parityPositions)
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

include hi hx in
/-- Any evaluation word with the prescribed zero prefix and message yields exactly
the transmitted vector computed by direct parity recovery. -/
theorem encodeVectorAt_eq (m : Fin k → F) {c : Fin N → F}
    (hc : c ∈ reedSolomon x (N - p.parity))
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) (hs : p.project c ∘ Fin.castLE p.data_le = m) :
    (p.encodeVectorAt x m).get = p.project c :=
  p.encodeVectorAt_eq_of_syndromes hi.injOn
    (fun i _ => ne_zero_pow (Nat.zero_lt_of_lt i.isLt).ne' ((hx i).trans_ne one_ne_zero)) m
    ((mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hx _).mp hc) hz hs

variable [DecidableEq F] (hne : ∀ i, x i ≠ 0)

/-- Correct the restored word and retain the transmitted interval. -/
def candidateVectorAt (x : Fin N → F) (E : Finset (Fin n)) (w : Fin n → F) : Vector F n :=
  let padded := Vector.ofFn (p.pad w)
  let result := mixedCandidate x 1 p.parity (p.erasures E) padded.get
  Vector.ofFn (p.project result.get)

include hi hne in
/-- Recover the transmitted word throughout the mixed radius. -/
theorem candidateVectorAt_eq (m : Fin k → F) {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w (p.encodeVectorAt x m).get).card + E.card ≤ n - k) :
    (p.candidateVectorAt x E w).get = (p.encodeVectorAt x m).get := by
  let U := (univ.filter fun i : Fin N => i.val < N - p.parity)ᶜ
  let c := recoverOn x x U (p.info.pad m)
  have hz (i : Fin N) (h : i.val < p.zeros) : c i = 0 := by
    have hi : i ∉ U := notMem_compl.mpr (mem_filter.mpr ⟨mem_univ _, by unfold zeros at h; omega⟩)
    rw [show c i = p.info.pad m i from ite_eq_right hi, pad_apply,
      dite_eq_right (fun a => h.not_ge a.1)]
  have hc (j : ℕ) (hj : j < p.parity) : ∑ i, c i * x i ^ (1 + j) = 0 := by
    simpa only [c, Pi.mul_apply, pow_add, pow_one, mul_assoc] using
      sum_recoverOn_mul_pow_eq_zero (U := U) (fun i _ => hne i) hi.injOn (p.info.pad m) j
        (hj.trans_eq p.card_parityPositions.symm)
  rw [encodeVectorAt, funext (Vector.get_ofFn _)] at budget ⊢
  have eq := mixedCandidate_eq hne hi hc ((p.budget_pad_iff E w hz).mpr budget)
  dsimp only [candidateVectorAt]
  rw [funext (Vector.get_ofFn _), funext (Vector.get_ofFn _), eq, funext (Vector.get_ofFn _)]

/-- Return the systematic message only when its re-encoding is inside the
transmitted mixed radius. Erased received symbols are ignored in this test. -/
def decodeVectorAt (x : Fin N → F) (E : Finset (Fin n)) (w : Fin n → F) : Option (Fin k → F) :=
  let corrected := p.candidateVectorAt x E w
  let m := corrected.get ∘ Fin.castLE p.data_le
  let c := p.encodeVectorAt x m
  if 2 * (disagreementsOutside E w c.get).card + E.card ≤ n - k then some m else none

include hi hne in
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
    rw [p.candidateVectorAt_eq hi hne m h, p.encodeVectorAt_systematic x, ite_eq_left h]

end Cslib.Code.ReedSolomonLayout
