/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Basic
public import CslibFrontier.Algorithms.Lean.Yates
public import Cslib.Probability.PMF
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic LPTWY Isolation, 2-FMT Evaluation, and Amplification

Mathematical analysis of the randomized Lokshtanov–Paturi–Tamaki–Williams–Yu (`LPTWY`) algorithm
for degree-`≤ d` polynomial systems over `𝔽₂` ([LokshtanovPaturiTamakiWilliamsYu2017]):

1. **2-FMT low-degree reconstruction:** over `𝔽₂`, the subset zeta and Möbius transforms coincide
   and form an involution, so any function of degree `≤ K` on `BitString k` is recovered on all
   `2 ^ k` inputs from its values on Hamming weight `≤ K` (`evalLowDegByFMT`).
2. **Isolating product and majority voting:** for a degree-`≤ d` system `sys : F2PolySystem n m`
   with split `n₂ = lptwyBlock n d`, `n₁ = n - n₂`, `r = n₂ + 3` random linear combinations form
   `F_R(x) = ∏_{j < r} (1 + ∑_i R j i * P_i(x))` of degree `≤ r * d`, which equals `1` on every
   root and equals `1` on any non-root with exact probability `2 ^ (-r)`. Taking `2 * n₂ + 1`
   independent weighted suffix sums `(R_ℓ, G_ℓ)` yields exact majority probability `1 / 2` on a
   solution prefix and false-positive rate `≤ 1 / (8 * 2 ^ n₂)` on any solution-free prefix.
3. **Capped verification and amplification:** scanning up to `B = 2 ^ (n₁ - n₂)` candidate
   prefixes yields zero false positives and single-round detection count `≥ 3 / 8`
   (`LptwyInternal.card_lptwyDecide_true_ge_of_satisfiable`), amplified over `k` independent rounds
   to `≥ 1 - (5 / 8) ^ k` (`lptwyAmplifiedPMF_true_ge_of_satisfiable`).

## Main definitions

* `Cslib.Algorithms.SAT.lptwyPMF`: single-round LPTWY acceptance distribution.
* `Cslib.Algorithms.SAT.lptwyAmplifiedPMF`: `k`-round amplified LPTWY acceptance distribution.

## Main results

* `Cslib.Algorithms.SAT.lptwyAmplifiedPMF_false_of_not_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyAmplifiedPMF_true_ge_of_satisfiable`: zero false positives and
  `≥ 1 - (5 / 8) ^ k` detection probability after `k` independent rounds.

## Implementation notes

* All probability bounds are proved first as exact pure-`ℕ` counting inequalities over finite
  spaces (`Fintype.card`) and converted to `ℝ≥0∞` only in the final step via
  `ennreal_div_le_div_of_mul_le`.
* Internal FMT, variable-splitting, and counting helpers are either `private` or isolated under
  `Cslib.Algorithms.SAT.LptwyInternal`, keeping the `Cslib.Algorithms.SAT` API minimal.

## References

* [D. Lokshtanov, R. Paturi, S. Tamaki, R. R. Williams, H. Yu, *Beating Brute Force for Systems of
  Polynomial Equations over Finite Fields*][LokshtanovPaturiTamakiWilliamsYu2017]
* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
-/

public section

namespace Cslib.Algorithms.SAT

open Cslib Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Cslib.Probability Finset
open scoped BigOperators ENNReal

namespace LptwyInternal

/-- Converts a cross-multiplied natural-number inequality `a * d ≤ c * b` into an `ℝ≥0∞` ratio
inequality `(a : ℝ≥0∞) / b ≤ c / d`. -/
theorem ennreal_div_le_div_of_mul_le {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top b),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hd))
      (Or.inl (ENNReal.natCast_ne_top d))]
  exact_mod_cast h

/-! ### Low-Degree Polynomial Membership and 2-FMT Reconstruction -/

section FMT

private theorem zmod2_one_add_eq_one_sub (a : ZMod 2) : (1 : ZMod 2) + a = 1 - a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

/-- `F2Poly.evalMono` agrees with `Cslib.BitString.monomial (ZMod 2)` on the support set of
`mono`. -/
private theorem evalMono_eq_monomial {n : ℕ} (mono : List (Fin n)) (x : BitString n) :
    F2Poly.evalMono mono x = monomial (ZMod 2) mono.toFinset x := by
  rw [F2Poly.evalMono, monomial_apply]
  congr 1
  simp only [List.all_eq_true, List.mem_toFinset]

/-- An explicit `𝔽₂` polynomial with `p.degreeBound d` defines a function in
`lowDegree (ZMod 2) (Fin n) d`. -/
private theorem eval_mem_lowDegree {n d : ℕ} {p : F2Poly n} (hp : p.degreeBound d) :
    p.eval ∈ lowDegree (ZMod 2) (Fin n) d := by
  have heval : p.eval = (p.monomials.map fun mono => monomial (ZMod 2) mono.toFinset).sum := by
    funext x
    have haux : ∀ ms : List (List (Fin n)),
        (ms.map fun mono => F2Poly.evalMono mono x).sum =
          (ms.map fun mono => monomial (ZMod 2) mono.toFinset).sum x := by
      intro ms
      induction ms with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        rw [evalMono_eq_monomial, ih]
    exact haux p.monomials
  rw [heval]
  have hmem : ∀ ms : List (List (Fin n)), (∀ m ∈ ms, m.length ≤ d) →
      (ms.map fun m => monomial (ZMod 2) m.toFinset).sum ∈ lowDegree (ZMod 2) (Fin n) d := by
    intro ms hms
    induction ms with
    | nil => exact Submodule.zero_mem _
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ ?_ (ih fun m' hm' => hms m' (List.mem_cons_of_mem m hm'))
      exact monomial_mem_lowDegree
        ((List.toFinset_card_le m).trans (hms m List.mem_cons_self))
  exact hmem p.monomials hp

/-- Over `ZMod 2`, the subset Möbius transform coincides with the subset zeta transform. -/
private theorem subsetMobius_eq_subsetZeta_zmod2 {ι : Type*} (f : Finset ι → ZMod 2)
    (S : Finset ι) :
    subsetMobius f S = subsetZeta f S := by
  simp only [subsetMobius, subsetZeta]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hneg, one_pow, one_mul]

/-- Over `ZMod 2`, the subset zeta transform is an exact involution. -/
private theorem subsetZeta_subsetZeta_zmod2 {ι : Type*} (f : Finset ι → ZMod 2) :
    subsetZeta (subsetZeta f) = f := by
  have h : subsetZeta f = subsetMobius f :=
    funext fun S => (subsetMobius_eq_subsetZeta_zmod2 f S).symm
  rw [h, subsetZeta_subsetMobius]

/-- **Exact `𝔽₂` FMT involution:** applying `Yates.zeta` twice on a `Vector (ZMod 2) (2 ^ k)`
recovers the original table. -/
private theorem yates_zeta_zeta_zmod2 {k : ℕ} (t : Vector (ZMod 2) (2 ^ k)) :
    Yates.zeta (Yates.zeta t) = t := by
  apply Vector.ext
  intro idx hidx
  have h1 : ∀ (j : ℕ) (hj : j < 2 ^ k),
      (Yates.zeta t)[j] = subsetZeta (fun S => t[(maskIndex S).val]) (maskSet k j) :=
    fun j hj => getElem_zeta t (fun S => t[(maskIndex S).val])
      (getElem_eq_maskIndex_maskSet t) j hj
  rw [getElem_zeta (Yates.zeta t) (subsetZeta fun S => t[(maskIndex S).val]) h1 idx hidx,
    subsetZeta_subsetZeta_zmod2]
  exact (getElem_eq_maskIndex_maskSet t idx hidx).symm

/-- The `2 ^ k`-entry truth table of `f : BitString k → ZMod 2` indexed via `BitString.equivFin`. -/
private def truthTable {k : ℕ} (f : BitString k → ZMod 2) : Vector (ZMod 2) (2 ^ k) :=
  Vector.ofFn fun idx => f ((BitString.equivFin k).symm idx)

private theorem getElem_truthTable {k : ℕ} (f : BitString k → ZMod 2) (idx : ℕ)
    (hidx : idx < 2 ^ k) :
    (truthTable f)[idx] = f ((BitString.equivFin k).symm ⟨idx, hidx⟩) := by
  simp only [truthTable, Vector.getElem_ofFn]

/-- `Yates.zeta` maps `truthTable f` to the exact subset Möbius / ANF coefficients of `f`. -/
private theorem getElem_yates_zeta_truthTable_eq_subsetMobius {k : ℕ} (f : BitString k → ZMod 2)
    (S : Finset (Fin k)) :
    (Yates.zeta (truthTable f))[(maskIndex S).val] =
      subsetMobius (fun T => f fun i => decide (i ∈ T)) S := by
  rw [getElem_zeta_maskIndex, subsetMobius_eq_subsetZeta_zmod2]
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only
  rw [getElem_truthTable]
  exact congrArg f (Equiv.symm_apply_apply (BitString.equivFin k) _)

/-- A function on `BitString k` lies in `lowDegree (ZMod 2) (Fin k) D` iff `Yates.zeta` of its
truth table vanishes on every subset of cardinality strictly greater than `D`. -/
private theorem mem_lowDegree_iff_yates_zeta_truthTable_eq_zero {k D : ℕ}
    (f : BitString k → ZMod 2) :
    f ∈ lowDegree (ZMod 2) (Fin k) D ↔
      ∀ idx : Fin (2 ^ k), D < #(maskSet k idx.val) →
        (Yates.zeta (truthTable f))[idx.val] = 0 := by
  rw [mem_lowDegree_iff_subsetMobius_eq_zero]
  constructor
  · intro hf idx hlt
    have heq : (Yates.zeta (truthTable f))[idx.val] =
        (Yates.zeta (truthTable f))[(maskIndex (maskSet k idx.val)).val] := by
      congr 1
      exact (congrArg Fin.val (maskIndex_maskSet idx)).symm
    rw [heq, getElem_yates_zeta_truthTable_eq_subsetMobius]
    exact hf (maskSet k idx.val) hlt
  · intro h S hS
    rw [← getElem_yates_zeta_truthTable_eq_subsetMobius]
    exact h (maskIndex S) (by simpa only [maskSet_maskIndex] using hS)

/-- Truth table of `f` evaluated only on inputs of Hamming weight at most `K` (`0` elsewhere). -/
@[expose] def truncTable (k K : ℕ) (f : BitString k → ZMod 2) : Vector (ZMod 2) (2 ^ k) :=
  Vector.ofFn fun idx =>
    if #(maskSet k idx.val) ≤ K then f ((BitString.equivFin k).symm idx) else 0

/-- Zero out all entries of a `2 ^ k` table whose index has Hamming weight strictly above `K`. -/
@[expose] def maskLowDeg (k K : ℕ) (t : Vector (ZMod 2) (2 ^ k)) : Vector (ZMod 2) (2 ^ k) :=
  Vector.ofFn fun idx =>
    if #(maskSet k idx.val) ≤ K then t[idx.val] else 0

/-- **2-FMT low-degree batch evaluator:** evaluates `f` only on inputs of Hamming weight `≤ K`,
recovers all ANF coefficients of degree `≤ K` via one FMT, zeroes higher degrees, and applies a
second FMT to produce the entire `2 ^ k`-entry truth table. -/
@[expose] def evalLowDegByFMT (k K : ℕ) (f : BitString k → ZMod 2) : Vector (ZMod 2) (2 ^ k) :=
  Yates.zeta (maskLowDeg k K (Yates.zeta (truncTable k K f)))

/-- **Exactness of 2-FMT low-degree reconstruction:** for any `f ∈ lowDegree (ZMod 2) (Fin k) K`,
`evalLowDegByFMT k K f` equals the full truth table `truthTable f`. -/
private theorem evalLowDegByFMT_eq_truthTable {k K : ℕ} {f : BitString k → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin k) K) :
    evalLowDegByFMT k K f = truthTable f := by
  have hmid : maskLowDeg k K (Yates.zeta (truncTable k K f)) = Yates.zeta (truthTable f) := by
    apply Vector.ext
    intro idx hidx
    simp only [maskLowDeg, Vector.getElem_ofFn]
    split_ifs with hle
    · have hidx_eq := maskIndex_maskSet (⟨idx, hidx⟩ : Fin (2 ^ k))
      set S := maskSet k idx
      have h1 : (Yates.zeta (truncTable k K f))[idx] =
          subsetZeta (fun T => (truncTable k K f)[(maskIndex T).val]) S := by
        simpa only [hidx_eq] using getElem_zeta_maskIndex (truncTable k K f) S
      have h2 : (Yates.zeta (truthTable f))[idx] =
          subsetZeta (fun T => (truthTable f)[(maskIndex T).val]) S := by
        simpa only [hidx_eq] using getElem_zeta_maskIndex (truthTable f) S
      rw [h1, h2]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTle : #T ≤ K := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hle
      simp only [truncTable, truthTable, Vector.getElem_ofFn, maskSet_maskIndex, hTle, ↓reduceIte]
    · have hzero := (mem_lowDegree_iff_yates_zeta_truthTable_eq_zero f).mp hf ⟨idx, hidx⟩
        (Nat.lt_of_not_ge hle)
      exact hzero.symm
  rw [evalLowDegByFMT, hmid, yates_zeta_zeta_zmod2]

end FMT

/-! ### Variable-Split Degree Bounds and Low-Weight Index Counting -/

section SplitDegree

private theorem splitJoin_eq_append {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n)
    (x : BitString n₁) (y : BitString n₂) :
    splitJoin h x y = Fin.append x y ∘ Fin.cast h.symm := by
  subst h
  funext i
  simp only [splitJoin, Function.comp_apply, Fin.cast_refl, id_eq]
  split_ifs with hi
  · exact (Fin.append_left x y ⟨i.val, hi⟩).symm.trans
      (congrArg (Fin.append x y) (Fin.ext rfl))
  · refine (Fin.append_right x y ⟨i.val - n₁, by omega⟩).symm.trans
      (congrArg (Fin.append x y) (Fin.ext ?_))
    simp only [Fin.val_natAdd]
    omega

private def splitEquiv {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) :
    BitString n₁ × BitString n₂ ≃ BitString n where
  toFun p := splitJoin h p.fst p.snd
  invFun z := (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n₁ + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp only [splitJoin, i.isLt, ↓reduceDIte]
    · have hnot : ¬(n₁ + i.val < n₁) := by omega
      simp only [splitJoin, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv z := by
    funext i
    simp only [splitJoin]
    split_ifs with hi
    · rfl
    · congr 1
      have hi_lt := i.isLt
      exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi))

private def leftPart {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (U : Finset (Fin n)) : Finset (Fin n₁) :=
  Finset.univ.filter fun i => ⟨i.val, by omega⟩ ∈ U

private def rightPart {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (U : Finset (Fin n)) : Finset (Fin n₂) :=
  Finset.univ.filter fun j => ⟨n₁ + j.val, by omega⟩ ∈ U

private theorem card_leftPart_add_rightPart {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n)
    (U : Finset (Fin n)) : #(leftPart h U) + #(rightPart h U) = #U := by
  have hL : #(leftPart h U) = #(U.filter fun z => z.val < n₁) :=
    Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin n))
      (fun i hi => by
        simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, i.isLt⟩)
      (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
      (fun z hz => by
        simp only [Finset.mem_filter] at hz
        exact ⟨⟨z.val, hz.2⟩, by simp [leftPart, hz.1], Fin.ext rfl⟩)
  have hR : #(rightPart h U) = #(U.filter fun z => ¬z.val < n₁) :=
    Finset.card_bij (fun j _ => (⟨n₁ + j.val, by omega⟩ : Fin n))
      (fun j hj => by
        simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, by omega⟩)
      (fun _ _ _ _ heq => Fin.ext (by have := Fin.mk.inj heq; omega))
      (fun z hz => by
        simp only [Finset.mem_filter] at hz
        have heq : (⟨n₁ + (z.val - n₁), by omega⟩ : Fin n) = z :=
          Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hz.2))
        exact ⟨⟨z.val - n₁, by omega⟩, by simp [rightPart, heq, hz.1], heq⟩)
  rw [hL, hR, Finset.card_filter_add_card_filter_not]

private theorem monomial_splitJoin {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (U : Finset (Fin n))
    (x : BitString n₁) (y : BitString n₂) :
    monomial (ZMod 2) U (splitJoin h x y) =
      monomial (ZMod 2) (leftPart h U) x * monomial (ZMod 2) (rightPart h U) y := by
  simp only [monomial_apply, mul_ite, mul_one, mul_zero]
  by_cases hR : ∀ j ∈ rightPart h U, y j = true
  · rw [ite_eq_left hR]
    by_cases hL : ∀ i ∈ leftPart h U, x i = true
    · rw [ite_eq_left hL, ite_eq_left]
      intro z hz
      have hzlt := z.isLt
      simp only [splitJoin]
      split_ifs with hlt
      · exact hL ⟨z.val, hlt⟩ (by
          simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hz)
      · exact hR ⟨z.val - n₁, by omega⟩ (by
          simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨n₁ + (z.val - n₁), by omega⟩ : Fin n) = z :=
            Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hlt))
          rwa [heq])
    · rw [ite_eq_right hL, ite_eq_right]
      intro hall
      apply hL
      intro i hi
      simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hz := hall ⟨i.val, by omega⟩ hi
      simpa only [splitJoin, i.isLt, ↓reduceDIte] using hz
  · rw [ite_eq_right hR, ite_eq_right]
    intro hall
    apply hR
    intro j hj
    simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hz := hall ⟨n₁ + j.val, by omega⟩ hj
    have hnot : ¬(n₁ + j.val < n₁) := by omega
    simpa only [splitJoin, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] using hz

private theorem restriction_mem_lowDegree {n k D : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) D) (φ : BitString k → BitString n)
    (hmono : ∀ U : Finset (Fin n), #U ≤ D →
      ∃ (c : ZMod 2) (S : Finset (Fin k)), #S ≤ D ∧
        (fun z => monomial (ZMod 2) U (φ z)) = c • monomial (ZMod 2) S) :
    (fun z : BitString k => Q (φ z)) ∈ lowDegree (ZMod 2) (Fin k) D := by
  induction hQ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨U, hU, rfl⟩ := hg
    obtain ⟨c, S, hS, hfn⟩ := hmono U hU
    rw [hfn]
    exact Submodule.smul_mem _ c (monomial_mem_lowDegree hS)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hg₁ hg₂ => exact Submodule.add_mem _ hg₁ hg₂
  | smul c _ _ hg => exact Submodule.smul_mem _ c hg

/-- **Weighted partial-sum degree bound:** for any `Q` of total degree at most `D` and ANY weight
function `G : BitString n₂ → ZMod 2`,
`x ↦ ∑ y, Q (Fin.append x y ∘ Fin.cast h.symm) * G y` has degree at most `D` in `x`. -/
private theorem weightedPartialSum_mem_lowDegree {n₁ n₂ n D : ℕ} (h : n₁ + n₂ = n)
    {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) D)
    (G : BitString n₂ → ZMod 2) :
    (fun x : BitString n₁ => ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm) * G y) ∈
      lowDegree (ZMod 2) (Fin n₁) D := by
  have hslice (y : BitString n₂) :
      (fun x : BitString n₁ => Q (Fin.append x y ∘ Fin.cast h.symm)) ∈
        lowDegree (ZMod 2) (Fin n₁) D :=
    restriction_mem_lowDegree hQ (fun x => Fin.append x y ∘ Fin.cast h.symm) fun U hU =>
      ⟨monomial (ZMod 2) (rightPart h U) y, leftPart h U,
        by
          have hcard := card_leftPart_add_rightPart h U
          omega,
        funext fun x => by
          rw [← splitJoin_eq_append h, monomial_splitJoin, mul_comm]
          rfl⟩
  have hfn :
      (fun x : BitString n₁ => ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm) * G y) =
      ∑ y : BitString n₂, G y • (fun x : BitString n₁ => Q (Fin.append x y ∘ Fin.cast h.symm)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfn]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ (G y) (hslice y)

/-- Enumeration of the indices `< 2 ^ n` with Hamming weight at most `D`. -/
@[expose] def lowWeightIndices (n D : ℕ) : List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun idx => decide (#(maskSet n idx.val) ≤ D)

/-- Exact count of Hamming-weight-`≤ D` inputs: `(lowWeightIndices n D).length = ∑_{j ≤ D} C(n, j)`
(truncated at `n`). -/
theorem length_lowWeightIndices (n D : ℕ) :
    (lowWeightIndices n D).length = ∑ j ∈ Finset.range (min D n + 1), n.choose j := by
  -- Pass from list length to a `Finset` cardinality via `Nodup`.
  have h1 : (lowWeightIndices n D).length =
      #(Finset.univ.filter fun idx : Fin (2 ^ n) => #(maskSet n idx.val) ≤ D) := by
    rw [lowWeightIndices, ← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ n)).filter _)]
    congr 1
    ext idx
    simp
  rw [h1]
  -- Reindex from bit-masks `< 2 ^ n` to subsets of `Fin n` via `maskSet` / `maskIndex`.
  have hbij : #(Finset.univ.filter fun idx : Fin (2 ^ n) => #(maskSet n idx.val) ≤ D) =
      #(Finset.univ.filter fun S : Finset (Fin n) => #S ≤ D) := by
    refine Finset.card_bij (fun idx _ => maskSet n idx.val) ?_ ?_ ?_
    · intro idx hidx
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hidx
    · intro a _ b _ hab
      have hmask := congrArg maskIndex hab
      simpa only [maskIndex_maskSet] using hmask
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨maskIndex S, ?_, maskSet_maskIndex S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskSet_maskIndex]
      exact hS
  rw [hbij]
  -- Partition by subset cardinality `j ≤ min D n`.
  have hpart : (Finset.univ.filter fun S : Finset (Fin n) => #S ≤ D) =
      (Finset.range (min D n + 1)).biUnion fun j =>
        (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      have hcard : #S ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      exact ⟨#S, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.right.symm.trans hj.right)

end SplitDegree

/-! ### Isolating Product `F_R` and Soundness -/

section IsolatingProduct

variable {n m r d : ℕ}

/-- **LPTWY `r`-fold randomized isolating product:**
`F_R(x) = ∏_{j < r} (1 + ∑_{i < m} R j i * P_i(x))` over `ZMod 2`. -/
@[expose] def isolatingProduct (sys : F2PolySystem n m)
    (R : Matrix (Fin r) (Fin m) (ZMod 2)) (x : BitString n) : ZMod 2 :=
  ∏ j : Fin r, (1 + ∑ i : Fin m, R j i * (sys.polys i).eval x)

/-- **Perfect completeness of `F_R`:** if `x` satisfies every polynomial in `sys`, then
`isolatingProduct sys R x = 1` for EVERY matrix `R`. -/
private theorem isolatingProduct_eq_one_of_satisfies {sys : F2PolySystem n m}
    {x : BitString n} (hx : sys.Satisfies x) (R : Matrix (Fin r) (Fin m) (ZMod 2)) :
    isolatingProduct sys R x = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  have hsum : (∑ i : Fin m, R j i * (sys.polys i).eval x) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hx i, mul_zero]
  rw [hsum, add_zero]

/-- Degree bound of `F_R`: under `sys.degreeBound d`, `isolatingProduct sys R` has total degree at
most `r * d`. -/
private theorem isolatingProduct_mem_lowDegree {sys : F2PolySystem n m}
    (hdeg : sys.degreeBound d) (R : Matrix (Fin r) (Fin m) (ZMod 2)) :
    isolatingProduct sys R ∈ lowDegree (ZMod 2) (Fin n) (r * d) := by
  have hfn : isolatingProduct sys R =
      ∏ j : Fin r, (1 - ∑ i : Fin m, R j i • (sys.polys i).eval) := by
    funext x
    simp only [isolatingProduct, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.prod_congr rfl fun j _ => zmod2_one_add_eq_one_sub _
  rw [hfn]
  have hprod := prod_mem_lowDegree (R := ZMod 2) (ι := Fin n) (a := d)
    (Finset.univ : Finset (Fin r))
    (f := fun j => 1 - ∑ i : Fin m, R j i • (sys.polys i).eval) fun j _ =>
      one_sub_mem_lowDegree (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (R j i) (eval_mem_lowDegree (hdeg i)))
  simpa only [Finset.card_univ, Fintype.card_fin] using hprod

private theorem card_row_dot_zero {v : Fin m → ZMod 2} {i₀ : Fin m} (hi₀ : v i₀ = 1) :
    2 * #(Finset.univ.filter fun row : Fin m → ZMod 2 => (∑ i : Fin m, row i * v i) = 0) =
      Fintype.card (Fin m → ZMod 2) := by
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
    fun row => Function.update row i₀ (row i₀ + 1)
  have hflip_inv (row : Fin m → ZMod 2) : flip (flip row) = row := by
    funext i
    simp only [flip, Function.update_apply]
    split_ifs with h
    · subst h
      exact zmod2_add_one_add_one (row i)
    · rfl
  have hflip_sum (row : Fin m → ZMod 2) :
      (∑ i : Fin m, flip row i * v i) = (∑ i : Fin m, row i * v i) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i => row i * v i) (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, flip row i * v i =
        ∑ i ∈ Finset.univ.erase i₀, row i * v i :=
      Finset.sum_congr rfl fun i hi => by
        simp only [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    simp only [flip, Function.update_self, hi₀, mul_one]
    ring
  have hcard_eq :
      #(Finset.univ.filter fun row : Fin m → ZMod 2 => (∑ i : Fin m, row i * v i) = 0) =
      #(Finset.univ.filter fun row : Fin m → ZMod 2 => ¬((∑ i : Fin m, row i * v i) = 0)) := by
    refine Finset.card_bij (fun row _ => flip row) ?_ ?_ ?_
    · intro row hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrow ⊢
      rw [hflip_sum, hrow, zero_add]
      exact one_ne_zero
    · intro a _ b _ hab
      simpa only [hflip_inv] using congrArg flip hab
    · intro row hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrow
      refine ⟨flip row, ?_, hflip_inv row⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip_sum]
      rw [ZMod.eq_one_of_ne_zero hrow]
      decide
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → ZMod 2)))
    (p := fun row : Fin m → ZMod 2 => (∑ i : Fin m, row i * v i) = 0)
  rw [Finset.card_univ] at htot
  omega

/-- **Exact exponential soundness of `F_R`:** if `¬ sys.Satisfies x`, then the exact fraction of
matrices `R : Matrix (Fin r) (Fin m) (ZMod 2)` with `isolatingProduct sys R x = 1` is `2 ^ (-r)`,
expressed as the pure-`ℕ` identity `#good * 2 ^ r = |Matrix (Fin r) (Fin m) (ZMod 2)|`. -/
private theorem card_isolatingProduct_eq_one_of_not_satisfies {sys : F2PolySystem n m}
    {x : BitString n} (hx : ¬ sys.Satisfies x) :
    #(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
        isolatingProduct sys R x = 1) * 2 ^ r =
      Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) := by
  unfold F2PolySystem.Satisfies at hx
  push Not at hx
  obtain ⟨i₀, hi₀⟩ := hx
  have hi₀1 : (sys.polys i₀).eval x = 1 := ZMod.eq_one_of_ne_zero hi₀
  induction r with
  | zero =>
    have h1 : (Finset.univ.filter fun R : Matrix (Fin 0) (Fin m) (ZMod 2) =>
        isolatingProduct sys R x = 1) = Finset.univ := by
      ext R
      simp [isolatingProduct]
    rw [h1, Finset.card_univ, pow_zero, mul_one]
  | succ r ih =>
    -- Split off the first row of `R` to factor the matrix count by independence.
    let splitMat : Matrix (Fin (r + 1)) (Fin m) (ZMod 2) ≃
        (Fin m → ZMod 2) × Matrix (Fin r) (Fin m) (ZMod 2) :=
      { toFun := fun R => (R 0, fun j => R j.succ)
        invFun := fun p => Matrix.of (Fin.cons p.fst p.snd)
        left_inv := fun R => by
          ext j i
          refine Fin.cases ?_ (fun k => ?_) j <;> rfl
        right_inv := fun p => by
          ext i <;> rfl }
    have hiff (R : Matrix (Fin (r + 1)) (Fin m) (ZMod 2)) :
        isolatingProduct sys R x = 1 ↔
          (∑ i : Fin m, R 0 i * (sys.polys i).eval x) = 0 ∧
            isolatingProduct sys (fun j => R j.succ) x = 1 := by
      simp only [isolatingProduct, Fin.prod_univ_succ]
      rcases ZMod.eq_zero_or_one (∑ i : Fin m, R 0 i * (sys.polys i).eval x) with h | h <;>
        rcases ZMod.eq_zero_or_one
          (∏ j : Fin r, (1 + ∑ i : Fin m, R j.succ i * (sys.polys i).eval x)) with hp | hp <;>
        simp [h, hp]
    have hbij :
        #(Finset.univ.filter fun R : Matrix (Fin (r + 1)) (Fin m) (ZMod 2) =>
            isolatingProduct sys R x = 1) =
        #(Finset.univ.filter fun row : Fin m → ZMod 2 =>
            (∑ i : Fin m, row i * (sys.polys i).eval x) = 0) *
        #(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
            isolatingProduct sys R x = 1) := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun R _ => splitMat R) ?_ ?_ ?_
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hR
        obtain ⟨hR1, hR2⟩ := hR
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR2⟩⟩
      · intro a _ b _ hab
        exact splitMat.injective hab
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨splitMat.symm p, ?_, splitMat.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
        exact hp
    have hrow := card_row_dot_zero (v := fun i => (sys.polys i).eval x) hi₀1
    have hcard_tot : Fintype.card (Matrix (Fin (r + 1)) (Fin m) (ZMod 2)) =
        Fintype.card (Fin m → ZMod 2) * Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) := by
      rw [Fintype.card_congr splitMat, Fintype.card_prod]
    rw [hbij, hcard_tot, pow_succ]
    calc _ = (2 * #(Finset.univ.filter fun row : Fin m → ZMod 2 =>
                (∑ i : Fin m, row i * (sys.polys i).eval x) = 0)) *
              (#(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
                isolatingProduct sys R x = 1) * 2 ^ r) := by ring
      _ = Fintype.card (Fin m → ZMod 2) * Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) := by
        rw [hrow, ih]

end IsolatingProduct

/-! ### Round Randomness, Copy Tables, and Capped Candidate Verification -/

section Verification

variable {n₁ n₂ n m d : ℕ}

/-- Combined `n`-bit string decoded from prefix index `xMask < 2 ^ n₁` and suffix index
`yMask < 2 ^ n₂`. -/
@[expose] def lptwySplitBit {n d xMask yMask : ℕ}
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d) : BitString n :=
  splitJoin (lptwyPrefix_add_block n d)
    ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)
    ((BitString.equivFin (lptwyBlock n d)).symm ⟨yMask, hylt⟩)

/-- One copy's randomness `(R, G)` for LPTWY block-isolation on block size `n₂` and `m` equations
(`r = n₂ + 3` linear combinations and a uniform mask `G : BitString n₂ → ZMod 2`). -/
abbrev LptwyCopyRand (n₂ m : ℕ) :=
  Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) × (BitString n₂ → ZMod 2)

/-- Full randomness for one LPTWY round (`t = 2 * n₂ + 1` independent copies). -/
abbrev LptwyRoundRand (n₂ m : ℕ) :=
  Fin (2 * n₂ + 1) → LptwyCopyRand n₂ m

/-- Weighted partial-sum function `S_{R, G}(x) = ∑ y, F_R(x, y) * G(y)` for one copy `(R, G)`. -/
@[expose] def lptwyCopySum (h : n₁ + n₂ = n) (sys : F2PolySystem n m)
    (rg : LptwyCopyRand n₂ m) (x : BitString n₁) : ZMod 2 :=
  ∑ y : BitString n₂, isolatingProduct sys rg.fst (splitJoin h x y) * rg.snd y

/-- 2-FMT batch evaluation of `lptwyCopySum` across all `2 ^ n₁` prefix assignments `x`. -/
@[expose] def lptwyCopyTable (h : n₁ + n₂ = n) (d : ℕ) (sys : F2PolySystem n m)
    (rg : LptwyCopyRand n₂ m) : Vector (ZMod 2) (2 ^ n₁) :=
  evalLowDegByFMT n₁ ((n₂ + 3) * d) (lptwyCopySum h sys rg)

/-- Under `sys.degreeBound d`, the 2-FMT table `lptwyCopyTable` equals
`truthTable (lptwyCopySum)`. -/
private theorem lptwyCopyTable_eq_truthTable (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (rg : LptwyCopyRand n₂ m) :
    lptwyCopyTable h d sys rg = truthTable (lptwyCopySum h sys rg) := by
  have hfun : lptwyCopySum h sys rg =
      fun x : BitString n₁ =>
        ∑ y : BitString n₂,
          isolatingProduct sys rg.fst (Fin.append x y ∘ Fin.cast h.symm) * rg.snd y := by
    funext x
    simp only [lptwyCopySum, splitJoin_eq_append]
  have hmem : lptwyCopySum h sys rg ∈ lowDegree (ZMod 2) (Fin n₁) ((n₂ + 3) * d) := by
    rw [hfun]
    exact weightedPartialSum_mem_lowDegree h (isolatingProduct_mem_lowDegree hdeg rg.fst) rg.snd
  exact evalLowDegByFMT_eq_truthTable hmem

/-- Vote count at prefix `x` across the `2 * n₂ + 1` copies computed via `lptwyCopyTable`. -/
@[expose] def lptwyVotes (h : n₁ + n₂ = n) (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand n₂ m) (x : BitString n₁) : ℕ :=
  #(Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) =>
      (lptwyCopyTable h d sys (ω ℓ))[(BitString.equivFin n₁ x).val] = 1)

/-- Exact brute-force scan over the suffix block `BitString n₂` for a single prefix `x`. -/
@[expose] def scanSuffixBlock (h : n₁ + n₂ = n) (sys : F2PolySystem n m)
    (x : BitString n₁) : Option (BitString n) :=
  ((List.finRange (2 ^ n₂)).find? fun yIdx =>
      decide (sys.Satisfies (splitJoin h x ((BitString.equivFin n₂).symm yIdx)))).map
    fun yIdx => splitJoin h x ((BitString.equivFin n₂).symm yIdx)

private theorem scanSuffixBlock_sound (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (x : BitString n₁) {z : BitString n}
    (hz : scanSuffixBlock h sys x = some z) : sys.Satisfies z := by
  simp only [scanSuffixBlock, Option.map_eq_some_iff] at hz
  obtain ⟨yIdx, hfind, rfl⟩ := hz
  have hp := List.find?_some (p := fun i : Fin (2 ^ n₂) =>
    decide (sys.Satisfies (splitJoin h x ((BitString.equivFin n₂).symm i)))) hfind
  exact of_decide_eq_true hp

/-- If `splitJoin h x y` satisfies `sys`, then `scanSuffixBlock h sys x` returns `some _`. -/
theorem scanSuffixBlock_isSome_of_satisfies (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) {x : BitString n₁} {y : BitString n₂}
    (hy : sys.Satisfies (splitJoin h x y)) : (scanSuffixBlock h sys x).isSome = true := by
  by_contra hnone
  cases hq : (List.finRange (2 ^ n₂)).find? fun yIdx =>
      decide (sys.Satisfies (splitJoin h x ((BitString.equivFin n₂).symm yIdx))) with
  | some yIdx =>
    exact hnone (by simp only [scanSuffixBlock, hq, Option.map_some, Option.isSome_some])
  | none =>
    have hfail := List.find?_eq_none.mp hq (BitString.equivFin n₂ y) (List.mem_finRange _)
    simp only [Equiv.symm_apply_apply, decide_eq_true_eq] at hfail
    exact hfail hy

/-- Capped prefix scan: scans `xs` in order, checking up to `budget` candidates passing `pred` via
`scanSuffixBlock`, and returns the first verified solution. -/
@[expose] def cappedVerifyScan (h : n₁ + n₂ = n) (sys : F2PolySystem n m)
    (pred : BitString n₁ → Bool) :
    List (Fin (2 ^ n₁)) → ℕ → Option (BitString n)
  | [], _ => none
  | _, 0 => none
  | xIdx :: rest, budget + 1 =>
    let x := (BitString.equivFin n₁).symm xIdx
    if pred x then
      match scanSuffixBlock h sys x with
      | some z => some z
      | none => cappedVerifyScan h sys pred rest budget
    else
      cappedVerifyScan h sys pred rest (budget + 1)

private theorem cappedVerifyScan_sound (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (pred : BitString n₁ → Bool)
    (xs : List (Fin (2 ^ n₁))) (budget : ℕ) {z : BitString n}
    (hz : cappedVerifyScan h sys pred xs budget = some z) : sys.Satisfies z := by
  induction xs generalizing budget with
  | nil => simp only [cappedVerifyScan, reduceCtorEq] at hz
  | cons xIdx rest ih =>
    cases budget with
    | zero => simp only [cappedVerifyScan, reduceCtorEq] at hz
    | succ b =>
      simp only [cappedVerifyScan] at hz
      split_ifs at hz with hp
      · cases hs : scanSuffixBlock h sys ((BitString.equivFin n₁).symm xIdx) with
        | some w =>
          rw [hs] at hz
          cases hz
          exact scanSuffixBlock_sound h sys _ hs
        | none =>
          rw [hs] at hz
          exact ih b hz
      · exact ih (b + 1) hz

/-- Whether a single prefix step of `cappedVerifyScan` executes `scanSuffixBlock`. -/
@[expose] def verifyStepTriggered (pred : BitString n₁ → Bool) (found : Bool)
    (idx : Fin (2 ^ n₁)) (remCap : ℕ) : Bool :=
  (!found) && pred ((BitString.equivFin n₁).symm idx) && decide (0 < remCap)

/-- Single-step recurrence connecting imperative prefix scanning with `cappedVerifyScan`. -/
theorem cappedVerifyScan_cons_or (hsplit : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (pred : BitString n₁ → Bool) (found : Bool)
    (idx : Fin (2 ^ n₁)) (rest : List (Fin (2 ^ n₁))) (remCap : ℕ) :
    ((if verifyStepTriggered pred found idx remCap then
          (scanSuffixBlock hsplit sys ((BitString.equivFin n₁).symm idx)).isSome
        else found) ||
        (cappedVerifyScan hsplit sys pred rest
          (remCap - if verifyStepTriggered pred found idx remCap then 1 else 0)).isSome) =
      (found || (cappedVerifyScan hsplit sys pred (idx :: rest) remCap).isSome) := by
  cases found with
  | true => simp [verifyStepTriggered]
  | false =>
    cases remCap with
    | zero =>
      cases rest <;> simp [verifyStepTriggered, cappedVerifyScan]
    | succ b =>
      cases hp : pred ((BitString.equivFin n₁).symm idx) with
      | false =>
        simp [verifyStepTriggered, cappedVerifyScan, hp]
      | true =>
        simp only [verifyStepTriggered, cappedVerifyScan, hp, Bool.not_false, Bool.true_and,
          Nat.zero_lt_succ, decide_true, ↓reduceIte, Nat.add_sub_cancel, Bool.false_or]
        cases scanSuffixBlock hsplit sys ((BitString.equivFin n₁).symm idx) <;> simp

private theorem cappedVerifyScan_isSome_of_mem (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (pred : BitString n₁ → Bool)
    {xStar : BitString n₁} {yStar : BitString n₂}
    (hsol : sys.Satisfies (splitJoin h xStar yStar))
    (hpred : pred xStar = true) :
    ∀ (xs : List (Fin (2 ^ n₁))) (budget : ℕ),
      BitString.equivFin n₁ xStar ∈ xs →
      (xs.filter fun idx =>
        pred ((BitString.equivFin n₁).symm idx) &&
          !decide (∃ y : BitString n₂,
            sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length
        < budget →
      (cappedVerifyScan h sys pred xs budget).isSome = true
  | [], _, hmem, _ => absurd hmem List.not_mem_nil
  | _, 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | xIdx :: rest, b + 1, hmem, hlt => by
    simp only [cappedVerifyScan]
    set x := (BitString.equivFin n₁).symm xIdx
    by_cases hp : pred x = true
    · rw [ite_eq_left hp]
      cases hs : scanSuffixBlock h sys x with
      | some w => rfl
      | none =>
        have hno : ¬∃ y : BitString n₂, sys.Satisfies (splitJoin h x y) := by
          rintro ⟨y, hy⟩
          have hsome := scanSuffixBlock_isSome_of_satisfies h sys hy
          rw [hs] at hsome
          exact Bool.false_ne_true hsome
        have hne : xIdx ≠ BitString.equivFin n₁ xStar := by
          rintro rfl
          have hx_eq : x = xStar := Equiv.symm_apply_apply _ _
          exact hno ⟨yStar, hx_eq ▸ hsol⟩
        have hmem' : BitString.equivFin n₁ xStar ∈ rest :=
          (List.mem_cons.mp hmem).resolve_left hne.symm
        have hfilt_cons :
            ((xIdx :: rest).filter fun idx =>
              pred ((BitString.equivFin n₁).symm idx) &&
                !decide (∃ y : BitString n₂,
                  sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length =
            (rest.filter fun idx =>
              pred ((BitString.equivFin n₁).symm idx) &&
                !decide (∃ y : BitString n₂,
                  sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length + 1
            := by
          simp [x, hp, hno]
        exact cappedVerifyScan_isSome_of_mem h sys pred hsol hpred rest b hmem' (by omega)
    · have hpf : pred x = false := Bool.eq_false_iff.mpr hp
      rw [ite_eq_right hp]
      have hne : xIdx ≠ BitString.equivFin n₁ xStar := by
        rintro rfl
        have hx_eq : x = xStar := Equiv.symm_apply_apply _ _
        rw [hx_eq] at hpf
        exact Bool.false_ne_true (hpf.symm.trans hpred)
      have hmem' : BitString.equivFin n₁ xStar ∈ rest :=
        (List.mem_cons.mp hmem).resolve_left hne.symm
      have hfilt_cons :
          ((xIdx :: rest).filter fun idx =>
            pred ((BitString.equivFin n₁).symm idx) &&
              !decide (∃ y : BitString n₂,
                sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length =
          (rest.filter fun idx =>
            pred ((BitString.equivFin n₁).symm idx) &&
              !decide (∃ y : BitString n₂,
                sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length := by
        simp [x, hpf]
      exact cappedVerifyScan_isSome_of_mem h sys pred hsol hpred rest (b + 1) hmem' (by omega)

/-- **One round of the LPTWY randomized witness-finding algorithm** for a system of `m` degree-`≤ d`
polynomials in `n` variables, using split `n₂ = lptwyBlock n d`, `n₁ = n - n₂`,
`t = 2 * n₂ + 1` independent copies of `(R_ℓ, G_ℓ)`, 2-FMT batch evaluation, and a capped
candidate verifier of budget `B = 2 ^ (n₁ - n₂)`. -/
@[expose] def lptwyFind (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand (lptwyBlock n d) m) : Option (BitString n) :=
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := lptwyPrefix_add_block n d
  cappedVerifyScan hsplit sys (fun x => decide (n₂ + 1 ≤ lptwyVotes hsplit d sys ω x))
    (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))

/-- Boolean decision output of one LPTWY round (`true` iff a verified solution was found). -/
@[expose] def lptwyDecide (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand (lptwyBlock n d) m) : Bool :=
  (lptwyFind d sys ω).isSome

/-- **Zero false positives:** every assignment returned by `lptwyFind` genuinely satisfies `sys`. -/
theorem lptwyFind_sound (sys : F2PolySystem n m)
    (ω : LptwyRoundRand (lptwyBlock n d) m) {z : BitString n}
    (hz : lptwyFind d sys ω = some z) : sys.Satisfies z :=
  cappedVerifyScan_sound _ sys _ _ _ hz

end Verification

/-! ### Pure-`ℕ` Counting Proof of the `≥ 3 / 8` Single-Round Detection Probability -/

section DetectionCounting

variable {n₁ n₂ n m d : ℕ}

private theorem two_mul_choose_two_k_add_one_le (k : ℕ) :
    (2 * k + 1).choose (k + 1) ≤ 4 ^ k := by
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    simpa only [hsub] using h.symm
  have hsum : ∑ j ∈ Finset.range (2 * k + 2), (2 * k + 1).choose j = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hpair : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤ 2 ^ (2 * k + 1) := by
    rw [← hsum]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun j => (2 * k + 1).choose j) hsub
    rwa [Finset.sum_pair (by omega : k ≠ k + 1)] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

/-- On a solution prefix `xStar`, flipping `G_ℓ(yStar)` across all `2 * n₂ + 1` copies flips every
copy's vote, so exactly half of all round tapes give `xStar` a strict majority of votes. -/
private theorem card_votes_true_sol_exact (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d)
    {xStar : BitString n₁} {yStar : BitString n₂}
    (hsol : sys.Satisfies (splitJoin h xStar yStar)) :
    2 * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes h d sys ω xStar) =
      Fintype.card (LptwyRoundRand n₂ m) := by
  let flip : LptwyRoundRand n₂ m → LptwyRoundRand n₂ m :=
    fun ω ℓ => ((ω ℓ).fst, Function.update (ω ℓ).snd yStar ((ω ℓ).snd yStar + 1))
  have hflip_inv (ω : LptwyRoundRand n₂ m) : flip (flip ω) = ω := by
    funext ℓ
    refine Prod.ext rfl (funext fun y => ?_)
    simp only [flip, Function.update_apply]
    split_ifs with hy
    · subst hy
      exact zmod2_add_one_add_one _
    · rfl
  -- Flipping `G_ℓ(yStar)` adds `F_{R_ℓ}(xStar, yStar) = 1` to copy `ℓ`'s partial sum.
  have hflip_sum (ω : LptwyRoundRand n₂ m) (ℓ : Fin (2 * n₂ + 1)) :
      lptwyCopySum h sys (flip ω ℓ) xStar = lptwyCopySum h sys (ω ℓ) xStar + 1 := by
    simp only [lptwyCopySum, flip]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yStar),
      ← Finset.add_sum_erase _ (fun y => isolatingProduct sys (ω ℓ).fst (splitJoin h xStar y) *
        (ω ℓ).snd y) (Finset.mem_univ yStar)]
    have hrest :
        ∑ y ∈ Finset.univ.erase yStar,
          isolatingProduct sys (ω ℓ).fst (splitJoin h xStar y) *
            Function.update (ω ℓ).snd yStar ((ω ℓ).snd yStar + 1) y =
        ∑ y ∈ Finset.univ.erase yStar,
          isolatingProduct sys (ω ℓ).fst (splitJoin h xStar y) * (ω ℓ).snd y :=
      Finset.sum_congr rfl fun y hy => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [hrest, Function.update_self, isolatingProduct_eq_one_of_satisfies hsol (ω ℓ).fst,
      one_mul, one_mul]
    ring
  have hvotes_eq (ω : LptwyRoundRand n₂ m) :
      lptwyVotes h d sys ω xStar =
        #(Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) =>
          lptwyCopySum h sys (ω ℓ) xStar = 1) := by
    unfold lptwyVotes
    congr 1
    ext ℓ
    simp [lptwyCopyTable_eq_truthTable h hdeg, getElem_truthTable]
  -- Hence `flip` complements the vote count out of `2 * n₂ + 1` and pairs majority with minority.
  have hflip_votes (ω : LptwyRoundRand n₂ m) :
      lptwyVotes h d sys (flip ω) xStar + lptwyVotes h d sys ω xStar = 2 * n₂ + 1 := by
    rw [hvotes_eq, hvotes_eq]
    have hcomp :
        (Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) => lptwyCopySum h sys (flip ω ℓ) xStar = 1) =
        (Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) =>
          ¬(lptwyCopySum h sys (ω ℓ) xStar = 1)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip_sum]
      rcases ZMod.eq_zero_or_one (lptwyCopySum h sys (ω ℓ) xStar) with hval | hval <;>
        simp [hval]
    rw [hcomp, add_comm]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * n₂ + 1))))
        (p := fun ℓ : Fin (2 * n₂ + 1) => lptwyCopySum h sys (ω ℓ) xStar = 1)
  have hbij :
      #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes h d sys ω xStar) =
      #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        ¬(n₂ + 1 ≤ lptwyVotes h d sys ω xStar)) := by
    refine Finset.card_bij (fun ω _ => flip ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have := hflip_votes ω
      omega
    · intro a _ b _ hab
      simpa only [hflip_inv] using congrArg flip hab
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨flip ω, ?_, hflip_inv ω⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hflip_votes ω
      omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (LptwyRoundRand n₂ m)))
    (p := fun ω => n₂ + 1 ≤ lptwyVotes h d sys ω xStar)
  rw [Finset.card_univ] at htot
  omega

/-- On a solution-free prefix `x`, at most a `1 / 8` fraction of single-copy tapes `(R, G)` yield
`lptwyCopySum h sys (R, G) x = 1`. -/
private theorem card_single_copy_false_pos_le (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) {x : BitString n₁}
    (hno : ∀ y : BitString n₂, ¬ sys.Satisfies (splitJoin h x y)) :
    8 * #(Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1) ≤
      Fintype.card (LptwyCopyRand n₂ m) := by
  -- A nonzero partial sum requires `F_R(x, y) = 1` for at least one suffix `y`.
  have hsub :
      (Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1) ⊆
      (Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) ×ˢ
        (Finset.univ : Finset (BitString n₂ → ZMod 2)) := by
    intro rg hrg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrg
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hall
    push Not at hall
    have hzero : lptwyCopySum h sys rg x = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ZMod.ne_one_iff_eq_zero.mp (hall y), zero_mul]
    rw [hzero] at hrg
    exact zero_ne_one hrg
  -- Union bound over all `2 ^ n₂` suffix strings `y` using exact `2 ^ (-(n₂ + 3))` soundness.
  have hbiu :
      (Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) =
      Finset.univ.biUnion fun y : BitString n₂ =>
        Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
          isolatingProduct sys R (splitJoin h x y) = 1 := by
    ext R
    simp
  have hR_le :
      #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) * 2 ^ (n₂ + 3) ≤
      2 ^ n₂ * Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := by
    rw [hbiu]
    calc _ ≤ (∑ y : BitString n₂,
              #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
                isolatingProduct sys R (splitJoin h x y) = 1)) * 2 ^ (n₂ + 3) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ y : BitString n₂,
            #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
              isolatingProduct sys R (splitJoin h x y) = 1) * 2 ^ (n₂ + 3) := Finset.sum_mul _ _ _
      _ = ∑ _ : BitString n₂, Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) :=
            Finset.sum_congr rfl fun y _ =>
              card_isolatingProduct_eq_one_of_not_satisfies (hno y)
      _ = 2 ^ n₂ * Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp
  have h8R :
      8 * #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) ≤
      Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ n₂ by positivity)
    calc 2 ^ n₂ * (8 * _)
        = _ * 2 ^ (n₂ + 3) := by
          rw [pow_add]
          ring
      _ ≤ 2 ^ n₂ * Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := hR_le
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ] at hcard_le
  calc 8 * #(Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1)
      ≤ 8 * (#(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
          ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) *
          Fintype.card (BitString n₂ → ZMod 2)) := Nat.mul_le_mul_left 8 hcard_le
    _ = (8 * #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
          ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1)) *
          Fintype.card (BitString n₂ → ZMod 2) := by ring
    _ ≤ Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) *
          Fintype.card (BitString n₂ → ZMod 2) := Nat.mul_le_mul_right _ h8R
    _ = Fintype.card (LptwyCopyRand n₂ m) := (Fintype.card_prod _ _).symm

/-- For a fixed subset `J` of `n₂ + 1` copy indices and an event `S` of density `≤ 1 / 8`, at most
an `8 ^ (-(n₂ + 1))` fraction of round tapes land in `S` on every index `ℓ ∈ J`. -/
private theorem card_roundRand_mem_subset_le {S : Finset (LptwyCopyRand n₂ m)}
    (h8S : 8 * #S ≤ Fintype.card (LptwyCopyRand n₂ m))
    {J : Finset (Fin (2 * n₂ + 1))} (hJ : #J = n₂ + 1) :
    8 ^ (n₂ + 1) *
      #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ S) ≤
      Fintype.card (LptwyRoundRand n₂ m) := by
  have heq :
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ S) =
      Fintype.piFinset fun ℓ : Fin (2 * n₂ + 1) => if ℓ ∈ J then S else Finset.univ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hℓ ℓ
      split_ifs with hm
      · exact hℓ ℓ hm
      · exact Finset.mem_univ _
    · intro hℓ ℓ hm
      simpa only [hm, ↓reduceIte] using hℓ ℓ
  have hcard_c : #(Finset.univ \ J) = n₂ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]
    omega
  have hprod : #(Fintype.piFinset fun ℓ : Fin (2 * n₂ + 1) =>
        if ℓ ∈ J then S else Finset.univ) =
      (#S) ^ (n₂ + 1) * (Fintype.card (LptwyCopyRand n₂ m)) ^ n₂ := by
    rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => #S)
          (fun ℓ hℓ => by simp only [hℓ, ↓reduceIte]), Finset.prod_const, hJ]
    · rw [Finset.prod_congr rfl (g := fun _ => Fintype.card (LptwyCopyRand n₂ m))
          (fun ℓ hℓ => by
            simp only [(Finset.mem_sdiff.mp hℓ).right, ↓reduceIte, Finset.card_univ]),
        Finset.prod_const, hcard_c]
  have htot : Fintype.card (LptwyRoundRand n₂ m) =
      (Fintype.card (LptwyCopyRand n₂ m)) ^ (n₂ + 1) *
        (Fintype.card (LptwyCopyRand n₂ m)) ^ n₂ := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  rw [heq, hprod, htot, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8S _)

/-- Majority amplification over `2 * n₂ + 1` copies reduces the false-positive rate of a
solution-free prefix `x` from `1 / 8` to `≤ 1 / (8 * 2 ^ n₂)`. -/
private theorem card_votes_false_pos_le (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) {x : BitString n₁}
    (hno : ∀ y : BitString n₂, ¬ sys.Satisfies (splitJoin h x y)) :
    8 * 2 ^ n₂ * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes h d sys ω x) ≤
      Fintype.card (LptwyRoundRand n₂ m) := by
  set goodSingle := Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1
  have h8single : 8 * #goodSingle ≤ Fintype.card (LptwyCopyRand n₂ m) :=
    card_single_copy_false_pos_le h sys hno
  have hvotes_eq (ω : LptwyRoundRand n₂ m) :
      lptwyVotes h d sys ω x =
        #(Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) => ω ℓ ∈ goodSingle) := by
    refine congrArg Finset.card (Finset.ext fun ℓ => ?_)
    simp [goodSingle, lptwyCopyTable_eq_truthTable h hdeg, getElem_truthTable]
  -- Cover the majority event by all `(n₂ + 1)`-element subsets of copy indices.
  have hsub :
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => n₂ + 1 ≤ lptwyVotes h d sys ω x) ⊆
      ((Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1)).biUnion fun J =>
        Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvotes_eq] at hω
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hω
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨J, hJcard, fun ℓ hℓ => (Finset.mem_filter.mp (hJsub hℓ)).right⟩
  have hunion_le :
      8 ^ (n₂ + 1) *
        #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => n₂ + 1 ≤ lptwyVotes h d sys ω x) ≤
      (2 * n₂ + 1).choose (n₂ + 1) * Fintype.card (LptwyRoundRand n₂ m) :=
    calc 8 ^ (n₂ + 1) * _
        ≤ 8 ^ (n₂ + 1) *
            ∑ J ∈ (Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1),
              #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ J ∈ (Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1),
            8 ^ (n₂ + 1) *
              #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1),
            Fintype.card (LptwyRoundRand n₂ m) :=
          Finset.sum_le_sum fun J hJ =>
            card_roundRand_mem_subset_le h8single (Finset.mem_powersetCard.mp hJ).right
      _ = (2 * n₂ + 1).choose (n₂ + 1) * Fintype.card (LptwyRoundRand n₂ m) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 ^ n₂ by positivity)
  have h8 : 4 ^ n₂ * (8 * 2 ^ n₂) = 8 ^ (n₂ + 1) := by
    calc 4 ^ n₂ * (8 * 2 ^ n₂)
        = (4 * 2) ^ n₂ * 8 := by
          rw [mul_pow]
          ring
      _ = 8 ^ (n₂ + 1) := by rw [pow_succ]
  rw [← mul_assoc, h8]
  exact hunion_le.trans (Nat.mul_le_mul_right _ (two_mul_choose_two_k_add_one_le n₂))

/-- Number of false-positive prefixes (majority votes with no satisfying suffix) for tape `ω`. -/
private def lptwyFalsePosCount (h : n₁ + n₂ = n) (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand n₂ m) : ℕ :=
  #(Finset.univ.filter fun x : BitString n₁ =>
    n₂ + 1 ≤ lptwyVotes h d sys ω x ∧ ¬∃ y : BitString n₂, sys.Satisfies (splitJoin h x y))

/-- Double-counting bound on the total number of false-positive prefixes across all tapes `ω`. -/
private theorem sum_lptwyFalsePosCount_le (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) :
    8 * 2 ^ n₂ * (∑ ω : LptwyRoundRand n₂ m, lptwyFalsePosCount h d sys ω) ≤
      2 ^ n₁ * Fintype.card (LptwyRoundRand n₂ m) := by
  have hswap : (∑ ω : LptwyRoundRand n₂ m, lptwyFalsePosCount h d sys ω) =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n₁ =>
          ¬∃ y : BitString n₂, sys.Satisfies (splitJoin h x y)),
        #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
          n₂ + 1 ≤ lptwyVotes h d sys ω x) := by
    simp only [lptwyFalsePosCount, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hno : ∃ y : BitString n₂, sys.Satisfies (splitJoin h x y) <;> simp [hno]
  rw [hswap, Finset.mul_sum]
  calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun x : BitString n₁ =>
              ¬∃ y : BitString n₂, sys.Satisfies (splitJoin h x y)),
            Fintype.card (LptwyRoundRand n₂ m) :=
          Finset.sum_le_sum fun x hx =>
            card_votes_false_pos_le h hdeg fun y =>
              not_exists.mp (Finset.mem_filter.mp hx).right y
    _ = #(Finset.univ.filter fun x : BitString n₁ =>
            ¬∃ y : BitString n₂, sys.Satisfies (splitJoin h x y)) *
          Fintype.card (LptwyRoundRand n₂ m) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ n₁ * Fintype.card (LptwyRoundRand n₂ m) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq ?_)
          simp

/-- Pure-`ℕ` Markov bound: at most a `1 / 8` fraction of round tapes generate at least
`2 ^ (n₁ - n₂)` false-positive prefixes. -/
private theorem card_lptwyFalsePosCount_ge_le (h : n₁ + n₂ = n) (hn₂_le : n₂ ≤ n₁)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) :
    8 * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        2 ^ (n₁ - n₂) ≤ lptwyFalsePosCount h d sys ω) ≤
      Fintype.card (LptwyRoundRand n₂ m) := by
  set B := 2 ^ (n₁ - n₂)
  have hBsum : B * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
      B ≤ lptwyFalsePosCount h d sys ω) ≤
      ∑ ω : LptwyRoundRand n₂ m, lptwyFalsePosCount h d sys ω := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).right).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have h2n₁ : 2 ^ n₁ = B * 2 ^ n₂ := by
    rw [← pow_add, Nat.sub_add_cancel hn₂_le]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < B * 2 ^ n₂ by positivity)
  calc B * 2 ^ n₂ * (8 * _) = 8 * 2 ^ n₂ * (B * _) := by ring
    _ ≤ 8 * 2 ^ n₂ * (∑ ω : LptwyRoundRand n₂ m, lptwyFalsePosCount h d sys ω) :=
        Nat.mul_le_mul_left _ hBsum
    _ ≤ B * 2 ^ n₂ * Fintype.card (LptwyRoundRand n₂ m) :=
        h2n₁ ▸ sum_lptwyFalsePosCount_le h hdeg

/-- **Pure-`ℕ` single-round detection count:** when `sys` is satisfiable and has `degreeBound d`,
at least `3 / 8` of all random tapes cause `lptwyDecide` to return `true`. -/
theorem card_lptwyDecide_true_ge_of_satisfiable
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    3 * Fintype.card (LptwyRoundRand (lptwyBlock n d) m) ≤
      8 * #(Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
        lptwyDecide d sys ω = true) := by
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := lptwyPrefix_add_block n d
  have hn₂_le_n₁ : n₂ ≤ n₁ := lptwyBlock_le_prefix n d
  set B := 2 ^ (n₁ - n₂)
  obtain ⟨zStar, hzStar⟩ := hsat
  set xStar := ((splitEquiv hsplit).symm zStar).fst
  set yStar := ((splitEquiv hsplit).symm zStar).snd
  have hsolStar : sys.Satisfies (splitJoin hsplit xStar yStar) := by
    have hsplit_eq : splitJoin hsplit xStar yStar = zStar :=
      (splitEquiv hsplit).apply_symm_apply zStar
    exact hsplit_eq.symm ▸ hzStar
  -- Whenever `xStar` gets majority votes and fewer than `B` false positives occur, scan succeeds.
  have hsub :
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes hsplit d sys ω xStar) ⊆
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => lptwyDecide d sys ω = true) ∪
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        B ≤ lptwyFalsePosCount hsplit d sys ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    by_cases hB : B ≤ lptwyFalsePosCount hsplit d sys ω
    · exact Or.inr hB
    · left
      have hlen_eq :
          ((List.finRange (2 ^ n₁)).filter fun idx =>
            decide (n₂ + 1 ≤ lptwyVotes hsplit d sys ω ((BitString.equivFin n₁).symm idx)) &&
              !decide (∃ y : BitString n₂,
                sys.Satisfies (splitJoin hsplit ((BitString.equivFin n₁).symm idx) y))).length =
          lptwyFalsePosCount hsplit d sys ω := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ n₁)).filter _)]
        refine Finset.card_nbij' (fun idx => (BitString.equivFin n₁).symm idx)
          (fun x => BitString.equivFin n₁ x) (fun idx hidx => ?_) (fun x hx => ?_)
          (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => Equiv.symm_apply_apply _ _)
        · simpa using hidx
        · simpa using hx
      exact cappedVerifyScan_isSome_of_mem hsplit sys
        (fun x => decide (n₂ + 1 ≤ lptwyVotes hsplit d sys ω x)) hsolStar
        (decide_eq_true hω) (List.finRange (2 ^ n₁)) B (List.mem_finRange _) (by omega)
  -- Combine exact `1 / 2` true-solution voting with Markov's `1 / 8` budget-overflow bound.
  have hmarkov := card_lptwyFalsePosCount_ge_le hsplit hn₂_le_n₁ hdeg
  have htrue := card_votes_true_sol_exact hsplit hdeg hsolStar
  change 3 * Fintype.card (LptwyRoundRand n₂ m) ≤
    8 * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => lptwyDecide d sys ω = true)
  finset_card

end DetectionCounting

end LptwyInternal

/-! ### Public `PMF` Distributions and Amplification Headlines -/

section PublicPMF

open LptwyInternal

variable {n m d : ℕ}

/-- Probability distribution of one LPTWY round under uniform randomness. -/
noncomputable def lptwyPMF (d : ℕ) (sys : F2PolySystem n m) : PMF Bool :=
  (PMF.uniformOfFintype (LptwyRoundRand (lptwyBlock n d) m)).map (lptwyDecide d sys)

/-- Definitional equation for `lptwyPMF` in terms of `LptwyRoundRand` and `lptwyDecide`. -/
theorem LptwyInternal.lptwyPMF_def (d : ℕ) (sys : F2PolySystem n m) :
    lptwyPMF d sys =
      (PMF.uniformOfFintype (LptwyRoundRand (lptwyBlock n d) m)).map (lptwyDecide d sys) := by
  rfl

/-- **`k`-fold amplified LPTWY distribution:** runs `k` independent LPTWY rounds and accepts iff
at least one round finds a verified solution. -/
noncomputable def lptwyAmplifiedPMF (k d : ℕ) (sys : F2PolySystem n m) : PMF Bool :=
  (PMF.uniformOfFintype (Fin k → LptwyRoundRand (lptwyBlock n d) m)).map
    fun ωs => decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true)

/-- **Zero false positives under `k`-fold amplification:** unsatisfiable systems are rejected with
probability `1`. -/
theorem lptwyAmplifiedPMF_false_of_not_satisfiable (k : ℕ)
    {sys : F2PolySystem n m} (hunsat : ¬ sys.IsSatisfiable) :
    lptwyAmplifiedPMF k d sys = PMF.pure false := by
  have hconst : (fun ωs : Fin k → LptwyRoundRand (lptwyBlock n d) m =>
      decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true)) = Function.const _ false := by
    funext ωs
    rw [Function.const_apply, decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    unfold lptwyDecide at hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hj
    exact hunsat ⟨z, lptwyFind_sound sys (ωs j) hz⟩
  rw [lptwyAmplifiedPMF, hconst, PMF.map_const]

/-- **Exponential error amplification:** running `k` independent LPTWY rounds on a satisfiable
degree-`≤ d` system fails with probability at most `(5 / 8) ^ k`. -/
private theorem lptwyAmplifiedPMF_false_le_of_satisfiable (k : ℕ)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    lptwyAmplifiedPMF k d sys false ≤ (5 / 8 : ℝ≥0∞) ^ k := by
  have hgood := LptwyInternal.card_lptwyDecide_true_ge_of_satisfiable hdeg hsat
  set bad := Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
    lptwyDecide d sys ω = false
  have hbad_add :
      #(Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
        lptwyDecide d sys ω = true) + #bad =
      Fintype.card (LptwyRoundRand (lptwyBlock n d) m) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (LptwyRoundRand (lptwyBlock n d) m)))
      (p := fun ω => lptwyDecide d sys ω = true)
    have hbad_eq : bad = Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
        ¬(lptwyDecide d sys ω = true) := by
      ext ω
      simp [bad]
    rw [← hbad_eq, Finset.card_univ] at htot
    exact htot
  have h8bad : 8 * #bad ≤ 5 * Fintype.card (LptwyRoundRand (lptwyBlock n d) m) := by omega
  have hpow_bad : (#bad) ^ k * 8 ^ k ≤
      5 ^ k * (Fintype.card (LptwyRoundRand (lptwyBlock n d) m)) ^ k := by
    rw [mul_comm _ (8 ^ k), ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h8bad k
  have hfilt_k :
      #(Finset.univ.filter fun ωs : Fin k → LptwyRoundRand (lptwyBlock n d) m =>
        decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true) = false) = (#bad) ^ k := by
    have heq :
        (Finset.univ.filter fun ωs : Fin k → LptwyRoundRand (lptwyBlock n d) m =>
          decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true) = false) =
        Fintype.piFinset fun _ : Fin k => bad := by
      ext ωs
      simp [bad]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_k : Fintype.card (Fin k → LptwyRoundRand (lptwyBlock n d) m) =
      (Fintype.card (LptwyRoundRand (lptwyBlock n d) m)) ^ k := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [lptwyAmplifiedPMF, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := false), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    hfilt_k, hcard_k]
  have hdiv58 : ((5 / 8 : ℝ≥0∞) ^ k) = ((5 ^ k : ℕ) : ℝ≥0∞) / ((8 ^ k : ℕ) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hdiv58]
  exact LptwyInternal.ennreal_div_le_div_of_mul_le (pow_ne_zero k Fintype.card_ne_zero)
    (by positivity) hpow_bad

/-- Acceptance probability of `k`-fold amplified LPTWY is at least `1 - (5 / 8) ^ k`. -/
theorem lptwyAmplifiedPMF_true_ge_of_satisfiable (k : ℕ)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    1 - (5 / 8 : ℝ≥0∞) ^ k ≤ lptwyAmplifiedPMF k d sys true := by
  have hsum : lptwyAmplifiedPMF k d sys true + lptwyAmplifiedPMF k d sys false = 1 := by
    have h := (lptwyAmplifiedPMF k d sys).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact h
  have hfalse := lptwyAmplifiedPMF_false_le_of_satisfiable k hdeg hsat
  rw [tsub_le_iff_right, ← hsum]
  exact add_le_add le_rfl hfalse

/-- Definitional equation for `lptwyAmplifiedPMF` in terms of `LptwyRoundRand` and `lptwyDecide`. -/
theorem LptwyInternal.lptwyAmplifiedPMF_def (k d : ℕ) (sys : F2PolySystem n m) :
    lptwyAmplifiedPMF k d sys =
      (PMF.uniformOfFintype (Fin k → LptwyRoundRand (lptwyBlock n d) m)).map
        fun ωs => decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true) := by
  rfl

/-- With `2 * k` independent rounds, LPTWY achieves failure probability at most `2 ^ (-k)`
(acceptance probability at least `1 - 2 ^ (-k)`), since `(5 / 8) ^ 2 = 25 / 64 ≤ 1 / 2`. -/
theorem LptwyInternal.lptwyAmplifiedPMF_two_mul_ge_of_satisfiable (k : ℕ)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    1 - (2⁻¹ : ℝ≥0∞) ^ k ≤ lptwyAmplifiedPMF (2 * k) d sys true := by
  have hsq : ((5 / 8 : ℝ≥0∞) ^ 2) ≤ 2⁻¹ := by
    have hdiv58 : ((5 / 8 : ℝ≥0∞) ^ 2) = ((25 : ℕ) : ℝ≥0∞) / ((64 : ℕ) : ℝ≥0∞) := by
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
      norm_num
    have hhalf : (2⁻¹ : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) := by
      simp only [Nat.cast_one, Nat.cast_ofNat, one_div]
    rw [hdiv58, hhalf]
    exact LptwyInternal.ennreal_div_le_div_of_mul_le (by decide) (by decide) (by decide)
  have hpow : (5 / 8 : ℝ≥0∞) ^ (2 * k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left hsq k
  exact (tsub_le_tsub_left hpow 1).trans
    (lptwyAmplifiedPMF_true_ge_of_satisfiable (2 * k) hdeg hsat)

end PublicPMF

end Cslib.Algorithms.SAT
