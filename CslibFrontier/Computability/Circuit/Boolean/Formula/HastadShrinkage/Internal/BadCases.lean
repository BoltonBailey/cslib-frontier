/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.SizeTail
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Internal.Common
import Mathlib.Data.Nat.Choose.Cast

/-!
# Nine-Case Excess-Size Decomposition and Bad-Case Bounds (Lemmas 7.3–7.4)

Internal excess-size (`E2`) infrastructure for Håstad's `p²` De Morgan formula shrinkage proof
[Hastad1998, Lemmas 7.3–7.4, author's PDF pp. 11–13]: the pointwise nine-case decomposition,
Håstad's Lemma 7.4 (Case 4), Håstad's Lemma 7.3 (Case 3), and the combined small-`q` conjunction
recurrence `E2_and_le_small_q_left`.

## Main definitions

- `Cslib.Circuits.Formula.Hastad.Internal.E2`: expected excess size `E[L₂(φ|_ρ)]` under `R_p`,
  where `L₂(φ|_ρ)` equals `L(φ|_ρ)` when `L(φ|_ρ) ≥ 2` and `0` otherwise.

## Main results

- `Cslib.Circuits.Formula.Hastad.Internal.rpExpect_leafSize_eq_E2_add_Cset`:
  `E[L(φ|_ρ)] = E2 p φ + Pr[L(φ|_ρ) = 1]`.
- `Cslib.Circuits.Formula.Hastad.Internal.E2_and_le_add_two`: crude subadditivity
  `E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ + 2`.
- `Cslib.Circuits.Formula.Hastad.Internal.E2_and_le_small_q_left`: combined nine-case +
  Lemmas 6.1, 7.3, and 7.4 bound for conjunctions under `2 q √(L₁ log₂ L₁) ≤ 1`.

## References

- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Formula.Hastad.Internal

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Circuits.Formula.Hastad
open Finset Function

variable {n : ℕ}

/-- `L₂(m)`: equals `m` when `m ≥ 2` and `0` otherwise. -/
private def cutTwo : ℕ → ℕ
  | 0 | 1 => 0
  | m => m

private theorem cutTwo_zero : cutTwo 0 = 0 := rfl
private theorem cutTwo_one : cutTwo 1 = 0 := rfl
private theorem cutTwo_add_two (m : ℕ) : cutTwo (m + 2) = m + 2 := rfl

private theorem cutTwo_le : ∀ m, cutTwo m ≤ m
  | 0 | 1 => Nat.zero_le _
  | _ + 2 => le_rfl

private theorem cutTwo_eq_self : ∀ {m}, 2 ≤ m → cutTwo m = m
  | 0, h | 1, h => absurd h (by decide)
  | _ + 2, _ => rfl

/-- `E[L₂(φ|_ρ)]` under `R_p`. -/
noncomputable def E2 (p : ℝ) (φ : DMFormula n) : ℝ :=
  rpExpect p fun ρ => (cutTwo (simplifyRestrict ρ φ).leafSize : ℝ)

/-- Duality invariance of expected excess size. -/
theorem E2_dual (p : ℝ) (φ : DMFormula n) : E2 p φ.dual = E2 p φ :=
  congrArg (rpExpect p) (funext fun ρ => by rw [simplifyRestrict_dual, DMFormula.leafSize_dual])

/-- Commutativity of expected excess size on conjunctions. -/
theorem E2_and_comm (p : ℝ) (φ₁ φ₂ : DMFormula n) : E2 p (φ₁.and φ₂) = E2 p (φ₂.and φ₁) :=
  congrArg (rpExpect p) (funext fun ρ => by rw [simplifyRestrict_and_comm_leafSize])

/-- Expected excess size of a constant formula is zero. -/
theorem E2_const {p : ℝ} (b : Bool) : E2 p (.const b : DMFormula n) = 0 := by
  refine (congrArg (rpExpect p) (funext fun ρ => ?_)).trans (rpExpect_const p 0)
  simp only [simplifyRestrict_const, DMFormula.leafSize_const, cutTwo_zero, Nat.cast_zero]

/-- Expected excess size of a single literal is zero. -/
theorem E2_lit {p : ℝ} (i : Fin n) (neg : Bool) : E2 p (.lit i neg) = 0 := by
  refine (congrArg (rpExpect p) (funext fun ρ => ?_)).trans (rpExpect_const p 0)
  rw [simplifyRestrict_lit]
  cases ρ i <;> exact Nat.cast_zero

/-- Decomposition `E[L(φ|_ρ)] = E[L₂(φ|_ρ)] + Pr[L(φ|_ρ) = 1]`. -/
theorem rpExpect_leafSize_eq_E2_add_Cset (p : ℝ) (φ : DMFormula n) :
    rpExpect p (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      E2 p φ + rpProb p (Cset φ Finset.univ) := by
  rw [E2, ← rpExpect_indicator, ← rpExpect_add]
  refine congrArg (rpExpect p) (funext fun ρ => ?_)
  simp only [Cset, mem_filter, mem_univ, true_and]
  match (simplifyRestrict ρ φ).leafSize with
  | 0 => simp only [cutTwo_zero, Nat.cast_zero, zero_ne_one, ↓reduceIte, add_zero]
  | 1 => simp only [cutTwo_one, Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_add]
  | _ + 2 => simp only [cutTwo_add_two, Nat.reduceEqDiff, ↓reduceIte, add_zero]

section NineCase

/-- Case 3: `φ₁|_ρ` is a literal `x_i^d`, `L(φ₂|_ρ) = 1`, and `x_i ∉ vars(φ₂|_ρ)`. -/
private def case3 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      (simplifyRestrict ρ φ₂).leafSize = 1 ∧ i ∉ (simplifyRestrict ρ φ₂).vars

/-- Case 4: `φ₁|_ρ` is a literal `x_i^d`, `L(φ₂|_ρ) ≥ 2`, and `x_i ∉ vars(φ₂|_ρ)`. -/
private def case4 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ i ∉ (simplifyRestrict ρ φ₂).vars

/-- Case 5: `L(φ₁|_ρ) ≥ 2`, `φ₂|_ρ` is a literal `x_j^d`, and `x_j ∉ vars(φ₁|_ρ)`. -/
private def case5 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    2 ≤ (simplifyRestrict ρ φ₁).leafSize ∧
      ∃ j neg, simplifyRestrict ρ φ₂ = .lit j neg ∧ j ∉ (simplifyRestrict ρ φ₁).vars

/-- Case 6: `φ₁|_ρ = false` while `L(φ₂|_ρ) ≥ 2`. -/
private def case6 (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ =>
    simplifyRestrict ρ φ₁ = .const false ∧ 2 ≤ (simplifyRestrict ρ φ₂).leafSize

/-- Crude subadditivity: `E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ + 2`. -/
theorem E2_and_le_add_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ₁ φ₂ : DMFormula n) : E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ + 2 := by
  rw [E2, E2, E2, ← rpExpect_const p 2, ← rpExpect_add, ← rpExpect_add]
  refine rpExpect_mono hp0 hp1 fun ρ => ?_
  have h1 : ∀ m, m ≤ cutTwo m + 1 := fun | 0 => Nat.zero_le _ | 1 => le_rfl | _ + 2 => Nat.le_succ _
  have hle : cutTwo (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤
      cutTwo (simplifyRestrict ρ φ₁).leafSize + cutTwo (simplifyRestrict ρ φ₂).leafSize + 2 :=
    (cutTwo_le _).trans <| (leafSize_simplifyRestrict_and_le ρ φ₁ φ₂).trans <|
      (Nat.add_le_add (h1 _) (h1 _)).trans_eq (Nat.add_add_add_comm _ 1 _ 1)
  simpa only [Nat.cast_add, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).mpr hle

private theorem cutTwo_and_le_of_lit_mem_vars {φ₁ φ₂ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) (hi : i ∈ (simplifyRestrict ρ φ₂).vars) :
    cutTwo (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ cutTwo (simplifyRestrict ρ φ₂).leafSize := by
  have hlt := leafSize_simplifyRestrict_single_lt_of_mem_vars hi (!neg)
  have hnc := isConstOrNoConst_simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂)
  rw [simplifyRestrict_and_lit_nonconst h1 fun _ h =>
    notMem_empty i (Eq.mp (congrArg (i ∈ ·.vars) h) hi)]
  cases hres : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
  | const c => cases c <;> exact Nat.zero_le _
  | lit _ _ | and _ _ | or _ _ =>
    rw [hres] at hlt hnc
    have h1' := (hnc.elim (fun ⟨_, h⟩ => nomatch h) id).one_le_leafSize
    rw [cutTwo_eq_self (Nat.lt_of_le_of_lt h1' hlt)]
    exact (cutTwo_le _).trans ((Nat.add_comm 1 _).trans_le (Nat.succ_le_of_lt hlt))

private theorem E2_and_le_nine_cases {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ₁ φ₂ : DMFormula n) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      2 * rpProb p (case3 φ₁ φ₂) + rpProb p (case4 φ₁ φ₂) +
      rpProb p (case5 φ₁ φ₂) - 2 * rpProb p (case6 φ₁ φ₂) := by
  refine le_sub_iff_add_le.mpr ?_
  simp only [E2, ← rpExpect_indicator, ← rpExpect_const_mul, ← rpExpect_add]
  refine rpExpect_mono hp0 hp1 fun ρ => ?_
  suffices h : cutTwo (simplifyRestrict ρ (φ₁.and φ₂)).leafSize +
      2 * (if ρ ∈ case6 φ₁ φ₂ then 1 else 0) ≤
      cutTwo (simplifyRestrict ρ φ₁).leafSize + cutTwo (simplifyRestrict ρ φ₂).leafSize +
        2 * (if ρ ∈ case3 φ₁ φ₂ then 1 else 0) + (if ρ ∈ case4 φ₁ φ₂ then 1 else 0) +
        (if ρ ∈ case5 φ₁ φ₂ then 1 else 0) by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] using Nat.cast_le (α := ℝ).mpr h
  have hR2 {x u c d : ℕ} (h : x ≤ u) : x ≤ u + c + d :=
    (h.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hR {x u c d e : ℕ} (h : x ≤ u) : x ≤ u + c + d + e := Nat.le_add_right_of_le (hR2 h)
  match ha : (simplifyRestrict ρ φ₁).leafSize with
  | 0 =>
    obtain ⟨_ | _, h1⟩ := (isConstOrNoConst_simplifyRestrict ρ φ₁).leafSize_eq_zero_iff.mp ha
    all_goals rw [simplifyRestrict_and, h1]
    · by_cases h6 : ρ ∈ case6 φ₁ φ₂
      · simpa only [h6, ↓reduceIte, DMFormula.leafSize_const, cutTwo_zero, Nat.zero_add, mul_one,
          cutTwo_eq_self (mem_filter.mp h6).2.2] using hR (mem_filter.mp h6).2.2
      · simpa only [h6, ↓reduceIte, mul_zero, add_zero, DMFormula.leafSize_const,
          cutTwo_zero] using Nat.zero_le _
    · simpa only [show ρ ∉ case6 φ₁ φ₂ from fun h => (nomatch h1.symm.trans (mem_filter.mp h).2.1),
        ↓reduceIte, mul_zero, add_zero] using hR (Nat.le_add_left _ _)
  | a' + 1 =>
    simp only [show ρ ∉ case6 φ₁ φ₂ from fun h =>
      Nat.succ_ne_zero a' (ha.symm.trans (congrArg DMFormula.leafSize (mem_filter.mp h).2.1)),
      ↓reduceIte, mul_zero, add_zero]
    exact match a', ha, hb : (simplifyRestrict ρ φ₂).leafSize,
        ha ▸ leafSize_simplifyRestrict_and_le ρ φ₁ φ₂ with
    | 0, _, 0, hle =>
      match (simplifyRestrict ρ (φ₁.and φ₂)).leafSize, hle with
      | 0, _ | 1, _ => Nat.zero_le _
      | k + 2, hle => absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero k)
    | 0, ha, m + 1, hle => by
      obtain ⟨i, neg, h1⟩ := (isConstOrNoConst_simplifyRestrict ρ φ₁).eq_lit_of_leafSize_eq_one ha
      by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
      · exact hR (Nat.le_add_left_of_le
          ((cutTwo_and_le_of_lit_mem_vars h1 hi).trans_eq (congrArg cutTwo hb)))
      · cases m with
        | zero =>
          simpa only [show ρ ∈ case3 φ₁ φ₂ from mem_filter.mpr ⟨mem_univ _, i, neg, h1, hb, hi⟩,
            ↓reduceIte, mul_one] using hR2 (((cutTwo_le _).trans hle).trans (Nat.le_add_left 2 _))
        | succ k =>
          simpa only [show ρ ∈ case4 φ₁ φ₂ from mem_filter.mpr ⟨mem_univ _, i, neg, h1,
              hb ▸ Nat.le_add_left 2 k, hi⟩, ↓reduceIte, cutTwo_add_two] using
            Nat.le_add_right_of_le <| ((cutTwo_le _).trans hle).trans <| (Nat.add_comm 1 _).trans_le
              <| Nat.add_le_add_right (Nat.le_add_right_of_le (Nat.le_add_left _ _)) 1
    | _ + 1, _, 0, hle | _ + 1, _, _ + 2, hle => by
      simpa only [cutTwo_zero, cutTwo_add_two] using hR ((cutTwo_le _).trans hle)
    | a'' + 1, ha, 1, hle => by
      obtain ⟨j, neg, h2⟩ := (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one hb
      by_cases hj : j ∈ (simplifyRestrict ρ φ₁).vars
      · exact hR (Nat.le_add_right_of_le ((simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂ ▸
          cutTwo_and_le_of_lit_mem_vars h2 hj).trans_eq (congrArg cutTwo ha)))
      · simpa only [show ρ ∈ case5 φ₁ φ₂ from mem_filter.mpr ⟨mem_univ _,
            ha ▸ Nat.le_add_left 2 a'', j, neg, h2, hj⟩, ↓reduceIte, cutTwo_add_two] using
          ((cutTwo_le _).trans hle).trans (Nat.add_le_add_right (hR2 (Nat.le_add_right _ _)) 1)

end NineCase

section Case4AndCase3

private theorem simplifyRestrict_update_of_free_not_mem_vars {ρ : PartialAssignment (Fin n)}
    {φ : DMFormula n} {i : Fin n} (hi_free : ρ i = none)
    (hnotin : i ∉ (simplifyRestrict ρ φ).vars) (b : Bool) :
    simplifyRestrict (update ρ i (some b)) φ = simplifyRestrict ρ φ := by
  rw [← union_single_eq_update hi_free, ← simplifyRestrict_simplifyRestrict φ]
  exact simplifyRestrict_single_of_not_mem_vars b hnotin

private theorem simplifyRestrict_update_eq_const_false {ρ : PartialAssignment (Fin n)}
    {φ : DMFormula n} {i : Fin n} {neg : Bool}
    (hlit : simplifyRestrict ρ φ = .lit i neg) :
    simplifyRestrict (update ρ i (some neg)) φ = .const false := by
  rw [simplifyRestrict_of_extends ((PartialAssignment.Extends.refl _).update_some
    (PartialAssignment.mem_free.mpr (eq_none_of_simplifyRestrict_eq_lit hlit)) neg) φ,
    hlit, simplifyRestrict_lit, update_self]
  exact congrArg DMFormula.const (bne_self_eq_false neg)

private theorem rpProb_lit_not_mem_vars_le_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ₁ φ₂ : DMFormula n} (Q : PartialAssignment (Fin n) → Prop) [DecidablePred Q] :
    rpProb p (Finset.univ.filter fun ρ => ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
        Q ρ ∧ i ∉ (simplifyRestrict ρ φ₂).vars) ≤
      ∑ j : φ₁.Leaf, rpProb p ((Cj φ₁ Finset.univ j).filter fun ρ =>
        Q ρ ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars) := by
  refine (rpProb_mono hp0 hp1 fun ρ hρ => ?_).trans (rpProb_biUnion_le hp0 hp1 univ _)
  obtain ⟨i, neg, hlit, hQ, hnotin⟩ := (mem_filter.mp hρ).2
  obtain ⟨j, hj⟩ :=
    mem_Cset_exists_leaf (mem_filter.mpr ⟨mem_univ ρ, congrArg DMFormula.leafSize hlit⟩)
  have hji : j.var = i := (DMFormula.lit.inj (hlit.symm.trans (mem_filter.mp hj).2.1)).1.symm
  exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hj, hQ, hji ▸ hnotin⟩⟩

/-- Shared leaf-splitting inequality underlying both Håstad Lemma 7.4 (Case 4) and Lemma 7.3
(Case 3): split leaves into "small" (`≤ c` each) and "large" (charged against `T` via `Aj`/`Bj`). -/
private theorem rpProb_le_of_leaf_split {p c s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (hs : 0 ≤ s) {φ₁ : DMFormula n}
    {E T : Finset (PartialAssignment (Fin n))}
    (Ej : φ₁.Leaf → Finset (PartialAssignment (Fin n)))
    (α : PartialAssignment (Fin n) → PartialAssignment (Fin n))
    (smallP : φ₁.Leaf → Prop)
    (hcov : rpProb p E ≤ ∑ j : φ₁.Leaf, rpProb p (Ej j))
    (hsmall : ∀ j, smallP j → rpProb p (Ej j) ≤ c)
    (hlarge : ∀ j, ¬ smallP j → rpProb p (Ej j) ≤
      s * (rpProb p (T.filter fun σ => α σ ∈ Aj φ₁ Finset.univ j) *
        rpProb p (Bj φ₁ Finset.univ j))) :
    rpProb p E ≤ c * (φ₁.leafSize : ℝ) + s * rpProb p T := by
  classical
  refine hcov.trans <| (sum_filter_add_sum_filter_not univ smallP _).symm.trans_le <|
    add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ c fun j hj => hsmall j (mem_filter.mp hj).2).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (φ₁.card_leaf ▸ card_le_univ _)) hc
  · refine (sum_le_sum fun j hj => hlarge j (mem_filter.mp hj).2).trans <|
      (mul_sum ..).symm.trans_le <| mul_le_mul_of_nonneg_left ?_ hs
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg (rpProb_nonneg hp0 hp1 _) (rpProb_nonneg hp0 hp1 _)).trans <|
      (sum_rpProb_filter_Aj_mul_Bj_le hp0 hp1 φ₁ univ T α).trans <|
      mul_le_of_le_one_right (rpProb_nonneg hp0 hp1 _) (rpProb_le_one hp0 hp1 _)

/-- **Håstad (1998) Lemma 7.4:** `Pr[Case 4] ≤ q² L₁ + Pr[Case 6]`. -/
private theorem rpProb_case4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {φ₁ φ₂ : DMFormula n} :
    rpProb p (case4 φ₁ φ₂) ≤ (qParam p) ^ 2 * (φ₁.leafSize : ℝ) + rpProb p (case6 φ₁ φ₂) := by
  refine (rpProb_le_of_leaf_split (c := (qParam p) ^ 2) (s := 1) hp0 hp1.le (sq_nonneg _)
    zero_le_one (E := case4 φ₁ φ₂) (T := case6 φ₁ φ₂)
    (fun j => (Cj φ₁ Finset.univ j).filter fun ρ =>
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars) id
    (fun j => rpProb p (Bj φ₁ Finset.univ j) ≤ qParam p)
    (rpProb_lit_not_mem_vars_le_sum hp0 hp1.le fun ρ => 2 ≤ (simplifyRestrict ρ φ₂).leafSize)
    (fun j hb => (rpProb_mono hp0 hp1.le (filter_subset _ _)).trans <|
      (rpProb_Cj_le_qParam_mul_Bj hp0 hp1 isFilter_univ j).trans <|
      (mul_le_mul_of_nonneg_left hb (qParam_nonneg hp0 hp1)).trans_eq (sq _).symm)
    fun j hbig => ?_).trans_eq (by rw [one_mul])
  refine (rpProb_le_qParam_mul_of_update hp0 hp1 j.var
    (T := (case6 φ₁ φ₂).filter fun σ => id σ ∈ Aj φ₁ Finset.univ j) j.neg
    (fun _ hρ => eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hρ).1).2.1)
    fun ρ hρ => ?_).trans <| (mul_le_mul_of_nonneg_right (not_le.mp hbig).le
      (rpProb_nonneg hp0 hp1.le _)).trans_eq (by rw [one_mul, mul_comm])
  rcases mem_filter.mp hρ with ⟨hCj, hs2, hnotin⟩
  rcases mem_filter.mp hCj with ⟨_, hlit, hL, _⟩
  have hsr1 := simplifyRestrict_update_eq_const_false hlit
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1,
    simplifyRestrict_update_of_free_not_mem_vars (eq_none_of_simplifyRestrict_eq_lit hlit)
      hnotin j.neg ▸ hs2⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1⟩, hL⟩⟩

private def case3j (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Cj φ₁ Finset.univ j).filter fun ρ =>
    (simplifyRestrict ρ φ₂).leafSize = 1 ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars

private def EjSet (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool) :
    Finset (PartialAssignment (Fin n)) :=
  (case3j φ₁ φ₂ j).filter fun ρ => ∃ k, simplifyRestrict ρ φ₂ = .lit k neg₂

private def UjSet (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool) :
    Finset (PartialAssignment (Fin n)) :=
  (Cj φ₁ Finset.univ j).filter fun π => simplifyRestrict π φ₂ = .const (!neg₂)

private def CritSet (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool)
    (π : PartialAssignment (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    π k = some true ∧ update π k none ∈ EjSet φ₁ φ₂ j neg₂ ∧
      simplifyRestrict (update π k none) φ₂ = .lit k neg₂

private def CritPairs (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool)
    (π : PartialAssignment (Fin n)) : Finset (Fin n × Fin n) :=
  (CritSet φ₁ φ₂ j neg₂ π ×ˢ CritSet φ₁ φ₂ j neg₂ π).filter fun r => r.1 < r.2

private def Triples (φ₁ φ₂ : DMFormula n) (j : φ₁.Leaf) (neg₂ : Bool) :
    Finset (Σ _ : PartialAssignment (Fin n), Fin n × Fin n) :=
  (UjSet φ₁ φ₂ j neg₂).sigma (CritPairs φ₁ φ₂ j neg₂)

private def critVars2 (φ₂ : DMFormula n) (σ : PartialAssignment (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    σ k = none ∧ (simplifyRestrict (update σ k (some true)) φ₂).leafSize = 1

private def goodSigmas (φ₁ φ₂ : DMFormula n) : Finset (PartialAssignment (Fin n)) :=
  (case6 φ₁ φ₂ ∪ sizeGe φ₁ 2).filter fun σ => (critVars2 φ₂ σ).card = 2

private def alphaCrit (φ₂ : DMFormula n) (σ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin n) :=
  if h : (critVars2 φ₂ σ).Nonempty then update σ ((critVars2 φ₂ σ).min' h) (some true) else σ

private def makeSigma {φ₁ : DMFormula n} (j : φ₁.Leaf) (π : PartialAssignment (Fin n))
    (k₁ k₂ : Fin n) : PartialAssignment (Fin n) :=
  update (update (update π k₁ none) k₂ none) j.var (some j.neg)

private theorem update_restore {f : PartialAssignment (Fin n)} {k : Fin n} {v w : Option Bool}
    (hk : f k = v) : update (update f k w) k v = f := by
  rw [update_idem, ← hk, update_eq_self]

private theorem sum_card_eq_sum_sigma {α β : Type*} (S : Finset α)
    (F : α → Finset β) (w : α → ℝ) :
    ∑ a ∈ S, w a * ((F a).card : ℝ) = ∑ x ∈ S.sigma F, w x.1 := by
  rw [sum_sigma]
  exact sum_congr rfl fun _ _ => by simp only [sum_const, nsmul_eq_mul, mul_comm]

private theorem rpWeight_update_none {p : ℝ} (hp1 : p ≠ 1) {π : PartialAssignment (Fin n)}
    {k : Fin n} {b : Bool} (hk : π k = some b) :
    rpWeight p (update π k none) = qParam p * rpWeight p π := by
  have h := rpWeight_eq_mul_update_some hp1 (update_self k none π) b
  rwa [update_restore hk] at h

private theorem case3j_to_Uj_crit {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {ρ : PartialAssignment (Fin n)} (hρ : ρ ∈ EjSet φ₁ φ₂ j neg₂) :
    ∃ k : Fin n, simplifyRestrict ρ φ₂ = .lit k neg₂ ∧
      update ρ k (some true) ∈ UjSet φ₁ φ₂ j neg₂ ∧
      k ∈ CritSet φ₁ φ₂ j neg₂ (update ρ k (some true)) := by
  rcases mem_filter.mp hρ with ⟨h3j, k, hk_lit⟩
  rcases mem_filter.mp h3j with ⟨hCj, _, hnotin⟩
  rcases mem_filter.mp hCj with ⟨_, hlit1, hL, hR⟩
  have hk_free := eq_none_of_simplifyRestrict_eq_lit hk_lit
  have hkj : k ≠ j.var := fun h => hnotin (hk_lit ▸ mem_singleton.mpr h.symm)
  have hext := (PartialAssignment.Extends.refl _).update_some
    (PartialAssignment.mem_free.mpr hk_free) true
  have hsr1 : simplifyRestrict (update ρ k (some true)) φ₁ = .lit j.var j.neg := by
    rw [simplifyRestrict_of_extends hext φ₁, hlit1, simplifyRestrict_lit,
      update_of_ne hkj.symm, eq_none_of_simplifyRestrict_eq_lit hlit1]
  have hfill (b : Bool) :
      PartialAssignment.fill (update (update ρ k (some true)) j.var (some b)) (fun _ => true) =
      PartialAssignment.fill (update ρ j.var (some b)) (fun _ => true) := by
    rw [update_comm hkj, PartialAssignment.fill_update, update_eq_self_iff,
      PartialAssignment.fill_of_eq_none (by rw [update_of_ne hkj, hk_free])]
  refine ⟨k, hk_lit, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, congrArg DMFormula.leafSize hsr1⟩, hsr1, (hfill _).symm ▸ hL,
      (hfill _).symm ▸ hR⟩, ?_⟩, mem_filter.mpr ⟨mem_univ k, update_self ..,
      (update_restore (w := some true) hk_free).symm ▸ hρ,
      (update_restore (w := some true) hk_free).symm ▸ hk_lit⟩⟩
  rw [simplifyRestrict_of_extends hext φ₂, hk_lit, simplifyRestrict_lit, update_self]
  exact congrArg DMFormula.const (Bool.true_bne neg₂)

private theorem rpProb_Ej_eq_sum_crit {p : ℝ} (hp1 : p < 1) {φ₁ φ₂ : DMFormula n}
    (j : φ₁.Leaf) (neg₂ : Bool) :
    rpProb p (EjSet φ₁ φ₂ j neg₂) =
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) := by
  rw [sum_card_eq_sum_sigma]
  refine Finset.sum_bij' (fun ρ hρ => ⟨update ρ (case3j_to_Uj_crit hρ).choose (some true),
      (case3j_to_Uj_crit hρ).choose⟩) (fun x _ => update x.1 x.2 none)
    (fun _ hρ => mem_sigma.mpr ⟨(case3j_to_Uj_crit hρ).choose_spec.2.1,
      (case3j_to_Uj_crit hρ).choose_spec.2.2⟩)
    (fun _ hx => (mem_filter.mp (mem_sigma.mp hx).2).2.2.1)
    (fun _ hρ => update_restore (eq_none_of_simplifyRestrict_eq_lit
      (case3j_to_Uj_crit hρ).choose_spec.1))
    (fun x hx => by
      rcases (mem_filter.mp (mem_sigma.mp hx).2).2 with ⟨hx1, hxE, hxlit⟩
      have hk := (DMFormula.lit.inj ((case3j_to_Uj_crit hxE).choose_spec.1.symm.trans hxlit)).1
      exact Sigma.ext (hk.symm ▸ update_restore hx1) (heq_of_eq hk))
    (fun _ hρ => rpWeight_eq_mul_update_some hp1.ne
      (eq_none_of_simplifyRestrict_eq_lit (case3j_to_Uj_crit hρ).choose_spec.1) true)

private theorem two_mul_case3j_le_sum_pairs {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    (hmb : 20 * qParam p * rpProb p (Cj φ₁ Finset.univ j) <
      rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j))
    (hm_pos : 0 < rpProb p (case3j φ₁ φ₂ j)) (hb_pos : 0 < rpProb p (Bj φ₁ Finset.univ j))
    (hc_pos : 0 < rpProb p (Cj φ₁ Finset.univ j))
    (hX_lo : rpProb p (case3j φ₁ φ₂ j) / 2 ≤ rpProb p (EjSet φ₁ φ₂ j neg₂))
    (hEj_eq : rpProb p (EjSet φ₁ φ₂ j neg₂) =
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ)) :
    2 * rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Bj φ₁ Finset.univ j) *
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritPairs φ₁ φ₂ j neg₂ π).card : ℝ) := by
  set m := rpProb p (case3j φ₁ φ₂ j)
  set b := rpProb p (Bj φ₁ Finset.univ j)
  set c := rpProb p (Cj φ₁ Finset.univ j)
  set q := qParam p
  set X := rpProb p (EjSet φ₁ φ₂ j neg₂)
  set P := ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
    q * rpWeight p π * ((CritPairs φ₁ φ₂ j neg₂ π).card : ℝ)
  have hq : 0 < q := div_pos (mul_pos zero_lt_two hp0) (sub_pos.mpr hp1)
  have hqw (ρ : PartialAssignment (Fin n)) : 0 ≤ q * rpWeight p ρ :=
    mul_nonneg hq.le (rpWeight_nonneg hp0.le hp1.le ρ)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (UjSet φ₁ φ₂ j neg₂)
    (fun π => Real.sqrt (q * rpWeight p π))
    (fun π => Real.sqrt (q * rpWeight p π) * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ))
  simp only [← mul_assoc, Real.mul_self_sqrt (hqw _), mul_pow, Real.sq_sqrt (hqw _)] at hCS
  have hP_eq : ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
      q * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) ^ 2 = 2 * P + X := by
    rw [hEj_eq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun π _ => by
      rw [CritPairs, card_product_filter_lt, Nat.cast_choose_two]
      ring
  rw [← hEj_eq, ← mul_sum, hP_eq] at hCS
  have h4qc := mul_pos four_pos (mul_pos hq hc_pos)
  have h1 : m ^ 2 ≤ 4 * (q * c * (2 * P + X)) :=
    ((pow_le_pow_left₀ hm_pos.le ((div_le_iff₀' zero_lt_two).mp hX_lo) 2).trans_eq
      (by ring)).trans <| mul_le_mul_of_nonneg_left (hCS.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rpProb_mono hp0.le hp1.le (filter_subset _ _)) hq.le)
        (hP_eq ▸ sum_nonneg fun _ _ => mul_nonneg (hqw _) (sq_nonneg _))) four_pos.le
  have hlt : 4 * (q * c) * (5 * m) < 4 * (q * c) * (2 * (b * P) + m) :=
    ((show 4 * (q * c) * (5 * m) = 20 * q * c * m by ring).trans_lt <|
      (mul_lt_mul_of_pos_right hmb hm_pos).trans_eq (by rw [sq, mul_left_comm, mul_assoc])).trans_le
    <| (mul_le_mul_of_nonneg_left h1 hb_pos.le).trans <|
      (show b * (4 * (q * c * (2 * P + X))) = 4 * (q * c) * (2 * (b * P) + b * X) by ring).trans_le
      <| mul_le_mul_of_nonneg_left (add_le_add le_rfl <|
        (mul_le_mul (rpProb_le_one hp0.le hp1.le _) (rpProb_mono hp0.le hp1.le (filter_subset _ _))
          (rpProb_nonneg hp0.le hp1.le _) zero_le_one).trans_eq (one_mul m)) h4qc.le
  linarith only [lt_of_mul_lt_mul_left hlt h4qc.le]

private theorem makeSigma_symm {φ₁ : DMFormula n} (j : φ₁.Leaf) (π : PartialAssignment (Fin n))
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) : makeSigma j π k₁ k₂ = makeSigma j π k₂ k₁ := by
  rw [makeSigma, makeSigma, update_comm hne]

private theorem mem_Triples_spec {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (ht : ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂) :
    k₁ < k₂ ∧ π j.var = none ∧ j.var ≠ k₁ ∧ j.var ≠ k₂ ∧
      (π k₁ = some true ∧ update π k₁ none ∈ EjSet φ₁ φ₂ j neg₂ ∧
        simplifyRestrict (update π k₁ none) φ₂ = .lit k₁ neg₂) ∧
      (π k₂ = some true ∧ update π k₂ none ∈ EjSet φ₁ φ₂ j neg₂ ∧
        simplifyRestrict (update π k₂ none) φ₂ = .lit k₂ neg₂) := by
  rcases mem_sigma.mp ht with ⟨hπU, hk12⟩
  rcases mem_filter.mp hk12 with ⟨hprod, hlt⟩
  rcases mem_product.mp hprod with ⟨hk₁, hk₂⟩
  have hj := eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hπU).1).2.1
  have hne {k} (hk : π k = some true) : j.var ≠ k :=
    fun h => Option.some_ne_none true (hk.symm.trans ((congrArg π h.symm).trans hj))
  exact ⟨hlt, hj, hne (mem_filter.mp hk₁).2.1, hne (mem_filter.mp hk₂).2.1,
    (mem_filter.mp hk₁).2, (mem_filter.mp hk₂).2⟩

private theorem makeSigma_update_fst {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (hk₁ : π k₁ = some true) (hjk₁ : j.var ≠ k₁) (hjk₂ : j.var ≠ k₂) (hk_ne : k₁ ≠ k₂)
    (hj_free : π j.var = none)
    (hρ2_E : update π k₂ none ∈ EjSet φ₁ φ₂ j neg₂)
    (hρ2_lit : simplifyRestrict (update π k₂ none) φ₂ = .lit k₂ neg₂) :
    simplifyRestrict (update (makeSigma j π k₁ k₂) k₁ (some true)) φ₂ = .lit k₂ neg₂ ∧
      update (makeSigma j π k₁ k₂) k₁ (some true) ∈ Aj φ₁ Finset.univ j := by
  have hup : update (makeSigma j π k₁ k₂) k₁ (some true) =
      update (update π k₂ none) j.var (some j.neg) := by
    rw [makeSigma, update_comm hjk₁, update_comm hk_ne.symm, update_restore hk₁]
  rcases mem_filter.mp (mem_filter.mp hρ2_E).1 with ⟨hCj, _, hnotin⟩
  rcases mem_filter.mp hCj with ⟨_, hlit1, hL, _⟩
  have hsr1 := simplifyRestrict_update_eq_const_false hlit1
  refine ⟨hup ▸ ?_, hup ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1⟩, hL⟩⟩
  rw [simplifyRestrict_update_of_free_not_mem_vars (by rw [update_of_ne hjk₂, hj_free])
    hnotin j.neg, hρ2_lit]

private theorem mem_vars_of_update_single_lit {φ₂ : DMFormula n}
    {σ : PartialAssignment (Fin n)} {k₁ k₂ : Fin n} {neg₂ : Bool} (hfree : σ k₁ = none)
    (hsr : simplifyRestrict (update σ k₁ (some true)) φ₂ = .lit k₂ neg₂) :
    k₂ ∈ (simplifyRestrict σ φ₂).vars := by
  have hs := vars_simplifyRestrict_subset (single k₁ true) (simplifyRestrict σ φ₂)
  rw [simplifyRestrict_simplifyRestrict φ₂, union_single_eq_update hfree, hsr] at hs
  exact hs (mem_singleton_self k₂)

private theorem two_le_leafSize_of_pair_subset_vars {φ : DMFormula n} {k₁ k₂ : Fin n}
    (hk_ne : k₁ ≠ k₂) (h1 : k₁ ∈ φ.vars) (h2 : k₂ ∈ φ.vars) : 2 ≤ φ.leafSize :=
  (card_pair hk_ne ▸ card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2))).trans
    (DMFormula.card_vars_le_leafSize _)

private theorem critVars2_eq_pair {φ₂ : DMFormula n} {σ : PartialAssignment (Fin n)}
    {k₁ k₂ : Fin n} {neg₂ : Bool} (hk_ne : k₁ ≠ k₂)
    (hσ₁ : σ k₁ = none) (hσ₂ : σ k₂ = none)
    (hlit₁ : simplifyRestrict (update σ k₁ (some true)) φ₂ = .lit k₂ neg₂)
    (hlit₂ : simplifyRestrict (update σ k₂ (some true)) φ₂ = .lit k₁ neg₂) :
    critVars2 φ₂ σ = {k₁, k₂} := by
  have hmem {r a b : Fin n} (hr : σ r = none) (hra : r ≠ a) (hrb : r ≠ b) (ha : σ a = none)
      (hlit : simplifyRestrict (update σ a (some true)) φ₂ = .lit b neg₂) :
      b ∈ (simplifyRestrict (update σ r (some true)) φ₂).vars :=
    mem_vars_of_update_single_lit (by rw [update_of_ne hra.symm, ha]) <| by
      rw [update_comm hra, simplifyRestrict_update_of_free_not_mem_vars
        (by rw [update_of_ne hra, hr]) (hlit ▸ mem_singleton.not.mpr hrb) true, hlit]
  ext r
  simp only [critVars2, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun ⟨hr, hsz⟩ => by_contra fun hnot => ?_, ?_⟩
  · rcases not_or.mp hnot with ⟨hr₁, hr₂⟩
    exact absurd (two_le_leafSize_of_pair_subset_vars hk_ne
      (hmem hr hr₂ hr₁ hσ₂ hlit₂) (hmem hr hr₁ hr₂ hσ₁ hlit₁)) (by omega)
  · rintro (rfl | rfl) <;> [exact ⟨hσ₁, hlit₁ ▸ rfl⟩; exact ⟨hσ₂, hlit₂ ▸ rfl⟩]

private theorem makeSigma_props {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (ht : ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂) :
    makeSigma j π k₁ k₂ ∈ goodSigmas φ₁ φ₂ ∧
      critVars2 φ₂ (makeSigma j π k₁ k₂) = {k₁, k₂} ∧
      update (makeSigma j π k₁ k₂) k₁ (some true) ∈ Aj φ₁ Finset.univ j := by
  obtain ⟨hlt, hj_free, hjk₁, hjk₂, ⟨hπk₁, hρ1_E, hρ1_lit⟩, ⟨hπk₂, hρ2_E, hρ2_lit⟩⟩ :=
    mem_Triples_spec ht
  have hk_ne := hlt.ne
  set σ := makeSigma j π k₁ k₂
  have hσ₁ : σ k₁ = none :=
    (update_of_ne hjk₁.symm ..).trans ((update_of_ne hk_ne ..).trans (update_self ..))
  have hσ₂ : σ k₂ = none := (update_of_ne hjk₂.symm ..).trans (update_self ..)
  obtain ⟨hlit₁, hAj₁⟩ := makeSigma_update_fst hπk₁ hjk₁ hjk₂ hk_ne hj_free hρ2_E hρ2_lit
  obtain ⟨hlit₂, hAj₂⟩ := makeSigma_symm j π hk_ne ▸
    makeSigma_update_fst hπk₂ hjk₂ hjk₁ hk_ne.symm hj_free hρ1_E hρ1_lit
  have hcrit := critVars2_eq_pair hlt.ne hσ₁ hσ₂ hlit₁ hlit₂
  refine ⟨mem_filter.mpr ⟨?_, hcrit ▸ card_pair hlt.ne⟩, hcrit, hAj₁⟩
  rcases isConstOrNoConst_simplifyRestrict σ φ₁ with ⟨b, hb⟩ | hσnc
  · cases DMFormula.const.inj ((mem_filter.mp (mem_filter.mp hAj₁).1).2.symm.trans <| by
      rw [simplifyRestrict_of_extends ((PartialAssignment.Extends.refl _).update_some
        (PartialAssignment.mem_free.mpr hσ₁) true) φ₁, hb, simplifyRestrict_const])
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hb, two_le_leafSize_of_pair_subset_vars
      hlt.ne (mem_vars_of_update_single_lit hσ₂ hlit₂) (mem_vars_of_update_single_lit hσ₁ hlit₁)⟩)
  · have hvar {r} (hfr : σ r = none) (hr : update σ r (some true) ∈ Aj φ₁ univ j) :
        r ∈ (simplifyRestrict σ φ₁).vars := by_contra fun hnot =>
      Eq.mp (congrArg DMFormula.NoConst
        ((simplifyRestrict_update_of_free_not_mem_vars hfr hnot true).symm.trans
          (mem_filter.mp (mem_filter.mp hr).1).2)) hσnc
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      two_le_leafSize_of_pair_subset_vars hlt.ne (hvar hσ₁ hAj₁) (hvar hσ₂ hAj₂)⟩)

private theorem makeSigma_rpWeight {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (ht : ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂) :
    rpWeight p (makeSigma j π k₁ k₂) = qParam p * rpWeight p π := by
  obtain ⟨hlt, hj_free, hjk₁, hjk₂, ⟨hπk₁, _⟩, ⟨hπk₂, _⟩⟩ := mem_Triples_spec ht
  have h3 : rpWeight p (update (update π k₁ none) k₂ none) =
      qParam p * rpWeight p (makeSigma j π k₁ k₂) :=
    rpWeight_eq_mul_update_some hp1 (by rw [update_of_ne hjk₂, update_of_ne hjk₁, hj_free]) j.neg
  have hq : qParam p ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hp0) (sub_ne_zero.mpr hp1.symm)
  refine mul_left_cancel₀ hq ?_
  rw [← h3, rpWeight_update_none hp1 (by rw [update_of_ne hlt.ne', hπk₂]),
    rpWeight_update_none hp1 hπk₁]

private theorem makeSigma_injOn {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool} :
    Set.InjOn (fun t : Σ _ : PartialAssignment (Fin n), Fin n × Fin n =>
        makeSigma j t.1 t.2.1 t.2.2) ↑(Triples φ₁ φ₂ j neg₂) := by
  rintro ⟨π₁, k₁, k₂⟩ ht₁ ⟨π₂, l₁, l₂⟩ ht₂ heq
  dsimp only at heq
  have hcrit12 : ({k₁, k₂} : Finset (Fin n)) = {l₁, l₂} :=
    (makeSigma_props ht₁).2.1.symm.trans (heq ▸ (makeSigma_props ht₂).2.1)
  have hlt1 := (mem_Triples_spec ht₁).1
  have hlt2 := (mem_Triples_spec ht₂).1
  have hm {x : Fin n} (hx : x ∈ ({k₁, k₂} : Finset (Fin n))) : x = l₁ ∨ x = l₂ :=
    (mem_insert.mp (hcrit12 ▸ hx)).imp_right mem_singleton.mp
  obtain ⟨rfl, rfl⟩ : k₁ = l₁ ∧ k₂ = l₂ := by
    rcases hm (mem_insert_self k₁ {k₂}) with rfl | rfl <;>
      rcases hm (mem_insert_of_mem (mem_singleton_self k₂)) with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | omega
  have hrec {π} (ht : ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂) :
      update (update (update (makeSigma j π k₁ k₂) j.var none) k₂ (some true)) k₁ (some true) =
        π := by
    obtain ⟨hlt, hj, hjk₁, hjk₂, ⟨hk₁, _⟩, ⟨hk₂, _⟩⟩ := mem_Triples_spec ht
    rw [makeSigma, update_restore (by rw [update_of_ne hjk₂, update_of_ne hjk₁, hj]),
      update_restore (by rw [update_of_ne hlt.ne', hk₂]), update_restore hk₁]
  exact Sigma.ext ((hrec ht₁).symm.trans (heq ▸ hrec ht₂)) HEq.rfl

private theorem rpProb_case3j_large_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf}
    (hmb : 20 * qParam p * rpProb p (Cj φ₁ Finset.univ j) <
      rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j)) :
    2 * rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Bj φ₁ Finset.univ j) *
      rpProb p ((goodSigmas φ₁ φ₂).filter fun σ => alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j) := by
  have hmb_pos : 0 < rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j) :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) (qParam_nonneg hp0.le hp1))
      (rpProb_nonneg hp0.le hp1.le _)) hmb
  have hm_pos := pos_of_mul_pos_left hmb_pos (rpProb_nonneg hp0.le hp1.le _)
  have hb_pos := pos_of_mul_pos_right hmb_pos (rpProb_nonneg hp0.le hp1.le _)
  have hc_pos := lt_of_lt_of_le hm_pos (rpProb_mono hp0.le hp1.le (filter_subset _ _))
  have hsum : rpProb p (case3j φ₁ φ₂ j) ≤
      rpProb p (EjSet φ₁ φ₂ j false) + rpProb p (EjSet φ₁ φ₂ j true) :=
    (rpProb_mono hp0.le hp1.le fun ρ hρ => by
      obtain ⟨k, _ | _, hlit₂⟩ :=
        (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one (mem_filter.mp hρ).2.1
      · exact mem_union_left _ (mem_filter.mpr ⟨hρ, k, hlit₂⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hρ, k, hlit₂⟩)).trans
      (rpProb_union_le hp0.le hp1.le _ _)
  obtain ⟨neg₂, hEj⟩ : ∃ neg₂, rpProb p (case3j φ₁ φ₂ j) / 2 ≤ rpProb p (EjSet φ₁ φ₂ j neg₂) :=
    (le_or_gt _ _).elim (⟨false, ·⟩) fun h =>
      ⟨true, le_of_add_le_add_left ((add_le_add h.le le_rfl).trans <| (add_halves _).trans_le hsum)⟩
  have hS_prob : ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
      qParam p * rpWeight p π * ((CritPairs φ₁ φ₂ j neg₂ π).card : ℝ) =
      rpProb p ((Triples φ₁ φ₂ j neg₂).image fun t => makeSigma j t.1 t.2.1 t.2.2) := by
    rw [sum_card_eq_sum_sigma, ← Triples, rpProb, sum_image makeSigma_injOn]
    exact sum_congr rfl fun ⟨_, _, _⟩ ht => (makeSigma_rpWeight hp0.ne' hp1.ne ht).symm
  refine (hS_prob ▸ two_mul_case3j_le_sum_pairs hp0 hp1 hmb hm_pos hb_pos hc_pos hEj
    (rpProb_Ej_eq_sum_crit hp1 j neg₂)).trans
    (mul_le_mul_of_nonneg_left (rpProb_mono hp0.le hp1.le fun σ hσ => ?_) hb_pos.le)
  rcases mem_image.mp hσ with ⟨⟨π, k₁, k₂⟩, ht, rfl⟩
  obtain ⟨hGood, hcrit, hAj⟩ := makeSigma_props ht
  refine mem_filter.mpr ⟨hGood, ?_⟩
  simp only [alphaCrit, hcrit, insert_nonempty, ↓reduceDIte]
  rwa [min'_insert k₁ {k₂} (singleton_nonempty k₂), min'_singleton,
    min_eq_left (mem_Triples_spec ht).1.le]

/-- **Håstad (1998) Lemma 7.3:** If `2 q √(L₁ log₂ L₁) ≤ 1`, then
`Pr[Case 3] ≤ 20 q² L₁ + (1 / 2) q² L₁ √(log₂ L₁) + (1 / 2) Pr[Case 6]`. -/
private theorem rpProb_case3_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst) (hq : hastadThresh p φ₁.leafSize ≤ 1) :
    rpProb p (case3 φ₁ φ₂) ≤
      20 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      (1 / 2) * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) +
      (1 / 2) * rpProb p (case6 φ₁ φ₂) := by
  have h20 : (0 : ℝ) ≤ 20 := by norm_num
  refine (rpProb_le_of_leaf_split (c := 20 * (qParam p) ^ 2) (s := 1 / 2) hp0.le hp1.le
    (mul_nonneg h20 (sq_nonneg _)) (div_nonneg zero_le_one zero_le_two) (E := case3 φ₁ φ₂)
    (T := goodSigmas φ₁ φ₂) (case3j φ₁ φ₂) (alphaCrit φ₂)
    (fun j => rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j) ≤
      20 * qParam p * rpProb p (Cj φ₁ Finset.univ j))
    (rpProb_lit_not_mem_vars_le_sum hp0.le hp1.le fun ρ => (simplifyRestrict ρ φ₂).leafSize = 1)
    (fun j hsm => by
      have hcb := rpProb_Cj_le_qParam_mul_Bj hp0.le hp1 isFilter_univ j
      rcases eq_or_lt_of_le (rpProb_nonneg hp0.le hp1.le (Bj φ₁ Finset.univ j)) with hb0 | hb_pos
      · exact (rpProb_mono hp0.le hp1.le (filter_subset _ _)).trans <| hcb.trans <|
          ((congrArg (qParam p * ·) hb0.symm).trans (mul_zero _)).trans_le
            (mul_nonneg h20 (sq_nonneg _))
      · refine le_of_mul_le_mul_right (hsm.trans <| (mul_le_mul_of_nonneg_left hcb
          (mul_nonneg h20 (qParam_nonneg hp0.le hp1))).trans_eq ?_) hb_pos
        rw [sq, mul_assoc, mul_assoc, mul_assoc])
    fun j hbig => by
      rw [mul_comm (rpProb p _), one_div, inv_mul_eq_div, le_div_iff₀' zero_lt_two]
      exact rpProb_case3j_large_le hp0 hp1 (not_le.mp hbig)).trans <|
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (((rpProb_mono hp0.le hp1.le (filter_subset _ _ : goodSigmas φ₁ φ₂ ⊆ _)).trans
        (rpProb_union_le hp0.le hp1.le _ _)).trans (add_le_add le_rfl
        (rpCondProb_univ p (sizeGe φ₁ 2) ▸
          rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq)))
      (div_nonneg zero_le_one zero_le_two))).trans_eq ?_
  rw [mul_add, add_comm (1 / 2 * rpProb p (case6 φ₁ φ₂)), ← add_assoc, ← mul_assoc, ← mul_assoc]

/-- Combined nine-case + Lemmas 6.1, 7.3, and 7.4 recurrence for `E2` on conjunctions under
`2 q √(L₁ log₂ L₁) ≤ 1`. -/
theorem E2_and_le_small_q_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst) (hq1 : hastadThresh p φ₁.leafSize ≤ 1) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      41 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      2 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) := by
  have h5 := (rpProb_mono hp0.le hp1.le (S := case5 φ₁ φ₂) (T := sizeGe φ₁ 2)
    fun _ hρ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hρ).2.1⟩).trans
    (rpCondProb_univ p (sizeGe φ₁ 2) ▸ rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq1)
  refine (E2_and_le_nine_cases hp0.le hp1.le φ₁ φ₂).trans <| (sub_le_sub_right (add_le_add
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpProb_case3_le hp0 hp1 (φ₂ := φ₂) hφ₁ hq1) zero_le_two))
      (rpProb_case4_le hp0.le hp1)) h5) _).trans_eq ?_
  ring

end Case4AndCase3

end Cslib.Circuits.Formula.Hastad.Internal
