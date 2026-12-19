/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.SizeTail
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Internal.Common
import CslibFrontier.Tactic.SumRing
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

/-- `L₂(φ|_ρ)`: equals `L(φ|_ρ)` when `L(φ|_ρ) ≥ 2` and `0` otherwise. -/
private noncomputable def excessSize (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) : ℝ :=
  if 2 ≤ (simplifyRestrict ρ φ).leafSize then ((simplifyRestrict ρ φ).leafSize : ℝ) else 0

/-- `E[L₂(φ|_ρ)]` under `R_p`. -/
noncomputable def E2 (p : ℝ) (φ : DMFormula n) : ℝ :=
  rpExpect p (excessSize φ)

private theorem excessSize_nonneg (φ : DMFormula n) (ρ : PartialAssignment (Fin n)) :
    0 ≤ excessSize φ ρ := by
  unfold excessSize
  split_ifs <;> positivity

private theorem excessSize_eq_zero_of_le_one {φ : DMFormula n} {ρ : PartialAssignment (Fin n)}
    (h : (simplifyRestrict ρ φ).leafSize ≤ 1) : excessSize φ ρ = 0 := by
  unfold excessSize
  split_ifs
  · omega
  · rfl

private theorem excessSize_le_of_leafSize_le {φ : DMFormula n} {ρ : PartialAssignment (Fin n)}
    {k : ℕ} (h : (simplifyRestrict ρ φ).leafSize ≤ k) : excessSize φ ρ ≤ k := by
  unfold excessSize
  split_ifs
  · exact_mod_cast h
  · exact Nat.cast_nonneg _

private theorem excessSize_eq_cast {φ : DMFormula n} {ρ : PartialAssignment (Fin n)}
    (h : 2 ≤ (simplifyRestrict ρ φ).leafSize) :
    excessSize φ ρ = ((simplifyRestrict ρ φ).leafSize : ℝ) := by
  simp [excessSize, h]

/-- Duality invariance of expected excess size. -/
theorem E2_dual (p : ℝ) (φ : DMFormula n) : E2 p φ.dual = E2 p φ := by
  unfold E2 rpExpect excessSize
  simp [simplifyRestrict_dual, DMFormula.leafSize_dual]

/-- Commutativity of expected excess size on conjunctions. -/
theorem E2_and_comm (p : ℝ) (φ₁ φ₂ : DMFormula n) : E2 p (φ₁.and φ₂) = E2 p (φ₂.and φ₁) := by
  unfold E2 rpExpect excessSize
  exact Finset.sum_congr rfl fun ρ _ => by rw [simplifyRestrict_and_comm_leafSize ρ φ₁ φ₂]

/-- Expected excess size of a constant formula is zero. -/
theorem E2_const {p : ℝ} (b : Bool) : E2 p (.const b : DMFormula n) = 0 := by
  unfold E2 rpExpect excessSize
  simp [simplifyRestrict_const]

/-- Expected excess size of a single literal is zero. -/
theorem E2_lit {p : ℝ} (i : Fin n) (neg : Bool) : E2 p (.lit i neg) = 0 := by
  unfold E2 rpExpect
  have h : ∀ ρ, excessSize (.lit i neg) ρ = 0 := fun ρ => excessSize_eq_zero_of_le_one <| by
    rw [simplifyRestrict_lit]
    cases ρ i <;> simp
  simp [h]

/-- Decomposition `E[L(φ|_ρ)] = E[L₂(φ|_ρ)] + Pr[L(φ|_ρ) = 1]`. -/
theorem rpExpect_leafSize_eq_E2_add_Cset (p : ℝ) (φ : DMFormula n) :
    rpExpect p (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      E2 p φ + rpProb p (Cset φ Finset.univ) := by
  have hfn : (fun ρ => ((simplifyRestrict ρ φ).leafSize : ℝ)) =
      fun ρ => excessSize φ ρ + (if ρ ∈ Cset φ Finset.univ then 1 else 0) := funext fun ρ => by
    have hc : ρ ∈ Cset φ Finset.univ ↔ (simplifyRestrict ρ φ).leafSize = 1 := by simp [Cset]
    simp only [excessSize, hc]
    split_ifs with h2 h1 h1
    · omega
    · simp
    · simp [h1]
    · have h0 : (simplifyRestrict ρ φ).leafSize = 0 := by omega
      simp [h0]
  rw [hfn, rpExpect_add, rpExpect_indicator]
  rfl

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
  have hpt : ∀ ρ, excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ + 2 := fun ρ => by
    have hle := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
    unfold excessSize
    split_ifs <;> first | exact_mod_cast le_trans hle (by omega) | positivity
  unfold E2
  have h1 := rpExpect_mono hp0 hp1 hpt
  rw [rpExpect_add, rpExpect_add, rpExpect_const] at h1
  exact h1

private theorem excessSize_le_of_single_match_lt {φ₁ φ₂ ψ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {neg : Bool}
    (hψ_ge : 2 ≤ (simplifyRestrict ρ ψ).leafSize) (hi : i ∈ (simplifyRestrict ρ ψ).vars)
    (wrap : DMFormula n → DMFormula n) (hwrap : ∀ r, (wrap r).leafSize ≤ r.leafSize + 1)
    (hand : simplifyRestrict ρ (φ₁.and φ₂) =
      match simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ) with
      | .const false => .const false
      | .const true => .lit i neg
      | res => wrap res) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize ψ ρ := by
  have hlt := leafSize_simplifyRestrict_single_lt_of_mem_vars hi (!neg)
  have hle_s : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ (simplifyRestrict ρ ψ).leafSize := by
    rw [hand]
    cases hres : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ) with
    | const c =>
      cases c with
      | false => simp [DMFormula.leafSize]
      | true =>
        simp only [DMFormula.leafSize]
        omega
    | lit _ _ | and _ _ | or _ _ =>
      have hw := hwrap (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ ψ))
      rw [hres] at hw hlt
      dsimp only at hw ⊢
      omega
  rw [excessSize_eq_cast hψ_ge]
  exact excessSize_le_of_leafSize_le hle_s

private theorem excessSize_and_le_lit_left {φ₁ φ₂ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₂ ρ +
      (if ρ ∈ case3 φ₁ φ₂ then (2 : ℝ) else 0) +
      (if ρ ∈ case4 φ₁ φ₂ then 1 else 0) := by
  have hle_and := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  have h3nn : (0 : ℝ) ≤ if ρ ∈ case3 φ₁ φ₂ then 2 else 0 := by split_ifs <;> norm_num
  have h4nn : (0 : ℝ) ≤ if ρ ∈ case4 φ₁ φ₂ then 1 else 0 := by split_ifs <;> norm_num
  rcases lt_trichotomy (simplifyRestrict ρ φ₂).leafSize 1 with h2z | h2eq1 | h2ge2
  · have hl12 := excessSize_eq_zero_of_le_one (by simpa [h1, Nat.lt_one_iff.mp h2z] using hle_and)
    linarith [excessSize_nonneg φ₂ ρ]
  · obtain ⟨k, neg₂, h2⟩ :=
      (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one h2eq1
    have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
    by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
    · have hki : k = i := by
        rw [h2] at hi
        exact (Finset.mem_singleton.mp hi).symm
      subst hki
      have hch := simplifyRestrict_and_lit_nonconst h1 (fun _ hb => nomatch h2.symm.trans hb)
      rw [h2, simplifyRestrict_lit] at hch
      have hle1 : (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ 1 := by
        rw [hch]
        simp only [single]
        cases neg <;> cases neg₂ <;> simp
      linarith [excessSize_eq_zero_of_le_one hle1]
    · have h3 : ρ ∈ case3 φ₁ φ₂ := mem_filter.mpr ⟨mem_univ _, i, neg, h1, h2eq1, hi⟩
      have hex2 : excessSize (φ₁.and φ₂) ρ ≤ 2 := by
        simpa using excessSize_le_of_leafSize_le (by simpa [h1, h2] using hle_and :
          (simplifyRestrict ρ (φ₁.and φ₂)).leafSize ≤ 2)
      simp only [h3, ↓reduceIte, hl2, zero_add]
      linarith
  · by_cases hi : i ∈ (simplifyRestrict ρ φ₂).vars
    · have hle := excessSize_le_of_single_match_lt h2ge2 hi
        (fun r => (DMFormula.lit i neg).and r) (fun r => by simp [DMFormula.leafSize, Nat.add_comm])
        (simplifyRestrict_and_lit_nonconst h1 (fun b hb => by simp [hb] at h2ge2))
      linarith
    · have h4 : ρ ∈ case4 φ₁ φ₂ := mem_filter.mpr ⟨mem_univ _, i, neg, h1, h2ge2, hi⟩
      have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₂ ρ + 1 := by
        rw [excessSize_eq_cast h2ge2]
        exact_mod_cast excessSize_le_of_leafSize_le (by simpa [h1, Nat.add_comm] using hle_and)
      simp only [h4, ↓reduceIte]
      linarith

private theorem excessSize_and_le_ge2_left {φ₁ φ₂ : DMFormula n}
    {ρ : PartialAssignment (Fin n)} (hs1 : 2 ≤ (simplifyRestrict ρ φ₁).leafSize) :
    excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ +
      (if ρ ∈ case5 φ₁ φ₂ then (1 : ℝ) else 0) := by
  have hle_and := leafSize_simplifyRestrict_and_le ρ φ₁ φ₂
  have h5nn : (0 : ℝ) ≤ if ρ ∈ case5 φ₁ φ₂ then 1 else 0 := by split_ifs <;> norm_num
  rcases lt_trichotomy (simplifyRestrict ρ φ₂).leafSize 1 with h2z | h2eq1 | h2ge2
  · have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ := by
      rw [excessSize_eq_cast hs1]
      exact excessSize_le_of_leafSize_le (by omega)
    linarith [excessSize_nonneg φ₂ ρ]
  · obtain ⟨j, neg, h2⟩ :=
      (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one h2eq1
    have hl2 : excessSize φ₂ ρ = 0 := by simp [excessSize, h2]
    by_cases hj : j ∈ (simplifyRestrict ρ φ₁).vars
    · have hle := excessSize_le_of_single_match_lt hs1 hj
        (fun r => r.and (DMFormula.lit j neg)) (fun r => by simp [DMFormula.leafSize])
        (simplifyRestrict_and_nonconst_lit (fun b hb => by simp [hb] at hs1)
          (fun i n₁ hl => by simp [hl] at hs1) h2)
      linarith
    · have h5 : ρ ∈ case5 φ₁ φ₂ := mem_filter.mpr ⟨mem_univ _, hs1, j, neg, h2, hj⟩
      have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + 1 := by
        rw [excessSize_eq_cast hs1]
        exact_mod_cast excessSize_le_of_leafSize_le (by simpa [h2] using hle_and)
      simp only [h5, ↓reduceIte, hl2, add_zero]
      exact hex_le
  · have hex_le : excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ := by
      rw [excessSize_eq_cast hs1, excessSize_eq_cast h2ge2]
      exact_mod_cast excessSize_le_of_leafSize_le hle_and
    linarith

private theorem E2_and_le_nine_cases {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ₁ φ₂ : DMFormula n) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      2 * rpProb p (case3 φ₁ φ₂) + rpProb p (case4 φ₁ φ₂) +
      rpProb p (case5 φ₁ φ₂) - 2 * rpProb p (case6 φ₁ φ₂) := by
  have hpt : ∀ ρ, excessSize (φ₁.and φ₂) ρ ≤ excessSize φ₁ ρ + excessSize φ₂ ρ +
      (if ρ ∈ case3 φ₁ φ₂ then 2 else 0) + (if ρ ∈ case4 φ₁ φ₂ then 1 else 0) +
      (if ρ ∈ case5 φ₁ φ₂ then 1 else 0) - (if ρ ∈ case6 φ₁ φ₂ then 2 else 0) := fun ρ => by
    have h3nn : (0 : ℝ) ≤ if ρ ∈ case3 φ₁ φ₂ then 2 else 0 := by split_ifs <;> norm_num
    have h4nn : (0 : ℝ) ≤ if ρ ∈ case4 φ₁ φ₂ then 1 else 0 := by split_ifs <;> norm_num
    have h5nn : (0 : ℝ) ≤ if ρ ∈ case5 φ₁ φ₂ then 1 else 0 := by split_ifs <;> norm_num
    have hc1 := isConstOrNoConst_simplifyRestrict ρ φ₁
    rcases lt_trichotomy (simplifyRestrict ρ φ₁).leafSize 1 with h1z | h1eq1 | h1ge2
    · obtain ⟨b₁, h1⟩ := hc1.leafSize_eq_zero_iff.mp (by omega)
      have hl1 : excessSize φ₁ ρ = 0 := by simp [excessSize, h1]
      cases b₁
      · have hl0 : excessSize (φ₁.and φ₂) ρ = 0 := by simp [excessSize, simplifyRestrict_and, h1]
        by_cases hs2 : 2 ≤ (simplifyRestrict ρ φ₂).leafSize
        · simp only [show ρ ∈ case6 φ₁ φ₂ by simp [case6, h1, hs2], ↓reduceIte, hl0, hl1,
            zero_add, excessSize_eq_cast hs2]
          linarith [Nat.ofNat_le_cast (α := ℝ).mpr hs2]
        · simp only [show ρ ∉ case6 φ₁ φ₂ by simp [case6, h1, hs2], ↓reduceIte, hl0, hl1,
            zero_add, sub_zero]
          linarith [excessSize_nonneg φ₂ ρ]
      · simp only [show ρ ∉ case6 φ₁ φ₂ by simp [case6, h1], ↓reduceIte, hl1, zero_add,
          sub_zero, show excessSize (φ₁.and φ₂) ρ = excessSize φ₂ ρ by
            simp [excessSize, simplifyRestrict_and, h1]]
        linarith
    · obtain ⟨i, neg, h1⟩ := hc1.eq_lit_of_leafSize_eq_one h1eq1
      have hlit := excessSize_and_le_lit_left (φ₂ := φ₂) h1
      simp only [show ρ ∉ case6 φ₁ φ₂ by simp [case6, h1], ↓reduceIte,
        show excessSize φ₁ ρ = 0 by simp [excessSize, h1], zero_add, sub_zero] at hlit ⊢
      linarith
    · have h6n : ρ ∉ case6 φ₁ φ₂ := fun h => by
        have := (mem_filter.mp h).2.1
        simp [this] at h1ge2
      have hge := excessSize_and_le_ge2_left (φ₂ := φ₂) h1ge2
      simp only [h6n, ↓reduceIte, sub_zero]
      linarith
  have hite : ∀ (c : ℝ) (S : Finset (PartialAssignment (Fin n))),
      rpExpect p (fun ρ => if ρ ∈ S then c else 0) = c * rpProb p S := fun c S => by
    rw [← rpExpect_indicator, ← rpExpect_const_mul]
    exact congrArg (rpExpect p) (funext fun _ => by split_ifs <;> ring)
  unfold E2
  have h1 := rpExpect_mono hp0 hp1 hpt
  rw [rpExpect_sub, rpExpect_add, rpExpect_add, rpExpect_add, rpExpect_add,
    hite, rpExpect_indicator, rpExpect_indicator, hite] at h1
  linarith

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
  have hfree := eq_none_of_simplifyRestrict_eq_lit hlit
  rw [simplifyRestrict_of_extends ((PartialAssignment.Extends.refl _).update_some
    (PartialAssignment.mem_free.mpr hfree) neg) φ, hlit, simplifyRestrict_lit, update_self]
  cases neg <;> rfl

private theorem rpProb_lit_not_mem_vars_le_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ₁ φ₂ : DMFormula n} (Q : PartialAssignment (Fin n) → Prop) [DecidablePred Q] :
    rpProb p (Finset.univ.filter fun ρ => ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
        Q ρ ∧ i ∉ (simplifyRestrict ρ φ₂).vars) ≤
      ∑ j : φ₁.Leaf, rpProb p ((Cj φ₁ Finset.univ j).filter fun ρ =>
        Q ρ ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars) := by
  let Sj : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    (Cj φ₁ Finset.univ j).filter fun ρ => Q ρ ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars
  have hcov : (Finset.univ.filter fun ρ => ∃ i neg, simplifyRestrict ρ φ₁ = .lit i neg ∧
      Q ρ ∧ i ∉ (simplifyRestrict ρ φ₂).vars) ⊆ (Finset.univ : Finset φ₁.Leaf).biUnion Sj := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    rcases hρ with ⟨i, neg, hlit, hQ, hnotin⟩
    obtain ⟨j, hj⟩ := mem_Cset_exists_leaf (by simp [Cset, hlit] : ρ ∈ Cset φ₁ Finset.univ)
    have hji : j.var = i := (DMFormula.lit.inj (hlit.symm.trans (mem_filter.mp hj).2.1)).1.symm
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hj, hQ, hji ▸ hnotin⟩⟩
  exact (rpProb_mono hp0 hp1 hcov).trans (rpProb_biUnion_le hp0 hp1 Finset.univ Sj)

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
  have hsmall_sum : ∑ j ∈ Finset.univ.filter smallP, rpProb p (Ej j) ≤ c * (φ₁.leafSize : ℝ) := by
    calc ∑ j ∈ Finset.univ.filter smallP, rpProb p (Ej j)
        ≤ (Finset.univ.filter smallP).card • c := Finset.sum_le_card_nsmul _ _ _ fun j hj =>
          hsmall j (mem_filter.mp hj).2
      _ ≤ (φ₁.leafSize : ℝ) * c := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast φ₁.card_leaf ▸ card_le_univ _) hc
      _ = c * (φ₁.leafSize : ℝ) := mul_comm _ _
  have hlarge_sum : ∑ j ∈ Finset.univ.filter (fun j => ¬ smallP j), rpProb p (Ej j) ≤
      s * rpProb p T := by
    let term (j : φ₁.Leaf) := rpProb p (T.filter fun σ => α σ ∈ Aj φ₁ Finset.univ j) *
      rpProb p (Bj φ₁ Finset.univ j)
    calc ∑ j ∈ Finset.univ.filter (fun j => ¬ smallP j), rpProb p (Ej j)
        ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ smallP j), s * term j :=
          Finset.sum_le_sum fun j hj => hlarge j (mem_filter.mp hj).2
      _ = s * ∑ j ∈ Finset.univ.filter (fun j => ¬ smallP j), term j := (Finset.mul_sum ..).symm
      _ ≤ s * ∑ j : φ₁.Leaf, term j := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
            mul_nonneg (rpProb_nonneg hp0 hp1 _) (rpProb_nonneg hp0 hp1 _)) hs
      _ ≤ s * (rpProb p T * rpProb p (Bset φ₁ Finset.univ)) :=
          mul_le_mul_of_nonneg_left (sum_rpProb_filter_Aj_mul_Bj_le hp0 hp1 φ₁ Finset.univ T α) hs
      _ ≤ s * rpProb p T := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (rpProb_nonneg hp0 hp1 _) (rpProb_le_one hp0 hp1 _)) hs
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) smallP
    (fun j => rpProb p (Ej j))).symm
  linarith

/-- **Håstad (1998) Lemma 7.4:** `Pr[Case 4] ≤ q² L₁ + Pr[Case 6]`. -/
private theorem rpProb_case4_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {φ₁ φ₂ : DMFormula n} :
    rpProb p (case4 φ₁ φ₂) ≤ (qParam p) ^ 2 * (φ₁.leafSize : ℝ) + rpProb p (case6 φ₁ φ₂) := by
  let case4j : φ₁.Leaf → Finset (PartialAssignment (Fin n)) := fun j =>
    (Cj φ₁ Finset.univ j).filter fun ρ =>
      2 ≤ (simplifyRestrict ρ φ₂).leafSize ∧ j.var ∉ (simplifyRestrict ρ φ₂).vars
  have hcov : rpProb p (case4 φ₁ φ₂) ≤ ∑ j : φ₁.Leaf, rpProb p (case4j j) := by
    simpa [case4, case4j] using rpProb_lit_not_mem_vars_le_sum hp0 hp1.le
      (fun ρ => 2 ≤ (simplifyRestrict ρ φ₂).leafSize)
  have h := rpProb_le_of_leaf_split (c := (qParam p) ^ 2) (s := 1) hp0 hp1.le (sq_nonneg _)
    zero_le_one (E := case4 φ₁ φ₂) (T := case6 φ₁ φ₂) case4j id
    (fun j => rpProb p (Bj φ₁ Finset.univ j) ≤ qParam p) hcov
    (fun j hb => by
      have h1 := (rpProb_mono hp0 hp1.le (filter_subset _ _ : case4j j ⊆ Cj φ₁ Finset.univ j)).trans
        (rpProb_Cj_le_qParam_mul_Bj hp0 hp1 isFilter_univ j)
      nlinarith [qParam_nonneg hp0 hp1])
    (fun j hbig => by
      have hb : qParam p < rpProb p (Bj φ₁ Finset.univ j) := not_le.mp hbig
      have h4j : rpProb p (case4j j) ≤ qParam p * rpProb p ((case6 φ₁ φ₂).filter fun σ =>
          σ ∈ Aj φ₁ Finset.univ j) := by
        refine rpProb_le_qParam_mul_of_update hp0 hp1 j.var j.neg
          (fun ρ hρ => eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hρ).1).2.1)
          (fun ρ hρ => ?_)
        rcases mem_filter.mp hρ with ⟨hCj, hs2, hnotin⟩
        rcases mem_filter.mp hCj with ⟨_, hlit, hL, _⟩
        have hsr1 := simplifyRestrict_update_eq_const_false hlit
        have hsr2 := simplifyRestrict_update_of_free_not_mem_vars
          (eq_none_of_simplifyRestrict_eq_lit hlit) hnotin j.neg
        exact mem_filter.mpr ⟨by simp [case6, hsr1, hsr2, hs2],
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1⟩, hL⟩⟩
      have hnn := rpProb_nonneg hp0 hp1.le ((case6 φ₁ φ₂).filter fun σ => σ ∈ Aj φ₁ Finset.univ j)
      simp only [id_eq]
      nlinarith)
  linarith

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
  rw [Function.update_idem, ← hk, Function.update_eq_self]

private theorem sum_card_eq_sum_sigma {α β : Type*} (S : Finset α)
    (F : α → Finset β) (w : α → ℝ) :
    ∑ a ∈ S, w a * ((F a).card : ℝ) = ∑ x ∈ S.sigma F, w x.1 := by
  rw [Finset.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => by simp [Finset.sum_const, mul_comm]

private theorem rpWeight_update_none {p : ℝ} (hp1 : p ≠ 1) {π : PartialAssignment (Fin n)}
    {k : Fin n} {b : Bool} (hk : π k = some b) :
    rpWeight p (update π k none) = qParam p * rpWeight p π := by
  have h := rpWeight_eq_mul_update_some hp1 (show (update π k none) k = none by simp) b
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
  have hj_free := eq_none_of_simplifyRestrict_eq_lit hlit1
  have hkj : k ≠ j.var := fun h => hnotin (by simp [h, hk_lit])
  let π := update ρ k (some true)
  have hext_π := (PartialAssignment.Extends.refl _).update_some
    (PartialAssignment.mem_free.mpr hk_free) true
  have hsr1 : simplifyRestrict π φ₁ = .lit j.var j.neg := by
    rw [simplifyRestrict_of_extends hext_π φ₁, hlit1, simplifyRestrict_lit,
      update_of_ne hkj.symm, hj_free]
  have hsr2 : simplifyRestrict π φ₂ = .const (!neg₂) := by
    rw [simplifyRestrict_of_extends hext_π φ₂, hk_lit, simplifyRestrict_lit, update_self]
    cases neg₂ <;> rfl
  have hfill : ∀ b : Bool, PartialAssignment.fill (update π j.var (some b)) (fun _ => true) =
      PartialAssignment.fill (update ρ j.var (some b)) (fun _ => true) := fun b =>
    funext fun r => by
      by_cases hrj : r = j.var <;> by_cases hrk : r = k <;>
        simp [π, hrj, hrk, PartialAssignment.fill, hk_free, hkj]
  have hπ_Cj : π ∈ Cj φ₁ Finset.univ j :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hsr1]⟩, hsr1,
      (hfill _).symm ▸ hL, (hfill _).symm ▸ hR⟩
  have hπ_un : update π k none = ρ := update_restore hk_free
  refine ⟨k, hk_lit, mem_filter.mpr ⟨hπ_Cj, hsr2⟩,
    mem_filter.mpr ⟨mem_univ k, by simp, ?_, ?_⟩⟩ <;> rwa [hπ_un]

private theorem rpProb_Ej_eq_sum_crit {p : ℝ} (hp1 : p < 1) {φ₁ φ₂ : DMFormula n}
    (j : φ₁.Leaf) (neg₂ : Bool) :
    rpProb p (EjSet φ₁ φ₂ j neg₂) =
      ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        qParam p * rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) := by
  rw [sum_card_eq_sum_sigma]
  unfold rpProb
  refine Finset.sum_bij' (fun ρ hρ => ⟨update ρ (case3j_to_Uj_crit hρ).choose (some true),
      (case3j_to_Uj_crit hρ).choose⟩) (fun x _ => update x.1 x.2 none)
    (fun ρ hρ => mem_sigma.mpr
      ⟨(case3j_to_Uj_crit hρ).choose_spec.2.1, (case3j_to_Uj_crit hρ).choose_spec.2.2⟩)
    (fun x hx => (mem_filter.mp (mem_sigma.mp hx).2).2.2.1)
    (fun ρ hρ => update_restore (eq_none_of_simplifyRestrict_eq_lit
      (case3j_to_Uj_crit hρ).choose_spec.1))
    (fun x hx => by
      have hmem := mem_filter.mp (mem_sigma.mp hx).2
      have hk_eq : (case3j_to_Uj_crit hmem.2.2.1).choose = x.2 := by
        have heq := (case3j_to_Uj_crit hmem.2.2.1).choose_spec.1.symm.trans hmem.2.2.2
        injection heq
      exact Sigma.ext (hk_eq.symm ▸ update_restore hmem.2.1) (heq_of_eq hk_eq))
    (fun ρ hρ => rpWeight_eq_mul_update_some hp1.ne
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
  set S₂ := ∑ π ∈ UjSet φ₁ φ₂ j neg₂, rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) ^ 2
  set P := ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
    q * rpWeight p π * ((CritPairs φ₁ φ₂ j neg₂ π).card : ℝ)
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (UjSet φ₁ φ₂ j neg₂)
    (fun π => Real.sqrt (rpWeight p π))
    (fun π => Real.sqrt (rpWeight p π) * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ))
  simp only [← mul_assoc, Real.mul_self_sqrt (rpWeight_nonneg hp0.le hp1.le _),
    mul_pow, Real.sq_sqrt (rpWeight_nonneg hp0.le hp1.le _)] at hCS
  have hX_sq : X ^ 2 ≤ q ^ 2 * c * S₂ := by
    have hX_eq : X = q * ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
        rpWeight p π * ((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) := by
      rw [show X = _ from hEj_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h1 := hCS.trans (mul_le_mul_of_nonneg_right
      (rpProb_mono hp0.le hp1.le (filter_subset _ _ : UjSet φ₁ φ₂ j neg₂ ⊆ Cj φ₁ Finset.univ j))
      (Finset.sum_nonneg fun π _ => mul_nonneg (rpWeight_nonneg hp0.le hp1.le π) (sq_nonneg _)))
    rw [hX_eq, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg q)]
  have hpc : ∀ π, ((CritPairs φ₁ φ₂ j neg₂ π).card : ℝ) =
      (((CritSet φ₁ φ₂ j neg₂ π).card : ℝ) ^ 2 - (CritSet φ₁ φ₂ j neg₂ π).card) / 2 := fun π => by
    rw [CritPairs, Finset.card_product_filter_lt, Nat.cast_choose_two]
    ring
  have hP_eq : 2 * P + X = q * S₂ := by
    rw [hEj_eq]
    dsimp only [P, S₂]
    sum_ring [hpc]
  have hqc_pos : 0 < q * c := mul_pos hq_pos hc_pos
  have hX_le : X ≤ m := rpProb_mono hp0.le hp1.le (filter_subset _ _)
  have hb_le : b ≤ 1 := rpProb_le_one hp0.le hp1.le _
  have h1 : m ^ 2 / 4 ≤ q * c * (2 * P + X) := by nlinarith [hX_lo, hm_pos, hX_sq, hP_eq]
  have h2 : b * (m ^ 2 / 4) ≤ b * (q * c * (2 * P + X)) := mul_le_mul_of_nonneg_left h1 hb_pos.le
  have h3 : q * c * (b * X) ≤ q * c * m :=
    mul_le_mul_of_nonneg_left (by nlinarith [hb_pos, hb_le, hX_le, hX_lo, hm_pos]) hqc_pos.le
  have h4 : 5 * (q * c) * m < b * (m ^ 2 / 4) := by nlinarith [hmb, hm_pos]
  nlinarith [hqc_pos]

private theorem makeSigma_symm {φ₁ : DMFormula n} (j : φ₁.Leaf) (π : PartialAssignment (Fin n))
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) : makeSigma j π k₁ k₂ = makeSigma j π k₂ k₁ := by
  rw [makeSigma, makeSigma, Function.update_comm hne]

private theorem makeSigma_update_fst {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (hk₁ : π k₁ = some true) (hjk₁ : j.var ≠ k₁) (hjk₂ : j.var ≠ k₂) (hk_ne : k₁ ≠ k₂)
    (hj_free : π j.var = none)
    (hρ2_E : update π k₂ none ∈ EjSet φ₁ φ₂ j neg₂)
    (hρ2_lit : simplifyRestrict (update π k₂ none) φ₂ = .lit k₂ neg₂) :
    update (makeSigma j π k₁ k₂) k₁ (some true) = update (update π k₂ none) j.var (some j.neg) ∧
      simplifyRestrict (update (makeSigma j π k₁ k₂) k₁ (some true)) φ₂ = .lit k₂ neg₂ ∧
      update (makeSigma j π k₁ k₂) k₁ (some true) ∈ Aj φ₁ Finset.univ j := by
  have hup : update (makeSigma j π k₁ k₂) k₁ (some true) =
      update (update π k₂ none) j.var (some j.neg) := by
    rw [makeSigma, Function.update_comm hjk₁, Function.update_comm hk_ne.symm, update_restore hk₁]
  have hρ2_3 := mem_filter.mp (mem_filter.mp hρ2_E).1
  have hρ2_C := mem_filter.mp hρ2_3.1
  have hj_ρ2 : update π k₂ none j.var = none := by simp [hj_free, hjk₂]
  have hsr2_up : simplifyRestrict (update (makeSigma j π k₁ k₂) k₁ (some true)) φ₂ =
      .lit k₂ neg₂ := by
    rw [hup, simplifyRestrict_update_of_free_not_mem_vars hj_ρ2 hρ2_3.2.2 j.neg, hρ2_lit]
  have hsr1_false := simplifyRestrict_update_eq_const_false hρ2_C.2.1
  exact ⟨hup, hsr2_up, hup ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsr1_false⟩, hρ2_C.2.2.1⟩⟩

private theorem mem_vars_of_update_single_lit {φ₂ : DMFormula n}
    {σ : PartialAssignment (Fin n)} {k₁ k₂ : Fin n} {neg₂ : Bool} (hfree : σ k₁ = none)
    (hsr : simplifyRestrict (update σ k₁ (some true)) φ₂ = .lit k₂ neg₂) :
    k₂ ∈ (simplifyRestrict σ φ₂).vars := by
  have hs := vars_simplifyRestrict_subset (single k₁ true) (simplifyRestrict σ φ₂)
  rw [simplifyRestrict_simplifyRestrict φ₂, union_single_eq_update hfree, hsr] at hs
  exact hs (by simp)

private theorem two_le_leafSize_of_pair_subset_vars {φ : DMFormula n} {k₁ k₂ : Fin n}
    (hk_ne : k₁ ≠ k₂) (h1 : k₁ ∈ φ.vars) (h2 : k₂ ∈ φ.vars) : 2 ≤ φ.leafSize := by
  have hsub : {k₁, k₂} ⊆ φ.vars := fun m hm => by
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  exact (Finset.card_pair hk_ne ▸ Finset.card_le_card hsub).trans
    (DMFormula.card_vars_le_leafSize _)

private theorem makeSigma_critVars2_eq {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (hjk₁ : j.var ≠ k₁) (hjk₂ : j.var ≠ k₂) (hk_ne : k₁ ≠ k₂)
    (hup1 : update (makeSigma j π k₁ k₂) k₁ (some true) =
      update (update π k₂ none) j.var (some j.neg))
    (hlit1 : simplifyRestrict (update (makeSigma j π k₁ k₂) k₁ (some true)) φ₂ = .lit k₂ neg₂)
    (hup2 : update (makeSigma j π k₁ k₂) k₂ (some true) =
      update (update π k₁ none) j.var (some j.neg))
    (hlit2 : simplifyRestrict (update (makeSigma j π k₁ k₂) k₂ (some true)) φ₂ = .lit k₁ neg₂) :
    critVars2 φ₂ (makeSigma j π k₁ k₂) = {k₁, k₂} := by
  set σ := makeSigma j π k₁ k₂
  have hσ_k1 : σ k₁ = none := by simp [σ, makeSigma, hjk₁.symm, hk_ne]
  have hσ_k2 : σ k₂ = none := by simp [σ, makeSigma, hjk₂.symm]
  have hσ_j : σ j.var = some j.neg := by simp [σ, makeSigma]
  have hbranch : ∀ {ρ₂ : PartialAssignment (Fin n)} {r a b : Fin n},
      r ≠ a → r ≠ b → r ≠ j.var → σ a = none →
      update σ a (some true) = update ρ₂ j.var (some j.neg) →
      simplifyRestrict (update ρ₂ j.var (some j.neg)) φ₂ = .lit b neg₂ → ρ₂ r = none →
      b ∈ (simplifyRestrict (update σ r (some true)) φ₂).vars := by
    intro ρ₂ r a b hra hrb hrj hσa hup hsr hρ2r
    have hτ_free : update σ r (some true) a = none := by simp [hra.symm, hσa]
    have hτ_up : update (update σ r (some true)) a (some true) =
        update (update ρ₂ j.var (some j.neg)) r (some true) := by
      rw [Function.update_comm hra, hup]
    have hr_free2 : update ρ₂ j.var (some j.neg) r = none := by simp [update_of_ne hrj, hρ2r]
    have hnotin : r ∉ (simplifyRestrict (update ρ₂ j.var (some j.neg)) φ₂).vars := by
      simp [hsr, hrb]
    exact mem_vars_of_update_single_lit hτ_free (by
      rw [hτ_up, simplifyRestrict_update_of_free_not_mem_vars hr_free2 hnotin true, hsr])
  ext r
  simp only [critVars2, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hr_free, hr_sz⟩
    by_contra hr_not
    rcases not_or.mp hr_not with ⟨hrk₁, hrk₂⟩
    have hrj : r ≠ j.var := fun h => by simp [h, hσ_j] at hr_free
    have hπ_r : π r = none := by simpa [σ, makeSigma, hrj, hrk₁, hrk₂] using hr_free
    have h1_in := hbranch hrk₂ hrk₁ hrj hσ_k2 hup2 (hup2 ▸ hlit2) (by simp [hrk₁, hπ_r])
    have h2_in := hbranch hrk₁ hrk₂ hrj hσ_k1 hup1 (hup1 ▸ hlit1) (by simp [hrk₂, hπ_r])
    have := two_le_leafSize_of_pair_subset_vars hk_ne h1_in h2_in
    omega
  · rintro (rfl | rfl)
    · exact ⟨hσ_k1, by simp [hlit1]⟩
    · exact ⟨hσ_k2, by simp [hlit2]⟩

private theorem makeSigma_props {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (ht : ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂) :
    makeSigma j π k₁ k₂ ∈ goodSigmas φ₁ φ₂ ∧
      critVars2 φ₂ (makeSigma j π k₁ k₂) = {k₁, k₂} ∧
      update (makeSigma j π k₁ k₂) k₁ (some true) ∈ Aj φ₁ Finset.univ j := by
  rcases mem_sigma.mp ht with ⟨hπU, hk12⟩
  dsimp only [CritPairs] at hk12
  rcases mem_product.mp (mem_filter.mp hk12).1 with ⟨hk₁, hk₂⟩
  have hk_ne : k₁ ≠ k₂ := ne_of_lt (mem_filter.mp hk12).2
  rcases mem_filter.mp hk₁ with ⟨_, hπk₁, hρ1_E, hρ1_lit⟩
  rcases mem_filter.mp hk₂ with ⟨_, hπk₂, hρ2_E, hρ2_lit⟩
  have hj_free := eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hπU).1).2.1
  have hjk₁ : j.var ≠ k₁ := fun h => by simp [h, hπk₁] at hj_free
  have hjk₂ : j.var ≠ k₂ := fun h => by simp [h, hπk₂] at hj_free
  let σ := makeSigma j π k₁ k₂
  have hσ_k1 : σ k₁ = none := by simp [σ, makeSigma, hjk₁.symm, hk_ne]
  have hσ_k2 : σ k₂ = none := by simp [σ, makeSigma, hjk₂.symm]
  have hp1_res := makeSigma_update_fst hπk₁ hjk₁ hjk₂ hk_ne hj_free hρ2_E hρ2_lit
  have hp2_res := makeSigma_symm j π hk_ne ▸
    makeSigma_update_fst hπk₂ hjk₂ hjk₁ hk_ne.symm hj_free hρ1_E hρ1_lit
  have hcrit_eq := makeSigma_critVars2_eq hjk₁ hjk₂ hk_ne hp1_res.1 hp1_res.2.1
    hp2_res.1 hp2_res.2.1
  have hσ_sz2 := two_le_leafSize_of_pair_subset_vars hk_ne
    (mem_vars_of_update_single_lit hσ_k2 hp2_res.2.1)
    (mem_vars_of_update_single_lit hσ_k1 hp1_res.2.1)
  have hAj_f : ∀ r, update σ r (some true) ∈ Aj φ₁ Finset.univ j →
      simplifyRestrict (update σ r (some true)) φ₁ = .const false :=
    fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).2
  have hσ_case : σ ∈ case6 φ₁ φ₂ ∪ sizeGe φ₁ 2 := by
    rcases isConstOrNoConst_simplifyRestrict σ φ₁ with ⟨b, hb⟩ | hσnc
    · have hfalse' : simplifyRestrict (update σ k₁ (some true)) φ₁ = .const b := by
        rw [simplifyRestrict_of_extends ((PartialAssignment.Extends.refl _).update_some
          (PartialAssignment.mem_free.mpr hσ_k1) true) φ₁, hb, simplifyRestrict_const]
      cases DMFormula.const.inj (hAj_f k₁ hp1_res.2.2 ▸ hfalse')
      exact mem_union_left _ (by simp [case6, hb, hσ_sz2])
    · have hmem_var : ∀ r, σ r = none →
          simplifyRestrict (update σ r (some true)) φ₁ = .const false →
          r ∈ (simplifyRestrict σ φ₁).vars := fun r hfr hf => by
        by_contra hnotin
        rw [← simplifyRestrict_update_of_free_not_mem_vars hfr hnotin true, hf] at hσnc
        exact hσnc
      exact mem_union_right _ (by
        simpa only [sizeGe, mem_filter, mem_univ, true_and] using
          two_le_leafSize_of_pair_subset_vars hk_ne
            (hmem_var k₁ hσ_k1 (hAj_f k₁ hp1_res.2.2))
            (hmem_var k₂ hσ_k2 (hAj_f k₂ hp2_res.2.2)))
  exact ⟨mem_filter.mpr ⟨hσ_case, by rw [hcrit_eq, Finset.card_pair hk_ne]⟩,
    hcrit_eq, hp1_res.2.2⟩

private theorem makeSigma_rpWeight {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool}
    {π : PartialAssignment (Fin n)} {k₁ k₂ : Fin n}
    (ht : ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂) :
    rpWeight p (makeSigma j π k₁ k₂) = qParam p * rpWeight p π := by
  rcases mem_sigma.mp ht with ⟨hπU, hk12⟩
  rcases mem_product.mp (mem_filter.mp hk12).1 with ⟨hk₁, hk₂⟩
  have hk_ne : k₁ ≠ k₂ := ne_of_lt (mem_filter.mp hk12).2
  have hπk₁ : π k₁ = some true := (mem_filter.mp hk₁).2.1
  have hπk₂ : π k₂ = some true := (mem_filter.mp hk₂).2.1
  have hj_free := eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hπU).1).2.1
  have hjk₁ : j.var ≠ k₁ := fun h => by simp [h, hπk₁] at hj_free
  have hjk₂ : j.var ≠ k₂ := fun h => by simp [h, hπk₂] at hj_free
  have h1 := rpWeight_update_none hp1 hπk₁
  have h2 := rpWeight_update_none hp1 (show update π k₁ none k₂ = some true by
    simp [hk_ne.symm, hπk₂])
  have h3 : rpWeight p (update (update π k₁ none) k₂ none) =
      qParam p * rpWeight p (makeSigma j π k₁ k₂) :=
    rpWeight_eq_mul_update_some hp1 (by simpa [hjk₁, hjk₂] using hj_free) j.neg
  have hq_ne : qParam p ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hp0) (sub_ne_zero.mpr hp1.symm)
  exact mul_left_cancel₀ hq_ne (by rw [← h3, h2, h1])

private theorem makeSigma_injOn {φ₁ φ₂ : DMFormula n} {j : φ₁.Leaf} {neg₂ : Bool} :
    Set.InjOn (fun t : Σ _ : PartialAssignment (Fin n), Fin n × Fin n =>
        makeSigma j t.1 t.2.1 t.2.2) ↑(Triples φ₁ φ₂ j neg₂) := by
  rintro ⟨π₁, k₁, k₂⟩ ht₁ ⟨π₂, l₁, l₂⟩ ht₂ heq
  dsimp only at heq
  have hcrit12 : ({k₁, k₂} : Finset (Fin n)) = {l₁, l₂} := by
    rw [← (makeSigma_props ht₁).2.1, ← (makeSigma_props ht₂).2.1, heq]
  have hlt1 : k₁ < k₂ := (mem_filter.mp (mem_sigma.mp ht₁).2).2
  have hlt2 : l₁ < l₂ := (mem_filter.mp (mem_sigma.mp ht₂).2).2
  have hpair_eq : k₁ = l₁ ∧ k₂ = l₂ := by
    have hm1 : k₁ ∈ ({l₁, l₂} : Finset (Fin n)) := hcrit12 ▸ by simp
    have hm2 : k₂ ∈ ({l₁, l₂} : Finset (Fin n)) := hcrit12 ▸ by simp
    simp only [mem_insert, mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
  rcases hpair_eq with ⟨rfl, rfl⟩
  have hval : ∀ {π : PartialAssignment (Fin n)}, ⟨π, k₁, k₂⟩ ∈ Triples φ₁ φ₂ j neg₂ →
      π j.var = none ∧ π k₁ = some true ∧ π k₂ = some true := fun h => by
    rcases mem_sigma.mp h with ⟨hU, hk12⟩
    rcases mem_product.mp (mem_filter.mp hk12).1 with ⟨hk1, hk2⟩
    exact ⟨eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp (mem_filter.mp hU).1).2.1,
      (mem_filter.mp hk1).2.1, (mem_filter.mp hk2).2.1⟩
  obtain ⟨h1j, hk₁_1, hk₂_1⟩ := hval ht₁
  obtain ⟨h2j, hk₁_2, hk₂_2⟩ := hval ht₂
  refine Sigma.ext (funext fun r => ?_) HEq.rfl
  dsimp only
  by_cases hrj : r = j.var
  · rw [hrj, h1j, h2j]
  · by_cases hr1 : r = k₁
    · rw [hr1, hk₁_1, hk₁_2]
    · by_cases hr2 : r = k₂
      · rw [hr2, hk₂_1, hk₂_2]
      · simpa [makeSigma, hrj, hr1, hr2] using congrFun heq r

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
  obtain ⟨neg₂, hEj⟩ : ∃ neg₂, rpProb p (case3j φ₁ φ₂ j) / 2 ≤ rpProb p (EjSet φ₁ φ₂ j neg₂) := by
    have hcov : case3j φ₁ φ₂ j ⊆ EjSet φ₁ φ₂ j false ∪ EjSet φ₁ φ₂ j true := fun ρ hρ => by
      obtain ⟨k, neg₂, hlit₂⟩ := (isConstOrNoConst_simplifyRestrict ρ φ₂).eq_lit_of_leafSize_eq_one
        (mem_filter.mp hρ).2.1
      cases neg₂ <;> simp [EjSet, hρ, hlit₂]
    have hsum := (rpProb_mono hp0.le hp1.le hcov).trans (rpProb_union_le hp0.le hp1.le _ _)
    rcases le_or_gt (rpProb p (case3j φ₁ φ₂ j) / 2) (rpProb p (EjSet φ₁ φ₂ j false)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, by linarith⟩
  have hpairs_lb := two_mul_case3j_le_sum_pairs hp0 hp1 hmb hm_pos hb_pos hc_pos hEj
    (rpProb_Ej_eq_sum_crit hp1 j neg₂)
  let S := (Triples φ₁ φ₂ j neg₂).image fun t => makeSigma j t.1 t.2.1 t.2.2
  have hS_sub : S ⊆ (goodSigmas φ₁ φ₂).filter fun σ => alphaCrit φ₂ σ ∈ Aj φ₁ Finset.univ j := by
    intro σ hσ
    rcases mem_image.mp hσ with ⟨⟨π, k₁, k₂⟩, ht, rfl⟩
    obtain ⟨hGood, hcrit, hAj⟩ := makeSigma_props ht
    have hlt : k₁ < k₂ := (mem_filter.mp (mem_sigma.mp ht).2).2
    exact mem_filter.mpr ⟨hGood, by
      simp [alphaCrit, hcrit, Finset.min'_insert, min_eq_left hlt.le, hAj]⟩
  have hS_prob : ∑ π ∈ UjSet φ₁ φ₂ j neg₂,
      qParam p * rpWeight p π * ((CritPairs φ₁ φ₂ j neg₂ π).card : ℝ) = rpProb p S := by
    rw [sum_card_eq_sum_sigma, ← Triples, rpProb, Finset.sum_image makeSigma_injOn]
    exact Finset.sum_congr rfl fun ⟨π, k₁, k₂⟩ ht => (makeSigma_rpWeight hp0.ne' hp1.ne ht).symm
  rw [hS_prob] at hpairs_lb
  exact hpairs_lb.trans (mul_le_mul_of_nonneg_left (rpProb_mono hp0.le hp1.le hS_sub) hb_pos.le)

/-- **Håstad (1998) Lemma 7.3:** If `2 q √(L₁ log₂ L₁) ≤ 1`, then
`Pr[Case 3] ≤ 20 q² L₁ + (1 / 2) q² L₁ √(log₂ L₁) + (1 / 2) Pr[Case 6]`. -/
private theorem rpProb_case3_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst) (hq : hastadThresh p φ₁.leafSize ≤ 1) :
    rpProb p (case3 φ₁ φ₂) ≤
      20 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      (1 / 2) * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) +
      (1 / 2) * rpProb p (case6 φ₁ φ₂) := by
  let q := qParam p
  have hcov : rpProb p (case3 φ₁ φ₂) ≤ ∑ j : φ₁.Leaf, rpProb p (case3j φ₁ φ₂ j) := by
    simpa [case3, case3j] using rpProb_lit_not_mem_vars_le_sum hp0.le hp1.le
      (fun ρ => (simplifyRestrict ρ φ₂).leafSize = 1)
  have hsplit := rpProb_le_of_leaf_split (c := 20 * q ^ 2) (s := 1 / 2) hp0.le hp1.le
    (by positivity) (by norm_num) (E := case3 φ₁ φ₂) (T := goodSigmas φ₁ φ₂)
    (case3j φ₁ φ₂) (alphaCrit φ₂)
    (fun j => rpProb p (case3j φ₁ φ₂ j) * rpProb p (Bj φ₁ Finset.univ j) ≤
      20 * q * rpProb p (Cj φ₁ Finset.univ j)) hcov
    (fun j hsm => by
      have hcb := rpProb_Cj_le_qParam_mul_Bj hp0.le hp1 isFilter_univ j
      have hmc : rpProb p (case3j φ₁ φ₂ j) ≤ rpProb p (Cj φ₁ Finset.univ j) :=
        rpProb_mono hp0.le hp1.le (filter_subset _ _)
      by_cases hb0 : rpProb p (Bj φ₁ Finset.univ j) = 0
      · rw [hb0, mul_zero] at hcb
        nlinarith [sq_nonneg q]
      · have hb_pos := lt_of_le_of_ne (rpProb_nonneg hp0.le hp1.le _) (Ne.symm hb0)
        exact le_of_mul_le_mul_right (by nlinarith [qParam_nonneg hp0.le hp1]) hb_pos)
    (fun j hbig => by
      have h := rpProb_case3j_large_le hp0 hp1 (not_le.mp hbig)
      linarith)
  have hgood_le : rpProb p (goodSigmas φ₁ φ₂) ≤ rpProb p (case6 φ₁ φ₂) + rpProb p (sizeGe φ₁ 2) :=
    (rpProb_mono hp0.le hp1.le (filter_subset _ _)).trans (rpProb_union_le hp0.le hp1.le _ _)
  have h61 := rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq
  rw [rpCondProb_univ] at h61
  linarith

/-- Combined nine-case + Lemmas 6.1, 7.3, and 7.4 recurrence for `E2` on conjunctions under
`2 q √(L₁ log₂ L₁) ≤ 1`. -/
theorem E2_and_le_small_q_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ₁ φ₂ : DMFormula n} (hφ₁ : φ₁.NoConst) (hq1 : hastadThresh p φ₁.leafSize ≤ 1) :
    E2 p (φ₁.and φ₂) ≤ E2 p φ₁ + E2 p φ₂ +
      41 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) +
      2 * (qParam p) ^ 2 * (φ₁.leafSize : ℝ) * Real.sqrt (Real.logb 2 (φ₁.leafSize : ℝ)) := by
  have h9 := E2_and_le_nine_cases hp0.le hp1.le φ₁ φ₂
  have h3 := rpProb_case3_le hp0 hp1 (φ₂ := φ₂) hφ₁ hq1
  have h4 := rpProb_case4_le hp0.le hp1 (φ₁ := φ₁) (φ₂ := φ₂)
  have h5 : rpProb p (case5 φ₁ φ₂) ≤ rpProb p (sizeGe φ₁ 2) :=
    rpProb_mono hp0.le hp1.le fun ρ hρ => by
      simp only [case5, sizeGe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      exact hρ.1
  have h61 := rpCondProb_sizeGe_two_le hp0 hp1 hφ₁ isFilter_univ hq1
  rw [rpCondProb_univ] at h61
  linarith

end Case4AndCase3

end Cslib.Circuits.Formula.Hastad.Internal
