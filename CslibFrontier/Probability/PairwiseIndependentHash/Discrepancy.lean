/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Independent Hash Discrepancy Bounds

This module provides discrete probabilistic discrepancy bounds for pairwise-independent
Boolean hash families:

* Exact second moment of signed sums under a pairwise-independent Boolean hash family
  (`expect_sq_weighted_sign_sum`), exact weighted discrepancy when a single weight is at least
  `1 / 2` (`weighted_discrepancy_eq_of_ge_half`), uniform discrepancy bound `≤ |S| / 2` for
  `|S| ≥ 2` (`uniform_discrepancy_le_half`), and the sharp three-case weighted discrepancy bound
  `≤ 2 / 3` whenever every probability weight is at most `2 / 3`
  (`weighted_discrepancy_le_two_thirds`).

## Main results

* `Cslib.Probability.expect_sq_weighted_sign_sum`: exact second
  moment `𝔼_i[(∑ a, w a * (-1)^{H i a})²] = ∑ a, (w a)²`.
* `Cslib.Probability.weighted_discrepancy_eq_of_ge_half`: exact
  weighted discrepancy `= w a₁` whenever `1 / 2 ≤ w a₁`.
* `Cslib.Probability.uniform_discrepancy_le_half`: uniform
  pairwise-independent discrepancy bound `≤ |S| / 2` for `|S| ≥ 2`.
* `Cslib.Probability.weighted_discrepancy_le_two_thirds`: sharp
  weighted discrepancy bound `≤ 2 / 3` when every weight is at most `2 / 3`.
-/

public section

noncomputable section

open Cslib.Probability
open scoped BigOperators

namespace Cslib.Probability

/-! ### 1. Pairwise-Independent Hash Discrepancy (Uniform `≤ t/2` and Weighted `≤ 2/3`) -/

section PairwiseDiscrepancy

variable {ι α : Type*} [Fintype ι]

/-- Signed `±1` encoding of a Boolean value: `false ↦ 1`, `true ↦ -1`. -/
private def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

private theorem boolSign_false : boolSign false = 1 := by rfl

private theorem boolSign_true : boolSign true = -1 := by rfl

private theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

private theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Cardinality of seeds hitting a given bit is `|ι| / 2` for a pairwise-independent hash family. -/
theorem card_filter_hash_eq {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (a : α) (b : Bool) :
    ((Finset.univ.filter fun i : ι => H i a = b).card : ℝ) = (Fintype.card ι : ℝ) / 2 := by
  have hne : Nonempty ι := hH.nonempty a b
  have hd := hH.dens_filter_apply_eq a b
  simp only [Finset.dens, Fintype.card_bool, Nat.cast_ofNat] at hd
  have hq : ((Finset.univ.filter fun i : ι => H i a = b).card : ℚ≥0) =
      (Fintype.card ι : ℚ≥0) / 2 := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
    rw [hd, div_eq_mul_inv, mul_comm]
  have hr : (((Finset.univ.filter fun i : ι => H i a = b).card : ℚ≥0) : ℝ) =
      (((Fintype.card ι : ℚ≥0) / 2 : ℚ≥0) : ℝ) := congrArg (fun q : ℚ≥0 => (q : ℝ)) hq
  simpa using hr

/-- Cardinality of seeds hitting `(b₁, b₂)` on distinct `(a₁, a₂)` is `|ι| / 4`. -/
theorem card_filter_hash_pair_eq {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {a₁ a₂ : α} (hne_a : a₁ ≠ a₂) (b₁ b₂ : Bool) :
    ((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℝ) =
      (Fintype.card ι : ℝ) / 4 := by
  have hne : Nonempty ι := hH.nonempty a₁ b₁
  have hd := hH.dens_filter_apply_eq_and_apply_eq hne_a b₁ b₂
  simp only [Finset.dens, Fintype.card_bool, Nat.cast_ofNat] at hd
  have hq : ((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℚ≥0) =
      (Fintype.card ι : ℚ≥0) / 4 := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
    rw [hd, div_eq_mul_inv, mul_comm]
    norm_num
  have hr : (((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℚ≥0) : ℝ) =
      (((Fintype.card ι : ℚ≥0) / 4 : ℚ≥0) : ℝ) := congrArg (fun q : ℚ≥0 => (q : ℝ)) hq
  simpa using hr

/-- Zero mean: `∑ i, boolSign (H i a) = 0`. -/
private theorem sum_boolSign_eq_zero {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (a : α) :
    ∑ i : ι, boolSign (H i a) = 0 := by
  have hsplit : ∑ i : ι, boolSign (H i a) =
      ((Finset.univ.filter fun i : ι => H i a = false).card : ℝ) -
        ((Finset.univ.filter fun i : ι => H i a = true).card : ℝ) := by
    have h1 : ∀ i : ι, boolSign (H i a) =
        (if H i a = false then (1 : ℝ) else 0) - (if H i a = true then 1 else 0) := fun i => by
      cases H i a <;> norm_num [boolSign]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [hsplit, card_filter_hash_eq hH a false, card_filter_hash_eq hH a true, sub_self]

/-- Zero covariance for distinct inputs: `∑ i, boolSign (H i a₁) * boolSign (H i a₂) = 0`. -/
private theorem sum_boolSign_mul_eq_zero {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    ∑ i : ι, boolSign (H i a₁) * boolSign (H i a₂) = 0 := by
  have h1 (i : ι) : boolSign (H i a₁) * boolSign (H i a₂) =
      (if H i a₁ = false ∧ H i a₂ = false then (1 : ℝ) else 0) +
      (if H i a₁ = true ∧ H i a₂ = true then 1 else 0) -
      (if H i a₁ = false ∧ H i a₂ = true then 1 else 0) -
      (if H i a₁ = true ∧ H i a₂ = false then 1 else 0) := by
    cases H i a₁ <;> cases H i a₂ <;> norm_num [boolSign]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  rw [card_filter_hash_pair_eq hH hne false false, card_filter_hash_pair_eq hH hne true true,
    card_filter_hash_pair_eq hH hne false true, card_filter_hash_pair_eq hH hne true false]
  ring

/-- Exact second moment of a weighted pairwise-independent sign sum:
`𝔼_i[(∑ a, w a * boolSign (H i a))²] = ∑ a, (w a)²`. -/
theorem expect_sq_weighted_sign_sum [Fintype α] [Nonempty α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (w : α → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a : α, w a * (if H i a then (-1 : ℝ) else 1)) ^ 2 =
      ∑ a : α, w a ^ 2 := by
  change (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2 = _
  classical
  have hne : Nonempty ι := hH.nonempty (Classical.arbitrary α) false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hexp (i : ι) : (∑ a : α, w a * boolSign (H i a)) ^ 2 =
      ∑ a : α, ∑ b : α, (w a * w b) * (boolSign (H i a) * boolSign (H i b)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner (a : α) :
      ∑ i : ι, ∑ b : α, (w a * w b) * (boolSign (H i a) * boolSign (H i b)) =
        (Fintype.card ι : ℝ) * w a ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp_rw [← Finset.mul_sum, ← sq, boolSign_sq, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      ring
    · intro b _ hba
      rw [← Finset.mul_sum, sum_boolSign_mul_eq_zero hH hba.symm, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hinner, ← Finset.mul_sum]
  field_simp [hcard_pos.ne']

/-- Exact pairwise-independent discrepancy when a single weight satisfies `w a₁ ≥ 1 / 2`:
`𝔼_i[|∑ a, w a * boolSign (H i a)|] = w a₁`. -/
theorem weighted_discrepancy_eq_of_ge_half [Fintype α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) {a₁ : α} (ha₁ : 1 / 2 ≤ w a₁) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * (if H i a then (-1 : ℝ) else 1)| =
      w a₁ := by
  change (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)| = _
  classical
  have hne : Nonempty ι := hH.nonempty a₁ false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrest_sum : ∑ a ∈ Finset.univ.erase a₁, w a = 1 - w a₁ := by
    have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
    linarith
  have habs (i : ι) : |∑ a : α, w a * boolSign (H i a)| =
      w a₁ + ∑ a ∈ Finset.univ.erase a₁, w a * (boolSign (H i a₁) * boolSign (H i a)) := by
    have hsplit : ∑ a : α, w a * boolSign (H i a) =
        w a₁ * boolSign (H i a₁) + ∑ a ∈ Finset.univ.erase a₁, w a * boolSign (H i a) :=
      (Finset.add_sum_erase Finset.univ (fun a => w a * boolSign (H i a)) (Finset.mem_univ a₁)).symm
    have hmul_sign : boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) =
        w a₁ + ∑ a ∈ Finset.univ.erase a₁, w a * (boolSign (H i a₁) * boolSign (H i a)) := by
      rw [hsplit, mul_add, ← mul_assoc, mul_comm (boolSign _) (w a₁), mul_assoc, ← sq,
        boolSign_sq, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by ring
    have hnonneg : 0 ≤ boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) := by
      rw [hmul_sign]
      have hbound : -(1 - w a₁) ≤
          ∑ a ∈ Finset.univ.erase a₁, w a * (boolSign (H i a₁) * boolSign (H i a)) := by
        have h1 : ∀ a ∈ Finset.univ.erase a₁,
            -w a ≤ w a * (boolSign (H i a₁) * boolSign (H i a)) := fun a _ => by
          have hs : -1 ≤ boolSign (H i a₁) * boolSign (H i a) := by
            cases H i a₁ <;> cases H i a <;> norm_num [boolSign]
          nlinarith [hw_nn a]
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_neg_distrib, hrest_sum] at h2
        exact h2
      linarith
    have heq : |∑ a : α, w a * boolSign (H i a)| =
        boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) := by
      calc
        |∑ a : α, w a * boolSign (H i a)|
          = |boolSign (H i a₁)| * |∑ a : α, w a * boolSign (H i a)| := by
            rw [abs_boolSign, one_mul]
        _ = |boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a))| := (abs_mul _ _).symm
        _ = boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) := abs_of_nonneg hnonneg
    rw [heq, hmul_sign]
  simp_rw [habs, Finset.sum_add_distrib]
  have hcross : ∑ i : ι, ∑ a ∈ Finset.univ.erase a₁,
      w a * (boolSign (H i a₁) * boolSign (H i a)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [← Finset.mul_sum, sum_boolSign_mul_eq_zero hH (Finset.ne_of_mem_erase ha).symm, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

/-- Uniform pairwise-independent discrepancy bound: for any subset `S : Finset α` with
`2 ≤ S.card` and any pairwise-independent Boolean hash family `H`,
`𝔼_i[|∑_{a ∈ S} (-1)^{H i a}|] ≤ |S| / 2`. -/
theorem uniform_discrepancy_le_half {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {S : Finset α} (hS : 2 ≤ S.card) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, (if H i a then (-1 : ℝ) else 1)| ≤
      (S.card : ℝ) / 2 := by
  change (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, boolSign (H i a)| ≤ _
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne_i : Nonempty ι := hH.nonempty hSne.choose false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h4 : 4 ≤ S.card
  · have hsq_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2 =
        (S.card : ℝ) := by
      have : Nonempty S := hSne.coe_sort
      have hH_sub : IsPairwiseIndependentHash (fun i (x : S) => H i x.val) :=
        ⟨fun x y => hH.dens_filter_apply_eq x.val y,
          fun hne y₁ y₂ =>
            hH.dens_filter_apply_eq_and_apply_eq (Subtype.val_injective.ne hne) y₁ y₂⟩
      have h1 := expect_sq_weighted_sign_sum hH_sub (fun _ => (1 : ℝ))
      have hL (i : ι) : (∑ x : S, (1 : ℝ) * (if H i x.val = true then (-1 : ℝ) else 1)) =
          ∑ a ∈ S, boolSign (H i a) := by
        simp only [one_mul, boolSign]
        exact Finset.sum_coe_sort S fun a => if H i a = true then (-1 : ℝ) else 1
      have hR : (∑ _x : S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, mul_one]
      simp_rw [hL] at h1
      rwa [hR] at h1
    have hcs : (∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : ι => |∑ a ∈ S, boolSign (H i a)|)
      simpa only [Finset.card_univ, sq_abs] using h
    have hexp_sq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2 ≤
        (S.card : ℝ) := by
      rw [mul_pow, ← hsq_eq]
      have hdiv := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (Fintype.card ι : ℝ)))
      calc
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2
          = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2 := by
            rw [inv_pow]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
              ((Fintype.card ι : ℝ) * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2) := hdiv
        _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2 := by
            field_simp [hcard_pos.ne']
    have h4r : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h4
    have hsq_le : (S.card : ℝ) ≤ ((S.card : ℝ) / 2) ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, boolSign (H i a)| := by
      positivity
    nlinarith
  · have h23 : S.card = 2 ∨ S.card = 3 := by omega
    rcases h23 with h2 | h3
    · rw [Finset.card_eq_two] at h2
      obtain ⟨a₁, a₂, hne, rfl⟩ := h2
      have hterm (i : ι) : |boolSign (H i a₁) + boolSign (H i a₂)| =
          1 + boolSign (H i a₁) * boolSign (H i a₂) := by
        cases H i a₁ <;> cases H i a₂ <;> norm_num [boolSign]
      simp_rw [Finset.sum_pair hne, hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sum_boolSign_mul_eq_zero hH hne, add_zero,
        Finset.card_pair hne]
      field_simp [hcard_pos.ne']
      norm_num
    · rw [Finset.card_eq_three] at h3
      obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := h3
      have hterm (i : ι) :
          |boolSign (H i a₁) + (boolSign (H i a₂) + boolSign (H i a₃))| =
            (3 + boolSign (H i a₁) * boolSign (H i a₂) +
              boolSign (H i a₁) * boolSign (H i a₃) +
              boolSign (H i a₂) * boolSign (H i a₃)) / 2 := by
        cases H i a₁ <;> cases H i a₂ <;> cases H i a₃ <;> norm_num [boolSign]
      have hsum_triple (i : ι) :
          ∑ a ∈ ({a₁, a₂, a₃} : Finset α), boolSign (H i a) =
            boolSign (H i a₁) + (boolSign (H i a₂) + boolSign (H i a₃)) := by
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      have hcard3 : (({a₁, a₂, a₃} : Finset α).card : ℝ) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        norm_num
      simp_rw [hsum_triple, hterm, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_boolSign_mul_eq_zero hH h12, sum_boolSign_mul_eq_zero hH h13,
        sum_boolSign_mul_eq_zero hH h23]
      rw [hcard3]
      field_simp [hcard_pos.ne']
      linarith

/-- Sharp weighted pairwise-independent discrepancy bound: for any probability weights
`w : α → ℝ` (`0 ≤ w a`, `∑ w = 1`, `∀ a, w a ≤ 2 / 3`) and any pairwise-independent Boolean
hash family `H : ι → α → Bool`, `𝔼_i[|∑ a, w a * (-1)^{H i a}|] ≤ 2 / 3`. -/
theorem weighted_discrepancy_le_two_thirds [Fintype α] [Nonempty α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) (hw_max : ∀ a, w a ≤ 2 / 3) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * (if H i a then (-1 : ℝ) else 1)| ≤
      2 / 3 := by
  classical
  have hne_i : Nonempty ι := hH.nonempty (Classical.arbitrary α) false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨a₁, _, ha₁_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  by_cases hA : 1 / 2 ≤ w a₁
  · rw [weighted_discrepancy_eq_of_ge_half hH hw_nn hw_sum hA]
    exact hw_max a₁
  · change (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)| ≤ _
    push Not at hA
    have herase_ne : (Finset.univ.erase a₁).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
      rw [hempty, Finset.sum_empty, add_zero, hw_sum] at h1
      linarith
    obtain ⟨a₂, ha₂_mem, ha₂_max⟩ := Finset.exists_max_image _ w herase_ne
    have h12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂_mem).symm
    by_cases hB : 1 / 3 ≤ w a₂
    · let R : ℝ := ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a
      have hR_eq : R = 1 - w a₁ - w a₂ := by
        have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a₁) w ha₂_mem
        dsimp only [R]
        linarith
      have hpair_abs (i : ι) : |w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)| =
          w a₁ + w a₂ * (boolSign (H i a₁) * boolSign (H i a₂)) := by
        have hle : w a₂ ≤ w a₁ := ha₁_max a₂ (Finset.mem_univ _)
        cases H i a₁ <;> cases H i a₂ <;> simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
        · rw [abs_of_nonneg (by linarith [hw_nn a₁, hw_nn a₂])]; ring
        · rw [abs_of_nonneg (by linarith [hw_nn a₁, hw_nn a₂])]; ring
        · rw [abs_of_nonpos (by linarith [hw_nn a₁, hw_nn a₂])]; ring
        · rw [abs_of_nonpos (by linarith [hw_nn a₁, hw_nn a₂])]; ring
      have hpt (i : ι) : |∑ a : α, w a * boolSign (H i a)| ≤
          w a₁ + w a₂ * (boolSign (H i a₁) * boolSign (H i a₂)) + R := by
        have hsplit : ∑ a : α, w a * boolSign (H i a) =
            (w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)) +
              ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun a => w a * boolSign (H i a))
            (Finset.mem_univ a₁)
          have h2 := Finset.add_sum_erase (Finset.univ.erase a₁) (fun a => w a * boolSign (H i a))
            ha₂_mem
          linarith
        have hrest_le : |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)| ≤ R := by
          calc
            |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)|
              ≤ ∑ a ∈ (Finset.univ.erase a₁).erase a₂, |w a * boolSign (H i a)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = R := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [abs_mul, abs_boolSign, mul_one, abs_of_nonneg (hw_nn a)]
        rw [hsplit]
        calc
          |(w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)) +
              ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)|
            ≤ |w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)| +
                |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)| := abs_add_le _ _
          _ ≤ w a₁ + w a₂ * (boolSign (H i a₁) * boolSign (H i a₂)) + R := by
              rw [hpair_abs i]; linarith
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_boolSign_mul_eq_zero hH h12,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      have hrhs : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * w a₁ +
        (Fintype.card ι : ℝ) * R) =
          1 - w a₂ := by
        rw [hR_eq]
        field_simp [hcard_pos.ne']
        ring
      rw [hrhs] at hdiv
      linarith
    · push Not at hB
      have hsq_le : ∑ a : α, w a ^ 2 ≤ 4 / 9 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun a => w a ^ 2) (Finset.mem_univ a₁)
        have hrest_sq : ∑ a ∈ Finset.univ.erase a₁, w a ^ 2 ≤
            (1 / 3 : ℝ) * ∑ a ∈ Finset.univ.erase a₁, w a := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a ha => ?_
          have hle : w a ≤ 1 / 3 := (ha₂_max a ha).trans hB.le
          nlinarith [hw_nn a]
        have hrest_sum : ∑ a ∈ Finset.univ.erase a₁, w a = 1 - w a₁ := by
          have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
          linarith
        have hquad : w a₁ ^ 2 + (1 / 3 : ℝ) * (1 - w a₁) ≤ 4 / 9 := by
          nlinarith [hw_nn a₁]
        linarith
      have hcs : (∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : ι => |∑ a : α, w a * boolSign (H i a)|)
        simpa only [Finset.card_univ, sq_abs] using h
      have hexp_sq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2 ≤
          4 / 9 := by
        calc
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2
            = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2 := by
              rw [mul_pow, inv_pow]
          _ ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
                ((Fintype.card ι : ℝ) * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
          _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2 := by
              field_simp [hcard_pos.ne']
          _ = ∑ a : α, w a ^ 2 := expect_sq_weighted_sign_sum hH w
          _ ≤ 4 / 9 := hsq_le
      have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)| := by
        positivity
      nlinarith

end PairwiseDiscrepancy

end Cslib.Probability
