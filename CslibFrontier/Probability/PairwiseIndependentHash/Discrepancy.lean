/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Init
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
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
  moment `𝔼_i[(∑ a, w a * BitString.signVal (H i a))²] = ∑ a, (w a)²`.
* `Cslib.Probability.weighted_discrepancy_eq_of_ge_half`: exact
  weighted discrepancy `= w a₁` whenever `1 / 2 ≤ w a₁`.
* `Cslib.Probability.uniform_discrepancy_le_half`: uniform
  pairwise-independent discrepancy bound `≤ |S| / 2` for `|S| ≥ 2`.
* `Cslib.Probability.weighted_discrepancy_le_two_thirds`: sharp
  weighted discrepancy bound `≤ 2 / 3` when every weight is at most `2 / 3`.
-/

public section

noncomputable section

open Cslib Cslib.Probability
open scoped BigOperators

namespace Cslib.Probability

/-! ### 1. Pairwise-Independent Hash Discrepancy (Uniform `≤ t/2` and Weighted `≤ 2/3`) -/

section PairwiseDiscrepancy

variable {ι α : Type*} [Fintype ι]

/-- Cardinality of seeds hitting a given bit is `|ι| / 2` for a pairwise-independent hash family. -/
theorem card_filter_hash_eq {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (a : α) (b : Bool) :
    ((Finset.univ.filter fun i : ι => H i a = b).card : ℝ) = (Fintype.card ι : ℝ) / 2 := by
  have := hH.nonempty a b
  have hd : (((Finset.univ.filter fun i : ι => H i a = b).dens : ℚ≥0) : ℝ) = 1 / 2 := by
    simpa [Fintype.card_bool] using congrArg ((↑) : ℚ≥0 → ℝ) (hH.dens_filter_apply_eq a b)
  rw [Finset.nnratCast_dens, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
  linarith

/-- Cardinality of seeds hitting `(b₁, b₂)` on distinct `(a₁, a₂)` is `|ι| / 4`. -/
theorem card_filter_hash_pair_eq {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {a₁ a₂ : α} (hne_a : a₁ ≠ a₂) (b₁ b₂ : Bool) :
    ((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℝ) =
      (Fintype.card ι : ℝ) / 4 := by
  have := hH.nonempty a₁ b₁
  have hd : (((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).dens : ℚ≥0) : ℝ) =
      ((2 : ℝ) ^ 2)⁻¹ := by
    simpa [Fintype.card_bool] using
      congrArg ((↑) : ℚ≥0 → ℝ) (hH.dens_filter_apply_eq_and_apply_eq hne_a b₁ b₂)
  rw [Finset.nnratCast_dens, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
  linarith

/-- Zero covariance for distinct inputs:
`∑ i, BitString.signVal (H i a₁) * BitString.signVal (H i a₂) = 0`. -/
private theorem sum_signVal_mul_eq_zero {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    ∑ i : ι, BitString.signVal (H i a₁) * BitString.signVal (H i a₂) = 0 := by
  have h1 (i : ι) : BitString.signVal (H i a₁) * BitString.signVal (H i a₂) =
      (if H i a₁ = false ∧ H i a₂ = false then (1 : ℝ) else 0) +
      (if H i a₁ = true ∧ H i a₂ = true then 1 else 0) -
      (if H i a₁ = false ∧ H i a₂ = true then 1 else 0) -
      (if H i a₁ = true ∧ H i a₂ = false then 1 else 0) := by
    cases H i a₁ <;> cases H i a₂ <;> norm_num
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  rw [card_filter_hash_pair_eq hH hne false false, card_filter_hash_pair_eq hH hne true true,
    card_filter_hash_pair_eq hH hne false true, card_filter_hash_pair_eq hH hne true false]
  ring

/-- Average absolute value is bounded by `c ≥ 0` whenever the average square is at most `c²`. -/
private theorem inv_card_mul_sum_abs_le {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i ^ 2 ≤ c ^ 2) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |f i| ≤ c := by
  have h' : 𝔼 i : ι, |f i| ^ 2 ≤ c ^ 2 := by
    simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, sq_abs] using h
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Real.sqrt_sq hc] using
    Real.expect_le_sqrt_of_expect_sq_le (Finset.univ : Finset ι) h'

/-- Exact second moment of a weighted pairwise-independent sign sum:
`𝔼_i[(∑ a, w a * BitString.signVal (H i a))²] = ∑ a, (w a)²`. -/
theorem expect_sq_weighted_sign_sum [Fintype α] [Nonempty α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (w : α → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a : α, w a * BitString.signVal (H i a)) ^ 2 =
      ∑ a : α, w a ^ 2 := by
  classical
  have := hH.nonempty (Classical.arbitrary α) false
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i : ι, (∑ a : α, w a * BitString.signVal (H i a)) ^ 2 =
      ∑ a : α, ∑ b : α, (w a * w b) *
        ∑ i : ι, BitString.signVal (H i a) * BitString.signVal (H i b) := by
    calc ∑ i : ι, (∑ a : α, w a * BitString.signVal (H i a)) ^ 2
        = ∑ a : α, ∑ b : α, ∑ i : ι,
            (w a * w b) * (BitString.signVal (H i a) * BitString.signVal (H i b)) := by sum_ring
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [hsum]
  have hdiag (a : α) : ∑ b : α, (w a * w b) *
      ∑ i : ι, BitString.signVal (H i a) * BitString.signVal (H i b) =
      (Fintype.card ι : ℝ) * w a ^ 2 := by
    rw [Finset.sum_eq_single a
      (fun b _ hba => by rw [sum_signVal_mul_eq_zero hH hba.symm, mul_zero]) (by simp)]
    simp only [BitString.signVal_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    ring
  simp_rw [hdiag, ← Finset.mul_sum]
  field_simp

/-- Exact pairwise-independent discrepancy when a single weight satisfies `w a₁ ≥ 1 / 2`:
`𝔼_i[|∑ a, w a * BitString.signVal (H i a)|] = w a₁`. -/
theorem weighted_discrepancy_eq_of_ge_half [Fintype α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) {a₁ : α} (ha₁ : 1 / 2 ≤ w a₁) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * BitString.signVal (H i a)| =
      w a₁ := by
  classical
  have := hH.nonempty a₁ false
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrest_sum : ∑ a ∈ Finset.univ.erase a₁, w a = 1 - w a₁ := by
    linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)]
  have habs (i : ι) : |∑ a : α, w a * BitString.signVal (H i a)| =
      w a₁ + ∑ a ∈ Finset.univ.erase a₁,
        w a * (BitString.signVal (H i a₁) * BitString.signVal (H i a)) := by
    have hmul : BitString.signVal (H i a₁) * ∑ a : α, w a * BitString.signVal (H i a) =
        w a₁ + ∑ a ∈ Finset.univ.erase a₁,
          w a * (BitString.signVal (H i a₁) * BitString.signVal (H i a)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁), mul_add, ← mul_assoc,
        mul_comm (BitString.signVal _) (w a₁), mul_assoc, BitString.signVal_mul_self, mul_one,
        Finset.mul_sum]
      exact congrArg (w a₁ + ·) (Finset.sum_congr rfl fun a _ => by ring)
    have hrest_le : |∑ a ∈ Finset.univ.erase a₁,
        w a * (BitString.signVal (H i a₁) * BitString.signVal (H i a))| ≤ 1 - w a₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      rw [← hrest_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [abs_mul, abs_mul, BitString.abs_signVal, BitString.abs_signVal, mul_one, mul_one,
        abs_of_nonneg (hw_nn a)]
    calc |∑ a : α, w a * BitString.signVal (H i a)|
        = |BitString.signVal (H i a₁) * ∑ a : α, w a * BitString.signVal (H i a)| := by
          rw [abs_mul, BitString.abs_signVal, one_mul]
      _ = w a₁ + ∑ a ∈ Finset.univ.erase a₁,
            w a * (BitString.signVal (H i a₁) * BitString.signVal (H i a)) := by
          rw [hmul, abs_of_nonneg (by linarith [(abs_le.mp hrest_le).1])]
  simp_rw [habs, Finset.sum_add_distrib]
  have hcross : ∑ i : ι, ∑ a ∈ Finset.univ.erase a₁,
      w a * (BitString.signVal (H i a₁) * BitString.signVal (H i a)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [← Finset.mul_sum, sum_signVal_mul_eq_zero hH (Finset.ne_of_mem_erase ha).symm, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Uniform pairwise-independent discrepancy bound: for any subset `S : Finset α` with
`2 ≤ S.card` and any pairwise-independent Boolean hash family `H`,
`𝔼_i[|∑_{a ∈ S} BitString.signVal (H i a)|] ≤ |S| / 2`. -/
theorem uniform_discrepancy_le_half {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {S : Finset α} (hS : 2 ≤ S.card) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, BitString.signVal (H i a)| ≤
      (S.card : ℝ) / 2 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have := hH.nonempty hSne.choose false
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h4 : 4 ≤ S.card
  · refine inv_card_mul_sum_abs_le (by positivity) ?_
    have : Nonempty S := hSne.coe_sort
    have hH_sub : IsPairwiseIndependentHash (fun i (x : S) => H i x.val) :=
      ⟨fun x y => hH.dens_filter_apply_eq x.val y,
        fun hne y₁ y₂ => hH.dens_filter_apply_eq_and_apply_eq (Subtype.val_injective.ne hne) y₁ y₂⟩
    have hsq := expect_sq_weighted_sign_sum hH_sub (fun _ => (1 : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one] at hsq
    have hL (i : ι) : (∑ x : S, BitString.signVal (H i x.val)) =
        ∑ a ∈ S, BitString.signVal (H i a) :=
      Finset.sum_coe_sort S fun a => BitString.signVal (H i a)
    simp_rw [hL] at hsq
    rw [hsq]
    cast_nlinarith only [h4]
  · rcases (by omega : S.card = 2 ∨ S.card = 3) with h2 | h3
    · obtain ⟨a₁, a₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      have hterm (i : ι) : |BitString.signVal (H i a₁) + BitString.signVal (H i a₂)| =
          1 + BitString.signVal (H i a₁) * BitString.signVal (H i a₂) := by
        cases H i a₁ <;> cases H i a₂ <;> norm_num
      simp_rw [Finset.sum_pair hne, hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sum_signVal_mul_eq_zero hH hne, add_zero,
        Finset.card_pair hne]
      field_simp
      norm_num
    · obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
      have hterm (i : ι) :
          |∑ a ∈ ({a₁, a₂, a₃} : Finset α), BitString.signVal (H i a)| =
            (3 + BitString.signVal (H i a₁) * BitString.signVal (H i a₂) +
              BitString.signVal (H i a₁) * BitString.signVal (H i a₃) +
              BitString.signVal (H i a₂) * BitString.signVal (H i a₃)) / 2 := by
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
        cases H i a₁ <;> cases H i a₂ <;> cases H i a₃ <;> norm_num
      have hcard3 : (({a₁, a₂, a₃} : Finset α).card : ℝ) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        norm_num
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sum_signVal_mul_eq_zero hH h12, sum_signVal_mul_eq_zero hH h13,
        sum_signVal_mul_eq_zero hH h23, add_zero]
      rw [hcard3]
      field_simp
      exact le_rfl

/-- Sharp weighted pairwise-independent discrepancy bound: for any probability weights
`w : α → ℝ` (`0 ≤ w a`, `∑ w = 1`, `∀ a, w a ≤ 2 / 3`) and any pairwise-independent Boolean
hash family `H : ι → α → Bool`, `𝔼_i[|∑ a, w a * BitString.signVal (H i a)|] ≤ 2 / 3`. -/
theorem weighted_discrepancy_le_two_thirds [Fintype α] [Nonempty α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) (hw_max : ∀ a, w a ≤ 2 / 3) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * BitString.signVal (H i a)| ≤
      2 / 3 := by
  classical
  have := hH.nonempty (Classical.arbitrary α) false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨a₁, _, ha₁_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  by_cases hA : 1 / 2 ≤ w a₁
  · rw [weighted_discrepancy_eq_of_ge_half hH hw_nn hw_sum hA]
    exact hw_max a₁
  · have hrest_sum : ∑ a ∈ Finset.univ.erase a₁, w a = 1 - w a₁ := by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)]
    have herase_ne : (Finset.univ.erase a₁).Nonempty := by
      refine Finset.ne_empty_iff_nonempty.mp fun h => ?_
      rw [h, Finset.sum_empty] at hrest_sum
      linarith
    obtain ⟨a₂, ha₂_mem, ha₂_max⟩ := Finset.exists_max_image _ w herase_ne
    have h12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂_mem).symm
    by_cases hB : 1 / 3 ≤ w a₂
    · set R : ℝ := ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a
      have hR_eq : R = 1 - w a₁ - w a₂ := by
        linarith [Finset.add_sum_erase (Finset.univ.erase a₁) w ha₂_mem]
      have hpt (i : ι) : |∑ a : α, w a * BitString.signVal (H i a)| ≤
          w a₁ + w a₂ * (BitString.signVal (H i a₁) * BitString.signVal (H i a₂)) + R := by
        have hsplit : ∑ a : α, w a * BitString.signVal (H i a) =
            (w a₁ * BitString.signVal (H i a₁) + w a₂ * BitString.signVal (H i a₂)) +
              ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * BitString.signVal (H i a) := by
          linarith [Finset.add_sum_erase Finset.univ (fun a => w a * BitString.signVal (H i a))
            (Finset.mem_univ a₁), Finset.add_sum_erase (Finset.univ.erase a₁)
            (fun a => w a * BitString.signVal (H i a)) ha₂_mem]
        have hpair : |w a₁ * BitString.signVal (H i a₁) + w a₂ * BitString.signVal (H i a₂)| =
            w a₁ + w a₂ * (BitString.signVal (H i a₁) * BitString.signVal (H i a₂)) := by
          have hsign : BitString.signVal (H i a₁) *
              (w a₁ * BitString.signVal (H i a₁) + w a₂ * BitString.signVal (H i a₂)) =
              w a₁ + w a₂ * (BitString.signVal (H i a₁) * BitString.signVal (H i a₂)) := by
            rw [mul_add, ← mul_assoc, mul_comm (BitString.signVal _) (w a₁), mul_assoc,
              BitString.signVal_mul_self, mul_one]
            ring
          have hprod_ge :
              -w a₂ ≤ w a₂ * (BitString.signVal (H i a₁) * BitString.signVal (H i a₂)) := by
            have hle := BitString.signVal_mul_le_abs (H i a₁ ^^ H i a₂) (-w a₂)
            rw [BitString.signVal_xor, abs_neg, abs_of_nonneg (hw_nn a₂)] at hle
            linarith
          rw [← one_mul |w a₁ * BitString.signVal (H i a₁) + w a₂ * BitString.signVal (H i a₂)|,
            ← BitString.abs_signVal (H i a₁), ← abs_mul, hsign,
            abs_of_nonneg (by linarith [ha₁_max a₂ (Finset.mem_univ _)])]
        have hrest_le :
            |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * BitString.signVal (H i a)| ≤ R := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
          rw [abs_mul, BitString.abs_signVal, mul_one, abs_of_nonneg (hw_nn a)]
        rw [hsplit]
        linarith [abs_add_le
          (w a₁ * BitString.signVal (H i a₁) + w a₂ * BitString.signVal (H i a₂))
          (∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * BitString.signVal (H i a))]
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_signVal_mul_eq_zero hH h12,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      have hrhs : (Fintype.card ι : ℝ)⁻¹ *
          ((Fintype.card ι : ℝ) * w a₁ + (Fintype.card ι : ℝ) * R) = 1 - w a₂ := by
        rw [hR_eq]
        field_simp [hcard_pos.ne']
        ring
      linarith
    · refine inv_card_mul_sum_abs_le (by norm_num) ?_
      rw [expect_sq_weighted_sign_sum hH w]
      have hrest_sq : ∑ a ∈ Finset.univ.erase a₁, w a ^ 2 ≤ (1 / 3 : ℝ) * (1 - w a₁) := by
        rw [← hrest_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        have hle : w a ≤ 1 / 3 := (ha₂_max a ha).trans (le_of_not_ge hB)
        nlinarith [hw_nn a]
      have hsplit := Finset.add_sum_erase Finset.univ (fun a => w a ^ 2) (Finset.mem_univ a₁)
      nlinarith [hw_nn a₁]

end PairwiseDiscrepancy

end Cslib.Probability
