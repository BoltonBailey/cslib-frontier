/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# L₂-to-L₁ near-uniformity criterion

A normalized real vector `v : α → ℝ` (`∑ i, v i = 1`) on a finite nonempty `m`-element type `α`
whose squared L₂ norm satisfies `∑ i, v i ^ 2 ≤ (1 + β) ^ 2 / m` for some `β ∈ [0, 1]` has L₁
distance from the uniform distribution at most `√(3β)`.

## Main results

* `Cslib.Probability.sq_l1_sub_uniform_le`: Cauchy–Schwarz L₁-to-L₂ bound against the uniform
  vector for any normalized real vector.
* `Cslib.Probability.sum_sq_sub_inv_card`: L₂ expansion around uniform for normalized vectors.
* `Cslib.Probability.inv_two_mul_le_sum_sq_sub_uniform`: L₂ lower bound from uniform for
  small-support normalized vectors.
* `Cslib.Probability.l1_sub_uniform_le_sqrt_three_mul`: L₂-to-L₁ near-uniformity bound.
-/

public section

namespace Cslib.Probability

open Finset
open scoped BigOperators

/-- Expanding the squared L₂ distance from uniform: for any normalized real vector `v : α → ℝ`
(`∑ i, v i = 1`) on a nonempty finite type `α`,
`∑ i, (v i - 1 / |α|) ^ 2 = ∑ i, v i ^ 2 - 1 / |α|`. -/
theorem sum_sq_sub_inv_card {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hsum : ∑ i, v i = 1) :
    ∑ i : α, (v i - 1 / (Fintype.card α : ℝ)) ^ 2 =
      ∑ i : α, v i ^ 2 - 1 / (Fintype.card α : ℝ) := by
  have hm : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∑ i : α, (v i - 1 / (Fintype.card α : ℝ)) ^ 2 =
      ∑ i : α, v i ^ 2 - 2 * (1 / (Fintype.card α : ℝ)) * (∑ i : α, v i) +
        (Fintype.card α : ℝ) * (1 / (Fintype.card α : ℝ)) ^ 2 := by
    simp_rw [sub_sq]
    sum_ring
  rw [hexp, hsum]
  field_simp
  ring

/-- **Cauchy–Schwarz `L₁`-to-`L₂` bound against the uniform vector**: for any normalized real
vector `v : α → ℝ` on a nonempty finite type `α` with `∑ i, v i = 1`,
`(∑ i, |v i - 1 / |α||) ^ 2 ≤ |α| * ∑ i, v i ^ 2 - 1`. -/
theorem sq_l1_sub_uniform_le {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hsum : ∑ i, v i = 1) :
    (∑ i, |v i - 1 / (Fintype.card α : ℝ)|) ^ 2 ≤
      (Fintype.card α : ℝ) * ∑ i, v i ^ 2 - 1 := by
  have hm : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => |v i - 1 / (Fintype.card α : ℝ)|)
  simp only [Finset.card_univ, sq_abs, sum_sq_sub_inv_card v hsum] at hcs
  rwa [mul_sub, mul_one_div_cancel hm] at hcs

/-- A normalized real vector `v : α → ℝ` (`∑ i, v i = 1`) concentrating sum `1` on a subset `S`
(`∑ i ∈ S, v i = 1`) of size at most `D` with `2 * D ≤ |α|` has squared L₂ distance at least
`(2 * D)⁻¹` from uniform. -/
theorem inv_two_mul_le_sum_sq_sub_uniform {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (S : Finset α) (hsum : ∑ i, v i = 1) (hSsum : ∑ i ∈ S, v i = 1)
    {D : ℕ} (hSD : S.card ≤ D) (hDM : 2 * D ≤ Fintype.card α) :
    (2 * (D : ℝ))⁻¹ ≤ ∑ i : α, (v i - 1 / (Fintype.card α : ℝ)) ^ 2 := by
  have hSpos : 0 < S.card := Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty fun h => by
    simp [h] at hSsum
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hSpos.trans_le hSD
  have hcs : 1 ≤ (S.card : ℝ) * ∑ i ∈ S, v i ^ 2 := by
    simpa only [hSsum, one_pow] using sq_sum_le_card_mul_sum_sq (s := S) (f := v)
  have hsub : ∑ i ∈ S, v i ^ 2 ≤ ∑ i : α, v i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hp2_ge : (D : ℝ)⁻¹ ≤ ∑ i : α, v i ^ 2 :=
    (inv_le_iff_one_le_mul₀' hD0).mpr <| hcs.trans <| mul_le_mul (by exact_mod_cast hSD) hsub
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hD0.le
  have hMinv : (Fintype.card α : ℝ)⁻¹ ≤ (2 * (D : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast hDM)
  rw [sum_sq_sub_inv_card v hsum, one_div]
  linarith [show (2 * (D : ℝ))⁻¹ = (D : ℝ)⁻¹ - (2 * (D : ℝ))⁻¹ by field_simp; ring]

/-- **L₂-to-L₁ near-uniformity criterion**:
If a normalized vector `v : α → ℝ` on a nonempty finite type `α` satisfies
`∑ i, v i = 1` and `∑ i, v i ^ 2 ≤ (1 + β) ^ 2 / |α|` for `β ∈ [0, 1]`, then
`∑ i, |v i - 1 / |α|| ≤ √(3β)`. -/
theorem l1_sub_uniform_le_sqrt_three_mul {α : Type*} [Fintype α] [Nonempty α]
    (v : α → ℝ) (hsum : ∑ i, v i = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hl2 : ∑ i, v i ^ 2 ≤ (1 + β) ^ 2 / Fintype.card α) :
    ∑ i, |v i - 1 / (Fintype.card α : ℝ)| ≤ Real.sqrt (3 * β) := by
  have hm : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  refine Real.le_sqrt_of_sq_le <| (sq_l1_sub_uniform_le v hsum).trans ?_
  have h := mul_le_mul_of_nonneg_left hl2 hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at h
  nlinarith

end Cslib.Probability
