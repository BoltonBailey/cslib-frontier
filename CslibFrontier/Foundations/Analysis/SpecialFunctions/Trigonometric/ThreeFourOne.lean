/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith

/-!
# The `3-4-1` Trigonometric Positivity Inequality

Provides the classical `3-4-1` cosine-polynomial nonnegativity inequality
`0 ≤ 3 + 4 * cos θ + cos (2 * θ) = 2 * (1 + cos θ) ^ 2`, together with its indexed
`Finset.range 3` coefficient form (`threeFourOneCoeff` and `threeFourOneCoeff_cos_nonneg`),
shared across Dirichlet `L`-function and Dedekind zeta `3-4-1` positivity proofs.

## Main definitions

* `Cslib.ForMathlib.Real.threeFourOneCoeff`: coefficient sequence `0 ↦ 3`, `1 ↦ 4`, `2 ↦ 1`,
  and `k ↦ 0` (`k ≥ 3`).

## Main results

* `Cslib.ForMathlib.Real.three_add_four_cos_add_cos_two_mul_nonneg`:
  `0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)` for all `θ : ℝ`.
* `Cslib.ForMathlib.Real.threeFourOneCoeff_cos_nonneg`:
  `0 ≤ ∑ k ∈ Finset.range 3, threeFourOneCoeff k * Real.cos (k * θ)` for all `θ : ℝ`.
-/

public section

namespace Cslib.ForMathlib.Real

/-- Coefficient sequence `0 ↦ 3`, `1 ↦ 4`, `2 ↦ 1`, `k ↦ 0` (`k ≥ 3`) for the classical
`3 + 4 cos θ + cos (2θ) = 2 (1 + cos θ) ^ 2` trigonometric polynomial. -/
@[expose] def threeFourOneCoeff (k : ℕ) : ℝ :=
  match k with | 0 => 3 | 1 => 4 | 2 => 1 | _ => 0

/-- Elementary `3-4-1` cosine positivity: `0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)`. -/
theorem three_add_four_cos_add_cos_two_mul_nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  linarith [sq_nonneg (1 + Real.cos θ)]

/-- Indexed `Finset.range 3` form of `three_add_four_cos_add_cos_two_mul_nonneg`:
`0 ≤ ∑ k ∈ Finset.range 3, threeFourOneCoeff k * Real.cos (k * θ)`. -/
theorem threeFourOneCoeff_cos_nonneg (θ : ℝ) :
    0 ≤ ∑ k ∈ Finset.range 3, threeFourOneCoeff k * Real.cos (k * θ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    threeFourOneCoeff, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  exact three_add_four_cos_add_cos_two_mul_nonneg θ

end Cslib.ForMathlib.Real
