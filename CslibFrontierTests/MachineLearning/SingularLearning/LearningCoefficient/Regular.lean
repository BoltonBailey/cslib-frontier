/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Regular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for the learning coefficient of a regular minimum

Checks for `CslibFrontier/MachineLearning/SingularLearning/LearningCoefficient/Regular.lean`:

* the squared distance on `EuclideanSpace ℝ (Fin n)` has coefficient `n / 2`;
* in the zero-dimensional space the coefficient is `0`;
* on the real line the coefficient is `1 / 2`;
* `x ^ 2 + x ^ 4` lies between `x ^ 2` and `2 x ^ 2` near `0`, so its coefficient at `0` is
  `1 / 2` by the regular-minimum statement.
-/

public section

namespace CslibFrontierTests.LearningCoefficientRegular

open Cslib.MachineLearning Filter MeasureTheory Module
open scoped Topology

/-- The squared distance on `EuclideanSpace ℝ (Fin n)` has coefficient `n / 2`. -/
example (n : ℕ) (w₀ : EuclideanSpace ℝ (Fin n)) :
    learningCoeff (fun w => ‖w - w₀‖ ^ 2) w₀ = (((n : ℝ) / 2 : ℝ) : EReal) := by
  rw [learningCoeff_norm_sub_sq, finrank_euclideanSpace_fin]

/-- In the zero-dimensional space the coefficient is `0`. -/
example (w₀ : EuclideanSpace ℝ (Fin 0)) :
    learningCoeff (fun w => ‖w - w₀‖ ^ 2) w₀ = 0 := by
  rw [learningCoeff_norm_sub_sq, finrank_euclideanSpace_fin]
  norm_num

/-- On the real line the coefficient is `1 / 2`. -/
example (x₀ : ℝ) : learningCoeff (fun x => ‖x - x₀‖ ^ 2) x₀ = ((1 / 2 : ℝ) : EReal) := by
  rw [learningCoeff_norm_sub_sq, finrank_self]
  norm_num

/-- `x ^ 2 + x ^ 4` lies between `x ^ 2` and `2 x ^ 2` for `|x| < 1`, so its coefficient at `0` is
`1 / 2`. -/
example : learningCoeff (fun x : ℝ => x ^ 2 + x ^ 4) 0 = ((1 / 2 : ℝ) : EReal) := by
  rw [learningCoeff_eq_of_sq_le_of_le_sq (c := 1) (C := 2) one_pos, finrank_self]
  · norm_num
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, one_mul]
    have hx2 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    constructor
    · nlinarith [pow_two_nonneg (x ^ 2)]
    · nlinarith [pow_two_nonneg x]

end CslibFrontierTests.LearningCoefficientRegular
