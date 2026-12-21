/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for distinguishing signals in correlated Gaussian noise)

import CslibFrontier.Probability.Distinguishing.CovarianceFloor

/-!
# Correlated Gaussian noise with a white floor: an instance

Two samples per trace with noise covariance `K = [[2, 1], [1, 2]]`, whose eigenvalues are `1` and
`3`: the samples are correlated, and `K - I = [[1, 1], [1, 1]]`, the outer product of `u = (1, 1)`
with itself, is positive semidefinite, so the floor is `σ² = 1`. With mean traces at most `1/10`
apart per trace in Euclidean norm, `25` traces give every test advantage at most `1/4`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp

namespace Cslib.Probability.CovarianceFloorTest

/-- Two correlated samples per trace with covariance `[[2, 1], [1, 2]]` and floor `σ² = 1`:
`25` traces whose means differ by at most `1/10` per trace give advantage at most `1/4`. -/
example {s₀ s₁ : Fin 25 → Fin 2 → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 10) ^ 2)
    {A : Set (Fin 25 → Fin 2 → ℝ)} :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) !![2, 1; 1, 2]).map ofLp).real A -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) !![2, 1; 1, 2]).map ofLp).real
          A| ≤
      1 / 4 := by
  have hK : (!![2, 1; 1, 2] - (1 : ℝ) • 1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have h : (!![2, 1; 1, 2] - (1 : ℝ) • 1 : Matrix (Fin 2) (Fin 2) ℝ) =
        vecMulVec ![1, 1] (star ![1, 1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec]
    rw [h]
    exact posSemidef_vecMulVec_self_star _
  refine (abs_measureReal_pi_multivariateGaussian_sub_le one_pos (fun _ => hK) hs).trans_eq ?_
  rw [show ((25 : ℕ) : ℝ) * (1 / 10) ^ 2 / (4 * 1) = (1 / 4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

end Cslib.Probability.CovarianceFloorTest
