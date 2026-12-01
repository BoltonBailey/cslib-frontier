/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DegreeBound

/-!
# Ordinary-Import Tests for Quadratic Degree Bound from Approximate Degree

Exercises `spectralSensitivity_le_approxDegree`, `degree_le_approxDegree_sq`, and
`degree_le_four_mul_approxDegree_sq` on concrete Boolean functions.
-/

open Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

namespace CslibFrontierTests.Computability.QueryComplexity.ApproximateDegree.DegreeBound

/-- Quadratic degree bound at `ε = 1 / 6` for `2`-variable `AND`. -/
example :
    let f : BooleanFunction 2 := fun x ↦ x 0 && x 1
    Cslib.QueryComplexity.degree f ≤
      4 * Cslib.QueryComplexity.approxDegree (1 / 6 : ℝ≥0) f ^ 2 :=
  degree_le_four_mul_approxDegree_sq (fun x ↦ x 0 && x 1)

/-- Spectral sensitivity bound at `ε = 0` for `2`-variable `XOR`. -/
example :
    let f : BooleanFunction 2 := fun x ↦ xor (x 0) (x 1)
    Cslib.BitString.spectralSensitivity f ≤
      ((1 + 2 * ((0 : ℝ≥0) : ℝ)) / (1 - 2 * ((0 : ℝ≥0) : ℝ))) *
        (Cslib.QueryComplexity.approxDegree (0 : ℝ≥0) f : ℝ) :=
  spectralSensitivity_le_approxDegree (fun x ↦ xor (x 0) (x 1)) (by norm_num)

end CslibFrontierTests.Computability.QueryComplexity.ApproximateDegree.DegreeBound
