/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Elementary Base-2 Logarithm and Square-Root Scaling Bounds

Low-fan-out elementary bounds on `Real.logb 2` and `Real.sqrt` shared across circuit shrinkage,
expander products, and communication-complexity lower bounds without touching the high-fan-in
`Logb` or `Sqrt` hubs.

## Main results

* `Cslib.ForMathlib.Real.one_le_logb_two`: `1 ≤ Real.logb 2 x` whenever `2 ≤ x`.
* `Cslib.ForMathlib.Real.logb_two_mul`: `Real.logb 2 (2 * x) = 1 + Real.logb 2 x` whenever `x ≠ 0`.
* `Cslib.ForMathlib.Real.sqrt_le_mul_sqrt`: `Real.sqrt x ≤ c * Real.sqrt y` whenever `0 ≤ c` and
  `x ≤ c ^ 2 * y`.
-/

public section

namespace Cslib.ForMathlib.Real

/-- For `2 ≤ x`, `1 ≤ Real.logb 2 x`. -/
theorem one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hx

/-- For nonzero `x`, `Real.logb 2 (2 * x) = 1 + Real.logb 2 x`. -/
theorem logb_two_mul {x : ℝ} (hx : x ≠ 0) : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
  rw [Real.logb_mul two_ne_zero hx, Real.logb_self_eq_one one_lt_two]

/-- Square-root scaling: if `0 ≤ c` and `x ≤ c ^ 2 * y`, then `Real.sqrt x ≤ c * Real.sqrt y`. -/
theorem sqrt_le_mul_sqrt {x y c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2 * y) :
    Real.sqrt x ≤ c * Real.sqrt y := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

end Cslib.ForMathlib.Real
