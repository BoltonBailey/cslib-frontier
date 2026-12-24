/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A rational lower bound for log ratios

`Cslib.ForMathlib.Real.two_mul_sub_le_mul_log_div` gives a denominator-free form of
`2 (x - y) / (x + y) ≤ log (x / y)` for `0 < y ≤ x`.
`Cslib.ForMathlib.Real.log_le_sub_inv_div_two` and `Cslib.ForMathlib.Real.sub_inv_div_two_le_log`
compare `log x` with `(x - x⁻¹) / 2 = sinh (log x)`: it is an upper bound for `x ≥ 1` and a lower
bound for `0 < x ≤ 1`.
-/

public section

open Real in
/-- A rational lower bound on the log likelihood ratio above one. -/
theorem Cslib.ForMathlib.Real.two_mul_sub_le_mul_log_div {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2 * (x - y) ≤ (x + y) * log (x / y) := by
  have hx := hy.trans_le hxy
  have hh := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hy.le)
  rw [show 1 + (x - y) / y = x / y by field_simp; ring] at hh
  rw [← div_le_iff₀' (by positivity : 0 < x + y)]
  convert hh using 1
  field_simp
  ring

/-- `log x ≤ (x - x⁻¹) / 2` for `x ≥ 1`: this is `u ≤ sinh u` at `u = log x`. -/
theorem Cslib.ForMathlib.Real.log_le_sub_inv_div_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 :=
  (Real.self_le_sinh_iff.2 (Real.log_nonneg hx)).trans (Real.sinh_log (by linarith)).le

/-- `(x - x⁻¹) / 2 ≤ log x` for `0 < x ≤ 1`, the reflection of `log_le_sub_inv_div_two`. -/
theorem Cslib.ForMathlib.Real.sub_inv_div_two_le_log {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    (x - x⁻¹) / 2 ≤ Real.log x := by
  have := log_le_sub_inv_div_two ((one_le_inv₀ h0).2 h1)
  rw [Real.log_inv, inv_inv] at this
  linarith
