/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A rational lower bound for log ratios

`Cslib.ForMathlib.Real.two_mul_sub_le_mul_log_div` gives a denominator-free form of
`2 (x - y) / (x + y) ≤ log (x / y)` for `0 < y ≤ x`.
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
