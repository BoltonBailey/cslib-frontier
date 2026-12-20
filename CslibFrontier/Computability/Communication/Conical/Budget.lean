/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norm budgets for conical lifting

The free part and the two parts fixing a bit together cost at most the second moment
of the input density when each fixed bit costs `m / 5`. These arithmetic estimates use
the respective bounds for small and large deviations from the uniform density.
-/

public section

namespace Cslib.Communication.Conical

/-- The combined norm bound for a small deviation. The arithmetic uses only `m ≥ 10`. -/
theorem small_budget {P m : ℝ} (hm : 10 ≤ m) :
    (1 + (50 / m ^ 4 + 2 / m ^ 2) * P ^ 2) +
      m / 5 * (2 * m * 101 * (P ^ 2 / m ^ 4) + 2 * (50 * P ^ 2 / m ^ 4 + 4 * P ^ 2 / m ^ 2))
      ≤ 1 + P ^ 2 := by
  have hm0 : 0 < m := by linarith
  have h (i : ℕ) := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ m ^ i * P ^ 2)
  field_simp
  linarith only [h 0, h 1, h 2, h 3, sq_nonneg P]

/-- For a large deviation the term `m ^ 2 / 10` can be charged to `P ^ 2`. -/
theorem large_budget {P m : ℝ} (hm : 10 ≤ m) (hP : m / 2 < P) :
    4 * (1 + P ^ 2 / 100) +
      m / 5 * (2 * ((1 + P ^ 2) / m) + m / 2 * (1 + P ^ 2 / m ^ 4))
      ≤ 1 + P ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hm2 : 100 ≤ m ^ 2 := by nlinarith
  have hP2 : m ^ 2 ≤ 4 * P ^ 2 := by nlinarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hP2 (sq_nonneg m),
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg P),
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg m), sq_nonneg m]

end Cslib.Communication.Conical
