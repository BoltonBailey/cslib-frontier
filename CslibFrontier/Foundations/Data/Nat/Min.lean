/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Init.lean`)

public import CslibFrontier.Init

/-!
# Saturating natural-number arithmetic

Capping an accumulator before adding a nonnegative increment or multiplying by a natural number
does not change the final capped sum or product. This permits bounded counters to compute sums
and products without storing uncapped intermediate values.
-/

public section

namespace Nat

/-- Capping a summand at the final cap does not change a saturated natural-number sum. -/
theorem min_min_add (n a b : ℕ) : min n (min n a + b) = min n (a + b) := by
  omega

end Nat

namespace Cslib.ForMathlib.Nat

/-- Capping a multiplicand at the final cap does not change a saturated natural-number product. -/
theorem min_min_mul (n a b : ℕ) : min n (min n a * b) = min n (a * b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rcases le_total n a with ha | ha
    · rw [min_eq_left ha, min_eq_left (Nat.le_mul_of_pos_right n hb),
        min_eq_left (ha.trans (Nat.le_mul_of_pos_right a hb))]
    · rw [min_eq_right ha]

end Cslib.ForMathlib.Nat
