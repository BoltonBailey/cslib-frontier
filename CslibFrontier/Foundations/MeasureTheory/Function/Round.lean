/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Function/Floor.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Measurability of nearest-integer rounding

## Main results

* `Cslib.ForMathlib.MeasureTheory.measurable_round`: nearest-integer rounding `round : ℝ → ℤ` is
  measurable.
-/

public section

namespace Cslib.ForMathlib.MeasureTheory

open _root_.MeasureTheory

/-- Nearest-integer rounding `round : ℝ → ℤ` is measurable. -/
@[fun_prop]
theorem measurable_round : Measurable (round : ℝ → ℤ) := by
  have hfun : (round : ℝ → ℤ) = fun t => (⌊2 * t⌋ + 1) / 2 := funext round_eq_div
  rw [hfun]
  exact (measurable_of_countable (fun n : ℤ => (n + 1) / 2)).comp
    (Int.measurable_floor.comp (measurable_const_mul 2))

end Cslib.ForMathlib.MeasureTheory
