/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Data.Rat.LimitDenominator

/-!
# Tests for `Cslib.ForMathlib.Rat.limitDenominator`

Kernel evaluations (`decide +kernel`) of the best approximation with bounded denominator on the
boundary cases of the model: inputs already within the bound, integers, `M = 1`, exact ties on
both signs, negative inputs, a semiconvergent answer, and the tie cases of a fractional-N divider
with denominator bound `4095`. At positive bounds the expected values agree with CPython's
`Fraction.limit_denominator`. The zero-bound test checks Lean's identity fallback.
-/

open Cslib.ForMathlib.Rat

namespace Rat.LimitDenominatorTests

/-! ### The example of CPython's docstring

`311 / 99 = (3 + 14 * 22) / (1 + 14 * 7)` is a semiconvergent of `π`'s expansion `[3; 7, 15, …]`. -/

example : limitDenominator (314159265 / 100000000) 100 = 311 / 99 := by decide +kernel
example : limitDenominator (-314159265 / 100000000) 100 = -311 / 99 := by decide +kernel
example : limitDenominator (3141592653589793 / 1000000000000000) 1000000 = 3126535 / 995207 := by
  decide +kernel

/-! ### Inputs within the bound are returned unchanged; integers -/

example : limitDenominator (7 / 12) 12 = 7 / 12 := by decide +kernel
example : limitDenominator (-7 / 12) 100 = -7 / 12 := by decide +kernel
example : limitDenominator 5 1 = 5 := by decide +kernel
example : limitDenominator (-3) 7 = -3 := by decide +kernel

/-! ### `M = 1`: the nearest integer, ties to the smaller value -/

example : limitDenominator (7 / 3) 1 = 2 := by decide +kernel
example : limitDenominator (8 / 3) 1 = 3 := by decide +kernel
example : limitDenominator (1 / 2) 1 = 0 := by decide +kernel
example : limitDenominator (-1 / 2) 1 = -1 := by decide +kernel
example : limitDenominator (5 / 2) 1 = 2 := by decide +kernel

/-! ### Exact ties between Farey neighbours: the smaller denominator wins

`29 / 70` is the midpoint of `2 / 5` and `3 / 7` (Farey neighbours of order `7`); `5 / 12` is the
midpoint of `1 / 3` and `1 / 2` (order `3`). -/

example : limitDenominator (29 / 70) 7 = 2 / 5 := by decide +kernel
example : limitDenominator (5 / 12) 3 = 1 / 2 := by decide +kernel
example : limitDenominator (-5 / 12) 3 = -1 / 2 := by decide +kernel

example : IsFareyBracket (5 / 12) 3 1 3 1 2 := by
  constructor <;> decide +kernel

example : ∃ a b c d, IsFareyBracket (-2 : ℚ) 4 a b c d :=
  exists_isFareyBracket (-2) (by decide)

example : limitDenominator (3 / 2) 0 = 3 / 2 := by decide +kernel

/-! ### A semiconvergent answer

The convergents of `x = 5501 / 10000 = [0; 1, 1, 4, 2, 24, 1, 1, 4, 2]` with denominator at most
`5` are `0`, `1`, `1 / 2`; the answer `3 / 5 = (1 + 2 * 1) / (1 + 2 * 2)` is a semiconvergent. -/

example : limitDenominator (5501 / 10000) 5 = 3 / 5 := by decide +kernel

/-! ### Fractional-N ties at the denominator bound `4095` -/

example : limitDenominator (1 / 8190) 4095 = 0 := by decide +kernel
example : limitDenominator (8189 / 8190) 4095 = 1 := by decide +kernel
example : limitDenominator (2 / 8190) 4095 = 1 / 4095 := by decide +kernel

/-! ### The specification at a tie: both neighbours are best, `limitDenominator` picks one -/

example : IsBestApprox (5 / 12) 3 (1 / 3) ∧ IsBestApprox (5 / 12) 3 (1 / 2) := by
  have h := isBestApprox_limitDenominator (5 / 12) (M := 3) (by decide)
  have e : limitDenominator (5 / 12) 3 = 1 / 2 := by decide +kernel
  rw [e] at h
  refine ⟨⟨by decide +kernel, fun s hs => (h.2 s hs).trans_eq' ?_⟩, h⟩
  decide +kernel

end Rat.LimitDenominatorTests
