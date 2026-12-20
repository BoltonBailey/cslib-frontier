/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.ZMod.CircleCard
import Mathlib.Data.Nat.Prime.Basic

/-!
# Tests for `CslibFrontier.Foundations.Data.ZMod.CircleCard`

Concrete witnesses at `p = 3` and `p = 7` for `Cslib.ForMathlib.ZMod.sq_add_sq_eq_zero_iff`,
`Cslib.ForMathlib.ZMod.card_sq_add_sq_eq_zero`, and
`Cslib.ForMathlib.ZMod.card_sq_add_sq_eq_of_ne_zero`, and zero-`Real`
assertions.
-/

assert_not_exists Real

public section

namespace CslibFrontierTests.Foundations.Data.ZMod.SumOfTwoSquares

open Finset
open Cslib.ForMathlib.ZMod (sq_add_sq_eq_zero_iff card_sq_add_sq_eq_zero
  card_sq_add_sq_eq_of_ne_zero)

/-- Public test witness to satisfy the module linter. -/
public theorem testSumOfTwoSquares : True := trivial

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example :
    ((2 : ZMod 7) ^ 2 + (3 : ZMod 7) ^ 2 ≠ 0) ∧
      ((0 : ZMod 7) ^ 2 + (0 : ZMod 7) ^ 2 = 0) := by
  refine ⟨fun h => ?_, (sq_add_sq_eq_zero_iff (p := 7) (by decide) 0 0).mpr ⟨rfl, rfl⟩⟩
  have h0 := (sq_add_sq_eq_zero_iff (p := 7) (by decide) 2 3).mp h
  exact (by decide : (2 : ZMod 7) ≠ 0) h0.1

example :
    #(univ.filter fun q : ZMod 3 × ZMod 3 => q.1 ^ 2 + q.2 ^ 2 = 0) = 1 ∧
      #(univ.filter fun q : ZMod 3 × ZMod 3 => q.1 ^ 2 + q.2 ^ 2 = 2) = 4 ∧
      #(univ.filter fun q : ZMod 7 × ZMod 7 => q.1 ^ 2 + q.2 ^ 2 = 0) = 1 ∧
      #(univ.filter fun q : ZMod 7 × ZMod 7 => q.1 ^ 2 + q.2 ^ 2 = 3) = 8 :=
  ⟨card_sq_add_sq_eq_zero (p := 3) (by decide),
    card_sq_add_sq_eq_of_ne_zero (p := 3) (by decide) (by decide),
    card_sq_add_sq_eq_zero (p := 7) (by decide),
    card_sq_add_sq_eq_of_ne_zero (p := 7) (by decide) (by decide)⟩

end CslibFrontierTests.Foundations.Data.ZMod.SumOfTwoSquares
