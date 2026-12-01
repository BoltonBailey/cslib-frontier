/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Foundations.Combinatorics.Design.PolynomialInterpolation
import Mathlib.Data.ZMod.Basic

/-!
# Ordinary-import tests for `PolynomialInterpolation`

Exercises both the `d > |F|` coefficient-vector vs. graph distinction (over `ZMod 2` with `d = 3`,
`0` and `X ^ 2 + X` have identical graphs) and a point set containing two distinct values at the
same first coordinate.
-/

namespace CslibFrontierTests.PolynomialInterpolation

open Cslib Finset

/-- Over `ZMod 2` with `d = 3`, the coefficient vectors `![0, 0, 0]` (zero polynomial) and
`![0, 1, 1]` (`X ^ 2 + X`) produce the exact same graph, and both are counted by
`card_polynomialBlock_containing_eq` on `S = {(0, 0), (1, 0)}`. -/
example :
    Cslib.polynomialBlock (ZMod 2) 3 ![0, 0, 0] =
      Cslib.polynomialBlock (ZMod 2) 3 ![0, 1, 1] := by
  decide

example :
    (Finset.univ.filter fun c : Fin 3 → ZMod 2 =>
      ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 2)) ⊆
        Cslib.polynomialBlock (ZMod 2) 3 c).card = 2 := by
  have h := Cslib.card_polynomialBlock_containing_eq (F := ZMod 2) (d := 3)
    ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 2)) (by decide) (by decide)
  simpa using h

/-- A point set with two distinct second coordinates at the same first coordinate satisfies the
upper bound `card_polynomialBlock_containing_le` (in fact no polynomial graph contains it). -/
example :
    (Finset.univ.filter fun c : Fin 2 → ZMod 2 =>
      ({(0, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) ⊆
        Cslib.polynomialBlock (ZMod 2) 2 c).card ≤ 1 := by
  have h := Cslib.card_polynomialBlock_containing_le (F := ZMod 2) (d := 2)
    ({(0, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) (by decide)
  simpa using h

end CslibFrontierTests.PolynomialInterpolation
