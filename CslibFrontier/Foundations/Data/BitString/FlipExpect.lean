/-
Copyright (c) 2026 OpenAI, Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/BitString.lean`)

public import Cslib.Init
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.BitString.Flip

/-!
# Cube-average invariance under single-coordinate bit flips

Flipping a single coordinate permutes the Boolean cube `ι → Bool`, so it preserves uniform averages
(`𝔼 x, ...`) over the cube (`BitString.expect_update_not`).

This module separates the `Mathlib.Algebra.BigOperators.Expect`-dependent average-invariance lemma
from `CslibFrontier.Foundations.Data.BitString.Flip` so downstream modules that only use bit flips
and cube sums do not pull `Mathlib.Algebra.BigOperators.Expect` into their public import closure.

## Main results

* `Cslib.BitString.expect_update_not`: flipping one coordinate permutes the cube, so it preserves
  averages over the cube.
-/

public section

namespace Cslib.BitString

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Flipping coordinate `i` permutes the cube, so it preserves averages over the cube. -/
theorem expect_update_not {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (i : ι)
    (F : (ι → Bool) → M) : 𝔼 x, F (Function.update x i (!x i)) = 𝔼 x, F x :=
  Fintype.expect_equiv (flipOn_involutive {i}).toPerm _ _ fun x => by
    rw [Function.Involutive.coe_toPerm, flipOn_singleton]

end Cslib.BitString
