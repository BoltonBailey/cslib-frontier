/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module
-- upstream: local-only (regression tests)

import CslibFrontier.Algorithms.PolynomialArithmetic.FastHalfGCD
import Mathlib.Tactic.Ring

/-! # Ordinary-import client for `FastHalfGCD`

Exercises `fastInvMod_spec` over `ZMod 3` on a nonconstant modulus `M = X ^ 2 + 1` and `G = X`,
proving coprimality from `(-X) * X + M = 1`.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.FastHalfGCD

open Polynomial Cslib.Algorithms.PolynomialArithmetic

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem zmod3_inv_example :
    ∃ U : (ZMod 3)[X],
      fastInvMod (X : (ZMod 3)[X]) (X ^ 2 + 1) = some U ∧
      (U * X) % (X ^ 2 + 1) = 1 % (X ^ 2 + 1) := by
  have hM : (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
    simp at h0
  have hcop : IsCoprime (X : (ZMod 3)[X]) (X ^ 2 + 1) :=
    ⟨-X, 1, by ring⟩
  exact (fastInvMod_spec hM).1 hcop

end CslibFrontierTests.FastHalfGCD
