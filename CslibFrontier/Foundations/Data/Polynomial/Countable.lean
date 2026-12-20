/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finsupp.Encodable

/-!
# Countability of polynomials

A polynomial is determined by its finitely supported coefficients, so polynomials over a
countable semiring form a countable type.

## Main results

- `Cslib.ForMathlib.Polynomial.instCountable`: `R[X]` is countable whenever `R` is.
-/

public section

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial

/-- Polynomials over a countable semiring form a countable type. -/
instance instCountable {R : Type*} [Semiring R] [Countable R] : Countable R[X] :=
  Function.Injective.countable (f := fun p : R[X] => p.coeff)
    fun _ _ h => AddMonoidAlgebra.ext h

end Cslib.ForMathlib.Polynomial
