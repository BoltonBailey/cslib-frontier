/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Matrix/Mul.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Iterated matrix-vector products

Applying `x ↦ M *ᵥ x` `t` times is multiplying by `M ^ t`
(`Cslib.ForMathlib.Matrix.iterate_mulVec`): the orbit of a linear dynamical system `x ↦ M x` is
read from the powers of its matrix.

## Main results

* `Cslib.ForMathlib.Matrix.iterate_mulVec`: `(M *ᵥ ·)^[t] x = M ^ t *ᵥ x`.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

/-- The iterates of a matrix-vector product are the products with the powers. -/
theorem iterate_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (t : ℕ) (x : ι → R) : (M *ᵥ ·)^[t] x = (M ^ t) *ᵥ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]

end Cslib.ForMathlib.Matrix
