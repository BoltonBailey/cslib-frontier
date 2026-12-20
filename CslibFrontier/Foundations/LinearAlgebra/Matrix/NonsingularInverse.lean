/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nonsingular matrix inverses under ring homomorphisms

## Main results

* `Cslib.ForMathlib.Matrix.map_nonsing_inv`: the inverse of a square matrix over a field commutes
  with a ring homomorphism to a field.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of a square matrix over a field commutes with a ring homomorphism to a
field. -/
theorem map_nonsing_inv {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (M : Matrix n n K) : M⁻¹.map f = (M.map f)⁻¹ := by
  by_cases h : IsUnit M.det
  · refine (inv_eq_right_inv ?_).symm
    rw [← f.mapMatrix_apply, ← f.mapMatrix_apply, ← map_mul, mul_nonsing_inv _ h, map_one]
  · have h' : ¬IsUnit (M.map f).det := by
      rw [← f.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero, ne_eq, map_eq_zero,
        not_not]
      simpa [isUnit_iff_ne_zero] using h
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h']
    ext
    simp

end Cslib.ForMathlib.Matrix
