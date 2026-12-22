/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The Gaussian rationals in the complex numbers

Exact computations with complex numbers whose real and imaginary parts are rational use Mathlib's
`QuadraticAlgebra ℚ (-1) 0 = ℚ(i)`, whose arithmetic, conjugation and norm `re² + im²` the kernel
evaluates. Its embedding `Cslib.LinearAlgebra.toComplex` into `ℂ` sends the generator to `I`;
it commutes with conjugation and turns the norm into the squared modulus, so exact checks over
`ℚ(i)` become statements over `ℂ`. On matrices it commutes with conjugate transposition
(`Cslib.LinearAlgebra.conjTranspose_map_toComplex`).

## Main definitions

* `Cslib.LinearAlgebra.toComplex`

## Main results

* `Cslib.LinearAlgebra.toComplex_apply`, `Cslib.LinearAlgebra.toComplex_star`,
  `Cslib.LinearAlgebra.normSq_toComplex`, `Cslib.LinearAlgebra.norm_toComplex_le_sqrtAbove`,
  `Cslib.LinearAlgebra.conjTranspose_map_toComplex`.
-/

public section

open Complex Matrix

namespace Cslib.LinearAlgebra

private theorem I_mul_I_eq : (I : ℂ) * I = (-1 : ℚ) • (1 : ℂ) + (0 : ℚ) • I := by simp

/-- `ℚ(i) → ℂ`, sending the generator to `I`. -/
noncomputable def toComplex : QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨I, I_mul_I_eq⟩

/-- `toComplex ⟨a, b⟩ = a + b I`. -/
theorem toComplex_apply (z : QuadraticAlgebra ℚ (-1) 0) :
    toComplex z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I := by
  simp [toComplex, Rat.smul_def]

/-- `toComplex` commutes with conjugation. -/
theorem toComplex_star (z : QuadraticAlgebra ℚ (-1) 0) :
    toComplex (star z) = star (toComplex z) := by
  rw [toComplex_apply, toComplex_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  apply Complex.ext <;> simp

/-- The norm of `ℚ(i)` is the squared modulus. -/
theorem normSq_toComplex (z : QuadraticAlgebra ℚ (-1) 0) :
    normSq (toComplex z) = ((QuadraticAlgebra.norm z : ℚ) : ℝ) := by
  rw [toComplex_apply, normSq_add_mul_I, QuadraticAlgebra.norm_def]
  push_cast
  ring

/-- The modulus of a Gaussian rational is at most `Cslib.sqrtAbove` of its norm. -/
theorem norm_toComplex_le_sqrtAbove (z : QuadraticAlgebra ℚ (-1) 0) :
    ‖toComplex z‖ ≤ sqrtAbove (QuadraticAlgebra.norm z) :=
  le_sqrtAbove (by rw [Complex.sq_norm, normSq_toComplex])

/-- `toComplex` commutes with the conjugate transpose of a matrix. -/
theorem conjTranspose_map_toComplex {m n : Type*}
    (M : Matrix m n (QuadraticAlgebra ℚ (-1) 0)) :
    (M.map toComplex)ᴴ = Mᴴ.map toComplex :=
  (Matrix.conjTranspose_map _ toComplex_star).symm

end Cslib.LinearAlgebra
