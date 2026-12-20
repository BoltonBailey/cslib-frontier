/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multiplication forms of field extensions

A linear functional on an algebra turns multiplication into a bilinear form.  When the algebra is
commutative, its Gram matrix in any finite basis symmetrizes every matrix in the regular
representation.  Over a division algebra (in particular, a field extension), every nonzero
functional gives a nondegenerate form whose Gram matrix is invertible.

This is the field-extension case of the symmetrizer construction in §3.2, Theorem 1, of
[QRUOV2026], printed p. 13.  The cited theorem treats more general polynomial quotients; the
nondegeneracy and invertibility theorems here deliberately use inverses in the extension and do
not cover reducible quotients.

## Main definitions

* `Cslib.ForMathlib.Algebra.mulForm`: the bilinear form `(x, y) ↦ φ (x * y)`.

## Main results

* `Cslib.ForMathlib.Algebra.mulForm_isSymm`: multiplication forms on commutative algebras are
  symmetric.
* `Cslib.ForMathlib.Algebra.mulForm_toMatrix_apply`: the entries of the multiplication Gram matrix
  in a basis.
* `Cslib.ForMathlib.Algebra.mulForm_toMatrix_mul_leftMulMatrix_isSymm`: the Gram matrix symmetrizes
  the regular representation.
* `Cslib.ForMathlib.Algebra.transpose_leftMulMatrix_mul_mulForm_toMatrix`: the corresponding
  transpose intertwining identity.
* `Cslib.ForMathlib.Algebra.mulForm_nondegenerate`: a nonzero functional on a division algebra gives
  a nondegenerate multiplication form.
* `Cslib.ForMathlib.Algebra.mulForm_toMatrix_nondegenerate`: its Gram matrix is nondegenerate in any
  finite basis.
* `Cslib.ForMathlib.Algebra.isUnit_mulForm_toMatrix`: its Gram matrix is invertible in any finite
  basis over a field.

## References

* [QRUOV2026]
-/

public section

namespace Cslib.ForMathlib.Algebra

open LinearMap (BilinForm)
open Matrix

section Semiring

variable {K A ι : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- The multiplication form associated to a linear functional `φ`, sending `(x, y)` to
`φ (x * y)`.

This is the form whose Gram matrix is the symmetrizer in the field-extension construction of
[QRUOV2026, §3.2, Theorem 1, printed p. 13]. -/
noncomputable def mulForm (φ : A →ₗ[K] K) : BilinForm K A :=
  LinearMap.compr₂ (Algebra.lmul K A).toLinearMap φ

@[simp]
theorem mulForm_apply (φ : A →ₗ[K] K) (x y : A) : mulForm φ x y = φ (x * y) := by
  rfl

/-- The entries of the multiplication Gram matrix in a basis `b`. -/
theorem mulForm_toMatrix_apply [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
    (φ : A →ₗ[K] K) (i j : ι) : (mulForm φ).toMatrix b i j = φ (b i * b j) := by
  rw [LinearMap.BilinForm.toMatrix_apply, mulForm_apply]

end Semiring

section CommSemiring

variable {K A ι : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]

/-- Multiplication forms on commutative algebras are symmetric. -/
theorem mulForm_isSymm (φ : A →ₗ[K] K) : (mulForm φ).IsSymm :=
  ⟨fun x y ↦ congrArg φ (mul_comm x y)⟩

/-- Multiplication by the Gram matrix makes every regular-representation matrix symmetric. -/
theorem mulForm_toMatrix_mul_leftMulMatrix_isSymm [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K A) (φ : A →ₗ[K] K) (g : A) :
    ((mulForm φ).toMatrix b * Algebra.leftMulMatrix b g).IsSymm := by
  rw [Algebra.leftMulMatrix_apply, LinearMap.BilinForm.toMatrix_mul,
    Matrix.toLin_toMatrix, LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm]
  refine ⟨fun x y ↦ ?_⟩
  simp only [LinearMap.BilinForm.compRight_apply, mulForm_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  congr 1
  ac_rfl

/-- The transpose of each regular-representation matrix intertwines with the multiplication Gram
matrix. -/
theorem transpose_leftMulMatrix_mul_mulForm_toMatrix [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K A) (φ : A →ₗ[K] K) (g : A) :
    (Algebra.leftMulMatrix b g)ᵀ * (mulForm φ).toMatrix b =
      (mulForm φ).toMatrix b * Algebra.leftMulMatrix b g := by
  have hW : ((mulForm φ).toMatrix b).IsSymm :=
    ((mulForm φ).isSymm_toMatrix_iff_isSymm b).mpr (mulForm_isSymm φ)
  have hWL := mulForm_toMatrix_mul_leftMulMatrix_isSymm b φ g
  simpa only [Matrix.IsSymm, Matrix.transpose_mul, hW.eq] using hWL

end CommSemiring

section Division

variable {K E ι : Type*}

/-- A nonzero functional on a division algebra gives a nondegenerate multiplication form. -/
theorem mulForm_nondegenerate [CommSemiring K] [DivisionSemiring E] [Algebra K E]
    {φ : E →ₗ[K] K} (hφ : φ ≠ 0) : (mulForm φ).Nondegenerate := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hφ
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra hx0
    have hzero := hx (x⁻¹ * z)
    rw [mulForm_apply, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at hzero
    exact hz hzero
  · by_contra hy0
    have hzero := hy (z * y⁻¹)
    rw [mulForm_apply, mul_assoc, inv_mul_cancel₀ hy0, mul_one] at hzero
    exact hz hzero

/-- The multiplication Gram matrix of a nonzero functional on a division algebra is
nondegenerate. -/
theorem mulForm_toMatrix_nondegenerate [CommRing K] [DivisionRing E] [Algebra K E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K E) {φ : E →ₗ[K] K} (hφ : φ ≠ 0) :
    ((mulForm φ).toMatrix b).Nondegenerate :=
  (mulForm_nondegenerate hφ).toMatrix b

/-- The multiplication Gram matrix of a nonzero functional on a division algebra over a field is
invertible. -/
theorem isUnit_mulForm_toMatrix [Field K] [DivisionRing E] [Algebra K E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K E) {φ : E →ₗ[K] K} (hφ : φ ≠ 0) :
    IsUnit ((mulForm φ).toMatrix b) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (mulForm_toMatrix_nondegenerate b hφ).det_ne_zero

end Division

end Cslib.ForMathlib.Algebra
