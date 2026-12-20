/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.QRUOV.SLIField
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for field-extension multiplication forms and QR-UOV SLI client

Exercises the public `Cslib.ForMathlib.Algebra.mulForm` API and the `Cslib.Crypto.QRUOV.SLI`
client from an
ordinary importing module (without `import all`), including boundary witnesses showing:

* the generator's regular-representation matrix is not already symmetric (so the symmetrizer is
  nontrivial), and the stated matrix `diag(J₁, J₂)` symmetrizes it;
* the nonzero-functional hypothesis `hφ : φ ≠ 0` is essential (`φ = 0` yields a singular Gram
  matrix);
* the division-algebra hypothesis is essential for nondegeneracy/invertibility (on the reducible
  commutative algebra `ℚ × ℚ`, the nonzero projection functional still satisfies the commutative
  intertwining law, while its Gram matrix is singular).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.MultiplicationForm

open Matrix Module

/-- The QR-UOV generator's regular-representation matrix is not symmetric, so `symmetrizer` is
nontrivially required. -/
example : ¬ (Algebra.leftMulMatrix Cslib.Crypto.QRUOV.SLI.basis
    (AdjoinRoot.root Cslib.Crypto.QRUOV.SLI.modulus)).IsSymm := by
  rw [Cslib.Crypto.QRUOV.SLI.leftMulMatrix_root_eq]
  intro h
  have h02 := congrFun (congrFun h.eq 0) 2
  norm_num at h02

/-- The transpose-intertwining law matches the explicit generator product from an external
module. -/
example :
    (Algebra.leftMulMatrix Cslib.Crypto.QRUOV.SLI.basis
        (AdjoinRoot.root Cslib.Crypto.QRUOV.SLI.modulus))ᵀ *
      Cslib.Crypto.QRUOV.SLI.symmetrizer =
      !![0, 0, 1; 0, 1, 0; 1, 0, 1] := by
  rw [Cslib.Crypto.QRUOV.SLI.transpose_leftMulMatrix_mul_symmetrizer,
    Cslib.Crypto.QRUOV.SLI.symmetrizer_mul_generator]

/-- Boundary witness for `hφ : φ ≠ 0`: the zero functional has a singular Gram matrix even over
a field extension. -/
example : ¬ IsUnit ((Cslib.ForMathlib.Algebra.mulForm (0 : Cslib.Crypto.QRUOV.SLI.Extension →ₗ[
    Cslib.Crypto.QRUOV.SLI.BaseField] Cslib.Crypto.QRUOV.SLI.BaseField)).toMatrix
    Cslib.Crypto.QRUOV.SLI.basis) := by
  have hzero : (Cslib.ForMathlib.Algebra.mulForm (0 : Cslib.Crypto.QRUOV.SLI.Extension →ₗ[
      Cslib.Crypto.QRUOV.SLI.BaseField] Cslib.Crypto.QRUOV.SLI.BaseField)).toMatrix
      Cslib.Crypto.QRUOV.SLI.basis = 0 := by
    ext i j
    simp
  rw [hzero]
  exact not_isUnit_zero

/-- Boundary witness for the division-algebra hypothesis: on the reducible commutative algebra
`ℚ × ℚ`, the first projection is nonzero and its Gram matrix still symmetrizes regular
representations, but the Gram matrix is not invertible (determinant 0). -/
example :
    let φ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
    let b : Basis (Fin 2) ℚ (ℚ × ℚ) :=
      Basis.ofEquivFun (LinearEquiv.finTwoArrow ℚ ℚ).symm
    φ ≠ 0 ∧
      ((Cslib.ForMathlib.Algebra.mulForm φ).toMatrix b * Algebra.leftMulMatrix b (2, 3)).IsSymm ∧
      ¬ IsUnit ((Cslib.ForMathlib.Algebra.mulForm φ).toMatrix b) := by
  intro φ b
  have hne : φ ≠ 0 := by
    intro h
    have h1 := LinearMap.congr_fun h (1, 0)
    norm_num [φ] at h1
  have hmat : (Cslib.ForMathlib.Algebra.mulForm φ).toMatrix b = !![1, 0; 0, 0] := by
    ext i j
    rw [Cslib.ForMathlib.Algebra.mulForm_toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [φ, b]
  refine ⟨hne, Cslib.ForMathlib.Algebra.mulForm_toMatrix_mul_leftMulMatrix_isSymm b φ (2, 3), ?_⟩
  rw [hmat, Matrix.isUnit_iff_isUnit_det]
  simp [Matrix.det_fin_two]

end CslibFrontierTests.Foundations.MultiplicationForm
