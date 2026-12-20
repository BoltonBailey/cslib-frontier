/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.MultiplicationForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# QR-UOV security-level-I coefficient field

The balanced QR-UOV security-level-I parameter row uses the base field `ZMod 127` and the degree-3
extension defined by `x³ - x - 1`.  Table 3 of [QRUOV2026], printed p. 22, gives the symmetrizer
`diag(J₁, J₂)`, where `Jᵢ` is the size-`i` anti-identity matrix.  In the power basis this is
```
!![1, 0, 0;
   0, 0, 1;
   0, 1, 0].
```

This module checks the irreducibility premise, constructs the coefficient-zero functional used by
§3.2, and proves the stated matrix exactly.  It also computes the regular-representation matrix of
the quotient generator, fixing the column and transpose conventions used by the generic
multiplication-form API.

The module contains only coefficient-field algebra.  It does not define QR-UOV dimensions,
distributions, keys, signing, verification, rank-failure events, games, or security reductions.

## Main definitions

* `Cslib.Crypto.QRUOV.SLI.modulus`: the polynomial `x³ - x - 1` over `ZMod 127`.
* `Cslib.Crypto.QRUOV.SLI.Extension`: its degree-3 quotient field.
* `Cslib.Crypto.QRUOV.SLI.basis`: the power basis `1, x, x²`.
* `Cslib.Crypto.QRUOV.SLI.coeffZero`: the coefficient-zero functional.
* `Cslib.Crypto.QRUOV.SLI.symmetrizer`: its multiplication Gram matrix.

## Main results

* `Cslib.Crypto.QRUOV.SLI.modulus_irreducible`: the stated cubic is irreducible over `ZMod 127`.
* `Cslib.Crypto.QRUOV.SLI.symmetrizer_eq`: the Gram matrix is exactly `diag(J₁, J₂)`.
* `Cslib.Crypto.QRUOV.SLI.isUnit_symmetrizer`: the Gram matrix is invertible.
* `Cslib.Crypto.QRUOV.SLI.leftMulMatrix_root_eq`: the generator's regular-representation matrix.
* `Cslib.Crypto.QRUOV.SLI.symmetrizer_mul_generator`: the explicitly evaluated symmetric product.

## References

* [QRUOV2026]
-/

public section

namespace Cslib.Crypto.QRUOV.SLI

open Matrix Module Polynomial
open Cslib.ForMathlib.Algebra (mulForm_toMatrix_apply)

/-- The primality premise for the QR-UOV base field of order 127. -/
instance : Fact (Nat.Prime 127) := ⟨by decide⟩

/-- The base field used by the balanced security-level-I parameters in [QRUOV2026, Table 1,
printed p. 22]. -/
abbrev BaseField := ZMod 127

/-- The degree-3 modulus `x³ - x - 1` from [QRUOV2026, Table 3, printed p. 22]. -/
noncomputable def modulus : BaseField[X] := X ^ 3 - X - 1

/-- Unfolding equation for the QR-UOV modulus. -/
theorem modulus_eq : modulus = X ^ 3 - X - 1 := by
  rfl

/-- The QR-UOV cubic is monic. -/
theorem modulus_monic : modulus.Monic := by
  have hm : modulus = X ^ 3 - (X + 1) := by
    rw [modulus_eq]
    ring
  rw [hm]
  apply monic_X_pow_sub
  compute_degree!

/-- The QR-UOV modulus has degree 3. -/
theorem modulus_natDegree : modulus.natDegree = 3 := by
  unfold modulus
  compute_degree!

/-- The QR-UOV cubic has no roots in `ZMod 127`, and hence is irreducible. -/
theorem modulus_irreducible : Irreducible modulus := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (p := modulus) ?_ ?_
  · simp [modulus_natDegree]
  · intro x hx
    rw [IsRoot.def] at hx
    simp only [modulus, eval_sub, eval_pow, eval_X, eval_one] at hx
    have hpow : x ^ 3 = x + 1 := by linear_combination hx
    have hcast : ((x.val ^ 3 : ℕ) : BaseField) = ((x.val + 1 : ℕ) : BaseField) := by
      simpa [Nat.cast_pow, Nat.cast_add, ZMod.natCast_zmod_val] using hpow
    have hmod : x.val ^ 3 % 127 = (x.val + 1) % 127 :=
      (ZMod.natCast_eq_natCast_iff' _ _ 127).mp hcast
    have hcheck : ∀ n : ℕ, n < 127 → (n * n * n) % 127 ≠ (n + 1) % 127 := by decide
    exact hcheck x.val x.val_lt (by simpa [pow_succ, mul_assoc] using hmod)

/-- The field instance for the quotient by the QR-UOV modulus. -/
instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩

/-- The degree-3 coefficient extension used by the QR-UOV security-level-I parameters. -/
abbrev Extension := AdjoinRoot modulus

/-- The power basis `1, x, x²` of the QR-UOV coefficient extension. -/
noncomputable def basis : Basis (Fin 3) BaseField Extension :=
  (AdjoinRoot.powerBasis' modulus_monic).basis.reindex (finCongr modulus_natDegree)

/-- The `i`-th power-basis vector is `x ^ i`. -/
theorem basis_apply (i : Fin 3) : basis i = AdjoinRoot.root modulus ^ (i : ℕ) := by
  simp only [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change AdjoinRoot.root modulus ^
      (((finCongr modulus_natDegree).symm i : Fin modulus.natDegree) : ℕ) = _
  rw [finCongr_symm_apply_coe]

/-- The coefficient-zero functional in the power basis. -/
noncomputable def coeffZero : Extension →ₗ[BaseField] BaseField :=
  basis.coord 0

/-- Evaluating `coeffZero` extracts the constant-term coordinate in `basis`. -/
theorem coeffZero_apply (x : Extension) : coeffZero x = basis.repr x 0 := by
  rfl

/-- The coefficient-zero functional is nonzero. -/
theorem coeffZero_ne_zero : coeffZero ≠ 0 := by
  intro h
  have h0 := LinearMap.congr_fun h (basis 0)
  rw [coeffZero_apply, basis.repr_self] at h0
  simp at h0

/-- The multiplication Gram matrix obtained from the coefficient-zero functional. -/
noncomputable def symmetrizer : Matrix (Fin 3) (Fin 3) BaseField :=
  (Cslib.ForMathlib.Algebra.mulForm coeffZero).toMatrix basis

/-- Unfolding equation connecting `symmetrizer` to `Cslib.ForMathlib.Algebra.mulForm`. -/
theorem symmetrizer_eq_toMatrix :
    symmetrizer = (Cslib.ForMathlib.Algebra.mulForm coeffZero).toMatrix basis := by
  rfl

/-- The defining quotient relation is `x³ = x + 1`. -/
theorem root_cubic :
    AdjoinRoot.root modulus ^ 3 = AdjoinRoot.root modulus + 1 := by
  have h : AdjoinRoot.mk modulus (X ^ 3 - X - 1) = 0 := by
    simpa [modulus] using AdjoinRoot.mk_self (f := modulus)
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h
  linear_combination h

/-- The fourth power reduces to `x² + x`. -/
private theorem root_quartic :
    AdjoinRoot.root modulus ^ 4 = AdjoinRoot.root modulus ^ 2 + AdjoinRoot.root modulus := by
  calc
    AdjoinRoot.root modulus ^ 4 =
        AdjoinRoot.root modulus * AdjoinRoot.root modulus ^ 3 := by ring
    _ = AdjoinRoot.root modulus * (AdjoinRoot.root modulus + 1) := by rw [root_cubic]
    _ = AdjoinRoot.root modulus ^ 2 + AdjoinRoot.root modulus := by ring

/-- The multiplication Gram matrix is the source's `diag(J₁, J₂)` from Table 3, printed p. 22. -/
theorem symmetrizer_eq : symmetrizer = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
  have h0 : coeffZero 1 = 1 := by
    have hb : (1 : Extension) = basis 0 := by simp [basis_apply]
    rw [hb, coeffZero_apply, basis.repr_self]
    simp
  have h1 : coeffZero (AdjoinRoot.root modulus) = 0 := by
    have hb : AdjoinRoot.root modulus = basis 1 := by simp [basis_apply]
    rw [hb, coeffZero_apply, basis.repr_self]
    simp
  have h2 : coeffZero (AdjoinRoot.root modulus ^ 2) = 0 := by
    have hb : AdjoinRoot.root modulus ^ 2 = basis 2 := by simp [basis_apply]
    rw [hb, coeffZero_apply, basis.repr_self]
    simp
  have h3 : coeffZero (AdjoinRoot.root modulus ^ 3) = 1 := by
    rw [root_cubic, map_add, h1, h0, zero_add]
  have h4 : coeffZero (AdjoinRoot.root modulus ^ 4) = 0 := by
    rw [root_quartic, map_add, h2, h1, add_zero]
  ext i j
  rw [symmetrizer_eq_toMatrix, mulForm_toMatrix_apply, basis_apply, basis_apply, ← pow_add]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3, h4]

/-- The source's symmetrizer is invertible. -/
theorem isUnit_symmetrizer : IsUnit symmetrizer :=
  Cslib.ForMathlib.Algebra.isUnit_mulForm_toMatrix basis coeffZero_ne_zero

/-- The source's symmetrizer makes every regular-representation matrix symmetric. -/
theorem symmetrizer_mul_leftMulMatrix_isSymm (g : Extension) :
    (symmetrizer * Algebra.leftMulMatrix basis g).IsSymm :=
  Cslib.ForMathlib.Algebra.mulForm_toMatrix_mul_leftMulMatrix_isSymm basis coeffZero g

/-- The specialized transpose-intertwining identity. -/
theorem transpose_leftMulMatrix_mul_symmetrizer (g : Extension) :
    (Algebra.leftMulMatrix basis g)ᵀ * symmetrizer =
      symmetrizer * Algebra.leftMulMatrix basis g :=
  Cslib.ForMathlib.Algebra.transpose_leftMulMatrix_mul_mulForm_toMatrix basis coeffZero g

/-- Multiplication by the quotient generator has the expected column-oriented regular
representation matrix: column `j` contains the coordinates of `x * basis j`. -/
theorem leftMulMatrix_root_eq :
    Algebra.leftMulMatrix basis (AdjoinRoot.root modulus) =
      !![0, 0, 1; 1, 0, 1; 0, 1, 0] := by
  have h0 : AdjoinRoot.root modulus * basis 0 = basis 1 := by simp [basis_apply]
  have h1 : AdjoinRoot.root modulus * basis 1 = basis 2 := by simp [basis_apply, sq]
  have h2 : AdjoinRoot.root modulus * basis 2 = basis 0 + basis 1 := by
    simp only [basis_apply, Fin.val_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    rw [show AdjoinRoot.root modulus * AdjoinRoot.root modulus ^ 2 =
        AdjoinRoot.root modulus ^ 3 by ring, root_cubic, add_comm]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

/-- Explicitly multiplying the source's `W` by the generator representation produces this
symmetric matrix.  This calculation fixes the multiplication, column, and transpose conventions. -/
theorem symmetrizer_mul_generator :
    symmetrizer * Algebra.leftMulMatrix basis (AdjoinRoot.root modulus) =
      !![0, 0, 1; 0, 1, 0; 1, 0, 1] := by
  rw [symmetrizer_eq, leftMulMatrix_root_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

end Cslib.Crypto.QRUOV.SLI
