/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Coefficientwise linear maps on multivariate polynomials

Any `R`-linear map `f : A →ₗ[R] B` between `R`-module commutative semirings acts coefficientwise on
multivariate polynomials as an `R`-linear map
`Cslib.ForMathlib.MvPolynomial.mapLinear f : MvPolynomial σ A →ₗ[R] MvPolynomial σ B`, backed by
`AddMonoidAlgebra.map`.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.mapLinear`: coefficientwise action of an `R`-linear map on
  `MvPolynomial σ`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.coeff_mapLinear`,
  `Cslib.ForMathlib.MvPolynomial.mapLinear_monomial`,
  `Cslib.ForMathlib.MvPolynomial.mapLinear_C`, `Cslib.ForMathlib.MvPolynomial.mapLinear_X`,
  `Cslib.ForMathlib.MvPolynomial.mapLinear_rename`: coefficient, generator, and variable-renaming
  laws.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {R A B σ τ : Type*} [Semiring R] [CommSemiring A] [CommSemiring B]
  [Module R A] [Module R B]

/-- Coefficientwise application of an `R`-linear map `f : A →ₗ[R] B` on `MvPolynomial σ`. -/
@[expose] noncomputable def mapLinear (f : A →ₗ[R] B) :
    MvPolynomial σ A →ₗ[R] MvPolynomial σ B where
  toFun := AddMonoidAlgebra.map f.toAddMonoidHom
  map_add' := AddMonoidAlgebra.map_add f.toAddMonoidHom
  map_smul' r Q := by
    ext e
    change f (r • Q.coeff e) = r • f (Q.coeff e)
    exact map_smul f r (Q.coeff e)

/-- The `e`-th coefficient of `mapLinear f Q` equals `f (Q.coeff e)`. -/
@[simp] theorem coeff_mapLinear (f : A →ₗ[R] B) (Q : MvPolynomial σ A) (e : σ →₀ ℕ) :
    (mapLinear f Q).coeff e = f (Q.coeff e) :=
  rfl

/-- Applying `mapLinear f` to a monomial applies `f` to its coefficient. -/
@[simp] theorem mapLinear_monomial (f : A →ₗ[R] B) (d : σ →₀ ℕ) (a : A) :
    mapLinear f (monomial d a) = monomial d (f a) :=
  AddMonoidAlgebra.map_single f.toAddMonoidHom a d

/-- Applying `mapLinear f` to a constant polynomial applies `f` to the constant. -/
@[simp] theorem mapLinear_C (f : A →ₗ[R] B) (a : A) :
    mapLinear f (C a : MvPolynomial σ A) = C (f a) :=
  mapLinear_monomial f 0 a

/-- Applying `mapLinear f` to a variable scales it by `f 1`. -/
@[simp] theorem mapLinear_X (f : A →ₗ[R] B) (i : σ) :
    mapLinear f (X i : MvPolynomial σ A) = C (f 1) * X i := by
  classical
  ext e
  rw [coeff_mapLinear, coeff_C_mul, coeff_X, coeff_X]
  split_ifs <;> simp

/-- Coefficientwise linear mapping commutes with variable renaming. -/
@[simp] theorem mapLinear_rename (f : A →ₗ[R] B) (g : σ → τ) (Q : MvPolynomial σ A) :
    mapLinear f (rename g Q) = rename g (mapLinear f Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d a => simp [rename_monomial]
  | add p q hp hq => simp [hp, hq]

end Cslib.ForMathlib.MvPolynomial
