/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Coefficientwise lifting of polynomials over `ZMod m`

Provides `Cslib.ForMathlib.ZMod.liftPoly R` (univariate `(ZMod m)[X] → R[X]`) and
`Cslib.ForMathlib.ZMod.liftMvPoly R` (multivariate `MvPolynomial σ (ZMod m) → MvPolynomial σ R`),
lifting each coefficient `c : ZMod m` to `(c.val : R)`, together with coefficient, degree,
reduction, and evaluation compatibility lemmas.

## Main definitions

* `Cslib.ForMathlib.ZMod.liftPoly`: coefficientwise lift of a univariate polynomial over `ZMod m`
  into `R[X]`.
* `Cslib.ForMathlib.ZMod.liftMvPoly`: coefficientwise lift of a multivariate polynomial over
  `ZMod m` into `MvPolynomial σ R`.

## Main results

* `Cslib.ForMathlib.ZMod.coeff_liftPoly`, `Cslib.ForMathlib.ZMod.natDegree_liftPoly_le`,
  `Cslib.ForMathlib.ZMod.map_liftPoly`, `Cslib.ForMathlib.ZMod.eval_liftPoly`: coefficient,
  degree, reduction, and evaluation compatibility for `Cslib.ForMathlib.ZMod.liftPoly`.
* `Cslib.ForMathlib.ZMod.coeff_liftMvPoly`, `Cslib.ForMathlib.ZMod.totalDegree_liftMvPoly_le`,
  `Cslib.ForMathlib.ZMod.map_liftMvPoly_eq_map`, `Cslib.ForMathlib.ZMod.map_liftMvPoly`:
  coefficient, total-degree, and reduction compatibility for `Cslib.ForMathlib.ZMod.liftMvPoly`.
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.ZMod

open Finset

/-- Lift a univariate polynomial over `ZMod m` into `R[X]` coefficientwise via `ZMod.val`. -/
@[expose] noncomputable def liftPoly (R : Type*) [Semiring R] {m : ℕ}
    (f : Polynomial (ZMod m)) : Polynomial R :=
  ∑ i ∈ f.support, Polynomial.C ((f.coeff i).val : R) * Polynomial.X ^ i

/-- The `i`-th coefficient of `liftPoly R f` is `((f.coeff i).val : R)`. -/
theorem coeff_liftPoly (R : Type*) [Semiring R] {m : ℕ} (f : Polynomial (ZMod m)) (i : ℕ) :
    (liftPoly R f).coeff i = ((f.coeff i).val : R) := by
  classical
  simp only [liftPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hi, ZMod.val_zero, Nat.cast_zero]

/-- Coefficientwise lifting does not increase `natDegree`. -/
theorem natDegree_liftPoly_le (R : Type*) [Semiring R] {m : ℕ} (f : Polynomial (ZMod m)) :
    (liftPoly R f).natDegree ≤ f.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le f.support _ fun i hi =>
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le i).trans (Polynomial.le_natDegree_of_mem_supp i hi))

/-- Any ring homomorphism `φ : R →+* ZMod m` (`m ≠ 0`) reduces `liftPoly R f` back to `f`. -/
theorem map_liftPoly {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (φ : R →+* ZMod m) (f : Polynomial (ZMod m)) :
    (liftPoly R f).map φ = f := by
  ext i
  rw [Polynomial.coeff_map, coeff_liftPoly, map_natCast, ZMod.natCast_zmod_val]

/-- Evaluating `liftPoly R f` at `r : R` and applying `φ : R →+* ZMod m` equals `f.eval (φ r)`. -/
theorem eval_liftPoly {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (φ : R →+* ZMod m) (f : Polynomial (ZMod m)) (r : R) :
    φ ((liftPoly R f).eval r) = f.eval (φ r) := by
  rw [← Polynomial.eval_map_apply, map_liftPoly]

/-- Lift a multivariate polynomial over `ZMod m` into `MvPolynomial σ R` via `ZMod.val`. -/
@[expose] noncomputable def liftMvPoly (R : Type*) [CommSemiring R] {σ : Type*} {m : ℕ}
    (p : MvPolynomial σ (ZMod m)) : MvPolynomial σ R :=
  ∑ d ∈ p.support, MvPolynomial.monomial d ((p.coeff d).val : R)

/-- The `d`-th coefficient of `liftMvPoly R p` is `((p.coeff d).val : R)`. -/
theorem coeff_liftMvPoly (R : Type*) [CommSemiring R] {σ : Type*} {m : ℕ}
    (p : MvPolynomial σ (ZMod m)) (d : σ →₀ ℕ) :
    (liftMvPoly R p).coeff d = ((p.coeff d).val : R) := by
  classical
  simp only [liftMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hd, ZMod.val_zero, Nat.cast_zero]

/-- Coefficientwise lifting does not increase `totalDegree`. -/
theorem totalDegree_liftMvPoly_le (R : Type*) [CommSemiring R] {σ : Type*} {m : ℕ}
    (p : MvPolynomial σ (ZMod m)) :
    (liftMvPoly R p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun _ hd =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hd)

/-- Mapping `liftMvPoly R p` along `φ : R →+* S` agrees with mapping `p` along `ψ : ZMod m →+* S`
for any `m ≠ 0`. -/
theorem map_liftMvPoly_eq_map {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*} {m : ℕ}
    [NeZero m] (φ : R →+* S) (ψ : ZMod m →+* S) (p : MvPolynomial σ (ZMod m)) :
    MvPolynomial.map φ (liftMvPoly R p) = MvPolynomial.map ψ p := by
  ext d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_liftMvPoly, map_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val (p.coeff d), map_natCast]

/-- Any ring homomorphism `φ : R →+* ZMod m` (`m ≠ 0`) reduces `liftMvPoly R p` back to `p`. -/
theorem map_liftMvPoly {R : Type*} [CommSemiring R] {σ : Type*} {m : ℕ} [NeZero m]
    (φ : R →+* ZMod m) (p : MvPolynomial σ (ZMod m)) :
    MvPolynomial.map φ (liftMvPoly R p) = p :=
  (map_liftMvPoly_eq_map φ (.id _) p).trans (MvPolynomial.map_id p)

end Cslib.ForMathlib.ZMod
