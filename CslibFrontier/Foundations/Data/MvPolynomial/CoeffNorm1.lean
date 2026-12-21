/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/MvPolynomial/CoeffNorm1.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Order
import CslibFrontier.Foundations.Data.MvPolynomial.CoeffSumBounds
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution

/-!
# The coefficient ℓ₁ norm of an integer multivariate polynomial

The sum of absolute coefficients bounds every coefficient, is subadditive and
submultiplicative, and does not increase under variable renaming. A partial derivative
increases it by at most the total degree. These bounds support implicit polynomial
families without storing expanded coefficient lists.

Adapted from [lean-canny’s coefficient-mass development](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/Algebra/MvCoefficientMass.lean).
The name matches the univariate
`Polynomial.coeffNorm1` API; no machine model is involved.

A power section replaces the second variable by a power of the first, keeping the other
variables in order. The substitution multiplies the degree by at most `e + 1` and does
not increase the coefficient norm. Adapted from `PowerSectionPolynomial` in lean-canny at
`970f28a5ecefc1327402ade16c068aa4b1b2c183`.

## Main definitions

* `MvPolynomial.coeffNorm1`: sum of the absolute values of all coefficients.

## Main results

* `MvPolynomial.coeffNorm1_add_le`, `MvPolynomial.coeffNorm1_mul_le`:
  triangle inequality and submultiplicativity.
* `MvPolynomial.coeffNorm1_rename_le`, `MvPolynomial.coeffNorm1_pderiv_le`:
  coefficient bounds for renaming and partial differentiation.
-/

public section

open Cslib.ForMathlib.MvPolynomial (sum_add_le_of_subadditive sum_mul_le_of_submultiplicative
  sum_pderiv_le_of_subadditive sum_pow_le_of_submultiplicative)

namespace MvPolynomial
open scoped BigOperators

variable {ι κ : Type*}

/-- The sum of the absolute values of the integer coefficients. -/
@[expose] noncomputable def coeffNorm1 (p : MvPolynomial ι ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

/-- The zero polynomial has zero coefficient norm. -/
@[simp] theorem coeffNorm1_zero : coeffNorm1 (0 : MvPolynomial ι ℤ) = 0 := by simp [coeffNorm1]

/-- A monomial has the norm of its coefficient. -/
@[simp] theorem coeffNorm1_monomial (m : ι →₀ ℕ) (a : ℤ) :
    coeffNorm1 (MvPolynomial.monomial m a) = a.natAbs := by
  rw [coeffNorm1, ← MvPolynomial.sum_def]
  exact MvPolynomial.sum_monomial_eq (by simp)

/-- A constant polynomial has the norm of its coefficient. -/
theorem coeffNorm1_C (a : ℤ) :
    coeffNorm1 (MvPolynomial.C a : MvPolynomial ι ℤ) = a.natAbs :=
  coeffNorm1_monomial 0 a

/-- The constant polynomial one has coefficient norm one. -/
@[simp] theorem coeffNorm1_one : coeffNorm1 (1 : MvPolynomial ι ℤ) = 1 := coeffNorm1_C 1

/-- A variable has coefficient norm one. -/
@[simp] theorem coeffNorm1_X (i : ι) :
    coeffNorm1 (MvPolynomial.X i : MvPolynomial ι ℤ) = 1 := coeffNorm1_monomial _ 1

/-- Every coefficient is bounded in absolute value by the coefficient norm. -/
theorem natAbs_coeff_le_coeffNorm1 (p : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    (p.coeff m).natAbs ≤ coeffNorm1 p := by
  simpa only [coeffNorm1, MvPolynomial.sum_def] using
    Finsupp.single_eval_le_sum p.coeff (g := Int.natAbs) rfl (fun _ => Nat.zero_le _) m

/-- The coefficient norm may be summed over any finite superset of the support. -/
theorem coeffNorm1_eq_sum_of_support_subset (p : MvPolynomial ι ℤ)
    (s : Finset (ι →₀ ℕ)) (hs : p.support ⊆ s) :
    coeffNorm1 p = ∑ m ∈ s, (p.coeff m).natAbs := by
  simpa only [coeffNorm1, MvPolynomial.sum_def] using
    Finsupp.sum_of_support_subset p.coeff hs (fun _ c => c.natAbs) (by simp)

/-- Multiplication by a natural scalar scales the coefficient norm exactly. -/
theorem coeffNorm1_nsmul (k : ℕ) (p : MvPolynomial ι ℤ) :
    (k • p).coeffNorm1 = k * p.coeffNorm1 := by
  rw [coeffNorm1_eq_sum_of_support_subset (k • p) p.support support_smul,
    coeffNorm1, Finset.mul_sum]
  simp only [nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]

/-- Triangle inequality for the coefficient norm. -/
theorem coeffNorm1_add_le (p q : MvPolynomial ι ℤ) :
    coeffNorm1 (p + q) ≤ coeffNorm1 p + coeffNorm1 q :=
  sum_add_le_of_subadditive Int.natAbs_zero Int.natAbs_add_le p q

/-- Negation preserves the coefficient norm. -/
@[simp] theorem coeffNorm1_neg (p : MvPolynomial ι ℤ) : coeffNorm1 (-p) = coeffNorm1 p := by
  simp [coeffNorm1]

/-- Triangle inequality for a difference. -/
theorem coeffNorm1_sub_le (p q : MvPolynomial ι ℤ) :
    coeffNorm1 (p - q) ≤ coeffNorm1 p + coeffNorm1 q := by
  simpa only [sub_eq_add_neg, coeffNorm1_neg] using coeffNorm1_add_le p (-q)

/-- The coefficient norm of a finite sum is bounded by the sum of the norms. -/
theorem coeffNorm1_sum_le {J : Type*} (s : Finset J) (p : J → MvPolynomial ι ℤ) :
    coeffNorm1 (∑ j ∈ s, p j) ≤ ∑ j ∈ s, coeffNorm1 (p j) :=
  Finset.le_sum_of_subadditive coeffNorm1 coeffNorm1_zero.le coeffNorm1_add_le s p

/-- Submultiplicativity of the coefficient norm. -/
theorem coeffNorm1_mul_le (p q : MvPolynomial ι ℤ) :
    coeffNorm1 (p * q) ≤ coeffNorm1 p * coeffNorm1 q :=
  sum_mul_le_of_submultiplicative Int.natAbs_zero Int.natAbs_add_le
    (fun a b => (Int.natAbs_mul a b).le) p q

/-- Powers satisfy the corresponding coefficient-norm bound. -/
theorem coeffNorm1_pow_le (p : MvPolynomial ι ℤ) (n : ℕ) :
    coeffNorm1 (p ^ n) ≤ coeffNorm1 p ^ n :=
  sum_pow_le_of_submultiplicative Int.natAbs_zero (by decide) Int.natAbs_add_le
    (fun a b => (Int.natAbs_mul a b).le) p n

/-- Finite products satisfy the corresponding coefficient-norm bound. -/
theorem coeffNorm1_prod_le {J : Type*} (s : Finset J) (p : J → MvPolynomial ι ℤ) :
    coeffNorm1 (∏ j ∈ s, p j) ≤ ∏ j ∈ s, coeffNorm1 (p j) :=
  Finset.le_prod_of_submultiplicative coeffNorm1 coeffNorm1_one.le coeffNorm1_mul_le s p

/-- Renaming cannot increase the norm, even when variables merge. -/
theorem coeffNorm1_rename_le (f : ι → κ) (p : MvPolynomial ι ℤ) :
    coeffNorm1 (rename f p) ≤ coeffNorm1 p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (coeffNorm1_sum_le _ _).trans
  simp only [rename_monomial, coeffNorm1_monomial]
  exact le_rfl

/-- A partial derivative increases the norm by at most the total degree. -/
theorem coeffNorm1_pderiv_le (p : MvPolynomial ι ℤ) (i : ι) :
    coeffNorm1 (pderiv i p) ≤ p.totalDegree * coeffNorm1 p :=
  sum_pderiv_le_of_subadditive Int.natAbs_zero Int.natAbs_add_le p i

end MvPolynomial

namespace MvPolynomial

variable {m : ℕ}

private noncomputable def powerSectionImage (e : ℕ) :
    Fin (m + 2) → MvPolynomial (Fin (m + 1)) ℤ :=
  Fin.cases (X 0) (Fin.cases (X 0 ^ e) (fun i : Fin m => X i.succ))

/-- Substitute the `e`th power of coordinate zero for coordinate one, keeping the first
coordinate and the trailing parameter block. -/
noncomputable def powerSection (e : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ) :
    MvPolynomial (Fin (m + 1)) ℤ :=
  aeval (powerSectionImage e) P

/-- Evaluate the section by inserting the power in the second coordinate of the original
polynomial. -/
theorem eval₂_powerSection {S : Type*} [CommRing S] (φ : ℤ →+* S) (e : ℕ)
    (P : MvPolynomial (Fin (m + 2)) ℤ) (t : S) (x : Fin m → S) :
    eval₂ φ (Fin.cons t x) (powerSection e P) =
      eval₂ φ (Fin.cons t (Fin.cons (t ^ e) x)) P := by
  change eval₂ φ (Fin.cons t x) (eval₂ C (powerSectionImage e) P) = _
  rw [← eval₂_assoc]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
    simp only [powerSectionImage, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
      Fin.cons_succ, eval₂_X, eval₂_pow]

/-- The fixed-power section multiplies total degree by at most `e + 1`. -/
theorem totalDegree_powerSection_le (e : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ) :
    (powerSection e P).totalDegree ≤ P.totalDegree * (e + 1) := by
  apply totalDegree_aeval_le_mul
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [powerSectionImage]
  · exact (totalDegree_pow _ _).trans (by simp)
  · simp [powerSectionImage]

/-- The fixed-power section does not increase the sum of absolute coefficients. -/
theorem coeffNorm1_powerSection_le (e : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ) :
    (powerSection e P).coeffNorm1 ≤ P.coeffNorm1 := by
  have hnorm (i : Fin (m + 2)) : (powerSectionImage e i).coeffNorm1 ≤ 1 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [powerSectionImage]
    · exact (coeffNorm1_pow_le _ _).trans_eq (by simp)
    · simp [powerSectionImage]
  change (aeval (powerSectionImage e) P).coeffNorm1 ≤ ∑ s ∈ P.support, (P.coeff s).natAbs
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (coeffNorm1_mul_le _ _).trans ?_
  rw [coeffNorm1_C]
  have hprod : (∏ i ∈ s.support, powerSectionImage e i ^ s i).coeffNorm1 ≤ 1 := by
    refine (coeffNorm1_prod_le _ _).trans ?_
    calc
      _ ≤ ∏ i ∈ s.support, (1 : ℕ) :=
        Finset.prod_le_prod fun i _ =>
          (coeffNorm1_pow_le _ _).trans ((Nat.pow_le_pow_left (hnorm i) _).trans_eq (one_pow _))
      _ = 1 := Finset.prod_const_one
  exact (Nat.mul_le_mul_left _ hprod).trans_eq (Nat.mul_one _)

end MvPolynomial
