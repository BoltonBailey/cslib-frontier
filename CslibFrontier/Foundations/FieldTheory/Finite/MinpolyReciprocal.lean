/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Minimal polynomial of an inverse

For a nonzero algebraic element, reverse the coefficients of its minimal polynomial
and divide by the original constant term to get the minimal polynomial of the inverse.
The two degrees agree.

## Main results

* `Cslib.minpoly_inv_eq_C_mul_reverse` gives the normalized reversal formula and
  equality of degrees.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 7.3(2), p. 233][Roth2006]
-/

public section

namespace Cslib

open Polynomial

variable {E : Type*} [Field E] {x : E}

private theorem minpoly_inv_dvd_reverse (F : Type*) [Field F] [Algebra F E] (hx : x ≠ 0) :
    minpoly F x⁻¹ ∣ (minpoly F x).reverse := by
  let := invertibleOfNonzero hx
  apply minpoly.dvd
  rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff, ← aeval_def, minpoly.aeval]

/-- [Roth2006], Problem 7.3(2), p. 233. Over any field, reversing the minimal polynomial
of a nonzero algebraic element and dividing by its constant term gives the minimal
polynomial of its inverse. The two degrees agree. Roth takes a finite base field. -/
theorem minpoly_inv_eq_C_mul_reverse {F : Type*} [Field F] [Algebra F E]
    (hi : IsIntegral F x) (hx : x ≠ 0) :
    minpoly F x⁻¹ = C ((minpoly F x).coeff 0)⁻¹ * (minpoly F x).reverse ∧
      (minpoly F x⁻¹).natDegree = (minpoly F x).natDegree := by
  have div := minpoly_inv_dvd_reverse F hx
  have div' := minpoly_inv_dvd_reverse F (inv_ne_zero hx)
  rw [inv_inv] at div'
  have le := (natDegree_le_of_dvd div' (mt reverse_eq_zero.mp (minpoly.ne_zero hi.inv))).trans
    (reverse_natDegree_le _)
  have h0 := minpoly.coeff_zero_ne_zero hi hx
  constructor
  · have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hi.inv) div ((reverse_natDegree_le _).trans le)
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h0] at h
    rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
  exact le_antisymm ((natDegree_le_of_dvd div
    (mt reverse_eq_zero.mp (minpoly.ne_zero hi))).trans (reverse_natDegree_le _)) le

end Cslib
