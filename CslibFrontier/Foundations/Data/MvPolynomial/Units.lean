/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Units and total degrees of powers and maps of multivariate polynomials

Over a field, a nonzero multivariate polynomial is a unit if and only if its total degree is zero;
over a commutative semiring without zero divisors, the total degree of a power scales linearly; and
mapping coefficients along an injective ring homomorphism preserves `totalDegree`.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

/-- Over a field, a nonzero multivariate polynomial is a unit if and only if its total degree is
zero. -/
theorem isUnit_iff_totalDegree_eq_zero_of_ne_zero {σ F : Type*} [Field F]
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    IsUnit p ↔ p.totalDegree = 0 := by
  rw [isUnit_iff_totalDegree_of_isReduced]
  exact ⟨And.right, fun hdeg =>
    ⟨(isUnit_iff_ne_zero.mpr fun h0 =>
      hp (by rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, h0, map_zero])), hdeg⟩⟩

/-- Over a commutative semiring without zero divisors, the total degree of `p ^ k` equals
`k * p.totalDegree`. -/
theorem totalDegree_pow_of_noZeroDivisors {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    (p : MvPolynomial σ R) (k : ℕ) :
    (p ^ k).totalDegree = k * p.totalDegree := by
  by_cases hp : p = 0
  · subst hp
    cases k <;> simp
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', totalDegree_mul_of_isDomain hp (pow_ne_zero k hp), ih, Nat.succ_mul, add_comm]

/-- An injective ring homomorphism preserves `totalDegree` under `MvPolynomial.map`. -/
theorem totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (map f p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective p hf]

end Cslib.ForMathlib.MvPolynomial
