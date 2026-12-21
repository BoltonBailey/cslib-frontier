/-
Copyright (c) 2026 Samuel Schlesinger, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, additions to `Mathlib/Algebra/MvPolynomial/Degrees`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Individual-degree bounds through univariate polynomial embeddings

Bounds `MvPolynomial.degreeOf` after embedding a univariate polynomial via
`Polynomial.toMvPolynomial` (`Cslib.ForMathlib.MvPolynomial.degreeOf_toMvPolynomial_le`) or
evaluating a univariate polynomial at a multivariate polynomial via `Polynomial.aeval`
(`Cslib.ForMathlib.MvPolynomial.degreeOf_polynomial_aeval_le`).

## Main results

* `Cslib.ForMathlib.MvPolynomial.degreeOf_toMvPolynomial_le`: a univariate polynomial placed in
  variable `i` has degree at most `p.natDegree` in `i` and `0` in all other variables.
* `Cslib.ForMathlib.MvPolynomial.degreeOf_polynomial_aeval_le`: evaluating a univariate polynomial
  `q` at a multivariate polynomial `v` has degree at most `q.natDegree * v.degreeOf w` in `w`.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

/-- A univariate polynomial placed in the variable `i` has degree at most its degree in `i`
and degree zero in every other variable. -/
theorem degreeOf_toMvPolynomial_le {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (p : Polynomial R) (i j : σ) :
    (p.toMvPolynomial i).degreeOf j ≤ if j = i then p.natDegree else 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let _ := hR
    rw [Subsingleton.elim (p.toMvPolynomial i) 0, degreeOf_zero]
    exact Nat.zero_le _
  let _ := hR
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine (degreeOf_sum_le j _ _).trans <| Finset.sup_le fun k hk => ?_
  rw [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
  refine (degreeOf_C_mul_le _ j _).trans <| (degreeOf_pow_le j _ k).trans ?_
  rw [degreeOf_X]
  split_ifs
  · simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  · simp

/-- Evaluating a univariate polynomial `q` at a multivariate polynomial `v` has degree in `w` at
most `q.natDegree * v.degreeOf w`. -/
theorem degreeOf_polynomial_aeval_le {τ R : Type*} [CommSemiring R]
    (q : Polynomial R) (v : MvPolynomial τ R) (w : τ) :
    (Polynomial.aeval v q).degreeOf w ≤ q.natDegree * v.degreeOf w := by
  classical
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine (degreeOf_sum_le w _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine (degreeOf_C_mul_le _ w _).trans ((degreeOf_pow_le w _ k).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

end Cslib.ForMathlib.MvPolynomial
