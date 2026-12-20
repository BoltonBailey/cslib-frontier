/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Total degree of a nonzero list product of multivariate polynomials

Over an integral domain, the total degree of a nonzero list product of multivariate polynomials
equals the sum of their total degrees.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

/-- Over an integral domain, a nonzero list product of multivariate polynomials has `totalDegree`
equal to the sum of the factors' `totalDegree`s. -/
theorem totalDegree_listProd_of_ne_zero {σ R : Type*} [CommRing R] [IsDomain R] :
    ∀ (L : List (MvPolynomial σ R)), L.prod ≠ 0 →
      L.prod.totalDegree = (L.map MvPolynomial.totalDegree).sum
  | [], _ => by simp only [List.prod_nil, List.map_nil, List.sum_nil, totalDegree_one]
  | p :: ps, hne => by
    rw [List.prod_cons] at hne
    have hp : p ≠ 0 := left_ne_zero_of_mul hne
    have hps : ps.prod ≠ 0 := right_ne_zero_of_mul hne
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    rw [totalDegree_mul_of_isDomain hp hps, totalDegree_listProd_of_ne_zero ps hps]

end Cslib.ForMathlib.MvPolynomial
