/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, homogeneous components of products)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous components of products

This file proves the product rule for homogeneous components of multivariate polynomials,
expressing `MvPolynomial.homogeneousComponent e (P * Q)` as the antidiagonal sum of component
products.

## Main results

* `MvPolynomial.homogeneousComponent_mul_eq_sum`: the degree-`e` homogeneous component of `P * Q`
  is the antidiagonal sum of `homogeneousComponent ab.1 P * homogeneousComponent ab.2 Q`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The component of degree `e` of a product is the sum of the products of the components of
degrees adding up to `e`. -/
theorem homogeneousComponent_mul_eq_sum (P Q : MvPolynomial σ R) (e : ℕ) :
    homogeneousComponent e (P * Q) =
      ∑ ab ∈ Finset.antidiagonal e, homogeneousComponent ab.1 P * homogeneousComponent ab.2 Q := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
  have key (φ : MvPolynomial σ R) (i : ℕ) :
      ((DirectSum.decompose (homogeneousSubmodule σ R) φ i : MvPolynomial σ R)) =
        homogeneousComponent i φ :=
    decomposition.decompose'_apply φ i
  have h := DirectSum.coe_mul_apply_eq_sum_antidiagonal (homogeneousSubmodule σ R)
    (DirectSum.decompose (homogeneousSubmodule σ R) P)
    (DirectSum.decompose (homogeneousSubmodule σ R) Q) e
  rw [← DirectSum.decompose_mul] at h
  simpa only [key] using h

end MvPolynomial
