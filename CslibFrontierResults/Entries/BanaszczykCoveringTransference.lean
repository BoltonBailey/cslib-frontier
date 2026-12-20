/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.CoveringTransference

/-!
# Collected results: Banaszczyk covering-radius and dual cosine-distance transference theorems

Result registry entries for Banaszczyk (1993) Theorem (2.2) and Theorem (2.3).
-/

register_result "banaszczyk-covering-transference" where
  title := "Banaszczyk's covering-radius transference theorem"
  topic := "cryptography"
  sources := [
    { paper := Banaszczyk1993,
      theorem := "Theorem 2.2",
      locator := "printed p. 632" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le
  ]
  corollaries := [
    Cslib.ForMathlib.ZLattice.half_le_minimum_mul_coveringRadius_dual,
    Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one,
    Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two
  ]
  review := .recorded
  scope := "For any full-rank discrete lattice L in a finite-dimensional real inner product \
    space E of dimension n = finrank ℝ E (including n = 0), minimum_mul_coveringRadius_dual_le \
    proves λ₁(L) · μ(L*) ≤ n / 2, where μ(L*) is Cslib.ForMathlib.ZLattice.coveringRadius \
    of the dual lattice L* = dualSubmodule (innerₗ E) L. In addition to the main theorem, \
    half_le_minimum_mul_coveringRadius_dual establishes the complementary elementary lower bound \
    1 / 2 ≤ λ₁(L) · μ(L*) for n ≥ 1, minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one \
    proves equality λ₁(L) · μ(L*) = 1 / 2 in dimension 1, and \
    minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two proves the \
    1 / √2 upper bound in dimension 2 from a Lagrange-reduced primal basis (its sharpness at ℤ² is \
    not separately proved as a theorem). For n ≥ 3, Banaszczyk's \
    printed equation (15) writes λ₁(L*) > 2^(-1/2) √n where the proof uses μ(L*) > 2^(-1/2) √n."

register_result "banaszczyk-dual-cosine-distance" where
  title := "Banaszczyk's inhomogeneous dual cosine-distance transference theorem"
  topic := "cryptography"
  sources := [
    { paper := Banaszczyk1993,
      theorem := "Theorem 2.3",
      locator := "printed pp. 632–633" }
  ]
  theorems := [
    Cslib.ForMathlib.ZLattice.exists_dual_cos_inner_le_and_norm_mul_infDist_le
  ]
  review := .recorded
  scope := "For any full-rank discrete lattice L in a finite-dimensional real inner \
    product space E and any point u ∉ L (forcing n = finrank ℝ E ≥ 1), \
    exists_dual_cos_inner_le_and_norm_mul_infDist_le exhibits a dual lattice vector v ∈ L* \
    satisfying cos (2π ⟪u, v⟫) ≤ 1 / 10 and ‖v‖ · Metric.infDist u (L : Set E) ≤ n. The \
    n = 1 case constructs a primal-minimal dual multiple directly giving cos ≤ 0 and product \
    ≤ 1 / 2 ≤ 1; for n ≥ 2 the proof applies Banaszczyk's shifted Gaussian tail bound \
    (tsum_gaussianWeight_norm_sub_gt_lt) at c = 99 / 100 and width s = d(u, L) / √n instead of \
    a closed-ball boundary perturbation."
