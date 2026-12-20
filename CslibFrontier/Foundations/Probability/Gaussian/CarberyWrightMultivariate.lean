/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.Anticoncentration
public import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.CDFInvariance

/-!
# Multivariate Carbery–Wright anticoncentration and O'Donnell's CDF invariance principle

Umbrella module re-exporting multivariate Gaussian polynomial anticoncentration after
[Carbery and Wright][CarberyWright2001] and the all-degree CDF invariance principle on the Boolean
hypercube ([O'Donnell, §11.6, Theorem 11.71, p. 364][ODonnell2014]).

## Submodule organization

The development is organized into six cohesive submodules under
`CslibFrontier/Foundations/Probability/Gaussian/CarberyWright/`:

* `CarberyWright.CircleVariation`: circular Ornstein–Uhlenbeck rotation invariance
  `(x cos θ + y sin θ, -x sin θ + y cos θ)`, complex trigonometric polynomial lift, and the 1D
  circle total-variation bound (`≤ 4 d ε`).
* `CarberyWright.GaussianDecoupling`: truncated Gaussian constants, elementary Gaussian Khintchine
  lower bound (`E[‖B g‖₂] ≥ (√3)⁻¹ ‖B‖_F`), and the Gaussian decoupling lower bound under
  conditioning on `|v ⬝ᵥ z| ≤ ε`.
* `CarberyWright.PolynomialPoincare`: univariate Hermite expansion and multivariate Gaussian
  Poincaré inequality `Var[p(G)] ≤ ∑ i, E[(∂ᵢ p)(G)²]` via coordinate-0 tensorization.
* `CarberyWright.SurfaceAreaFilter`: filtered Gaussian surface-area integral bound, periodic
  Sobolev filter on great circles, and the combined star surface-area estimate.
* `CarberyWright.Anticoncentration`: degree-induction parameter optimization and vector, scalar,
  variance-normalized, and sharp degree-one Gaussian Carbery–Wright anticoncentration.
* `CarberyWright.CDFInvariance`: multilinear Carbery–Wright anticoncentration, `C⁴`
  smoothing-width optimization, general Hypothesis 11.65 CDF invariance, and O'Donnell's
  Theorem 11.71 on the Boolean hypercube.

## Scope

In [CarberyWright2001], the anticoncentration inequality is stated for arbitrary
Banach-space-valued polynomials over general log-concave probability measures on `ℝⁿ`, bounding
`Pr[‖p(X)‖ ≤ α]` against `(E[‖p(X)‖^(q / d)])^(1 / q)` with linear-in-`q` prefactor `C q` (`2 C d`
at `q = 2 d`). Here `X` is `ℝᵐ` (`ℓ₂ᵐ`) or `ℝ`, `μ` is the standard Gaussian `N(0, Iₙ)`, and the
rotation-induction proof yields the explicit polynomial-in-`d` prefactor `13 d²` (and `91 k²` in
Theorem 11.71) rather than `C d` (from log-concave reverse Hölder inequalities) and `O(k)` in
[ODonnell2014] Theorem 11.71 (p. 364). The exponents `ε^(1 / d)` and `ε^(1 / (4 k + 1))` are
exact, while Theorem 11.71 here explicitly admits arbitrary positive `Var[f]` (dividing `ε` by
`Var[f]`) and handles `Var[f] = 0` separately.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_vec_norm_le`: vector-valued
  Carbery–Wright anticoncentration `≤ 13 d² ε^(1 / d)` for `d ≥ 1`.
* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_abs_eval_le`: scalar
  `L²`-normalized Carbery–Wright over any finite index type `ι`.
* `Cslib.ForMathlib.ProbabilityTheory.carberyWright_gaussian_anticoncentration`: all-`t`,
  variance-normalized Carbery–Wright `≤ 13 d² ε^(1 / d)`.
* `Cslib.ForMathlib.ProbabilityTheory.carberyWright_gaussian_anticoncentration_deg_one`: sharp
  degree-one Gaussian anticoncentration `≤ √(2 / π) ε`.
* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`:
  Carbery–Wright for multilinear forms `multilinearEval c`.
* `Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_multilinearEval_le_sub_gaussian_le`: CDF
  invariance `≤ 91 k² ε^(1 / (4 k + 1))` for general Hypothesis 11.65 product measures.
* `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le`: O'Donnell Theorem 11.71 on
  the Boolean cube for all `k ≥ 1` and `Var[f] > 0`.
* `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero`: exact CDF
  equality for zero-variance functions on the cube.

## Implementation notes

* This file publicly re-exports `CarberyWright.Anticoncentration` and `CarberyWright.CDFInvariance`
  so callers importing `CarberyWrightMultivariate` see the complete public theorem API unchanged
  without pulling in internal proof helpers.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], arXiv:2105.10386v1, Section 11.6
  (pp. 363–364) and Section 11.8 (Exercise 11.45, p. 381).
-/
