/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.Partials
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.Elliptical
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.PointwiseBounds

/-!
# Fourth derivatives, elliptical defect geometry, and discrete 2-point bounds for `Λ_ρ`

This umbrella module re-exports the analytic estimates on the bivariate Gaussian quadrant
probability `Λ_ρ(a, b)` (`ProbabilityTheory.gaussianQuadrant`) that power the direct discrete proof
of Majority is Stablest without Gaussian invariance smoothing loss
(`CslibFrontier.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest`).

## Submodules

* `CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.Partials`: Gaussian quantile
  and Mill's ratio bounds, the bivariate standard Gaussian density `bivariateGaussianPDF`,
  closed-form 2nd–4th directional derivatives of `Λ_ρ`, the four-corner domain record
  `BorellStepMem`, and 2nd/4th-order ray calculus for `twoPointBorellDefect`.
* `CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.Elliptical`: exact 4th-order
  null-direction asymptotics (`tendsto_twoPointBorellDefect_div_pow_four`), compactness of the
  positive ellipse (`fourthOrderBorellCoeff_pos_iff`, `sq_lt_of_fourthOrderBorellCoeff_pos`), and
  the sharp exponential lower bound on global quartic constants
  (`le_of_twoPointBorellDefect_le_mul_sq_mul_sq`).
* `CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.PointwiseBounds`: pointwise
  2-point defect bounds on `S_η = [η, 1 - η]²`, including opposite-sign negativity, the bilinear
  bound, quartic bounds, unbalanced-ratio negativity, and both interpolated mixed-exponent bounds
  (`twoPointBorellDefect_le_mixed_zeroKappa`, `twoPointBorellDefect_le_mixed_rpow`).

## Main results

* `ProbabilityTheory.mul_one_sub_cdf_lt_gaussianPDFReal`,
  `ProbabilityTheory.mul_lt_gaussianPDFReal_gaussianQuantile_one_sub`: Mill's ratio and upper
  quantile density bounds.
* `ProbabilityTheory.tendsto_twoPointBorellDefect_div_pow_four`,
  `ProbabilityTheory.fourthOrderBorellCoeff_pos_iff`,
  `ProbabilityTheory.le_of_twoPointBorellDefect_le_mul_sq_mul_sq`: exact 4th-order elliptical
  geometry and exponential `K₄(ρ)` lower bound.
* `Cslib.ForMathlib.ProbabilityTheory.twoPointBorellDefect_le_zero_of_mul_nonpos`,
  `Cslib.ForMathlib.ProbabilityTheory.twoPointBorellDefect_le_bilinear`,
  `Cslib.ForMathlib.ProbabilityTheory.twoPointBorellDefect_le_quartic`,
  `Cslib.ForMathlib.ProbabilityTheory.twoPointBorellDefect_le_zero_of_unbalanced`,
  `Cslib.ForMathlib.ProbabilityTheory.twoPointBorellDefect_le_mixed_zeroKappa`,
  `Cslib.ForMathlib.ProbabilityTheory.twoPointBorellDefect_le_mixed_rpow`: pointwise 2-point
  defect bounds on `S_η`.

## Implementation notes

Downstream modules (including `DiscreteMajorityIsStablest`) continue to import this umbrella
module unchanged, while internal cross-submodule calculus machinery lives under
`ProbabilityTheory.QuadrantFourthDeriv`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/
