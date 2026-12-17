/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.Convolution
public import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.DivisorMoments
public import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.Bilinear
public import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.ExponentialSums

/-!
# Vaughan's Identity and Classical Bilinear Prime Sums

Aggregator module re-exporting foundational step infrastructure (toward downstream analytic number
theory consumers and `CslibFrontierResults/` registration tracked in `#17963`, without claiming
primary-source-verified endpoints) for Vaughan's identity, Heath-Brown's generalized identity,
divisor moment bounds, Type I/II bilinear decompositions, Vinogradov spacing estimates, and
finite-cutoff exponential sum bounds for `Λ` and `μ` using `Real.fourierChar` and `UnitAddCircle`
(after [Vaughan1977]; [HeathBrown1982]; [Vaughan1997]; [Davenport2000]; [IwaniecKowalski2004]).

## Main definitions

* `Cslib.NumberTheory.VaughanIdentity.truncLe`, `truncGt`: arithmetic function cutoffs.
* `Cslib.NumberTheory.VaughanIdentity.vaughanVonMangoldtTypeICoeff`,
  `vaughanMoebiusTypeICoeff`, `vaughanTypeIICoeff`: Type I and Type II Vaughan coefficients.
* `Cslib.NumberTheory.VaughanIdentity.dyadicBlock`: half-open dyadic interval partition blocks.
* `Cslib.NumberTheory.VaughanIdentity.minInvDist`: clamped nearest-integer reciprocal bound
  `min H (1 / (2 * ‖(θ : UnitAddCircle)‖))`.

## Main results

* `Cslib.NumberTheory.VaughanIdentity.vaughan_vonMangoldt_eq`, `vaughan_moebius_eq`,
  `heathBrown_moebius_eq`, `heathBrown_vonMangoldt_eq`: foundational algebraic steps toward
  `#17963`.
* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_divisor_card_sq_le`,
  `sum_Ioc_vonMangoldt_sq_le`: divisor and von Mangoldt second-moment bounds.
* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_vonMangoldt_smul_eq_vaughan`,
  `sum_Ioc_moebius_smul_eq_vaughan`, `norm_bilinear_typeII_le_of_inner`,
  `norm_sum_vonMangoldt_le_of_typeI_typeII`: bilinear Type I/II reductions over `Ioc 0 N`.
* `Cslib.NumberTheory.VaughanIdentity.norm_sum_Ioc_fourierChar_le_minInvDist`,
  `sum_Ioc_minInvDist_const_le`, `sum_Ioc_minInvDist_div_le`,
  `norm_bilinear_typeII_fourierChar_le`, `norm_sum_vonMangoldt_fourierChar_le`: foundational steps
  toward `#17963` for Vinogradov spacing, bilinear Type II sums, and minor-arc prime exponential
  sum bounds.
* `Cslib.NumberTheory.VaughanIdentity.norm_sum_moebius_fourierChar_le`: foundational step toward
  `#17963` for the Möbius exponential sum bound with `U = V = ⌊N ^ (1 / 3)⌋` and Cauchy–Schwarz on
  `d(m)`.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [D. R. Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan
  identity*][HeathBrown1982]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][Vaughan1977]
* [R. C. Vaughan, *The Hardy–Littlewood Method*][Vaughan1997]
-/
