/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.MehlerHermite

/-! # Complex Mehler–Hermite L^p to L^{p'} contraction -/

register_result "beckner-mehler-hermite-contraction" where
  title := "Complex Mehler–Hermite L^p to L^{p'} contraction"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Theorem 2 (eqs. [7]–[8])",
      locator := "PNAS 72(2), Feb 1975, p. 638, eqs. [7]–[8] \
        (dense-polynomial extension pp. 638–639; DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.norm_mehlerCLM_le,
    Cslib.ForMathlib.Analysis.Fourier.mehlerCLM_poly
  ]
  corollaries := [
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_mehlerOp_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by coordinator-codex-edemaine \
    (@edemaine, not human review) at 92f035ca7d76 against Beckner (1975) PNAS 72(2), p. 638, \
    eqs. [7]–[8], and pp. 638–639 \
    (https://www.pnas.org/doi/pdf/10.1073/pnas.72.2.638#page=1) in \
    https://github.com/cslib-community/cslib-frontier/pull/18713#pullrequestreview-6426675262 \
    (paired with whole-PR code approval by rev-comm-18713 at 92f035ca7d76 in \
    https://github.com/cslib-community/cslib-frontier/pull/18713#issuecomment-7875479618). \
    Updated the locator, bounded-extension vs. restricted-integral companion framing, and \
    manual/sources.md afterward without modifying any CslibFrontier/ declarations."
  scope := "Proves Beckner's Theorem 2 (p. 638, eqs. [7]–[8]) Gaussian Mehler contraction for \
    ω = i √(p - 1) from L^p to L^q (p⁻¹ + q⁻¹ = 1) with respect to the standard Gaussian \
    measure gaussianReal 0 1. The bounded-extension correspondence (norm_mehlerCLM_le and \
    mehlerCLM_poly via continuous linear extension mehlerCLM from dense polynomials, \
    pp. 638–639) matches eq. [8]'s full L^p operator bound on complex Gaussian Lp for all \
    1 < p ≤ 2 (including the p = q = 2 L² contraction). The corollary eLpNorm_mehlerOp_le (with \
    mehlerCLM_eq_mehlerOp_of_memLp_two) is the restricted integral companion, assuming \
    1 < p < 2 and MemLp f 2 (gaussianReal 0 1) (strictly stronger than L^p for p < 2) so the \
    pointwise Bochner Mehler kernel integral is well-defined. Only ω = i √(p - 1) is covered: \
    Nelson's real hypercontractive parameters r ∈ [-1, 1] with |r| ≤ √((p-1)/(q-1)), other \
    complex parameters ω ∈ ℂ (where |ω| ≤ √((p-1)/(q-1)) alone does not suffice), and \
    multi-dimensional Ornstein–Uhlenbeck semigroups are not formalized."
