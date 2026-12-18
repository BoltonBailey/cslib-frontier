/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.DigammaSeries

/-!
# Collected results: partial-fraction series and vertical-strip bounds for the digamma function
-/

register_result "digamma-series-and-strip-bounds" where
  title := "Partial-fraction series and logarithmic vertical-strip bounds for the digamma function"
  topic := "special functions"
  sources := [
    { paper := DLMF,
      theorem := "§5.7(ii), Eq. (5.7.6); §5.11(i), Eq. (5.11.2) (leading-order strip bound)",
      locator := "Version 1.2.9 (2026-12-15), https://dlmf.nist.gov/5.7 and \
        https://dlmf.nist.gov/5.11" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.hasSum_digamma,
    Cslib.ForMathlib.Complex.digamma_eq_tsum,
    Cslib.ForMathlib.Complex.exists_norm_digamma_le_log
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.exists_norm_digamma_div_two_le_log,
    Cslib.ForMathlib.Complex.differentiableAt_digamma,
    Cslib.ForMathlib.Complex.continuousAt_digamma
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    reviewer-codex-edemaine-18149-source at ccce90de639bd49d588ac72bd7d1d2a4d41b6f9a \
    (https://github.com/cslib-community/cslib-frontier/pull/18149#pullrequestreview-6412337394), \
    which read NIST DLMF Release 1.2.9 (2026-12-15) §§5.7(ii) Eq. (5.7.6) and 5.11(i) \
    Eq. (5.11.2), opened Complex.digamma = logDeriv Complex.Gamma, and verified the primary \
    series and strip-bound statements (unchanged in subsequent fixes). A subsequent fix resolving \
    https://github.com/cslib-community/cslib-frontier/pull/18149#pullrequestreview-6414679847 \
    weakened differentiableAt_digamma and continuousAt_digamma to the full pole-free domain, \
    removed the bounded-substrip wrappers, and updated scope."
  scope := "For any complex z avoiding the non-positive integers (∀ n : ℕ, z ≠ -(n : ℂ)), \
    hasSum_digamma and digamma_eq_tsum prove the exact partial-fraction series \
    Complex.digamma z = -Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - \
    1 / ((n : ℂ) + z)) matching DLMF §5.7(ii) Eq. (5.7.6). On vertical strips a ≤ z.re ≤ b \
    with 0 < a, exists_norm_digamma_le_log (and its half-argument specialization \
    exists_norm_digamma_div_two_le_log) proves a strip-uniform existential constant bound \
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.digamma z‖ ≤ C * Real.log (|z.im| + 2) \
    (without exposing an explicit formula for C in the theorem statement), capturing the \
    leading-order O(log |Im z|) vertical-strip growth from DLMF §5.11(i) Eq. (5.11.2) rather than \
    the full sector Poincaré asymptotic expansion ψ(z) ~ ln z - 1/(2z) - ∑ B_{2k}/(2k z^{2k}). \
    Complex differentiability and continuity on the full pole-free domain \
    {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} are also recorded."
