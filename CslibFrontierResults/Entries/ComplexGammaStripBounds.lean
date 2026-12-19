/-
Copyright (c) 2026 Matteo Cipollina, PrimeNumberTheoremAnd contributors, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, PrimeNumberTheoremAnd contributors, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.CriticalLineDecay
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.StripBounds

/-! # Collected results: Complex Gamma strip, Stirling, and critical-line bounds -/

register_result "complex-gamma-strip-bounds" where
  title := "Complex Gamma strip, Stirling, and Deligne archimedean factor bounds"
  topic := "special functions"
  sources := [
    { paper := DLMF, theorem := "Eqs. 5.2.1, 5.5.1, 5.6.6, and §5.11",
      locator := "Version 1.2.9 (2026-12-15), Chapter 5, §§5.2(i), 5.5(i), 5.6(ii), \
        5.11(i)–(ii)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.le_one_of_mem_Icc,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_Gamma_re,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_one,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_Gamma_re_sq,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_norm_sq_Gamma_re,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_strip,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.stirling_bound_re_ge_zero,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_bound_re_ge_zero,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_bound_re_ge_zero,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_finite_order
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    reviewer-codex-edemaine-18147-source at 97099a6f5149 against DLMF Chapter 5 (v1.2.9) in \
    https://github.com/cslib-community/cslib-frontier/pull/18147#pullrequestreview-6412336624; \
    f5678814e49e tightened norm_le_strip and the right-half-plane bounds to explicit constants \
    (C = 1; A = 1, B = 2) resolving pullrequestreview-6413052242, and follow-up commits removed \
    Eq. 5.4.6 (pullrequestreview-6414663644) and rescoped per \
    pullrequestreview-6416279644 (keeping stirling_bound_re_ge_zero as the Re ≥ 0, ‖s‖ ≥ 1 \
    Stirling bound and keeping norm_Gamma_le_rpow_of_re_ge_one private)."
  scope := "Pointwise and strip upper bounds for Real.Gamma, Complex.Gamma, and Deligne's \
    archimedean factor Complex.Gammaℝ in the right half-plane. \
    le_one_of_mem_Icc bounds Real.Gamma x ≤ 1 for x ∈ Set.Icc 1 2. \
    norm_le_Gamma_re proves ‖Complex.Gamma z‖ ≤ Real.Gamma z.re for 0 < z.re from Euler's \
    integral (DLMF Eq. 5.2.1), matching DLMF Eq. 5.6.6 on the open right half-plane (excluding \
    z.re ≤ 0). \
    norm_le_strip proves ‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1) for 0 < a ≤ w.re ≤ 1. \
    stirling_bound_re_ge_zero, half_bound_re_ge_zero, and gammaReal_bound_re_ge_zero prove \
    explicit-constant (C = 1) upper bounds Real.exp (‖s‖ * Real.log (1 + ‖s‖)) for 0 ≤ s.re \
    and 1 ≤ ‖s‖ by iterating Complex.Gamma_add_one (DLMF Eq. 5.5.1) into [1, 2], rather than \
    the sharp leading-constant asymptotic of DLMF Eq. 5.11.3 or the vertical decay factor \
    exp (-π |y| / 2) of Eq. 5.6.9. \
    gammaReal_finite_order deduces ‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2) (A = 1, B = 2) for \
    0 ≤ s.re and 1 ≤ ‖s‖."

register_result "complex-gamma-critical-line-decay" where
  title := "Critical-line Gamma modulus identity and exponential decay"
  topic := "special functions"
  sources := [
    { paper := DLMF, theorem := "Eq. 5.4.4",
      locator := "Version 1.2.9 (2026-12-15), Chapter 5, §5.4(i), Eq. 5.4.4" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_vertical_norm_sq,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_vertical_norm_le_exp
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    reviewer-codex-edemaine-18147-source at 97099a6f5149 against DLMF Chapter 5 (v1.2.9, \
    Eqs. 5.4.4 and 5.5.3) in \
    https://github.com/cslib-community/cslib-frontier/pull/18147#pullrequestreview-6412336624; \
    f5678814e49e and follow-up commits preserved both statements (renamed to \
    half_vertical_*) and resolved pullrequestreview-6413052242 and pullrequestreview-6414663644."
  scope := "Exact squared modulus identity ‖Complex.Gamma (1 / 2 + τ * I)‖ ^ 2 = \
    Real.pi / Real.cosh (Real.pi * τ) for all τ : ℝ via Euler's reflection formula \
    (DLMF Eq. 5.5.3) and conjugation symmetry, matching DLMF Eq. 5.4.4 verbatim, together with \
    the derived exponential decay bound √(2π) * exp (-(π * |τ| / 2))."
