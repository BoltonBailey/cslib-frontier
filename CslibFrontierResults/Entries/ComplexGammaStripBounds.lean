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

/-! # Collected results: Complex Gamma strip, right-half-plane growth, and critical-line bounds -/

register_result "complex-gamma-strip-bounds" where
  title := "Complex Gamma real-axis modulus comparison and vertical-strip bounds"
  topic := "special functions"
  sources := [
    { paper := DLMF, theorem := "Eq. 5.6.6 (restricted to 0 < Re z)",
      locator := "Version 1.2.9 (2026-12-15), Chapter 5, §5.6(ii), Eq. 5.6.6" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.le_one_of_mem_Icc,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_Gamma_re,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_one,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_Gamma_re_sq,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_norm_sq_Gamma_re,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_strip
  ]
  review := .recorded
  reviewNote := "Narrowed from the PR #18147 outside-authoring-fleet agent source check \
    (reviewer-codex-edemaine-18147-source at 97099a6f5149 against DLMF Chapter 5 v1.2.9 in \
    https://github.com/cslib-community/cslib-frontier/pull/18147#pullrequestreview-6412336624; \
    explicit constants tightened in f5678814e49e; not human review) to claim only DLMF \
    Eq. 5.6.6 on 0 < Re z, moving proof input Eq. 5.2.1 into scope and splitting the elementary \
    right-half-plane growth bounds into complex-gamma-right-half-plane-growth (original := \
    true); awaits fresh non-author review."
  scope := "Pointwise real-axis comparison and vertical-strip upper bounds for Real.Gamma and \
    Complex.Gamma in the open right half-plane. \
    le_one_of_mem_Icc bounds Real.Gamma x ≤ 1 for x ∈ Set.Icc 1 2 by convexity. \
    norm_le_Gamma_re proves ‖Complex.Gamma z‖ ≤ Real.Gamma z.re for 0 < z.re using Mathlib's \
    Euler integral Complex.Gamma_eq_integral (DLMF §5.2(i) Eq. 5.2.1, proof input only), \
    matching DLMF §5.6(ii) Eq. 5.6.6 on the open right half-plane (excluding z.re ≤ 0, where \
    Real.Gamma z.re can be negative and DLMF Eq. 5.6.6 uses |Γ(x)|). \
    norm_le_one, norm_sq_le_Gamma_re_sq, and norm_sq_le_norm_sq_Gamma_re record the unit-strip \
    (1 ≤ z.re ≤ 2) and squared consequences. \
    norm_le_strip proves ‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1) for 0 < a ≤ w.re ≤ 1 by \
    splitting the Euler integral at t = 1."

register_result "complex-gamma-right-half-plane-growth" where
  title := "Elementary right-half-plane growth and finite-order bounds for Complex.Gamma and \
    Deligne's archimedean factor"
  topic := "special functions"
  original := true
  sources := []
  theorems := [
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.stirling_bound_re_ge_zero,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_bound_re_ge_zero,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_bound_re_ge_zero,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_finite_order
  ]
  review := .recorded
  reviewNote := "Split out from complex-gamma-strip-bounds as an independent formulation \
    (original := true, sources := []) so elementary recurrence bounds are not attributed to \
    DLMF §5.11 Stirling asymptotics or error bounds (historical PR #18147 agent check \
    https://github.com/cslib-community/cslib-frontier/pull/18147#pullrequestreview-6412336624 \
    was not human review); awaits fresh non-author review."
  scope := "Elementary explicit-constant (C = 1) right-half-plane upper bounds adapted from \
    PrimeNumberTheoremAnd. \
    stirling_bound_re_ge_zero, half_bound_re_ge_zero, and gammaReal_bound_re_ge_zero prove \
    ‖f s‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) = (1 + ‖s‖) ^ ‖s‖ for f(s) = Complex.Gamma s, \
    Complex.Gamma (s / 2), and Complex.Gammaℝ s = π ^ (-s / 2) * Γ(s / 2) on 0 ≤ s.re and \
    1 ≤ ‖s‖ by iterating Mathlib's Complex.Gamma_add_one (DLMF §5.5(i) Eq. 5.5.1, proof input \
    only) into [1, 2] and applying norm_le_one. \
    Compared with Stirling's asymptotic expansion in DLMF §5.11 (Eq. 5.11.3) and half-plane \
    decay in DLMF Eq. 5.6.9 (neither proved here), this elementary bound omits the exponential \
    factor e^{-Re s}, the algebraic factor s^{-1/2}, the vertical-ray decay -Im s * arg s \
    (and exp (-π |Im s| / 2) of Eq. 5.6.9), and the √(2π) leading constant; the identifier \
    stirling_bound_re_ge_zero is retained for downstream compatibility. \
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
