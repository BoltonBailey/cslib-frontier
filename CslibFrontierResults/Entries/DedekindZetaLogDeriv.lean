/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.LogDeriv

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: Dedekind zeta logarithmic derivative and rational domination
-/

register_result "dedekind-zeta-logderiv" where
  title := "Dedekind zeta logarithmic derivative and [K : ℚ] domination"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem := "Part II, § 1 eq. (53) and § 2 unnumbered series display \
        (-ζ_K'(s)/ζ_K(s) = ∑_P ∑_{m≥1} log N(P)/N(P)^{ms} = ∑_{n≥1} L_K(n)/n^s)",
      locator := "Math. Ann. 56 (1903), Part II, § 1 eq. (53) and § 2 (pp. 667–668, \
        PDF pp. 24–25)" }
  ]
  theorems := [
    logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal,
    logDeriv_dedekindZeta_eq_neg_tsum_primePow,
    norm_logDeriv_dedekindZeta_le_re
  ]
  corollaries := [
    tsum_vonMangoldtIdeal_dvd,
    dedekindZeta_eq_exp_tsum_neg_log,
    dedekindZeta_ne_zero_of_one_lt_re,
    norm_dedekindZeta_le_riemannZeta_pow,
    norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (0 human reviews) by \
    codex-edemaine-source-20259 (SOURCE PASS at defca4149f5e3d2ca131b00f0fb277c7e0897d49, \
    https://github.com/cslib-community/cslib-frontier/pull/20259#pullrequestreview-6435482188) \
    against Landau1903 GDZ scan (PPN235181684_0056/LOG_0045, 27 pages, SHA-256 \
    d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d, Part II §§ 1–2 \
    pp. 665, 667–668 / PDF pp. 22, 24–25); agent source review is not human review."
  scope := "For any number field K and s : ℂ with 1 < s.re, \
    logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal and \
    logDeriv_dedekindZeta_eq_neg_tsum_primePow prove the complex logarithmic-derivative Dirichlet \
    series identities deriv (dedekindZeta K) s / dedekindZeta K s = \
    -∑' I, vonMangoldtIdeal K I * (Ideal.absNorm I) ^ (-s) and \
    -∑' P k, Real.log (Ideal.absNorm P.asIdeal) * (Ideal.absNorm P.asIdeal) ^ (-(k + 1) * s) \
    (Landau1903 Part II § 2, p. 668, written over integral ideals rather than rational integers \
    L_K(n)). norm_logDeriv_dedekindZeta_le_re proves \
    ‖ζ_K'(s)/ζ_K(s)‖ ≤ -(ζ_K'(s.re)/ζ_K(s.re)).re (Landau1903 Part II § 1 eq. (53), p. 667), \
    extending the half-plane range beyond Landau's printed (53) range (s = 1 + ε + it, \
    t ≥ 10, γ/(2ρ log^9 t) ≤ ε ≤ 1) to all Re(s) > 1. Standard derived corollaries \
    (tsum_vonMangoldtIdeal_dvd, dedekindZeta_eq_exp_tsum_neg_log, \
    dedekindZeta_ne_zero_of_one_lt_re, norm_dedekindZeta_le_riemannZeta_pow, \
    norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul) are formalized directly from the \
    ideal von Mangoldt divisor identity, Euler product logarithm, and prime-splitting inertia \
    identity rather than cited as verbatim numbered statements in Landau1903."
