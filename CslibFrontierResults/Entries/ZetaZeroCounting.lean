/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.HadamardLogDerivative
import CslibFrontier.Foundations.NumberTheory.ZetaZeroCounting

/-!
# Collected results: Hadamard log-derivative orbit cancellation and Riemann zeta zero counting
-/

register_result "zeta-zero-counting" where
  title := "Hadamard logarithmic derivative orbit cancellation and Riemann zeta zero counting"
  topic := "number theory"
  sources := [
    { paper := Kadiri2005,
      theorem := "§1 Eq. (1), §3.1 (Re B = -∑ Re(1/ϱ)), and the O(log t) asymptotic \
        consequence of §4.1.2 Lemma 4.3 (not the explicit bounds of Eqs. (33)-(38))",
      locator := "arXiv:math/0401238v1, §1 Eq. (1) p. 3, §3.1 p. 13, §4.1.2 Lemma 4.3 \
        pp. 23-25 (differs from Acta Arith. 117(4) (2005), 303-339, pp. 329-331)" },
    { paper := Hadamard1893,
      theorem := "Part III, §§36-37 (upper-bound order N(T) = O(T log T) only, from §36 \
        eqs. (51)-(52) and summary on p. 214; neither e/4 nor §37's lower bound)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part III, §§36-37, printed pp. 211-214 \
        (PDF pp. 42-45)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_le_explicit,
    Cslib.ForMathlib.NumberTheory.tsum_inv_sq_im_sub_le
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.re_completedRiemannZeta₀_zero_eq_tsum,
    Cslib.ForMathlib.NumberTheory.logDeriv_riemannZeta_eq_tsum,
    Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_eq_kadiri,
    Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_le_kadiri_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.summable_inv_sq_riemannZeta_zeros,
    Cslib.ForMathlib.NumberTheory.summable_re_inv_riemannZeta_zeros,
    Cslib.ForMathlib.NumberTheory.tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re,
    Cslib.ForMathlib.NumberTheory.norm_lfunctionTrivChar₁_le_on_strip,
    Cslib.ForMathlib.NumberTheory.zetaUnitStripZeroCount_le,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_add_one_sub_le,
    Cslib.ForMathlib.NumberTheory.zetaZeroCount_add_one_sub_cast_le,
    Cslib.ForMathlib.NumberTheory.ncard_riemannZetaZeros_strip_le,
    Cslib.ForMathlib.NumberTheory.card_divisorZeroIndex₀_box_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (0 human reviews occurred): prior \
    outside-authoring-fleet 6-pt check src-comm-19185-r2 passed at 77b2d2215a00 \
    (https://github.com/cslib-community/cslib-frontier/pull/19185#issuecomment-7887556716); \
    fresh non-author delta+whole 6-pt check by up-src-19185 on 2026-12-22 at f2c394206c99 \
    visually verified Kadiri2005 arXiv:math/0401238v1 (32 pp., SHA-256 \
    131603d16feee8edc597ff9b7194b8b93ff48335c68295e984a72c94e1c661d2, pp. 1, 3, 13, 23-25; \
    noting Acta Arith. 117(4) pp. 329-331 difference) and Hadamard1893 NUMDAM scan \
    JMPA_1893_4_9__171_0 (46 pp., SHA-256 \
    572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312, Part III §§36-37, \
    printed pp. 211-214 / PDF pp. 42-45), and verified claude-rev-19185-0665 \
    (https://github.com/cslib-community/cslib-frontier/pull/19185#issuecomment-7924324419) \
    locator/scope fixes (unused 4-zero orbit corollaries dropped, 13 corollaries & 2 \
    theorems unchanged; §1 eq. (1) + p. 3 positivity consequence, 1 ≤ s.re extension, \
    Backlund unnumbered p. 24 display vs eq. (33) sandwich, shared strip helpers in \
    CompletedXi.lean)."
  scope := "HadamardLogDerivative proves unconditional Hadamard-type logarithmic derivative \
    identities for riemannZeta over DivisorZeroIndex₀ in {w : ℂ | 0 < w.re ∧ w.re < 1} by \
    reusing riemannXi (CompletedXi.lean and RiemannZetaHadamard.lean), the cancellation identity \
    (completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re eliminating Re B (Kadiri2005 §3.1 p. 13, \
    with B = -completedRiemannZeta₀ 0), Kadiri2005 §1 Eq. (1) for Re(-ζ'(s)/ζ(s)), \
    nonnegativity tsum_re_inv_sub_zeta_zeros_nonneg_of_one_le_re for 1 ≤ s.re (extending §1 p. 3's \
    Re s > 1 positivity remark to Re s = 1), and the upper-bound consequence \
    neg_re_logDeriv_riemannZeta_le_kadiri_of_one_lt_re for 1 < s.re (from §1 eq. (1) and the \
    p. 3 positivity remark, not a displayed formula on p. 3). ZetaZeroCounting proves a cubic \
    strip bound on LFunctionTrivChar₁ 1 on -1/2 ≤ s.re ≤ 9/2, supporting Jensen unit-strip \
    bounds (zetaUnitStripZeroCount_le ≤ 142 * log(|t|+2) and zetaZeroCount_add_one_sub_cast_le ≤ \
    284 * log T, not stated in Kadiri2005 or Hadamard1893), crude explicit zero-counting \
    zetaZeroCount T ≤ 639 * T * log T for T ≥ 2 (matching only the O(T log T) upper-bound order \
    in Hadamard1893 Part III §§36-37, neither §36's e/4 constant nor §37's lower bound, and \
    neither Backlund's sharp (T/2π) log(T/2π) - T/2π + O(log T) estimate from the unnumbered \
    display on Kadiri2005 p. 24 nor Kadiri2005's derived sandwich N₂(u) ≤ N(u) ≤ N₁(u) in \
    Eq. (33) on p. 24), and the qualitative O(log(|t|+2)) asymptotic consequence of Kadiri2005 \
    §4.1.2 Lemma 4.3 (arXiv:math/0401238v1 p. 25, ∑' |γ - t| ≥ 1, 1/(γ - t)^2 ≤ C * log(|t|+2) \
    for all t : ℝ at cutoff t₀ = 1 with existential constant C > 0, rather than Eqs. (36)-(38) \
    or Acta Arith. 117(4) pp. 329-331)."
