/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.KirshnerSamorodnitsky
import CslibFrontier.Foundations.Data.Code.OddCircuitAsymptotic

/-! # Kirshner–Samorodnitsky bounds and Saglam's linear codes exceeding the GV bound -/

register_result "kirshner-samorodnitsky-moment-and-tail" where
  title := "Kirshner–Samorodnitsky moment ratio and upper tail bounds for low-degree Boolean \
    polynomials"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := KirshnerSamorodnitsky2021,
      theorem := "Theorem 1.3 (upper bound), Corollary 1.4, Theorem 1.5 (upper tail), Lemma 2.5, \
        and Proposition 2.6",
      locator := "arXiv:1909.11929v1 (26 Sep 2019, 69 pp., printed = PDF pp., SHA-256 \
        2aa990dc), §1.2.1 p. 10 (Thm. 1.3 eq. (5), Cor. 1.4), §1.2.2 p. 11 (Thm. 1.5 eq. (6)), \
        and §2.1.1–2.1.4 pp. 15–17" }
  ]
  theorems := [
    Cslib.BitString.expect_abs_rpow_le_of_lowDegree,
    Cslib.BitString.expect_abs_pow_three_le_of_lowDegree,
    Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two,
    Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two
  ]
  corollaries := [
    Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq,
    Cslib.BitString.expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree,
    Cslib.BitString.strictMonoOn_ksParam,
    Cslib.BitString.ksPsi_eq_ksMomentExp,
    Cslib.BitString.ksPsi_three_eq
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against \
    KirshnerSamorodnitsky2021 (https://arxiv.org/pdf/1909.11929v1.pdf, 69 pp., printed = PDF pp. \
    1–69, SHA-256 2aa990dcff563d831ec212bf02abeb63ff6e47f6183fae74bc3ecb5a0d2b185d: §1.2.1 Theorem \
    1.3 eq. (5) & Corollary 1.4 p. 10, §1.2.2 Theorem 1.5 eq. (6) p. 11, §2.1.1–2.1.4 pp. 15–17 \
    with Lemma 2.5 & Proposition 2.6 p. 17). Checked all four moment-ratio and upper-tail theorems \
    in CslibFrontier.Foundations.BooleanAnalysis.KirshnerSamorodnitsky; scope discloses omission \
    of Krawtchouk lower-bound tightness parts and 0 < w, f ≠ 0 guards."
  scope := "Uniform Boolean cube (ι → Bool) with finite index type ι. Proves the upper moment \
    ratio bound E|f|^p ≤ (E f^2)^(p/2) exp(|ι| ψ(p, w / |ι|)) for every p ≥ 2, 2 w ≤ |ι|, and \
    f ∈ lowDegree ℝ ι w (Corollary 1.4, in nats), its closed-form p = 3 specialization with \
    ksGamma, and the upper tail bound Pr[|f| ≥ ‖f‖₂ exp(|ι|(τ(w/|ι|, y) - h(w/|ι|)/2))] ≤ \
    exp(|ι|(h(y) - log 2)) for 0 < w, 2 w ≤ |ι|, f ≠ 0, and 0 ≤ y ≤ 1/2 (Theorem 1.5 eq. (6); \
    the hypotheses 0 < w and f ≠ 0 rule out the printed degree-0/y=0 counterexample f ≡ 1 and \
    the zero function f = 0, while the strict-event corollary \
    dens_gt_le_exp_binEntropy_sub_log_two drops both 0 < w and f ≠ 0 on the non-Chebyshev \
    integral sub-regime 0 ≤ y ≤ 1/2 - √((w/|ι|)(1 - w/|ι|)) where τ agrees with ksTailExponent). \
    Lower \
    bounds showing near-tightness for Krawtchouk polynomials (second parts of Theorem 1.3 and \
    Theorem 1.5) are not formalized here."

register_result "saglam-linear-codes-beyond-gv" where
  title := "Binary linear codes exceeding the Gilbert–Varshamov bound by Ω(n)"
  topic := "coding theory"
  sources := [
    { paper := Saglam2027,
      theorem :=
        "Abstract existence theorem, Section 3.3 sharp constant, Lemma 3.1, and Remark 3.2",
      locator := "STOC 2027 submission 1516 (7 pp., SHA-256 ac6f2bba), Abstract p. 1, §§1–2 pp. \
        1–3, Lemma 3.1 p. 4, §3.3 and Remark 3.2 pp. 4–5, Appendix A pp. 6–7" }
  ]
  theorems := [
    Cslib.Code.exists_parityCheckCode_sharp,
    Cslib.Code.exists_parityCheckCode,
    Cslib.Code.exists_linearIndep_kernel_sharp
  ]
  corollaries := [
    Cslib.Code.exists_puncturedBallFourierBounds,
    Cslib.Code.exists_parityCheckCode_sharp_of_fourierBounds,
    Cslib.Code.exists_le_minDist_parityCheckCode_of_moment_tail,
    Cslib.Code.card_filter_not_linearIndepOn_div_le_moment_add_tail
  ]
  review := .recorded
  scope := "Unconditional existence over 𝔽₂ = ZMod 2 with explicit uniform asymptotic quantifiers: \
    for every 0 < ε < 1/2 and 0 < ζ < 1 there are K and N such that for all n ≥ N and \
    K log₂ n ≤ d ≤ (1/2 - ε) n, some binary parity-check matrix H defines a linear code of minimum \
    distance at least d with ((1 - ζ)/4) (n log 2 - log V) 2^n ≤ |C| V, where V = ∑_{1 ≤ i < d} \
    C(n, i), yielding c_ε n 2^n ≤ |C| V for c_ε = (log 2 - h(1/2 - ε))/8 (and any c < (log 2 - \
    h(1/2 - ε))/4 as ζ → 0). Also proves Lemma 3.1 unconditionally (with explicit moment constant \
    C = 2) and Remark 3.2 (for every failure tolerance η > 0, the same redundancy m makes \
    B_d ∩ ker M linearly independent over 𝔽₂ for all but at most an η-fraction of m × n matrices). \
    The paper's continuous-time random walk is replaced by direct sinh/exp power-series identities."
