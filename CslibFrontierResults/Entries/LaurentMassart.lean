/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.LaurentMassart

/-!
# Collected results: Laurent–Massart chi-squared MGF and tail bounds
-/

register_result "laurent-massart-chi-squared-concentration" where
  title := "Laurent–Massart chi-squared MGF and tail inequalities"
  topic := "probability"
  sources := [
    { paper := LaurentMassart2000,
      theorem := "Section 4.1, Lemma 1, displays (4.1)–(4.2), and Comments, displays (4.3)–(4.4)",
      locator := "Ann. Stat. 28(5) (2000), Section 4.1, printed pp. 1325–1326 \
        (displays (4.1)–(4.4) on printed p. 1325, proof pp. 1325–1326; Journal PDF pp. 24–25)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_ge_ciSup_le,
    Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_le_neg_le,
    Cslib.ForMathlib.Probability.measureReal_sum_sq_sub_card_ge_le,
    Cslib.ForMathlib.Probability.measureReal_sum_sq_sub_card_le_neg_le
  ]
  corollaries := [
    Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_ge_le,
    Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_gt_le,
    Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_lt_neg_le,
    Cslib.ForMathlib.Probability.mgf_sum_mul_sq_sub_one_le,
    Cslib.ForMathlib.Probability.mgf_neg_sum_mul_sq_sub_one_le,
    Cslib.ForMathlib.Probability.mgf_sq_sub_one,
    Cslib.ForMathlib.Probability.mgf_sq_sub_one_le,
    Cslib.ForMathlib.Probability.mgf_neg_sq_sub_one,
    Cslib.ForMathlib.Probability.mgf_neg_sq_sub_one_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by coordinator-codex-edemaine-18121 \
    (edemaine) at commit 393967f749d0223b7832fccd2e768e36ab51442b on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18121#pullrequestreview-6417233384); \
    not human review. Read LaurentMassart2000 (Ann. Stat. 28(5), 2000, Section 4.1, Lemma 1, \
    Comments directly below it, and the MGF argument on printed pp. 1325–1326 / Journal PDF \
    pp. 24–25, SHA-256 5ada2eaf45a82e0deea73bcd5180a5dd3c8e1d125c5f65c4d4cce6458deea54a; all \
    four displays (4.1)–(4.4) appear on printed p. 1325). Verified finite HasLaw and iIndepFun \
    hypotheses give the paper's independent standard Gaussians, \
    measureReal_sum_mul_sq_sub_one_ge_ciSup_le and measureReal_sum_mul_sq_sub_one_le_neg_le \
    formalize (4.1)–(4.2) with explicit nonzero-weight guards and 0 ≤ t, \
    measureReal_sum_sq_sub_card_ge_le and measureReal_sum_sq_sub_card_le_neg_le formalize \
    (4.3)–(4.4) (with [Nonempty ι] and the equivalent U - D lower-tail form), the strict \
    companions cover the degenerate boundary, and the signed-weight upper bound and MGF \
    extensions are derived results. Prior whole-PR proof review at the same commit by \
    schoppmp-rev-18121 \
    (https://github.com/cslib-community/cslib-frontier/pull/18121#pullrequestreview-6414143407)."
  scope := "Finite [Fintype ι] independent standard Gaussian variables Z i (HasLaw (Z i) \
    (gaussianReal 0 1) P and iIndepFun Z P). Displays (4.1) and (4.2) (printed p. 1325) are \
    formalized by measureReal_sum_mul_sq_sub_one_ge_ciSup_le (requiring ∃ i, 0 < a i and 0 ≤ t, \
    allowing negative weights below ⨆ i, a i > 0) and measureReal_sum_mul_sq_sub_one_le_neg_le \
    (requiring ∀ i, 0 ≤ a i, a ≠ 0, and 0 ≤ t); the explicit nonzero-weight guards exclude the \
    all-zero case where both weak inequalities count Set.univ with probability 1 > exp (-t) at \
    t > 0, while t = 0 yields bound 1. Unit-weight specializations (a = 1, M = 1) give displays \
    (4.3) and (4.4) (printed p. 1325) as measureReal_sum_sq_sub_card_ge_le (arbitrary [Fintype ι], \
    including Empty) and measureReal_sum_sq_sub_card_le_neg_le (requiring [Nonempty ι] for t > 0 \
    and writing D - U ≥ 2 √(D x) equivalently as ∑ i, Z i ω ^ 2 - Fintype.card ι ≤ \
    -(2 * √(Fintype.card ι) * √t)). The strict companions \
    measureReal_sum_mul_sq_sub_one_gt_le and measureReal_sum_mul_sq_sub_one_lt_neg_le cover \
    a = 0, M = 0, and Empty unconditionally. Derived extensions cover arbitrary signed weights \
    a i ≤ M with 0 ≤ M (measureReal_sum_mul_sq_sub_one_ge_le under a ≠ 0 ∨ 0 < M, and \
    mgf_sum_mul_sq_sub_one_le for 0 ≤ s, 2 * M * s < 1), lower-tail weighted MGF \
    (mgf_neg_sum_mul_sq_sub_one_le), exact single-coordinate MGFs (mgf_sq_sub_one for t < 1 / 2 \
    and mgf_neg_sq_sub_one for -(1 / 2) < t, using integrable_exp_mul_sq_sub_one), and \
    single-coordinate MGF bounds (mgf_sq_sub_one_le for 0 ≤ t < 1 / 2 and mgf_neg_sq_sub_one_le \
    for all 0 ≤ t). Nine-coordinate Measure.pi standard-Gaussian inline witnesses exercise both \
    unweighted bounds with exp (-1) < 1 alongside the a = 0, M = 0, t = 1, t = 0, and Empty \
    boundaries."
