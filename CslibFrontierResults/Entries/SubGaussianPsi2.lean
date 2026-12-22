/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.SubGaussianPsi2

/-!
# Collected results: Scalar and vector $\psi_2$ sub-Gaussian equivalences and inequalities
-/

register_result "subgaussian-psi2-bounds" where
  title := "Scalar and vector ψ₂ sub-Gaussian equivalences and concentration"
  topic := "probability"
  sources := [
    { paper := Vershynin2012,
      theorem := "Lemma 5.5 ((1)↔(3) and (3)↔(4) with zero mean in (3)⇒(4)), centered-square \
        (ψ₂²) special cases of Lemma 5.15 and Corollary 5.17, Example 5.21(3), and Lemma 5.24",
      locator := "arXiv:1011.3027v7, Sections 5.2.3–5.2.5, pp. 9–17 (Lemma 5.5 & Def. 5.7 pp. \
        9–11; Lemma 5.15 & Cor. 5.17 pp. 14–15; Def. 5.19 & Ex. 5.21(3) pp. 15–16; Def. 5.22 & \
        Lemma 5.24 p. 17)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.HasSubgaussianPsi2.mgf_sq_sub_integral_le,
    Cslib.ForMathlib.Probability.measureReal_abs_sum_sq_sub_integral_ge_le,
    Cslib.ForMathlib.Probability.isIsotropicVec_of_iIndepFun_coords,
    Cslib.ForMathlib.Probability.hasSubgaussianVecPsi2_of_iIndepFun_coords
  ]
  corollaries := [
    Cslib.ForMathlib.Probability.HasSubgaussianPsi2.tail_le,
    Cslib.ForMathlib.Probability.hasSubgaussianPsi2_of_tail,
    Cslib.ForMathlib.Probability.HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero,
    Cslib.ForMathlib.Probability.hasSubgaussianPsi2_of_hasSubgaussianMGF
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source checks (agent review, not human \
    review; 0 human reviews): codex-source-19211-r3 SOURCE PASS at commit \
    3bc8ce84b6a6fc56b9035e0c40c74a5719921498 on 2026-12-20 \
    (https://github.com/cslib-community/cslib-frontier/pull/19211#pullrequestreview-6430049164), \
    carrying forward the Vershynin arXiv:1011.3027v7 (pp. 9–11, 14–17; SHA-256 \
    4e8c5b3684f9d0ae41f749ec773166624ed1c847e8c1a74d6959f423e584d8ca) primary-source check from \
    codex-source-19211-r2 at commit 12408d0fcf674b9b22392c61e02c73a5b9bb428a \
    (https://github.com/cslib-community/cslib-frontier/pull/19211#pullrequestreview-6429671223), \
    together with codex-source-19211-r4 SOURCE PASS on 2026-12-21 at commits \
    cc76173459bdd1cb8d3ad8f2db48995be08d6dda and 6aa1ef52a09057a5d7f9a783a243a1b56fd10138 \
    (https://github.com/cslib-community/cslib-frontier/pull/19211#pullrequestreview-6449765119), \
    which audited the iIndepFun probability-instance derivation in \
    measureReal_abs_sum_sq_sub_integral_ge_le / hasSubgaussianVecPsi2_of_iIndepFun_coords and the \
    finite-measure generalization in HasSubgaussianPsi2.tail_le (deriving IsFiniteMeasure μ from \
    integrable_exp_sq while specializing to the source's probability setting). All 8 registered \
    statements and opened definitions match the audited 6aa1ef52a09057a5d7f9a783a243a1b56fd10138 \
    revision verbatim (subsequent PR #20253 changes only modify internal proofs of \
    lintegral_ofReal_exp_Ioi_le and isIsotropicVec_of_iIndepFun_coords to reuse Mathlib)."
  scope := "Formalizes Vershynin's scalar ψ₂ sub-Gaussian equivalences (Lemma 5.5: (1) ↔ (3) \
    via HasSubgaussianPsi2.tail_le and hasSubgaussianPsi2_of_tail, unconditional (4) ⇒ (3) via \
    hasSubgaussianPsi2_of_hasSubgaussianMGF for 8 * c ≤ K ^ 2 per Remark 5.6(2), and zero-mean \
    (3) ⇒ (4) via HasSubgaussianPsi2.hasSubgaussianMGF_of_integral_eq_zero with variance proxy \
    12 * K ^ 2; moment-growth item (2) equivalence open), centered-square (ψ₂²) special cases \
    of Lemma 5.15 (HasSubgaussianPsi2.mgf_sq_sub_integral_le for |θ| ≤ 1 / (2 * K ^ 2)) and \
    Corollary 5.17 (measureReal_abs_sum_sq_sub_integral_ge_le; general centered ψ₁ \
    sub-exponential variables open), and second-moment isotropy and sub-Gaussianity of \
    independent-coordinate vectors (Defs 5.19/5.22, Example 5.21(3) via \
    isIsotropicVec_of_iIndepFun_coords, and Lemma 5.24 via \
    hasSubgaussianVecPsi2_of_iIndepFun_coords at scale 10 * K). Normalization: HasSubgaussianPsi2 \
    encodes Lemma 5.5(3) 𝔼[exp ((X / K) ^ 2)] ≤ e rather than Definition 5.7's moment-growth \
    norm ‖X‖_{ψ₂} (equivalent up to absolute constants); explicit constants 12 * K ^ 2, \
    5 * K ^ 4, 20 * K ^ 4, 4 * K ^ 2, and 10 * K are wrt this K-scale. HasSubgaussianPsi2.tail_le \
    generalizes to any measure satisfying Integrable (exp ((X / K) ^ 2)) by deriving \
    IsFiniteMeasure μ internally, while measureReal_abs_sum_sq_sub_integral_ge_le, \
    isIsotropicVec_of_iIndepFun_coords (also deriving first-moment integrability from hmeas and \
    hint2), and hasSubgaussianVecPsi2_of_iIndepFun_coords derive IsProbabilityMeasure μ from \
    iIndepFun."
