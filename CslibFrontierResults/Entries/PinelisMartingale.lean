/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness
import CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds
import CslibFrontier.Foundations.Probability.PinelisMartingale.Yurinskii

/-! # Pinelis (1994) 2-smooth martingale and Yurinskii tail inequalities -/

register_result "pinelis-two-smoothness" where
  title := "2-uniform smoothness, Hilbert and L^q instances, and Proposition 2.5 L^2 bound"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Proposition 2.1, Proposition 2.5, Theorem 3.2 proof step, and Wronskian \
        step for Theorem 3.5",
      locator := "Ann. Probab. 22(4) (1994): Section 2 pp. 1680–1683 (definition (2.1) and \
        Proposition 2.1 pp. 1680–1681, Proposition 2.5 pp. 1682–1683); Section 3 one-step \
        cosh bound (Theorem 3.2 proof step, pp. 1684–1685; arXiv:1208.2200v2, p. 9) and \
        Wronskian step used for Theorem 3.5, p. 1687 (arXiv:1208.2200v2, p. 12)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.isTwoSmooth_of_innerProductSpace,
    Cslib.ForMathlib.Probability.isTwoSmooth_lp,
    Cslib.ForMathlib.Probability.IsTwoSmooth.exists_hasFDerivAt_half_sq_norm,
    Cslib.ForMathlib.Probability.IsTwoSmooth.integral_norm_sq_le,
    Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le,
    Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le_cosh
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review) by \
    src-comm-19233-r2 at commit 69c465803d9cec6693b7e58639b4d199b24a6d11 \
    (https://github.com/cslib-community/cslib-frontier/pull/19233#issuecomment-7887286874) and \
    delta SOURCE PASS by src-comm-19233-d1 at commit 1a9fb08c6dc917c3b18f1c8c509ff3069db57fdf \
    (https://github.com/cslib-community/cslib-frontier/pull/19233#issuecomment-7898134684). \
    Edition arXiv:1208.2200v2 (44 pp., PDF SHA-256 \
    7fa2aea5a6e5172629a3a75106b50fce4d3f7230130e1e113037c3e1ddf29245) primary-source visually \
    checked (Section 2 pp. 3–7 and Section 3 pp. 8–12), alongside prior local inspection of \
    Pinelis1994 published journal scan (SHA-256 \
    37599d9c7dfe135319aac7f8af4d46e85241a80b2e43a8e34f4bddfb6e363ec9)."
  scope := "Defines (2, D)-uniform smoothness via (2.1) (IsTwoSmooth), proves Hilbert spaces \
    are (2, 1)-smooth and L^q spaces (2 ≤ q) are (2, √(q - 1))-smooth via PinelisTwoSmooth, \
    constructs the D²-Lipschitz Fréchet derivative of x ↦ ‖x‖² / 2, and proves finite-horizon \
    Proposition 2.5 (L² martingale bound), the Section 3 one-step conditional cosh bound \
    (Theorem 3.2 proof step), and a direct Wronskian proof of condExp_cosh_norm_add_le_cosh \
    used for Theorem 3.5 (not stated as a standalone lemma in Pinelis (1994))."

register_result "pinelis-martingale-bounds" where
  title := "2-smooth Banach-space martingale exponential, Bernstein, Bennett, and Hoeffding bounds"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Theorems 3.1 (Ψ = ‖·‖ case of Theorem 3.2 (3.1)–(3.2)), 3.3, 3.4, and 3.5",
      locator := "Ann. Probab. 22(4) (1994): Section 3 pp. 1684–1687 (Theorem 3.1 p. 1684, \
        the Ψ = ‖·‖ specialization of Theorem 3.2 (3.1)–(3.2) pp. 1684–1685; Theorem 3.3 \
        p. 1686; Theorem 3.4 (3.4)–(3.5) pp. 1686–1687; Theorem 3.5 p. 1687; \
        arXiv:1208.2200v2 pp. 8–12)" },
    { paper := Pinelis1999,
      theorem := "Correction to Theorem 3.3 Bernstein denominator",
      locator := "Ann. Probab. 27(4) (1999), p. 2119 (DOI/Journal-ref metadata only)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow,
    Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review) by \
    src-comm-19233-r2 at commit 69c465803d9cec6693b7e58639b4d199b24a6d11 \
    (https://github.com/cslib-community/cslib-frontier/pull/19233#issuecomment-7887286874) and \
    delta SOURCE PASS by src-comm-19233-d1 at commit 1a9fb08c6dc917c3b18f1c8c509ff3069db57fdf \
    (https://github.com/cslib-community/cslib-frontier/pull/19233#issuecomment-7898134684). \
    Edition arXiv:1208.2200v2 (44 pp., PDF SHA-256 \
    7fa2aea5a6e5172629a3a75106b50fce4d3f7230130e1e113037c3e1ddf29245) was primary-source \
    visually checked (Section 3 pp. 8–12; alongside prior local inspection of Pinelis1994 \
    published journal scan SHA-256 \
    37599d9c7dfe135319aac7f8af4d46e85241a80b2e43a8e34f4bddfb6e363ec9), while Pinelis1999 \
    (Ann. Probab. 27(4), p. 2119) is bibliographic DOI/Journal-ref metadata only (1-page journal \
    PDF not inspected), per policy/statements.md; the exact Bernstein denominator is verified \
    directly by minimizing the Section 3 variational bound."
  scope := "Finite-horizon maximal martingale tail inequalities (sup_{k ≤ n}, generalizing \
    infinite-horizon f^* by bounding each finite truncation) for (2, D)-smooth Banach spaces: \
    Theorem 3.1 (the Ψ = ‖·‖ specialization of Theorem 3.2 (3.1)–(3.2)), Theorem 3.3, \
    Theorem 3.4 (3.4)–(3.5), and Theorem 3.5. Theorem 3.3 uses summed conditional-moment \
    hypotheses and proves the exact variational Bernstein denominator \
    B² + Γ r + B √(B² + 2 Γ r) (equivalently (B + √(B² + 2 Γ r))² / 2), verified directly by \
    minimizing Pinelis (1994)'s Section 3 variational bound 2 exp{-λ r + B² λ² / (2 (1 - λ Γ))} \
    (arXiv:1208.2200v2, p. 11). Only DOI/Journal-ref metadata for [Pinelis1999] (p. 2119) was \
    inspected (not the 1-page journal PDF). A private 3-point martingale example in \
    MartingaleBounds.lean falsifies the printed 1994 denominator B² + B √(B² + 2 Γ r)."

register_result "pinelis-yurinskii-bounds" where
  title := "Non-maximal independent-sum Yurinskii exponential, Bernstein, Bennett, and Hoeffding \
    bounds"
  topic := "probability"
  sources := [
    { paper := Pinelis1994,
      theorem := "Yurinskii decomposition (Section 5, Lemma 5.2, x = 0) with Section 8 \
        (Theorems 8.5–8.7) one-step MGF method",
      locator := "Ann. Probab. 22(4) (1994): Section 5 pp. 1690–1691 and Section 8 Theorems \
        8.5–8.7 pp. 1703–1704 (with arXiv:1208.2200v2 Lemma 5.2 pp. 16–17 and Theorems 8.5–8.7 \
        pp. 34–36)" },
    { paper := Pinelis1999,
      theorem := "Correction to Theorem 8.6 Bernstein denominator",
      locator := "Ann. Probab. 27(4) (1999), p. 2119 (DOI/Journal-ref metadata only)" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.yurinskii_integral_exp_sub_mean_le,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_exp,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bernstein,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett,
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett_pow
  ]
  corollaries := [
    Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_hoeffding
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review) by \
    src-comm-19233-r2 at commit 69c465803d9cec6693b7e58639b4d199b24a6d11 \
    (https://github.com/cslib-community/cslib-frontier/pull/19233#issuecomment-7887286874) and \
    delta SOURCE PASS by src-comm-19233-d1 at commit 1a9fb08c6dc917c3b18f1c8c509ff3069db57fdf \
    (https://github.com/cslib-community/cslib-frontier/pull/19233#issuecomment-7898134684). \
    Edition arXiv:1208.2200v2 (44 pp., PDF SHA-256 \
    7fa2aea5a6e5172629a3a75106b50fce4d3f7230130e1e113037c3e1ddf29245) was primary-source \
    visually checked (Section 5 Lemma 5.2 pp. 16–17 and Section 8 Theorems 8.5–8.7 pp. 32–36; \
    alongside prior local inspection of Pinelis1994 published journal scan SHA-256 \
    37599d9c7dfe135319aac7f8af4d46e85241a80b2e43a8e34f4bddfb6e363ec9), while Pinelis1999 \
    (Ann. Probab. 27(4), p. 2119) is bibliographic DOI/Journal-ref metadata only (1-page journal \
    PDF not inspected), per policy/statements.md; the exact Bernstein denominator is verified \
    directly by minimizing the Section 3 variational bound."
  scope := "Two-sided non-maximal concentration inequalities for |‖∑_i X_i‖ - 𝔼‖∑_i X_i‖| of \
    independent vectors in an arbitrary separable Banach space (without smoothness assumptions), \
    corresponding to the x = 0 independent-sum special case combining Section 5 / \
    arXiv:1208.2200v2 Lemma 5.2 with the Section 8 (Theorems 8.5–8.7) one-step MGF method, \
    rather than general martingale Theorems 8.5–8.7. Bernstein uses summed moment bounds with \
    the exact variational denominator b² + Γ r + b √(b² + 2 Γ r) (equivalently \
    (b + √(b² + 2 Γ r))² / 2), verified directly by minimizing Pinelis (1994)'s Section 3 \
    variational bound 2 exp{-λ r + b² λ² / (2 (1 - λ Γ))} (arXiv:1208.2200v2, p. 11). Only \
    DOI/Journal-ref metadata for [Pinelis1999] (p. 2119) was inspected (not the 1-page journal \
    PDF). The Hoeffding bound yurinskii_measureReal_abs_sub_ge_le_hoeffding is included under \
    corollaries as a McDiarmid/Hoeffding consequence outside Section 8."
