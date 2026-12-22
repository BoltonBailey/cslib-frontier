/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.Renyi
import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated

/-!
# Collected results: sharp RDP-to-DP conversion and zero-concentrated differential privacy
-/

register_result "cks20-rdp-to-dp-sharp" where
  title := "Sharp conversion from Rényi differential privacy to approximate differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2.3, Proposition 12 (eqs. (12)–(13))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, Section 2.3, pp. 13–14" }
  ]
  theorems := [
    Cslib.Privacy.RenyiDifferentiallyPrivate.differentiallyPrivate_sharp,
    Cslib.Privacy.RenyiDifferentiallyPrivate.differentiallyPrivate_sharp_eps
  ]
  corollaries := [
    Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le_sharp,
    Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le_sharp_eps
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-18178 at commit 36ee22effbaec95130a8c46f58583b07b489319b on PR #18178 \
    (audited PR commit 6e38cebedf1e, delta confirmed at PR head 06caeeb1bfbb; \
    https://github.com/cslib-community/cslib-frontier/pull/18178#issuecomment-7965848844; \
    not human review): SOURCE PASS against CanonneKamathSteinke2020 arXiv:2004.00010v5 \
    (SHA-256 c399f914) and arXiv:2004.00010v6 (SHA-256 cee36ece), Section 2.3 Proposition 12 \
    eqs. (12)-(13) (pp. 13-14); NeurIPS 2020 proceedings copy not checked."
  scope := "Discrete randomized mechanisms M : D → PMF R over arbitrary (D, Adj) using exact \
    PMF output laws and all-event hockey-stick divergence. Eq. (12) (differentiallyPrivate_sharp) \
    holds for all 1 < α, 0 ≤ ε, and arbitrary target ε' : ℝ (generalizing ε' ≥ 0); its rearranged \
    ε-form eq. (13) (differentiallyPrivate_sharp_eps) holds for all 1 < α, 0 ≤ ε, and 0 < δ. The \
    secondary exp (-1) upper bound of eq. (12) is proved at the zCDP infimum level in \
    zcdpDelta_le_exp_sub_one (Corollary 13, eq. (15))."

register_result "bun-steinke-cks20-zcdp" where
  title := "Zero-concentrated differential privacy: closure, pure-DP embedding, and approximate-DP \
    conversions"
  topic := "differential privacy"
  sources := [
    { paper := BunSteinke2016,
      theorem := "Definition 1.1, Propositions 1.3–1.4, Lemmas 1.7–1.8, 2.3, 3.5, and \
        Proposition 3.3",
      locator := "arXiv:1605.02065v1, §§1.1–1.2.3, 2.1, 3.1–3.2, pp. 4, 6–7, 12, 14–15" },
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2, Definition 3 and Section 2.3, Corollary 13 (eqs. (15)–(16))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §§2, 2.3, pp. 6, 14" }
  ]
  theorems := [
    Cslib.Privacy.ZeroConcentratedDP.bind,
    Cslib.Privacy.ZeroConcentratedDP.map,
    Cslib.Privacy.ZeroConcentratedDP.bind_pair,
    Cslib.Privacy.ZeroConcentratedDP.prod,
    Cslib.Privacy.ZeroConcentratedDP.adaptiveComposition,
    Cslib.Privacy.DifferentiallyPrivate.zeroConcentratedDP_of_pure,
    Cslib.Privacy.ZeroConcentratedDP.differentiallyPrivate,
    Cslib.Privacy.ZeroConcentratedDP.differentiallyPrivate_of_zcdpBudgetOfApproxDP,
    Cslib.Privacy.ZeroConcentratedDP.differentiallyPrivate_sharp
  ]
  corollaries := [
    Cslib.Privacy.zcdpDelta_le_exp_sub_one,
    Cslib.Privacy.zcdpDelta_le_exp_sq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check by \
    tholop-source-18178 at commit 36ee22effbaec95130a8c46f58583b07b489319b on PR #18178 \
    (audited PR commit 6e38cebedf1e, delta confirmed at PR head 06caeeb1bfbb; \
    https://github.com/cslib-community/cslib-frontier/pull/18178#issuecomment-7965848844; \
    not human review): SOURCE PASS against BunSteinke2016 arXiv:1605.02065v1 (SHA-256 \
    dce7b0a7: Def. 1.1, Props. 1.3-1.4, Lemmas 1.7-1.8, 2.3, 3.5, Prop. 3.3, pp. 4, 6-7, 12, \
    14-15) and CanonneKamathSteinke2020 arXiv:2004.00010v5/v6 (SHA-256 c399f914/cee36ece: \
    Def. 3, Cor. 13 eqs. (15)-(16), pp. 6, 14); paywalled LNCS 9985 / NeurIPS proceedings \
    copies not checked."
  scope := "1-parameter ρ-zCDP (i.e. (0, ρ)-zCDP with 0 ≤ ρ) for discrete mechanisms M : D → PMF R \
    over arbitrary (D, Adj), quantifying over finite orders 1 < α (no α → 1 KL limit or α = ∞ \
    max-divergence endpoint in ZeroConcentratedDP). Adaptive composition and post-processing cover \
    exact PMF bind/map/adaptiveComposition; pure-DP to (ε² / 2)-zCDP requires symmetric Adj and \
    derives 0 ≤ ε on adjacent pairs; loose Bun–Steinke conversion (differentiallyPrivate) and \
    inverse calibration (differentiallyPrivate_of_zcdpBudgetOfApproxDP) cover all 0 < δ (matching \
    Bun–Steinke, with 1 ≤ δ holding trivially since 1 ≤ ofReal δ; zcdpBudgetOfApproxDP_pos and \
    zcdpBudgetOfApproxDP_add_two_sqrt require 0 < δ ≤ 1); sharp CKS20 Corollary 13 uses ℝ≥0∞ \
    infimum zcdpDelta over 1 < α for arbitrary ε : ℝ (sufficient, not claimed optimal), with \
    zcdpDelta_le_exp_sq matching eq. (16) on 0 < ρ ≤ ε."
