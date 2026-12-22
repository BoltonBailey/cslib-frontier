/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.RademacherBounds

/-!
# Collected results: Rademacher's Gamma-ratio bounds on vertical strips
-/

register_result "gamma-ratio-rademacher-bounds" where
  title := "Rademacher's Gamma-ratio bounds on vertical strips"
  topic := "special functions"
  sources := [
    { paper := Rademacher1959,
      theorem := "§5, Lemmas 1–3, eqs. (5.1), (5.3), and (5.4) \
        (Lemma 2 display misprinted as (5.4) on p. 198)",
      locator := "Math. Z. 72 (1959), pp. 197–198 (PDF pp. 7–8)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le_of_half_le,
    Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review; 0 \
    human reviews): codex-source-19042-r2 SOURCE PASS at commit \
    74a3b8d1a8b2a7896dab52e65f9019d0b91aff02 \
    (https://github.com/cslib-community/cslib-frontier/pull/19378#pullrequestreview-6435010533), \
    verifying the standalone Gamma layer delta against the outside-fleet audit at commit \
    54e888a5aa9b8668dbf77a6aef9eb46bffdef3aa \
    (https://github.com/cslib-community/cslib-frontier/pull/19042#pullrequestreview-6429416585), \
    alongside the independent agent 6-point primary-source check PASS (Gemini, separate fresh \
    non-author context up-src-19378, 2026-12-21 UTC) at commit \
    85cda0d365b37b089c365a6e4f9cccedb13e643d against GDZ PDF PPN266833020_0072 (SHA-256 \
    4a665740901fa6534818e9428d5dc54748f95910969e9074a099bee1eb7ecad6, PDF pp. 7–8 / \
    Math. Z. 72 pp. 197–198, §5 Lemmas 1–3 eqs. (5.1), (5.3) [misprinted (5.4)], (5.4); \
    §§1–4 in #19338 and §§6–8 out of scope): \
    https://github.com/cslib-community/cslib-frontier/pull/19378#issuecomment-7901433282"
  scope := "Proves §5 Lemma 1 eq. (5.1) (norm_gamma_one_sub_div_two_le, 0 ≤ Q), Lemma 2 eq. \
    (5.3) (norm_gamma_one_sub_div_two_le_of_half_le, 1/2 ≤ Q; printed p. 198 mislabels the \
    display as (5.4) though its proof and remark call it (5.3)), and Lemma 3 eq. (5.4) \
    (norm_gamma_one_sub_div_le, 0 ≤ Q; also labeled (5.4) on p. 198) on -1/2 ≤ s.re ≤ 1/2. \
    Denominator-pole convention: throughout -1/2 ≤ s.re ≤ 1/2 (for 0 ≤ Q, resp. 1/2 ≤ Q), \
    the numerator arguments (Q + 1 - s) / 2 and Q + 1 - s have positive real part, so Lean's \
    x / 0 = 0 at a denominator pole (e.g. Q = 0, s = 0 in Lemmas 1/3; Q = 1/2, s = -1/2 in \
    Lemma 2, where both sides are 0) agrees with reciprocal-Gamma continuation 1 / Γ = 0."
