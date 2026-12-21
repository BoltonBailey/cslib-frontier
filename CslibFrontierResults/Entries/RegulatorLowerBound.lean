/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound.ArakelovDiscriminant
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound.DobrowolskiVoutier

/-! # Collected results: Number-field regulator lower bounds in terms of the discriminant -/

open Cslib.ForMathlib.NumberTheory in
register_result "number-field-regulator-lower-bound" where
  title := "Number-field regulator lower bounds in terms of the discriminant"
  topic := "number theory"
  sources := [
    { paper := AkhtariVaaler2022,
      theorem := "Theorem 1.1 (eq. (1.6)), eq. (1.2), eqs. (1.3)–(1.4), real quadratic bound, \
        and non-CM subfield unit-rank gap",
      locator := "arXiv:2112.15268v2, Section 1, pp. 1–2; §3 p. 5; §4 Prop. 4.1 (4.12) p. 8; \
        §5 Lemma 5.1 (5.1) p. 10, Lemma 5.2 (5.7) p. 11, Lemma 5.3 (5.12)–(5.13) p. 12, \
        (5.17) p. 13; §6 (6.1) p. 13, (6.5) p. 14, (6.12) and (6.14) pp. 15–16" }
  ]
  theorems := [
    RegulatorLowerBound.akhtariVaaler_regulator_lower_bound,
    RegulatorLowerBound.silverman_regulator_lower_bound,
    RegulatorLowerBound.quadratic_totallyReal_regulator_ge,
    RegulatorLowerBound.rank_lt_of_not_isCMField
  ]
  corollaries := [
    RegulatorLowerBound.maxSubfieldUnitRank_lt_rank,
    RegulatorLowerBound.maxSubfieldUnitRank_eq_of_isCMField,
    RegulatorLowerBound.exists_units_prod_finrank_mul_absLogHeight₁_le,
    RegulatorLowerBound.absLogHeight₁_ge_discr_div,
    RegulatorLowerBound.log_abs_discr_tower_le,
    RegulatorLowerBound.absLogHeight₁_ge_voutier
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent 6-point primary-source check (agent review, not \
    human review): SOURCE PASS by codex-edemaine-source-19247-delta on 2026-12-21 UTC at commit \
    923a530a787bdd2eb59915a7cb45c6b6915ef8bd \
    (https://github.com/cslib-community/cslib-frontier/pull/19247#pullrequestreview-6448872483), \
    building on the prior outside-fleet check by src-comm-19247 at \
    31ffe7207370ecf456f6a1c4523008704fc17c68 \
    (https://github.com/cslib-community/cslib-frontier/pull/19247#issuecomment-7885579083) and \
    independent agent check by up-src-19247 on 2026-12-21 UTC at commit \
    215f9850e60b8a4ce74b7e3656e3606eecc8cf86 \
    (https://github.com/cslib-community/cslib-frontier/pull/19247#issuecomment-7925267475), \
    against the 20-page arXiv preprint AkhtariVaaler2022 (arXiv:2112.15268v2, \
    https://arxiv.org/pdf/2112.15268v2, SHA-256 \
    e5addf0df09a18e1710f166be04811aa4254f6d912f13ed0511626228f1a12b6, no appendix: §1 pp. 1–2 \
    for eq. (1.2), Silverman eqs. (1.3)–(1.4) p. 1 & CM remark p. 2, Theorem 1.1 eq. (1.6), and \
    real quadratic bound; CM unit-rank gap §1 p. 2, §3 p. 5, §6 pp. 13–14; §4 Prop. 4.1 (4.12) \
    p. 8; §5 Lemma 5.1 (5.1) p. 10, Lemma 5.2 (5.7) p. 11, Lemma 5.3 (5.12)–(5.13) p. 12, \
    (5.17) p. 13; §6 (6.1) p. 13, (6.5) p. 14, (6.12) and (6.14) pp. 15–16). Silverman 1984 \
    journal PDF and Akhtari–Vaaler Theorem 1.2 remain out of scope; all 10 registered statements \
    are unchanged across subsequent proof-reuse cleanups."
  scope := "Formalizes unconditionally: (1) Akhtari–Vaaler Theorem 1.1 (eq. (1.6)) for all \
    non-CM number fields K of degree d ≥ 3 with γ_d |discr K| > 1 (γ_d = d^(-d)), bounding \
    Reg(K) from below by ((2r)!/(r!)^3) (log log d / (2 log d))^(3 ρ(K)) \
    (log(γ_d |discr K|) / (4d))^(r - ρ(K)), where r = Units.rank K and \
    ρ(K) = maxSubfieldUnitRank K = max { Units.rank k' : k' ⊊ K } (eq. (1.2)); \
    (2) Silverman's inequality (eqs. (1.3)–(1.4)) strictly: \
    2^(-4 d^2) (log(γ_d |discr K|))^(r - ρ(K)) < Reg(K) with \
    γ_d = d^(-d^log₂(8d)) for all number fields of degree d ≥ 2 (CM and non-CM) with \
    γ_d |discr K| > 1; (3) the totally real quadratic bound (1/2) log(|discr K| / 4) ≤ Reg(K); \
    and (4) rank_lt_of_not_isCMField showing every strict subfield of a non-CM number field \
    has strictly smaller unit rank. Supporting modules formalize Voutier's algebraic-number \
    height lower bound absLogHeight₁_ge_voutier ((1/4)(log log d / log d)^3 ≤ d h(α) via \
    Cantor–Straus/Dobrowolski–Voutier interpolation and Chebyshev ψ bounds from \
    RosserSchoenfeld), the Arakelov height-discriminant tower bounds, and Minkowski's second \
    theorem on the Dirichlet log-space height seminorm unit ball of volume (2r)! / (r!)^3. \
    Akhtari–Vaaler Theorem 1.2 (eq. (1.8), which invokes Friedman's numerical regulator bound) \
    and direct inspection of the 1984 Silverman journal PDF are out of scope."
