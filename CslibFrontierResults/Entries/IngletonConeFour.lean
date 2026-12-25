/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.IngletonConeFour

/-! # Collected results: Four-variable Ingleton characterization and strict entropic hierarchy -/

open Cslib.Probability.PMF in
register_result "ingleton-cone-four-eq-subspace-rank" where
  title := "Constructive four-variable Ingleton characterization SubspaceRankCone 4 = \
    IngletonCone 4"
  topic := "probability"
  sources := [
    { paper := Kinser2011,
      theorem := "Section 1.2 (complete description of the four-subspace realizable cone R₄ by \
        the basic polymatroid inequalities and all permutations of Ingleton's inequality, citing \
        Hammer–Romashchenko–Shen–Vereshchagin 2000, Theorem 5)",
      locator := "arXiv:0905.1519v3 (SHA-256 ccad4442), §1.2 p. 2" }
  ]
  theorems := [
    mem_subspaceRankCone_four_iff,
    subspaceRankCone_four_eq_ingletonCone
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against Kinser2011 (https://arxiv.org/pdf/0905.1519v3.pdf, 11 pp., \
    SHA-256 ccad4442, §1.2 p. 2, citing Hammer–Romashchenko–Shen–Vereshchagin 2000 Theorem 5). \
    Checked mem_subspaceRankCone_four_iff, subspaceRankCone_four_eq_ingletonCone, and opened \
    SubspaceRankCone, IngletonCone, and ingletonExpr; paywalled \
    HammerRomashchenkoShenVereshchagin2000 (JCSS) was not inspected and is retained as \
    historical credit in scope."
  scope := "Four-variable finite-field subspace-rank cone SubspaceRankCone 4 (L₄) and Ingleton \
    cone IngletonCone 4 over Cslib.Probability.PMF. Proves constructively via Möbius-inversion \
    I-measure coordinates, explicit F₂/F₃ realizations of the 6 canonical non-rank-1 extreme-ray \
    orbits of IngletonCone 4 (20 rays under S₄, plus 15 rank-1 rays = 35 total), and cone-sum \
    membership for the 2 composite Stage2Valid subcone generator orbits (4 stars and 1 quad-5 \
    ray; only SubspaceRankCone 4 membership, not extremality, is proved in Lean) that a \
    four-variable vector lies in SubspaceRankCone 4 if and only if it is a Shannon polymatroid \
    satisfying all six singleton Ingleton inequalities, yielding SubspaceRankCone 4 = \
    IngletonCone 4 (contrasting with strict containment SubspaceRankCone n ⊂ IngletonCone n for \
    all n ≥ 5 in KinserSubspaceInequality.lean). The paywalled \
    HammerRomashchenkoShenVereshchagin2000 JCSS PDF was not inspected locally; the four-variable \
    characterization statement was consulted via Kinser2011 (§1.2, p. 2)."

open Cslib.Probability.PMF in
register_result "entropic-cone-strict-hierarchy" where
  title := "Strict entropic cone hierarchy for n ≥ 4"
  topic := "probability"
  sources := [
    { paper := ZhangYeung1998,
      theorem := "Section I Proposition 2 & eq. (11) (Γ̄*_n ⊆ Γ_n) and Section II Theorem 4 \
        eq. (26) (Γ̄*_n ≠ Γ_n for n ≥ 4)",
      locator := "IEEE Trans. Inform. Theory 44(4):1440–1452 (1998), Cornell PDF ZYnonShannon.pdf \
        (SHA-256 4f61aae8), §I p. 1441 (PDF p. 2) and §II Thm. 4 eq. (26) p. 1443 (PDF p. 4)" },
    { paper := ChanYeung2002,
      theorem := "Section II (non-closure Γ*_n ≠ Γ̄*_n for n ≥ 3, citing Zhang–Yeung 1997) and \
        Section III Theorem 3.1 (group-characterizable vectors lie in Γ*_n)",
      locator := "IEEE Trans. Inform. Theory 48(7):1992–1995 (2002), MIT 6.454 PDF chan_yeung.pdf \
        (SHA-256 948f6714), §II p. 1992 (PDF p. 1) and §III Thm. 3.1 p. 1993 (PDF p. 2)" },
    { paper := MaoHassibi2009,
      theorem := "Section I-A (group-characterizable vectors), Section I-B eq. (3) (finite-group \
        Ingleton inequality), and Section IV (S₅ four-subgroup Ingleton violation separating \
        L_n^lin ⊂ Υ_n and L_n ⊂ Γ̄*_n)",
      locator := "arXiv:0910.1335v1 (SHA-256 34ed62d6), §I-A pp. 2–3, §I-B eq. (3) p. 4, and \
        §IV p. 8" },
    { paper := Kinser2011,
      theorem := "Section 1.2 eq. (1) (Ingleton inequality on subspace-rank cones and four-\
        variable Ingleton characterization Ingleton_4 = L_4)",
      locator := "arXiv:0905.1519v3 (SHA-256 ccad4442), §1.2 p. 2" }
  ]
  theorems := [
    entropic_cone_strict_hierarchy
  ]
  corollaries := [
    ingletonCone_four_subset_almostEntropic,
    almostEntropicCone_subset_polymatroids,
    almostEntropicCone_ssubset_polymatroids
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-wave2b on 2026-12-11 at \
    commit 8af21ca6d5a (not human review). Checked entropic_cone_strict_hierarchy and all 3 \
    corollaries in IngletonConeFour.lean against ZhangYeung1998 \
    (https://www.cs.cornell.edu/courses/cs783/2007fa/papers/ZYnonShannon.pdf, 13 pp., SHA-256 \
    4f61aae8, §I Prop. 2 p. 1441 & §II Thm. 4 eq. (26) p. 1443), ChanYeung2002 \
    (https://www.mit.edu/~6.454/www_fall_2002/dslun/chan_yeung.pdf, 4 pp., SHA-256 948f6714, \
    §II p. 1992 citing Zhang–Yeung 1997 for non-closure & §III Thm. 3.1 p. 1993), MaoHassibi2009 \
    (https://arxiv.org/pdf/0910.1335v1.pdf, 17 pp., SHA-256 34ed62d6, §I-A pp. 2–3, §I-B p. 4, \
    §IV p. 8), and Kinser2011 (https://arxiv.org/pdf/0905.1519v3.pdf, 11 pp., SHA-256 ccad4442, \
    §1.2 p. 2). Paywalled ZhangYeung1997 was not inspected and is credited in scope."
  scope := "Combines the cone inclusions and strict separations across SubspaceRankEntropy, \
    EntropicConeNonClosure, NonShannon, and IngletonConeFour into entropic_cone_strict_hierarchy \
    for all n ≥ 4 (LinearEntropicRegion n ⊂ GroupCharacterizableRegion n ⊆ EntropicRegion n ⊂ \
    AlmostEntropicCone n ⊂ {h | IsPolymatroid h} and SubspaceRankCone n ⊂ AlmostEntropicCone n), \
    together with the n = 4 inclusion IngletonCone 4 ⊆ AlmostEntropicCone 4 and the n ≥ 4 \
    polymatroid strict-inclusion corollaries, all over finite-alphabet PMF distributions. \
    Historical credit (paywalled, uninspected): Zhang–Yeung (1997, IEEE TIT 43(6):1982–1986) \
    proved Γ*_n ⊂ closure(Γ*_n) for n ≥ 3 (stated in ChanYeung2002 §II p. 1992; the standalone \
    entropic-region-non-closure entry remains at .recorded)."
