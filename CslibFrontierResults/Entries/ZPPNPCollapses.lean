/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.CeqP.QuantumCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
import CslibFrontier.Computability.Complexity.Classes.Promise.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP

/-!
# `ZPP^NP`, `S₂P`, promise self-reduction, and `C=P` / `PP` collapse results
-/

register_result "zachos-heller-bpp-subset-zpp-np" where
  title := "BPP is contained in ZPP^NP (via RP^SAT ∩ coRP^SAT ⊆ Σ₂ ∩ Π₂)"
  topic := "randomized complexity"
  sources := [
    { paper := ZachosHeller1986, theorem := unverified, locator := unverified },
    { paper := Lautemann1983, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.BPP_subset_RPWithOracle_image_SAT,
    Cslib.Complexity.BPP_subset_coRPWithOracle_image_SAT,
    Cslib.Complexity.BPP_subset_ZPPWithOracle_image_SAT,
    Cslib.Complexity.ZPPWithOracle_subset_SigmaP_two_inter_PiP_two
  ]
  review := .recorded
  scope := "For every instance encoding enc, BPP enc ⊆ RPWithOracle (encCNF '' SAT) enc and \
    coRPWithOracle (encCNF '' SAT) enc, hence BPP enc ⊆ ZPPWithOracle (encCNF '' SAT) enc ⊆ \
    SigmaP 2 enc ∩ PiP 2 enc in the seeded multi-tape oracle Turing machine model."

register_result "zpp-oracle-lowness" where
  title := "Oracle lowness of ZPP for RP, coRP, and ZPP, and closure of ZPP under P-Turing \
    reductions (P^ZPP ⊆ ZPP)"
  topic := "randomized complexity"
  sources := [
    { paper := Gill1977, theorem := unverified, locator := unverified },
    { paper := Zachos1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.RPWithOracle_eq_RP_of_mem_ZPP,
    Cslib.Complexity.coRPWithOracle_eq_coRP_of_mem_ZPP,
    Cslib.Complexity.ZPPWithOracle_eq_ZPP_of_mem_ZPP,
    Cslib.Complexity.PWithOracle_subset_ZPP_of_mem_ZPP,
    Cslib.Complexity.RPWithOracle_eq_RP_iff,
    Cslib.Complexity.ZPPWithOracle_eq_ZPP_iff,
    Cslib.Complexity.PWithOracle_subset_ZPP_iff
  ]
  review := .recorded
  scope := "For every bit-string oracle O ∈ ZPP encBits and every instance encoding enc, \
    RPWithOracle O enc = RP enc, coRPWithOracle O enc = coRP enc, ZPPWithOracle O enc = ZPP enc, \
    and PWithOracle O enc ⊆ ZPP enc (closure of ZPP under polynomial-time Turing reductions, not \
    lowness for P), with exact iff characterizations of O ∈ ZPP via RP^O = RP, ZPP^O = ZPP, and \
    P^O ⊆ ZPP on encBits."

register_result "sat-corp-self-reduction-collapse" where
  title := "SAT ∈ coRP (and promise-coRP reductions) collapse NP and coNP to ZPP"
  topic := "randomized complexity"
  sources := [
    { paper := Ko1982, theorem := unverified, locator := unverified },
    { paper := AroraBarak07,
      theorem := "Section 2.5 Theorem 2.19 (SAT downward self-reducibility), Section 7.3 \
        Definitions 7.6–7.7 & Theorem 7.8 (RP, coRP, ZPP = RP ∩ coRP), and Section 7.4 \
        Theorem 7.12 (RP error reduction; ingredients only, does not state SAT ∈ coRP ⇒ NP = ZPP)",
      locator := "Web draft 2007-01-08 book.pdf (SHA-256 da088178), §2.5 printed p. 55–56 (PDF \
        pp. 71–72), §7.3 printed pp. 120–121 (PDF pp. 136–137), and §7.4 printed p. 122 (PDF \
        p. 138)" }
  ]
  theorems := [
    Cslib.Complexity.SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle,
    Cslib.Complexity.SAT_mem_ZPP_of_mem_coRP,
    Cslib.Complexity.NP_eq_ZPP_of_SAT_mem_coRP,
    Cslib.Complexity.coNP_eq_ZPP_of_SAT_mem_coRP,
    Cslib.Complexity.PromiseProblem.NP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP,
    Cslib.Complexity.PromiseProblem.coNP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP
  ]
  review := .recorded
  scope := "Uniform zero-error downward self-reduction of SAT under a one-sided promise oracle \
    (SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle) and its unrelativized collapse \
    consequences: SAT ∈ coRP encCNF (or a randomized one-sided reduction from SAT to a \
    PromiseCoRP problem) yields NP enc = ZPP enc and coNP enc = ZPP enc for every encoding enc \
    (textbook print reference: AroraBarak09). Kept at .recorded because AroraBarak07 (book.pdf) \
    only supplies the SAT downward self-reducibility and RP/coRP/ZPP ingredients without \
    stating SAT ∈ coRP ⇒ NP = ZPP, while paywalled Ko1982 (IPL 14(1):39–43) was not inspected."

register_result "cai-s2p-subset-zpp-np" where
  title := "Cai's theorem: S₂P is contained in ZPP^NP"
  topic := "structural complexity"
  sources := [
    { paper := Cai2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.S2P_subset_ZPPNP,
    Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SAT,
    Cslib.Complexity.MA_subset_ZPPNP,
    Cslib.Complexity.BPP_subset_ZPPNP,
    Cslib.Complexity.ZPPNP_subset_SigmaP_two_inter_PiP_two
  ]
  review := .recorded
  scope := "For every instance encoding enc, S2P enc ⊆ ZPPNP enc = ZPPWithOracle (encCNF '' SAT) \
    enc ⊆ SigmaP 2 enc ∩ PiP 2 enc, proved via pairwise-independent hashing, prefix witness \
    extraction, and Cai's halving-round zero-error NP-oracle algorithm."

register_result "cai-zpp-np-fixed-poly-circuit-lower-bound" where
  title := "ZPP^NP has languages outside every fixed polynomial circuit size bound"
  topic := "circuit complexity"
  sources := [
    { paper := KoeblerWatanabe1998,
      theorem := "Section 5 Corollary 5.3 (fixed-polynomial circuit lower bound in ZPP^NP)",
      locator := "author manuscript siam-collapse.ps (HU Berlin collapse.ps.gz), §5 p. 13" }
  ]
  theorems := [
    Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    exists_mem_ZPPNP_notMem_SIZE in S2P/ZPPNP.lean against open-access KoeblerWatanabe1998 \
    author manuscript (\
    https://www.informatik.hu-berlin.de/forschung/gebiete/algorithmenII/Publikationen/Papers/collapse.ps.gz, \
    SHA-256 00bae91b16239143, §5 Cor. 5.3 p. 13), which first proved ZPP^NP ⊄ SIZE(s(n)). \
    The Lean proof routes through Cai's S₂P ⊆ ZPP^NP (Cai2007 JCSS/ECCC TR01-030 not inspected \
    in this pass, omitted from sources); agent review is not human review."
  scope := "Unconditional fixed-polynomial Boolean circuit lower bound (Köbler–Watanabe 1998 \
    Corollary 5.3): for every degree k, there exists a language L ∈ ZPPNP encBits not contained \
    in SIZE (fun n => c * (n + 1) ^ k) for any constant c, proved here via Cai's S2P_subset_ZPPNP \
    and the S₂P fixed-polynomial circuit lower bound."

register_result "ceqp-pp-nonuniform-quantum-collapses" where
  title := "Non-uniform collapses of C=P, PP, NQP, P^PP, QMA, and PH"
  topic := "counting complexity"
  sources := [
    { paper := KoeblerWatanabe1998,
      theorem := "Section 4 Corollary 4.1 (P/poly specialization: NP ⊆ P/poly ⇒ PH = ZPP^NP) \
        and Theorem 4.8 (PP case: PP ⊆ P/poly ⇒ PP ⊆ MA)",
      locator := "author manuscript siam-collapse.ps (HU Berlin collapse.ps.gz), §4 pp. 11–12" }
  ]
  theorems := [
    Cslib.Complexity.CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.NQP_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.PWithPPOracle_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.PP_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PH_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PWithPPOracle_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.QMA_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PH_eq_ZPPNP_of_NP_subset_PPoly,
    Cslib.Complexity.SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (NQP, CeqP, PP, MA, QMA, ZPPNP), all 10 registered theorems including \
    SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn in CeqP/QuantumCollapse.lean against \
    open-access KoeblerWatanabe1998 author manuscript (\
    https://www.informatik.hu-berlin.de/forschung/gebiete/algorithmenII/Publikationen/Papers/collapse.ps.gz, \
    SHA-256 00bae91b16239143, §4 Cor. 4.1 p. 11 & Thm. 4.8 p. 12). Imported NQP = coC=P \
    characterization (FennerGreenHomerPruim1999 arXiv:quant-ph/9812056v1, \
    https://arxiv.org/pdf/quant-ph/9812056v1.pdf, SHA-256 c55a2175f053a16a, §1 Thm. 1.1 p. 2, \
    proof §3 pp. 8–11) lives in BQP/Nondeterministic.lean; paywalled/unreachable \
    Vinodchandran2005 (ECCC TR04-056) and Cai2007 (ECCC TR01-030) are omitted from sources; \
    agent review is not human review."
  scope := "Five-way non-uniform equivalence (C=P, coC=P, NQP, P^PP ⊆ P/poly, and \
    SharpSATExact ∈ P/poly ↔ PP ⊆ P/poly, using imported NQP = coC=P from \
    FennerGreenHomerPruim1999), collapses \
    PP = PH = P^PP = QMA = MA under PP ⊆ P/poly for arbitrary encodings (extending \
    KoeblerWatanabe1998 §4 Thm. 4.8's PP ⊆ MA via MA ⊆ PP), and the P/poly specialization \
    NP ⊆ P/poly → PH = ZPP^NP of KoeblerWatanabe1998 §4 Cor. 4.1 (proved via Cai's S₂P ⊆ ZPP^NP; \
    the Counting Hierarchy collapse Cor. 4.6 is not formalized here)."
