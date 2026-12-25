/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.BooleanHierarchy.Kadin
import CslibFrontier.Computability.Complexity.Classes.Sparse.Kadin
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer

/-!
# Collected results: Kadin's sparse-oracle collapse and Boolean-hierarchy sparse oracle
-/

open Cslib.Complexity in
register_result "kadin-sparse-conp-nps-collapse" where
  title := "Kadin's theorem: sparse S ∈ NP with coNP ⊆ NP^S collapses PH to P^{NP[O(log n)]}"
  topic := "structural complexity"
  sources := [
    { paper := Kadin1988Thesis,
      theorem := "Theorem 5.12",
      locator := "Cornell CS TR88-900 (Mar 1988), §5.4, printed pp. 56–57" }
  ]
  theorems := [
    PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle,
    PH_eq_PNPLog_of_sparse_of_coNP_subset_NPWithOracle
  ]
  corollaries := [
    NPWithOracle_subset_PNPLog_of_sparse,
    SigmaP_two_subset_NPWithOracle_of_coNP_subset,
    UNSAT_mem_NPWithOracle_iff_forall_coNP_subset,
    coNP_encBits_subset_NPWithOracle_iff_UNSAT,
    SigmaP_two_subset_PNPLog_of_sparse,
    PH_subset_PNPLog_of_sparse,
    PH_eq_PNPLog_of_sparse
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet six-point primary-source check by a separate \
    non-author Codex agent at commit 04db2a3f56f25343c7f400111e31336a3c842276 on PR #22240 \
    (https://github.com/cslib-community/cslib-frontier/pull/22240#issuecomment-8055268408; agent review, not human \
    review, 0 human reviews): checked Kadin1988Thesis (Cornell CS Technical Report TR88-900, \
    March 1988, \
    https://ecommons.cornell.edu/server/api/core/bitstreams/d1cf9362-9d7b-4a50-b916-70377d081f83/content#page=68, \
    §5.4, Theorem 5.12, printed pp. 56–57). The JCSS 1989 journal full text (Kadin1989) and \
    HemaspaandraOgihara2002 (Theorem 1.14) were not directly checked and are retained as \
    historical credit only. All Lean definitions, statements, and proofs in CslibFrontier/ are \
    unchanged since 04db2a3f56f25343c7f400111e31336a3c842276."
  scope := "For every instance encoding enc : α ↪ List Bool and fixed sparse NP oracle \
    S ∈ SPARSE encBits ∩ NP encBits (cumulative census bound, equivalent to polynomial \
    per-length counts), exact-bit oracle membership without randomness or adversary, \
    deterministic NPWithOracle verifiers with polynomially bounded certificates, and \
    deterministic polynomial-time PNPLog with O(log n) adaptive queries: if UNSAT = SATᶜ ∈ \
    NPWithOracle S encCNF, or equivalently coNP encBits ⊆ NPWithOracle S encBits (serving every \
    encoded coNP language via UNSAT completeness and Cook–Levin), then PH enc = PNPLog enc. \
    Factors into NPWithOracle S enc ⊆ PNPLog enc (via census binary search with SAT queries and \
    offline list-oracle simulation in KadinCensus) and coNP ⊆ NP^S ⇒ Σ₂ᴾ ⊆ NP^S, combined \
    with closure of PNPLog under complement and PNPLog ⊆ Σ₂ᴾ ∩ Π₂ᴾ without invoking \
    Karp–Lipton. Concrete encoded multitape certificates and the equality PH = PNPLog (rather \
    than a single inclusion) are Lean formal-setting conventions/extensions; the sparse \
    Turing-complete form (SAT ∈ PWithOracle S encCNF) follows as a corollary. Historical credit: \
    Kadin1989 (JCSS 1989) and HemaspaandraOgihara2002 (Theorem 1.14); neither full text was \
    directly checked."

open Cslib.Complexity in
register_result "kadin-bh-collapse-sparse-oracle" where
  title := "Kadin's sparse oracle from Boolean-hierarchy collapse: coBH k ⊆ BH k implies \
    ∃ S ∈ SPARSE, coNP ⊆ NP^S"
  topic := "structural complexity"
  sources := [
    { paper := Kadin1988Thesis,
      theorem := "Theorem 6.3",
      locator := "Cornell CS TR88-900 (Mar 1988), §6.1, printed p. 74" },
    { paper := Kadin1987,
      theorem := "Theorem 4 (UNSAT formulation)",
      locator := "Cornell CS TR87-843 (Jun 1987), §3, printed p. 8" },
    { paper := Kadin1991,
      theorem := "Erratum (preserves sparse-oracle conclusion; withdraws S ∈ Σ₂ᴾ and deeper \
        collapse)",
      locator := "SIAM J. Comput. 20(2), 1991, p. 404" }
  ]
  theorems := [
    exists_mem_SPARSE_coNP_subset_NPWithOracle_of_coBH_subset_BH
  ]
  corollaries := [
    UNSAT_mem_NPPoly_of_coBH_subset_BH,
    Cslib.Complexity.NPWithOracle_subset_NPPoly,
    Cslib.Complexity.exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly,
    Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_SPARSE,
    Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_TALLY
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet six-point primary-source check by a separate \
    non-author Codex agent at commit 04db2a3f56f25343c7f400111e31336a3c842276 on PR #22240 \
    (https://github.com/cslib-community/cslib-frontier/pull/22240#issuecomment-8055268408; agent review, not human \
    review, 0 human reviews): checked Kadin1988Thesis (Cornell CS Technical Report TR88-900, \
    March 1988, \
    https://ecommons.cornell.edu/server/api/core/bitstreams/d1cf9362-9d7b-4a50-b916-70377d081f83/content#page=86, \
    §6.1, Theorem 6.3, printed p. 74), Kadin1987 (Cornell CS Technical Report TR87-843, June \
    1987, \
    https://ecommons.cornell.edu/server/api/core/bitstreams/2c905ded-c690-4241-b9fc-f97b8a98c947/content#page=10, \
    §3, Theorem 4, printed p. 8, supporting the UNSAT formulation), and Kadin1991 (SIAM J. \
    Comput. 20(2), 1991, p. 404, DOI 10.1137/0220025, confirming the sparse-oracle \
    conclusion stands while withdrawing the argument for S ∈ Σ₂ᴾ and the deeper collapse). \
    The paywalled SICOMP 1988 journal full text (Kadin1988) was not directly checked and is \
    retained as historical credit only. All Lean definitions, statements, and proofs in \
    CslibFrontier/ are unchanged since 04db2a3f56f25343c7f400111e31336a3c842276."
  scope := "For every fixed Boolean-hierarchy level k : ℕ satisfying coBH encBits k ⊆ BH \
    encBits k (equivalent to BH encBits (k + 1) = BH encBits k by complement; the extra Lean \
    level-0 case coBH encBits 0 ⊆ BH encBits 0 has a false premise since BH 0 = {∅} and \
    coBH 0 = {Set.univ}), Kadin's easy-hard downward induction on the iterated difference \
    hierarchy yields linear-length advice placing UNSAT ∈ NPPoly encCNF, and encoding the \
    framed advice into adviceTally (NP/poly = NP^TALLY = NP^SPARSE) yields a single sparse \
    (in fact tally) oracle S ∈ SPARSE encBits with exact-bit membership (no randomness or \
    adversary) satisfying coNP encB ⊆ NPWithOracle S encB for every instance encoding encB : \
    β ↪ List Bool via UNSAT completeness and Cook–Levin. Concrete encoded multitape \
    certificates and the adviceTally/NPPoly factorization are Lean conventions/extensions. \
    No NP or Σ₂ᴾ membership is claimed for S: Kadin1991 (p. 404) preserves the \
    sparse-oracle conclusion and withdraws the argument for S ∈ Σ₂ᴾ and the subsequent deeper \
    collapse into Δ₃ᴾ (of Wagner and Chang–Kadin, not formalized here). Historical credit: \
    Kadin1988 (SICOMP 1988 journal full text was not directly checked)."
