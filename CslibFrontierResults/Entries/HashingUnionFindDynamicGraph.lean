/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation
import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound
import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching

/-!
# Collected results: cuckoo/tabulation hashing, union-find lower bound, and Word-RAM dynamic graphs
-/

open Cslib.DataStructure.Dictionary.CuckooAndTabulation in
register_result "cuckoo-pseudoforest-and-capacitated-placement" where
  title := "Hall–Hakimi and pseudoforest characterizations of capacitated (d, b)- and \
    (2, 1)-cuckoo hashing"
  topic := "data structures"
  sources := [
    { paper := Hakimi1965, theorem := unverified, locator := unverified },
    { paper := FotakisPaghSandersSpirakis2005,
      theorem := "§2, §3.1 Lemma 1 proof (b = 1 d-ary cuckoo bipartite L-perfect matching and \
        Hall expansion formulation)",
      locator := "Theory Comput. Systems 38 (2005), §2 p. 233 [PDF p. 5], §3.1 p. 234 [PDF p. 6]" },
    { paper := DietzfelbingerWeidling2007, theorem := unverified, locator := unverified },
    { paper := PaghRodler2004,
      theorem := "§2, §2.3 (two-table cuckoo placement model and closed-loop cell-density \
        failure)",
      locator := "Author journal preprint (2003-12-08), §2 pp. 3–4, §2.3 pp. 6–8" }
  ]
  theorems := [
    isCapacitatedPlaceable_tfae,
    isCuckooPlaceable_iff_pseudoforest,
    isCuckooPlaceable_insert_iff,
    twoTableCuckoo_iff_card_le_add
  ]
  corollaries := [
    card_cuckooComponent_le_inducedEdgeCount_add_one
  ]
  review := .recorded
  reviewNote := "Partially inspected on 2026-12-11 (not human review): PaghRodler2004 author \
    journal preprint (https://rasmuspagh.net/papers/cuckoo-jour.pdf, SHA-256 0cf134009c3e5f75) \
    and FotakisPaghSandersSpirakis2005 author-hosted journal PDF \
    (https://www.rasmuspagh.net/papers/d-cuckoo-jour.pdf, SHA-256 998f6703b541a9f5) cover only \
    the b = 1 / two-table model. Kept at .recorded because core b-capacitated Hall–Hakimi \
    sources Hakimi1965 and DietzfelbingerWeidling2007 are paywalled/unavailable."
  scope := "Zero-Real, computable finite combinatorial characterizations: 3-way Hall–Hakimi \
    equivalence for capacitated (d, b)-cuckoo hypergraph placement (isCapacitatedPlaceable_tfae), \
    computable connected-component pseudoforest equivalence for (2, 1)-cuckoo multigraphs \
    including self-loops and parallel edges (isCuckooPlaceable_iff_pseudoforest), dynamic \
    single-key insertion dichotomy (isCuckooPlaceable_insert_iff), and two-table bipartite \
    specialization (twoTableCuckoo_iff_card_le_add). Deterministic combinatorial characterizations \
    only; random-graph load thresholds and Word-RAM runtime are not claimed."

register_result "simple-tabulation-kwise-and-four-tuple-dichotomy" where
  title := "Simple tabulation hashing, 3-wise independence and the 4-tuple dichotomy"
  topic := "data structures"
  sources := [
    { paper := PatrascuThorup2012,
      theorem := "Abstract, §1, §6.1 (3-independence of simple tabulation and 4-tuple \
        unique-position-character / column-parity classification, prose before Claim 26)",
      locator := "arXiv:1011.5200v2 (2011-05-07), Abstract p. 1, §1 p. 2, §6.1 pp. 33–34" }
  ]
  theorems := [
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactKWiseSimpleTab_of_le_three,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTab_fourTuple_dichotomy,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactFourWiseSimpleTab_iff
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit cc3fecd2ee by reviewer-t1-1c-hufdg (agent review, \
    not human review). Checked all 3 registered theorems in CuckooPseudoforestAndTabulation.lean \
    against PatrascuThorup2012 arXiv:1011.5200v2 (https://arxiv.org/pdf/1011.5200.pdf, 48 pp., \
    SHA-256 22cdc81d93679b1e, Abstract p. 1, §1 p. 2, and §6.1 pp. 33–34; JACM 59(3) pagination \
    not inspected). The paper cites Wegman–Carter (WegmanCarter1981, [WC81]) for 3-independence \
    and states the 4-tuple column-parity classification in §6.1 prose before Claim 26 rather than \
    as numbered theorems; Claims 25–26 and Theorem 27 are not formalized."
  scope := "Zero-Real finite counting over table families: downward-closed exact k-wise \
    independence of simple tabulation hashing for k ≤ 3 and c ≥ 1 characters over every finite \
    AddCommGroup (isExactKWiseSimpleTab_of_le_three; generalizing XOR and [WC81] cited in \
    PatrascuThorup2012 §1, §6.1), exact IsEvenQuad 4-tuple independence dichotomy over elementary \
    abelian 2-groups (simpleTab_fourTuple_dichotomy, formalizing §6.1 pp. 33–34), and exact \
    4-wise classification 1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1) over every nontrivial finite \
    AddCommGroup (isExactFourWiseSimpleTab_iff). Fourth-moment bounds (Claims 25–26), 5-key \
    Theorem 27, concentration bounds, and Word-RAM runtime are not claimed."

register_result "three-wise-linear-probing-log-lower-bound" where
  title := "Exact 3-wise independent Boolean affine hashing incurs Ω(log m) average \
    linear-probing cost"
  topic := "data structures"
  sources := [
    { paper := PatrascuThorup2010,
      theorem := "§1.1 Table 1 (Ω(lg n) expected query-time lower bound for 3-independent linear \
        probing; proved here via an explicit Boolean affine family rather than the paper's \
        binary-tree Theorem 5 or 4-independent Theorem 8)",
      locator := "arXiv:1302.5127v3 (2014-12-24), §1.1 Table 1 p. 3" }
  ]
  theorems := [
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.affineBitHash_threeWise,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.affineBitHash_linearProbing_omega_log
  ]
  corollaries := [
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeOccupiedList_perm,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.mem_linearProbeOccupiedList_of_overflow,
    Cslib.DataStructure.Dictionary.CuckooAndTabulation.threeQuarterKeyList_spec
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit cc3fecd2ee by reviewer-t1-1c-hufdg (agent review, \
    not human review). Checked both registered theorems and 3 corollaries in \
    CuckooPseudoforestAndTabulation.lean against PatrascuThorup2010 arXiv:1302.5127v3 \
    (https://arxiv.org/pdf/1302.5127.pdf, 29 pp., SHA-256 243080d4378d2ceb, §1.1 Table 1 p. 3; \
    ICALP 2010 LNCS 6198 pagination not inspected). Unlike the paper's binary-tree constructions \
    (§2.2 Thm. 5 pp. 9–12 for 3-wise Ω(n lg n) construction time and §2.3 Thm. 8 pp. 12–16 for \
    4-wise Ω(lg n) query time on arbitrary key sets), this proves the 3-wise Ω(lg n) query-time \
    entry of Table 1 via an explicit F₂-affine family on a fixed 3/4-load key set."
  scope := "Zero-Real exact counting over AffineSeed for Boolean affine hashing affineBitHash \
    into 2 ^ b slots at constant load 3 / 4 < 1 (vs PatrascuThorup2010 §1.1 p. 2's illustrative \
    n ≤ (2/3) t and Theorems 5 & 8's t = 2n) on the fixed key set threeQuarterKeyList b and query \
    zeroKey b: exact 3-wise uniformity at j = 3 (affineBitHash_threeWise, which implies 1- and \
    2-wise uniformity for b ≥ 4 since 2 ^ b ≥ 16 ≥ 3), insertion-order invariance of \
    linear-probing occupied slots (linearProbeOccupiedList_perm), and exact integer average-probe \
    lower bound 1 + (b - 3) / 256 (Ω(log₂ m)) (affineBitHash_linearProbing_omega_log). Matches \
    the 3-independent Ω(lg n) query-time entry of PatrascuThorup2010 Table 1 via an alternate \
    algebraic construction; does not formalize the paper's arbitrary-key-set Theorem 5 (3-wise \
    construction time) or Theorem 8 (4-wise query time), 5-wise upper bounds, or Word-RAM \
    runtime."

register_result "disjoint-set-two-param-inverse-ackermann-lower-bound" where
  title := "Memoryless ancestor-rewiring disjoint-set forests: Ω(m · α(m, n)) lower bound at all \
    m ≥ n ≥ 1, and worst-case Θ(m · α(m, n)) for path compression with union by rank"
  topic := "data structures"
  sources := [
    { paper := Tarjan1977,
      theorem := "after §5 Theorem 5.4 (formalization proves the analogue for the narrower \
        memoryless AdversaryPolicy class at all m ≥ n ≥ 1, not the theorem for general separable \
        reference machines)",
      locator := "Stanford CS-TR-77-603 (March 1977), §5 pp. 25–32 [PDF pp. 27–34]" }
  ]
  theorems := [
    Cslib.DataStructure.DisjointSet.LowerBound.exists_rankedForestExec_omega_inverseAckermann,
    Cslib.DataStructure.DisjointSet.LowerBound.pathHalving_and_pathSplitting_omega_inverseAckermann,
    Cslib.DataStructure.DisjointSet.LowerBound.unionFind_twoParam_inverseAckermann_pincer,
    Cslib.DataStructure.DisjointSet.LowerBound.not_exists_linear_bound_unionFind
  ]
  corollaries := [
    Cslib.DataStructure.DisjointSet.LowerBound.exists_standardCompressions_valid,
    Cslib.DataStructure.DisjointSet.LowerBound.exists_validForestExec_hardSchedule,
    Cslib.DataStructure.DisjointSet.LowerBound.le_inverseAckermannTwo_hardParams,
    Cslib.DataStructure.DisjointSet.LowerBound.inverseAckermannTwo_le_of_log_le,
    Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings_coarse_add_one_le,
    Cslib.DataStructure.DisjointSet.LowerBound.runSameList_total_le_linear
  ]
  review := .recorded
  reviewNote := "Prior source check (2026-12-11): Tarjan1977 Stanford CS-TR-77-603 (48 pp., \
    SHA-256 472af3b45c910aa0, §5 pp. 25–32 [PDF pp. 27–34]) and Seidel2006 EWCG 2006 slides \
    (SHA-256 14d93e998f6d8fb7, upper bounds only; dropped from sources). Outside-authoring-fleet \
    agent source delta check (not human review) by reviewer-codex-edemaine-17773 at \
    66b757e5738dc0ef917daf6ff733f981a751edbb in \
    https://github.com/cslib-community/cslib-frontier/pull/17773#pullrequestreview-6387161669 \
    verified the locator and all-m ≥ n ≥ 1 analogue against Tarjan1977 §3 and §5 Theorem 5.4, \
    noting the two meanings of m (total links and finds vs. m finds plus n - 1 intermixed unions) \
    now recorded in scope and docstrings (no statement or proof changes after 66b757e573). Kept \
    at .recorded under Faithful Headlines Rule 2: AdversaryPolicy is memoryless strict-ancestor \
    rewiring, not Tarjan1977's separable reference machines, so Theorem 5.4 itself stays open."
  scope := "For every AdversaryPolicy (linking rule and strict-ancestor find-path rewiring that \
    depend only on the current forest, with no auxiliary node state) and all m ≥ n ≥ 1, some \
    execution with nl + q = m total links and finds on n singletons charges q + c find-path node \
    visits with m * Nat.inverseAckermannTwo m n ≤ 8 * (q + c). By contrast, Tarjan1977 §5 \
    Theorem 5.4 has m finds intermixed with n - 1 unions and counts reference-machine instructions \
    under the separated-record conditions. This covers full path compression, path halving and \
    path splitting (algorithms of TarjanVanLeeuwen1984). For array-backed UnionFind.run \
    (UnionFind.init n), unionFind_twoParam_inverseAckermann_pincer exhibits a client of total \
    history length m with m * Nat.inverseAckermannTwo m n ≤ 8 * steps and the matching upper \
    bound, while the universal upper bound steps ≤ m * (5 * Nat.inverseAckermannTwo m n + 2) for \
    every client of length m is supplied separately by UnionFind.tarjan_run_two_param. \
    Nat.inverseAckermannTwo is a constant-shift variant of Tarjan's α. Also registered: \
    superlinearity at every density q : ℕ and a linear 4 * qs.length + n pure-query contrast \
    (CLRS2009). Open and not claimed: the bound for general separable reference machines \
    (Tarjan1977 §5 Theorems 5.3–5.4), the pure-reference-machine upper bound (§4 Theorem 4.1), and \
    cell-probe lower bounds."

register_result "even-shiloach-decremental-sssp-wordram" where
  title := "Even–Shiloach deterministic Word-RAM decremental bounded-distance SSSP"
  topic := "data structures"
  sources := [
    { paper := EvenShiloach1981, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.DataStructure.DynamicGraph.exactTruncatedDist_eq_of_bellman,
    Cslib.DataStructure.DynamicGraph.evenShiloach_queryDist_worstCase
  ]
  corollaries := [
    Cslib.DataStructure.DynamicGraph.exactTruncatedDist_le_of_weightedReach,
    Cslib.DataStructure.DynamicGraph.weightedReach_exactTruncatedDist
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata checked via CrossRef DOI 10.1145/322234.322235 on \
    2026-12-11 (confirming official author order Yossi Shiloach and Shimon Even); kept at \
    .recorded because EvenShiloach1981 (JACM 28(1)) is paywalled and was not inspected locally."
  scope := "Certified WordRAM.StateTransitionImpl (evenShiloachImpl over Basis.exact, lifting via \
    StateTransitionImpl.toStandard) implementing decrementalSSSPSpec for directed \
    positively-weighted multigraphs with distance cap capD, using evenShiloachSpace n mCap = \
    13 * n + 6 * mCap + 1 words, worst-case ≤ 12 instruction queryDist queries \
    (evenShiloach_queryDist_worstCase), and O(log n) amortized deleteEdge/increaseWeight funded \
    by the finalize charge O((n + mCap) · (capD + 1) · (log n + 1)) via FibonacciHeap.impl. The \
    1981 paper treats unweighted undirected graphs; this formalization extends the maintenance \
    scheme to positively-weighted directed multigraphs via a Fibonacci heap."

register_result "neiman-solomon-dynamic-matching-wordram" where
  title := "Fully dynamic (3/2)-approximate matching in amortized O(√|E|) Word-RAM time per update \
    (a variant after Neiman–Solomon)"
  topic := "data structures"
  original := true
  sources := [
    { paper := NeimanSolomon2016,
      theorem := "§2 (no augmenting paths of length ≤ 3 ⇒ 3/2-approximate MCM, citing \
        Hopcroft–Karp 1973 [13]; background)",
      locator := "arXiv:1207.1277v2 (2013-02-18), §2, printed p. 3 (PDF p. 4)" }
  ]
  theorems := [
    Cslib.DataStructure.DynamicGraph.two_mul_opt_le_three_mul_card_of_no_len3_aug,
    Cslib.DataStructure.DynamicGraph.neimanSolomon_runsOps_amortized,
    Cslib.DataStructure.DynamicGraph.neimanSolomon_matchedMate_worstCase,
    Cslib.DataStructure.DynamicGraph.neimanSolomon_matchingSize_worstCase
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at commit ae3f2055fa on 2026-12-23 by \
    Gemini (separate-context audit, reviewer-gemini-pr21495, @SamuelSchlesinger; 0 human \
    reviews, not human review; audit record on \
    https://github.com/cslib-community/cslib-frontier/pull/21495) of library-original \
    (original := true) amortized O(√|E|) Word-RAM dynamic (3/2)-approximate matching theorems \
    against background NeimanSolomon2016 (https://arxiv.org/pdf/1207.1277v2.pdf, 14 pp., \
    SHA-256 752e5e6d5602a132392b34973705fac2ef7b81f0c4034dd1fb6c6c05705327a0: Section 2 \
    printed p. 3 / PDF p. 4). Title and scope explicitly distinguish this amortized variant \
    from Theorem 3.2 (worst-case O(√(n + m)) update time) and Theorem 5.1 (O(n + m) space)."
  scope := "Library variant, without a claim of novelty. neimanSolomon_runsOps_amortized: from \
    zeroed memory and the empty graph on n vertices, any valid sequence of handle-addressed edge \
    insertions, deletions and queries runs, after at most 38 initialization instructions, within \
    the sum of 800 * (Nat.sqrt (2 * |E| + 2) + 4) + 2401 for each update of a graph with |E| \
    edges, 11 for each matchedMate query and 9 for each matchingSize query. This bounds the \
    total, not each update. Every state carries a matching with no augmenting path of length 1 \
    or 3, so 2 * |M*| ≤ 3 * |M| for every matching M* \
    (two_mul_opt_le_three_mul_card_of_no_len3_aug). Queries take at most 10 (matchedMate) and 8 \
    (matchingSize) instructions in the worst case, without the final halt. The program is \
    neimanSolomonSubroutine over Basis.exact, certified by neimanSolomonImpl; it uses 5 * n + 12 \
    * mCap words for a fixed number mCap of edge handles, under the stated word-width \
    conditions. Worst-case update bounds (Theorem 3.2), space linear in the current number of \
    edges (Theorem 5.1) and (1 + ε)-approximations are not claimed."
