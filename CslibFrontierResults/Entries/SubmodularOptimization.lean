/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Submodular.DoubleGreedy
import CslibFrontier.Algorithms.Lean.Submodular.KnapsackGreedy

/-!
# Collected results: Non-monotone Double Greedy and knapsack-constrained submodular maximization
-/

register_result "double-greedy-deterministic-unconstrained-submodular" where
  title := "Deterministic 1/3-approximation and asymptotic tightness for unconstrained \
    non-monotone submodular maximization"
  topic := "algorithms"
  sources := [
    { paper := BuchbinderFeldmanNaorSchwartz2015,
      theorem := "Theorem 1.1, Algorithm 1, Lemmas 2.1–2.2, and Theorem 2.3",
      locator := "SIAM J. Comput. 44(5), §1.1 pp. 1385–1386, §2 pp. 1387–1388, \
        §2.1 pp. 1388–1389" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Submodular.doubleGreedyDet_subset_toFinset,
    Cslib.Algorithms.Lean.Submodular.add_add_le_three_nsmul_doubleGreedyDet,
    Cslib.Algorithms.Lean.Submodular.le_three_nsmul_doubleGreedyDet,
    Cslib.Algorithms.Lean.Submodular.div_three_le_doubleGreedyDet,
    Cslib.Algorithms.Lean.Submodular.exists_tight_doubleGreedyDet,
    Cslib.Query.eval_doubleGreedyDetQuery,
    Cslib.Query.countQueries_doubleGreedyDetQuery_eq,
    Cslib.Query.doubleGreedyDetQuery_upperBound
  ]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-9795-source-b373d02a checked the author-hosted \
    published SICOMP 2015 PDF (pp. 1384–1389; SHA-256 93eb8edc5f919db4919f59348effe1f439a7bb58\
    514394d1cbce4c2296fda0cb) against all statements and opened definitions at 7db9bc2e2a in \
    https://github.com/cslib-community/cslib-frontier/pull/9795#issuecomment-7305163086."
  scope := "Over any finite ground list xs : List α and linearly ordered additive group β (field \
    for div_three_le_doubleGreedyDet), doubleGreedyDet matches Algorithm 1 and proves f OPT + \
    f ∅ + f xs.toFinset ≤ 3 • f (doubleGreedyDet f xs) without monotonicity or global \
    nonnegativity, yielding the 1/3-approximation under boundary nonnegativity (0 ≤ f ∅, \
    0 ≤ f xs.toFinset; strictly weaker than BFNS's global f ≥ 0). Asymptotic 1/3 tightness \
    (Theorem 2.3) is realized by a 3-vertex weighted digraph rather than Fig. 1's 5-vertex \
    digraph. Query-only complexity scope: doubleGreedyDetQuery proves exact 2 * xs.toFinset.card \
    value-oracle queries in Cslib.FreeM (ValueQuery α β), without claiming a Word-RAM or \
    Turing-machine bound for the O(n) non-oracle operations of §1.1 p. 1386."

register_result "double-greedy-randomized-unconstrained-submodular" where
  title := "Randomized 1/2-approximation in expectation for unconstrained non-monotone submodular \
    maximization"
  topic := "algorithms"
  sources := [
    { paper := BuchbinderFeldmanNaorSchwartz2015,
      theorem := "Theorem 1.2, Algorithm 2, and Lemma 3.1",
      locator := "SIAM J. Comput. 44(5), §1.1 pp. 1385–1386, §3 pp. 1389–1392" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Submodular.doubleGreedyRand_support_subset,
    Cslib.Algorithms.Lean.Submodular.two_mul_add_add_le_four_mul_expected_doubleGreedyRand,
    Cslib.Algorithms.Lean.Submodular.div_two_le_expected_doubleGreedyRand,
    Cslib.Query.liftM_doubleGreedyRandQuery,
    Cslib.Query.countInl_doubleGreedyRandQuery_eq,
    Cslib.Query.countInr_doubleGreedyRandQuery_eq
  ]
  corollaries := [
    Cslib.Algorithms.Lean.Submodular.doubleGreedyRand_apply_toReal,
    Cslib.Query.eval_doubleGreedyRandQuery_combine
  ]
  review := .recorded
  reviewNote := "Prior independent agent reviewer-9795-source-b373d02a checked the author-hosted \
    published SICOMP 2015 PDF (pp. 1384–1386, 1389–1392; SHA-256 93eb8edc5f919db4919f59348effe1f4\
    39a7bb58514394d1cbce4c2296fda0cb) against all statements and opened definitions at commit \
    7db9bc2e2a in \
    https://github.com/cslib-community/cslib-frontier/pull/9795#issuecomment-7305163086; reset \
    to .recorded awaiting fresh non-author source review after element-indexing CoinQuery α and \
    adding doubleGreedyRand_apply_toReal and eval_doubleGreedyRandQuery_combine."
  scope := "Over any finite ground list xs : List α (α : Type) and real-valued submodular \
    f : Finset α → ℝ, doubleGreedyRand samples each step with exact real-valued \
    Cslib.Probability.PMF.coin (with a' = b' = 0 ⇒ p = 1, matching Algorithm 2 footnote * on \
    p. 1390) and proves 2 * f OPT + f ∅ + f xs.toFinset ≤ 4 * E[f S] without monotonicity, \
    yielding expected 1/2-approximation under boundary nonnegativity (0 ≤ f ∅, 0 ≤ f xs.toFinset; \
    strictly weaker than global f ≥ 0). Query-only complexity scope: doubleGreedyRandQuery uses \
    element-indexed coin flips CoinQuery α (so sample-path evaluation \
    eval_doubleGreedyRandQuery_combine and query counts quantify over arbitrary independent \
    per-element coin realizations even when distinct steps share the same bias) and proves exact \
    per-sample-path counts of 2 * xs.toFinset.card value-oracle queries and xs.toFinset.card coin \
    flips in Cslib.FreeM (SumQuery (ValueQuery α ℝ) (CoinQuery α)), without claiming a Word-RAM \
    or Turing-machine bound for the O(n) non-oracle operations of §1.1 p. 1386."

register_result "knapsack-modified-greedy-submodular" where
  title := "Monotone submodular generalization of Khuller–Moss–Naor (1/2)(1 - 1/e) knapsack greedy"
  topic := "algorithms"
  sources := [
    { paper := KhullerMossNaor1999,
      theorem := "Algorithm 1, Lemmas 1–2, and Theorem 3",
      locator := "8-page author manuscript, §2 pp. 3–5 \
        (published in Inform. Process. Lett. 70(1), 39–45, 1999)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Submodular.knapsackGreedy_subset_toFinset,
    Cslib.Algorithms.Lean.Submodular.modularSum_knapsackGreedy_le,
    Cslib.Algorithms.Lean.Submodular.half_one_sub_exp_neg_one_mul_le_knapsackGreedy
  ]
  corollaries := [
    Cslib.Query.eval_knapsackGreedyQuery,
    Cslib.Query.countInr_knapsackGreedyQuery_eq,
    Cslib.Query.two_mul_countInl_knapsackGreedyQuery_eq,
    Cslib.Query.countInl_knapsackGreedyQuery_le,
    Cslib.Query.knapsackGreedyQuery_upperBound
  ]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-9795-source-b373d02a checked the 8-page author \
    manuscript PDF (khuller1999.pdf, §1–§2 pp. 1–5; SHA-256 95ab75f8ef9e8ead9571827e582bb509\
    d289d1f51925fb02845265fbb3a80ba1; publisher IPL pagination 39–45 from Crossref metadata) \
    against all statements and opened definitions at 7db9bc2e2a in \
    https://github.com/cslib-community/cslib-frontier/pull/9795#issuecomment-7305163086."
  scope := "Strictly generalizes Khuller–Moss–Naor Theorem 3 from budgeted maximum coverage \
    (recovered via Cslib.Algorithms.Lean.Submodular.weightedCoverage) to arbitrary monotone \
    submodular f : Finset α → ℝ with 0 ≤ f ∅ under budget B and strictly positive weights \
    ∀ x ∈ xs, 0 < w x (excluding w x = 0, matching KMN's density denominators W'_i / c_i and \
    a_i ∈ ℝ₊), explicitly filtering w x ≤ B upfront. The companion FreeM query bounds listed as \
    corollaries (≤ n * (n + 2) value-oracle queries separated from exact n upfront weight reads) \
    are original oracle-model bounds for the oracle transcription of Algorithm 1, as KMN 1999 \
    works in the explicit set-coverage model."

register_result "sviridenko-knapsack-submodular" where
  title := "Sviridenko (1 - 1/e)-approximation for knapsack-constrained monotone submodular \
    maximization"
  topic := "algorithms"
  sources := [
    { paper := Sviridenko2004,
      theorem := "Theorem 1 and O(n^5) function-value query bound",
      locator := "Oper. Res. Lett. 32(1), Abstract & §1 pp. 41–42, §2 pp. 42–43" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Submodular.sviridenkoGreedy_subset_toFinset,
    Cslib.Algorithms.Lean.Submodular.modularSum_sviridenkoGreedy_le,
    Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_sviridenkoGreedy,
    Cslib.Query.eval_sviridenkoGreedyQuery,
    Cslib.Query.countInr_sviridenkoGreedyQuery_eq,
    Cslib.Query.countInl_sviridenkoGreedyQuery_le,
    Cslib.Query.sviridenkoGreedyQuery_upperBound
  ]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-9795-source-b373d02a checked the published ORL 32(1) \
    pp. 41–43 PDF (sviridenko2004.pdf; SHA-256 0dd9f1b31eb25aacb23fa9546f6a7d5fa6ae8963b0d455f7\
    0dce6b286df7d186) against all statements and opened definitions at 7db9bc2e2a in \
    https://github.com/cslib-community/cslib-frontier/pull/9795#issuecomment-7305163086."
  scope := "Proves (1 - exp(-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs) and ≤ n^5 + n value \
    queries separated from exact n upfront item-weight reads (n = xs.toFinset.card) in \
    Cslib.FreeM (ValueWeightQuery α β) for any monotone submodular f : Finset α → ℝ with \
    0 ≤ f ∅, real budget B, and strictly positive real weights ∀ x ∈ xs, 0 < w x (generalizing \
    integer costs while excluding w x = 0, matching Sviridenko eq. (3)'s 1 / c_i division). \
    Filtered algorithmic variant: for each feasible size-3 seed S₀, sviridenkoGreedy filters \
    remaining candidates upfront by modularSum w S₀ + w e ≤ B and 3 * marginalGain f S₀ e ≤ f S₀ \
    (charging the filter's evaluations inside the n^5 + n bound) rather than running Sviridenko \
    §2 p. 42's unfiltered greedy extension with WLOG deletion in the proof on p. 43, and includes \
    ∅ in Phase 1. Matches Sviridenko's O(n^5) function-value query bound without claiming a \
    Word-RAM or Turing-machine runtime for non-oracle operations."
