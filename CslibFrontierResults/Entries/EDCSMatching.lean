/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.MaxFlow.EDCS

/-!
# Collected results: Edge-Degree Constrained Subgraphs (EDCS), truncated HK, and lazy epochs
-/

register_result "edcs-bipartite-matching-approximation" where
  title := "Bipartite EDCS (3/2 + ε)-matching approximation, König sparsity, and 3/2 tightness"
  topic := "graph algorithms"
  sources := [
    { paper := BernsteinStein2015,
      theorem := "Section 3, Definition 1; Section 3.1, Theorem 3",
      locator := "arXiv:1506.07076v2, pp. 6–7, 11–12" },
    { paper := AssadiBernstein2019,
      theorem := "Definition 1, Proposition 7, and Section 3, Lemma 8",
      locator := "OASIcs Vol. 69 (SOSA 2019), pp. 11:3, 11:6–11:8" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_matching_approx,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.card_edgeSet_le_beta_mul_maxMatching,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_card_le,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_extremal_three_half_tight
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all four theorems and opened IsEDCS, degLeft, \
    degRight, edgeSet, extremalGraph, and extremalSubgraph against BernsteinStein2015 \
    arXiv:1506.07076v2 (https://arxiv.org/pdf/1506.07076v2.pdf, SHA-256 6f21dae9, §3 Def. 1 \
    p. 6 & §3.1 Thm 3 pp. 7, 11–12) and AssadiBernstein2019 OASIcs Vol. 69 SOSA 2019 (\
    https://drops.dagstuhl.de/storage/01oasics/oasics-vol069-sosa2019/OASIcs.SOSA.2019.11/OASIcs.SOSA.2019.11.pdf, \
    SHA-256 6e243b96, Def. 1 p. 11:3, Prop. 7 pp. 11:6–11:7, §3 Lemma 8 pp. 11:7–11:8). ICALP \
    2015 LNCS pagination was not inspected."
  scope := "Pure combinatorial bipartite-graph theory over arbitrary finite [Fintype L] \
    [Fintype R] for unweighted (beta, betaLo)-EDCS subgraphs with betaLo ≤ beta. Proves the exact \
    natural-number bound 2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H| via König duality and \
    Cauchy–Schwarz (edcs_matching_approx), König sparsity |E(H)| ≤ beta * |M_H| ≤ beta * |M_G| \
    (card_edgeSet_le_beta_mul_maxMatching, edcs_card_le), and the explicit 3k × 3k 3-block \
    tightness family achieving μ(G) = 3k, μ(H) = 2k for every k : ℕ \
    (edcs_extremal_three_half_tight). Does not formalize non-bipartite graphs (Assadi–Bernstein \
    Lemma 9), weighted small-arboricity EDCS (Bernstein–Stein Theorem 5), or dynamic EDCS \
    maintenance algorithms."

register_result "lazy-epoch-matching-stability" where
  title := "Lazy epoch matching approximation stability under dynamic updates"
  topic := "graph algorithms"
  sources := [
    { paper := GuptaPeng2013,
      theorem := "Section 3.2, Lemma 3.1",
      locator := "arXiv:1304.0378v2, p. 5" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.MaxFlow.EDCS.epoch_approx_preserved_of_subset,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.epoch_approx_preserved
  ]
  review := .recorded
  reviewNote := "Previous independent non-author agent audit by reviewer-t1-1c-shard5 on \
    2026-12-11 at commit 6234d7e3c2 (not human review) verified GuptaPeng2013 arXiv:1304.0378v2 \
    (https://arxiv.org/pdf/1304.0378v2.pdf, SHA-256 d21f5ef7): Section 3.2 Lemma 3.1 (p. 5), \
    and split the entry from truncated_hk_approx so it is tracked independently of paywalled \
    HopcroftKarp1973 (FOCS 2013 proceedings pagination was not inspected). That audit predates \
    the strengthened combined-budget rational (p / q) and tight (1 + ε)/(1 - ε') statements \
    (epoch_approx_preserved_of_subset and epoch_approx_preserved), so review status remains \
    .recorded pending fresh verification."
  scope := "Pure combinatorial matching-approximation stability bound over arbitrary finite \
    bipartite graphs: starting from a matching M₀ of G₀ with A * |M'| ≤ B * |M₀| for every \
    matching M' of G₀, any lazily pruned subset M_curr ⊆ M₀ ∩ edgeSet G_curr satisfying the \
    combined update budget |M₀| + |E(G_curr) \\ E(G₀)| ≤ |M_curr| + d with d * q ≤ p * |M₀| \
    (p < q, representing arbitrary rational ε' = p / q ∈ [0, 1)) is a valid matching \
    IsMatching G_curr M_curr preserving the tight (1 + ε) / (1 - ε') bound \
    A * (q - p) * |M'| ≤ q * B * |M_curr| for every matching M' of G_curr \
    (epoch_approx_preserved_of_subset; implying the Gupta–Peng 1 + 2ε + 2ε' bound for \
    2 * p ≤ q), with the two-graph snapshot M_curr := M₀ ∩ edgeSet G_curr under \
    |E(G₀) \\ E(G_curr)| + |E(G_curr) \\ E(G₀)| ≤ d derived as a corollary \
    (epoch_approx_preserved). Does not formalize non-bipartite undirected graphs, core-subgraph \
    trimming, or a dynamic maintenance data structure."

register_result "truncated-hopcroft-karp-matching-approx" where
  title := "Truncated Hopcroft–Karp (K + 1)/K bipartite matching approximation"
  topic := "graph algorithms"
  sources := [
    { paper := HopcroftKarp1973,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.Lean.MaxFlow.EDCS.truncated_hk_approx
  ]
  review := .recorded
  scope := "Pure combinatorial matching-approximation bound on arbitrary Fin m × Fin r bipartite \
    graphs: K iterations of Hopcroft–Karp maximal shortest-augmenting-path augmentation produce a \
    matching M₀ satisfying K * |M'| ≤ (K + 1) * |M₀| for every matching M'. HopcroftKarp1973 \
    PDF locators are unverified."
