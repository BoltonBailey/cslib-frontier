/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.ConnectedSetCount
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionRank

/-! # Collected results: the rank of the expansion pseudo-reduction operator -/

register_result "expansion-operator-rank" where
  title := "Alekseev et al.: rank of the expansion pseudo-reduction operator from boundary \
    expansion"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Theorem 5.4",
      locator := "ECCC TR26-316, Section 5.2 (pp. 39–40)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.ClusteredAxioms.le_finrank_range_expansionOperator,
    Cslib.Logic.PL.PC.ClusteredAxioms.degree_leftGraph_le
  ]
  corollaries := [
    Cslib.Logic.PL.PC.ClusteredAxioms.support_eq_empty_iff,
    Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_monomial_eq_self_of_isBoundaryAvoiding,
    Cslib.Logic.PL.PC.ClusteredAxioms.card_mul_pow_le_finrank,
    Cslib.Logic.PL.PC.ClusteredAxioms.card_le_of_forall_not_isBoundaryAvoiding,
    Cslib.Logic.PL.PC.ClusteredAxioms.exists_connected_of_not_isBoundaryAvoiding,
    Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce_mem,
    Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce,
    Cslib.ForMathlib.SimpleGraph.exists_adj_of_connected_induce,
    Cslib.ForMathlib.SimpleGraph.connected_induce_of_forall_exists_adj
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by reviewer-codex-edemaine at \
    9b88833d3b against the 10 November 2026 release of ECCC TR26-316, Theorem 5.4 and Eq. (14), \
    Section 5.2 (printed pp. 39–40), opening ClusteredAxioms, IsBoundaryExpander, \
    expansionOperator, leftGraph, IsBoundaryAvoiding, IsStandard and lowDegree: \
    https://github.com/cslib-community/cslib-frontier/pull/16531#issuecomment-7682343901. The same \
    reviewer checked the later head eacf5fbea3, which changed only this entry: \
    https://github.com/cslib-community/cslib-frontier/pull/16531#issuecomment-7682480544. Agent \
    review is not human review. TR26-316 is a preprint that is not peer reviewed."
  scope := "The expansion operator of Definition 5.2 (PC.ClusteredAxioms.expansionOperator, for \
    any s, K and admissible order) of a clustered representation over any field. Hypotheses: an \
    (s, c)-boundary expander with m left and n right vertices (real s and c), every right cluster \
    with at least D variables, every monomial with at most one variable from each cluster \
    (Set.InjOn cluster) standard modulo the background, every vertex of the left graph (two left \
    vertices adjacent when they share a right neighbour, PC.ClusteredAxioms.leftGraph) of degree \
    at most κ, 1 ≤ k ≤ min(K, n), p = k / n and 4 κ p^c < 1. Conclusion: the operator composed \
    with the inclusion of the functions of degree at most k has range of dimension at least \
    (1 - m p^c / (1 - 4 κ p^c)) C(n, k) D^k (the same form as the rank in Theorem 4.4). If the \
    left and right degrees are at most Δ_L and Δ_R, the left graph has degree at most \
    Δ_L (Δ_R - 1) (degree_leftGraph_le), which is at most the report's max(1, Δ_L (Δ_R - 1)). \
    Differences from the report: clusters of size at least D rather than exactly D > 0, any κ \
    rather than κ ≥ 1, and no hypothesis of Lemma 5.3 (respectfulness, locality, K ≤ cs/2 - 1). \
    The proof's random k-set is replaced by counting k-sets. Proved along the way: in a graph of \
    maximum degree κ, at most (4κ)^(j-1) sets of j vertices through a fixed vertex, and at most \
    |V| (4κ)^(j-1) sets of j vertices, induce a connected subgraph. Not claimed: Lemma 5.5."
