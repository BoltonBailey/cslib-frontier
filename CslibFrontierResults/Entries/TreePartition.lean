/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreePartition.Basic

/-!
# Tree partitions, tree-partition-width, and Seese's treewidth bound
-/

register_result "seese-treewidth-le-two-mul-tree-partition-width" where
  title := "Treewidth is at most twice tree-partition-width minus one, tight on complete graphs"
  topic := "combinatorics"
  sources := [
    { paper := Wood2009,
      theorem := "Section 1 (2 tpw(G) >= tw(G) + 1, citing Seese 1985; tpw = 1 for trees)",
      locator := "Section 1, pp. 1--2 (arXiv:math/0602507v4, SHA-256 9062b210; published \
        Eur. J. Combin. 30(5):1245--1253, 2009)" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.treewidth_le_two_mul_treePartitionWidth_sub_one,
    Cslib.ForMathlib.SimpleGraph.treewidth_add_one_le_two_mul_treePartitionWidth,
    Cslib.ForMathlib.SimpleGraph.treePartitionWidth_top,
    Cslib.ForMathlib.SimpleGraph.treePartitionWidth_le_one_iff,
    Cslib.ForMathlib.SimpleGraph.IsTree.treePartitionWidth_eq_one
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c (not human \
    review; separate from ordinary code review). Verified against Wood2009 open preprint \
    arXiv:math/0602507v4 (SHA-256 9062b210, Section 1 pp. 1--2: tpw definition, unnumbered \
    display 2 tpw(G) >= tw(G) + 1 attributing proof to Seese 1985, and tpw = 1 for trees). \
    Both Seese1985 (FCT 1985, LNCS 199:412--421, doi:10.1007/BFb0028825) and the published \
    Elsevier journal version of Wood2009 (doi:10.1016/j.ejc.2008.11.010) are paywalled and \
    unverified. Cslib.ForMathlib.SimpleGraph.treePartitionWidth_top and \
    Cslib.ForMathlib.SimpleGraph.treePartitionWidth_le_one_iff are proved directly in Lean."
  scope := "For every finite simple graph G on V, G.treewidth ≤ 2 * treePartitionWidth G - 1 \
    (and G.treewidth + 1 ≤ 2 * treePartitionWidth G when V is nonempty), witnessed by uniting \
    each bag of an optimal tree partition with its parent bag in the rooted index tree \
    (originally due to Seese1985, paywalled/unverified, and cited in Wood2009 Section 1). Also \
    records the exact complete-graph value treePartitionWidth (⊤ : SimpleGraph V) = (|V| + 1) / 2 \
    (tight for even |V|) and the forest/tree characterizations treePartitionWidth ≤ 1 ↔ IsAcyclic \
    and IsTree → treePartitionWidth = 1."
