/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.HypergraphMultiCut
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeCentroid

/-!
# Hypergraph k-way cut-rank hierarchy and balanced treewidth bag separators
-/

register_result "hypergraph-cut-rank-and-balanced-bag-separators" where
  title := "Hypergraph k-way cut-rank hierarchy and balanced treewidth bag separators"
  topic := "combinatorics"
  sources := [
    { paper := Diestel2025,
      theorem := "Lemma 12.3.1",
      locator := "Graph Theory, 6th ed., free preview Ch12.pdf (54 pp., SHA-256 725aa7f4), §12.3 \
        printed p. 368 (PDF p. 6)" },
    { paper := OumSurvey2016,
      theorem := "Section 2.1 (cut-rank) and Section 2.3 (F-rank-width / F-cut-rank)",
      locator := "arXiv:1601.03800v2 (27 Jul 2016, 14 pp., SHA-256 c08d60a4), §2.1 p. 2 and \
        §2.3 pp. 3–4 (F-cut-rank on p. 4)" }
  ]
  theorems := [
    Cslib.HypergraphMultiCut.cooccurrenceMatrix_cutRank_le_partBoundaryIncRank,
    Cslib.HypergraphMultiCut.exists_balanced_bag_separator,
    Cslib.HypergraphMultiCut.exists_balanced_treewidth_separator,
    Cslib.HypergraphMultiCut.exists_dyadic_balanced_treewidth_partition
  ]
  corollaries := [
    Cslib.HypergraphMultiCut.partBoundaryIncRank_le_crossIncRank,
    Cslib.HypergraphMultiCut.crossIncRank_le_kWayCutSize,
    Cslib.HypergraphMultiCut.blockRank_le_of_separator,
    Cslib.HypergraphMultiCut.cutRank_le_card_of_separator,
    Cslib.HypergraphMultiCut.bagUnion_kWay_cutRank_le,
    Cslib.ForMathlib.SimpleGraph.exists_subtree_centroid,
    Cslib.ForMathlib.SimpleGraph.mem_bag_of_mem_treeSide_and_notMem
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Diestel2025 \
    https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch12.pdf (54 pp., \
    SHA-256 725aa7f4, §12.3 Lemma 12.3.1 printed p. 368 / PDF p. 6) and OumSurvey2016 \
    https://arxiv.org/pdf/1601.03800v2 (14 pp., SHA-256 c08d60a4, §2.1 p. 2, §2.3 pp. 3–4). \
    Verified SimpleGraph.treewidth, cooccurrenceMatrix, all 4 primary theorems, and all 7 \
    corollaries."
  scope := "Over an arbitrary field K, establishes the hypergraph k-way cut-rank hierarchy \
    (H.cooccurrenceMatrix K).cutRank ≤ partBoundaryIncRank ≤ crossIncRank ≤ kWayCutSize and \
    vertex-separator cut-rank bounds (extending Oum's F-cut-rank framework; paywalled Oum2005 \
    is credited historically here). For finite hypergraphs and tree decompositions, proves \
    edge-induced running-intersection separation (Diestel2025 Lemma 12.3.1), connected subtree \
    centroids (via SimpleGraph.exists_weighted_tree_centroid), weighted 1/3–2/3 balanced bag \
    separators of size at most H.treewidth + 1, and dyadic 2^t-way balanced partitions with \
    kWayMatrixCutRankMax ≤ (2^t - 1) * (H.treewidth + 1) (paywalled RobertsonSeymour1986 and \
    CyganEtAl2015 §7.2 are credited historically here)."
