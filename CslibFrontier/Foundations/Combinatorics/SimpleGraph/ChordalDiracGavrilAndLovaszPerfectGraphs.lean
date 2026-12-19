/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.Dirac
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.Gavril
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.LovaszPerfect
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs.PerfectClasses
public import CslibFrontier.Init

/-!
# Chordal Graphs (Dirac, Fulkerson–Gross, Gavril) and Perfect Graphs (Lovász, Gasparian)

Umbrella module re-exporting the zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of structural chordal and perfect graph theory atop
`SimpleGraph`, unified onto `Cslib.ForMathlib.SimpleGraph.IsChordal`,
`Cslib.ForMathlib.SimpleGraph.IsPerfectEliminationOrder`,
`Cslib.ForMathlib.SimpleGraph.IsPerfect`, `SimpleGraph.comparabilityGraph`,
`SimpleGraph.IsVertexSeparator`, and Mathlib's `SimpleGraph.cliqueNum`, `SimpleGraph.indepNum`,
`SimpleGraph.chromaticNumber`, and `SimpleGraph.cycleGraph`:

* `Dirac`: G. A. Dirac's (1961) minimal-vertex-separator clique characterization
  (`dirac_isChordal_iff_minSep_isClique`) and two-simplicial-vertices theorems
  (`dirac_two_nonadj_simplicial_in`, `dirac_two_simplicial_vertices`), together with
  D. R. Fulkerson and O. A. Gross's (1965) three-way perfect elimination ordering equivalence
  (`dirac_fulkerson_gross_chordal_iff`).
* `Gavril`: the Helly property for subtrees of a tree (`helly_subtrees_of_isTree`) and
  F. Gavril's (1974) subtree-intersection characterization of chordal graphs
  (`gavril_chordal_iff_subtree_intersection`).
* `LovaszPerfect`: L. Lovász's (1972) Replication Lemma (`lovasz_replication_isPerfect`),
  product-inequality characterization `|S| ≤ ω(G[S]) α(G[S])` (`lovasz_isPerfect_iff_card_le`,
  following G. S. Gasparian's 1996 pure-`ℚ` invertible `J - I` incidence proof), and Perfect
  Graph Theorem (`lovasz_perfect_graph_theorem`).
* `PerfectClasses`: perfection of chordal/co-chordal, bipartite/co-bipartite, and
  comparability/co-comparability graphs, S. Földes and P. L. Hammer's (1977) `{2 K_2, C_4, C_5}`-
  free split-graph characterization (`foldes_hammer_split_graph_iff`), integer interval graphs and
  asteroidal-triple separation (`intervalGraph_chordal_perfect_atFree_and_separation`), and exact
  invariants and imperfection of all odd holes and odd antiholes
  (`oddHole_and_oddAntihole_imperfect`).
-/

assert_not_exists Real
assert_not_exists Complex
