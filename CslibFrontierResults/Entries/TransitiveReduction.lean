-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Algorithms.ShortestPaths.TransitiveReduction
import CslibFrontier.Algorithms.TemporalNetworks.SmallestNetwork

/-! # Transitive reduction of weighted graphs -/

register_result "weighted-transitive-reduction" where
  title := "The fewest arcs with given reachability or shortest distances"
  topic := "graph algorithms"
  sources := [
    { paper := AhoGareyUllman1972,
      theorem := "Theorem 1, and the number of arcs for Theorem 2 (Lemma 5)",
      locator := "Section 2, pp. 132 and 134" },
    { paper := Sou2017, theorem := "Theorem 1, and the number of arcs for Theorem 4",
      locator := "Sections 3.1 and 4.2, arXiv version" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.isGreatest_linkMatrix,
    Cslib.Algorithms.ShortestPaths.isLeast_ncard_isShortestDistanceMatrix,
    Cslib.Algorithms.ShortestPaths.isLeast_covBy_reflTransGen_iff_le,
    Cslib.Algorithms.ShortestPaths.isLeast_ncard_reflTransGen_iff_le
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.isShortestDistanceMatrix_iff_of_forall_eq,
    Cslib.Algorithms.ShortestPaths.isFeasiblePotential_iff_iff_isShortestDistanceMatrix,
    Cslib.Algorithms.TemporalNetworks.isGreatest_linkMatrix_of_isFeasiblePotential_iff,
    Cslib.Algorithms.TemporalNetworks.isLeast_ncard_of_isFeasiblePotential_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 3758b1ae66e5d367015210d156faf510b3c82f4f, \
    recorded on #21947 \
    (https://github.com/cslib-community/cslib-frontier/pull/21947#issuecomment-8034097979). \
    For Sou's paper the arXiv version was checked, not the journal version."
  scope := "A finite weighted graph is a matrix over WithTop G, for a linearly ordered \
    cancellative commutative monoid G, without parallel arcs. New arcs can be used. Without closed \
    walks of weight 0 between different points, one graph with the given shortest \
    distances is contained in all others. Theorem 1 of Aho, Garey and Ullman is the case \
    of an acyclic graph without weights, stated here for a finite partial order, and \
    Theorem 1 of Sou finds this graph as a part of a given one. In general only the \
    number of arcs is proved: a cycle through each class of several points at fixed \
    distances, and one arc for each needed pair of classes. The descriptions of all \
    smallest graphs in Theorem 2 of Aho, Garey and Ullman and in Theorem 4 of Sou are \
    not covered. The last main theorem is the number of arcs for Theorem 2 of Aho, Garey \
    and Ullman, for a finite preorder. Orders stand for the reachability of a graph, \
    where each point reaches itself. Paths in that source have at least one arc, so it \
    also keeps the loops of an acyclic graph, and in general each loop at a point that \
    is alone in its class; its numbers are larger by the number of these loops. The \
    corollaries on feasible potentials are about the schedules of temporal networks, for \
    a graph that has one and a nontrivial ordered group G. Running times are not covered."
