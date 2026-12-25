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
      theorem := "Theorems 1 and 2, and the number of arcs in Lemma 5",
      locator := "Section 2, pp. 132-134" },
    { paper := Sou2017, theorem := "Theorems 1 and 4",
      locator := "Sections 3.1 and 4.2, arXiv version" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.isGreatest_linkMatrix,
    Cslib.Algorithms.ShortestPaths.isLeast_ncard_isShortestDistanceMatrix,
    Cslib.Algorithms.ShortestPaths.isShortestDistanceMatrix_and_ncard_le_iff,
    Cslib.Algorithms.ShortestPaths.isLeast_covBy_reflTransGen_iff_le,
    Cslib.Algorithms.ShortestPaths.isLeast_ncard_reflTransGen_iff_le,
    Cslib.Algorithms.ShortestPaths.reflTransGen_iff_le_and_ncard_le_iff
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.isShortestDistanceMatrix_iff_of_forall_eq,
    Cslib.Algorithms.ShortestPaths.isFeasiblePotential_iff_iff_isShortestDistanceMatrix,
    Cslib.Algorithms.TemporalNetworks.isGreatest_linkMatrix_of_isFeasiblePotential_iff,
    Cslib.Algorithms.TemporalNetworks.isLeast_ncard_of_isFeasiblePotential_iff,
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_iff_and_ncard_le_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 6849e0cc656dca69ea136dea4aea2647a647a96e, \
    recorded on #22214 \
    (https://github.com/cslib-community/cslib-frontier/pull/22214#issuecomment-8052044845). \
    It covers all theorems listed here. For Sou's paper the arXiv version was checked, not \
    the journal version."
  scope := "A finite weighted graph is a matrix over WithTop G, for a linearly ordered \
    cancellative commutative monoid G, without parallel arcs. New arcs can be used. Without closed \
    walks of weight 0 between different points, one graph with the given shortest \
    distances is contained in all others. Theorem 1 of Aho, Garey and Ullman is the case \
    of an acyclic graph without weights, stated here for a finite partial order, and \
    Theorem 1 of Sou finds this graph as a part of a given one. In general the \
    graphs with the fewest arcs are those with a cycle through each class of several points \
    at fixed distances, one arc for each needed pair of classes, and the distances as \
    weights. Their number of arcs is given as well. The last two main theorems are the \
    number of arcs and the description of all smallest graphs without weights (Theorem 2 of \
    Aho, Garey and Ullman), for a finite preorder. Orders stand for the reachability of a graph, \
    where each point reaches itself. Paths in that source have at least one arc, so it \
    also keeps the loops of an acyclic graph, and in general each loop at a point that \
    is alone in its class; its numbers are larger by the number of these loops. The \
    corollaries on feasible potentials are about the schedules of temporal networks, for \
    a graph that has one and a nontrivial ordered group G. The last of them corresponds to \
    Theorem 4 of Sou with its notion of equivalence: two systems are equivalent if they have \
    the same solutions. \
    Running times are not covered."
