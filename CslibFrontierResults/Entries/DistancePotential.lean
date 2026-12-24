/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.Closure
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential

/-! # Shortest distances and feasible potentials -/

register_result "shortest-distance-potential-duality" where
  title := "The shortest distance is the greatest difference of a feasible potential"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Theorem 8.2, and a variant of Theorem 8.3",
      locator := "Chapter 8, p. 107; Section 8.2, p. 108" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.IsShortestDistanceMatrix.isGreatest_sub
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.exists_isShortestDistanceMatrix_iff,
    Cslib.Algorithms.ShortestPaths.exists_isShortestDistanceMatrix_iff_walkWeight_nonneg
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit c27d32e0a44996dd75a00f46d0f1f82c84d1445e, \
    recorded on #22067 \
    (https://github.com/cslib-community/cslib-frontier/pull/22067#issuecomment-8043727866). \
    It read Schrijver, pp. 107-108, as page images, and compared the definitions and \
    the statements with the source. It did not review the proofs. The first corollary was \
    generalized from groups to monoids and the second was listed later; another such agent \
    compared both with the source on 2026-12-24 at commit \
    8433d1ccc2cc0195413681bdf72db5e079fd6182, recorded on #22102 \
    (https://github.com/cslib-community/cslib-frontier/pull/22102#issuecomment-8046229161)."
  scope := "A finite weighted graph is a matrix over WithTop G, for a linearly ordered \
    commutative group G (the source uses the reals), without parallel arcs. With the integers as \
    G, the potentials are integral. Potentials meet all arcs of the graph; in the source they \
    only have to meet the arcs on walks between the two vertices. The statement of Theorem 8.3 \
    does not repeat the assumption of the chapter that no directed circuit has negative length, \
    which is needed for a potential to exist. Here the whole graph has none, because it has \
    shortest distances. The first corollary is Theorem 8.2 with the existence of shortest \
    distances in place of that condition. The second says that these exist if and only if no \
    closed walk has negative length. For the first, G may be a linearly ordered cancellative \
    commutative monoid, and the second does not need cancellation. The distance is finite: if \
    there is no walk and G is nontrivial, then the differences are unbounded, by \
    IsDistanceMatrix.exists_isFeasiblePotential_add_le."
