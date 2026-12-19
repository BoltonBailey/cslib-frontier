/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Main
import CslibFrontier.Algorithms.Lean.Simplex.HirschLowerBound

/-! # Disproof of the polynomial Hirsch conjecture and universal simplex pivot lower bound -/

register_result "polynomial-hirsch-disproof" where
  title := "Disproof of the polynomial Hirsch conjecture and superpolynomial face-move diameter"
  topic := "combinatorial optimization"
  sources := [
    { paper := OpenAI2026Hirsch, theorem := "Theorem 1.1",
      locator := "build/sections/introduction.tex lines 22–36 (thm:main) and \
        lean/ComparatorChallenges/Hirsch.lean lines 108–150, \
        openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6" }
  ]
  theorems := [
    Cslib.Polyhedra.Hirsch.main,
    Cslib.Polyhedra.Hirsch.theorem_1_1,
    Cslib.Polyhedra.Hirsch.not_polynomialHirsch
  ]
  corollaries := [
    Cslib.Polyhedra.Hirsch.main_regular,
    Cslib.Polyhedra.Hirsch.superpolynomial_graph_diameter,
    Cslib.Polyhedra.Hirsch.graph_diameter_beats_polynomials
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check PASS by f622_older_fidelity \
    (under edemaine) at commit 933a542b2119bbb3725ecb54df88185ec2fbfbcc against OpenAI2026Hirsch \
    Theorem 1.1 (pinned 57-page preprint PDF SHA-256 \
    82b49afafdb3f08ff435a41b69a80884969454d02496fe5a3119b08200088548, openai/math at \
    3344da59991ed94f9ba711217b29c1d760badfa6); \
    https://github.com/cslib-community/cslib-frontier/pull/18472#pullrequestreview-6426091194. \
    Agent review is not human review. This preprint is not peer reviewed."
  scope := "Unconditional proof of OpenAI2026Hirsch Theorem 1.1 (an AI-authored, unrefereed \
    preprint dated 24 November 2026; source revision 3344da59991ed94f9ba711217b29c1d760badfa6) \
    directly on Cslib.Polyhedra (RationalHPolytope, IsSimple, faceGraph, facetCount, dimension, \
    Objective.gap). Definitions match lean/ComparatorChallenges/Hirsch.lean lines 19–106 \
    one-to-one (Polytope -> RationalHPolytope, Simple -> IsSimple, graph -> faceGraph, IsFace -> \
    IsPolytopeFace, dim -> affineDim). main proves the endpoint distance bound dist (moves n) \
    obj.high obj.low (at least as strong as diameter); theorem_1_1 states Mathlib's undirected \
    graph diameter (faceGraph poly.body (moves n)).diam; not_polynomialHirsch negates \
    PolynomialHirsch on bounded simple rational polytopes with connected edge graphs (which is \
    stronger than negating the unrestricted conjecture)."

register_result "hirsch-prescribed-dimension-excess" where
  title := "Superpolynomial face-move distance for prescribed dimension and facet excess"
  topic := "combinatorial optimization"
  sources := [
    { paper := OpenAI2026Hirsch, theorem := "Theorem 1.2",
      locator := "build/sections/introduction.tex lines 49–58 (thm:excess) and \
        lean/ComparatorChallenges/Hirsch.lean lines 153–160, \
        openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6" }
  ]
  theorems := [Cslib.Polyhedra.Hirsch.theorem_1_2]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check PASS by f622_older_fidelity \
    (under edemaine) at commit 933a542b2119bbb3725ecb54df88185ec2fbfbcc against OpenAI2026Hirsch \
    Theorem 1.2 (pinned 57-page preprint PDF SHA-256 \
    82b49afafdb3f08ff435a41b69a80884969454d02496fe5a3119b08200088548, openai/math at \
    3344da59991ed94f9ba711217b29c1d760badfa6); \
    https://github.com/cslib-community/cslib-frontier/pull/18472#pullrequestreview-6426091194. \
    Agent review is not human review. This preprint is not peer reviewed."
  scope := "Unconditional proof of OpenAI2026Hirsch Theorem 1.2 (AI-authored, unrefereed \
    preprint dated 24 November 2026; source revision 3344da59991ed94f9ba711217b29c1d760badfa6) on \
    Cslib.Polyhedra. Matches build/sections/introduction.tex lines 49–58 (thm:excess) and \
    lean/ComparatorChallenges/Hirsch.lean lines 153–160 quantifier-for-quantifier: for all \
    a, b > 0 there exist c, delta > 0 and threshold such that for all d, excess with \
    threshold ≤ min d excess, some bounded simple rational d-polytope with connected edge graph \
    and exact facet count d + excess has two vertices at ⌊(min d excess)^delta⌋-move distance at \
    least c * excess * min (excess^a) (d^b)."

register_result "universal-simplex-pivot-lower-bound" where
  title := "Universal superpolynomial lower bound for all sound simplex pivoting rules"
  topic := "combinatorial optimization"
  original := true
  sources := []
  theorems := [Cslib.Algorithms.Lean.Simplex.universal_simplex_pivot_lower_bound]
  corollaries := [
    Cslib.Algorithms.Lean.Simplex.bland_superpolynomial_lower_bound,
    Cslib.Algorithms.Lean.Simplex.dantzig_superpolynomial_lower_bound
  ]
  review := .recorded
  scope := "Library-original corollary of OpenAI2026Hirsch Theorem 1.1 (applied via \
    Cslib.Polyhedra.Hirsch.main_regular at moves = 1, relying on that unrefereed preprint) \
    bridged onto Cslib.Algorithms.Lean.Simplex (Dictionary, slackDictionary, runWith, blandStep, \
    dantzigStep) by an exact rational affine reduction (PolytopeLP). Exhibits a single family \
    lp : ℕ → StandardLP of standard-form rational LPs (dim + ineqs = n, dim = n^{o(1)}, 0 < b, \
    compact real feasible polytope IsCompact (lp n).realFeasibleSet, coordinatewise-bounded \
    rational primal feasible region BddAbove (lp n).feasibleSet and dictionary feasible region \
    BddAbove (lp n).dict.feasibleSet, bounded objective, 0 < objRange) on which every feasible \
    pivot chain to an optimal dictionary, every sound pivoting rule (including Bland's and \
    Dantzig's rules), and every feasible pivot chain spanning at least n^{-α} of objRange \
    requires superpolynomially many pivots."
