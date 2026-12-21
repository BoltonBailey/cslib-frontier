/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Matroid.NashWilliamsAndRadoTransversal

/-!
# Frank weighted matroid intersection, Rado transversal duality, and Nash-Williams tree packing
and graph arboricity
-/

register_result "frank-weighted-matroid-intersection" where
  title := "Frank's pure-ℤ weighted two-matroid intersection weight-splitting and min–max duality"
  topic := "combinatorial optimization"
  sources := [
    { paper := Schrijver2017,
      theorem := "Theorems 10.15 (generalized via truncation to arbitrary cardinality k) and \
        10.16 (integer weight splitting for two-matroid intersection)",
      locator := "dict.pdf (March 23, 2017, SHA-256 771d9383), §10.7, pp. 195–197" }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.frank_card_weighted_matroid_intersection,
    Cslib.Combinatorics.MatroidDuality.frank_weighted_matroid_intersection,
    Cslib.Combinatorics.MatroidDuality.frank_maxWeight_eq_min_optSum
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Schrijver2017 (https://homepages.cwi.nl/~lex/files/dict.pdf, \
    March 23, 2017, SHA-256 771d9383, §10.7 Theorem 10.15 pp. 195–196 & Theorem 10.16 \
    pp. 196–197). Opened IsWeightOpt, IsCardWeightOpt, maxIndepWeight, and all three migrated \
    Mathlib Matroid theorems. Paywalled historical originals Frank1981, Edmonds1970, and \
    Schrijver2003 moved out of sources into scope."
  scope := "Mathlib matroids M₁ M₂ : Matroid E on an arbitrary type E with arbitrary ground sets \
    M₁.E, M₂.E, signed integer weights w : E → ℤ, and zero Real or LP dependencies. Under \
    (M₁.E ∩ M₂.E).Finite (allowing M₁.E and M₂.E individually to be infinite), proves \
    fixed-cardinality k weight splitting (assuming a common k-element independent set exists; \
    generalizing Theorem 10.15's common-basis case to arbitrary k via truncation) and \
    unconstrained integer weight splitting w = w₁ + w₂ simultaneously certifying M₁- and \
    M₂-optimality of a common independent set I; under [M₁.Finite] [M₂.Finite], proves strong \
    integer min–max duality \
    max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂). \
    Historical credit: Frank1981, Edmonds1970, and Schrijver2003 (paywalled, not inspected \
    directly)."

register_result "rado-transversal-duality" where
  title := "Rado's matroid transversal theorem, Rado–Ore defect min–max, and weighted potential \
    duality"
  topic := "combinatorics"
  sources := [
    { paper := Schrijver2017,
      theorem := "Exercise 10.26 (Rado's theorem; with supporting Theorems 10.9 and 10.16 for \
        defect min–max and weighted duality)",
      locator := "dict.pdf (March 23, 2017, SHA-256 771d9383), §10.5, p. 188 (Exercise 10.26, \
        Theorem 10.9) and §10.7, pp. 196–197 (Theorem 10.16)" }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.rado_partial_transversal_minmax,
    Cslib.Combinatorics.MatroidDuality.rado_transversal_iff,
    Cslib.Combinatorics.MatroidDuality.rado_weighted_transversal_duality
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Schrijver2017 (https://homepages.cwi.nl/~lex/files/dict.pdf, \
    March 23, 2017, SHA-256 771d9383: §10.5 Exercise 10.26 & Theorem 10.9 p. 188; §10.7 \
    weight-splitting Theorem 10.16 pp. 196–197). Opened \
    rado_partial_transversal_minmax, rado_transversal_iff, rado_weighted_transversal_duality, \
    and maxIndepWeight. Paywalled historical originals Rado1942, Ore1955, Frank1981, and \
    Schrijver2003 moved out of sources into scope."
  scope := "Mathlib matroid M : Matroid E (arbitrary type E and arbitrary ground set M.E), finite \
    index type ι ([Fintype ι] for min–max and weighted duality, [Finite ι] for Rado's iff), family \
    A : ι → Finset E, and signed integer incidence weights w : ι → E → ℤ. Proves the Rado–Ore \
    partial-transversal defect min–max identity \
    max |J| = min_{K ⊆ ι} (M.eRk (⋃ i ∈ K, A i) + (|ι| - |K|)) in ℕ∞, Rado's exact full \
    transversal iff (∀ J, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, A i)), and (for [M.Finite]) weak + \
    strong pure-ℤ weighted transversal potential duality against p ≥ 0 and u with \
    w i e ≤ p i + u e on e ∈ A i. Schrijver2017 Exercise 10.26 (p. 188) states \
    rado_transversal_iff directly, while the defect min–max and weighted potential duality follow \
    via Edmonds's Theorem 10.9 (p. 188) and weight-splitting Theorem 10.16 (pp. 196–197). \
    Historical credit: Rado1942, Ore1955, Frank1981, and Schrijver2003 (paywalled, not inspected \
    directly)."

register_result "nash-williams-spanning-tree-packing" where
  title := "Simple-graph case of the Nash-Williams–Tutte edge-disjoint spanning-tree packing \
    theorem and 2k-edge-connected corollary"
  topic := "combinatorics"
  sources := [
    { paper := Edmonds1965Lehman,
      theorem := "Theorem 2",
      locator := "J. Res. NBS 69B (1965), Section 2.2, p. 74" }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.nash_williams_spanning_tree_packing_iff,
    Cslib.Combinatorics.MatroidDuality.tutte_nash_williams_of_two_mul_edgeCut_le
  ]
  corollaries := [
    Cslib.Combinatorics.MatroidDuality.spanning_tree_packing_completeGraph_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    Edmonds1965Lehman NIST PDF (SHA-256 58a51bc6); not human review. The unverified \
    NashWilliams1961 and Tutte1961 citations were moved to scope as historical credit."
  scope := "Finite nonempty simple graphs G : SimpleGraph V ([Fintype V] [DecidableEq V] \
    [Nonempty V] [DecidableRel G.Adj]) and k : ℕ. Characterizes k pairwise edge-disjoint spanning \
    trees of G via partitionCrossEdges G P ≥ k * (P.parts.card - 1) over all \
    P : Finpartition (Finset.univ : Finset V), deduces k edge-disjoint spanning trees when every \
    proper nonempty cut has at least 2k edges, and evaluates the exact packing threshold k ≤ n / 2 \
    for K_n (n ≥ 2). Multigraphs are not modeled: this is the simple-graph case of the theorem, \
    whose multigraph (and graphic-matroid) statement remains open (#12271). Historical credit: \
    NashWilliams1961 and Tutte1961 (not inspected directly)."

register_result "nash-williams-arboricity" where
  title := "Nash-Williams exact graph arboricity theorem and closed forms for complete, complete \
    bipartite, and planar-density graphs"
  topic := "combinatorics"
  sources := [
    { paper := Schrijver2017,
      theorem := "Exercise 10.29 (simple-graph specialization of Nash-Williams forest-partition / \
        arboricity theorem)",
      locator := "dict.pdf (March 23, 2017, SHA-256 771d9383), §10.5, p. 189" }
  ]
  theorems := [
    Cslib.Combinatorics.MatroidDuality.nash_williams_arboricity_iff,
    Cslib.Combinatorics.MatroidDuality.graphArboricity_le_iff
  ]
  corollaries := [
    Cslib.Combinatorics.MatroidDuality.graphArboricity_completeGraph,
    Cslib.Combinatorics.MatroidDuality.graphArboricity_completeBipartiteGraph,
    Cslib.Combinatorics.MatroidDuality.graphArboricity_le_three_of_planar_density
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Schrijver2017 (https://homepages.cwi.nl/~lex/files/dict.pdf, \
    March 23, 2017, SHA-256 771d9383, §10.5 Exercise 10.29, p. 189). Opened graphArboricity, \
    nash_williams_arboricity_iff, graphArboricity_le_iff, and all three closed-form \
    corollaries. Paywalled original NashWilliams1964 moved out of sources into scope."
  scope := "Finite simple graphs G : SimpleGraph V ([Fintype V] [DecidableEq V] \
    [DecidableRel G.Adj]). Characterizes edge-disjoint decomposition into k acyclic subgraphs \
    (forests) by (inducedEdgeFinset G S).card ≤ k * (S.card - 1) for every S : Finset V with \
    2 ≤ S.card, defines computable graphArboricity G as the ceiling supremum over such S, and \
    evaluates graphArboricity K_n = (n + 1) / 2 (n ≥ 2), graphArboricity K_{m,n} = \
    (m * n + m + n - 2) / (m + n - 1) (m, n ≥ 1), and graphArboricity G ≤ 3 whenever every \
    S with |S| ≥ 3 has at most 3|S| - 6 induced edges (closed-form corollaries are immediate \
    applications proved in this library). Multigraphs are not modeled (simple graphs only). \
    Historical credit: NashWilliams1964 (paywalled, not inspected directly)."
