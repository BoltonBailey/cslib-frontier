/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Expander.LargeGirth
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SubsetCardinality

/-! # Collected results: polynomial calculus lower bounds for subset cardinality formulas -/

register_result "polynomial-calculus-subset-cardinality" where
  title := "Mikša–Nordström: polynomial calculus degree and size lower bounds for subset \
    cardinality formulas over 4-regular bipartite expanders with one extra edge (Theorem 5.7)"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Definition 5.5 and Theorem 5.7",
      locator := "J. ACM 71(6), Article 37, §5 Applications; Definition 5.5 (subset cardinality \
        formulas) and Definition 5.6 (bipartite expanders) on p. 37:37, Theorem 5.7 with its \
        proof on p. 37:38; the arXiv version 1505.01358v1 numbers them Definitions 4.6 and 4.7 \
        and Theorem 4.8, p. 19" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_subsetCardinality,
    Cslib.Logic.PL.PC.not_refutableInDegree_subsetCardinality_dual,
    Cslib.Logic.PL.PC.not_refutableInDegree_subsetCardinality_pcr,
    Cslib.Logic.PL.PC.exp_le_size_of_isProof_subsetCardinality,
    Cslib.Logic.PL.PC.exp_le_size_of_isProof_subsetCardinality_pcr,
    Cslib.Logic.PL.PC.exp_le_size_of_isProof_subsetCardinality_linear
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.not_satisfiable_subsetCardinality,
    Cslib.Logic.PL.CNF.not_satisfiable_subsetCardinality_addEdge,
    Cslib.Bipartite.exists_isBiregular_isVertexExpander
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-subset-cardinality-source-21563. Outside-fleet source check: \
    https://github.com/cslib-community/cslib-frontier/pull/21563#issuecomment-8013881411 \
    Source pass: \
    https://github.com/cslib-community/cslib-frontier/pull/21563#pullrequestreview-6488853912 \
    Audit baseline commit 21966490b817. Checked against the J. ACM version (the PDF as served \
    from jakobnordstrom.se, 43 pp., SHA-256 \
    b9b0468a85bc4d1985060d1b1a9d0bf542cded98b555dd433dc7c4f54ebc44e4): Definitions 5.5 and 5.6 \
    on p. 37:37, Theorem 5.7 and its proof on p. 37:38. The arXiv version 1505.01358v1 numbers \
    these statements Definitions 4.6 and 4.7 and Theorem 4.8 (p. 19)."
  scope := "SOURCE: Theorem 5.7 states that for a 4-regular bipartite (κ n, 5/2 + δ)-expander G \
    on n + n vertices with constants κ, δ > 0, and G' obtained by adding an edge between two \
    unconnected vertices, refuting SC(G') needs polynomial calculus degree Ω(n) and hence PCR \
    size exp(Ω(n)). LEAN: for a 4-biregular G in which every set of at most s left vertices has \
    at least (5/2 + δ)|S| neighbours, no refutation of SC(G') has degree at most K when max(K, 3) \
    + 2 ≤ δ s, over any field, in PC (1 read as true or, as in the source's equation (2.2), as \
    false) and in PCR; every PC refutation has at least exp((D - 5)² / (4(4n + 1))) monomials and \
    every PCR refutation at least exp((D - 5)² / (4(8n + 2))) when 5 ≤ D and D + 1 ≤ δ s; and \
    with s = ⌊κ n⌋, 1 ≤ κ n and 17 ≤ δ κ n, every PCR refutation has at least exp((δ κ)² n / \
    160) monomials. The degree estimate is one degree weaker than what the source's Theorem 4.11 \
    would give (the gap of expansion-pseudo-reduction-slack), which does not change the Ω(n) of \
    Theorem 5.7. The source takes a perfect matching, sets it and the added edge to true and the \
    other edges at the degree-5 right vertex to false, and reduces to graph pigeonhole formulas; \
    Lean follows this, deriving the remaining three-literal hole clauses, which are weakenings, \
    from the binary hole clauses. The existence of expanders with linear-size expansion, which \
    the source obtains by 'straightforward calculations', is not formalized. NON-VACUITY: for \
    every d and s there is a d-regular bipartite graph whose sets of at most s left vertices \
    expand by d - 1 (Cslib.Bipartite.exists_isBiregular_isVertexExpander, from permutations of \
    a ball of the free group), so the hypotheses hold with δ = 1/2 and s = 34, and the module's \
    example applies the statements to one such graph: no refutation over ZMod 2 has degree at \
    most 3, the clause width, and the PC, PCR and linear-form size bounds (with D = 6 and \
    κ = 34/n) give lower bounds above one monomial. The expansion of these graphs is proved \
    only for sets up to the stated s, and nothing is claimed about sets of linear size."
