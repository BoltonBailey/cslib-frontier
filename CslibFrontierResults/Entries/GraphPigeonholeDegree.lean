/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphPigeonholeDegree

/-! # Collected results: polynomial calculus degree lower bounds for the graph pigeonhole
principles with slack -/

register_result "polynomial-calculus-graph-pigeonhole-degree" where
  title := "Mikša–Nordström: a polynomial calculus degree lower bound for the graph pigeonhole \
    principle and its onto version on boundary expanders with additive slack, after Theorem 5.4"
  topic := "proof complexity"
  original := true
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 5.4 (with Definition 4.8 and Theorem 4.11 for the slack)",
      locator := "J. ACM 71(6), Article 37, §5 Applications, printed pp. 37:36–37:37 (Theorem \
        5.4 and its proof sketch)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole_dual,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole_dual,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole_pcr,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole_pcr
  ]
  corollaries := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_isCompatible,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_isRespectful,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_isSlackExpander,
    Cslib.Logic.PL.PC.graphPigeonholeCluster_one_notMem_ideal,
    Cslib.Logic.PL.CNF.not_satisfiable_graphOntoPigeonhole
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statement with the text of the J. ACM version of Theorem 5.4 and its proof sketch (the \
    sets V_v of the holes, the respectful assignment putting the pigeon u in the hole v, the \
    satisfiability of small subformulas by a matching with some pigeons in several holes), and \
    did not check the proof of Theorem 4.11 beyond the generalisation recorded in \
    expansion-pseudo-reduction-slack."
  scope := "INDEPENDENT FORMULATION AFTER THEOREM 5.4; the source is background only, and its \
    exact endpoint is not covered (it stays open in #20938). SOURCE: Theorem 5.4 states, for a \
    bipartite graph G = (U ∪ V, E) with |U| = n, |V| = n - 1, no isolated vertex in V, and \
    constants δ > 0, ξ ≥ 0 such that every U' ⊆ U with |U'| ≤ s can be matched into V and has \
    |∂(U')| ≥ δ|U'| - ξ, that every polynomial calculus refutation of Onto-PHP(G) has degree > δ s \
    / 2 - ξ. LEAN: for a bipartite graph G : Fin m → Fin n → Bool, real s ≥ 1 and c, ξ, such that \
    every set J of at most s pigeons has c |J| ≤ |∂J| + ξ boundary holes (holes with exactly one \
    neighbour in J) and can be matched into the holes (a map injective on J along edges), and K + \
    1 + ξ ≤ c s / 2, no refutation has degree at most K. GAP, on one scale: with B = c s / 2 - ξ, \
    Lean proves that every refutation has formal degree ≥ ⌊B⌋. The source proves that every \
    refutation has multilinear degree > B, that is ≥ ⌊B⌋ + 1, and the multilinear degree of a \
    refutation is at most its formal degree (reducing modulo the Boolean axioms does not raise \
    degree), so the source also gives formal degree ≥ ⌊B⌋ + 1. The Lean bound is one degree \
    weaker; this is the gap of expansion-pseudo-reduction-slack, caused by derivability on the \
    cube working with degree K + 1. EXPANSION: Definition 4.8 counts the respectful boundary of J \
    and separately requires every right variable set to respect the background; Lean's hypothesis \
    counts the ordinary boundary (the slack expander), and that every edge has a respectful \
    assignment is proved for these formulas (graphPigeonholeCluster_isRespectful), which makes the \
    ordinary boundary the respectful one. The graph sizes |U| = n and |V| = n - 1 (which make the \
    formula unsatisfiable) are not used, and PHP(G) needs no isolated-hole hypothesis; Onto-PHP(G) \
    needs no isolated hole, as in the source. The theorems are stated for PHP(G) \
    (CNF.graphPigeonhole) as well as for Onto-PHP(G) (CNF.graphOntoPigeonhole), one variable for \
    each edge. ENCODING: the headline theorems take the clause polynomials in the source's \
    equation (2.2), where 1 means false (CNF.toDualBoolPolys), together with the Boolean axioms, \
    over any field; the statements for CNF.toBoolPolys (1 means true) are corollaries, from which \
    they follow by PC.refutableInDegree_toDualBoolPolys_iff (X v ↦ 1 - X v preserves degrees). \
    PROOF SYSTEM: the theorems are about the formal system of Definition 2.2 (PC.IsProof), whereas \
    the source works with multilinear polynomials from p. 37:8 (see GAP for the comparison). PCR: \
    the source remarks (p. 37:7) that the degree of refuting a CNF formula is the same in PC and \
    in PCR, so its Deg applies to both; the separate PCR statements (twin variables, \
    CNF.toPCRPolys) are this library's, with the same one-degree gap. Checked instance (an example \
    in the module, with positive slack): the 2^64 vertices of the hypercube and one twin of the \
    vertex 0 as pigeons, and the vertices other than 0 as holes (so Onto-PHP is unsatisfiable, \
    CNF.not_satisfiable_graphOntoPigeonhole); every vertex has 63 or 64 holes and two vertices \
    have at most two holes in common, so every set of at most 16 pigeons has at least 32 |J| - 96 \
    boundary holes and is matched by Hall's theorem (s = 16, c = 32, ξ = 96), while the two twin \
    pigeons have no boundary hole, so slack is necessary; the conclusion is that no refutation \
    over ZMod 2 has degree at most 65, which is the largest clause width of the formula (the onto \
    clause of a hole next to the vertex 0 has 65 literals: its 64 cube neighbours and the twin). \
    The size lower bound for these formulas is not stated here."
