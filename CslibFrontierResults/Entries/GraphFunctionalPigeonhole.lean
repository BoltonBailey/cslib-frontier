/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphFunctionalPigeonhole

/-! # Collected results: polynomial calculus lower bounds for the functional pigeonhole principle
on expander graphs -/

register_result "polynomial-calculus-graph-functional-pigeonhole" where
  title := "Mikša–Nordström: polynomial calculus degree and size lower bounds for the functional \
    pigeonhole principle on bounded-left-degree boundary expanders"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 5.8; its proof applies Definition 4.9 (overlap) and Corollary 4.14 (the \
        degree criterion), and Theorem 2.3 for the size",
      locator := "J. ACM 71(6), Article 37, §5 Applications, printed pp. 37:38–37:39 (Theorem \
        5.8 and its proof); the construction of the clusters is equation (5.2); the formula \
        FPHP(G) is defined in §3.3 by the clauses (3.7a)–(3.7c), printed p. 37:16" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole_pcr,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole_pcr,
    Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_graphFunctionalPigeonhole
  ]
  corollaries := [
    Cslib.Logic.PL.PC.graphFPHPCluster_isCompatible,
    Cslib.Logic.PL.PC.graphFPHPCluster_isRespectful,
    Cslib.Logic.PL.PC.graphFPHPCluster_isBoundaryExpander,
    Cslib.Logic.PL.CNF.not_satisfiable_graphFunctionalPigeonhole
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-source-20564-miksa: \
    SOURCE PASS at 822c05a050, \
    https://github.com/cslib-community/cslib-frontier/pull/20564#pullrequestreview-6452622524, \
    against the author-hosted J. ACM 71(6), Article 37 (2024) (DOI 10.1145/3675668): the \
    clauses (3.7a)–(3.7c) on p. 37:16 and Theorem 5.8, equation (5.2) and their proof on pp. \
    37:38–37:39. The check's scope readings are recorded: the degree estimate loses one \
    integer degree against the source's strict bound; Corollary 4.14's variable-count premise \
    is not needed by the Lean cube criterion; the finite size estimate gives exponential size \
    for constant positive c, d, s/n and N ≤ d m = O(n), covering the source's m = n + 1 \
    application; the asymptotic corollary, graph existence and Theorem 5.9 are outside the \
    Lean declarations. The Lean respectfulness predicate has the correct polarity: the edge \
    assignment satisfies the pigeon clause and zeros its violation polynomial. The check \
    covers source fidelity; it does not replace code review or hosted Lean validation. Agent \
    review is not human review."
  scope := "DEVIATION FROM THE SOURCE: the degree bound is one degree weaker than Theorem 5.8's \
    (Corollary 4.14: every degree ≤ c s / (2 d) is excluded); here d (K + 1) ≤ c s / 2 \
    excludes degree K, so refutations have degree ≥ ⌊c s / (2 d)⌋ and not > c s / (2 d). It is \
    not a rounding of the same statement; it is the gap of expansion-pseudo-reduction, caused \
    by derivability on the cube working with degree K + 1, and is the same gap as the \
    library's d = 1 hypothesis. The size bounds are not affected (their constants are not \
    optimised). The formula FPHP(G) (CNF.graphFunctionalPigeonhole): a bipartite graph G : Fin \
    m → Fin n → Bool between m pigeons and n holes, one variable for each edge, the pigeon \
    clause of each pigeon over its neighbouring holes, the hole clauses of two distinct \
    pigeons sharing a neighbouring hole, and the functionality clauses of two distinct holes \
    of a pigeon. PC.RefutableInDegree and PC.size are taken for the clause polynomials \
    CNF.toBoolPolys together with the Boolean axioms (PC) or for CNF.toPCRPolys (PCR, twin \
    variables), over any field. Hypotheses: every pigeon has at most d ≥ 1 neighbours; every \
    set of at most s pigeons has at least c |J| unique-neighbour holes (the source's (s, \
    δ)-boundary expander, c = δ) with real s ≥ 1 and c. Degree: for every K with d (K + 1) ≤ c \
    s / 2 there is no refutation of degree at most K, so every refutation has degree at least \
    ⌊c s / (2 d)⌋ (see the deviation above). Size: if d D ≤ c s / 2, max d 2 + 2 ≤ D, 0 < m \
    and N bounds the number of edges, every PC refutation with the Boolean axioms has at least \
    exp((D - max d 2 - 2)² / (4 N)) monomials and every PCR refutation at least exp((D - max d \
    2 - 2)² / (8 N)) (PC.size, monomials counted per line), by the size-degree tradeoff \
    polynomial-calculus-size-degree. For d, c constant, s = γ n, N ≤ d m and m = O(n) this is \
    exp(Ω(n)), the source's second claim; with N = d m the bound is exp(Θ(s²/m)) in general; \
    the comparison m = n² (exp(O(1))) only illustrates this arithmetic and lies outside the \
    family of expanders with fixed c, d and s/n, as the source check notes. The source's \
    Theorem 5.8 does not bound the number m of pigeons separately: it divides by the number of \
    variables through Theorem 2.3 and applies the claim to graphs with n + 1 pigeons and n \
    holes, so it uses m = O(n) implicitly; this is an accepted reading here, with m kept \
    explicit in the theorems. The asymptotic form is not stated as a separate declaration. The \
    source assumes constant left degree and boundary expansion with n the number of holes; \
    here s, c, d and m are free parameters. The existence of such expanders is not part of \
    Theorem 5.8."
