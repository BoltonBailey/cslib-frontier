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
        FPHP(G) is defined in §3.3 by the clauses (3.7a)–(3.7c), printed p. 37:16; the encodings \
        of clauses as polynomials are §2.1, equations (2.2) and (2.3), printed p. 37:6" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole_dual,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole_dual,
    Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole_dual,
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole_pcr,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole_pcr,
    Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_graphFunctionalPigeonhole
  ]
  corollaries := [
    Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole,
    Cslib.Logic.PL.PC.graphFPHPCluster_isCompatible,
    Cslib.Logic.PL.PC.graphFPHPCluster_isRespectful,
    Cslib.Logic.PL.PC.graphFPHPCluster_isBoundaryExpander,
    Cslib.Logic.PL.CNF.not_satisfiable_graphFunctionalPigeonhole
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source checks. (1) \
    codex-source-20564-miksa: SOURCE PASS at 822c05a050 \
    (https://github.com/cslib-community/cslib-frontier/pull/20564#pullrequestreview-6452622524) \
    covered the statements of this entry as first registered, in which the PC statements were \
    for CNF.toBoolPolys (1 means true). (2) codex-edemaine-source-20723: SOURCE PASS at \
    ca4e0630568903ba4ac55a13b032c8c43eb4d114 \
    (https://github.com/cslib-community/cslib-frontier/pull/20723#issuecomment-7948942944) \
    covered the three PC statements with the suffix _dual, in the encoding of the source \
    (equation (2.2), p. 37:6, 1 means false), against the final J. ACM version: model and \
    resources, the encodings (2.2)-(2.3) and (3.7a)-(3.7c), the parameters, the boundary case m \
    = 0, and the stated degree deviation. The equations (2.2) and (2.3) and the Theorem 5.8 text \
    were also verified for the complete-FPHP entry \
    polynomial-calculus-functional-pigeonhole-cnf-size by \
    https://github.com/cslib-community/cslib-frontier/pull/20607#issuecomment-7944011411. Agent \
    review is not human review."
  scope := "DEVIATION FROM THE SOURCE: the degree bound is one degree weaker than Theorem 5.8's \
    (Corollary 4.14: every degree ≤ c s / (2 d) is excluded); here d (K + 1) ≤ c s / 2 excludes \
    degree K, so refutations have degree ≥ ⌊c s / (2 d)⌋ and not > c s / (2 d). It is not a \
    rounding of the same statement; it is the gap of expansion-pseudo-reduction, caused by \
    derivability on the cube working with degree K + 1, and is the same gap as the library's d = \
    1 hypothesis. The size bounds are not affected (their constants are not optimised). The \
    formula FPHP(G) (CNF.graphFunctionalPigeonhole): a bipartite graph G : Fin m → Fin n → Bool \
    between m pigeons and n holes, one variable for each edge, the pigeon clause of each pigeon \
    over its neighbouring holes, the hole clauses of two distinct pigeons sharing a neighbouring \
    hole, and the functionality clauses of two distinct holes of a pigeon. Encodings (the \
    source's equations (2.2) and (2.3), p. 37:6): in the PC theorems with the suffix _dual, \
    PC.RefutableInDegree and PC.size are taken for the clause polynomials CNF.toDualBoolPolys, \
    the encoding of the source in which 1 means false and a pigeon clause is the single monomial \
    ∏ x, together with the Boolean axioms; in the PCR theorems they are taken for CNF.toPCRPolys \
    (twin variables), over any field. The three corollaries of the same names without the suffix \
    are for CNF.toBoolPolys (1 means true), which is not the encoding of the source: the degree \
    bound is the same statement, since the substitution X ↦ 1 − X exchanges the two systems and \
    preserves degrees, but the size bound for toBoolPolys is a separate statement, not a claim \
    of the source, and it does not follow from the one in the encoding of the source or \
    conversely, because the substitution does not preserve the number of monomials of a proof \
    line (the constant left degree bounds the sizes of the inputs only), so no size comparison \
    for whole refutations follows from it. Hypotheses: every pigeon has at most d ≥ 1 \
    neighbours; every set of at most s pigeons has at least c |J| unique-neighbour holes (the \
    source's (s, δ)-boundary expander, c = δ) with real s ≥ 1 and c. Degree: for every K with d \
    (K + 1) ≤ c s / 2 there is no refutation of degree at most K, so every refutation has degree \
    at least ⌊c s / (2 d)⌋ (see the deviation above). Size: if d D ≤ c s / 2, max d 2 + 2 ≤ D \
    and N bounds the number of edges, every PC refutation (of CNF.toDualBoolPolys with the \
    Boolean axioms) has at least exp((D - max d 2 - 2)² / (4 N)) monomials (no hypothesis 0 < m: \
    for m = 0 the inputs are empty and there is no refutation), and, if also 0 < m (a hypothesis \
    of the PCR theorem only), every PCR refutation has at least exp((D - max d 2 - 2)² / (8 N)) \
    (PC.size, monomials counted per line), by the size-degree tradeoff \
    polynomial-calculus-size-degree. For d, c constant, s = γ n, N ≤ d m and m = O(n) this is \
    exp(Ω(n)), the source's second claim. With N = d m, D the largest integer with d D ≤ c s / \
    2, and s large enough that D ≥ 2 (max d 2 + 2), the size bound is at least exp(D² / (16 d \
    m)), which for fixed positive c and d is exp(Ω(s²/m)); it is a lower bound, not a Θ \
    statement. With m = n² and s = γ n the exponent stays bounded, so no exponential bound \
    follows: this only illustrates the arithmetic and lies outside the family of expanders with \
    fixed c, d and s/n, as the source check notes. The source's Theorem 5.8 does not bound the \
    number m of pigeons separately: it divides by the number of variables through Theorem 2.3 \
    and applies the claim to graphs with n + 1 pigeons and n holes, so it uses m = O(n) \
    implicitly; this is an accepted reading here, with m kept explicit in the theorems. The \
    asymptotic form is not stated as a separate declaration. The source assumes constant left \
    degree and boundary expansion with n the number of holes; here s, c, d and m are free \
    parameters. The existence of such expanders is not part of Theorem 5.8. A checked example in \
    FunctionalPigeonholeSize.lean (the module of the size bounds for the complete formula) \
    applies the PC size bound in the encoding of the source to the left-degree-3 boundary \
    expander on 2^53 + 1 pigeons and 2^53 holes over ℚ, with a refutation and a positive \
    exponent."
