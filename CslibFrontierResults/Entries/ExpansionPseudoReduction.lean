/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction

/-! # Collected results: the expansion pseudo-reduction operator -/

register_result "expansion-pseudo-reduction" where
  title := "Alekseev et al. after Mikša–Nordström: the expansion operator is a pseudo-reduction \
    operator"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Proposition 5.1, Definition 5.2, Lemma 5.3 and equation (13)",
      locator := "ECCC TR26-316, Section 5.1 (pp. 37–39)" },
    { paper := MiksaNordstrom2024,
      theorem := "Fact 3.11, Observation 3.13, Lemmas 3.23–3.27 and the proof of Theorem 3.8; \
        for overlapping clusters, Definition 4.9 (overlap), Definition 4.26 (the graph reduction \
        operator) and Lemmas 4.31 and 4.33, used at zero slack with every edge respectful, and \
        Corollary 4.14 as the comparison for the weaker cube-model degree corollary",
      locator := "Section 3, numbering of the arXiv version 1505.01358; Section 4, J. ACM 71(6), \
        Art. 37, 2024 (printed page 37:22 for Definition 4.9, 37:23 for Corollary 4.14, 37:27 \
        for Definition 4.26, 37:30 for Lemmas 4.31 and 4.33)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.ClusteredAxioms.boundary_support_subset,
    Cslib.Logic.PL.PC.ClusteredAxioms.card_support_le,
    Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_monomial,
    Cslib.Logic.PL.PC.ClusteredAxioms.isPseudoReduction_expansionOperator,
    Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_mem_lowDegree_of_sub_mem,
    Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_monomial_eq_self,
    Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_one
  ]
  corollaries := [
    Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo,
    Cslib.BitString.isCompl_standardSpan,
    Cslib.BitString.normalForm_eq_of_sub_mem,
    Cslib.BitString.normalForm_mul_normalForm,
    Cslib.BitString.normalForm_mem_lowDegree,
    Cslib.Logic.PL.PC.ClusteredAxioms.touched_subset_of_repr_normalForm,
    Cslib.Logic.PL.PC.ClusteredAxioms.normalForm_ideal_eq,
    Cslib.Logic.PL.PC.ClusteredAxioms.support_subset_support,
    Cslib.Logic.PL.PC.ClusteredAxioms.support_biUnion_clusters,
    Cslib.Logic.PL.PC.ClusteredAxioms.reduction_mul_reduction_monomial
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source delta check by \
    codex-edemaine-source-20527: PASS at f8c976b953, \
    https://github.com/cslib-community/cslib-frontier/pull/20527#issuecomment-7933729886, \
    against ECCC TR26-316 (10 November 2026) Section 5.1 (printed pp. 37–39) and \
    Mikša–Nordström, J. ACM 71(6), Art. 37 (2024): Definition 4.9 (p. 37:22), Corollary 4.14 \
    (p. 37:23), Definition 4.26 (p. 37:27) and Lemmas 4.31 and 4.33 (p. 37:30–37:31); the \
    Section 3 numbering is that of arXiv:1505.01358v1. The check's scope corrections are \
    applied: Corollary 4.14 is the comparison for the weaker cube-model corollary, Definition \
    4.26 and Lemmas 4.31 and 4.33 are used at zero slack with every edge respectful, and the \
    zero-overlap branch of Lemma 5.3 only certifies the kernel conditions. Changes from the \
    report: overlapping right clusters (hypothesis ℓ (K + 1) ≤ cs/2; the conclusion, degree ≥ \
    ⌊cs/(2ℓ)⌋, is one degree weaker than Mikša–Nordström's Corollary 4.14, > cs/(2ℓ), the same \
    one-degree gap that the report's hypothesis K + 1 ≤ cs/2 has for ℓ = 1, explained in the \
    module documentation of ExpansionReduction), unifying AdmissibleOrder, splitting the \
    locality hypothesis into IsCompatible, deriving c > 0 in Lemma 5.3, and dropping the width \
    bound on axioms and the expansion hypothesis of the boundary part of Proposition 5.1. The \
    journal's additive-slack theorem and the report's Lemma 5.5 are outside the check. \
    TR26-316 is a preprint that is not peer reviewed. Agent review is not human review."
  scope := "Functions on the cube {0,1}^V for a finite type V, over any field (the report works \
    over F₂), with a total order on the squarefree monomials that compares degrees first and \
    is kept by multiplying by a monomial on other variables (BitString.AdmissibleOrder; the \
    graded order shows one exists). Normal forms modulo any ideal (BitString.normalForm) are \
    the projection onto the span of the standard monomials along the ideal, which is a \
    complement (Fact 3.11, stated without proof in arXiv:1505.01358; proved as Fact 2.7 in \
    JACM 2024). A clustered representation (PC.ClusteredAxioms) has background axioms F₀, left \
    clusters F_u (u ∈ L), right clusters V_v (v ∈ R) of variables and a graph between L and R. \
    The report partitions the variables; here each variable lies in a finite set of clusters, \
    at most ℓ of them (overlap, Mikša–Nordström Definition 4.9; singleton clusters, clusters i \
    = {cl i}, with ℓ = 1 are the report); a variable may lie in no cluster. Hypotheses of \
    Lemma 5.3: an (s, c)-boundary expander (IsBoundaryExpander, real s and c), s ≥ 1, ℓ(K + 1) \
    ≤ cs/2 (for ℓ ≥ 1 this implies c > 0; for ℓ = 0 no variable lies in a cluster and the \
    lemma holds without it, where it only certifies the kernel conditions: the operator is a \
    normal form modulo the ideal of Sup_s(∅), which contains every axiom), each axiom of F_u \
    depending only on variables all of whose clusters are adjacent to u (IsCompatible; the \
    report's graph joins u to the clusters its axioms use), and for every edge (u, v) an \
    assignment to V_v that zeroes F_u and zeroes or fixes each background axiom (IsRespectful, \
    the report's condition with J = {u}). The report also asks that every axiom have degree at \
    most K; this is not needed, because the leading monomial of the normal form of an axiom \
    modulo F₀ has at most K variables and touches every neighbour of u. Proposition 5.1: the \
    boundary of Sup_s(A) lies in A with no hypothesis; |Sup_s(A)| ≤ |A|/c ≤ s/2 needs c > 0 \
    and |A| ≤ cs/2. The operator sends a function of degree at most K to the combination over \
    the standard monomials t of its normal form modulo F₀ of the normal forms of t modulo F₀ \
    and the clusters of Sup_s(t) (Definition 5.2, with Sup_s taken over clusters that have a \
    neighbour, which does not change it, support_biUnion_clusters). Lemma 5.3: it is a \
    degree-K pseudo-reduction operator (PC.IsPseudoReduction) for F₀ ∪ ⋃ F_u modulo ⟨F₀⟩, and \
    the image of a function congruent modulo F₀ to one of degree at most D has degree at most \
    D. Equation (13): a standard monomial with empty support is fixed; if 1 ∉ ⟨F₀⟩ (for \
    instance if F₀ has a common zero), the operator fixes 1 when c > 0, so there is no \
    refutation of degree at most K modulo F₀ (hypotheses ℓ ≥ 1 and ℓ (K + 1) ≤ cs/2, so degree \
    ≥ ⌊cs/(2ℓ)⌋; Mikša–Nordström's Corollary 4.14 excludes degrees up to cs/(2ℓ) inclusive, \
    one more; it also assumes that every axiom has at most cs/(2ℓ) variables, which is not \
    assumed here, and its form with an additive slack in the expansion, Theorem 4.11, is not \
    formalized). Definition 4.26 and Lemmas 4.31 and 4.33 are used at zero slack and with \
    every edge respectful, so the journal's respectful boundary is the unique-neighbour \
    boundary; Lemma 4.33 is stated for a variable absent from the monomial, and here any \
    variable is admitted by reserving the budget for degree K + 1. Addition to the source: s ≥ \
    1 is needed (for s < 1 every support is empty and an axiom need not map to 0). Not \
    claimed: the rank estimates of Section 5.2 (Theorem 5.4 and Lemma 5.5)."
