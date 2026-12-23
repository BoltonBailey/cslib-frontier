/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction

/-! # Collected results: the expansion pseudo-reduction operator with additive slack -/

register_result "expansion-pseudo-reduction-slack" where
  title := "Mikša–Nordström: the expansion operator with additive slack is a pseudo-reduction \
    operator"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Definition 4.8 (boundary expansion with additive slack ξ) and the operator of \
        the proof of Theorem 4.11",
      locator := "J. ACM 71(6), Article 37, §4.2 Main Technical Results, printed pp. 37:22–37:23; \
        the proof of Theorem 4.11 follows Lemmas 3.23–3.27 of the arXiv version 1505.01358" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.ClusteredAxioms.card_support_le_slack,
    Cslib.Logic.PL.PC.ClusteredAxioms.isPseudoReduction_expansionOperator_slack
  ]
  corollaries := [
    Cslib.Logic.PL.PC.ClusteredAxioms.support_subset_support_slack,
    Cslib.Logic.PL.PC.ClusteredAxioms.reduction_mul_reduction_monomial_slack
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The author compared the \
    statement of Definition 4.8 with the text of the J. ACM version. The proof is the merged \
    proof of expansion-pseudo-reduction with the support bound replaced by |Sup(A)| ≤ \
    (|A| + ξ)/c; the proofs of Lemmas 4.17–4.19 and 4.30 of the source were not compared."
  scope := "Hypotheses, as in expansion-pseudo-reduction but with an (s, c, ξ)-boundary expander \
    (IsSlackExpander: every set J of at most s left clusters has c |J| - ξ ≤ |∂J|): \
    compatibility, respectfulness, overlap at most ℓ and ℓ (K + 1) + ξ ≤ c s / 2; the \
    operator theorem needs real s ≥ 1, which gives ξ ≥ 0, and has no hypothesis on c or on \
    1 ≤ ℓ (for ℓ = 0 no variable lies in a cluster and the operator is a normal form modulo \
    the ideal of Sup_s(∅)). card_support_le_slack needs c > 0 and ξ ≥ 0; the support \
    inclusion and the multiplication statement do not need c > 0, since for s ≥ 0 and c ≤ 0 \
    the size bounds force the sets to be empty, respectively ℓ = 0. Theorem 4.11's degree bound \
    is not in this entry. EXPANSION: \
    Definition 4.8 counts the respectful boundary of J and separately requires every right \
    variable set to respect the background (Definition 4.4). Lean's IsSlackExpander counts \
    the ordinary boundary (c |J| - ξ ≤ |∂J|), and respectfulness is the separate hypothesis \
    IsRespectful, that every edge has a respectful assignment; that assumption makes the \
    ordinary boundary the respectful one, the equality the graph applications use. The \
    source's side condition |Vars(f)| ≤ (c s - 2 ξ)/(2 ℓ) on the polynomials is not needed, as \
    in expansion-pseudo-reduction. With slack a set of at most s clusters may have an empty \
    boundary, so the support of the empty set need not be empty; the proof reduces modulo its \
    ideal. For ξ = 0 the support, operator and multiplication statements specialize to those \
    of expansion-pseudo-reduction, which keeps its own entry and theorem names."
