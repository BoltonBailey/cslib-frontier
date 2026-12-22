/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.ThreeCNF

/-!
# Collected results: TQBF for 3-CNF is PSPACE-complete
-/

register_result "tqbf-3cnf-pspace-complete" where
  title := "Stockmeyer–Meyer: QUANTIFIED 3SAT (true quantified Boolean formulas in CNF with at \
    most three literals per clause) is PSPACE-complete"
  topic := "space complexity"
  sources := [
    { paper := GareyJohnson1979,
      theorem := "QUANTIFIED 3SAT, after Theorem 7.10 (QBF is PSPACE-complete)",
      locator := "Section 7.4, printed pp. 171–172" },
    { paper := StockmeyerMeyer1973,
      theorem := "Theorem 4.3 and the remark after Theorem 4.2",
      locator := "STOC 1973 proceedings: Section 2, printed p. 2 (definition of B_k and B_ω); \
        Section 4, printed p. 5 (Theorem 4.2, the remark after it, and Theorem 4.3; proof of \
        Theorem 4.3 pp. 5–6)" },
    { paper := BauerBrandFischerMeyerPaterson1973,
      theorem := "Lemma (disjunctive form with at most three literals per disjunct)",
      locator := "printed pp. 18–19" }
  ]
  theorems := [Cslib.Complexity.TQBFThreeCNF_pspaceComplete]
  review := .externalAgentReviewed
  reviewNote := "Two outside-authoring-fleet agent source checks (0 human reviews). \
    edemaine-codex-tqbf-source at 87ce9aacba9922007a3211d1499f69b509f69ba0 read GareyJohnson1979 \
    §7.4, printed pp. 170–172, StockmeyerMeyer1973 §2, p. 2 and §4, pp. 5–6, and Karp1972 p. 98, \
    and checked the statement, scope and proof map \
    (https://github.com/cslib-community/cslib-frontier/pull/20831#issuecomment-7959822740). \
    codex-edemaine-tqbf-bauer at ba03579306a21c8b23ab79494c5ace899461d54e read the ACM version \
    of record of BauerBrandFischerMeyerPaterson1973, the Lemma on printed p. 18 and its proof on \
    p. 19 \
    (https://github.com/cslib-community/cslib-frontier/pull/20831#issuecomment-7966054237). \
    Agent review is not human review."
  scope := "Closed prenex formulas ∃ x₁, ∀ y₁, …, ∃ xₙ, ∀ yₙ, ψ (PrenexCNF under the library's \
    TQBFCNF encoding) whose matrix ψ is in conjunctive normal form with at most three literals per \
    clause, as in the library's ThreeSAT. Membership in PSPACE and hardness under polynomial-time \
    many-one reductions from problems with arbitrary injective encodings. Garey and Johnson state \
    this as QUANTIFIED 3SAT, with polynomial transformations, clauses of exactly three literals \
    and an arbitrary quantifier prefix (equivalent to strict alternation by vacuous padding); \
    they credit Stockmeyer and Meyer and attribute the width restriction to the Lemma of Bauer, \
    Brand, Fischer, Meyer and Paterson, which turns any propositional formula into a \
    disjunctive form with at most three literals per disjunct that is a tautology exactly when \
    the formula is (dually, a conjunctive form with at most three literals per clause). \
    Stockmeyer and Meyer prove completeness of unrestricted B_ω under log-space reductions \
    (Theorem 4.3) and note conjunctive form for odd block counts by that construction (remark \
    after Theorem 4.2), without mentioning its width bound. The Lean proof derives the width \
    bound as a corollary of TQBFCNF_pspaceComplete, by the library's 3SAT clause splitting \
    (CNF.to3CNF) with the auxiliary variables quantified existentially, innermost."
