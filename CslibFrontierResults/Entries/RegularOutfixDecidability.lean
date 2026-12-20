/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularOutfix

/-!
# Collected results: deciding bifix, 4-ps, outfix and uniform codes for regular languages
-/

register_result "regular-bifix-outfix-decidability" where
  title := "Decidability of bifix, 4-ps, outfix and uniform codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (rows L_b, L_4-ps, L_o for L regular; row L_u for L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576" }
  ]
  theorems := [
    Cslib.Language.isOutfixFree_accepts_iff,
    Cslib.Language.exists_forall_length_eq_accepts_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19466 at commit \
    f11cb2c16d against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 550–557, 575–576 and 592; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19466#pullrequestreview-6431110778; \
    agent review, not human review."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instances \
    Cslib.Language.instDecidableIsBiprefixAccepts, instDecidableIsNPSCodeAccepts, \
    instDecidableIsOutfixFreeAccepts and the definition decidableExistsForallLengthEqAccepts \
    (not an instance, to keep it off generic existential goals) decide \
    IsBiprefix M.accepts, IsNPSCode (n + 4) M.accepts, IsOutfixFree M.accepts and \
    ∃ n, ∀ w ∈ M.accepts, w.length = n (uniformity, the class L_u of p. 554). Bifix \
    decidability is the conjunction of the prefix and suffix procedures of \
    regular-prefix-suffix-infix-decidability, and n-ps decidability for n ≥ 4 is their \
    disjunction via isNPSCode_iff_of_four_le. Outfix-freeness goes through \
    isOutfixFree_accepts_iff, a state-reachability condition on M and on the product M.inter M; \
    uniformity goes through exists_forall_length_eq_accepts_iff, a reachability condition on \
    zipDFA M, two copies of M reading a word of letter pairs. The table lists L_u as decidable \
    'always'; only the regular-language instance is formalized. The formalization does not \
    construct automata for the table's language conditions. The \
    table's entries for other language classes, including the linear languages, are not \
    formalized. The language may contain the empty word, which the table excludes by assuming \
    L ⊆ X⁺ (equivalently M.start ∉ M.accept); all four Lean predicates admit the \
    singleton empty-word language. The source assumes an alphabet with |X| > 1 (p. 522); the \
    results here hold for every finite alphabet, including empty and unary ones."
