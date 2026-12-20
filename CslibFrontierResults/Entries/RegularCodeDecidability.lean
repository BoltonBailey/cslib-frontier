/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularDecision

/-!
# Collected results: deciding whether a regular language is a code
-/

register_result "regular-code-decidability" where
  title := "Decidability of the code property for languages accepted by finite automata"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.2 (case η = *)",
      locator := "Vol. 1, Ch. 8, §3, p. 527" }
  ]
  theorems := [Cslib.Language.isUniquelyDecodable_accepts_iff]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by frontier-source-17411 at 8fd9df25, \
    which read Jürgensen–Konstantinidis 1997 Ch. 8, §3, Theorem 3.2 (printed p. 527) and the \
    definitions on pp. 519, 522 and 525 directly, matched the η = * case against \
    InformationTheory.IsUniquelyDecodable, pairDFA and the reachFinset decision instance, and \
    noted that the formalization relaxes the alphabet bound: \
    https://github.com/cslib-community/cslib-frontier/pull/17411#issuecomment-7861088617. The \
    whole Lean review is at \
    https://github.com/cslib-community/cslib-frontier/pull/17411#pullrequestreview-6367975815, \
    with the approved delta at \
    https://github.com/cslib-community/cslib-frontier/pull/17411#pullrequestreview-6419315924."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, InformationTheory.IsUniquelyDecodable M.accepts \
    holds iff M.start is not accepting and the product automaton pairDFA M, which reads two \
    cut-marked factorizations of one word and records whether they differ, accepts nothing; \
    nonemptiness is decided by the reachable-state computation DFA.reachFinset, giving the \
    computable instance Cslib.Language.instDecidableIsUniquelyDecodableAccepts. Covers \
    unrestricted concatenation (*-codes) only; the ω- and bi-infinite cases of the theorem are \
    not formalized. The theorem assumes a finite alphabet X with |X| > 1; the Lean statement only \
    needs a finite alphabet, so unary and empty alphabets are also covered. The language may \
    contain the empty word, which the theorem excludes by assuming K ⊆ X⁺; then the answer is \
    negative (compare [] with [[]])."
