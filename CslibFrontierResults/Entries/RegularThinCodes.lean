/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Thin

/-!
# Collected results: regular 2-codes are thin
-/

register_result "regular-two-codes-are-thin" where
  title := "Regular subsets of cross sections of the primitive-root relation, and regular \
    2-codes, are thin"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.2 and Corollary 10.1",
      locator := "Vol. 1, Ch. 8, §10, p. 583 (dense and thin: p. 582; cross section: p. 516; \
        primitive root and the relation ~√: p. 520)" }
  ]
  theorems := [
    Cslib.Language.IsNCode.exists_forall_not_isInfix_of_isRegular
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19940 at commit \
    75de86c855 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516, 520, 522, 549 and 582–583; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19940#pullrequestreview-6433350942; \
    agent review, not human review."
  scope := "A language is dense if every word is a factor of one of its words, and thin if \
    it is not dense. For every regular language L with IsNCode 2 L, some word is a factor of \
    no word of L, that is, L is thin. Theorem 10.2 is stated for a language contained in a \
    cross section of ~√ (the relation 'same primitive root' on nonempty words). Such a \
    language has no empty word and at most one power of each primitive word, which is the \
    right-hand side of isNCode_two_iff_primitive, so Theorem 10.2 and Corollary 10.1 are the \
    same Lean statement. The chapter phrases Theorem 10.2 for a family of such languages; \
    the statement is per language. The chapter assumes a finite alphabet with at least two \
    letters; the Lean theorem holds over any alphabet, since only the automaton has to be \
    finite. The proof uses a nonempty word whose DFA transformation has an image of least \
    size, so that some word t of L acts as a permutation of its own image and t^(k+1) is in \
    L for some k ≥ 1."
