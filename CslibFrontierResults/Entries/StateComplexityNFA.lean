/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Reverse

/-! # Collected results: tightness of the subset construction -/

register_result "state-complexity-nfa-determinization" where
  title := "Determinizing an n-state NFA needs 2^n states in the worst case"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Lemma 2.2 (an n-state NFA has an equivalent DFA with at most 2^n states) and the \
        §5.1.2 remark after Theorem 5.5 (reversing the reversal witness gives an n-state NFA whose \
        equivalent DFA needs exactly 2^n states)",
      locator := "Vol. 1, Ch. 2, §2.2, p. 50 and §5.1.2, p. 102" }
  ]
  theorems := [
    Cslib.ForMathlib.NFA.stateComplexity_accepts_le,
    Cslib.ForMathlib.Language.exists_nfa_stateComplexity_eq
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by fidelity-rev-16602-r3 at commit \
    b31e3cc4b7 against Yu1997 §2.2, pp. 49–50 (NFA definition, Lemma 2.2), §5.1, p. 96 and \
    §5.1.2, pp. 102–103; \
    https://github.com/cslib-community/cslib-frontier/pull/16602#issuecomment-7673695052; agent \
    review is not human review."
  scope := "Upper bound: the language of a Mathlib NFA with n states has state complexity at \
    most 2^n (via NFA.toDFA on Set σ); Mathlib's NFA may have a set of start states, which only \
    strengthens this bound. Tightness: over any alphabet with three distinct letters and for \
    every n ≥ 1 there is an n-state NFA with a single start state, as in the chapter's NFA \
    definition, whose language has state complexity exactly 2^n. For n ≥ 2 it is the reversal \
    (Mathlib's NFA.reverse) of the n-state DFA used for the reversal bound; the chapter remarks \
    this for its own (Leiss-style) reversal witness of Fig. 18, and the witness here is the one \
    of the state-complexity-reversal entry. For n = 1 it is the one-state NFA accepting only the \
    empty word."
