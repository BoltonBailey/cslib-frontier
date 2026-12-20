/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.NFAReversal

/-! # Collected results: NFA size and the reversal -/

register_result "nfa-size-reversal-lower-bound" where
  title := "An n-state NFA language has a reversal of state complexity at most 2^n; Yu's +1 fails"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 4.11 (bound for the reversal) and Corollary 4.2 (refuted)",
      locator := "Vol. 1, Ch. 2, §4.3, p. 95" }
  ]
  theorems := [
    Cslib.ForMathlib.NFA.stateComplexity_reverse_accepts_le,
    Cslib.ForMathlib.Language.exists_nfa_four_le_stateComplexity_reverse
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by fidelity-rev-16616 at commit \
    bccdbe97e4 against Yu1997 §2.1, pp. 46–48, §2.2 and §4.3, p. 95 (Theorems 4.10 and 4.11, \
    Corollary 4.2, confirmed false); \
    https://github.com/cslib-community/cslib-frontier/pull/16616#issuecomment-7673870959; agent \
    review is not human review."
  scope := "Theorem 4.11, part for the reversal: the reversal of the language of a Mathlib NFA \
    with n states (start states form a set) has state complexity at most 2^n, i.e. an NFA for L \
    has at least ⌈log₂ k'⌉ states where k' is the state complexity of the reversal. The part for \
    L itself is the subset construction bound, not included here. \
    Corollary 4.2 claims ⌈log₂ k⌉ + 1 states, for k > 1 the least number of states of a DFA for \
    the reversal; it is false: over two distinct letters a, b, the two-state NFA with transitions \
    0 -b→ 1 and 1 -a→ 0, start state 0 and both states final accepts the prefixes of (ba)*, and \
    its reversal has state complexity at least 4 (the left quotients at ε, a, b and aa differ). A \
    partial DFA, as the chapter allows, still needs 3 states, and ⌈log₂ 3⌉ + 1 = 3 > 2."
