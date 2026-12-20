/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFA

/-! # Collected results: number of states of s-AFA -/

register_result "safa-min-states" where
  title := "A language whose reversal has state complexity k has an s-AFA with ⌈log₂ k⌉ + 1 states"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 4.10 (upper bound only; the stated lower bound is refuted)",
      locator := "Vol. 1, Ch. 2, §4.3, p. 95" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.exists_isSAFA_clog_of_stateComplexity_reverse_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by rev-cold-16615-14cdd1 at commit \
    0eaf0b2307 against Yu1997 §4.3, p. 95 (Theorem 4.10); \
    https://github.com/cslib-community/cslib-frontier/pull/16615#issuecomment-7674447469; agent \
    review is not human review."
  scope := "Yu's Theorem 4.10 says the minimum number of states of an s-AFA accepting L is \
    ⌈log₂ k⌉ + 1, where k > 1 is the minimum number of states of a DFA for the reversal of L. \
    The upper bound holds: if L.reverse.stateComplexity ≤ k then L is accepted by an s-AFA on \
    Option (Fin (Nat.clog 2 k)), via Corollary 2.1 applied to the Myhill–Nerode DFA of the \
    reversal. The lower bound is false: the one-state s-AFA Cslib.Automata.AFA.startsWith a \
    accepts a Σ*, whose reversal has state complexity at least 2 \
    (Cslib.Automata.AFA.two_le_stateComplexity_reverse_startsWith in the afa-reversal-dfa entry; \
    a partial DFA also needs two states, since Σ* a contains some words but not ε), while \
    ⌈log₂ 2⌉ + 1 = 2. Like the 'if' part of Theorem 2.14 on which it rests, it is off by one; \
    Theorem 2.13 (Cslib.Automata.AFA.stateComplexity_reverse_accepts_le) only gives the lower \
    bound ⌈log₂ k⌉."
