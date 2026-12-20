/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Reverse

/-! # Collected results: Brzozowski's minimization by reversal and determinization -/

register_result "brzozowski-minimization" where
  title := "Brzozowski: determinizing the reversal of an accessible DFA gives a minimal DFA"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 4.9",
      locator := "Vol. 1, Ch. 2, §4.3, pp. 94–95" }
  ]
  theorems := [
    Cslib.ForMathlib.DFA.stateComplexity_reverse_eq_encard_range
  ]
  corollaries := [
    Cslib.ForMathlib.DFA.toNFA_reverse_toDFA_accepts,
    Cslib.ForMathlib.DFA.eval_toNFA_reverse_toDFA
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by rev-ext-16569-9571b8 at commit \
    36bd3c1fa6 against the pinned Yu1997 scan (SHA-256 10c9ada5), §4.3, Theorem 4.9 and its \
    proof (pp. 94–95); \
    https://github.com/cslib-community/cslib-frontier/pull/16569#issuecomment-7673695096; agent \
    review is not human review."
  scope := "Yu's γ (reversal to an NFA with the accepting states as start set) and τ (subset \
    construction keeping only reachable subsets) are Mathlib's NFA.reverse and NFA.toDFA applied \
    to DFA.toNFA; the reachable part of τ(γ(A)) is the range of its eval map. For a Mathlib DFA \
    all of whose states are reachable, τ(γ(A)) accepts L(A)ᴿ, and its number of reachable states \
    equals the state complexity of L(A)ᴿ, which by Language.stateComplexity_eq_iInf is the \
    minimum number of states of a complete DFA for L(A)ᴿ. This is Yu's 'minimum-state' claim \
    stated as a count; the proof identifies the reachable subsets with \
    Cslib.ForMathlib.DFA.revStates and uses \
    Yu's argument that reachability of every state separates them. The double-reversal \
    minimization algorithm is not stated separately."
