/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Reverse

/-! # Collected results: state complexity of reversal -/

register_result "state-complexity-reversal" where
  title := "State complexity of reversal: the tight bound 2^n"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "§5.1.2, closing remark on reversal (upper bound 2^n, reached for all n by \
        Leiss's example for all n > 0)",
      locator := "Vol. 1, Ch. 2, §5.1, p. 97; §5.1.2, pp. 102–103" }
  ]
  theorems := [
    Cslib.ForMathlib.DFA.stateComplexity_accepts_reverse_le,
    Cslib.ForMathlib.Language.stateComplexity_reverse_le,
    Cslib.ForMathlib.Language.exists_stateComplexity_reverse_eq
  ]
  corollaries := [
    Cslib.ForMathlib.DFA.leftQuotient_reverse_accepts
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by rev-ext-16569-9571b8 at commit \
    36bd3c1fa6 against the pinned Yu1997 scan (SHA-256 10c9ada5), §5.1, p. 97 and §5.1.2, pp. \
    102–103 (closing remark, Fig. 18); \
    https://github.com/cslib-community/cslib-frontier/pull/16569#issuecomment-7673695096; agent \
    review is not human review."
  scope := "Upper bound: for a Mathlib DFA with n states, the reversal of its language has at \
    most 2^n left quotients; equivalently, a language of state complexity at most n has a \
    reversal of state complexity at most 2^n. The chapter states this as clear, and the proof \
    counts the sets Cslib.ForMathlib.DFA.revStates of states from which the reversed word is \
    accepted. Tightness \
    is proved for every n ≥ 2 over any alphabet with three distinct letters, with our own witness \
    rather than Leiss's (the chapter only cites Leiss and draws a modification in Fig. 18 without \
    proof): a rotates the n states, b swaps 0 and 1, other letters send n - 1 to 0, and n - 1 \
    accepts. Since a and b generate the symmetric group (Mathlib's \
    Perm.closure_cycle_adjacent_swap), every set of states arises, and reachability of all states \
    separates them. For n = 1 the bound 2 is not attained (a one-state language is ∅ or Σ*, equal \
    to its reversal), so tightness needs n ≥ 2."
