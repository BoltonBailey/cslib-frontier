/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFA

/-! # Collected results: alternating finite automata and reversal -/

register_result "afa-reversal-dfa" where
  title := "Alternating finite automata and reversal: n-state AFA to 2^n-state DFA and 2^k-state \
    DFA to (k+1)-state s-AFA"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.13, Theorem 2.14 (\"only if\" part) and Corollary 2.1",
      locator := "Vol. 1, Ch. 2, §2.3.4–2.3.5, pp. 61–62" }
  ]
  theorems := [
    Cslib.Automata.AFA.stateComplexity_reverse_accepts_le,
    Cslib.ForMathlib.DFA.exists_isSAFA_accepts_eq_reverse,
    Cslib.ForMathlib.DFA.exists_isSAFA_clog
  ]
  corollaries := [
    Cslib.Automata.AFA.accepts_reverseDFA,
    Cslib.Automata.AFA.isRegular_accepts,
    Cslib.ForMathlib.DFA.accepts_reverseAFA,
    Cslib.Automata.AFA.two_le_stateComplexity_reverse_startsWith
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by rev-ext-16601-988dcf at 743f4398, \
    which read Yu1997 §2.3.1 and §2.3.3–2.3.5 (printed pp. 55–62) directly, opened AFA, evalVec, \
    accepts, IsSAFA, reverseDFA, startsWith, reverseAFA and Language.stateComplexity, matched \
    Theorem 2.13, the only-if part of Theorem 2.14 and Corollary 2.1, and confirmed on p. 62 that \
    the if part fails for k = 0: \
    https://github.com/cslib-community/cslib-frontier/pull/16601#issuecomment-7672989926. The \
    later head keeps every registered statement; it only exposes IsSAFA, inlines the bits helper \
    and prunes imports, as that review requested."
  scope := "Defines Cslib.Automata.AFA as in the chapter (start state, final states, and for \
    each state q and letter a an arbitrary Boolean function g q a of the vector of results of all \
    states), with vectors represented as sets of states, Yu's extension g(w, u) as \
    Cslib.Automata.AFA.evalVec and acceptance by the start state on the characteristic vector of \
    the final states; s-AFA (Cslib.Automata.AFA.IsSAFA) are AFA whose functions ignore the start \
    state. Theorem 2.13: the reversal of the language of an AFA is accepted by the DFA on vectors \
    (Cslib.Automata.AFA.reverseDFA), so it has state complexity at most 2^n for n states, and AFA \
    languages are regular. Theorem 2.14, only-if part: a language accepted by a complete DFA with \
    at most 2^k states has a reversal accepted by an s-AFA with k + 1 states (Option (Fin k)); \
    the construction encodes DFA states injectively by k bits as in the chapter, decoding with \
    Function.invFun, and lets the start state report acceptance. Corollary 2.1 follows with \
    k = ⌈log₂ n⌉ (Nat.clog). The 'if' part of Theorem 2.14 (a (k + 1)-state s-AFA for the \
    reversal gives a 2^k-state DFA, said to follow from Theorem 2.13) fails as stated for k = 0: \
    the one-state s-AFA Cslib.Automata.AFA.startsWith a accepts a Σ*, whose reversal Σ* a has \
    state complexity at least 2 (Cslib.Automata.AFA.two_le_stateComplexity_reverse_startsWith). \
    Theorem 2.13 itself gives 2^(k+1) states. Theorems 2.9 and 2.12 are in the \
    afa-normal-form-nnfa entry."
