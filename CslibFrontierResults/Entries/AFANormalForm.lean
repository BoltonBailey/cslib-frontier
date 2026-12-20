/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFA

/-! # Collected results: AFA normal form and AFA to NNFA -/

register_result "afa-normal-form-nnfa" where
  title := "AFA with at most one final state, and n-state AFA to 2^n-state NNFA"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.9 and Theorem 2.12",
      locator := "Vol. 1, Ch. 2, §2.3.3–2.3.4, pp. 59–61" }
  ]
  theorems := [
    Cslib.Automata.AFA.accepts_normalize,
    Cslib.Automata.AFA.normalize_accept_subset,
    Cslib.Automata.AFA.accepts_reverse_toNFA_reverseDFA
  ]
  review := .recorded
  scope := "Theorem 2.9: every AFA has an equivalent AFA on the same states \
    (Cslib.Automata.AFA.normalize) whose only possible final state is the start state, final \
    exactly when the empty word is accepted; the construction twists every transition function by \
    the symmetric difference c of the old and new final vectors, using negation as the chapter \
    indicates. Theorem 2.12: reversing Cslib.Automata.AFA.reverseDFA gives an equivalent NNFA \
    (Mathlib's NFA, which has a set of start states) on 2^n states. AFA are as in the \
    afa-reversal-dfa entry."
