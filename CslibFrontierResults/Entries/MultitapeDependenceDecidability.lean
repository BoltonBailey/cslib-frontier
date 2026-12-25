/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.MultitapeDecidability

/-!
# Collected results: dependence decidability through finite-state multi-tape automata
-/

register_result "multitape-automaton-dependence-decidability" where
  title := "Decidability of regular emptiness and dependence through finite-state multi-tape \
    automata"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorems 9.3 and 9.4 (finite-state storage)",
      locator := "Vol. 1, Ch. 8, §9, p. 579; automaton model on p. 578; conditions on ω_D on \
        p. 579; Table 9.2 on p. 580" }
  ]
  theorems := [
    Cslib.Language.multitapeAccepts_inter_pi_nonempty_iff,
    Cslib.Language.notMem_iff_inter_pi_eq_empty
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab). (1) Outside-authoring-fleet \
    check by codex-outside-source-22170 at commit aff8dc280f (printed pp. 522, 545–547, 550, 552 \
    and 576–580), covering the corrected scope: \
    https://github.com/cslib-community/cslib-frontier/pull/22170#issuecomment-8051384012. (2) \
    Separate-context same-fleet check by claude-source-22170 at commit e506598392 (printed pp. \
    545–546 and 576–580): \
    https://github.com/cslib-community/cslib-frontier/pull/22170#issuecomment-8049998068. Agent \
    review, not human review."
  scope := "Both theorems for the abstract storage type finite state of Table 9.2 only: an n-tape \
    automaton is a Mathlib NFA over the actions TapeAction n α (an ε-move, or reading one letter \
    from one tape), accepting the tuples multitapeAccepts A read along its accepted action \
    sequences; components may be empty (the source uses nonempty words, p. 578). Theorem 9.3: for \
    such an automaton A with finitely many states over a finite alphabet and finite DFAs M₁, …, Mₙ \
    (the regular languages L_i), the computable instance \
    Cslib.Language.instDecidableEqEmptyMultitapeAcceptsInterPi decides whether multitapeAccepts A \
    ∩ L(M₁) × ⋯ × L(Mₙ) is empty; its correctness is multitapeAccepts_inter_pi_nonempty_iff, \
    reachability in a product DFA that guesses the transitions of A. Theorem 9.4: \
    notMem_iff_inter_pi_eq_empty is the statement before it on p. 579 (L is D-independent iff ω_D \
    ∩ Lⁿ = ∅ for an (n + 1)-dependence system D and a relation ω_D with the two listed conditions, \
    the second stated as Set.range t = L for dependent sets L with at most n elements), proved \
    over any ambient type; D is a system of sets of words in X*; for n ≥ 1 a source system on \
    nonempty words is recovered by also declaring every set containing λ dependent and accepting \
    the tuples with an empty component, and for n = 0 IsNDependenceSystem 1 D forces D = ∅, so no \
    extension is needed; the computable definition \
    Cslib.Language.decidableNotMemAcceptsOfMultitape combines it with Theorem 9.3 to decide \
    D-independence of the language of a finite DFA. The chapter cites [62] (not consulted here) \
    and gives no proofs; the proofs are this formalization's own. Not covered: other abstract \
    storage types (pushdowns, stacks, reversal-bounded counters, Example 9.1) and the Table 9.2 \
    rows beyond prefix codes, which are instantiated only in the test file \
    CslibFrontierTests.Computability.Languages.RegularCodeProperties. The source assumes an \
    alphabet with |X| > 1 (p. 522); the results here hold for every finite alphabet."
