/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StateComplexity.Reverse

/-! # Collected results: state complexity of quotients by a language -/

register_result "state-complexity-quotients" where
  title := "State complexity of quotients by arbitrary languages: 2^n - 1 (left) and n (right)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "§5.1 (listed tight bounds 2^n - 1 for L\\L2 and n for L2/L, L arbitrary; \
        the chapter states these bounds without proof)",
      locator := "Vol. 1, Ch. 2, §5.1, p. 97" }
  ]
  theorems := [
    Cslib.ForMathlib.DFA.stateComplexity_leftQuotientBy_accepts_le,
    Cslib.ForMathlib.Language.stateComplexity_leftQuotientBy_le,
    Cslib.ForMathlib.Language.exists_stateComplexity_leftQuotientBy_eq,
    Cslib.ForMathlib.Language.stateComplexity_rightQuotientBy_le
  ]
  corollaries := [
    Cslib.ForMathlib.DFA.leftQuotient_leftQuotientBy_accepts,
    Cslib.ForMathlib.Language.rightQuotientBy_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by rev-ext-16569-9571b8 at commit \
    36bd3c1fa6 against the pinned Yu1997 scan (SHA-256 10c9ada5), §4.2, pp. 90–91 (quotient \
    definitions) and §5.1, p. 97; \
    https://github.com/cslib-community/cslib-frontier/pull/16569#issuecomment-7673695096; agent \
    review is not human review."
  scope := "Defines the quotients by a language L \\ M = {y | ∃ x ∈ L, x ++ y ∈ M} \
    (Cslib.ForMathlib.Language.leftQuotientBy M L) and M / L = {y | ∃ x ∈ L, y ++ x ∈ M} \
    (Cslib.ForMathlib.Language.rightQuotientBy M L). Left quotient: for M accepted by a Mathlib \
    DFA with n states, or of state complexity at most n, and arbitrary L, L \\ M has state \
    complexity at most 2^n - 1 (via the nonempty sets Cslib.ForMathlib.DFA.quotStates; for L = ∅ \
    the quotient is empty). Tightness for every n ≥ 1 over three \
    distinct letters uses L = ⊤; for n ≥ 2 the witness is the one of the reversal entry \
    (rotation, swap of 0 and 1, and n - 1 ↦ 0) and is ours, as the chapter gives no witness, and \
    for n = 1 it is M = ⊤. Right quotient: M / L has state complexity at most that of M, for \
    arbitrary L and M, and M / {ε} = M shows the bound is attained."
