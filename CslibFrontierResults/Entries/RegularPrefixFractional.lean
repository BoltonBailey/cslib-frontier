/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.PrefixFractional

/-! # Collected results: closure of regular languages under min, max and fractional parts -/

register_result "regular-closure-min-max-fractional" where
  title := "Regular languages are closed under min, max and fractional parts (m/n)(L)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 4.5 (3), (4) and Theorem 4.6",
      locator := "Vol. 1, Ch. 2, §4.2, pp. 91–92" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.IsRegular.prefixMinimal,
    Cslib.ForMathlib.Language.IsRegular.prefixMaximal,
    Cslib.ForMathlib.Language.IsRegular.fractionalPart
  ]
  corollaries := [
    Cslib.ForMathlib.Language.leftQuotient_prefixMaximal,
    Cslib.ForMathlib.Language.leftQuotient_prefixMinimal_of_forall,
    Cslib.ForMathlib.Language.leftQuotient_prefixMinimal_of_exists,
    Cslib.ForMathlib.DFA.leftQuotient_fractionalPart_accepts
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by rev-ext-16599-63fe69 at cd66e033, \
    which read Yu1997 §4.2 (printed pp. 90–92) directly, opened prefixMinimal, prefixMaximal, \
    fractionalPart, IsRegular, leftQuotient and DFA.preLength with the Lean statements, checked \
    Yu's example L = {λ, a, ba, aab, bbab} with (1/2)(L) = {λ, b, bb} and (2/4)(L) = {λ, bb}, and \
    found the statements faithful: \
    https://github.com/cslib-community/cslib-frontier/pull/16599#issuecomment-7672830204. The \
    later head only drops the hypothesis 0 < m from IsRegular.fractionalPart and weakens the \
    hypothesis of leftQuotient_prefixMinimal_of_forall, as that review requested."
  scope := "Defines Yu's min(L) (words of L with no proper prefix in L, \
    Cslib.ForMathlib.Language.prefixMinimal), max(L) (words of L that are no proper prefix of a \
    word of L, Cslib.ForMathlib.Language.prefixMaximal) and (m/n)(L) \
    (Cslib.ForMathlib.Language.fractionalPart m n L: words w with |w| = m·ℓ such that w x ∈ L \
    for some x \
    with |x| = (n - m)·ℓ, i.e. w = w₁⋯wₘ and x = wₘ₊₁⋯wₙ with all blocks of length ℓ, as in the \
    chapter's definition). Regularity is preserved by min and max for every alphabet, and by \
    (m/n) for all m and n; for m = 0 the language is contained in {ε}, and for n ≤ m the \
    definition takes x = ε (the chapter assumes m < n). Instead of the chapter's automaton \
    constructions (deleting transitions out of final states for min, restricting final states for \
    max, and a two-track NFA guessing the middle state for (m/n)), the Lean proofs bound the left \
    quotients and apply Mathlib's Myhill–Nerode theorem. For (m/n)(L(M)) the left quotient at w \
    is determined by M.eval w, |w| mod m and the states from which M accepts a word of length (n \
    - m)·⌊|w|/m⌋. Theorem 4.5 (1), (2) (quotients by arbitrary languages) are not part of this \
    entry."
