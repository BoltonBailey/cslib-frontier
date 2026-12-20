/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.BlockPumping

/-! # Collected results: the block pumping lemma -/

register_result "block-pumping-lemma" where
  title := "Block pumping lemma: regularity iff block pumping (or block cancellation)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Lemma 4.4 and the remark after Example 4.5",
      locator := "Vol. 1, Ch. 2, §4.1, p. 87" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.isRegular_iff_hasBlockPumping,
    Cslib.ForMathlib.Language.isRegular_iff_hasBlockCancellation
  ]
  corollaries := [
    Cslib.ForMathlib.Language.IsRegular.hasBlockPumping,
    Cslib.ForMathlib.Language.HasBlockCancellation.isRegular,
    Cslib.ForMathlib.Language.HasBlockCancellation.eq
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by rev-ext-16607-b25c38 at 233cfe48, \
    which read Yu1997 §1 (p. 43) and §4.1 (pp. 83–87: Lemma 4.4, Example 4.5 and the remark \
    after it) directly, opened HasBlockPumping, HasBlockCancellation, IsRegular and \
    leftQuotient, and matched the block indexing 1 ≤ m < n ≤ k, the cancellation form and the \
    finite-alphabet assumption: \
    https://github.com/cslib-community/cslib-frontier/pull/16607#issuecomment-7673274059. The \
    later head changes only private list-slicing helpers."
  scope := "Cslib.ForMathlib.Language.HasBlockPumping L k states Yu's condition: for all u, v and \
    every division of a word into k blocks w₁, …, w_k (a list of length k), there are \
    1 ≤ m < n ≤ k such that, with x = w₁⋯wₘ, y = wₘ₊₁⋯wₙ and z = wₙ₊₁⋯w_k, \
    u w v ∈ L ↔ u x yⁱ z v ∈ L for all i ≥ 0. \
    Cslib.ForMathlib.Language.HasBlockCancellation L k is the case i = 0. Over a finite alphabet \
    ([Finite α]) regularity is equivalent to each property for some k > 0. Necessity holds over \
    every alphabet with k = (number of DFA states) + 1. The chapter states the lemma without proof \
    and cites Ehrenfeucht, Parikh and Rozenberg. Sufficiency is proved via the Erdős–Szekeres \
    bound: a language with the cancellation property for k is determined by its words of length \
    less than C(2k, k) (Cslib.ForMathlib.Language.HasBlockCancellation.eq), and left quotients \
    keep the property."
