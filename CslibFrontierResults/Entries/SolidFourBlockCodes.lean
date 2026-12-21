/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidFourBlocks

/-!
# Collected results: solid codes of four-block words
-/

register_result "solid-codes-of-four-block-words" where
  title := "Four-block words 0^f(r) 1^r₂ 0^r₁ 1^g(r) form a solid code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 12.1 (solid-code part) and Example 12.1",
      locator := "Section 12, pp. 597–598" }
  ]
  theorems := [
    Cslib.Language.isSolid_fourBlockCode,
    Cslib.Language.isSolid_fourBlockCode_example
  ]
  corollaries := [
    Cslib.Language.IsSolid.lt_of_fourBlockCode,
    Cslib.Language.isSolid_fourBlockCode_iff,
    Cslib.Language.not_isSolid_fourBlockCode_of_printedCondition
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-edemaine-19662-source at \
    commit 51f6f8d2b4 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, \
    printed pp. 516, 555 and 597–598, from the text layers of a Springer-layout copy and of the \
    author-uploaded chapter, §12), confirming the corrected hypothesis, the counterexample to \
    the printed one, and Example 12.1; the original 1995 paper was not checked; \
    https://github.com/cslib-community/cslib-frontier/pull/19662#pullrequestreview-6431954196; \
    agent review, not human review."
  scope := "For distinct letters `a`, `b` (the source's `0`, `1`) and `f, g` positive on \
    `𝕄 = {(r₁, r₂) | r₁, r₂ ≥ 2}`, proves that `K = {a^f(r) b^r₂ a^r₁ b^g(r) | r ∈ 𝕄}` is a \
    solid code when `r₂' < g(r)` for all `r, r' ∈ 𝕄` with `f(r') ≤ r₁` (stated pairwise: the \
    set of such `r₂'` may be empty or unbounded, so it need not have a maximum), and the \
    solidity claim of Example 12.1 (`f = 2r₁ + 3r₂`, `g = ⌊r₁/2⌋ + 1`). \
    Deviation: the source prints the hypothesis as `g(r) > max G_f(r₂)` with \
    `G_f(n) = {r₁ | f(r) ≤ n}` (p. 597), which swaps `r₁` and `r₂`; as printed, the theorem is \
    false (`not_isSolid_fourBlockCode_of_printedCondition`), and Example 12.1 does not satisfy \
    the printed hypothesis but does satisfy the corrected one. The source's `f = x r₁ + y r₂` \
    with `x, y ≥ 2`, `x ≠ y` and `g ≥ 2` are generalized to positivity of `f`, `g` on `𝕄`. \
    The corollaries are not from the source: the corrected hypothesis is also necessary, giving \
    an exact criterion. Not formalized: the second part of Theorem 12.1 (finite subsets are \
    right `δ(1, l)`-decodable; needs the SID-channel model) and the redundancy estimate after \
    Example 12.1."
