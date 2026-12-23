/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidFourBlocksDecoding

/-!
# Collected results: decoding four-block codes over the deletion channel
-/

register_result "four-block-codes-deletion-decodable" where
  title := "Four-block codes with words of length ≤ l are δ(1, l)-correcting and right \
    δ(1, l)-decodable (η = *)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 12.1 (decodability part, η = *) and Example 12.1; Definition 4.4",
      locator := "Section 12, pp. 597–598; Section 4, p. 538; Section 2, p. 516" }
  ]
  theorems := [
    Cslib.Language.Channel.isCorrecting_and_isRightDecodable_deletion_of_subset_fourBlockCode,
    Cslib.Language.Channel.isCorrecting_and_isRightDecodable_deletion_linear
  ]
  corollaries := [
    Cslib.Language.Channel.isCorrecting_and_isRightDecodable_deletion_example,
    Cslib.Language.Channel.not_isRightDecodable_deletion_zero
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21386 at commit \
    c53d9f17c9 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    531, 534–535, 538 and 597–598 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21386#issuecomment-7998313889; agent \
    review, not human review."
  scope := "For distinct letters `a`, `b` (the source's `0`, `1`), `K ⊆ {a^f(r) b^r₂ a^r₁ \
    b^g(r) | r = (r₁, r₂), r₁, r₂ ≥ 2}` and any `l` bounding the lengths of the words of `K`, \
    proves that `K` is (δ(1, l), *)-correcting (Definition 4.1(b), presupposed by Definition \
    4.4) and right (δ(1, l), *)-decodable with every positive delay, for the channel \
    `Channel.deletion 1 l` of p-channels-error-correcting-codes. Sufficient (not shown \
    necessary) hypotheses: `f, g ≥ 2`, `f(r + eᵢ) ∉ {f(r) - 1, f(r)}` for `i = 1, 2` and \
    `f(r + e₁) ≠ f(r + e₂)` on pairs `r` with `r₁, r₂ ≥ 2`; the linear `f = x r₁ + y r₂` \
    satisfies them for `x, y ≥ 1`, `x ≠ y` (the source takes `x, y ≥ 2`), and Example 12.1 is \
    an instance. The solidity hypothesis on `g` (printed with `r₁`, `r₂` swapped, see \
    solid-codes-of-four-block-words) is not needed. The source takes `K` finite and `l` its \
    maximal word length; finiteness only serves to define `l`. The source names no delay; \
    Definition 4.4 takes it in the chapter's ℕ, the positive integers (p. 516), and every \
    positive delay works. Delay 0, which `Channel.IsRightDecodable` admits, fails for every \
    code with a nonempty word (`not_isRightDecodable_deletion_zero`, not from the source). \
    The source attributes the theorem to its reference [57], which was not consulted; the \
    proof is original. Not formalized: right-infinite messages (η = ≤ω), left decodability, \
    and the redundancy estimate after Example 12.1."
