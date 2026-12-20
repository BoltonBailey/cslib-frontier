/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidOmega

/-!
# Collected results: error decompositions of infinite words over solid codes
-/

register_result "solid-codes-omega-error-decompositions" where
  title := "Infinite words have unique error decompositions over solid codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.2 (case η = ω) and Corollary 11.1 (for ω- and (−ω)-codes)",
      locator := "Vol. 1, Ch. 8, §11, pp. 585–588" }
  ]
  theorems := [
    Cslib.Language.IsSolid.existsUnique_omegaErrorDecomposition,
    Cslib.Language.IsSolid.isOmegaCode
  ]
  corollaries := [
    Cslib.Language.OmegaErrorDecomposition.exists_isValid,
    Cslib.Language.IsSolid.omegaErrorDecomposition_unique,
    Cslib.Language.IsSolid.isNegOmegaCode
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19658 at commit \
    8824df298f against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, §11, \
    printed pp. 585–588, with Proposition 3.1 on pp. 526–527, from the text of the \
    author-uploaded chapter; the rendered pages were not available to the checker); \
    https://github.com/cslib-community/cslib-frontier/pull/19658#pullrequestreview-6432188201; \
    agent review, not human review."
  scope := "Over an arbitrary alphabet with an Inhabited instance (needed by ωSequence.flatten), \
    for a solid code K : Set (List α), every right-infinite word s : ωSequence α has exactly one \
    error decomposition s = u₀k₁u₁k₂⋯ over K: either infinitely many codewords kᵢ ∈ K with \
    finite segments uᵢ, or finitely many codewords followed by an infinite last segment; no \
    word of K is an infix of any segment (of any prefix of the infinite one). Existence holds \
    for every language of nonempty words. For ω-words the source's equivalence of \
    decompositions is equality. Corollary 11.1 is stated in the source for ζ-codes \
    (bi-infinite words); the Lean statements are its analogues for ω-codes, proved from \
    Theorem 11.2 as in the source, and for (−ω)-codes, via suffix codes (IsNegOmegaCode is \
    defined by reversal). The cases η = −ω (left-infinite words) and η = ζ (bi-infinite words, \
    with decompositions up to shift) of Theorem 11.2, and ζ-codes, are not formalized: the \
    library has no type of bi-infinite words or error decompositions of left-infinite words."
