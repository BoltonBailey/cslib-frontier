/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Semaphore
import CslibFrontier.Computability.Languages.Code.Solid

/-!
# Collected results: semaphore codes, infix codes and solid codes
-/

register_result "semaphore-codes-infix-characterization" where
  title := "p-infix codes are subsets of right semaphore codes, and infix codes are \
    intersections of right and left semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorems 6.4 and 6.5, with the definitions of p-infix and semaphore codes",
      locator := "Vol. 1, Ch. 8, §6, pp. 556–558" }
  ]
  theorems := [
    Cslib.Language.isPInfix_iff_exists_isRightSemaphore,
    Cslib.Language.isSInfix_iff_exists_isLeftSemaphore,
    Cslib.Language.isInfixFree_iff_exists_inter
  ]
  corollaries := [
    Cslib.Language.isRightSemaphore_iff_exists,
    Cslib.Language.isLeftSemaphore_iff_exists,
    Cslib.Language.isInfixFree_iff_isPInfix_and_isSInfix,
    Cslib.Language.IsRightSemaphore.isPInfix,
    Cslib.Language.IsLeftSemaphore.isSInfix
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-semaphore-codes-infix-characterization at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957786254; \
    agent review, not human review."
  scope := "Over an arbitrary alphabet, for languages L : Set (List α) without the empty \
    word: L is p-infix iff it is contained in a right semaphore code (a prefix code K of \
    nonempty words with X*K ⊆ KX*), dually for s-infix and left semaphore codes, and L is an \
    infix code (Cslib.Language.IsInfixFree) iff it is the intersection of a right and a left \
    semaphore code. Right semaphore codes are exactly the languages X*S \\ X*SX⁺ with [] ∉ S. \
    Unlike the chapter, S = ∅ is allowed, giving the right semaphore code ∅."

register_result "solid-codes-unique-error-decomposition" where
  title := "Solid codes are exactly the languages over which every word has a unique error \
    decomposition"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.1 (finite words) and the first part of Theorem 11.6, with the \
        definition of solid codes in §6",
      locator := "Vol. 1, Ch. 8, §6, p. 555 and §11, pp. 585–586, 591" }
  ]
  theorems := [
    Cslib.Language.isSolid_iff_existsUnique_errorDecomposition
  ]
  corollaries := [
    Cslib.Language.ErrorDecomposition.exists_isValid,
    Cslib.Language.IsSolid.errorDecomposition_unique,
    Cslib.Language.IsSolid.isUniquelyDecodable,
    Cslib.Language.IsSolid.preimage
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-solid-codes-unique-error-decomposition at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957788295; \
    agent review, not human review."
  scope := "Over an arbitrary alphabet, an arbitrary language K : Set (List α) is a solid code \
    (an infix code of nonempty words that is overlap-free: [] ∉ K and no nonempty u₁, u₂, u₃ \
    with u₁u₂ ∈ K and u₂u₃ ∈ K) iff every finite word w has exactly one error decomposition \
    w = u₀k₁u₁⋯kₙuₙ with all kᵢ ∈ K and no word of K an infix of any uᵢ (both sides are false \
    when [] ∈ K). Every word has an error decomposition over any language of nonempty words, \
    and preimages of solid codes under non-erasing morphisms are solid codes. \
    Theorem 11.1 concerns finite words. The extension in Theorem 11.2 to right-infinite words \
    is formalized in entry solid-codes-omega-error-decompositions. \
    The second part of Theorem 11.6 (when direct images of solid codes are solid) is \
    formalized in entry solid-codes-morphic-images."
