/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidZeta

/-!
# Collected results: error decompositions of left- and bi-infinite words over solid codes
-/

register_result "solid-codes-zeta-error-decompositions" where
  title := "Left- and bi-infinite words have unique error decompositions over solid codes; \
    solid codes are ζ-codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.2 (cases η = −ω and η = ζ) and Corollary 11.1",
      locator := "Vol. 1, Ch. 8, §11, pp. 585–588" }
  ]
  theorems := [
    Cslib.Language.IsSolid.existsUnique_zetaErrorDecomposition,
    Cslib.Language.IsSolid.isZetaCode,
    Cslib.Language.IsSolid.existsUnique_negOmegaErrorDecomposition
  ]
  corollaries := [
    Cslib.Language.IsInfixFree.eq_of_occursAt,
    Cslib.Language.IsSolid.reverse,
    Cslib.Language.avoidsInfixes_reverse_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21296 at commit \
    950d341fbf against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    516–519 and 585–590 from rendered page images; scan SHA-256 10c9ada5…a83bab); it confirmed \
    that the positional description is equivalent to the chapter's error decompositions and that \
    uniqueness of D is at least as strong as uniqueness up to equivalence: \
    https://github.com/cslib-community/cslib-frontier/pull/21296#issuecomment-7989250869; agent \
    review, not human review."
  scope := "Over an arbitrary alphabet (with an Inhabited instance where ωSequence.flatten or \
    zetaFlatten is used), for a solid code K : Set (List α). η = ζ: a bi-infinite word is a map \
    y : ℤ → α; an error decomposition up to equivalence (shift of indices) is described by the \
    positions of its codewords, a set D of pairs (a, k) with k ∈ K occurring in y at position a, \
    pairwise non-overlapping, such that every occurrence of a word of K in y meets one of them \
    (so no gap between the codewords of D contains a word of K as an infix). This positional \
    description covers decompositions with infinitely many codewords or an infinite segment on \
    either side; the chapter's own proof uses alternating ζ-indexed factorizations and does not \
    treat the latter shapes. Over a solid code the unique such D is the set of all codeword \
    occurrences. Corollary 11.1 is IsSolid.isZetaCode for the library's IsZetaCode (two \
    ζ-factorizations of the same bi-infinite word differ by an index shift), proved from the \
    key step of Theorem 11.2 (overlapping codeword occurrences coincide), which gives two \
    ζ-factorizations a common cut, as in the chapter's argument that a ζ-factorization is an \
    error decomposition. η = −ω, by duality as in \
    the chapter: a left-infinite word is stored read from right to left as an ωSequence (as for \
    IsNegOmegaCode), and its error decompositions, read from right to left, are the \
    OmegaErrorDecomposition values valid over the reversal of K; the reversal of a solid code \
    is solid. Cases η = * and η = ω are the entries solid-codes-unique-error-decomposition and \
    solid-codes-omega-error-decompositions."
