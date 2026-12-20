/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Hierarchy

/-!
# Collected results: the hierarchy of prefix, suffix, bifix, infix, outfix, and hypercodes
-/

register_result "prefix-suffix-bifix-infix-outfix-hypercodes" where
  title := "Prefix, suffix, bifix, infix, outfix, and hypercodes: inclusions and separations"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Conditions (C_p), (C_s), (C_b), (C_i1), (C_o1), (C_h) and the remarks on \
        them",
      locator := "Section 6, pp. 550–553" }
  ]
  theorems := [
    Cslib.Language.IsSuffixFree.isUniquelyDecodable,
    Cslib.Language.IsInfixFree.isBiprefix,
    Cslib.Language.IsOutfixFree.isBiprefix,
    Cslib.Language.IsHypercode.isInfixFree,
    Cslib.Language.IsHypercode.isOutfixFree
  ]
  corollaries := [
    Cslib.Language.IsBiprefix.isUniquelyDecodable,
    Cslib.Language.IsHypercode.isUniquelyDecodable,
    Cslib.Language.isHypercode_of_length_eq,
    Cslib.Language.isSuffixFree_iff_isPrefixFree_reverse,
    Cslib.Language.exists_isHypercode_not_uniform,
    Cslib.Language.exists_isInfixFree_isOutfixFree_not_isHypercode,
    Cslib.Language.exists_isInfixFree_not_isOutfixFree,
    Cslib.Language.exists_isOutfixFree_not_isInfixFree,
    Cslib.Language.exists_isPrefixFree_not_isSuffixFree,
    Cslib.Language.exists_isSuffixFree_not_isPrefixFree,
    Cslib.Language.exists_isUniquelyDecodable_not_isPrefixFree_not_isSuffixFree
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    (C_p), (C_s), (C_b), (C_i1), (C_o1), (C_h) (pp. 550-553) on positive words, outfix deleting \
    one contiguous block, List.Sublist for arbitrary shuffle gaps, and the binary separations \
    including {0, 01}: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "Defines suffix, bifix (`IsBiprefix`), infix, outfix, and hypercodes (scattered \
    subwords) alongside Mathlib's prefix codes, and proves the inclusions uniform ⊆ hypercodes \
    ⊆ infix ∩ outfix codes, infix, outfix ⊆ bifix ⊆ prefix, suffix ⊆ codes (for languages of \
    nonempty words; Mathlib's `IsPrefixFree` admits `{[]}`), with witnesses that every \
    inclusion is proper and that infix and outfix codes, and prefix and suffix codes, are \
    incomparable. The source's example `{0, 01}` (a code but not a prefix code) is the witness \
    of `exists_isSuffixFree_not_isPrefixFree`. The shuffle codes of index `n ≥ 2` are not \
    formalized."
