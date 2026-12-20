/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.CommaFree

/-!
# Collected results: solid codes are comma-free
-/

register_result "solid-codes-comma-free" where
  title := "Solid codes form a proper subclass of comma-free codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.7",
      locator := "Vol. 1, Ch. 8, §11, p. 592" }
  ]
  theorems := [
    Cslib.Language.IsSolid.isCommaFree,
    Cslib.Language.isCommaFree_not_isSolid_of_ne,
    Cslib.Language.IsCommaFree.isInfixFree,
    Cslib.Language.IsCommaFree.isPrimitive
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks by jk17415-source at commit 89713d25e9 \
    (locator and statements; asked to generalize the strictness witness) and by \
    co18960-comma-source at commit e469fde3ed (generalized witness and scope) against \
    JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 522, 554–555 and \
    592; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/17415#issuecomment-7861100969, \
    https://github.com/cslib-community/cslib-frontier/pull/17415#issuecomment-7879220370; agent \
    review, not human review."
  scope := "IsCommaFree K means [] ∉ K and no u₁ u₂ with u₁, u₂ ∈ K equals w₁ v w₂ with v ∈ K \
    and w₁, w₂ nonempty, which is the chapter's intercode of index 1 (§6, p. 554). Every solid \
    code (Cslib.Language.IsSolid) is comma-free. Over any letter type α and any two distinct \
    letters a ≠ b of α, {aab, abb} is comma-free but not solid; this covers every alphabet X \
    with |X| > 1 of the chapter (p. 522), whose 0 and 1 are two distinct letters of X. Every \
    comma-free language is an infix code and consists of primitive words \
    (Cslib.Combinatorics.Words.IsPrimitive, no nontrivial rotation fixes the word). The example \
    {aab, abb} is therefore also an infix code of primitive words that is not solid, which \
    gives the properness of the inclusions in the infix codes and in the languages of \
    primitive words."
