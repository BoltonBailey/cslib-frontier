/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.NCodes
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem
import CslibFrontier.Foundations.Combinatorics.Words.Primitive

/-!
# Collected results: n-codes
-/

register_result "n-codes-hierarchy" where
  title := "n-codes: the hierarchy, 2-codes as anti-commutative languages, and separating examples"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "§6, the classes of n-codes and 2-codes",
      locator := "Vol. 1, Ch. 8, §6, p. 549" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_iff_forall,
    Cslib.Language.isUniquelyDecodable_pair_iff,
    Cslib.Language.isNCode_two_iff,
    Cslib.Language.isNCode_two_iff_primitive,
    Cslib.Language.isNCode_insert_flatten,
    Cslib.Language.not_isNCode_insert_flatten
  ]
  corollaries := [
    Cslib.Language.IsNCode.of_le,
    Cslib.Language.IsNCode.anti,
    Cslib.Language.isNCode_one_iff,
    Cslib.Combinatorics.Words.isPrimitive_iff_forall_wordPow,
    Cslib.Combinatorics.Words.exists_isPrimitive_pow,
    Cslib.Combinatorics.Words.exists_common_root_of_not_isUniquelyDecodable_pair
  ]
  review := .recorded
  scope := "IsNCode n K means every subset of K with at most n elements is a code \
    (InformationTheory.IsUniquelyDecodable). Covered: a language is a code iff it is an n-code \
    for all n, and n-codes decrease with n; the 1-codes are the languages without the empty \
    word; a set {u, v} of distinct words is a code iff uv ≠ vu, via the two-word \
    defect theorem, so the 2-codes are the anti-commutative languages without the empty word, \
    equivalently the languages without the empty word containing at most one power of each \
    primitive word; and if K is a code and w₁, …, wₙ are distinct words of K, then \
    K ∪ {w₁ ⋯ wₙ} is an n-code and, for n ≠ 1, not an (n + 1)-code (the chapter states this \
    without a restriction on n; Lean makes the n = 1 exception explicit and also covers n = 0). \
    Primitive words are Cslib.Combinatorics.Words.IsPrimitive (nonempty and equal to no \
    nontrivial rotation), shown equivalent to being nonempty and not a proper power \
    (isPrimitive_iff_forall_wordPow). Not formalized: the p. 549 result on powers of primitive \
    words in n-codes for n ≥ 3 and the p. 549 result on the arity of minimal dependence \
    systems; broader coverage of the chapter is tracked in #14856."
