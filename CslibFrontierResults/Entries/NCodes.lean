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
  title := "n-codes: the hierarchy, 2-codes, separating examples, and primitive-word powers"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "§6, the classes of n-codes and 2-codes, and powers of primitive words in \
        n-codes for n ≥ 3",
      locator := "Vol. 1, Ch. 8, §6, p. 549" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_iff_forall,
    Cslib.Language.isUniquelyDecodable_pair_iff,
    Cslib.Language.isNCode_two_iff,
    Cslib.Language.isNCode_two_iff_primitive,
    Cslib.Language.isNCode_insert_flatten,
    Cslib.Language.not_isNCode_insert_flatten,
    Cslib.Language.IsNCode.infinite_setOf_forall_wordPow_notMem
  ]
  corollaries := [
    Cslib.Language.IsNCode.of_le,
    Cslib.Language.IsNCode.anti,
    Cslib.Language.isNCode_one_iff,
    Cslib.Combinatorics.Words.isPrimitive_iff_forall_wordPow,
    Cslib.Combinatorics.Words.exists_isPrimitive_pow,
    Cslib.Combinatorics.Words.exists_common_root_of_not_isUniquelyDecodable_pair,
    Cslib.Combinatorics.Words.isPrimitive_of_count_eq_one,
    Cslib.Language.isNCode_two_setOf_isPrimitive,
    Cslib.Language.not_isNCode_three_of_append_eq_wordPow,
    Cslib.Language.isUniquelyDecodable_singleton_unit_and_setOf_forall_wordPow_notMem_eq_empty
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab): the n-code hierarchy and \
    two-word characterizations, \
    https://github.com/cslib-community/cslib-frontier/pull/17425#issuecomment-7877796706 and \
    the delta \
    https://github.com/cslib-community/cslib-frontier/pull/17425#issuecomment-7878625294; \
    the powers-of-primitive-words result by codex-source-19465 at commit ee8ee156ef (printed \
    pp. 516, 522, 525, 546–549 and 555), \
    https://github.com/cslib-community/cslib-frontier/pull/19465#pullrequestreview-6431101376; \
    agent review, not human review."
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
    (isPrimitive_iff_forall_wordPow). For n ≥ 3, every n-code over an alphabet with two \
    distinct letters has infinitely many primitive words w with no power w^m in it. This \
    matches the chapter-wide convention of a finite alphabet with |X| > 1 (p. 522); the Lean \
    statement keeps the two letters and drops finiteness. Over one letter the code {a} is a \
    counterexample, and \
    n ≥ 3 is sharp because the primitive words form a 2-code. The p. 549 result on the arity \
    of dependence systems defining the n-codes is in the code-dependence-systems entry. \
    Broader coverage of the chapter is tracked in #14856."
