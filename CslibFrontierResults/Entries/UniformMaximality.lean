/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.UniformMaximal

/-!
# Collected results: infix, outfix and p-infix codes that are maximal prefix or suffix codes
-/

register_result "maximal-infix-uniform-codes" where
  title := "Infix codes that are maximal prefix or suffix codes are full uniform codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3 (l), (n) for infix codes, (o)",
      locator := "Vol. 1, Ch. 8, §10, p. 584" }
  ]
  theorems := [
    Cslib.Language.IsInfixFree.isMaximalUniformCode_of_isMaximalPrefixCode,
    Cslib.Language.IsInfixFree.isMaximalUniformCode_of_isMaximalSuffixCode,
    Cslib.Language.IsInfixFree.tfae_maximal,
    Cslib.Language.IsPInfix.isMaximalSuffixCode_iff,
    Cslib.Language.IsSInfix.isMaximalPrefixCode_iff
  ]
  corollaries := [
    Cslib.Language.isMaximalUniformCode_iff,
    Cslib.Language.IsMaximalUniformCode.isMaximalPrefixCode,
    Cslib.Language.IsMaximalUniformCode.isMaximalSuffixCode,
    Cslib.Language.IsMaximalUniformCode.isMaximalCode
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19463 at commit \
    f63c0aeb63 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 525, 554, 556–557 and 583–584; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19463#pullrequestreview-6431099627; \
    agent review, not human review."
  scope := "IsUniformCode L means all words of L have one common length n ≥ 1 (the source's \
    K ⊆ Xⁿ, p. 554), and IsMaximalUniformCode L means no nonempty word can be added keeping \
    this; isMaximalUniformCode_iff shows these are exactly the languages Xⁿ with n ≥ 1. Proves \
    (l): an infix code that is a maximal prefix code or a maximal suffix code is a maximal \
    uniform code; (n) for infix codes: being a maximal code, a maximal prefix code and a maximal \
    uniform code are equivalent; and (o): a p-infix (s-infix) code is a maximal suffix (prefix) \
    code iff it is a maximal uniform code. The source assumes an alphabet with at least two \
    letters; the Lean statements hold over any alphabet. Parts (m) and (n) for outfix codes are \
    registered separately as maximal-outfix-uniform-codes."

register_result "maximal-outfix-uniform-codes" where
  title := "Outfix codes that are maximal prefix or suffix codes are full uniform codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3 (m), (n) for outfix codes",
      locator := "Vol. 1, Ch. 8, §10, pp. 583–584" }
  ]
  theorems := [
    Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode,
    Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode,
    Cslib.Language.IsOutfixFree.tfae_maximal
  ]
  corollaries := [
    Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode_of_bddAbove,
    Cslib.Language.IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode_of_bddAbove,
    Cslib.Language.IsOutfixFree.tfae_maximal_of_bddAbove
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20426 at commit \
    c96ebeb780 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 525, 550, 552, 554 and 582–585, p. 584 from the rendered page image; scan \
    SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20426#issuecomment-7917040823; \
    agent review, not human review."
  scope := "Over a finite alphabet ([Finite α]; the source assumes a finite alphabet with at \
    least two letters, p. 522), proves (m): an outfix code that is a maximal prefix code or a \
    maximal suffix code is a maximal uniform code, i.e. of the form Xⁿ; and (n) for outfix codes: \
    being a maximal code, a maximal prefix code and a maximal uniform code are equivalent. One- \
    and zero-letter alphabets are allowed. Finiteness cannot be dropped: over ℕ the words \
    v ++ [|v|] with v[i] ≠ i for all i form an outfix code that is a maximal prefix code but not \
    a uniform code (a checked private example in the module). The corollaries prove (m) and (n) \
    over arbitrary alphabets for languages of bounded word length."
