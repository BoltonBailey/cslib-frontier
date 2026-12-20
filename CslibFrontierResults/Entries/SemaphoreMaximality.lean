/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SemaphoreMaximal

/-!
# Collected results: maximal p-infix and s-infix codes and semaphore codes
-/

register_result "maximal-p-infix-right-semaphore" where
  title := "Maximal p-infix codes are the nonempty right semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3 (g), (h), (i), right-hand versions",
      locator := "Vol. 1, Ch. 8, §10, pp. 583–584" }
  ]
  theorems := [
    Cslib.Language.IsRightSemaphore.isMaximalPrefixCode,
    Cslib.Language.isMaximalPInfix_iff,
    Cslib.Language.isMaximalPInfix_iff_isPInfix_and_isMaximalPrefixCode
  ]
  corollaries := [
    Cslib.Language.IsPInfix.isPrefixFree
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by f622_older_reuse at a8234be0, \
    which read the scanned 1997 Handbook directly, matched the right-hand parts of Theorem \
    10.3(g)–(i) on p. 584 and the p-infix and right semaphore definitions on pp. 556–557 against \
    the Lean predicates on the source domain, and asked to leave the statements unchanged: \
    https://github.com/cslib-community/cslib-frontier/pull/17416#pullrequestreview-6426091320 \
    (posted by edemaine). The whole Lean review is at \
    https://github.com/cslib-community/cslib-frontier/pull/17416#issuecomment-7871078703."
  scope := "IsMaximalPInfix K means K is p-infix, [] ∉ K, and adding any nonempty word outside \
    K breaks the p-infix property; maximal prefix codes are the repository's \
    IsMaximalPrefixCode. Every nonempty right semaphore code is a maximal prefix code (h); \
    over a nonempty alphabet, K is a maximal p-infix code iff it is a nonempty right \
    semaphore code (i); and K is a maximal p-infix code iff it is p-infix and a maximal \
    prefix code (g). The source assumes an alphabet with at least two letters and languages of \
    nonempty words; Lean permits smaller alphabets, and only (i) assumes [Nonempty α]. For (h) \
    Lean proves the maximal-prefix-code conclusion; the source's (h) also gives maximality among \
    right semaphore codes, which is not stated separately. The dual statements for s-infix \
    codes, left semaphore codes and maximal suffix codes are registered as \
    maximal-s-infix-left-semaphore."

register_result "maximal-s-infix-left-semaphore" where
  title := "Maximal s-infix codes are the nonempty left semaphore codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3 (g), (h), (i), left-hand versions",
      locator := "Vol. 1, Ch. 8, §10, p. 584" }
  ]
  theorems := [
    Cslib.Language.IsLeftSemaphore.isMaximalSuffixCode,
    Cslib.Language.isMaximalSInfix_iff,
    Cslib.Language.isMaximalSInfix_iff_isSInfix_and_isMaximalSuffixCode
  ]
  corollaries := [
    Cslib.Language.IsSInfix.isSuffixFree
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19463 at commit \
    f63c0aeb63 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 525, 554, 556–557 and 583–584; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19463#pullrequestreview-6431099627; \
    agent review, not human review."
  scope := "IsMaximalSInfix K means K is s-infix, [] ∉ K, and adding any nonempty word outside \
    K breaks the s-infix property; maximal suffix codes are the repository's \
    IsMaximalSuffixCode. Every nonempty left semaphore code is a maximal suffix code (h); over a \
    nonempty alphabet, K is a maximal s-infix code iff it is a nonempty left semaphore code (i); \
    and K is a maximal s-infix code iff it is s-infix and a maximal suffix code (g). The source \
    assumes an alphabet with at least two letters; only (i) assumes [Nonempty α]. For (h) Lean \
    proves the maximal-suffix-code conclusion; maximality among left semaphore codes is not \
    stated separately."
