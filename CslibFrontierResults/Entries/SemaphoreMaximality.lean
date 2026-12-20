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
# Collected results: maximal p-infix codes and right semaphore codes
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
    codes, left semaphore codes and maximal suffix codes are not formalized, and the remaining \
    parts of Theorem 10.3 are not covered."
