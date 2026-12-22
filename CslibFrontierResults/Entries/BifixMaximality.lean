/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.BifixMaximal

/-!
# Collected results: maximal bifix codes
-/

register_result "maximal-bifix-codes" where
  title := "Maximal bifix codes are maximal prefix codes or maximal suffix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3(j) and three bifix instances of Lemma 10.1",
      locator := "Section 10, pp. 582–584" }
  ]
  theorems := [
    Cslib.Language.IsMaximalBifixCode.isMaximalPrefixCode_or_isMaximalSuffixCode
  ]
  corollaries := [
    Cslib.Language.IsMaximalPrefixCode.isMaximalBifixCode,
    Cslib.Language.IsMaximalSuffixCode.isMaximalBifixCode,
    Cslib.Language.IsMaximalCode.isMaximalBifixCode
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-maximal-bifix-codes at commit 2ce9e36e0a against JurgensenKonstantinidis1997 \
    (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957783758; \
    agent review, not human review."
  scope := "Defines maximal suffix codes and maximal bifix codes (maximality among suffix-free, \
    respectively prefix- and suffix-free, sets of nonempty words, under insertion of a nonempty \
    word) over an arbitrary alphabet, alongside the existing `IsMaximalPrefixCode` and \
    `IsMaximalCode`. Proves Theorem 10.3(j) (a maximal bifix code is a maximal prefix code or a \
    maximal suffix code) and the instances of Lemma 10.1 for bifix codes (which in particular \
    yield (d3) ⇒ (d1) of Theorem 10.1 without thinness). The other directions of \
    Theorem 10.1(d) are proved for finite languages in \
    `finite-maximal-bifix-codes`; for infinite thin languages they are \
    not formalized."
