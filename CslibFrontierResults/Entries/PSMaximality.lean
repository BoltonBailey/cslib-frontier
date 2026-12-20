/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PSMaximal

/-!
# Collected results: maximal `n`-ps-codes
-/

register_result "maximal-n-ps-codes" where
  title := "Maximal 3-ps-codes from maximal prefix and suffix codes; maximal 2-ps-codes are dense"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3(a), (b), (d), (e), with Lemma 10.1 applied via the inclusions \
        𝓛_p ⊆ 𝓛_{n-ps} and 𝓛_s ⊆ 𝓛_{n-ps} (for every n)",
      locator := "Section 10, pp. 582–583 (density and maximality defined on p. 582)" }
  ]
  theorems := [
    Cslib.Language.IsLeftDenseLanguage.isMaximalNPSCode_three_iff,
    Cslib.Language.IsMaximalPrefixCode.isMaximalSuffixCode_iff_isMaximalNPSCode_three,
    Cslib.Language.IsNPSCode.not_isMaximalNCode_two,
    Cslib.Language.IsMaximalNPSCode.isDenseLanguage,
    Cslib.Language.IsMaximalPrefixCode.isMaximalNPSCode_three
  ]
  corollaries := [
    Cslib.Language.IsRightDenseLanguage.isMaximalNPSCode_three_iff,
    Cslib.Language.IsMaximalSuffixCode.isMaximalPrefixCode_iff_isMaximalNPSCode_three,
    Cslib.Language.IsMaximalNPSCode.isMaximalPrefixCode,
    Cslib.Language.IsMaximalNPSCode.isMaximalSuffixCode,
    Cslib.Language.IsLeftDenseLanguage.isPrefixFree,
    Cslib.Language.IsRightDenseLanguage.isSuffixFree
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19816 at commit \
    6192664912 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 549–551 and 582–583; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19816#pullrequestreview-6433082867; \
    agent review, not human review."
  scope := "Defines maximal `n`-ps-codes and maximal `n`-codes (maximality among sets of \
    nonempty words, so `[]` is excluded, under insertion of one nonempty word, as for \
    `IsMaximalPrefixCode`), and dense, left dense and right dense languages. The source defines \
    density and right density (p. 582) but not left density, which is taken as the mirror \
    image (every word is a suffix of a word of the language). Item (a) is stated for every \
    left (right) dense language, without the source's hypothesis that it is a prefix (suffix) \
    code: a left (right) dense `3`-ps-code is prefix-free (suffix-free), and a maximal prefix \
    (suffix) code is prefix-free (suffix-free) by definition. The source gives no proofs for \
    these items (it cites [49]); the proofs are original. Items (a), (b) and (e) hold over any \
    alphabet. Item (d) assumes two distinct letters (`Nontrivial α`), which the source assumes \
    throughout (p. 522); private examples check that both parts of (d) fail over a one-letter \
    alphabet. Theorem 10.3(c) and (f) are not formalized."
