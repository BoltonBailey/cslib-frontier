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
    agent review, not human review. The \
    scope sentence on (c), edited in #20833, was checked by claude-source-20833: \
    https://github.com/cslib-community/cslib-frontier/pull/20833#issuecomment-7958056388."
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
    alphabet. Theorem 10.3(c) is the separate entry `no-three-ps-code-maximal-two-ps`; \
    Theorem 10.3(f) is not formalized."

register_result "no-three-ps-code-maximal-two-ps" where
  title := "No 3-ps-code is a maximal 2-ps-code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3(c)",
      locator := "Section 10, p. 583 (maximality defined on p. 582; n-ps-codes on pp. 550–551)" }
  ]
  theorems := [
    Cslib.Language.IsNPSCode.not_isMaximalNPSCode_two
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-20833 at commit \
    8fa85ecfe1 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 550–551 and 582–584 from rendered page images; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20833#issuecomment-7958056388; \
    agent review, not human review."
  scope := "Maximality is `IsMaximalNPSCode`: among sets of nonempty words, under insertion of \
    one nonempty word (equivalent to the source's superset maximality on p. 582, since \
    `2`-ps-codes are closed under subsets). The source cites [49] and gives no proof; the \
    proof is original. Two distinct letters are assumed (`Nontrivial α`), as in the source \
    (p. 522 and the hypothesis `|X| > 1` of Theorem 10.3); a private example checks that the \
    statement fails over a one-letter alphabet, where `{a}` is a `3`-ps-code and a maximal \
    `2`-ps-code. Finiteness of the alphabet is not used."
