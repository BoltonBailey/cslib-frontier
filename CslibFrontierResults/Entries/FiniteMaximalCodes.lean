/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.BifixMaximal
import CslibFrontier.Computability.Languages.Code.FiniteMaximal
import CslibFrontier.Computability.Languages.Code.KraftMaximal

/-!
# Collected results: Theorem 10.1(c)–(f) of Jürgensen–Konstantinidis for finite languages
-/

register_result "finite-maximal-prefix-codes" where
  title := "A finite language is a maximal prefix code iff it is a prefix code and a maximal \
    code; every finite prefix code extends to a finite maximal prefix code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1(c), for finite languages; claim that every finite prefix code \
        can be embedded in a finite maximal prefix code (attributed to [109])",
      locator := "Section 10, pp. 582 and 585" }
  ]
  theorems := [
    Cslib.Language.isMaximalPrefixCode_iff_isPrefixFree_and_isMaximalCode,
    Cslib.Language.exists_maximalPrefixCode_superset
  ]
  corollaries := [
    Cslib.Language.IsMaximalCode.isMaximalPrefixCode_of_isPrefixFree,
    Cslib.Language.isMaximalPrefixCode_iff_kraft_eq_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20698 at commit \
    34fd90e0f9 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 537–539, 549–551, 556–557 and 582–585, pp. 538, 556, 582–583 and 585 from \
    rendered page images; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20698#issuecomment-7944876695. \
    Independent primary-source check outside the authoring fleet by codex-source-20698 \
    (Codex, for Erik Demaine) at commit a38fbbd40b, reading rendered pp. 538, 556, 582–583 \
    and 585 and pp. 522, 524–525, 531, 550–551 and 584 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20698#issuecomment-7945860215. \
    Agent reviews, not human review."
  scope := "Theorem 10.1(c) for finite languages over an arbitrary alphabet (the source states \
    it for thin languages over an alphabet with at least two letters): `IsMaximalPrefixCode S ↔ \
    IsPrefixFree S ∧ IsMaximalCode S` for a finset `S`. `IsMaximalPrefixCode` (maximal among \
    prefix-free sets of nonempty words, under insertion of a nonempty word) and \
    `IsMaximalCode` (maximal among uniquely decodable sets, under insertion) are inclusion \
    maximality in the source's sense. The prefix code `S` is in `X⁺` because a maximal code \
    does not contain `[]`. For a prefix-free `S` with `[] ∉ S` over a finite nonempty \
    alphabet, `IsMaximalPrefixCode S` is also equivalent to Kraft sum `1` \
    (`isMaximalPrefixCode_iff_kraft_eq_one`); over an infinite alphabet no \
    finite language is a maximal prefix code. Also records the p. 585 claim (credited there \
    to [109]) that every finite prefix code over a finite alphabet extends to a finite \
    maximal prefix code (which is also a maximal code). Not covered: (c) for infinite thin \
    languages."

register_result "finite-maximal-bifix-codes" where
  title := "A finite language is a maximal bifix code iff it is a bifix code and a maximal code \
    iff it is a maximal prefix code and a maximal suffix code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1(d), for finite languages; Lemma 10.1 for suffix codes",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.tfae_isMaximalBifixCode
  ]
  corollaries := [
    Cslib.Language.IsMaximalCode.isMaximalSuffixCode_of_isSuffixFree
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20698 at commit \
    34fd90e0f9 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 537–539, 549–551, 556–557 and 582–585, pp. 538, 556, 582–583 and 585 from \
    rendered page images; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20698#issuecomment-7944876695. \
    Independent primary-source check outside the authoring fleet by codex-source-20698 \
    (Codex, for Erik Demaine) at commit a38fbbd40b, reading rendered pp. 538, 556, 582–583 \
    and 585 and pp. 522, 524–525, 531, 550–551 and 584 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20698#issuecomment-7945860215. \
    Agent reviews, not human review."
  scope := "Theorem 10.1(d) for finite languages over an arbitrary alphabet (the source states \
    it for thin languages over an alphabet with at least two letters): for a finset `S`, \
    (d1) `IsMaximalBifixCode S`, (d2) `IsBiprefix S ∧ IsMaximalCode S` and (d3) \
    `IsMaximalPrefixCode S ∧ IsMaximalSuffixCode S` are equivalent, with maximality under \
    insertion of a nonempty word as in `maximal-bifix-codes`. (d1) ⇒ (d2) uses Theorem \
    10.3(j) (a maximal bifix code is a maximal prefix or a maximal suffix code) and the finite \
    case of Theorem 10.1(c) and its reversal; (d2) ⇒ (d3) is Lemma 10.1. Not covered: (d) \
    for infinite thin languages."

register_result "finite-maximal-circular-decodable-codes" where
  title := "A finite language is maximal among circular (right decodable) codes iff it is a \
    circular (right decodable) code and a maximal code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1(e), (f), for finite languages; Lemma 10.1 (instance \
        with 𝓛' = 𝓛_code)",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.maximal_isCircularCode_iff,
    Cslib.Language.maximal_hasDecipheringDelay_iff
  ]
  corollaries := [
    Cslib.Language.IsMaximalCode.maximal
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20698 at commit \
    34fd90e0f9 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 537–539, 549–551, 556–557 and 582–585, pp. 538, 556, 582–583 and 585 from \
    rendered page images; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20698#issuecomment-7944876695. \
    Independent primary-source check outside the authoring fleet by codex-source-20698 \
    (Codex, for Erik Demaine) at commit a38fbbd40b, reading rendered pp. 538, 556, 582–583 \
    and 585 and pp. 522, 524–525, 531, 550–551 and 584 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20698#issuecomment-7945860215. \
    Agent reviews, not human review."
  scope := "Theorem 10.1(e) and (f) for finite languages over an arbitrary alphabet (the \
    source states them for thin languages over an alphabet with at least two letters). \
    𝓛-maximality (p. 582) is Mathlib's `Maximal P S`: `S` is maximal among `{K | [] ∉ K ∧ \
    IsCircularCode K}` iff `IsCircularCode S ∧ IsMaximalCode S`, and maximal among `{K | [] ∉ \
    K ∧ ∃ d, HasDecipheringDelay K d}` iff it has finite deciphering delay and is a maximal \
    code. 𝓛_circular is condition (C_circular) of p. 556 on languages of nonempty words, and \
    𝓛_rdecodable is right decodability with some delay `d` (Definition 4.4, noiseless channel, \
    η = *, p. 538), with `d` a bound as in `HasDecipheringDelay`. The converse directions are \
    Lemma 10.1 (`IsMaximalCode.maximal`). The forward directions use Schützenberger's theorem \
    for finite codes: a finite code that is not maximal is not complete, so a nonempty \
    unbordered word `y` that is no factor of a message can be added; this keeps circularity \
    and turns delay `d` into delay `d + |y|`. Not covered: (e) and (f) for infinite thin \
    languages."
