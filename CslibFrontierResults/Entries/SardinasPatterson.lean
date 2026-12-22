/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.SardinasPatterson

/-!
# Collected results: Sardinas–Patterson decision procedure for finite word codes
-/

register_result "sardinas-patterson-finite-word-codes" where
  title := "Sardinas–Patterson decision procedure for unique decodability of finite word codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.2 (finite-language, unrestricted-concatenation specialization)",
      locator := "Section 3, p. 527 (Theorem 3.2); Section 4, p. 533" },
    { paper := SardinasPatterson1953,
      theorem := unverified,
      locator := "pp. 104–108" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_iff_not_isResidual_nil,
    Cslib.Language.sardinasPatterson_eq_true_iff
  ]
  corollaries := [
    Cslib.Language.isResidual_nil_iff_exists_mem,
    Cslib.Language.reachResiduals_fixpoint,
    Cslib.Language.mem_reachResiduals,
    Cslib.Language.initialResiduals_eq_empty_iff,
    Cslib.Language.reachResiduals_eq_empty_iff
  ]
  review := .recorded
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-sardinas-patterson-finite-word-codes at commit 2ce9e36e0a failed on the \
    citation only: \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957785652. \
    After the locator and scope were corrected, the re-check by claude-source-sardinas-recheck \
    at commit 080fb0d367 passed against JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan \
    SHA-256 10c9ada5…a83bab, printed pp. 522, 525–527 and 533 rendered as images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957966785; \
    agent review, not human review. That re-check supports only the finite decision result \
    (`sardinasPatterson_eq_true_iff`); the residual characterization for arbitrary \
    languages needs SardinasPatterson1953, which was not inspected, so the entry stays \
    recorded."
  scope := "Proves the Sardinas–Patterson characterization for arbitrary languages \
    `S : Set (List α)` over an arbitrary alphabet `α` against Mathlib's \
    `InformationTheory.IsUniquelyDecodable S` (injectivity of `List.flatten` on lists of \
    codewords, excluding `[] ∈ S` and accepting `∅`), together with a terminating executable \
    finite residual search (`sardinasPatterson` and computable `Decidable` instance \
    `instDecidableIsUniquelyDecodableFinset`) for any finite code `C : Finset (List α)` with \
    `[DecidableEq α]`, and its prefix-code specialization (`initialResiduals_eq_empty_iff`, \
    `reachResiduals_eq_empty_iff`). Formalizes the finite-language, unrestricted-concatenation \
    specialization of Theorem 3.2 (Jürgensen and Konstantinidis 1997, Section 3, p. 527), \
    which Section 4, p. 533 names as the Sardinas–Patterson theorem. The chapter supports \
    the decidability statement for finite languages; the residual characterization itself \
    is from SardinasPatterson1953 (cited by the chapter as [115]), whose text has not been \
    inspected."
