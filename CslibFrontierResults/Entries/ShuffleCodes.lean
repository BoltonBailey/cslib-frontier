/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ShuffleCodes

/-!
# Collected results: shuffle codes of index `n`
-/

register_result "shuffle-codes-of-index-n" where
  title := "Shuffle codes of index n: index-one classes and the inclusions of Fig. 6.1"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions (C_in), (C_on), (C_pn), (C_sn); Fig. 6.1",
      locator := "Section 6, pp. 552–553" }
  ]
  theorems := [
    Cslib.Language.isAntichain_pShuffle_of_iShuffle,
    Cslib.Language.isAntichain_sShuffle_of_iShuffle,
    Cslib.Language.isAntichain_pShuffle_of_oShuffle,
    Cslib.Language.isAntichain_sShuffle_of_oShuffle,
    Cslib.Language.isAntichain_iShuffle_of_oShuffle_succ,
    Cslib.Language.isAntichain_oShuffle_of_iShuffle_succ,
    Cslib.Language.isAntichain_iShuffle_of_pShuffle_succ,
    Cslib.Language.isAntichain_iShuffle_of_sShuffle_succ,
    Cslib.Language.isAntichain_oShuffle_of_pShuffle_succ,
    Cslib.Language.isAntichain_oShuffle_of_sShuffle_succ
  ]
  corollaries := [
    Cslib.Language.isAntichain_pShuffle_one_iff,
    Cslib.Language.isAntichain_sShuffle_one_iff,
    Cslib.Language.isAntichain_iShuffle_one_iff,
    Cslib.Language.isAntichain_oShuffle_one_iff,
    Cslib.Language.isAntichain_pShuffle_of_succ,
    Cslib.Language.isAntichain_sShuffle_of_succ,
    Cslib.Language.isAntichain_iShuffle_of_succ,
    Cslib.Language.isAntichain_oShuffle_of_succ,
    Cslib.Language.isOutfixFree_of_isAntichain_pShuffle,
    Cslib.Language.isOutfixFree_of_isAntichain_sShuffle,
    Cslib.Language.isOutfixFree_of_isAntichain_iShuffle,
    Cslib.Language.isOutfixFree_of_isAntichain_oShuffle,
    Cslib.Language.isAntichain_oShuffle_two_of_pShuffle,
    Cslib.Language.isAntichain_oShuffle_two_of_sShuffle,
    Cslib.Language.isAntichain_oShuffle_two_of_iShuffle
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8, printed pp. 552–554, with pp. 516 and 522; scan SHA-256 \
    10c9ada5…a83bab): firsthand check by co18898-shuffle-source at commit a08bc36235, which \
    passed the definitions and index-one classes and asked for the infix half of the lower \
    Fig. 6.1 connector, \
    https://github.com/cslib-community/cslib-frontier/pull/17422#issuecomment-7878359953; \
    delta check of the added bridges and the four lower-connector inclusions by \
    coordinator-codex-edemaine at commit f51e95a101, \
    https://github.com/cslib-community/cslib-frontier/pull/17422#issuecomment-7879025306. \
    Since then the finiteness and hypercode results were moved to a follow-up entry at the \
    checker's request, and, at reviewer request, the class predicate `IsShuffleFree R L` \
    (`∀ u ∈ L, ∀ v ∈ L, R u v → u = v`) was replaced by the equivalent Mathlib \
    `IsAntichain R L` and the theorems renamed accordingly; the relations and indices are \
    unchanged. Agent review, not human review."
  scope := "Defines the four insertion relations of index `n` (`IShuffle`, `OShuffle`, \
    `PShuffle`, `SShuffle`) through lists of interleaved pairs, and the corresponding classes \
    of `iₙ`-, `oₙ`-, `pₙ`- and `sₙ`-codes as the antichains (Mathlib's `IsAntichain`) for these \
    relations. Like the repository's `IsPrefixFree`, these classes do not exclude the empty \
    word. Proves that index `1` gives the prefix, suffix, infix and outfix codes, and all \
    non-strict inclusions of the full Fig. 6.1 diagram (each class decreasing in `n`, \
    `iₙ ∪ oₙ ⊆ pₙ ∩ sₙ`, \
    `iₙ₊₁ ∪ oₙ₊₁ ⊆ iₙ ∩ oₙ`, `pₙ₊₁ ∪ sₙ₊₁ ⊆ iₙ ∩ oₙ`), and, as consequences, that shuffle codes \
    of index `n ≥ 2` (`n ≥ 1` for `oₙ`) are outfix codes and those of index `n ≥ 3` are \
    `o₂`-codes. Properness of the inclusions (the separating languages of the source) is in the \
    entry `shuffle-codes-of-index-n-properness`. Extensions: the source assumes an alphabet \
    with more than one letter (p. 522) and indices starting at `1` (p. 516); the Lean \
    statements admit empty and unary alphabets and index `0`, and no alphabet size bound is \
    needed."
