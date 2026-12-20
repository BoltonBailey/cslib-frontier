/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ShuffleCodeProperness

/-!
# Collected results: properness of the inclusions among shuffle codes of index `n`
-/

register_result "shuffle-codes-of-index-n-properness" where
  title := "Shuffle codes of index n: the separating languages showing Fig. 6.1 is proper"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Separating languages for Fig. 6.1 (\"All inclusions indicated are proper\")",
      locator := "Section 6, pp. 552–553" }
  ]
  theorems := [
    Cslib.Language.isAntichain_iShuffle_oShuffle_not_pShuffle_sShuffle_succ,
    Cslib.Language.isAntichain_pShuffle_sShuffle_not_iShuffle_oShuffle,
    Cslib.Language.isAntichain_oShuffle_not_iShuffle,
    Cslib.Language.isAntichain_iShuffle_not_oShuffle,
    Cslib.Language.isAntichain_pShuffle_not_sShuffle,
    Cslib.Language.isAntichain_sShuffle_not_pShuffle
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19462 at commit \
    1810198c7e against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516, 522, 552–553 and 605; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19462#pullrequestreview-6431097122; \
    agent review, not human review."
  scope := "Uses the shuffle-code classes of the entry `shuffle-codes-of-index-n` \
    (`IsAntichain` for `IShuffle`, `OShuffle`, `PShuffle`, `SShuffle`). For `n ≥ 1` and \
    over the alphabet `Bool` (`false` = 0, `true` = 1), proves the six separations stated on \
    p. 552: `{(0ᵏ1ᵏ)ⁿ0ᵏ | k ≥ 1}` is in `iₙ ∩ oₙ` but in neither `pₙ₊₁` nor `sₙ₊₁`; \
    `{(0ᵏ1ᵏ)ⁿ | k ≥ 1}` is in `pₙ ∩ sₙ` but in neither `iₙ` nor `oₙ`; `{(01)ⁿ0, 1ⁿ}` is in \
    `oₙ` but not `iₙ`; `{(01)ⁿ0, 0ⁿ⁺¹}` is in `iₙ` but not `oₙ`; `{1ⁿ, (01)ⁿ}` is in `pₙ` but \
    not `sₙ`; and `{1ⁿ, (10)ⁿ}` is in `sₙ` but not `pₙ`. With the inclusions of \
    `shuffle-codes-of-index-n`, these witness that every line of Fig. 6.1 is a proper \
    inclusion; the class-level strictness statements themselves are not restated. The source \
    writes `k ∈ ℕ` with `ℕ` the positive integers (p. 516); the Lean sets take `0 < k`. The \
    first and third separations are stated for every `n`, including `n = 0` (an extension, as \
    in `shuffle-codes-of-index-n`); the other four need `0 < n`. The handbook credits the two \
    block families `{(0ᵏ1ᵏ)ⁿ0ᵏ}` and `{(0ᵏ1ᵏ)ⁿ}` to D. Y. Long (its reference [90], p. 605), \
    which was not consulted."
