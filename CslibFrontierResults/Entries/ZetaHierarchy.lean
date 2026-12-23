/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ZetaHierarchy

/-!
# Collected results: ζ-codes in the hierarchy of Theorem 7.1 of Jürgensen–Konstantinidis
-/

register_result "zeta-codes-hierarchy" where
  title := "Uniformly synchronous codes are ζ-codes, properly, and the edges of Fig. 7.1 at the \
    ζ-codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.6 (𝓛_unif-synch ⊊ 𝒦_ζ, with the code {010, 20} ∪ 2(001)*); \
        Theorem 7.1 and Fig. 7.1 (the inclusions and incomparabilities involving 𝒦_ζ, and the \
        properness of the inclusions of 𝓛_unif-synch, 𝓛_rdecodable and 𝓛_ldecodable); the \
        p. 557 remark that 𝓛_precirc properly contains 𝒦_ζ",
      locator := "Section 4, pp. 540–541; Section 6, p. 557; Section 7, pp. 558–560" }
  ]
  theorems := [
    Cslib.Language.IsUniformlySynchronous.isZetaCode,
    Cslib.Language.exists_isZetaCode_not_isUniformlySynchronous,
    Cslib.Language.IsZetaCode.isPrecircularCode,
    Cslib.Language.isZetaCode_incomparable,
    Cslib.Language.exists_not_isUniformlySynchronous,
    Cslib.Language.exists_isOmegaCode_not_hasDecipheringDelay
  ]
  corollaries := [
    Cslib.Language.isZetaCode_zetaCodeExample,
    Cslib.Language.not_hasDecipheringDelay_zetaCodeExample,
    Cslib.Language.not_isUniformlySynchronous_zetaCodeExample,
    Cslib.Language.exists_shift_eq_of_zetaFlatten_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21288 at commit \
    969284f680 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    540–541 and 556–560 from rendered page images; scan SHA-256 10c9ada5…a83bab); it confirmed \
    that p. 560 contradicts p. 540 on the witness of Theorem 4.6 and that the p. 540 version is \
    correct: https://github.com/cslib-community/cslib-frontier/pull/21288#issuecomment-7988804434 \
    (failed on a junk witness) and the delta re-check by claude-source-21288-delta at commit \
    398ff0a0db, which confirmed the fix: \
    https://github.com/cslib-community/cslib-frontier/pull/21288#issuecomment-7988952526; agent \
    review, not human review."
  scope := "ζ-codes are `IsZetaCode` (entry `zeta-codes`); uniform synchronization is \
    `IsUniformlySynchronous K d` of a code `K` (Definition 4.2, noiseless channel, η = *); \
    right decodability is `∃ d, HasDecipheringDelay K d` and left decodability its dual on \
    reversed words; precircularity is `IsPrecircularCode` with the rotation reading `ts = v₀` \
    (entry `precircular-codes-hierarchy`). Proves Theorem 4.6: a uniformly synchronous code is \
    a ζ-code, following the source's reduction to a common cut point of two factorizations \
    over an ω-code and (−ω)-code, with the cut point found by a direct synchronization \
    argument instead of the argument of Fig. 4.1; and `{010, 20} ∪ 2(001)*` over \
    `Fin 3` is a ζ-code (stated without proof in the source) and not right decodable (the \
    source cites [128]), hence not uniformly synchronous. Proves 𝒦_ζ ⊆ 𝓛_precirc (the \
    source cites [21]; the proof here is original) and, with the witnesses K₀ = {00}, \
    K₁ = {01, 10}, K₂ = {0, 01, 11}, K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1} over `Bool`, the \
    code of Theorem 4.6 and its reversal, that this inclusion is proper, that 𝒦_ζ is \
    incomparable with 𝓛_circular, 𝓛_rdecodable and 𝓛_ldecodable, and that 𝓛_unif-synch is \
    properly contained in 𝓛_rdecodable, 𝓛_ldecodable and 𝓛_circular (the source cites [4]; \
    here via Theorem 4.6 and K₁, K₄), and that 𝓛_rdecodable ⊊ 𝒦_ω and 𝓛_ldecodable ⊊ 𝒦_−ω \
    are proper (the source cites [128]; here via the code of Theorem 4.6). The source's \
    sentence on p. 560 that the code of Theorem 4.6 is in 𝓛_rdecodable but not in 𝒦_ζ \
    contradicts its proof of Theorem 4.6 (p. 540); the opposite, as on p. 540, is proved. \
    References [4], [21] and [128] were not consulted. Not covered: noisy channels and \
    bounded index sets."
