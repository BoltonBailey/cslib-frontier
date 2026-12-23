/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Precircular

/-!
# Collected results: precircular codes and Theorem 7.1 of Jürgensen–Konstantinidis
-/

register_result "precircular-codes-hierarchy" where
  title := "Precircular codes lie between circular codes and codes, with selected inclusions \
    and incomparabilities of Theorem 7.1"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Condition (C_precirc); Theorem 7.1 and Fig. 7.1 (selected inclusions and \
        incomparabilities not involving 𝒦_ζ)",
      locator := "Section 6, p. 557; Section 7, pp. 558–560" }
  ]
  theorems := [
    Cslib.Language.IsPrecircularCode.isUniquelyDecodable,
    Cslib.Language.IsCircularCode.isPrecircularCode,
    Cslib.Language.isNegOmegaCode_of_hasDecipheringDelay_reverse,
    Cslib.Language.isPrecircularCode_incomparable,
    Cslib.Language.isCircularCode_incomparable,
    Cslib.Language.hasDecipheringDelay_and_reverse_incomparable
  ]
  corollaries := [
    Cslib.Language.isPrecircularCode_reverse_iff,
    Cslib.Language.IsCircularCode.reverse,
    Cslib.Language.isPrecircularCode_omegaCodeExample,
    Cslib.Language.isCircularCode_circularCodeExample,
    Cslib.Language.not_isOmegaCode_circularCodeExample
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19675 (commit \
    43a1fb5283) and codex-source-19675-r2 (commit 6b7ca6f5e2) against \
    JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, §§6–7, printed pp. 557–560, \
    with Fig. 7.1 and witnesses K₀–K₅, from the rendered Springer-layout pages), confirming the \
    `ts = v₀` correction against Devolder–Timmerman (1992), p. 372; \
    https://github.com/cslib-community/cslib-frontier/pull/19675#pullrequestreview-6432219352, \
    https://github.com/cslib-community/cslib-frontier/pull/19675#pullrequestreview-6432500506; \
    agent review, not human review."
  scope := "Defines precircular codes (`IsPrecircularCode K`: for codewords `u₀, …, \
    u_{n-1}` with `n ≥ 1`, `v₀, …, v_{m-1}` and a cut `v₀ = t s`, `u₀ ⋯ u_{n-1} = \
    s v₁ ⋯ v_{m-1} t` implies that `[u₀, …, u_{n-1}]` is a rotation of `[v₀, …, \
    v_{m-1}]`). The printed condition (C_precirc) on p. 557 has `st = v₀`; read \
    literally it makes the chapter's own `K₂ = {0, 01, 11}` non-precircular, \
    contradicting Theorem 7.1, so the rotation reading `ts = v₀` is formalized; \
    the order `ts = v₀` agrees with Devolder–Timmerman (the chapter's [21]), p. 372; \
    the chapter's [19] (Devolder 1993) was not consulted. Proves 𝓛_circular ⊆ 𝓛_precirc for \
    languages of nonempty words, 𝓛_precirc ⊆ 𝒦_*, 𝓛_ldecodable ⊆ 𝒦_−ω, invariance \
    of precircularity and circularity under reversal, and, with the witnesses K₀ = \
    {00}, K₁ = {01, 10}, K₂ = {0, 01, 11}, K₃ = {0, 10, 11}, K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ \
    | n ≥ 1} and its reversal K₅ over `Bool`, that 𝓛_precirc and 𝓛_circular are \
    each incomparable with 𝒦_ω, 𝒦_−ω, 𝓛_rdecodable and 𝓛_ldecodable, that K₀ is \
    precircular but not circular, that K₁ is a code but not precircular, and that \
    𝓛_ldecodable is incomparable with 𝒦_ω and 𝓛_rdecodable and 𝓛_rdecodable with \
    𝒦_−ω. Right decodability is `∃ d, HasDecipheringDelay K d` (Definition 4.4, \
    noiseless channel, η = *) and left decodability is its dual on reversed words. \
    The source routes K₀ through ζ-codes; here K₀ is shown precircular directly. \
    The edges at 𝒦_ζ (𝓛_unif-synch ⊆ 𝒦_ζ, 𝒦_ζ ⊆ 𝓛_precirc and the incomparabilities \
    with 𝒦_ζ), the code of Theorem 4.6, and the properness of 𝓛_rdecodable ⊊ 𝒦_ω, \
    𝓛_ldecodable ⊊ 𝒦_−ω and of the inclusions of 𝓛_unif-synch are formalized in \
    `zeta-codes-hierarchy`."
