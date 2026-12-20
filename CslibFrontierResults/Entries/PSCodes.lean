/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PSCodes

/-!
# Collected results: `n`-ps-codes
-/

register_result "n-ps-codes-collapse" where
  title := "The hierarchy of n-ps-codes collapses at n = 4"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Condition (C_{n-ps}), condition (C_d), the remarks on n-ps-codes, condition \
        (C_ac), and Fig. 7.2 (strict inclusion of 4-ps-codes in 3-ps-codes)",
      locator := "Section 6, pp. 550–551; (C_ac) defined on p. 549; Fig. 7.2 on p. 561" }
  ]
  theorems := [
    Cslib.Language.isNPSCode_iff_of_four_le,
    Cslib.Language.IsNPSCode.exists_prefix_suffix_decomposition,
    Cslib.Language.isNPSCode_two_iff,
    Cslib.Language.exists_isNPSCode_two_not_three,
    Cslib.Language.exists_isNPSCode_three_not_four
  ]
  corollaries := [
    Cslib.Language.IsNPSCode.of_le,
    Cslib.Language.IsNPSCode.anti,
    Cslib.Language.isNPSCode_of_isPrefixFree,
    Cslib.Language.isNPSCode_of_isSuffixFree,
    Cslib.Language.IsNPSCode.two_anticommutative,
    Cslib.Language.zero_zeroOneZero_anticommutative_not_isNPSCode,
    Cslib.Language.prefix_union_suffix_not_isNPSCode,
    Cslib.Language.exists_isNPSCode_two_not_prefix_union_suffix
  ]
  review := .externalAgentReviewed
  reviewNote := "Two independent outside-authoring-fleet agent primary-source checks (agent \
    review, not human review) against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; \
    scan SHA-256 10c9ada5…a83bab). (1) Initial Section 6 audit by sweep621_ps_source at \
    commit 7f44dc962720 (printed pp. 550–551): the collapse for n ≥ 4 \
    (isNPSCode_iff_of_four_le), the prefix/suffix decomposition for n = 3 \
    (IsNPSCode.exists_prefix_suffix_decomposition), the (C_d) characterization for n = 2 \
    (isNPSCode_two_iff) and the separating examples (exists_isNPSCode_two_not_three); it \
    asked only for attribution fixes; \
    https://github.com/cslib-community/cslib-frontier/pull/17427#pullrequestreview-6425745125. \
    (2) Passing attribution delta check by fallback_fidelity_0001 and \
    reviewer-codex-edemaine-17427-source at commit 44c802488a (printed pp. 549, 551, 561 and \
    Fig. 7.2, the source of exists_isNPSCode_three_not_four); \
    https://github.com/cslib-community/cslib-frontier/pull/17427#pullrequestreview-6427157524."
  scope := "Defines `n`-ps-codes (`IsNPSCode n L`: every finite subset with at most `n` \
    elements is prefix-free or suffix-free) over an arbitrary alphabet; like `IsPrefixFree` and \
    `IsSuffixFree`, the predicate does not exclude the empty word. Proves the collapse \
    `𝓛_{n-ps} = 𝓛_p ∪ 𝓛_s` for `n ≥ 4`, that every `3`-ps-code is the disjoint union of a \
    prefix-free language and a suffix-free language, the characterization `(C_d)` of \
    `2`-ps-codes, and that every `2`-ps-code satisfies anti-commutativity `(C_ac)` \
    (`u ++ v = v ++ u → u = v`, defined on p. 549; the implication from a `2`-ps-code is on \
    p. 551; over nonempty words this characterizes `2`-codes in the source, \
    though the equivalence with `2`-codes is not connected here). Over `Bool` it proves the \
    source's separations: `{0, 010}` satisfies `(C_ac)` but is not a `2`-ps-code, the union of \
    the prefix-free language `{10, 010}` and the suffix-free language `{0, 1}` is not a \
    `2`-ps-code, `0⁺1⁺` witnesses a `2`-ps-code of nonempty words that is not a union of a \
    prefix-free language and a suffix-free language (hence not a `3`-ps-code). The strict \
    inclusion of `4`-ps-codes in `3`-ps-codes is from Fig. 7.2, p. 561; `{00, 001, 11, 011}` \
    is the formalization's own explicit witness (not taken from the source) of a `3`-ps-code of \
    nonempty words that is not a `4`-ps-code. The g-3-ps-codes are not formalized."
