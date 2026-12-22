/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPCode

/-!
# Collected results: PCP-indexed prefix, suffix, bifix, 4-ps and infix undecidability steps
-/

register_result "pcp-prefix-suffix-code-undecidability" where
  title := "Prefix, suffix, bifix, 4-ps and infix undecidability for PCP-indexed languages \
    (reduction steps)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "proof sketch of Theorem 9.5 (PCP reduction steps for prefix, suffix, bifix, 4-ps \
        and infix codes)",
      locator := "Section 3, p. 529; Section 9, pp. 581–582" }
  ]
  theorems := [
    Cslib.Language.PCPCode.not_computablePred_isPrefixFree_pcpPrefixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isSuffixFree_reverse_pcpPrefixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isInfixFree_pcpInfixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isBiprefix_pcpInfixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isPrefixFree_or_isSuffixFree_pcpInfixLanguage
  ]
  corollaries := [
    Cslib.Language.PCPCode.isPrefixFree_pcpPrefixLanguage_iff,
    Cslib.Language.PCPCode.isSuffixFree_reverse_pcpPrefixLanguage_iff,
    Cslib.Language.PCPCode.isInfixFree_pcpInfixLanguage_iff,
    Cslib.Language.PCPCode.isBiprefix_pcpInfixLanguage_iff,
    Cslib.Language.PCPCode.isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-pcp-prefix-suffix-code-undecidability at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957785039; \
    agent review, not human review."
  scope := "Formalizes only PCP-indexed reduction steps after the proof sketch of Theorem 9.5, \
    not the grammar-level theorem. For a PCP instance `P : List (Domino α)`, the language \
    `pcpPrefixLanguage P = K_U ∪ K_V` (codewords ending in `$` and in `$#`, with unary index \
    encoding) is prefix-free iff `P` has no solution, and its reversal \
    `Language.reverse (pcpPrefixLanguage P)` is suffix-free iff `P` has no solution; with \
    `not_computablePred_solvable`, neither property is a computable predicate of instances over \
    an alphabet with two distinct letters. This is a variant reusing the Theorem 3.3 words \
    (without `#`) in place of the prefix-code words displayed on p. 581, with suffix codes \
    handled by reversal as in the source. For bifix codes, `4`-ps-codes and infix codes, p. 581 \
    gives separate constructions; here one shared end-marked language \
    `pcpInfixLanguage P = ⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣` is used instead, a different PCP \
    construction: without a solution it is infix-free (hence bifix and a prefix code), with a \
    solution it is neither prefix-free nor suffix-free. Since the source defines prefix and \
    suffix dependence by proper containment and `𝓛₄₋ₚₛ = 𝓛ₚ ∪ 𝓛ₛ` (pp. 550–551), the \
    disjunction `IsPrefixFree ∨ IsSuffixFree` matches `4`-ps-codes because the language excludes \
    the empty word. The solid-code part of Theorem 9.5 is the separate entry \
    `pcp-solid-code-undecidability`. The linear grammars generating these languages \
    (`pcpPrefixGrammar`, `pcpSuffixGrammar`, `pcpInfixGrammar`) and the grammar-level statement \
    are formalized in the entry `linear-grammar-prefix-suffix-solid-code-undecidability`."
