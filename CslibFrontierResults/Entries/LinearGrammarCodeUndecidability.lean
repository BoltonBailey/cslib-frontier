/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPGrammar
import CslibFrontier.Computability.Languages.Code.PCPGrammarAlphabet

/-!
# Collected results: undecidability of code properties for linear grammars
-/

register_result "linear-grammar-code-undecidability" where
  title := "Being a code is undecidable for linear grammars"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.3",
      locator := "Section 3, pp. 528–529" }
  ]
  theorems := [
    Cslib.Language.ListGrammar.not_exists_computablePred_isUniquelyDecodable_language
  ]
  corollaries := [
    Cslib.Language.PCPCode.language_pcpCodeGrammar,
    Cslib.Language.PCPCode.isLinear_pcpCodeGrammar
  ]
  review := .externalAgentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-20855 at commit \
    e815a91f2e against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 528–529, 550–551, 555, 575–576 and 581–582 from rendered page images; scan \
    SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20855#issuecomment-7958876583. \
    Independent primary-source check outside the authoring fleet by codex-source-20855 \
    (Codex, for Erik Demaine) at commit f4cf474f1e, reading rendered printed pp. 516, \
    521–522, 524–526, 528–529, 548, 550–552, 555, 575–576 and 581–582 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20855#issuecomment-7960177354. \
    Agent reviews, not human review."
  scope := "Grammars are input as `ListGrammar (α ⊕ Mark)` (nonterminals `ℕ`, initial \
    nonterminal and a list of rules, with a `Primcodable` instance), interpreted as Mathlib \
    `ContextFreeGrammar`s; linearity (`IsLinear`: every right-hand side is `w` or `u B v` with \
    terminal words `u`, `v`, `w`) is a hypothesis on general grammars. The theorem states that \
    no computable predicate `p` on grammars satisfies `p G ↔ IsUniquelyDecodable (language G)` \
    for every linear `G`. The alphabet is `α ⊕ Mark` for any `Primcodable` `α` with two distinct \
    letters, matching the source's `Y = X ∪ {0, 1, #, $, ¢}` built from the PCP alphabet `X`; \
    undecidability over every fixed alphabet with at least two letters is the separate entry \
    `linear-grammar-code-undecidability-fixed-alphabet`. The proof follows S. Yu's \
    construction on p. 529 with the index `i` in unary (`0^i ¢`) instead of binary `β(i)` (the \
    source defines `β(i)` only for `i ≥ 1` but also uses `i = 0`; the source's letter `1` is \
    then unused), and \
    with start rules `S → T_U $ | T_V $# | #` instead of the source's start rules that inline \
    the first step of `T_U` and `T_V`; the generated language `{#} ∪ K_U ∪ K_V` is the same up to \
    the index encoding (`language_pcpCodeGrammar`); the grammar is linear \
    (`isLinear_pcpCodeGrammar`)."

register_result "linear-grammar-prefix-suffix-solid-code-undecidability" where
  title := "Being a prefix, suffix, bifix, 4-ps, infix or solid code is undecidable for linear \
    grammars"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 9.5",
      locator := "Section 9, pp. 581–582" }
  ]
  theorems := [
    Cslib.Language.ListGrammar.not_exists_computablePred_isPrefixFree_language,
    Cslib.Language.ListGrammar.not_exists_computablePred_isSuffixFree_language,
    Cslib.Language.ListGrammar.not_exists_computablePred_isBiprefix_language,
    Cslib.Language.ListGrammar.not_exists_computablePred_isNPSCode_four_language,
    Cslib.Language.ListGrammar.not_exists_computablePred_isInfixFree_language,
    Cslib.Language.ListGrammar.not_exists_computablePred_isSolid_language
  ]
  corollaries := [
    Cslib.Language.PCPCode.language_pcpPrefixGrammar,
    Cslib.Language.PCPCode.language_pcpSuffixGrammar,
    Cslib.Language.PCPCode.language_pcpInfixGrammar,
    Cslib.Language.PCPCode.language_pcpSolidGrammar,
    Cslib.Language.PCPCode.isLinear_pcpPrefixGrammar,
    Cslib.Language.PCPCode.isLinear_pcpSuffixGrammar,
    Cslib.Language.PCPCode.isLinear_pcpInfixGrammar,
    Cslib.Language.PCPCode.isLinear_pcpSolidGrammar
  ]
  review := .externalAgentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-20855 at commit \
    e815a91f2e against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 528–529, 550–551, 555, 575–576 and 581–582 from rendered page images; scan \
    SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20855#issuecomment-7958876583. \
    Independent primary-source check outside the authoring fleet by codex-source-20855 \
    (Codex, for Erik Demaine) at commit f4cf474f1e, reading rendered printed pp. 516, \
    521–522, 524–526, 528–529, 548, 550–552, 555, 575–576 and 581–582 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20855#issuecomment-7960177354. \
    Agent reviews, not human review."
  scope := "All six classes of Theorem 9.5, as subsets of `X⁺`: prefix codes \
    (`[] ∉ L ∧ IsPrefixFree L`), suffix codes (`[] ∉ L ∧ IsSuffixFree L`), bifix codes \
    (`[] ∉ L ∧ IsBiprefix L`), `4`-ps-codes (`[] ∉ L ∧ IsNPSCode 4 L`; the PCP step proves \
    the equivalent `IsPrefixFree L ∨ IsSuffixFree L`, `𝓛ₚ ∪ 𝓛ₛ` of pp. 550–551, converted by \
    `isNPSCode_iff_of_four_le`), infix codes (`[] ∉ L ∧ IsInfixFree L`) and solid codes \
    (`IsSolid L`, which excludes `[]`). The library's freeness and `n`-ps predicates admit \
    `{[]}`, hence the explicit `[] ∉ L`. Same input form and alphabet as \
    `linear-grammar-code-undecidability`: grammars `ListGrammar (α ⊕ Mark)` with linearity as a \
    hypothesis, and no computable predicate agreeing with the property on every linear grammar. \
    The proof sketch's languages are \
    replaced as in the PCP-indexed steps `pcp-prefix-suffix-code-undecidability` and \
    `pcp-solid-code-undecidability`: prefix codes use `K_U ∪ K_V` (the Theorem 3.3 words \
    without `#`), suffix codes its reversal, bifix, `4`-ps and infix codes the single \
    end-marked language `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣` instead of the source's separate \
    constructions, and solid codes the source's language with `%`, with the unary index encoding \
    throughout. The constructed linear grammars generate exactly these languages \
    (`language_pcp…Grammar`) \
    and are linear (`isLinear_pcp…Grammar`)."

register_result "linear-grammar-code-undecidability-fixed-alphabet" where
  title := "Being a code, or a prefix, suffix, bifix, 4-ps, infix or solid code, is undecidable \
    for linear grammars over any fixed alphabet with at least two letters"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.3 and Theorem 9.5, over the fixed alphabet of p. 522",
      locator := "Section 2, p. 522; Section 3, pp. 528–529; Section 9, p. 576 (Table 9.1), \
        pp. 581–582" }
  ]
  theorems := [
    Cslib.Language.ListGrammar.not_exists_computablePred_isUniquelyDecodable_language_markerFree,
    Cslib.Language.ListGrammar.not_exists_computablePred_isPrefixFree_language_markerFree,
    Cslib.Language.ListGrammar.not_exists_computablePred_isSuffixFree_language_markerFree,
    Cslib.Language.ListGrammar.not_exists_computablePred_isBiprefix_language_markerFree,
    Cslib.Language.ListGrammar.not_exists_computablePred_isNPSCode_four_language_markerFree,
    Cslib.Language.ListGrammar.not_exists_computablePred_isInfixFree_language_markerFree,
    Cslib.Language.ListGrammar.not_exists_computablePred_isSolid_language_markerFree
  ]
  corollaries := [
    Cslib.Language.ListGrammar.language_mapHom,
    Cslib.Language.ListGrammar.isLinear_mapHom,
    Cslib.Language.ListGrammar.primrec_mapHom
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21049 at commit \
    5398b9fead against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 521–522, 525, 528–529, 548–553, 555, 576, 581–582 and 598 from rendered page images; \
    scan SHA-256 10c9ada5…a83bab); it confirmed that the printed proofs leave the fixed \
    alphabet of p. 522, accepted the original reduction (stated in the scope) and the explicit \
    `[] ∉ L` conjuncts, and suggested the title and Table 9.1 locator adopted here: \
    https://github.com/cslib-community/cslib-frontier/pull/21049#issuecomment-7972519534; \
    agent review, not human review."
  scope := "The chapter fixes a finite alphabet `X` with `|X| > 1` (p. 522), while the proofs of \
    Theorems 3.3 and 9.5 (pp. 529, 581–582) build grammars over `X` plus marker letters, as do \
    the entries `linear-grammar-code-undecidability` and \
    `linear-grammar-prefix-suffix-solid-code-undecidability` (alphabet `α ⊕ Mark`). These \
    theorems state the undecidability for grammars `ListGrammar β` over every `Primcodable` \
    alphabet `β` with two distinct letters `a ≠ b` (for example `Bool`), with the same input \
    form: linearity is a hypothesis on general grammars, and no computable predicate agrees \
    with the property on the language of every linear grammar. Prefix, suffix, bifix, `4`-ps \
    and infix codes are stated as `[] ∉ L ∧ …` as in the marker-alphabet entries; codes are \
    `IsUniquelyDecodable L` and solid codes `IsSolid L`. The proof is not in the source: it \
    reduces from the marker-alphabet theorems (instantiated at `α = Bool`) by encoding each \
    letter `c` of `Bool ⊕ Mark` as the word `a^{3 r₂ + 4} b^{r₂} a^2 b^2` with \
    `r₂ = encode c + 2` of the solid code of Example 12.1 (p. 598, `isSolid_fourBlockCode`). \
    A morphism that is injective on letters with a solid code of letter images preserves and \
    reflects each property (`isUniquelyDecodable_image_languageHom_iff`, \
    `isPrefixFree_image_languageHom_iff`, `isSuffixFree_image_languageHom_iff`, \
    `IsSolid.isInfixFree_image_iff`, `IsSolid.isSolid_image_iff`), and the morphic image of a \
    linear grammar \
    is a linear grammar computed primitive recursively from it (`ListGrammar.mapHom`)."
