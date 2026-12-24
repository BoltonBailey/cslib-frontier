/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPIntercode

/-!
# Collected results: undecidability of intercodes for linear grammars
-/

register_result "linear-grammar-intercode-undecidability" where
  title := "Being an intercode of index n (n ≥ 1), or an intercode, is undecidable for linear \
    grammars generating languages in X⁺"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (rows L_inter_n and L_inter, L linear), for a language L ⊆ X⁺ given \
        constructively as in §9",
      locator := "Vol. 1, Ch. 8, §9, pp. 575–576 (footnote 40); classes defined on p. 554" }
  ]
  theorems := [
    Cslib.Language.ListGrammar.not_exists_computablePred_isIntercode_language,
    Cslib.Language.ListGrammar.not_exists_computablePred_exists_isIntercode_language
  ]
  corollaries := [
    Cslib.Language.PCPCode.isIntercode_pcpIntercodeLanguage_iff,
    Cslib.Language.PCPCode.exists_isIntercode_pcpIntercodeLanguage_iff,
    Cslib.Language.PCPCode.language_pcpIntercodeGrammar,
    Cslib.Language.PCPCode.isLinear_pcpIntercodeGrammar
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab). (1) Outside-authoring-fleet \
    check by codex-source-21367 at commit 5d60cb5490 (printed pp. 516, 522, 528–529, 554–555 and \
    575–576), after its objection at commit fe9bd14666 was resolved by the promise form: \
    https://github.com/cslib-community/cslib-frontier/pull/21367#issuecomment-7998964835. (2) \
    Same-fleet check by claude-source-21367 at commit 6c41248685 (printed pp. 516, 522, 528–529, \
    554 and 575–576): \
    https://github.com/cslib-community/cslib-frontier/pull/21367#issuecomment-7996188375, with a \
    delta re-check by claude-source-21367-delta at commit 896ffa7ee1 after the promise-form \
    change: https://github.com/cslib-community/cslib-frontier/pull/21367#issuecomment-7997381702. \
    Agent review, not human review."
  scope := "Table 9.1 states, citing [61] without proof, that it is undecidable whether a \
    linear language is an intercode of index n, and whether it is an intercode (an intercode of \
    some index, p. 554). Section 9 (p. 575, footnote 40) poses the question for a language \
    L ⊆ X⁺ given constructively, e.g. by a grammar. Here, in this promise form, for every fixed \
    n ≥ 1 no computable predicate p on grammars satisfies p G ↔ IsIntercode n (language G) for \
    every linear G with [] ∉ language G (p may behave arbitrarily on other grammars), and \
    likewise for ∃ n, IsIntercode n (language G) (allowing n = 0 changes nothing, since an \
    intercode of index 0 is one of index 1). The constructed grammars generate languages \
    without the empty word (nil_notMem_language_pcpWrapGrammar). \
    IsIntercode n K says [] ∉ K and negates the dependence condition C_inter_n of p. 554 (no \
    u₁⋯uₙ₊₁ = w₁v₁⋯vₙw₂ with uᵢ, vᵢ ∈ K and nonempty w₁, w₂). \
    Same input form and alphabet as linear-grammar-code-undecidability: grammars \
    ListGrammar (α ⊕ Mark) with linearity as a hypothesis, over α ⊕ Mark for any Primcodable α \
    with two distinct letters; the marker-free variant over every fixed alphabet with two \
    letters is not formalized. The reduction is original ([61] was not consulted): for a PCP \
    instance, the linear language of the words # s $ % (top bodies s) and % # t $ (bottom \
    bodies t) of the Theorem 3.3 construction is comma-free, hence an intercode of every index \
    n ≥ 1, when the instance has no solution; a solution gives words x y and y x with \
    x = # s $, y = %, and (x y)^{n+1} = x (y x)^n y shows it is an intercode of no index. Not \
    formalized: the m-intercode rows of Table 9.1, which the source lists as open."
