/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPDependenceGrammar

/-!
# Collected results: undecidable independence of regular languages given by right-linear grammars
-/

register_result "pcp-dependence-right-linear-undecidability" where
  title := "Dependence system with decidable support whose independence is undecidable for \
    regular languages given by right-linear grammars"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 9.1 (attributed to reference [114])",
      locator := "Section 9, p. 577" }
  ]
  theorems := [
    Cslib.Language.PCPDependence.exists_isNDependenceSystem_not_exists_computablePred_rightLinear,
    Cslib.Language.PCPDependence.not_exists_computablePred_notMem_pcpDependence_language
  ]
  corollaries := [
    Cslib.Language.PCPDependence.language_pcpDependenceGrammar_mem_pcpDependence_iff,
    Cslib.Language.PCPDependence.language_pcpDependenceGrammar_subset,
    Cslib.Language.PCPDependence.isRightLinear_pcpDependenceGrammar,
    Cslib.Language.PCPDependence.primrec_pcpDependenceGrammar
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21294 at commit \
    993358a0cb against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    522, 529, 546–548 and 576–578 from rendered page images; scan SHA-256 10c9ada5…a83bab); it \
    accepted right-linear grammars as the effective presentation of the input regular language, \
    the union dependence system with n = 4 and the alphabet α plus three markers: \
    https://github.com/cslib-community/cslib-frontier/pull/21294#issuecomment-7989140905; delta \
    re-check by claude-source-21294-delta at commit 5b4de72e3f after dropping `[Finite α]`: \
    https://github.com/cslib-community/cslib-frontier/pull/21294#issuecomment-7990137128; agent \
    review, not human review."
  scope := "Formalizes Theorem 9.1 with `n = 4` and the system `D = pcpDependence` of entry \
    `pcp-dependence-system-undecidability` (the union over all PCP instances of the systems \
    `D_{U,V}` of the proof), with part (b) taking the regular language as input. A regular \
    language is given by a right-linear grammar presented as a `Cslib.Language.ListGrammar` \
    (initial nonterminal and list of rules over the nonterminals `ℕ`), through its `Primcodable` \
    instance; over a finite alphabet right-linear grammars generate exactly the regular \
    languages (`Cslib.ForMathlib.Language.isRegular_iff_exists_rightLinear`, stated for \
    grammars with any nonterminal type; for `ListGrammar` only the direction that every \
    right-linear grammar generates a regular language is used, and the converse for this \
    presentation is not proved here). Part (b) states \
    that no computable predicate `p` on grammars satisfies `p G ↔ L(G) ∉ D` for every \
    right-linear `G`; `p` may behave arbitrarily on grammars that are not right-linear. The \
    proof reduces from `not_computablePred_solvable` through a right-linear grammar computed \
    primitive recursively from the PCP instance. Deviation from the proof: the source reduces \
    through `L_{U,V}` itself, while the grammar here generates the sub-language of `L_{U,V}` \
    whose letters of `α` occur in the instance (`language_pcpDependenceGrammar_subset`); it \
    contains the generating set of every solution, so it is `D`-dependent iff the instance is \
    solvable (`language_pcpDependenceGrammar_mem_pcpDependence_iff`), and it has a finite \
    grammar also when `α` is infinite. The alphabet is `X = α ⊕ {¢, $, @}` for a `Primcodable` \
    type `α` with two distinct letters (for `α = Bool` this is the proof's \
    `X = {0, 1, ¢, $, @}`); `α` need not be finite (for infinite \
    `α`, right-linear grammars reach only the regular languages over finitely many letters). \
    Part (a) is the computable membership \
    of every finite set given as a list of words, stronger than the sets with fewer than `4` \
    elements of the statement. The ambient \
    set is `X*`, not the statement's `X⁺`, as in the proof. Not covered: other presentations of \
    regular languages (DFAs, regular expressions), which have no `Primcodable` encoding in the \
    library; any computable translation from such a presentation to right-linear grammars \
    transfers the result."
