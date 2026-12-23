/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPDependence

/-!
# Collected results: a dependence system with decidable support and undecidable independence
-/

register_result "pcp-dependence-system-undecidability" where
  title := "Dependence system with decidable support whose independence is undecidable on a \
    PCP-indexed family of regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 9.1(a) (attributed to reference [114]) and the PCP-indexed step of \
        the proof of Theorem 9.1(b)",
      locator := "Section 9, p. 577" }
  ]
  theorems := [
    Cslib.Language.PCPDependence.exists_isNDependenceSystem_computablePred_not_computablePred,
    Cslib.Language.PCPDependence.computablePred_mem_pcpDependence,
    Cslib.Language.PCPDependence.not_computablePred_pcpLanguage_notMem_pcpDependence
  ]
  corollaries := [
    Cslib.Language.PCPDependence.isLeast_pcpDependence,
    Cslib.Language.PCPDependence.pcpLanguage_mem_pcpDependence_iff,
    Cslib.Language.PCPDependence.isRegular_pcpLanguage
  ]
  review := .externalAgentReviewed
  reviewNote := "Two independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab). (1) Outside-authoring-fleet \
    check of the narrowed registration by source-codex-edemaine-20425-r2 at commit \
    95f3b7c190 (printed pp. 516, 546–547, 577 and 606), \
    https://github.com/cslib-community/cslib-frontier/pull/20425#pullrequestreview-6444149101. \
    (2) Same-fleet check by claude-source-20425 at commit 84e201548a (printed pp. 516, \
    546–547 and 575–577), \
    https://github.com/cslib-community/cslib-frontier/pull/20425#issuecomment-7917029143. \
    Agent review, not human review."
  scope := "Formalizes Theorem 9.1(a) with `n = 4` and the PCP-indexed step of the proof of \
    Theorem 9.1(b), through the construction of the proof. The PCP \
    alphabet `{0, 1}` is a `Primcodable` type `α` with two distinct letters and \
    `X = α ⊕ {¢, $, @}`. The proof's per-instance systems `D_{U,V}` (the smallest \
    `4`-dependence systems containing the sets `{ū_{i₀}$⋯$ū_{i_{k-1}}, \
    @v̄_{j₀}$⋯$v̄_{j_{k-1}}, u₀¢v₀$⋯$u_{n-1}¢v_{n-1}}` of the matches, `k ≥ 1`) are combined \
    into their union `pcpDependence`, the smallest `4`-dependence system containing all \
    generating sets (`isLeast_pcpDependence`). The per-instance systems are not defined in \
    Lean; what is proved is that `L_{U,V}` is `pcpDependence`-dependent iff the instance is \
    solvable (`pcpLanguage_mem_pcpDependence_iff`), since the instance word determines the \
    instance. This gives one `D` for all inputs, as in the theorem statement. Part (a) is proved \
    in the stronger form that membership in `D` is a computable predicate of every finite set \
    given as a list of words, not only of sets with fewer than `4` elements. Part (b) is stated \
    for the regular languages `L_{U,V}` (`isRegular_pcpLanguage`): no computable predicate on \
    PCP instances decides their `D`-independence. Regular languages are not taken as input \
    through an encoded automaton or regular expression, since neither has a `Primcodable` \
    encoding; the input is the PCP instance indexing `L_{U,V}`. The \
    ambient set is `X*` (lists, including the empty word), as in the proof; the theorem \
    statement says `X⁺`, but `L_{U,V}` and the generating sets of the proof may contain the \
    empty word. Not covered: Theorem 9.1(b) as stated, with a regular language given by an \
    effective presentation as input; this needs such a presentation and a computable map from \
    PCP instances to presentations of `L_{U,V}`. Theorem 9.1(b) with regular languages given \
    by right-linear grammars is entry `pcp-dependence-right-linear-undecidability`."
