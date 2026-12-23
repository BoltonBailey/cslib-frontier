/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceDecision

/-!
# Collected results: deciding independence of regular languages via invariant predicates
-/

register_result "regular-dependence-invariant-predicate-decidability" where
  title := "Decidability of D-independence for regular languages when D is defined by an \
    invariant predicate with non-erasing syntactic morphisms"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 9.2",
      locator := "Section 9, p. 577; applicability on p. 578; definitions on pp. 568–569" }
  ]
  theorems := [
    Cslib.Language.PointedPredicate.IsInvariant.notMem_accepts_iff
  ]
  corollaries := [
    Cslib.Language.PointedPredicate.IsInvariant.empty_iff_transMonoid,
    Cslib.Language.homSyntacticMonoid_nonErasing_of_isPrefixFree,
    Cslib.Language.homSyntacticMonoid_nonErasing_of_isSuffixFree
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21281 at commit \
    7c92c497c0 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    545–548, 551–552, 567–571 and 577–578 from rendered page images; scan SHA-256 \
    10c9ada5…a83bab); it confirmed that hypothesis (2) as printed fails for the empty language and \
    accepted its restriction to nonempty languages and the dropped dependence-system hypothesis: \
    https://github.com/cslib-community/cslib-frontier/pull/21281#issuecomment-7988557184; agent \
    review, not human review."
  scope := "For any family `D` of languages over a finite alphabet, an invariant predicate `P` \
    on pointed monoids that is decidable on finite pointed monoids and satisfies \
    `L ∉ D ↔ P (X*, L)` for every language `L` of nonempty words, and the hypothesis that the \
    syntactic morphism of every nonempty `D`-independent language of nonempty words is \
    non-erasing, the computable definition \
    `PointedPredicate.IsInvariant.decidableNotMemAccepts` decides `M.accepts ∉ D` for a Mathlib \
    DFA `M` with finitely many states, decidable state equality and acceptance, and \
    `[] ∉ M.accepts`; its correctness is `PointedPredicate.IsInvariant.notMem_accepts_iff`. The \
    empty language is decided on the transition monoid of a two-state automaton with \
    non-erasing word-evaluation morphism; a nonempty language whose syntactic morphism erases a \
    word is dependent; otherwise Proposition 8.1(2) (`decidableAccepts`) applies. Deviation: \
    the source's hypothesis (2) asks for a non-erasing syntactic morphism for every `L ∈ 𝓛_D`; \
    over a nonempty alphabet this fails for the empty language (its syntactic monoid is \
    trivial), so the printed hypotheses are never met; the Lean statement assumes (2) only for \
    nonempty languages, which the printed hypothesis implies (compare the \"(non-empty) \
    code\" of Theorem 8.1(1), p. 571). `D` need not be a dependence \
    system. The source's applicability remark (p. 578) is covered for hypothesis (2) only: the \
    classes named there are prefix or suffix codes, whose nonempty members have non-erasing \
    syntactic morphisms; decidability of each implicational condition on finite pointed \
    monoids is not formalized here, and each of those classes already has an ad hoc decision \
    procedure for regular languages on main (RegularFreeness, RegularOutfix, RegularFinite, \
    RegularSemaphore, RegularSolid). The source assumes |X| > 1 (p. 522); the result holds \
    for every finite alphabet."
