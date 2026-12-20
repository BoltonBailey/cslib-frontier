/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceTransitive
import CslibFrontier.Computability.Languages.Code.Solid

/-!
# Collected results: transitive dependence systems
-/

register_result "code-dependence-transitivity" where
  title := "Transitive dependence systems are algebraic closure operators with exchange"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Lemma 6.1(c), Definition 6.4, Theorem 6.1, Example 6.2 and the example \
        {0, 01, 001} of an overlap-free non-code",
      locator := "Vol. 1, Ch. 8, §6, pp. 547–548 and 555" }
  ]
  theorems := [
    Cslib.Language.spanClosure_exists_finite,
    Cslib.Language.IsTransitiveDependence.exists_closureOperator,
    Cslib.Language.exists_isTransitiveDependence_depSpan_eq,
    Cslib.Language.notCode_transitivity_counterexample
  ]
  corollaries := [
    Cslib.Language.depSpan_exchange,
    Cslib.Language.IsTransitiveDependence.spanClosure_eq,
    Cslib.Language.isDependenceSystem_closureDependence,
    Cslib.Language.depSpan_closureDependence,
    Cslib.Language.not_isTransitiveDependence_notCode,
    Cslib.Language.isOverlapFree_and_not_isUniquelyDecodable_example
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19461 at commit \
    0997b62d0b against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 546–548 and 555; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19461#pullrequestreview-6430869729; \
    agent review, not human review."
  scope := "Dependence systems D on an arbitrary type S with span depSpan D (Definitions 6.1 \
    and 6.3). Lemma 6.1(c), algebraicity: the closure operator spanClosure D of the closure \
    system of closed sets (Mathlib's ClosureOperator.ofCompletePred) sends each element of \
    the closure of X into the closure of a finite subset of X. Definition 6.4 is \
    IsTransitiveDependence D (the span is idempotent). Theorem 6.1(1): the span of a transitive \
    dependence system is a ClosureOperator (Set S) that is algebraic and has the exchange \
    property y ∉ σ X → y ∈ σ (insert z X) → z ∈ σ (insert y X); the exchange property is \
    proved for every dependence system (depSpan_exchange). Theorem 6.1(2): every algebraic \
    closure operator with the exchange property is the span of a transitive dependence system, \
    namely closureDependence σ, whose dependent sets contain an element in the closure of the \
    others. Algebraicity and exchange are stated as explicit hypotheses rather than named \
    predicates. Example 6.2 is checked over Bool (0 = false, 1 = true) with the \
    Sardinas–Patterson decision procedure, and gives that code dependence on List Bool is not \
    transitive (the ambient set is List Bool, which contains the empty word, rather than X⁺). \
    The p. 555 example {0, 01, 001} is overlap-free (IsOverlapFree) but not a code. Bases and \
    dimension for transitive dependences and the connection with Mathlib's Matroid API are not \
    formalized."
