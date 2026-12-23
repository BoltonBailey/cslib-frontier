/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.SestierClosure

/-!
# Collected results: the string–context Galois connection and the Sestier closure
-/

register_result "string-context-galois-connection-sestier-closure" where
  title := "Strings and contexts form a Galois connection whose Sestier closure is a closure \
    operator"
  topic := "formal languages"
  sources := [
    { paper := Marcus1997,
      theorem := "Galois connection between strings and contexts; Sestier closure is a closure \
        operator (via Ore's theorem); X is closed iff φ(X) = X",
      locator := "pp. 218–219 and 222" }
  ]
  theorems := [
    Cslib.Language.galoisConnection_contexts_strings,
    Cslib.Language.isClosed_sestierClosure_iff
  ]
  corollaries := [
    Cslib.Language.contexts_sestierClosure
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-edemaine at commit \
    eeda74e609 (carried forward to 07c96ca066 in \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7878698881) \
    against Marcus1997 (first edition, softcover reprint, Vol. 2, Ch. 5, printed \
    pp. 218–219 and 222; scan SHA-256 cf68ad2a…0242bd); \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7877977656; agent \
    review, not human review."
  scope := "For a fixed language L, contexts L X is the set of contexts (u, v) accepting all \
    strings of X, and strings L Y is the set of strings accepted by all contexts of Y; these \
    are Mathlib's upperPolar and lowerPolar for the relation 'c accepts x in L'. Proves that \
    they form a Galois connection (stated through OrderDual on contexts; antitonicity is \
    Mathlib's upperPolar_anti and lowerPolar_anti), and takes the Sestier closure s ∘ c to be \
    Mathlib's extentClosure, a ClosureOperator. It is extensive, monotone and idempotent \
    (the generic ClosureOperator.le_closure, ClosureOperator.monotone and \
    ClosureOperator.idempotent), and X is the Sestier closure of some set iff φ(X) = X. \
    Marcus's extra requirement γ(∅) = ∅ from Ward's definition is not claimed; it fails in \
    general."

register_result "kunze-and-grammatical-categories-vs-sestier-closure" where
  title := "Kunze categories equal Sestier closures, grammatical categories of nonempty sets \
    are contained in them, and every nonempty Sestier closure is a grammatical category"
  topic := "formal languages"
  sources := [
    { paper := Marcus1997,
      theorem := "Theorems on gc, Kunze category and Sestier closure (from Marcus [38]); \
        G(G(X)) = G(X)",
      locator := "pp. 220–222" }
  ]
  theorems := [
    Cslib.Language.kunzeCategory_eq_sestierClosure,
    Cslib.Language.grammaticalCategory_subset_sestierClosure,
    Cslib.Language.grammaticalCategory_distributionalClass,
    Cslib.Language.grammaticalCategory_sestierClosure,
    Cslib.Language.exists_grammaticalCategory_not_closed
  ]
  corollaries := [
    Cslib.Language.grammaticalCategory_idem,
    Cslib.Language.exists_eq_grammaticalCategory_iff,
    Cslib.Language.Dominates.trans
  ]
  review := .recorded
  reviewNote := "Reset to .recorded after updating Cslib.Language.grammaticalCategory from \
    existential to universal set domination (∀ x ∈ X, Dominates L x y), adding nonemptiness \
    guards to grammaticalCategory_subset_sestierClosure and grammaticalCategory_sestierClosure, \
    and strengthening exists_grammaticalCategory_not_closed; prior external agent check by \
    codex-edemaine at commit eeda74e609 (carried forward to 07c96ca066 in \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7878698881) \
    verified Marcus1997 (first edition, softcover reprint, Vol. 2, Ch. 5, printed pp. 219–222; \
    scan SHA-256 cf68ad2a…0242bd) prior to this change; agent review, not human review."
  scope := "Formalizes Dobrushin's domination (every context accepting x accepts y), \
    distributional classes, Marcus's grammatical category G(X) (X together with all strings \
    dominated by every string of X) and Kunze's category K(X). Proves K(X) = φ(X), \
    G(X) ⊆ K(X) for nonempty X (at X = ∅, G(∅) = Set.univ whereas φ(∅) = ∅ when L = ∅) with \
    equality on distributional classes, G(G(X)) = G(X) for all X, and that every nonempty \
    Sestier closure is a grammatical category. For 'the converse is not true' it gives an \
    explicit nonempty finite-language witness with nonempty shared contexts: in \
    {ap, aq, bq, br, zq} the set {a, b} is a grammatical category whose Sestier closure also \
    contains z (Marcus's German {ich, du} example is only described informally)."
