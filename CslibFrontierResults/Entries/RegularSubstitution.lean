/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.RegularSubstitution

/-! # Collected results: closure of regular languages under regular substitution -/

register_result "regular-closure-substitution" where
  title := "Regular languages are closed under regular substitution and inverse substitution"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 4.4, with Theorem 4.3 (5) and (7)",
      locator := "Vol. 1, Ch. 2, §4.2, pp. 88–90" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.IsRegular.subst,
    Cslib.ForMathlib.Language.IsRegular.substPreimage
  ]
  corollaries := [
    Cslib.ForMathlib.Language.IsRegular.subst_of_finite
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by rev-ext-16614-a146c0 at commit \
    1aca002ce5 against Yu1997 §1, pp. 43–45 (substitution and inverse substitution), §2.5, p. 68 \
    and §4.2, pp. 88–90; \
    https://github.com/cslib-community/cslib-frontier/pull/16614#issuecomment-7673631851; agent \
    review is not human review."
  scope := "Substitutions τ : α → Language β act on languages by Frontier's Language.subst (the \
    union over u ∈ L of τ(u₁)⋯τ(uₙ)). Image: over a finite alphabet α, if L and every τ a are \
    regular then subst τ L is regular, and in particular for finite τ a (Theorem 4.3 (5)). \
    Inverse image: Cslib.ForMathlib.Language.substPreimage τ L = {u | some word of τ(u) lies in L} \
    is regular \
    for every regular L and every substitution τ, regular or not, over any alphabet; this covers \
    inverse regular substitution (Theorem 4.4) and inverse finite substitution (Theorem 4.3 \
    (7)). Yu derives these from closure under finite transductions (Theorem 4.2); the Lean \
    proofs instead induct on a regular expression for L for the image, and build a DFA on sets \
    of states for the inverse image."
