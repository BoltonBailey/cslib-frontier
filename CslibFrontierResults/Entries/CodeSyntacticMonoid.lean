/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SyntacticMonoid

/-!
# Collected results: syntactic monoids of codes
-/

register_result "syntactic-monoids-of-infix-code-classes" where
  title := "Syntactic monoids of codes in invariant classes of infix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Proposition 8.1(1), Proposition 8.2 (for I_i), and Theorem 8.1",
      locator := "Section 8, pp. 568–572" }
  ]
  theorems := [
    Cslib.Language.exists_mulEquiv_syntacticMonoid_iff,
    Cslib.Language.exists_mulEquiv_syntacticMonoid_iff_core,
    Cslib.Language.exists_mulEquiv_syntacticMonoid_iff_mem_core,
    Cslib.Language.PointedPredicate.IsInvariant.iff_syntacticMonoid
  ]
  corollaries := [
    Cslib.Language.exists_mulEquiv_syntacticMonoid_isInfixFree_iff,
    Cslib.Language.isInvariant_infixCondition,
    Cslib.Language.infixCondition_iff,
    Cslib.Language.fin_two_core_conditions_not_syntacticMonoid
  ]
  review := .recorded
  reviewNote := "Agent source check jesse-rev-17440-a2 at commit 5315c83a77 of #17440, which read \
    pp. 522, 548 and 567-573 of JurgensenKonstantinidis1997 Ch. 8 and matched (M0)-(M6), the \
    core and annihilators (pp. 567, 571), invariance and Proposition 8.1(1) (pp. 568-569), \
    Proposition 8.2 for I_i only, the finite-alphabet premise and the added c ≠ 1: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7884726298. It \
    asked to restrict the premise of Theorem 8.1 to languages without the empty word; that \
    revision is not yet source-checked, so the status stays recorded."
  scope := "Defines predicates on pointed monoids (`PointedPredicate`, quantifying over monoids \
    in `Type`) and their invariance, and proves Theorem 8.1, (1) ⇔ (2): for an invariant `P` \
    such that every language `L ⊆ X⁺` over a finite alphabet on which `P` holds is an infix \
    code (the source's `L_P ⊆ L_i`, with the classes `L_P` read inside `X⁺` as in §6, \
    pp. 548, 573; constraining only languages without the empty word weakens the hypothesis), \
    a monoid is isomorphic to the syntactic monoid of a nonempty code `L ⊆ X⁺` over a finite \
    alphabet with `P` true on `(X*, L)` iff it is finitely generated, `M \\ {1}` is a \
    subsemigroup, it has a zero, and it has a disjunctive element `c ≠ 1, 0` with \
    `c = x c y → x = y = 1` and `P` true on `(M, {c})`. Proves Proposition 8.1(1) and the \
    invariance of the condition `I_i` of infix codes, giving the characterization for infix \
    codes. Proves (1) ⇔ (3) and (1) ⇔ (4) (a disjunctive zero, \
    an annihilator `c` with core `{c, 0}`, resp. in the core) with `c ≠ 1` added: as printed, \
    (M₅) and (M₆) allow `c = 1`, and the monoid `{1, 0}` with `c = 1` then satisfies (3) and \
    (4) though it is not such a syntactic monoid (formalized as a counterexample). The source \
    fixes one alphabet with `|X| > 1` (p. 522) and varies it only in the proof (p. 573); here \
    the alphabet ranges over finite types and `|X| > 1` is dropped. Proposition 8.1(2) \
    (decidability), Proposition 8.2 for the other predicates of Table 8.1, and Theorem 8.2 are \
    not formalized."
