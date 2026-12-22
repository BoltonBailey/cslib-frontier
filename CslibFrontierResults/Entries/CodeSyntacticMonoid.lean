/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SyntacticMonoid
import CslibFrontier.Computability.Languages.Code.ImplicationalConditions

/-!
# Collected results: syntactic monoids of codes
-/

register_result "syntactic-monoids-of-infix-code-classes" where
  title := "Syntactic monoids of codes in invariant classes of infix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Proposition 8.1(1), Proposition 8.2 (for I_i, the n = 1 case of I_in), \
        and Theorem 8.1",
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
  review := .agentReviewed
  reviewNote := "Agent source check jesse-rev-17440-a2 at commit 5315c83a77 of #17440, which \
    read pp. 522, 548 and 567-573 of JurgensenKonstantinidis1997 Ch. 8 and matched (M0)-(M6), \
    the core and annihilators (pp. 567, 571), invariance and Proposition 8.1(1) (pp. 568-569), \
    Proposition 8.2 for I_i only, the finite-alphabet premise and the added c ≠ 1: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7884726298. It \
    asked to restrict the premise of Theorem 8.1 to languages without the empty word; the \
    restricted revision is covered by the following check. Separate-context agent \
    primary-source check by claude-source-syntactic-monoids-of-infix-code-classes at commit \
    2ce9e36e0a against JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 \
    10c9ada5…a83bab, pages relied on read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957788834; \
    agent review, not human review."
  scope := "Defines predicates on pointed monoids (`PointedPredicate`, quantifying over monoids \
    in `Type`) and their invariance, and proves Theorem 8.1, (1) ⇔ (2): for an invariant `P` \
    such that every language `L ⊆ X⁺` over a finite alphabet on which `P` holds is an infix \
    code (the source's `L_P ⊆ L_i`, with the classes `L_P` read inside `X⁺` as in §6, \
    pp. 548, 573; constraining only languages without the empty word weakens the hypothesis), \
    a monoid is isomorphic to the syntactic monoid of a nonempty code `L ⊆ X⁺` over a finite \
    alphabet with `P` true on `(X*, L)` iff it is finitely generated, `M \\ {1}` is a \
    subsemigroup, it has a zero, and it has a disjunctive element `c ≠ 1, 0` with \
    `c = x c y → x = y = 1` and `P` true on `(M, {c})`. Proves Proposition 8.1(1) and the \
    invariance of the condition `I_i` of infix codes (the `n = 1` case of `I_in`, p. 552), \
    giving the characterization for infix codes. Proves (1) ⇔ (3) and (1) ⇔ (4) (a \
    disjunctive zero, an annihilator `c` with core `{c, 0}`, resp. in the core) with \
    `c ≠ 1` added: as printed, (M₅) and (M₆) allow `c = 1`, and the monoid `{1, 0}` with \
    `c = 1` then satisfies (3) and (4) though it is not such a syntactic monoid (formalized \
    as a counterexample). The source \
    fixes one alphabet with `|X| > 1` (p. 522) and varies it only in the proof (p. 573); here \
    the alphabet ranges over finite types and `|X| > 1` is dropped. The general Proposition 8.2 \
    (I_pn, I_sn, I_in, I_on and the other predicates printed on p. 571) is in \
    `invariant-implicational-conditions-of-code-classes`. \
    Proposition 8.1(2) (decidability) and Theorem 8.2 are not formalized."

register_result "invariant-implicational-conditions-of-code-classes" where
  title := "Invariance of the implicational conditions of shuffle, p-/s-infix, solid and \
    hypercodes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Proposition 8.2 (for I_pn, I_sn, I_in, I_on, I_pn,sn, I_in,on, I_pi, I_si, \
        I_h, I_solid), with the conditions of Table 8.1 and I_h",
      locator := "Section 8, Table 8.1 and Proposition 8.2, pp. 570–571; Theorem 8.1, p. 571, \
        and its applicability, p. 574" }
  ]
  theorems := [
    Cslib.Language.isInvariant_pShuffleCondition,
    Cslib.Language.isInvariant_sShuffleCondition,
    Cslib.Language.isInvariant_iShuffleCondition,
    Cslib.Language.isInvariant_oShuffleCondition,
    Cslib.Language.isInvariant_pInfixCondition,
    Cslib.Language.isInvariant_sInfixCondition,
    Cslib.Language.isInvariant_solidCondition,
    Cslib.Language.isInvariant_hypercodeCondition
  ]
  corollaries := [
    Cslib.Language.PointedPredicate.IsInvariant.and,
    Cslib.Language.PointedPredicate.IsInvariant.forall,
    Cslib.Language.isInvariant_overlapFreeCondition,
    Cslib.Language.pShuffleCondition_iff,
    Cslib.Language.sShuffleCondition_iff,
    Cslib.Language.iShuffleCondition_iff,
    Cslib.Language.oShuffleCondition_iff,
    Cslib.Language.pInfixCondition_iff,
    Cslib.Language.sInfixCondition_iff,
    Cslib.Language.overlapFreeCondition_iff,
    Cslib.Language.solidCondition_iff,
    Cslib.Language.hypercodeCondition_iff,
    Cslib.Language.exists_mulEquiv_syntacticMonoid_isHypercode_iff,
    Cslib.Language.exists_mulEquiv_syntacticMonoid_isSolid_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20699 at commit \
    cb0cedb644 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 552–553, 555–556 and 569–574 from rendered page images; scan SHA-256 \
    10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20699#issuecomment-7944842031. \
    Independent primary-source check outside the authoring fleet by codex-source-20699 (Codex, \
    for Erik Demaine) at commit ae2384df4e, reading printed pp. 516, 522, 548, 552–553, \
    555–556 and 567–574 of the same scan; its two prose corrections (the zero index of I_in, \
    and I_i as the n = 1 case) are applied: \
    https://github.com/cslib-community/cslib-frontier/pull/20699#issuecomment-7945611703. \
    Agent reviews, not human review."
  scope := "Defines the implicational conditions I_pn, I_sn, I_in, I_on (variables encoded as \
    lists of pairs, as in the shuffle relations `PShuffle` etc.), I_pi, I_si, I_ol-free, \
    I_solid = I_i ∧ I_ol-free (Table 8.1, p. 570) and I_h = ∀ n, I_on (p. 570), and proves \
    each invariant (Proposition 8.2, p. 571, except I_ol-free, which is not listed there and \
    is the step toward I_solid); I_pn,sn and I_in,on follow by \
    `PointedPredicate.IsInvariant.and`. On the free monoid each condition defines its \
    class from §6: the pn-, sn-, in-, on-codes (`IsAntichain (PShuffle n)` etc.), p-infix, \
    s-infix, overlap-free, overlap-free infix (solid when the empty word is excluded) and \
    hypercodes. Applies Theorem 8.1 to hypercodes and solid codes, two of the classes p. \
    574 names. The proofs are direct rather than through the general sufficient condition \
    sketched in the proof idea. The alphabet is arbitrary and the conditions admit the \
    empty word (the source assumes a finite alphabet with |X| > 1 and L ⊆ X⁺); in the two \
    Theorem 8.1 corollaries the finite alphabet over which the syntactic monoid is taken \
    ranges existentially. The index n = 0 is also admitted (p. 516 starts ℕ at 1): there \
    I_pn, I_sn and I_on are trivially true, while I_in keeps its leading insertion and reads \
    `1 ∈ Λ → Λ ⊆ {1}` (false for `{[], [a]}` in the free monoid); each of the four shuffle `_iff` \
    theorems covers \
    n = 0 as well. Not formalized: Example 8.2, Corollary 8.1 (it needs the \
    subdirect irreducibility result of [121] and Theorem 6.2(a)), Theorem 8.2, the \
    conditions I_ac, I_d and I_inter_n of Table 8.1 (not claimed invariant), and Theorem \
    8.1 instantiated for the shuffle classes."
