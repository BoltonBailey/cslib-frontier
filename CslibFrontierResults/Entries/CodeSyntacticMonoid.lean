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
import CslibFrontier.Computability.Languages.Code.RegularSyntacticMonoid
import CslibFrontier.Computability.Languages.Code.SyntacticClass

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
    Proposition 8.1(2) (decidability) is in `regular-invariant-predicate-decidability`; \
    Theorem 8.2 is in `syntactic-classes-of-codes`."

register_result "regular-invariant-predicate-decidability" where
  title := "Decidability of invariant predicates on regular languages with non-erasing \
    syntactic morphism"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Proposition 8.1(2)",
      locator := "Section 8, pp. 568–569; definitions on pp. 567–568" }
  ]
  theorems := [
    Cslib.Language.PointedPredicate.IsInvariant.iff_transMonoid
  ]
  corollaries := [
    Cslib.Language.homSyntacticMonoid_accepts_nonErasing_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21041 at commit \
    39f2997c1f against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522 and 567–571 from rendered page images; scan SHA-256 10c9ada5…a83bab); it accepted \
    the transition monoid in place of the syntactic monoid, monoid maps for semigroup maps, \
    the dropped `|X| > 1` and the modelling of decidability on finite pointed monoids: \
    https://github.com/cslib-community/cslib-frontier/pull/21041#issuecomment-7972408233; \
    agent review, not human review."
  scope := "For a predicate `P` on pointed monoids that is invariant and decidable on finite \
    pointed monoids (a `Decidable (P N A)` for every monoid `N : Type` with `Fintype`, \
    decidable equality and a decidable subset `A`), a Mathlib DFA `D` over a finite alphabet \
    with finitely many states, decidable state equality and decidable acceptance, and a \
    non-erasing syntactic morphism of `D.accepts`, the computable definition \
    `PointedPredicate.IsInvariant.decidableAccepts` decides whether `P` holds on \
    `(X*, D.accepts)`; its correctness is \
    `PointedPredicate.IsInvariant.iff_transMonoid`. The source computes the syntactic \
    monoid and decides `P` there; here \
    `P` is decided on the transition monoid of `D` (the syntactic monoid when `D` is \
    reachable and reduced, for instance `D.minimize`), to which `P` transfers by invariance \
    since the word-evaluation morphism is surjective and, under the hypothesis, non-erasing. \
    The source's non-erasing hypothesis is shown decidable as well (a nonempty word maps to \
    `1` iff a letter followed by an element of the transition monoid of `D.minimize` does; \
    instance `instDecidableHomSyntacticMonoidAcceptsNonErasing`). \
    The source assumes an alphabet with |X| > 1 (p. 522); the result holds for every finite \
    alphabet. Theorem 9.2 (p. 577), which builds on this, is in \
    `regular-dependence-invariant-predicate-decidability`."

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
    n = 0 as well. Example 8.2 and Corollary 8.1 are in \
    `syntactic-monoids-of-finite-outfix-infix-codes`; Theorem 8.2 is in \
    `syntactic-classes-of-codes`. Not formalized: the conditions I_ac, I_d and I_inter_n of \
    Table 8.1 (not claimed invariant), and Theorem 8.1 instantiated for the shuffle classes."

register_result "syntactic-monoids-of-finite-outfix-infix-codes" where
  title := "Syntactic monoids of finite codes in invariant classes of infix outfix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Corollary 8.1, the result of ref. [121] quoted before it, and Example 8.2",
      locator := "Section 8, pp. 573–574" }
  ]
  theorems := [
    Cslib.Language.exists_mulEquiv_syntacticMonoid_isRegular_iff,
    Cslib.Language.IsZeroElem.isDisjunctiveElem_iff_isSubdirectlyIrreducible,
    Cslib.Language.syntacticMonoid_singleton_mulEquiv_not_isInfixFree
  ]
  corollaries := [
    Cslib.Language.fin_two_core_conditions_not_syntacticMonoid
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-20840 at commit \
    09f15ead92 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 522, 553–554, 567–574 and 606 from rendered page images; scan SHA-256 \
    10c9ada5…a83bab); it confirmed the `c = 1` erratum and the weakened [121] premises: \
    https://github.com/cslib-community/cslib-frontier/pull/20840#issuecomment-7958163218; \
    ref. [121] itself was not consulted; agent review, not human review."
  scope := "Defines subdirect irreducibility (a congruence other than the equality contained \
    in every congruence other than the equality, p. 574) and nilpotency of `M \\ {1}` (every \
    product of `n` elements other than `1` is the zero). Proves the result of ref. [121] \
    (Schein 1966) as quoted on p. 574: in a monoid with zero `0 ≠ 1` such that `M \\ {1}` is \
    nilpotent, the zero is disjunctive iff the monoid is subdirectly irreducible; the quote \
    also asks `M \\ {1}` to be a subsemigroup with at least two elements (it is ambiguous \
    whether the size bound refers to `M` or to `M \\ {1}`); the subsemigroup premise follows \
    from nilpotency and `0 ≠ 1`, and the size bound is not needed. The proof is direct (ref. \
    [121] was not consulted). Proves Corollary 8.1 with `c ≠ 1` added: for an invariant `P` \
    such that every language `L ⊆ X⁺` over a finite alphabet on which `P` holds is an infix \
    and an outfix code (the source's `L_P ⊆ L_i ∩ L_o`), a finite monoid is isomorphic to the \
    syntactic monoid of a nonempty regular code `L ⊆ X⁺` over a finite alphabet with `P` true \
    on `(X*, L)` iff it is subdirectly irreducible, `M \\ {1}` is a nilpotent subsemigroup, \
    and some annihilator `c ≠ 1, 0` lies in the core with `P` true on `(M, {c})`. As printed, \
    `c = 1` is allowed, and the monoid `{1, 0}` with `c = 1` then satisfies the conditions for \
    any admissible `P` true on `({1, 0}, {1})` (such as `I_h`, checked by hand) without being \
    such a syntactic monoid; the counterexample formalizes the monoid side and the failure for \
    all classes of infix codes. The alphabet conventions are those of \
    `syntactic-monoids-of-infix-code-classes`. Example 8.2: the syntactic monoids of `{a}` \
    over `{a}` and of `b*ab*` over `{a, b}` are isomorphic, `{a}` is an infix code, `b*ab*` is \
    not, and the syntactic morphism of `b*ab*` erases `b`; the description of the common \
    monoid as `{1, c, 0}` with `c² = 0` is not formalized."

register_result "syntactic-classes-of-codes" where
  title := "Syntactic classes of outfix-type codes and hypercodes stay in the class"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 8.2 (1)–(3)",
      locator := "Section 8, p. 574 (definitions pp. 552–553 and 567–568)" }
  ]
  theorems := [
    Cslib.Language.isAntichain_oShuffle_preimage_homSyntacticMonoid,
    Cslib.Language.isAntichain_oShuffle_preimage_homSyntacticMonoid_of_succ,
    Cslib.Language.isHypercode_preimage_homSyntacticMonoid
  ]
  corollaries := [
    Cslib.Language.isZeroElem_homSyntacticMonoid_of_forall_not_mem,
    Cslib.Language.exists_append_append_mem_of_forall_ne_zero,
    Cslib.Language.nil_notMem_preimage_homSyntacticMonoid,
    Cslib.Language.OShuffle.append_append,
    Cslib.Language.preimage_homSyntacticMonoid_zero_counterexample
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21040 at commit \
    200cc04770 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516, 522, 552–553, 567–568, 570 and 574 from rendered page images; scan SHA-256 \
    10c9ada5…a83bab); it accepted the dropped `L ⊆ X⁺`, finite-alphabet and `|X| > 1` \
    premises, the index n = 0 and the reading of `m ≠ 0`, and suggested the definition \
    locator pp. 552–553 adopted here: \
    https://github.com/cslib-community/cslib-frontier/pull/21040#issuecomment-7972312645; \
    agent review, not human review."
  scope := "Proves Theorem 8.2: for a language `L` and an element `m` of its syntactic monoid \
    that is neither the identity nor a zero, the syntactic class `σ_L⁻¹(m)` (the preimage of \
    `{m}` under `L.homSyntacticMonoid ∘ ofList`) contains no empty word and (1) is an \
    on-code if `L` is, (2) is an on-code if `L` is a p(n+1)- or an s(n+1)-code, and (3) is a \
    hypercode if `L` is. The source gives no proof (it cites refs. [47], [50], [132], [101], \
    none consulted); the proof here is original: a non-zero class has a context in `L`, and \
    the insertion relations are preserved by two-sided context. Deviations, all weakening \
    hypotheses: `L ⊆ X⁺`, the finite alphabet and `|X| > 1` (p. 522) are dropped, `m ≠ 1` is \
    used only to exclude the empty word, and `m ≠ 0` reads `m` is not a zero (vacuous when \
    the syntactic monoid has none); the index n = 0 is admitted (p. 516 starts ℕ at 1), where \
    the on-condition is trivial. A counterexample shows `m ≠ 0` cannot be dropped: for the \
    hypercode `{a}` the zero class contains `b` and `ab`."
