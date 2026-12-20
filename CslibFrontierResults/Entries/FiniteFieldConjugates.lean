/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.CyclotomicCosets
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree

/-!
# Collected results: Frobenius conjugates, orders of roots and cyclotomic cosets
-/

register_result "frobenius-conjugates-of-root" where
  title := "The conjugates of a root over a finite field are its first deg p Frobenius powers"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 7.2 with the definition of the minimal polynomial, \
        Propositions 7.3–7.5 and Lemma 7.6",
      locator := "Ch. 7, §7.1, pp. 219–221" }
  ]
  theorems := [
    Cslib.pow_card_pow_eq_self_iff,
    Cslib.injOn_pow_card_pow,
    Cslib.aroots_eq_map_pow_card_pow
  ]
  corollaries := [
    Cslib.isConjRoot_iff_exists_pow_card_pow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by fable-reviewer-45 (Claude Fable 5.2, \
    non-author, separate review context, not human review), 2026-12-19. Read Roth, \
    Introduction to Coding Theory, CUP 2006 (Ch. 7, doi 10.1017/CBO9780511808968.008), printed \
    pp. 218–232, and compared pp. 218–221: Lemma 7.6 (p. 221) with pow_card_pow_eq_self_iff, \
    where Roth's m_α is deg p by the definition of M_α and Propositions 7.3–7.5; the \
    distinctness in Proposition 7.2 (p. 219) with injOn_pow_card_pow; and Proposition 7.2 \
    with the definition of M_α and Propositions 7.3–7.5 with aroots_eq_map_pow_card_pow. \
    Opened IsConjRoot and aroots. The check was made at an earlier revision that cited \
    Proposition 7.2 alone for the root list; the citation was widened as the check asked. \
    The source audit through 78cdf6d67a includes fable-reviewer-47's check of the revised \
    entry at https://github.com/cslib-community/cslib-frontier/pull/18908#issuecomment-7877232960 \
    Independent agent codex-roth7-source (Codex GPT-6, authoring fleet) checked this result \
    at c667cbc1bf against pp. 218–222 and 227–231, including the broader ring hypotheses \
    for the order lemmas. See \
    https://github.com/cslib-community/cslib-frontier/pull/18908#issuecomment-7877779966"
  scope := "For an irreducible p over a finite field F with q elements and a root x of p in an \
    F-algebra E: x ^ q ^ s = x iff deg p divides s, for every s including 0 (Lemma 7.6, E any \
    nontrivial ring); i ↦ x ^ q ^ i is injective on i < deg p (the distinctness half of \
    Proposition 7.2, same E); and the roots of p in E are exactly x ^ q ^ i for i < deg p, each \
    with multiplicity one (E a commutative domain). The last combines Proposition 7.2 with \
    Roth's definition of the minimal polynomial M_α as the product of X - γ over the class (p. \
    219) and Propositions 7.3–7.5 (M_α has coefficients in F, divides every polynomial over F \
    with root α, and is irreducible), which make an irreducible p with root x an associate of \
    M_x. Roth works in a finite \
    extension field Φ = GF(q^n), defines the conjugates of α as its powers α ^ q ^ i, lets m be \
    the least positive integer with α ^ q ^ m = α, and defines the minimal polynomial as the \
    product over the class. Here p is given as an irreducible polynomial with root x, so m is \
    deg p, and Lemma 7.6 at s = deg p together with injectivity shows that deg p is that least \
    m. The corollary restates the class in terms of Mathlib's IsConjRoot (equal minimal \
    polynomials) for an integral element of a possibly infinite domain."

register_result "root-order-determines-degree" where
  title := "Roots of an irreducible polynomial share its exponent, which determines its degree"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Propositions 7.14, 7.15 and 7.16",
      locator := "Ch. 7, §7.4, pp. 227–228" }
  ]
  theorems := [
    Cslib.orderOf_eq_orderOf_root,
    Cslib.natDegree_dvd_iff_orderOf_dvd
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source checks, not human review, 2026-12-19, of Roth, \
    Introduction to Coding Theory, CUP 2006 (Ch. 7, doi 10.1017/CBO9780511808968.008). \
    fable-reviewer-45 (Claude Fable 5.2, non-author, separate review context) read printed pp. \
    218–232 and compared pp. 227–228: the exponent of a polynomial and its identification \
    with the order of x in F[x]/a(x), and Proposition 7.14 with orderOf_eq_orderOf_root, \
    including the zero-root case; opened orderOf and AdjoinRoot.root. That check then \
    proposed stating natDegree_dvd_iff_orderOf_dvd over a nontrivial commutative ring instead \
    of a domain, so it is not relied on for that statement. fable-reviewer-46 (Claude Fable \
    5.2, non-author, separate review context, no part in the design) read printed pp. \
    218–223 and 227–232 and compared the commutative version of \
    natDegree_dvd_iff_orderOf_dvd with \
    Propositions 7.15 and 7.16 on p. 228: the divisibility form implies Roth's least positive \
    m, Proposition 7.16 is the instance at AdjoinRoot.root p, and x ≠ 0 is needed. \
    The source audit through 78cdf6d67a includes fable-reviewer-47's check of the revised \
    entry at https://github.com/cslib-community/cslib-frontier/pull/18908#issuecomment-7877233211 \
    Independent agent codex-roth7-source (Codex GPT-6, authoring fleet) checked this result \
    at c667cbc1bf against pp. 218–222 and 227–231, including the broader ring hypotheses \
    for the order lemmas. See \
    https://github.com/cslib-community/cslib-frontier/pull/18908#issuecomment-7877779966"
  scope := "Proposition 7.14: for an irreducible p over any field F (not only a finite one) and \
    a root x of p in a nontrivial F-algebra, orderOf x = orderOf (AdjoinRoot.root \
    p). The right side is Roth's exponent of p (defined on p. 227), the order of X in \
    F[X]/(p); for p coprime to X it is the least positive e with p ∣ X ^ e - 1 when one \
    exists, as it always does over a finite field, and 0 otherwise. Roth excludes scalar \
    multiples of X; they are included here, with both orders 0. Propositions 7.15 and \
    7.16: for F finite with q elements and x a nonzero root of p in any F-algebra, \
    deg p ∣ m iff orderOf x ∣ q ^ m - 1. Nontriviality follows from x ≠ 0. Neither order \
    lemma requires commutativity of the target. Roth states that deg p is the least \
    positive m with e ∣ q ^ m - 1; the divisibility form implies this, since deg p is \
    positive, satisfies the condition, and divides every m that does. Proposition 7.16 is the \
    same statement read through Proposition 7.14, with e the exponent of p; it is not stated \
    separately."

register_result "cyclotomic-cosets-index-conjugates" where
  title := "Cyclotomic cosets index the conjugates of the powers of an element of finite order"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Discussion after Proposition 7.20 (cyclotomic cosets)",
      locator := "Ch. 7, §7.5, p. 230" }
  ]
  theorems := [
    Cslib.isConjRoot_pow_iff_modEq,
    Cslib.natDegree_minpoly_pow_dvd_iff_modEq
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by fable-reviewer-45 (Claude Fable 5.2, \
    non-author, separate review context, not human review), 2026-12-19. Read Roth, \
    Introduction to Coding Theory, CUP 2006 (Ch. 7, doi 10.1017/CBO9780511808968.008), printed \
    pp. 218–232, and compared the unnumbered discussion after Proposition 7.20 on p. 230 \
    (conjugacy classes of roots of x^e - 1, the least t with s q^t ≡ s (mod e), cyclotomic \
    cosets) with isConjRoot_pow_iff_modEq and natDegree_minpoly_pow_dvd_iff_modEq; Roth's t \
    is the class size, hence the degree of the minimal polynomial by the definition on p. \
    219. \
    The source audit through 78cdf6d67a includes fable-reviewer-47's check of the revised \
    entry at https://github.com/cslib-community/cslib-frontier/pull/18908#issuecomment-7877233455 \
    Independent agent codex-roth7-source (Codex GPT-6, authoring fleet) checked this result \
    at c667cbc1bf against pp. 218–222 and 227–231, including the broader ring hypotheses \
    for the order lemmas. See \
    https://github.com/cslib-community/cslib-frontier/pull/18908#issuecomment-7877779966"
  scope := "For α of finite multiplicative order e in a commutative domain that is an algebra \
    over a finite field F with q elements: α ^ s and α ^ t have the same minimal polynomial \
    over F iff s * q ^ i ≡ t [MOD e] for some i below the degree of the minimal polynomial of α \
    ^ s; and that degree divides i iff s * q ^ i ≡ s [MOD e]. Roth takes e coprime to q, α of \
    order e in GF(q^m) with m least such that e ∣ q ^ m - 1, describes each conjugacy class of \
    roots of X ^ e - 1 as {α^s, α^(sq), …, α^(sq^(t-1))} with t the least positive integer such \
    that s q ^ t ≡ s (mod e), and calls the set of exponents a cyclotomic coset. The Lean \
    statements do not build the coset as a set: the first says that the exponents of the \
    conjugates of α ^ s are the residues s q ^ i, and the second that t is the degree of the \
    minimal polynomial of α ^ s (in divisibility form, which implies leastness). Coprimality of \
    e and q is not assumed; it follows from α having order e. The factorization of X ^ e - 1 \
    in Proposition 7.20 itself is not stated, nor is Roth's remark that every root of X ^ e - \
    1 is a power of α."
