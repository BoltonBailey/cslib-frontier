/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Decomposition
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.ToNSR
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Variants

/-!
# Collected results: hitting refutations and Nullstellensatz refutations over twin variables
-/

register_result "hitting-dual-decomposition" where
  title := "Braulov–Filmus–Smal: a succinct polynomial vanishing at the valid assignments is a \
    sparse combination of the complementarity axioms"
  topic := "proof complexity"
  sources := [
    { paper := BraulovFilmusSmal2026,
      theorem := "Lemma 3.1",
      locator := "arXiv:2612.37676v1, Section 3" }
  ]
  theorems := [
    Cslib.Logic.PL.Hitting.exists_dual_decomposition
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source checks (not human review). A six-point check by Codex \
    (AI agent, not an author) read Braulov–Filmus–Smal, Hitting is Nullstellensatz in Disguise, \
    arXiv:2612.37676v1 (22 Dec 2026) directly in the PDF, Section 3, Lemma 3.1 (printed \
    pp. 10–11, https://arxiv.org/pdf/2612.37676v1#page=10), against \
    Cslib.Logic.PL.Hitting.exists_dual_decomposition at commit cd6591b061; it records that the \
    algorithmic remark of the source is outside the formalization \
    (https://github.com/cslib-community/cslib-frontier/issues/22133#issuecomment-8052751632). A \
    second check by a fresh-context Claude Code agent on 2026-12-24 compared the same theorem \
    and the definitions it uses (toPoly, cubePoly, val, Vanishes, sparsity, l1, Free, Supp, \
    PartialAssignment.support and Agrees, Literal.toPolyAssignment) with the definitions of \
    Section 3 and Lemma 3.1 in the HTML rendering (https://arxiv.org/html/2612.37676v1); it did \
    not inspect the Lean proofs."
  scope := "A table of coefficients P on partial assignments of the variables (a multilinear \
    polynomial in the twin variables x_v = X (v, true), x̄_v = X (v, false) with no monomial \
    containing both, Cslib.Logic.PL.Hitting.toPoly) supported on a finite set S of variables, \
    vanishing at every valid assignment x̄_v = 1 - x_v, x_v ∈ {0, 1}, and with every monomial of \
    degree at most d (any upper bound on the degree of P), satisfies \
    toPoly P = ∑_{k ∈ S} toPoly (Q k) * (x_k + x̄_k - 1) in MvPolynomial (Literal V) R for tables \
    Q k free of x_k and x̄_k and supported on S, with: total sparsity ∑ sparsity (Q k) ≤ σ^2 - σ \
    for the sparsity σ of P (the statement of the source says polynomial in σ and its proof \
    reaches σ^(log_{3/2} 2) - σ, so this exponent is weaker than the proof but is a polynomial); \
    every monomial of every Q k of degree at most 3 d / 2 (the statement of the source says O(d) \
    and its proof gives 3 d / 2); and every coefficient of every Q k at most ∑_c ν (P c) for \
    every real-valued additive group seminorm ν (AddGroupSeminorm R) at once (the multipliers do \
    not depend on ν), which covers the absolute value over ℤ and ℚ. The ring is any commutative \
    ring. The remark that the proof is algorithmic is not formalized."

register_result "hitting-nullstellensatz-simulation" where
  title := "Braulov–Filmus–Smal: a hitting refutation gives a Nullstellensatz refutation over twin \
    variables of polynomial size and linear degree with coefficients of magnitude at most s + 1"
  topic := "proof complexity"
  sources := [
    { paper := BraulovFilmusSmal2026,
      theorem := "Corollary 3.2",
      locator := "arXiv:2612.37676v1, Section 3, p. 11" }
  ]
  theorems := [
    Cslib.Logic.PL.Hitting.exists_nsr_of_isRefutation
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source checks (not human review). A six-point check by Codex \
    (AI agent, not an author) read Braulov–Filmus–Smal, Hitting is Nullstellensatz in Disguise, \
    arXiv:2612.37676v1 (22 Dec 2026) in the PDF, Sections 2.1–2.2 (p. 5), the conventions for \
    Nullstellensatz refutations over twin variables in Section 3 (p. 9) and Corollary 3.2 with \
    its proof (p. 11, https://arxiv.org/pdf/2612.37676v1#page=11), against \
    Cslib.Logic.PL.Hitting.exists_nsr_of_isRefutation at commit 40a937bc2f \
    (https://github.com/cslib-community/cslib-frontier/pull/22219#issuecomment-8055103222). An \
    earlier fresh-context Claude Code agent check of the HTML rendering on 2026-12-24 found that \
    the statement of the corollary includes the bound s + 1 on every coefficient, which this \
    theorem states."
  scope := "Over ℤ, a hitting refutation of a CNF φ (Cslib.Logic.PL.Hitting.IsRefutation: a list \
    of s weakenings of clauses of φ such that every assignment falsifies exactly one of them), \
    each of the s weakenings having at most W distinct literals, gives a Nullstellensatz \
    refutation (Cslib.Logic.PL.NS.IsProof, an exact identity in the twin variables x_v = X (v, \
    true), x̄_v = X (v, false)) from Cslib.Logic.PL.CNF.toPCRPolys ℤ (the clause polynomials ∏_{l \
    ∈ C} X l.negate, the complementarity axioms x_v + x̄_v - 1 and the Boolean axioms X l ^ 2 - X \
    l) of size Cslib.Logic.PL.NS.size at most 3 (s + 1) ^ 2, with twice its degree at most 3 W + \
    2, in which every coefficient of every multiplier has magnitude at most s + 1 and the \
    multipliers of the clause polynomials have nonnegative coefficients. NS.size is the sum over \
    the inputs of the number of monomials of the input times the number of monomials of its \
    multiplier (all monomial pairs, before collection), so it bounds the number of monomials of \
    the multipliers (the sparsity of the source) and, since every input has at most three \
    monomials, exceeds it at most threefold. The source states sparsity poly(s) and degree O(W); \
    the constants here are explicit. Clauses are lists of literals, and a weakening may be a \
    tautology, an extension of the source's definition: such a clause is falsified by no \
    assignment, and the proof drops it. The module also proves extensions of the argument to \
    weighted hitting refutations over any nontrivial commutative ring, which are not part of this \
    entry. The source is arXiv v1 only (22 Dec 2026), unrefereed; its AI Methodology section \
    reports AI assistance in proof development and writing."

register_result "hitting-nullstellensatz-variants" where
  title := "Braulov–Filmus–Smal: hitting refutations against positive unary, unary, binary and \
    monomial-count Nullstellensatz refutations over twin variables"
  topic := "proof complexity"
  sources := [
    { paper := BraulovFilmusSmal2026,
      theorem := "Theorem 3.3 and Theorem 3.4, items 1–3",
      locator := "arXiv:2612.37676v1, Section 3 (size measures of Section 2.2)" }
  ]
  theorems := [
    Cslib.Logic.PL.Hitting.exists_nsr_unary_nonneg_of_isRefutation,
    Cslib.Logic.PL.Hitting.exists_refutation_of_nsr_unary_nonneg,
    Cslib.Logic.PL.Hitting.exists_nsr_monomials_of_isWeightedRefutation,
    Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_monomials,
    Cslib.Logic.PL.Hitting.exists_nsr_unary_of_signed,
    Cslib.Logic.PL.Hitting.exists_signed_refutation_of_nsr_unary,
    Cslib.Logic.PL.Hitting.exists_nsr_binary_of_isWeightedRefutation,
    Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_binary
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by a fresh-context Claude Code agent \
    (not an author; not human review) on 2026-12-24 at commit 8bc04d9eee, the head of pull request \
    #22313, recorded in \
    https://github.com/cslib-community/cslib-frontier/pull/22313#issuecomment-8058697744. Checked \
    exists_nsr_unary_nonneg_of_isRefutation, exists_refutation_of_nsr_unary_nonneg, \
    exists_nsr_monomials_of_isWeightedRefutation, exists_isWeightedRefutation_of_nsr_monomials, \
    exists_nsr_unary_of_signed, exists_signed_refutation_of_nsr_unary, \
    exists_nsr_binary_of_isWeightedRefutation and exists_isWeightedRefutation_of_nsr_binary with \
    the definitions they use (WeightedClause, IsWeightedRefutation, IsRefutation, weightSum, \
    CNF.toPCRPolys, Clause.toPCRPoly, PCR.complementAxiom, Algebraic.boolAxioms, NS.IsProof, \
    NS.degree, coeffCost, polyCost, bitCost, unarySize, binarySize, Clause.width) against \
    Braulov–Filmus–Smal arXiv:2612.37676v1 (22 Dec 2026, https://arxiv.org/abs/2612.37676v1): \
    Definition 2.1, Definition 2.2 and the size measures of Section 2.2, and Section 3 (NSR, unary \
    and bit size, puNSR, Theorem 3.3, the definition of strong polynomial equivalence, and Theorem \
    3.4 items 1–5), read in the HTML rendering (https://arxiv.org/html/2612.37676v1, no page \
    numbers) through an automated fetch tool; items 4 and 5 of Theorem 3.4 are outside the entry; \
    the PDF and the Lean proofs were not inspected."
  scope := "The size of a Nullstellensatz refutation over twin variables \
    (Cslib.Logic.PL.NS.IsProof, an exact identity, from Cslib.Logic.PL.CNF.toPCRPolys: the clause \
    polynomials ∏_{l ∈ C} X l.negate, the complementarity axioms x_v + x̄_v - 1 and the Boolean \
    axioms X l ^ 2 - X l) is the cost of the coefficients of all its multipliers \
    (Cslib.Logic.PL.Hitting.coeffCost). Over ℤ with the unary cost |a| (the unary size of the \
    source): a signed hitting refutation (weights ±1) with s terms of width at most W gives a \
    refutation of unary size at most s + (s + 1)^3 and degree at most (3 W + 2) / 2, and \
    conversely a refutation over ℤ of unary size S and degree d gives a signed hitting refutation \
    with at most S terms (a weight c is replaced by |c| copies of its sign) of width at most d \
    (Theorem 3.4, item 2). A hitting refutation (Cslib.Logic.PL.Hitting.IsRefutation: every \
    assignment falsifies exactly one of its s clauses) gives a refutation of unary size at most s \
    + (s + 1)^3 and degree at most (3 W + 2) / 2 whose clause-polynomial multipliers have \
    nonnegative coefficients (positive unary Nullstellensatz), and conversely such a refutation of \
    unary size S and degree d gives a hitting refutation with at most S clauses of width at most d \
    (Theorem 3.3). With the binary cost bitCost a = Nat.size |a| + 1 for a ≠ 0, which equals the \
    source's bit(a/1) = ⌈log₂(1 + |a|)⌉ + ⌈log₂(1 + 1)⌉, a weighted hitting refutation over ℤ with \
    s terms, width at most W and binary weight size B gives a refutation of binary size at most B \
    + (B + 2)(s + 1)^2 and degree at most (3 W + 2) / 2, and conversely a refutation over ℤ gives \
    a weighted hitting refutation whose binary weight size is at most the binary size of the \
    multipliers and whose width is at most the degree (Theorem 3.4, item 3). Over any nontrivial \
    commutative ring, in particular 𝔽_p, a weighted hitting refutation with s terms and width at \
    most W gives a refutation with at most s + (s + 1)^2 monomials in all its multipliers and \
    degree at most (3 W + 2) / 2, and a refutation with S monomials in its multipliers and degree \
    d gives a weighted hitting refutation with at most S terms and width at most d; in both \
    directions the coefficients of the clause-polynomial multipliers lie in a subsemiring A of the \
    ring when the weights do, and conversely (Theorem 3.4, item 1, with the number of terms of mod \
    p hitting). The bounds do not depend on the number of variables; hitting sizes count terms, \
    while the source's Section 2 size of a signed or unweighted hitting refutation is twice that. \
    Widths are numbers of distinct literals of the weakenings; a weakening may be a tautology, an \
    extension of the source's definition, which the conversions drop. Items 4 and 5 of Theorem 3.4 \
    (fractional and signed fractional hitting against Nullstellensatz refutations over ℚ in the \
    bit size of fractions) are not part of this entry. Their direction from hitting to \
    Nullstellensatz is not proved: over ℚ with the nonnegative rationals as subsemiring, the \
    monomial-count theorems give only the number of monomials and the nonnegativity of the \
    clause-polynomial multipliers, not a bound on bit size. Their direction from Nullstellensatz \
    to hitting is Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr (outside this entry), \
    which bounds the cost of the weights by that of the multipliers for every cost of coefficients \
    and keeps the nonnegativity. The source is arXiv v1 only (22 Dec 2026), unrefereed; its AI \
    Methodology section reports AI assistance in proof development and writing."
