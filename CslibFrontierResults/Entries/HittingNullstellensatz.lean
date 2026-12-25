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
