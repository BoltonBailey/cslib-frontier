/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.OfNSR
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.ToNSR
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Variants

/-!
# Hitting refutations and Nullstellensatz refutations over twin variables

Section 3 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026]. A *hitting refutation* of a CNF
formula `φ` is a list of weakenings of clauses of `φ` such that every assignment falsifies exactly
one of them; its *weighted* version attaches nonzero weights and asks that the weights of the
falsified clauses sum to `1` at every assignment (Definition 2.1). A *Nullstellensatz refutation
over twin variables* (NSR) is a Nullstellensatz refutation of `φ` in the variables
`x_v = X (v, true)` and `x̄_v = X (v, false)` from `φ.toPCRPolys R`: the clause polynomials, the
complementarity axioms `x_v + x̄_v - 1` and the Boolean axioms. This module collects the
formalization of the section.

## Main results

* `Cslib.Logic.PL.Hitting.exists_dual_decomposition`: Lemma 3.1, a polynomial in the twin
  variables that vanishes at every valid assignment is a combination of the complementarity axioms
  with controlled sparsity, degree and coefficients.
* `Cslib.Logic.PL.Hitting.exists_nsr_of_isRefutation`: Corollary 3.2.
* `Cslib.Logic.PL.Hitting.exists_nsr_unary_nonneg_of_isRefutation` and
  `Cslib.Logic.PL.Hitting.exists_refutation_of_nsr_unary_nonneg`: Theorem 3.3.
* `Cslib.Logic.PL.Hitting.exists_nsr_monomials_of_isWeightedRefutation`,
  `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_monomials`,
  `Cslib.Logic.PL.Hitting.exists_nsr_unary_of_signed`,
  `Cslib.Logic.PL.Hitting.exists_signed_refutation_of_nsr_unary`,
  `Cslib.Logic.PL.Hitting.exists_nsr_binary_of_isWeightedRefutation` and
  `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_binary`: items 1–3 of Theorem 3.4.

Items 4 and 5 of Theorem 3.4 (fractional and signed fractional hitting refutations against
Nullstellensatz refutations over `ℚ`, in the bit size of fractions) are proved only in the
direction from Nullstellensatz to hitting refutations, by
`Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr`, which holds for every cost of
coefficients.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Section 3][BraulovFilmusSmal2026]
-/
