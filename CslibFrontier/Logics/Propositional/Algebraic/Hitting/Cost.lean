/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Terms
import CslibFrontier.Foundations.Data.MvPolynomial.CoeffSumBounds

/-!
# Coefficient cost of a family of multipliers

A Nullstellensatz refutation is measured, in the unary and binary encodings of the source, by the
sizes of the coefficients of its multipliers and not only by their number of monomials. For a
function `ν : R → ℕ` assigning a cost to every coefficient, the `ν`-cost of a polynomial is the
sum over its monomials of the cost of the coefficient, and the `ν`-cost of a family of multipliers
is the sum of the costs of its members. With `ν a = |a|` this is the unary size over `ℤ`, with
`ν a = 1` for `a ≠ 0` it counts monomials, and with a bit length it is the binary size.

When `ν 0 = 0` and `ν` is subadditive the cost is subadditive in the polynomials, which is what the
accounting of the certificates of `Cslib.Logic.PL.Hitting.exists_clause_certificate` and
`Cslib.Logic.PL.Hitting.exists_comp_certificate` uses.

## Main definitions

* `Cslib.Logic.PL.Hitting.polyCost`: the `ν`-cost of a polynomial.
* `Cslib.Logic.PL.Hitting.coeffCost`: the `ν`-cost of a family of multipliers.

## Main results

* `Cslib.Logic.PL.Hitting.coeffCost_add_le`, `Cslib.Logic.PL.Hitting.coeffCost_sum_le`:
  subadditivity.
* `Cslib.Logic.PL.Hitting.polyCost_toPoly_le`: the cost of the polynomial of a table is at most the
  number of nonzero entries times a bound on the cost of an entry.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Section 3][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString

section PolyCost

variable {σ : Type*} {R : Type*} [CommSemiring R]

/-- The `ν`-cost of a polynomial: the sum over its monomials of the cost of the coefficient. -/
def polyCost (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ := ∑ m ∈ p.support, ν (p.coeff m)

/-- The `ν`-cost of a family of multipliers: the sum of the costs of its members. -/
def coeffCost {ι : Type*} [Fintype ι] (ν : R → ℕ) (P : ι → MvPolynomial σ R) : ℕ :=
  ∑ i, polyCost ν (P i)

variable {ν : R → ℕ}

theorem polyCost_zero : polyCost ν (0 : MvPolynomial σ R) = 0 := by
  simp [polyCost]

private theorem polyCost_add_le (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : MvPolynomial σ R) : polyCost ν (p + q) ≤ polyCost ν p + polyCost ν q :=
  Cslib.ForMathlib.MvPolynomial.sum_add_le_of_subadditive h0 hadd p q

theorem polyCost_monomial_le (m : σ →₀ ℕ) (a : R) :
    polyCost ν (monomial m a) ≤ ν a := by
  classical
  by_cases ha : a = 0
  · simp [ha, polyCost]
  · simp [polyCost, support_monomial, ha, coeff_monomial]

private theorem polyCost_sum_le (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) {ι : Type*}
    (s : Finset ι) (p : ι → MvPolynomial σ R) :
    polyCost ν (∑ i ∈ s, p i) ≤ ∑ i ∈ s, polyCost ν (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCost_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyCost_add_le h0 hadd _ _).trans (Nat.add_le_add_left ih _)

variable {ι : Type*} [Fintype ι]

theorem coeffCost_add_le (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (P Q : ι → MvPolynomial σ R) :
    coeffCost ν (fun i => P i + Q i) ≤ coeffCost ν P + coeffCost ν Q := by
  unfold coeffCost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => polyCost_add_le h0 hadd _ _

theorem coeffCost_single [DecidableEq ι] (i : ι) (p : MvPolynomial σ R) :
    coeffCost ν (Pi.single i p : ι → MvPolynomial σ R) = polyCost ν p := by
  unfold coeffCost
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact polyCost_zero
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coeffCost_sum_le (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) {κ : Type*}
    (s : Finset κ) (P : κ → ι → MvPolynomial σ R) :
    coeffCost ν (fun i => ∑ k ∈ s, P k i) ≤ ∑ k ∈ s, coeffCost ν (P k) := by
  unfold coeffCost
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => polyCost_sum_le h0 hadd s fun k => P k i

end PolyCost

section Table

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] {ν : R → ℕ}

/-- The cost of the polynomial of a table is at most the number of nonzero entries times a bound
on the cost of an entry. -/
theorem polyCost_toPoly_le (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) {M : ℕ}
    (Q : PartialAssignment V → R) (hQ : ∀ c, Q c ≠ 0 → ν (Q c) ≤ M) :
    polyCost ν (toPoly Q) ≤ M * sparsity Q := by
  classical
  unfold toPoly
  refine (polyCost_sum_le h0 hadd _ _).trans ?_
  have key : ∀ c : PartialAssignment V,
      polyCost ν (C (Q c) * cubePoly R c) ≤ if Q c ≠ 0 then M else 0 := by
    intro c
    by_cases hc : Q c = 0
    · simp [hc, polyCost_zero]
    · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [cubePoly_eq_monomial, C_mul_monomial, mul_one]
      exact (polyCost_monomial_le _ _).trans (hQ c hc)
  refine (Finset.sum_le_sum fun c _ => key c).trans ?_
  unfold sparsity
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

end Table

section L1

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

theorem l1_single_le (μ : AddGroupSeminorm R) (c : PartialAssignment V) (w : R) :
    l1 μ (Pi.single c w) ≤ μ w := by
  unfold l1
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem l1_termTable_le (μ : AddGroupSeminorm R) (L : List (WeightedClause R V)) :
    l1 μ (termTable L) ≤ (L.map fun t => μ t.weight).sum := by
  induction L with
  | nil => simp [termTable, l1]
  | cons t L ih =>
    simp only [termTable, List.map_cons, List.sum_cons]
    exact (l1_add_le μ _ _).trans (add_le_add (l1_single_le μ _ t.weight) ih)

theorem l1_oneSubTable_le (μ : AddGroupSeminorm R) (L : List (WeightedClause R V)) :
    l1 μ (oneSubTable L) ≤ μ 1 + (L.map fun t => μ t.weight).sum :=
  (l1_sub_le μ _ _).trans (add_le_add (l1_single_le μ _ _) (l1_termTable_le μ L))

end L1

end Cslib.Logic.PL.Hitting
