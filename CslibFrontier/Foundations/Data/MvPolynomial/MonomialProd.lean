/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

/-!
# Products of Variables as `MvPolynomial.monomial`

Small shared lemmas rewriting finite products of `MvPolynomial.X` and powers of `MvPolynomial.X`
into `MvPolynomial.monomial`, avoiding private duplication across combinatorics and complexity
modules.

## Main results

* `MvPolynomial.prod_X_eq_monomial`: `∏ j ∈ s, X (g j)` as `monomial (∑ j ∈ s, single (g j) 1) 1`.
* `MvPolynomial.prod_X_eq_monomial_count`: over a finite variable type, `∏ j ∈ s, X (g j)` as the
  monomial with fiber-cardinality exponent vector.
* `MvPolynomial.prod_X_eq_monomial_indicator`: `∏ i ∈ S, X i` as the squarefree indicator monomial.
* `MvPolynomial.monomial_equivFunOnFinite_eq_prod`: unit-coefficient monomial of `w : σ → ℕ` as
  `∏ i, X i ^ w i`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace MvPolynomial

open scoped BigOperators

universe u

/-- Any finite product of variables `∏ j ∈ s, X (g j)` is the unit-coefficient monomial whose
exponent is the sum of single-variable indicators `∑ j ∈ s, Finsupp.single (g j) 1`. -/
theorem prod_X_eq_monomial {R : Type u} [CommSemiring R] {ι σ : Type*}
    (s : Finset ι) (g : ι → σ) :
    (∏ j ∈ s, (X (g j) : MvPolynomial σ R)) =
      monomial (∑ j ∈ s, Finsupp.single (g j) 1) 1 :=
  (monomial_sum_one s fun j => Finsupp.single (g j) 1).symm

/-- Over a finite variable type `σ`, `∏ j ∈ s, X (g j)` is the unit-coefficient monomial whose
exponent at `a : σ` counts `{j ∈ s | g j = a}`. -/
theorem prod_X_eq_monomial_count {R : Type u} [CommSemiring R] {ι σ : Type*}
    [Finite σ] [DecidableEq σ] (s : Finset ι) (g : ι → σ) :
    (∏ j ∈ s, (X (g j) : MvPolynomial σ R)) =
      monomial
        (Finsupp.equivFunOnFinite.symm fun a : σ => (s.filter fun j => g j = a).card) 1 := by
  rw [prod_X_eq_monomial]
  apply congrArg (fun d => monomial d (1 : R))
  ext a
  change (∑ j ∈ s, Finsupp.single (g j) 1) a = (s.filter fun j => g j = a).card
  simp only [sum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id, eq_comm]

/-- Over a finite variable type `σ`, `∏ i ∈ S, X i` is the squarefree monomial whose exponent is
the indicator function of `S`. -/
theorem prod_X_eq_monomial_indicator {R : Type u} [CommSemiring R] {σ : Type*}
    [Finite σ] [DecidableEq σ] (S : Finset σ) :
    (∏ i ∈ S, (X i : MvPolynomial σ R)) =
      monomial
        (Finsupp.equivFunOnFinite.symm fun i : σ => if i ∈ S then 1 else 0) 1 := by
  rw [prod_X_eq_monomial_count S (fun x => x)]
  apply congrArg (fun d => monomial d (1 : R))
  ext a
  change (S.filter fun j => j = a).card = if a ∈ S then 1 else 0
  by_cases ha : a ∈ S
  · simp only [Finset.filter_eq', ha, ↓reduceIte, Finset.card_singleton]
  · simp only [Finset.filter_eq', ha, ↓reduceIte, Finset.card_empty]

/-- Over a finite variable type `σ`, the unit-coefficient monomial with exponent vector `w : σ → ℕ`
equals `∏ i : σ, X i ^ w i`. -/
theorem monomial_equivFunOnFinite_eq_prod {R : Type u} [CommSemiring R] {σ : Type*}
    [Fintype σ] (w : σ → ℕ) :
    monomial (Finsupp.equivFunOnFinite.symm w) (1 : R) =
      ∏ i : σ, (X i : MvPolynomial σ R) ^ w i := by
  rw [monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · refine Finset.prod_congr rfl fun i _ => rfl
  · intro i _
    simp only [pow_zero]

end MvPolynomial
