/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Foundations.Data.Nat.DigitSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Frobenius `p`-Weight Degree of Multivariate Polynomials

Defines the base-`p` Frobenius weight `frobeniusPWeight p m` of an exponent vector and the
Frobenius `p`-weight degree `pWeightDegree p P` of a multivariate polynomial, and establishes its
basic structural inequalities (`pWeightDegree_le_totalDegree`, `pWeightDegree_X_pow_prime_pow`,
`pWeightDegree_add_le`, `pWeightDegree_mul_le`).

## Main definitions

* `Cslib.FieldTheory.Finite.frobeniusPWeight`: base-`p` digit-sum Frobenius weight of an exponent
  vector.
* `Cslib.FieldTheory.Finite.pWeightDegree`: Frobenius `p`-weight degree of a multivariate
  polynomial.

## Main results

* `Cslib.FieldTheory.Finite.pWeightDegree_le_totalDegree`: `pWeightDegree p P ≤ P.totalDegree`.
* `Cslib.FieldTheory.Finite.pWeightDegree_X_pow_prime_pow`:
  `pWeightDegree p ((X v) ^ (p ^ a)) = 1`.
* `Cslib.FieldTheory.Finite.pWeightDegree_add_le`:
  `pWeightDegree p (P + Q) ≤ max (pWeightDegree p P) (pWeightDegree p Q)`.
* `Cslib.FieldTheory.Finite.pWeightDegree_mul_le`:
  `pWeightDegree p (P * Q) ≤ pWeightDegree p P + pWeightDegree p Q`.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

/-- The base-`p` Frobenius weight `∑ v, s_p(m v)` of a finitely supported exponent vector `m`,
where `s_p(e) = (Nat.digits p e).sum` is the sum of base-`p` digits of `e`. -/
@[expose] def frobeniusPWeight (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e => (Nat.digits p e).sum

/-- The Frobenius `p`-weight degree `max_{m ∈ P.support} frobeniusPWeight p m` of a multivariate
polynomial `P` (`0` for the zero or constant polynomial). -/
@[expose] noncomputable def pWeightDegree (p : ℕ) {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) : ℕ :=
  P.support.sup (frobeniusPWeight p)

/-- The Frobenius `p`-weight degree of `P` is at most `P.totalDegree` (`2 ≤ p`). -/
theorem pWeightDegree_le_totalDegree {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) :
    pWeightDegree p P ≤ P.totalDegree := by
  have _ := hp
  rw [pWeightDegree, MvPolynomial.totalDegree]
  refine Finset.sup_mono_fun fun m _ => ?_
  rw [frobeniusPWeight, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun v _ => Nat.digit_sum_le p (m v)

/-- Every pure Frobenius power `(X v) ^ (p ^ a)` over a nontrivial semiring has `pWeightDegree = 1`.
-/
theorem pWeightDegree_X_pow_prime_pow {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    [Nontrivial R] (v : σ) (a : ℕ) :
    pWeightDegree p ((X v : MvPolynomial σ R) ^ (p ^ a)) = 1 := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, pWeightDegree, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero, Finset.sup_singleton, frobeniusPWeight,
    Finsupp.sum_single_index (by simp)]
  exact Nat.sum_digits_pow (by omega) a

/-- Ultrametric subadditivity of `pWeightDegree` under addition. -/
theorem pWeightDegree_add_le (p : ℕ) {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) :
    pWeightDegree p (P + Q) ≤ max (pWeightDegree p P) (pWeightDegree p Q) := by
  classical
  rw [pWeightDegree]
  exact (Finset.sup_mono MvPolynomial.support_add).trans Finset.sup_union.le

private theorem frobeniusPWeight_add_le {p : ℕ} {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    frobeniusPWeight p (m₁ + m₂) ≤ frobeniusPWeight p m₁ + frobeniusPWeight p m₂ := by
  classical
  let S := m₁.support ∪ m₂.support
  have hs1 : frobeniusPWeight p m₁ = ∑ v ∈ S, (Nat.digits p (m₁ v)).sum :=
    Finsupp.sum_of_support_subset m₁ subset_union_left _ fun _ _ => by simp
  have hs2 : frobeniusPWeight p m₂ = ∑ v ∈ S, (Nat.digits p (m₂ v)).sum :=
    Finsupp.sum_of_support_subset m₂ subset_union_right _ fun _ _ => by simp
  have hs12 : frobeniusPWeight p (m₁ + m₂) = ∑ v ∈ S, (Nat.digits p ((m₁ + m₂) v)).sum :=
    Finsupp.sum_of_support_subset (m₁ + m₂) Finsupp.support_add _ fun _ _ => by simp
  rw [hs12, hs1, hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [Fin.sum_univ_two, add_apply] using
    Nat.sum_digits_sum_le p (univ : Finset (Fin 2)) ![m₁ v, m₂ v]

/-- Subadditivity of `pWeightDegree` under multiplication (`2 ≤ p`). -/
theorem pWeightDegree_mul_le {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) :
    pWeightDegree p (P * Q) ≤ pWeightDegree p P + pWeightDegree p Q := by
  classical
  have _ := hp
  rw [pWeightDegree, Finset.sup_le_iff]
  intro m hm
  have hne : (P * Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨m₁, m₂⟩, hmem_anti, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm₁ : m₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
  have hm₂ : m₂ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
  rw [← Finset.mem_antidiagonal.mp hmem_anti]
  exact (frobeniusPWeight_add_le m₁ m₂).trans
    (Nat.add_le_add (Finset.le_sup hm₁) (Finset.le_sup hm₂))

end Cslib.FieldTheory.Finite
