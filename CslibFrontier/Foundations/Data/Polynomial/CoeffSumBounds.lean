/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Triangle and submultiplicative bounds for weighted coefficient sums

For a weight `ν : R → S` on coefficients, the sum `p.sum fun _ a => ν a` of the weights of the
coefficients of a polynomial `p : R[X]` is an `ℓ¹`-type size of `p`. This module proves that
this size inherits the triangle inequality from a subadditive weight, submultiplicativity from a
weight that is moreover submultiplicative, and support-range, monomial-shift, and composition
bounds shared across `Polynomial.coeffNorm1`, `Polynomial.bivariateCoeffNorm1`, and real
coefficient-length proofs.

## Main results

* `Cslib.ForMathlib.Polynomial.sum_eq_sum_range_of_natDegree_le`: rewrite the weighted sum over
  `Finset.range (N + 1)` for any `N ≥ p.natDegree`.
* `Cslib.ForMathlib.Polynomial.sum_X_mul_eq`: multiplying by `X` preserves the weighted coefficient
  sum.
* `Cslib.ForMathlib.Polynomial.sum_add_le_of_subadditive`: the size of `p + q` is at most the sum
  of the sizes.
* `Cslib.ForMathlib.Polynomial.sum_sub_le_of_subadditive`: the size of `p - q` is at most the sum
  of the sizes.
* `Cslib.ForMathlib.Polynomial.sum_mul_le_of_submultiplicative`: the size of `p * q` is at most the
  product of the sizes.
* `Cslib.ForMathlib.Polynomial.sum_C_mul_le_of_submultiplicative`: scaling by `C a` scales the size
  by at most `ν a`.
* `Cslib.ForMathlib.Polynomial.sum_comp_le_mul_pow`: composition `p.comp q` scales the size by at
  most `B ^ d` whenever `p.natDegree ≤ d`, `1 ≤ B`, and the size of `q` is at most `B`.
-/

public section

open Finset _root_.Polynomial

namespace Cslib.ForMathlib.Polynomial

variable {R S : Type*} [Semiring R]

/-- The weighted coefficient sum over `p.support` equals the sum over `Finset.range (N + 1)`
for any `N ≥ p.natDegree`. -/
theorem sum_eq_sum_range_of_natDegree_le [AddCommMonoid S] {ν : R → S} (h0 : ν 0 = 0)
    {p : R[X]} {N : ℕ} (hN : p.natDegree ≤ N) :
    (p.sum fun _ a => ν a) = ∑ i ∈ range (N + 1), ν (p.coeff i) :=
  sum_eq_of_subset _ (fun _ => h0) fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hN))

/-- Multiplying by `X` preserves the weighted coefficient sum. -/
theorem sum_X_mul_eq [AddCommMonoid S] {ν : R → S} (h0 : ν 0 = 0) (p : R[X]) :
    ((X * p).sum fun _ a => ν a) = p.sum fun _ a => ν a := by
  let shift : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hsub : (X * p).support ⊆ p.support.map shift := by
    intro i hi
    rw [mem_support_iff] at hi
    rcases i with _ | i
    · rw [coeff_X_mul_zero] at hi
      exact (hi rfl).elim
    · rw [coeff_X_mul] at hi
      exact mem_map.mpr ⟨i, mem_support_iff.mpr hi, rfl⟩
  rw [sum_eq_of_subset _ (fun _ => h0) hsub, sum_map, _root_.Polynomial.sum]
  exact sum_congr rfl fun i _ => congrArg ν (coeff_X_mul p i)

/-- The weighted coefficient sum of a subadditive weight is subadditive. -/
theorem sum_add_le_of_subadditive [AddCommMonoid S] [PartialOrder S] [IsOrderedAddMonoid S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) (p q : R[X]) :
    ((p + q).sum fun _ a => ν a) ≤ (p.sum fun _ a => ν a) + q.sum fun _ a => ν a := by
  classical
  rw [sum_eq_of_subset _ (fun _ => h0) support_add,
    sum_eq_of_subset _ (fun _ => h0) (subset_union_left (s₂ := q.support)),
    sum_eq_of_subset _ (fun _ => h0) (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => (coeff_add p q i).symm ▸ hadd _ _

/-- The weighted coefficient sum of a negation-invariant subadditive weight satisfies the
difference triangle inequality. -/
theorem sum_sub_le_of_subadditive {R : Type*} [Ring R] [AddCommMonoid S] [PartialOrder S]
    [IsOrderedAddMonoid S] {ν : R → S} (h0 : ν 0 = 0) (hneg : ∀ a, ν (-a) = ν a)
    (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) (p q : R[X]) :
    ((p - q).sum fun _ a => ν a) ≤ (p.sum fun _ a => ν a) + q.sum fun _ a => ν a := by
  rw [sub_eq_add_neg]
  refine (sum_add_le_of_subadditive h0 hadd p (-q)).trans_eq ?_
  congr 1
  rw [sum_eq_of_subset _ (fun _ => h0) support_neg.subset, _root_.Polynomial.sum]
  exact sum_congr rfl fun i _ => by rw [coeff_neg, hneg]

/-- The weighted coefficient sum of a subadditive, submultiplicative weight is
submultiplicative. -/
theorem sum_mul_le_of_submultiplicative [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    ((p * q).sum fun _ a => ν a) ≤ (p.sum fun _ a => ν a) * q.sum fun _ a => ν a := by
  -- Expand `p * q` into the monomials `p_i q_j X^(i+j)` and apply the triangle inequality twice.
  let N : R[X] → S := fun r => r.sum fun _ a => ν a
  have hN0 : N 0 = 0 := sum_zero_index _
  have hNadd : ∀ r s, N (r + s) ≤ N r + N s := sum_add_le_of_subadditive h0 hadd
  calc N (p * q)
      = N (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]
        rfl
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, N (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (le_sum_of_subadditive N hN0.le hNadd _ _).trans
          (sum_le_sum fun i _ => le_sum_of_subadditive N hN0.le hNadd _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          (sum_monomial_index _ _ h0).trans_le (hmul _ _)
    _ = N p * N q := (sum_mul_sum _ _ _ _).symm

/-- Scaling by `C a` scales the weighted coefficient sum by at most `ν a`. -/
theorem sum_C_mul_le_of_submultiplicative [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (a : R) (p : R[X]) :
    ((C a * p).sum fun _ b => ν b) ≤ ν a * (p.sum fun _ b => ν b) :=
  (sum_mul_le_of_submultiplicative h0 hadd hmul (C a) p).trans_eq
    (by rw [sum_C_index h0])

/-- Composition grows the weighted coefficient sum by at most `B ^ d`, where `d ≥ p.natDegree`
and `1 ≤ B` bounds the inner polynomial's weighted sum. -/
theorem sum_comp_le_mul_pow [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
    {ν : R → S} (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) (hnonneg : ∀ a, 0 ≤ ν a)
    (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b)
    {p q : R[X]} {B : S} {d : ℕ} (hdeg : p.natDegree ≤ d) (hB : 1 ≤ B)
    (hq : (q.sum fun _ a => ν a) ≤ B) :
    ((p.comp q).sum fun _ a => ν a) ≤ (p.sum fun _ a => ν a) * B ^ d := by
  let N : R[X] → S := fun r => r.sum fun _ a => ν a
  have hN0 : N 0 = 0 := sum_zero_index _
  have hN1 : N 1 ≤ 1 := by
    rw [← C_1]
    exact (sum_C_index h0).trans_le h1
  have hNnn : ∀ r, 0 ≤ N r := fun r => sum_nonneg fun _ _ => hnonneg _
  have hNadd : ∀ r s, N (r + s) ≤ N r + N s := sum_add_le_of_subadditive h0 hadd
  have hNmul : ∀ r s, N (r * s) ≤ N r * N s := sum_mul_le_of_submultiplicative h0 hadd hmul
  have hNpow : ∀ k, N (q ^ k) ≤ N q ^ k := by
    intro k
    induction k with
    | zero => simpa only [pow_zero] using hN1
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (hNmul _ _).trans (mul_le_mul_of_nonneg_right ih (hNnn q))
  rw [comp_eq_sum_left, _root_.Polynomial.sum]
  refine (le_sum_of_subadditive N hN0.le hNadd _ _).trans ?_
  calc
    ∑ i ∈ p.support, N (C (p.coeff i) * q ^ i)
      ≤ ∑ i ∈ p.support, ν (p.coeff i) * B ^ d := by
        refine sum_le_sum fun i hi =>
          (sum_C_mul_le_of_submultiplicative h0 hadd hmul _ _).trans
            (mul_le_mul_of_nonneg_left ?_ (hnonneg _))
        exact (hNpow i).trans
          ((pow_le_pow_left₀ (hNnn q) hq i).trans
            (pow_le_pow_right₀ hB ((le_natDegree_of_mem_supp i hi).trans hdeg)))
    _ = N p * B ^ d := (sum_mul _ _ _).symm

end Cslib.ForMathlib.Polynomial
