/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, polynomial degree bounds)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial degree bounds

A strict degree cutoff for one factor and a weak cutoff for the other give a
strict cutoff for the product (`Polynomial.degree_mul_lt_add_of_lt_of_le`).
A strict cutoff on `degree` also bounds `natDegree` by its predecessor, including
for the zero polynomial (`Polynomial.natDegree_le_pred_of_degree_lt`).
For binary and finite products with per-factor `natDegree` bounds,
`Cslib.ForMathlib.Polynomial.natDegree_mul_le_and_coeff` and
`Cslib.ForMathlib.Polynomial.natDegree_prod_le_and_coeff_sum` combine the degree
cutoff with the top-cutoff coefficient factorization.
-/

public section

namespace Polynomial

/-- A polynomial below the strict cutoff `d` has natural degree at most `d - 1`,
including when the polynomial is zero and `d = 0`. -/
theorem natDegree_le_pred_of_degree_lt {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (h : p.degree < d) : p.natDegree ≤ d - 1 :=
  natDegree_le_pred (natDegree_le_of_degree_le h.le) (coeff_eq_zero_of_degree_lt h)

/-- If the first factor has degree below `a` and the second has degree at most `b`,
their product has degree below `a + b`. -/
theorem degree_mul_lt_add_of_lt_of_le {R : Type*} [Semiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.degree < a) (hq : q.degree ≤ b) : (p * q).degree < ↑(a + b) := by
  rw [Nat.cast_add]
  exact (degree_mul_le_of_le le_rfl hq).trans_lt
    (WithBot.add_lt_add_right WithBot.coe_ne_bot hp)

end Polynomial

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial
open scoped BigOperators

/-- Scanning a coefficient prefix containing the leading term gives the natural degree. -/
theorem findGreatest_coeff_ne_zero {R : Type*} [Semiring R] [DecidableEq R] {p : R[X]}
    {r : ℕ} (h : p.natDegree ≤ r) :
    Nat.findGreatest (fun i => p.coeff i ≠ 0) r = p.natDegree := by
  refine Nat.findGreatest_eq_iff.mpr ⟨h, fun hn => ?_, fun i hi _ => ?_⟩
  · rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn))
  · exact not_not.mpr (coeff_eq_zero_of_natDegree_lt hi)

/-- If `p.natDegree ≤ kp` and `q.natDegree ≤ kq`, then `p * q` has degree at most `kp + kq` and
its `(kp + kq)`-th coefficient is `p.coeff kp * q.coeff kq`. -/
theorem natDegree_mul_le_and_coeff {R : Type*} [Semiring R] {p q : R[X]} {kp kq : ℕ}
    (hp : p.natDegree ≤ kp) (hq : q.natDegree ≤ kq) :
    (p * q).natDegree ≤ kp + kq ∧ (p * q).coeff (kp + kq) = p.coeff kp * q.coeff kq :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp hq), coeff_mul_add_eq_of_natDegree_le hp hq⟩

/-- If each factor `f i` for `i ∈ s` has `natDegree ≤ k i`, then `∏ i ∈ s, f i` has degree at
most `∑ i ∈ s, k i` and its `(∑ i ∈ s, k i)`-th coefficient is `∏ i ∈ s, (f i).coeff (k i)`. -/
theorem natDegree_prod_le_and_coeff_sum {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (k : ι → ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ k i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, k i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, (f i).coeff (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hdeg, hcoeff⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact (natDegree_mul_le_and_coeff (hf a (Finset.mem_insert_self a s)) hdeg).imp id
      fun h => by rw [h, hcoeff]

end Cslib.ForMathlib.Polynomial
