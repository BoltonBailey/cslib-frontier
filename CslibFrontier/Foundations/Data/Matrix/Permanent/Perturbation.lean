/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import Mathlib.Tactic.Ring

/-!
# Entrywise Perturbation Bound for Matrix Permanents

Provides an entrywise Lipschitz perturbation bound for matrix permanents on the hypercube
`[-1, 1]^{α × α}` over a strictly ordered commutative ring.

## Main results

* `Matrix.abs_permanent_sub_le`: if `A, B : Matrix α α R` satisfy `|A i j| ≤ 1`, `|B i j| ≤ 1`,
  and `|A i j - B i j| ≤ ε` for all `i, j`, then
  `|A.permanent - B.permanent| ≤ (Fintype.card α)! · (Fintype.card α) · ε`.
-/

public section

namespace Matrix

private theorem abs_prod_sub_prod_le {ι R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (a b : ι → R) {ε : R}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) (hd : ∀ i ∈ s, |a i - b i| ≤ ε) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : R) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set pa := ∏ i ∈ s, a i
    set pb := ∏ i ∈ s, b i
    have hsplit : a x * pa - b x * pb = a x * (pa - pb) + (a x - b x) * pb := by ring
    rw [hsplit]
    have hpa : |pa - pb| ≤ (s.card : R) * ε :=
      ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    have hpb : |pb| ≤ 1 := Finset.abs_prod_le_one s fun i hi =>
      hb i (Finset.mem_insert_of_mem hi)
    have h1 : |a x * (pa - pb)| ≤ (s.card : R) * ε := by
      rw [abs_mul]
      calc |a x| * |pa - pb|
          ≤ 1 * ((s.card : R) * ε) :=
            mul_le_mul (ha x (Finset.mem_insert_self x s)) hpa (abs_nonneg _) zero_le_one
        _ = (s.card : R) * ε := one_mul _
    have h2 : |(a x - b x) * pb| ≤ ε := by
      rw [abs_mul, mul_comm]
      calc |pb| * |a x - b x|
          ≤ 1 * ε :=
            mul_le_mul hpb (hd x (Finset.mem_insert_self x s)) (abs_nonneg _) zero_le_one
        _ = ε := one_mul _
    calc |a x * (pa - pb) + (a x - b x) * pb|
        ≤ |a x * (pa - pb)| + |(a x - b x) * pb| := abs_add_le _ _
      _ ≤ (s.card : R) * ε + ε := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : R) * ε := by push_cast; ring

/-- Entrywise permanent perturbation bound: if `A, B : Matrix α α R` satisfy `|A i j| ≤ 1`,
`|B i j| ≤ 1`, and `|A i j - B i j| ≤ ε` for all `i, j`, then
`|A.permanent - B.permanent| ≤ (Fintype.card α)! · (Fintype.card α) · ε`. -/
theorem abs_permanent_sub_le {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Matrix α α R) {ε : R}
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1) (hd : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.permanent - B.permanent| ≤ ((Fintype.card α).factorial : R) * (Fintype.card α : R) * ε := by
  rw [Matrix.permanent, Matrix.permanent, ← Finset.sum_sub_distrib]
  have hbound := Finset.abs_sum_le_card_mul (Finset.univ : Finset (Equiv.Perm α))
    (f := fun σ => ∏ i, A (σ i) i - ∏ i, B (σ i) i) (A := (Fintype.card α : R) * ε)
    fun σ _ => by
      simpa only [Finset.card_univ] using
        abs_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
          (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hd (σ i) i)
  simpa only [Finset.card_univ, Fintype.card_perm, mul_assoc] using hbound

end Matrix
