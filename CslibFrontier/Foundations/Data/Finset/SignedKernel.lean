/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Abs
import CslibFrontier.Foundations.Data.Finset.IntersectionCounts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed vectors invisible to subset sums

A collision between intersection counts gives a nonzero vector in the integer kernel
of a family of subset tests. The bound uses the actual number of unknown positions
in each test, even when the ambient type is infinite.

## Main results

* `Cslib.exists_signed_kernel_of_prod_card_inter_lt` gives a vector supported in the
  unknown region, with entries in {-1, 0, 1} and all tested sums zero.

## References

* [Fixed rectangle measurements](https://opengoat.com/c/pnp/t/1b0dc45b3f0b.json).
  This generalizes the signed dependence step of the trace obstruction.
-/

public section

namespace Cslib

open Finset

/-- With too few possible count profiles, some nonzero signed vector supported in
`U` sums to zero on every test. -/
theorem exists_signed_kernel_of_prod_card_inter_lt {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : Finset α) (A : ι → Finset α)
    (h : ∏ j, ((A j ∩ U).card + 1) < 2 ^ U.card) :
    ∃ z : α → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ 1) ∧ (∀ i ∉ U, z i = 0) ∧
      ∀ j, ∑ i ∈ A j, z i = 0 := by
  obtain ⟨s, hs, t, ht, ne, eq⟩ := exists_ne_of_prod_card_inter_lt U A h
  let bit (V : Finset α) (i : α) : ℤ := if i ∈ V then 1 else 0
  refine ⟨fun i => bit s i - bit t i, ?_, ?_, ?_, ?_⟩
  · intro e
    apply ne
    ext i
    have hi := congrFun e i
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [bit, a, b] at hi ⊢
  · intro i
    simp only [bit]
    split_ifs <;> decide
  · intro i hi
    simp [bit, mt (@hs i) hi, mt (@ht i) hi]
  intro j
  have count (V : Finset α) : (∑ i ∈ A j, bit V i) = ((A j ∩ V).card : ℤ) := by
    unfold bit
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  rw [sum_sub_distrib, count, count, eq j, sub_self]

end Cslib
