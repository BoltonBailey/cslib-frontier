/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A sum of one constant on a set and another outside

`Finset.sum_ite_const_zero` computes the sum of a constant on the indices satisfying a predicate.
`Fintype.sum_ite_mem_const`: over a finite type, the sum of `y` on a set `A` and of `z` outside
is `|A| * y + (card - |A|) * z`.
-/

public section

open Finset

/-- A constant supported on the indices satisfying `p` sums to the size of that support
times the constant. -/
theorem Finset.sum_ite_const_zero {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] (a : M) :
    ∑ i ∈ s, (if p i then a else 0) = (s.filter p).card • a := by
  rw [← sum_filter, sum_const]

/-- The sum over a finite type of one constant on a set and another outside it. -/
theorem Fintype.sum_ite_mem_const {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Finset ι) (y z : R) :
    ∑ a : ι, (if a ∈ A then y else z) = A.card * y + ((Fintype.card ι : R) - A.card) * z := by
  rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ _), card_univ, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (card_le_univ _)]
