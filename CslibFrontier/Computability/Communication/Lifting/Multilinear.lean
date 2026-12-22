/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset

/-!
# Squarefree coefficients on the Boolean cube

Coefficients are indexed by subsets of a finite coordinate type, including the empty set.
The values at Boolean inputs are used both for partitions of unity and their dual witnesses.
-/

public section

namespace Cslib.Communication.Lifting

/-- Evaluate squarefree coefficients at a Boolean input interpreted as zeros and ones. -/
@[expose] def evalMultilinear {ι F : Type*} [Fintype ι] [CommSemiring F]
    (c : Finset ι → F) (z : ι → Bool) : F :=
  ∑ S : Finset ι, c S * ∏ j ∈ S, (if z j then (1 : F) else 0)

open Finset in
/-- Boolean values determine all squarefree coefficients, even in positive characteristic. -/
theorem evalMultilinear_injective {ι F : Type*} [Fintype ι] [CommRing F] :
    Function.Injective (evalMultilinear (ι := ι) (F := F)) := by
  classical
  intro c e he
  by_contra hne
  obtain ⟨T, hT⟩ := Function.ne_iff.mp hne
  let U := univ.filter (fun S => c S ≠ e S)
  obtain ⟨S, hS, hmin⟩ := exists_min_image U card ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
  have h := congrFun he (fun j => decide (j ∈ S))
  unfold evalMultilinear at h
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single S] at h
  · have hp : (∏ j ∈ S, if decide (j ∈ S) then (1 : F) else 0) = 1 :=
      prod_eq_one fun j hj => by simp [hj]
    exact (mem_filter.mp hS).2 (by simpa only [hp, mul_one, sub_eq_zero] using h)
  · intro A _ hA
    by_cases ha : A ⊆ S
    · have heq : c A = e A := by
        by_contra h
        exact (card_lt_card ⟨ha, fun h' => hA (Subset.antisymm ha h')⟩).not_ge
          (hmin A (mem_filter.mpr ⟨mem_univ _, h⟩))
      rw [heq, sub_self]
    · obtain ⟨j, hj, hj'⟩ := not_subset.mp ha
      rw [prod_eq_zero hj (by simp [hj']), mul_zero, mul_zero, sub_self]
  · simp

end Cslib.Communication.Lifting
