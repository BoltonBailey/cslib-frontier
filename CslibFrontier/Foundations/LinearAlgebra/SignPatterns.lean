/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sign patterns and linear independence

## Main results

* `Cslib.linearIndependent_of_forall_exists_pos_iff` gives the linear independence argument
  underlying the VC dimension bound for halfspaces. It applies to arbitrary families of
  vectors, including the rows of a matrix whose columns realize every sign pattern.
-/

public section

namespace Cslib

/-- If every subset of a family of vectors is precisely the positive set of some
linear functional on the family, the vectors are linearly independent. The functional may
vanish on vectors outside that subset. -/
theorem linearIndependent_of_forall_exists_pos_iff {K M ι : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] (v : ι → M)
    (h : ∀ s : Set ι, ∃ φ : M →ₗ[K] K, ∀ i, 0 < φ (v i) ↔ i ∈ s) :
    LinearIndependent K v := by
  refine linearIndependent_iff'.mpr fun s => ?_
  -- A vanishing combination cannot contain a positive coefficient.
  have nonpos (c : ι → K) (hc : ∑ i ∈ s, c i • v i = 0) (j : ι) (hj : j ∈ s) : c j ≤ 0 := by
    obtain ⟨φ, hφ⟩ := h {i | 0 < c i}
    have hterm (i : ι) : 0 ≤ c i * φ (v i) := by
      rcases le_or_gt (c i) 0 with hi | hi
      · exact mul_nonneg_of_nonpos_of_nonpos hi (not_lt.mp (hi.not_gt ∘ (hφ i).mp))
      · exact (mul_pos hi ((hφ i).mpr hi)).le
    refine le_of_not_gt fun hjpos => ?_
    have hsum : ∑ i ∈ s, c i * φ (v i) = 0 := by
      simpa [map_sum] using congrArg φ hc
    exact (Finset.sum_pos' (fun i _ => hterm i)
      ⟨j, hj, mul_pos hjpos ((hφ j).mpr hjpos)⟩).ne' hsum
  refine fun c hc j hj => le_antisymm (nonpos c hc j hj) ?_
  exact neg_nonpos.mp (nonpos (-c) (by simp [neg_smul, Finset.sum_neg_distrib, hc]) j hj)

end Cslib
