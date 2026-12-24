/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, next to `eq_pos_convex_span_of_mem_convexHull`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The convex hull of a compact set

In a finite-dimensional space the convex hull of a compact set is compact. By Carathéodory's
theorem it is the image of a compact set of weights and points under a continuous map. Mathlib has
this for finite sets, as `Set.Finite.isCompact_convexHull`.
-/

open Set Finset

namespace Cslib.ForMathlib

/-- The convex hull of a compact set in a finite-dimensional space is compact. -/
public theorem isCompact_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] {s : Set E}
    (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let n := Module.finrank ℝ E + 1
  have key : convexHull ℝ s = (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
      ({w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ Set.univ.pi fun _ => s) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι, _, z, w, hz, ind, hw, sum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
      obtain ⟨e⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin]
        exact ind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _)))
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => a), ⟨⟨fun i => ?_, ?_⟩,
        fun i _ => ?_⟩, ?_⟩
      · by_cases h : ∃ j, e j = i
        · obtain ⟨j, rfl⟩ := h
          simpa [e.injective.extend_apply] using (hw j).le
        · simp [Function.extend_apply' _ _ _ h]
      · rw [← sum]
        refine (Fintype.sum_of_injective e e.injective w (Function.extend e w 0) (fun i h => ?_)
          fun i => ?_).symm
        · simp [Function.extend_apply' w _ i h]
        · simp [e.injective.extend_apply]
      · by_cases h : ∃ j, e j = i
        · obtain ⟨j, rfl⟩ := h
          simpa [e.injective.extend_apply] using hz ⟨j, rfl⟩
        · simpa [Function.extend_apply' _ _ _ h] using ha
      · refine (Fintype.sum_of_injective e e.injective _ _ (fun i h => ?_) fun i => ?_).symm
        · simp [Function.extend_apply' w _ i h]
        · simp [e.injective.extend_apply]
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ =>
        subset_convexHull ℝ s (hz i trivial)
  rw [key]
  exact (isCompact_nonneg_sum_eq_one.prod (isCompact_univ_pi fun _ => hs)).image (by fun_prop)

end Cslib.ForMathlib
