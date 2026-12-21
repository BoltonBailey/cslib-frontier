/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `Convexity.StdSimplex.compactSpace`)

public import CslibFrontier.Init
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Compactness of budget sets and the probability simplex

This module provides coordinate-space compactness lemmas for nonnegative real vectors on a finite
index type:

* `Cslib.ForMathlib.isCompact_nonneg_sum_le`: nonnegative vectors with coordinate sum at most `c`
  form a compact set, proved as a closed subset of the product of compact intervals `[0, c]`. This
  covers capacity, budget and sub-probability sets of allocations.
* `Cslib.ForMathlib.isCompact_nonneg_sum_eq_one`: the probability simplex `{v : ι → ℝ | (∀ i,
  0 ≤ v i) ∧ ∑ i, v i = 1}` is compact, deduced from Mathlib's `Convexity.StdSimplex.compactSpace`
  via `Convexity.StdSimplex.range_toFun_comp_weights`.
-/

public section

namespace Cslib.ForMathlib

/-- On a finite index type, the nonnegative real vectors with coordinate sum at most `c` form a
compact set. -/
theorem isCompact_nonneg_sum_le {ι : Type*} [Fintype ι] (c : ℝ) :
    IsCompact {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ c} :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_Ici.inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
    fun _ hv i _ =>
      ⟨hv.1 i, (Finset.single_le_sum (fun k _ => hv.1 k) (Finset.mem_univ i)).trans hv.2⟩

/-- On a finite index type, the standard probability simplex of nonnegative real vectors with
coordinate sum `1` is compact. -/
theorem isCompact_nonneg_sum_eq_one {ι : Type*} [Fintype ι] :
    IsCompact {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} := by
  rw [Set.ofPred_and, Set.ofPred_forall, ← Convexity.StdSimplex.range_toFun_comp_weights]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

end Cslib.ForMathlib
