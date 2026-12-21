/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Separation by closed balls

Finitely many distinct centers in a metric space have disjoint positive-radius closed
balls contained in prescribed neighborhoods of their centers.
-/

public section

open Filter Metric Set

namespace Cslib.ForMathlib.Metric

/-- At finitely many distinct indexed centers, choose pairwise disjoint closed balls
of positive radius, each contained in its prescribed neighborhood. -/
theorem exists_pairwiseDisjoint_closedBall {ι X : Type*} [MetricSpace X] {s : Set ι}
    (hs : s.Finite) {center : ι → X} (hc : InjOn center s) {U : ι → Set X}
    (hU : ∀ i ∈ s, U i ∈ nhds (center i)) :
    ∃ radius : ι → ℝ, (∀ i ∈ s, 0 < radius i) ∧
      s.PairwiseDisjoint (fun i => closedBall (center i) (radius i)) ∧
      ∀ i ∈ s, closedBall (center i) (radius i) ⊆ U i := by
  classical
  obtain ⟨V, hV, hsep⟩ := (hs.image center).t2_separation
  have hlocal (i : ι) : ∃ r : ℝ, i ∈ s →
      0 < r ∧ closedBall (center i) r ⊆ V (center i) ∩ U i := by
    by_cases hi : i ∈ s
    · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
        (inter_mem ((hV (center i)).2.mem_nhds (hV (center i)).1) (hU i hi))
      exact ⟨r, fun _ => ⟨hr, hsub⟩⟩
    · exact ⟨1, fun h => (hi h).elim⟩
  choose radius hr using hlocal
  refine ⟨radius, fun i hi => (hr i hi).1, ?_, fun i hi _ hz => ((hr i hi).2 hz).2⟩
  intro i hi j hj hij
  exact (hsep (mem_image_of_mem center hi) (mem_image_of_mem center hj)
    (fun h => hij (hc hi hj h))).mono (fun _ hz => ((hr i hi).2 hz).1)
      (fun _ hz => ((hr j hj).2 hz).1)

/-- Inclusion in an open ball bounds the radius of a concentric closed ball in a nontrivial
real normed space. -/
theorem radius_lt_of_closedBall_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {z : E} {r ε : ℝ} (hε : 0 ≤ ε)
    (h : closedBall z r ⊆ ball z ε) : r < ε := by
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := z)).mpr hε
  have hdist := mem_sphere.mp hw
  exact lt_of_not_ge fun hle => (mem_ball.mp (h (mem_closedBall.mpr (hdist.trans_le hle)))).ne hdist

end Cslib.ForMathlib.Metric
