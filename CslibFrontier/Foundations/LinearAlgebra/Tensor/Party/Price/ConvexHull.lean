/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.DiagonalCopying
public import Mathlib.Analysis.Normed.Affine.Convex
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle

/-!
# Inserting points in the convex hull preserves diagonal prices

For a point between two sites, the perimeter bound makes its insertion into that pair
free. Diminishing increments transfer this equality to every larger finite set.
On an isometric patch, the points that can be added at no cost form a convex set.

## Main results

* `delta_insert_eq_of_between` handles a point on a metric segment.
* `delta_insert_eq_of_mem_convexHull` handles any point in the convex hull of the sites.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset

variable {K Y : Type*} [Field K] [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y)

/-- Adding a point on a metric segment between two members of a finite set leaves its
diagonal price unchanged. -/
theorem delta_insert_eq_of_between [Infinite K] {V : Finset Y} {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (c : Y) (hc : dist a c + dist c b = dist a b) : S.delta (insert c V) = S.delta V := by
  have hpair : ({a, b} : Finset Y) ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
  have hinc := S.delta_insert_le (R := {a, b}) (insert_nonempty ..) hpair c
  rw [S.delta_pair] at hinc
  have ht := S.two_mul_delta_le_perimeter ![c, a, b]
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide] at ht
  simp only [image_insert, Matrix.cons_val_zero, Matrix.cons_val_one, image_singleton,
    Matrix.cons_val, dist_comm c a] at ht
  exact le_antisymm (by linarith) (S.delta_mono (subset_insert ..))

/-- Convex-hull invariance of the diagonal rate on every isometric convex patch. -/
theorem delta_insert_eq_of_mem_convexHull [Infinite K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) {V : Finset E}
    (hVC : ↑V ⊆ C) {x : E} (hx : x ∈ convexHull ℝ (V : Set E)) :
    S.delta (insert (e x) (V.image e)) = S.delta (V.image e) := by
  classical
  let W := V.image e
  have hV : V.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)
  have hW : W.Nonempty := hV.image _
  let Z := {y ∈ C | S.delta (insert (e y) W) = S.delta W}
  suffices hs : convexHull ℝ (V : Set E) ⊆ Z from (hs hx).2
  refine convexHull_min (t := Z)
    (fun y hy => ⟨hVC hy, insert_eq_of_mem (mem_image_of_mem e hy) ▸ rfl⟩) ?_
  apply convex_iff_segment_subset.mpr
  intro a ha b hb c hc
  have hcC := hC.segment_subset ha.1 hb.1 hc
  refine ⟨hcC, le_antisymm ?_ (S.delta_mono (subset_insert ..))⟩
  let F := insert (e a) (insert (e b) W)
  have hF : S.delta F ≤ S.delta W := by
    have hinc := S.delta_insert_le hW (subset_insert (e b) W) (e a)
    rw [ha.2, hb.2] at hinc
    exact sub_nonpos.mp (hinc.trans (sub_self _).le)
  have hmetric : dist (e a) (e c) + dist (e c) (e b) = dist (e a) (e b) := by
    rw [he a ha.1 c hcC, he c hcC b hb.1, he a ha.1 b hb.1]
    exact dist_add_dist_of_mem_segment hc
  have hfree := S.delta_insert_eq_of_between (V := F) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_self ..)) (e c) hmetric
  have hWF : W ⊆ F := (subset_insert (e b) W).trans (subset_insert ..)
  exact (S.delta_mono (insert_subset_insert _ hWF)).trans (hfree.le.trans hF)

end Cslib.PartyTensor.SpectralSpace
