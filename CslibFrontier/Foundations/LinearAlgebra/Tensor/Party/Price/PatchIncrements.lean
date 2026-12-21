/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.PatchWidth
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConvexHull

/-!
# Comparing a radial expansion with tangent configurations

On an isometric convex patch, a finite set lying in the current convex hull can be adjoined
at zero cost. Submodularity therefore compares the price increment for each expanding vertex
with its increment on a smaller copy of the configuration attached at that vertex. The
comparison holds at a finite positive step before taking any tangent limits.

## Main results

* `delta_radial_sub_le_sum` bounds the price increase by a sum of local insertion costs.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma
  2.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.DiagonalRate

namespace Cslib.PartyTensor.SpectralSpace

variable {K Y : Type*} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The price increase of a finite family of new sites is at most the sum of the increases
measured on arbitrary nonempty local configurations inside the original hull. -/
private theorem delta_image_sub_le_sum_local (e : E → Y) {A : Finset E}
    (he : ∀ x ∈ convexHull ℝ (A : Set E), ∀ y ∈ convexHull ℝ (A : Set E),
      dist (e x) (e y) = dist x y) {ι : Type*} (F : Finset ι)
    (z : ι → E) (R : ι → Finset E) (hn : ∀ i ∈ F, (R i).Nonempty)
    (hs : ∀ i ∈ F, (R i : Set E) ⊆ convexHull ℝ (A : Set E)) :
    S.delta (F.image (e ∘ z)) - S.delta (A.image e) ≤
      ∑ i ∈ F, (S.delta ((insert (z i) (R i)).image e) - S.delta ((R i).image e)) := by
  classical
  -- Adjoin all the local configurations for free, then insert the new sites one by one.
  let B := (F.biUnion R ∪ A).image e
  have price : S.delta B = S.delta (A.image e) := by
    refine S.delta_image_union_eq_of_subset_hull e he _ ?_
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact hs i hi hx
  have hall (G : Finset ι) (hG : G ⊆ F) :
      S.delta (G.image (e ∘ z) ∪ B) - S.delta B ≤ ∑ i ∈ G,
        (S.delta ((insert (z i) (R i)).image e) - S.delta ((R i).image e)) := by
    induction G using Finset.induction_on with
    | empty => simp
    | insert i G hi ih =>
      have h := hG (mem_insert_self i G)
      have sub : (R i).image e ⊆ G.image (e ∘ z) ∪ B :=
        (image_subset_image ((subset_biUnion_of_mem R h).trans subset_union_left)).trans
          subset_union_right
      rw [image_insert, insert_union, sum_insert hi, image_insert,
        ← sub_add_sub_cancel _ (S.delta (G.image (e ∘ z) ∪ B)) (S.delta B)]
      exact add_le_add (S.delta_insert_le ((hn i h).image e) sub _)
        (ih ((subset_insert ..).trans hG))
  rw [← price]
  exact (sub_le_sub_right (S.delta_mono subset_union_left) _).trans (hall F Subset.rfl)

variable {k : ℕ}

local notation "H" => EuclideanSpace ℝ (Fin k)

/-- When the local displacements stay on the segments between scaled vertices,
the radial price increase is bounded by the sum of the local insertion costs.
The chart only needs to preserve distances on the original scaled hull. -/
theorem delta_radial_sub_le_sum (e : H → Y) (V : Finset H) {t h M : ℝ}
    (he : ∀ x ∈ convexHull ℝ (↑(V.image (t • ·)) : Set H),
      ∀ y ∈ convexHull ℝ (↑(V.image (t • ·)) : Set H), dist (e x) (e y) = dist x y)
    (hscale : h * M ∈ segment ℝ (0 : ℝ) t) :
    S.delta (V.image (fun v => e ((t + h) • v))) - S.delta (V.image (fun v => e (t • v))) ≤
      ∑ v ∈ V, (S.delta ((insert v (vertexDirections V v M)).image
        (fun d => e (t • v + h • d))) - S.delta ((vertexDirections V v M).image
          (fun d => e (t • v + h • d)))) := by
  let A := V.image (fun v => t • v)
  let R (v : H) :=
    (vertexDirections V v M).image (fun d => t • v + h • d)
  have hs (v) (hv : v ∈ V) : (R v : Set H) ⊆ convexHull ℝ ↑A := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    obtain ⟨a, b, ha, hb, hab, hmul⟩ := hscale
    simp only [smul_eq_mul, mul_zero, zero_add] at hmul
    have hc := convex_convexHull ℝ (A : Set H)
    have hmem := hc (subset_convexHull ℝ _ (mem_image_of_mem (t • ·) hv))
      (subset_convexHull ℝ _ (mem_image_of_mem (t • ·) hw)) ha hb hab
    rw [smul_smul, ← hmul, mul_smul, smul_sub, smul_sub]
    convert hmem using 1
    rw [eq_sub_of_add_eq hab, sub_smul, one_smul]
    abel
  have hmain := S.delta_image_sub_le_sum_local e (A := A) he V
    (fun v => (t + h) • v) R (fun v hv => ((show V.Nonempty from ⟨v, hv⟩).image _).image _) hs
  simpa only [A, R, image_insert, image_image, Function.comp_def, add_smul] using hmain

end Cslib.PartyTensor.SpectralSpace
