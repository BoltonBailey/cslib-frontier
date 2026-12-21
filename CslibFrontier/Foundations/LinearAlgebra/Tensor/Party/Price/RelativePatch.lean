/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TangentFlat
import CslibFrontier.Foundations.Geometry.MeanWidthIsometry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConvexHull
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PatchTransfer
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Spectral diagonal prices on relative Euclidean patches

Take coordinates in the affine span of the convex hull of the configuration. The
tangent calculation then applies at a relative interior point, even if the original
chart has empty interior in the ambient space.

## Main results

* `delta_eq_meanWidth_of_affineConvexPrice` identifies the diagonal price in a chart
  with jointly convex prices on straight segments.
* `diagonalAxioms_of_geodesicConvexPrice` supplies the diagonal-rate axioms from
  joint convexity on a site cone with CAT(0) interpolation.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Euclidean patch
  rates][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset
open scoped Topology

namespace Cslib.PartyTensor.SpectralSpace

open Cslib.DiagonalRate

variable {K Y : Type*} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {k : ℕ}

omit [Infinite K] in
/-- Joint convexity of the prices pulls back through affine changes of coordinates. -/
private theorem HasAffineConvexPriceOn.comp_affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : SpectralSpace K Y} {C : Set E} {e : E → Y}
    (hc : S.HasAffineConvexPriceOn e C) (f : F →ᵃ[ℝ] E) :
    S.HasAffineConvexPriceOn (e ∘ f) (f ⁻¹' C) := by
  intro I _ _ z w hz hw T y hy r hr
  have hh (i : I) := f.apply_lineMap (z i) (w i) r
  simpa only [Function.comp_def, ← AffineMap.lineMap_apply_module, hh] using
    hc (f ∘ z) (f ∘ w) hz hw T y hy r hr

local notation "E" => EuclideanSpace ℝ (Fin k)

private theorem delta_eq_meanWidth_of_centered_interior {C : Set E} (hC : Convex ℝ C)
    (e : E → Y) (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (hc : S.HasAffineConvexPriceOn e C) (hO : (0 : E) ∈ interior C)
    {V : Finset E} (h0 : 0 ∈ V) (hVC : (V : Set E) ⊆ C) :
    S.delta (V.image e) = meanWidth V := by
  have hV : V.Nonempty := ⟨0, h0⟩
  have : Nonempty V := hV.to_subtype
  have hray (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : V) : t • v.val ∈ C := by
    simpa using hC (interior_subset hO) (hVC v.property) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  apply S.delta_eq_meanWidth_of_patch_tangents hC e he h0 hVC
  · refine ⟨convex_Icc .., ?_⟩
    intro a ha b hb x y hx hy hxy
    let z (t : ℝ) : V → E := (fun v : E => t • v) ∘ Subtype.val
    have H := hc (z a) (z b) (hray a ha) (hray b hb) (unit K V 2) (fun _ => (0 : Fin 2))
      (by simp [unit_entry]) y ⟨hy, by linarith⟩
    have hh : (fun i => e ((1 - y) • z a i + y • z b i)) = e ∘ z (x * a + y * b) := by
      funext i
      simp only [Function.comp_def, z, show 1 - y = x by linarith, add_smul, smul_smul]
    rw [hh, show 1 - y = x by linarith] at H
    simp only [S.price_unit_two, z, ← Function.comp_assoc, univ_eq_attach, ← image_image,
      attach_image_val] at H
    rw [← mul_assoc, ← mul_assoc, ← add_mul] at H
    simpa only [image_image, Function.comp_def, smul_eq_mul] using
      (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp H
  · intro t ht v hv D _ _
    have hi : t • v ∈ interior C := by
      simpa using hC.combo_interior_closure_mem_interior hO (subset_closure (hVC hv))
        (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let f := (AffineEquiv.constVAdd ℝ E (t • v)).toAffineMap
    apply S.tendsto_delta_div_eq_meanWidth_of_interior (C := f ⁻¹' C) (e := e ∘ f)
    · exact (show Continuous (fun x : E => t • v + x) by fun_prop).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hi)
    · intro x hx y hy
      rw [Function.comp_apply, Function.comp_apply, he _ hx _ hy]
      exact dist_add_left _ _ _
    · exact HasAffineConvexPriceOn.comp_affine hc f

/-- Every finite configuration in an isometric convex Euclidean chart has
diagonal price equal to Gaussian mean width when the native tensor prices are jointly convex
on straight segments. The chart and the configuration may have any affine dimension. -/
theorem delta_eq_meanWidth_of_affineConvexPrice {C : Set E} (hC : Convex ℝ C)
    (e : E → Y) (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (hc : S.HasAffineConvexPriceOn e C) {V : Finset E} (hVC : (V : Set E) ⊆ C) :
    S.delta (V.image e) = meanWidth V := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [S.delta_empty, meanWidth]
  let H := convexHull ℝ (V : Set E)
  let P := affineSpan ℝ H
  have hH : Convex ℝ H := convex_convexHull ..
  have hVH : (V : Set E) ⊆ H := subset_convexHull ..
  have hHC : H ⊆ C := convexHull_min hVC hC
  obtain ⟨_, o, ho, rfl⟩ := (intrinsicInterior_nonempty hH).mpr (hV.to_set.mono hVH)
  let : Nonempty P := ⟨o⟩
  let d := Module.finrank ℝ P.direction
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] P :=
    (stdOrthonormalBasis ℝ P.direction).repr.symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ o)
  let f := P.subtypeₐᵢ.comp g.toAffineIsometry
  have hg0 : g 0 = o := by simp [g]
  have hf (x) : f x = (g x : E) := rfl
  have hO : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (f ⁻¹' H) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact g.continuous.continuousAt.preimage_mem_nhds (hg0 ▸ mem_interior_iff_mem_nhds.mp ho)
  let w (v : V) := g.symm ⟨v, subset_affineSpan ℝ H (hVH v.property)⟩
  let W := univ.image w
  have hWV : W.image f = V := by
    ext v
    simp only [W, image_image, mem_image, mem_univ, true_and, Function.comp_apply, hf, w,
      AffineIsometryEquiv.apply_symm_apply]
    simp
  have hWH : (W : Set _) ⊆ f ⁻¹' H := by
    intro v hv
    exact hVH (hWV ▸ mem_image_of_mem f hv)
  have h0W : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (W : Set _) := by
    have hmap : f '' convexHull ℝ (W : Set _) = H := by
      rw [show (⇑f) = f.toAffineMap from rfl, f.toAffineMap.image_convexHull]
      exact congrArg (convexHull ℝ) (by simpa using congrArg (fun U : Finset E => (U : Set E)) hWV)
    obtain ⟨v, hv, hv0⟩ := hmap.symm ▸ (show f 0 ∈ H from (interior_subset hO : 0 ∈ f ⁻¹' H))
    exact f.injective hv0 ▸ hv
  have hfC : ∀ x ∈ f ⁻¹' H, ∀ y ∈ f ⁻¹' H, dist ((e ∘ f) x) ((e ∘ f) y) = dist x y := by
    intro x hx y hy
    exact (he _ (hHC hx) _ (hHC hy)).trans (f.isometry.dist_eq x y)
  have hpre : Convex ℝ (f ⁻¹' H) := hH.affine_preimage f.toAffineMap
  have hc' : S.HasAffineConvexPriceOn (e ∘ f) (f ⁻¹' H) := by
    intro I _ _ z u hz hu
    exact HasAffineConvexPriceOn.comp_affine hc f.toAffineMap z u
      (fun i => hHC (hz i)) (fun i => hHC (hu i))
  have h := S.delta_eq_meanWidth_of_centered_interior hpre (e ∘ f) hfC hc' hO
    (V := insert 0 W) (mem_insert_self ..) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact interior_subset hO
      · exact hWH hv)
  rw [image_insert, S.delta_insert_eq_of_mem_convexHull hpre (e ∘ f) hfC hWH h0W,
    meanWidth_insert_of_mem_convexHull h0W, ← meanWidth_image_affineIsometry f W,
    ← image_image, hWV] at h
  exact h

/-- A native spectral space with jointly convex prices along CAT(0) geodesics satisfies
all diagonal-rate axioms, including the unrestricted Euclidean patch law. -/
theorem diagonalAxioms_of_geodesicConvexPrice {X : Type*} [MetricSpace X] [DecidableEq X]
    (Q : SpectralSpace K X) (P : SubspaceExpr.SiteCone X) (hc : Q.HasConvexPrice P)
    (hgeo : ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y t (P.geo x y t)) :
    Cslib.DiagonalRate.Axioms Q.delta := by
  apply Q.diagonalAxioms_of_patch
  intro n C hC e he V _ hVC
  apply Q.delta_eq_meanWidth_of_affineConvexPrice hC e he _ hVC
  apply Q.hasAffineConvexPriceOn_of_geo P hc
  intro x hx y hy r hr
  have hm := hC hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  apply (hgeo _ _ r hr).eq_of_dist
  · rw [he _ hx _ hm, he _ hx _ hy, ← AffineMap.lineMap_apply_module, dist_left_lineMap,
      Real.norm_eq_abs, abs_of_nonneg hr.1]
  · rw [he _ hm _ hy, he _ hx _ hy, ← AffineMap.lineMap_apply_module, dist_lineMap_right,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]

end Cslib.PartyTensor.SpectralSpace
