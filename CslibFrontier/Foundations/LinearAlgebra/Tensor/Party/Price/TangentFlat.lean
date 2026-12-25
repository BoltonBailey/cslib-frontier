/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.DiagonalRate
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.AffineSiteCone
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConeHomogenization
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Minkowski
import CslibFrontier.Foundations.Geometry.PolytopeApproximation
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConvexHull
import Mathlib.Analysis.Convex.Deriv

/-!
# Spectral tangent flats inside Euclidean patches

Around an interior chart point, convexity gives ordinary limits of the rescaled prices
of all nonzero tensors. A simultaneous spectral blowup represents these prices on the whole
translation space. Its dilation and affine interpolation laws follow by change of scale
and by taking limits. The homogeneous flat law then identifies each tangent diagonal limit.

## Main definitions

* `Cslib.PartyTensor.SpectralSpace.HasAffineConvexPriceOn` expresses price convexity along a chart.

## Main results

* `Cslib.PartyTensor.SpectralSpace.hasAffineConvexPriceOn_of_geo`
  restricts geodesic price convexity to a chart.
* `Cslib.PartyTensor.SpectralSpace.tendsto_delta_div_eq_meanWidth_of_interior`
  computes the rescaled diagonal limit.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Homogeneous flat
  prices][OpenAI2026EuclideanSpectrum]
-/

public section

open Filter Finset Cslib.DiagonalRate
open scoped Topology Pointwise

namespace Cslib.PartyTensor.SpectralSpace

variable {K Y : Type*} [Field K] [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spectral diagonal price that is subadditive for Minkowski sums on an
isometrically embedded Euclidean space agrees there with Gaussian mean width. -/
theorem delta_eq_meanWidth_of_subadditive [Infinite K] {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) → Y) (he : Isometry e)
    (hadd : ∀ {A B : Finset (EuclideanSpace ℝ (Fin k))}, A.Nonempty → B.Nonempty →
      S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))
    (V : Finset (EuclideanSpace ℝ (Fin k))) : S.delta (V.image e) = meanWidth V := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [S.delta_empty, meanWidth]
  apply eq_meanWidth_of_add_triangle (fun U => S.delta (U.image e)) _ _ _ hV
  · intro U W _ h
    exact S.delta_image_le_of_subset_convexHull e (fun _ _ _ _ => he.dist_eq _ _) h
  · exact fun h => S.delta_image_add_triple e hadd he h
  · simp [S.delta_singleton]

/-- Joint convexity of tensor prices when the leg positions vary on straight segments in
a Euclidean chart. -/
@[expose] def HasAffineConvexPriceOn (e : E → Y) (C : Set E) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (z w : I → E), (∀ i, z i ∈ C) → (∀ i, w i ∈ C) →
    ∀ (T : PartyTensor K I) (y : ∀ i, T.Index i), T.entry y ≠ 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      S.toPricedSpace.price (fun i => e ((1 - r) • z i + r • w i)) T ≤
        (1 - r) * S.toPricedSpace.price (e ∘ z) T + r * S.toPricedSpace.price (e ∘ w) T

/-- Joint convexity on a site cone restricts to any chart taking affine interpolation
to the cone's geodesic interpolation. -/
theorem hasAffineConvexPriceOn_of_geo (P : SubspaceExpr.SiteCone Y) (hp : S.HasConvexPrice P)
    {C : Set E} (e : E → Y) (he : ∀ x ∈ C, ∀ y ∈ C, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      e ((1 - r) • x + r • y) = P.geo (e x) (e y) r) : S.HasAffineConvexPriceOn e C := by
  intro I _ _ z w hz hw T y hy r hr
  simpa only [fun i => he _ (hz i) _ (hw i) r hr, Function.comp_def] using
    hp (e ∘ z) (e ∘ w) T y hy r hr.1 hr.2

private theorem eventually_sites_mem {C : Set E} (hC : C ∈ 𝓝 (0 : E)) {I : Type} [Finite I]
    (z : I → E) : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, h • z i ∈ C := by
  apply eventually_all.mpr
  intro i
  exact (show Tendsto (fun h : ℝ => h • z i) (𝓝 0) (𝓝 0) by
    simpa using (show Continuous (fun h : ℝ => h • z i) by fun_prop).tendsto (0 : ℝ)).eventually hC

/-- Ordinary right limits of every rescaled nonzero tensor price exist at an interior
chart origin with jointly convex prices. -/
private theorem exists_tendsto_rescaled_price {C : Set E} (hC : C ∈ 𝓝 (0 : E)) (e : E → Y)
    (hc : S.HasAffineConvexPriceOn e C) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → E) (T : PartyTensor K I) (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
    ∃ d : ℝ, Tendsto (fun h : ℝ => S.toPricedSpace.price (fun i => e (h • z i)) T / h)
      (𝓝[>] 0) (𝓝 d) := by
  obtain ⟨b, hb, hmem⟩ := Metric.mem_nhds_iff.mp (eventually_sites_mem hC z)
  let p (h : ℝ) := S.toPricedSpace.price (fun i => e (h • z i)) T
  have hf : p 0 = 0 := by
    simpa [p] using S.toPricedSpace.price_const (I := I) (e 0) hy
  have hconv : ConvexOn ℝ (Metric.ball (0 : ℝ) b) p := by
    refine ⟨convex_ball .., ?_⟩
    intro a ha b' hb' r s hr hs hrs
    have h := hc _ _ (hmem ha) (hmem hb') T y hy s ⟨hs, by linarith⟩
    simpa [p, Function.comp_def, show 1 - s = r by linarith, add_smul, smul_smul,
      smul_eq_mul] using h
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simpa only [Metric.isOpen_ball.interior_eq] using Metric.mem_ball_self hb)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have heq : slope p 0 = fun h => p h / h := by
    funext h
    rw [slope_def_field, hf, sub_zero, sub_zero]
  refine ⟨derivWithin p (Set.Ioi 0) 0, ?_⟩
  simpa only [heq, Set.mem_Ioi, lt_self_iff_false, not_false_eq_true,
    Set.sdiff_singleton_eq_self] using hd

/-- Blow up an interior chart point. The resulting spectral space on all directions has
homogeneous and jointly convex prices and realizes ordinary right limits of the rates. -/
private theorem exists_tangent_flat [DecidableEq E] {C : Set E} (hC : C ∈ 𝓝 (0 : E)) (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) (hc : S.HasAffineConvexPriceOn e C) :
    ∃ Q : SpectralSpace K E, Q.HasHomogeneousPrice (SubspaceExpr.SiteCone.affine E) ∧
      Q.HasConvexPrice (SubspaceExpr.SiteCone.affine E) ∧ ∀ A : Finset E,
        Tendsto (fun h : ℝ => S.delta (A.image fun x => e (h • x)) / h)
          (𝓝[>] 0) (𝓝 (Q.delta A)) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hm (x y : E) : Tendsto (fun h : ℝ => h⁻¹ * dist (e (h • x)) (e (h • y)))
      (𝓝[>] 0) (𝓝 (dist x y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos, (eventually_sites_mem hC (fun _ : Unit => x)).filter_mono
      nhdsWithin_le_nhds, (eventually_sites_mem hC (fun _ : Unit => y)).filter_mono
      nhdsWithin_le_nhds] with h hh hx hy
    rw [he _ (hx ()) _ (hy ()), dist_smul₀, Real.norm_eq_abs, abs_of_pos hh,
      inv_mul_cancel_left₀ hh.ne']
  obtain ⟨Q, hdiag, hp⟩ := S.exists_of_tendsto_prices (fun h x => e (h • x))
    (fun z T y hy => S.exists_tendsto_rescaled_price hC e hc z T y hy) hm
  refine ⟨Q, ?_, ?_, hdiag⟩
  · exact Q.hasHomogeneousPrice_of_tendsto (SubspaceExpr.SiteCone.affine E) S e hp
  · intro I _ _ z w T y hy r hr hr'
    apply le_of_tendsto_of_tendsto (hp (fun i => (1 - r) • z i + r • w i) T y hy)
      ((tendsto_const_nhds.mul (hp z T y hy)).add (tendsto_const_nhds.mul (hp w T y hy)))
    filter_upwards [hpos, (eventually_sites_mem hC z).filter_mono nhdsWithin_le_nhds,
      (eventually_sites_mem hC w).filter_mono nhdsWithin_le_nhds] with h hh hz hw
    have hb := div_le_div_of_nonneg_right (hc _ _ hz hw T y hy r ⟨hr, hr'⟩) hh.le
    simpa only [smul_add, smul_comm h (1 - r), smul_comm h r, Function.comp_def, add_div,
      mul_div_assoc] using hb

/-- At an interior point of an isometric Euclidean chart with jointly convex prices, every
finite set of directions has Gaussian mean width as its tangent rate. -/
theorem tendsto_delta_div_eq_meanWidth_of_interior [Infinite K] {k : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin k))} (hC : C ∈ 𝓝 0) (e : EuclideanSpace ℝ (Fin k) → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) (hc : S.HasAffineConvexPriceOn e C)
    (A : Finset (EuclideanSpace ℝ (Fin k))) :
    Tendsto (fun h : ℝ => S.delta (A.image fun x => e (h • x)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth A)) := by
  classical
  obtain ⟨Q, hhom, hconv, hlim⟩ := S.exists_tangent_flat hC e he hc
  have hw := Q.delta_eq_meanWidth_of_subadditive id isometry_id
    (fun {U V} _ _ => Q.delta_image_add_le id _ hhom hconv (fun _ => rfl) (fun x y => by
      change (1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y)
      module) U V) A
  exact (show Q.delta A = meanWidth A by simpa using hw) ▸ hlim A

end Cslib.PartyTensor.SpectralSpace
