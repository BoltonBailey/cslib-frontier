/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.DiagonalRate
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CslibFrontier.Foundations.Analysis.Convex.TriangleSupportDensity
import CslibFrontier.Foundations.Geometry.MeanWidthSupport
import CslibFrontier.Foundations.Geometry.SegmentWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConvexHull
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TriangleWidth

/-!
# Uniform support estimates for spectral diagonals

The support function compares finite convex hulls by separation. A cube built from the
coordinate segments converts a uniform error on the sphere into a bound for the diagonal
price and the Gaussian mean width, independent of the number of vertices.

Approximating a support function by a signed sum of triangle supports makes this
error arbitrarily small. Positive and negative coefficients give two ordinary
Minkowski sums, whose exact price increments are already known.

## Main results

* `delta_eq_meanWidth_of_subadditive` identifies a subadditive diagonal price
  on an isometric Euclidean flat with Gaussian mean width.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset Real
open scoped RealInnerProductSpace Pointwise

namespace Cslib.DiagonalRate

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

private theorem polytopeSupport_sum_triangles {ι : Type*} (F : Finset ι) (a b c : ι → E) (g : E) :
    polytopeSupport (triangleSum_nonempty F a b c) g =
      ∑ i ∈ F, max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [polytopeSupport, ← singleton_zero]
  | insert i F hi ih =>
    simp only [sum_insert hi]
    rw [polytopeSupport_add (insert_nonempty ..) (triangleSum_nonempty F a b c), ih]
    simp [polytopeSupport, sup'_insert]

private theorem meanWidth_sum_triangles {ι : Type*} (F : Finset ι) (a b c : ι → E) :
    meanWidth (∑ i ∈ F, {a i, b i, c i}) =
      ∑ i ∈ F, (dist (a i) (b i) + dist (b i) (c i) + dist (c i) (a i)) / 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← singleton_zero, meanWidth_singleton]
  | insert i F hi ih =>
    rw [sum_insert hi, sum_insert hi, meanWidth_add (insert_nonempty ..)
      (triangleSum_nonempty F a b c), meanWidth_triple, ih]

private theorem polytopeSupport_smul {A : Finset E} (hA : A.Nonempty) (g : E) {r : ℝ}
    (hr : 0 ≤ r) : polytopeSupport hA (r • g) = r * polytopeSupport hA g := by
  simp only [polytopeSupport, real_inner_smul_right, mul₀_sup' hr]

private theorem polytopeSupport_le_of_unit {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (h : ∀ g : E, ‖g‖ = 1 → polytopeSupport hA g ≤ polytopeSupport hB g + ε)
    (g : E) : polytopeSupport hA g ≤ polytopeSupport hB g + ε * ‖g‖ := by
  by_cases hz : g = 0
  · simp [hz, polytopeSupport]
  let u := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hz
  have hg : ‖g‖ • u = g := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) g
  have hh := mul_le_mul_of_nonneg_left (h u hu) (norm_nonneg g)
  rwa [mul_add, ← polytopeSupport_smul hA u (norm_nonneg g),
    ← polytopeSupport_smul hB u (norm_nonneg g), hg, mul_comm ‖g‖] at hh

end Cslib.DiagonalRate

namespace Cslib.PartyTensor.SpectralSpace

open Cslib.DiagonalRate

variable {K Y : Type*} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Uniform support error on the unit sphere bounds both diagonal-price and Gaussian-width
errors by the width of a coordinate cube of radius `ε`. The factor depends only on dimension. -/
private theorem abs_sub_le_of_uniform_polytopeSupport (e : E → Y) (he : Isometry e)
    (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty →
      S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))
    {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g : E, ‖g‖ = 1 → |polytopeSupport hA g - polytopeSupport hB g| ≤ ε) :
    |S.delta (A.image e) - S.delta (B.image e)| ≤ 2 * k * ε ∧
      |meanWidth A - meanWidth B| ≤ 2 * k * ε := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let w (i : Fin k) := ε • b i
  let Q := ∑ i, ({-(w i), w i, w i} : Finset E)
  have hQ : Q.Nonempty := triangleSum_nonempty univ (fun i => -w i) w w
  have hs (g : E) : ε * ‖g‖ ≤ polytopeSupport hQ g := by
    have hnorm := norm_sum_le (univ : Finset (Fin k)) (fun i => ⟪b i, g⟫ • b i)
    rw [b.sum_repr'] at hnorm
    simp only [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs] at hnorm
    have hh := mul_le_mul_of_nonneg_left hnorm hε
    rw [mul_sum] at hh
    refine hh.trans_eq ?_
    rw [polytopeSupport_sum_triangles]
    apply sum_congr rfl
    intro i _
    simp only [w, inner_neg_left, real_inner_smul_left, max_self]
    rw [max_comm, ← abs_eq_max_neg, abs_mul, abs_of_nonneg hε]
  have hw : meanWidth Q = 2 * k * ε := by
    rw [meanWidth_sum_triangles]
    have hd (i : Fin k) : dist (-w i) (w i) = 2 * ε := by
      rw [dist_eq_norm, show -w i - w i = -(w i + w i) by abel, norm_neg, ← two_smul ℝ,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp [w, norm_smul, b.norm_eq_one, abs_of_nonneg hε]
    simp only [dist_self, dist_comm (w _) (-w _), hd, add_zero]
    simp
    ring
  have hpad {U V : Finset E} (hU : U.Nonempty) (hV : V.Nonempty)
      (hv : ∀ g : E, ‖g‖ = 1 → polytopeSupport hU g ≤ polytopeSupport hV g + ε) :
      S.delta (U.image e) ≤ S.delta (V.image e) + 2 * k * ε ∧
        meanWidth U ≤ meanWidth V + 2 * k * ε := by
    have hcomp (g : E) : polytopeSupport hU g ≤ polytopeSupport (hV.add hQ) g := by
      rw [polytopeSupport_add hV hQ]
      exact (polytopeSupport_le_of_unit hU hV hv g).trans (add_le_add_right (hs g) _)
    have hp := S.delta_image_le_of_subset_convexHull e (fun _ _ _ _ => he.dist_eq _ _)
      (subset_convexHull_of_polytopeSupport_le hU (hV.add hQ) hcomp)
    have hm := meanWidth_le_of_polytopeSupport_le hU (hV.add hQ) hcomp
    rw [S.delta_image_add_sum_triangles e he hadd univ (fun i => -w i) w w hV, hw] at hp
    rw [meanWidth_add hV hQ, hw] at hm
    exact ⟨hp, hm⟩
  have hab := hpad hA hB fun g hg => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h g hg)).1
  have hba := hpad hB hA fun g hg => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h g hg)).2
  simp only [abs_sub_le_iff, sub_le_iff_le_add']
  exact ⟨⟨hab.1, hba.1⟩, hab.2, hba.2⟩

open Filter Topology in
/-- A spectral diagonal price that is subadditive for Minkowski sums on an
isometrically embedded Euclidean space agrees there with Gaussian mean width. -/
theorem delta_eq_meanWidth_of_subadditive (e : E → Y) (he : Isometry e)
    (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty →
      S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))
    (V : Finset E) : S.delta (V.image e) = meanWidth V := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [S.delta_empty, meanWidth]
  let f : C(Metric.sphere (0 : E) 1, ℝ) := ⟨fun u => polytopeSupport hV u, by
    apply Continuous.finset_sup'_apply hV
    intro i _
    fun_prop⟩
  have hbound (ε : ℝ) (hε : 0 < ε) : |S.delta (V.image e) - meanWidth V| ≤ 4 * k * ε := by
    obtain ⟨n, t, a, b, c, h⟩ := TriangleSupport.exists_sum_triangles_approx f hε
    let pos (i : Fin n) := max (t i) 0
    let neg (i : Fin n) := max (-t i) 0
    let P (s : Fin n → ℝ) := ∑ i, ({s i • a i, s i • b i, s i • c i} : Finset E)
    have hn (s) : (P s).Nonempty := triangleSum_nonempty univ _ _ _
    have hs (s : Fin n → ℝ) (hpos : ∀ i, 0 ≤ s i) (g : E) :
        polytopeSupport (hn s) g = ∑ i, s i * max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫) := by
      rw [polytopeSupport_sum_triangles]
      simp only [real_inner_smul_left, mul_max_of_nonneg _ _ (hpos _)]
    have hdiff (g : E) : polytopeSupport (hn pos) g - polytopeSupport (hn neg) g =
        ∑ i, t i * max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫) := by
      rw [hs pos (fun _ => le_max_right ..), hs neg (fun _ => le_max_right ..), ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [pos, neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    have hclose (g : E) (hg : ‖g‖ = 1) :
        |polytopeSupport (hV.add (hn neg)) g - polytopeSupport (hn pos) g| ≤ ε := by
      have hh : |polytopeSupport hV g -
          ∑ i, t i * max ⟪a i, g⟫ (max ⟪b i, g⟫ ⟪c i, g⟫)| ≤ ε :=
        (h ⟨g, mem_sphere_zero_iff_norm.mpr hg⟩).le
      rw [← hdiff g] at hh
      rwa [polytopeSupport_add hV (hn neg), add_sub_assoc, ← neg_sub, ← sub_eq_add_neg]
    obtain ⟨hp, hw⟩ := S.abs_sub_le_of_uniform_polytopeSupport e he hadd
      (hV.add (hn neg)) (hn pos) hε.le hclose
    have hpadd (s) {U : Finset E} (hU : U.Nonempty) : S.delta ((U + P s).image e) =
        S.delta (U.image e) + meanWidth (P s) :=
      S.delta_image_add_sum_triangles e he hadd univ _ _ _ hU
    have hpp := hpadd pos (singleton_nonempty (0 : E))
    rw [singleton_zero, zero_add, show (0 : Finset E).image e = {e 0} from image_singleton ..,
      S.delta_singleton, zero_add] at hpp
    rw [hpadd neg hV, hpp] at hp
    rw [meanWidth_add hV (hn neg), abs_sub_comm] at hw
    have bound := (abs_sub_le _ _ _).trans (add_le_add hp hw)
    rw [add_sub_add_right_eq_sub] at bound
    exact bound.trans_eq (by ring)
  have lim : Tendsto (fun ε : ℝ => 4 * k * ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul (4 * (k : ℝ))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto lim
    (eventually_mem_nhdsWithin.mono hbound)))

end Cslib.PartyTensor.SpectralSpace
