/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Foundations.Geometry.MeanWidthSupport
import CslibFrontier.Foundations.Geometry.SegmentWidth

/-!
# Gaussian mean width in affine coordinates

Moving a finite configuration to its affine span or adding a point in its convex hull
does not change its Gaussian mean width. These two operations allow a lower-dimensional
Euclidean patch to be studied in coordinates centered at a relative interior point.

## Main results

* `meanWidth_image_affineIsometry` allows the target dimension to differ from the source.
* `meanWidth_insert_of_mem_convexHull` permits the choice of an extra center.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Euclidean patch
  rates][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Pointwise

namespace Cslib.DiagonalRate

variable {k m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- Ambient translations leave the mean width of a finite configuration unchanged. -/
private theorem meanWidth_image_add_const (A : Finset E) (p : E) :
    meanWidth (A.image (fun x => x + p)) = meanWidth A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have heq : A + {p} = A.image (· + p) := image₂_singleton_right
  rw [← heq, meanWidth_add hA (singleton_nonempty p), meanWidth_singleton, add_zero]

/-- An affine isometric embedding preserves mean width in its target ambient space. -/
theorem meanWidth_image_affineIsometry (f : E →ᵃⁱ[ℝ] F) (A : Finset E) :
    meanWidth (A.image f) = meanWidth A := by
  have hf (x : E) : f.linearIsometry x + f 0 = f x := by
    simpa using (f.map_vadd (0 : E) x).symm
  have heq : A.image f = (A.image f.linearIsometry).image (fun x => x + f 0) := by
    rw [image_image]
    exact image_congr fun x _ => (hf x).symm
  rw [heq, meanWidth_image_add_const, meanWidth_image_linearIsometry]

/-- Adding a point in the convex hull does not change Gaussian mean width. -/
theorem meanWidth_insert_of_mem_convexHull {A : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (A : Set E)) : meanWidth (insert x A) = meanWidth A := by
  have hA : A.Nonempty := by
    by_contra! he
    simp [he] at hx
  have heq (g : E) : polytopeSupport (insert_nonempty x A) g = polytopeSupport hA g := by
    have hc : Convex ℝ {v : E | ⟪v, g⟫ ≤ polytopeSupport hA g} := by
      simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm g] using
        convex_halfSpace_le (innerSL ℝ g).toLinearMap.isLinear (polytopeSupport hA g)
    have hs : ∀ v ∈ A, ⟪v, g⟫ ≤ polytopeSupport hA g := fun v hv =>
      le_sup' (fun z => ⟪z, g⟫) hv
    have hh : ⟪x, g⟫ ≤ polytopeSupport hA g := convexHull_min (fun v hv => hs v hv) hc hx
    simpa only [polytopeSupport, sup'_insert hA] using max_eq_right hh
  rw [meanWidth, dite_eq_left (insert_nonempty ..), meanWidth, dite_eq_left hA]
  exact congrArg (fun f => _ * ∫ x, f x ∂stdGaussian E) (funext heq)

end Cslib.DiagonalRate
