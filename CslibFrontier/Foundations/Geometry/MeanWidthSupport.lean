/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.DiagonalRate

/-!
# Support functions and Gaussian mean width

The support of a nonempty finite set in direction `g` is the largest inner product
with `g` among its vertices. Pointwise domination of supports gives both containment
in a convex hull and an inequality of Gaussian mean widths.

## Main results

* `subset_convexHull_of_polytopeSupport_le` proves containment by strict separation.
* `meanWidth_le_of_polytopeSupport_le` integrates the pointwise inequality.
* `meanWidth_add` proves additivity on nonempty Minkowski sums.
* `meanWidth_image_neg` proves invariance under reflection.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Pointwise

namespace Cslib.DiagonalRate

variable {k : ℕ}

/-- A finite maximum of Gaussian linear observations is integrable. -/
theorem integrable_support {V : Finset (EuclideanSpace ℝ (Fin k))} (hn : V.Nonempty) :
    Integrable (fun g => V.sup' hn (fun v => ⟪v, g⟫)) (stdGaussian _) := by
  have h := sup'_induction hn (fun v g => ⟪v, g⟫)
    (p := fun f => Integrable f (stdGaussian _)) (fun _ hf _ hg => hf.sup hg)
    (fun v _ => IsGaussian.integrable_dual _ (innerSL ℝ v))
  convert! h using 1
  funext g
  rw [Finset.sup'_apply]

/-- The support function of the convex hull of a nonempty finite vertex set. -/
@[expose] noncomputable def polytopeSupport {A : Finset (EuclideanSpace ℝ (Fin k))}
    (hA : A.Nonempty) (g : EuclideanSpace ℝ (Fin k)) : ℝ := A.sup' hA (fun a => ⟪a, g⟫)

/-- Taking the support function turns a Minkowski sum into pointwise addition. -/
theorem polytopeSupport_add {A B : Finset (EuclideanSpace ℝ (Fin k))}
    (hA : A.Nonempty) (hB : B.Nonempty) (g : EuclideanSpace ℝ (Fin k)) :
    polytopeSupport (hA.add hB) g = polytopeSupport hA g + polytopeSupport hB g := by
  unfold polytopeSupport
  refine le_antisymm (sup'_le _ _ fun w hw => ?_) ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hw
    rw [inner_add_left]
    exact add_le_add (le_sup' (fun v => ⟪v, g⟫) ha) (le_sup' (fun v => ⟪v, g⟫) hb)
  · obtain ⟨a, ha, hav⟩ := exists_mem_eq_sup' hA (fun v => ⟪v, g⟫)
    obtain ⟨b, hb, hbv⟩ := exists_mem_eq_sup' hB (fun v => ⟪v, g⟫)
    rw [hav, hbv, ← inner_add_left]
    exact le_sup' (fun v => ⟪v, g⟫) (add_mem_add ha hb)

/-- Gaussian mean width is additive for Minkowski sums of nonempty finite vertex sets. -/
theorem meanWidth_add {A B : Finset (EuclideanSpace ℝ (Fin k))} (hA : A.Nonempty)
    (hB : B.Nonempty) : meanWidth (A + B) = meanWidth A + meanWidth B := by
  have h := polytopeSupport_add hA hB
  unfold polytopeSupport at h
  simp only [meanWidth, dite_eq_left (hA.add hB), dite_eq_left hA, dite_eq_left hB, h,
    integral_add (integrable_support hA) (integrable_support hB), mul_add]

/-- Reflection through the origin preserves Gaussian mean width. -/
theorem meanWidth_image_neg (V : Finset (EuclideanSpace ℝ (Fin k))) :
    meanWidth (V.image Neg.neg) = meanWidth V := by
  obtain rfl | hV := V.eq_empty_or_nonempty
  · simp
  let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin k))
  have hmap : (stdGaussian _).map e = stdGaussian _ := stdGaussian_map e
  let f (g : EuclideanSpace ℝ (Fin k)) := V.sup' hV (fun v => ⟪v, g⟫)
  have h := integral_map (μ := stdGaussian _) (φ := e) (f := f) e.continuous.aemeasurable
    (by rw [hmap]; exact (integrable_support hV).aestronglyMeasurable)
  rw [hmap] at h
  rw [meanWidth, dite_eq_left (hV.image _), meanWidth, dite_eq_left hV]
  congr 1
  convert! h.symm using 1
  congr 1
  funext g
  simp [f, e, sup'_image]

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Domination of support functions puts every vertex inside the larger convex hull. -/
theorem subset_convexHull_of_polytopeSupport_le {A B : Finset E} (hA : A.Nonempty)
    (hB : B.Nonempty) (h : ∀ g, polytopeSupport hA g ≤ polytopeSupport hB g) :
    (A : Set E) ⊆ convexHull ℝ (B : Set E) := by
  intro x hx
  by_contra hnot
  obtain ⟨f, t, ht, hx'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((finite_toSet B).isCompact_convexHull ℝ).isClosed hnot
  let g := (InnerProductSpace.toDual ℝ E).symm f
  have hg (v : E) : ⟪v, g⟫ = f v := (real_inner_comm ..).trans InnerProductSpace.toDual_symm_apply
  have hsmall : polytopeSupport hB g ≤ t := sup'_le _ _ fun v hv =>
    (hg v).le.trans (ht v (subset_convexHull ℝ _ hv)).le
  have hbig : f x ≤ polytopeSupport hA g := (hg x).symm.le.trans (le_sup' (fun v => ⟪v, g⟫) hx)
  exact hx'.not_ge (hbig.trans ((h g).trans hsmall))

/-- Gaussian mean width is monotone in the support function. -/
theorem meanWidth_le_of_polytopeSupport_le {A B : Finset E} (hA : A.Nonempty)
    (hB : B.Nonempty) (h : ∀ g, polytopeSupport hA g ≤ polytopeSupport hB g) :
    meanWidth A ≤ meanWidth B := by
  simp only [meanWidth, dite_eq_left hA, dite_eq_left hB]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_support hA) (integrable_support hB) h)
    (sqrt_nonneg _)

end Cslib.DiagonalRate
