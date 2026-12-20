/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-!
# Gaussian mean width of a segment

For a finite set contained in a segment and containing its endpoints, the support
function is the maximum of two linear forms. Their Gaussian integral gives the
distance between the endpoints, also when the endpoints coincide.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Cslib.DiagonalRate

variable {k : ℕ}

private theorem integral_max_inner_zero (u : EuclideanSpace ℝ (Fin k)) :
    ∫ x, max ⟪u, x⟫ 0 ∂stdGaussian _ = ‖u‖ * (√(2 * π))⁻¹ := by
  have hlaw : (stdGaussian _).map (fun x => ⟪u, x⟫) = (gaussianReal 0 1).map (‖u‖ * ·) := by
    rw [stdGaussian_map_inner, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  change ∫ x, (fun s : ℝ => max s 0) (⟪u, x⟫) ∂stdGaussian _ = _
  rw [← integral_map (φ := fun x => ⟪u, x⟫) (f := fun s : ℝ => max s 0) (by fun_prop)
    (by fun_prop), hlaw, integral_map (by fun_prop) (by fun_prop)]
  have hm (x : ℝ) : max (‖u‖ * x) 0 = ‖u‖ * max x 0 := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
  simp_rw [hm]
  rw [integral_const_mul]
  have hh := integral_max_sub_gaussianReal 0
  simpa [gaussianPDFReal, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)] using congrArg (‖u‖ * ·) hh

/-- For a finite Euclidean configuration lying on the segment between two of its members,
the Gaussian mean width is the distance between those endpoints. -/
theorem meanWidth_eq_dist_of_subset_segment {V : Finset (EuclideanSpace ℝ (Fin k))}
    {a b : EuclideanSpace ℝ (Fin k)} (ha : a ∈ V) (hb : b ∈ V)
    (hs : (V : Set _) ⊆ segment ℝ a b) : meanWidth V = dist a b := by
  have hV : V.Nonempty := ⟨a, ha⟩
  have hsup (x : EuclideanSpace ℝ (Fin k)) :
      V.sup' hV (fun v => ⟪v, x⟫) = ⟪b, x⟫ + max ⟪a - b, x⟫ 0 := by
    rw [inner_sub_left, ← max_add_add_left (⟪b, x⟫)]
    simp only [add_sub_cancel, add_zero]
    refine le_antisymm (sup'_le _ _ fun v hv => ?_)
      (max_le (le_sup' (fun v => ⟪v, x⟫) ha) (le_sup' (fun v => ⟪v, x⟫) hb))
    have hc := convex_halfSpace_le (innerSL ℝ x).toLinearMap.isLinear (max ⟪a, x⟫ ⟪b, x⟫)
    rw [real_inner_comm x v]
    exact hc.segment_subset (by simp [real_inner_comm a x])
      (by simp [real_inner_comm b x]) (hs hv)
  rw [meanWidth, dite_eq_left hV]
  simp_rw [hsup]
  have hint (u : EuclideanSpace ℝ (Fin k)) :
      Integrable (fun x => ⟪u, x⟫) (stdGaussian _) := IsGaussian.integrable_dual _ (innerSL ℝ u)
  have hpos : Integrable (fun x => max ⟪a - b, x⟫ 0) (stdGaussian _) :=
    (hint (a - b)).sup (integrable_const (0 : ℝ))
  rw [integral_add (hint b) hpos,
    show ∫ x, ⟪b, x⟫ ∂stdGaussian _ = 0 from integral_strongDual_stdGaussian (innerSL ℝ b),
    zero_add, integral_max_inner_zero, dist_eq_norm]
  field_simp

/-- The Gaussian mean width of a pair of points is their distance. -/
theorem meanWidth_pair (a b : EuclideanSpace ℝ (Fin k)) : meanWidth {a, b} = dist a b := by
  apply meanWidth_eq_dist_of_subset_segment (mem_insert_self ..) (mem_insert_of_mem
    (mem_singleton_self b))
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  · exact left_mem_segment ..
  · exact (mem_singleton.mp h) ▸ right_mem_segment ..

/-- A singleton has zero Gaussian mean width. -/
theorem meanWidth_singleton (a : EuclideanSpace ℝ (Fin k)) : meanWidth {a} = 0 := by
  simpa using meanWidth_pair a a

end Cslib.DiagonalRate
