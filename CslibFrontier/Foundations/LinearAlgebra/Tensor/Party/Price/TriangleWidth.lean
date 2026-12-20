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
import CslibFrontier.Foundations.Geometry.MeanWidthSupport
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Minkowski
import CslibFrontier.Foundations.Geometry.SegmentWidth

/-!
# Gaussian mean width and diagonal prices for sums of triangles

The sum of a triangle and its reflection is a sum of three edge segments.
By additivity and reflection invariance its Gaussian mean width is half its perimeter.
On a Euclidean flat with subadditive diagonal price, adjoining a finite Minkowski sum
of triangles to a nonempty configuration increases the price by that sum's mean width.

## Main results

* `Cslib.DiagonalRate.meanWidth_triple` computes the width even for repeated vertices.
* `Cslib.PartyTensor.SpectralSpace.delta_image_add_sum_triangles` computes the price increment.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset
open scoped Pointwise

namespace Cslib.DiagonalRate
variable {k : ℕ}
/-- The Gaussian mean width of a triangle, including a degenerate triangle, is half its
perimeter. -/
theorem meanWidth_triple (a b c : EuclideanSpace ℝ (Fin k)) :
    meanWidth {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  let T : Finset (EuclideanSpace ℝ (Fin k)) := {a, b, c}
  have hT : T.Nonempty := insert_nonempty ..
  have hR : (T.image Neg.neg) = {-a, -b, -c} := by simp [T]
  have h := meanWidth_add hT (hT.image Neg.neg)
  rw [meanWidth_image_neg T, hR, show T + {-a, -b, -c} = _ from
    PartyTensor.SpectralSpace.triangle_add_reflection a b c,
    meanWidth_add ((insert_nonempty ..).add (insert_nonempty ..)) (insert_nonempty ..),
    meanWidth_add (insert_nonempty ..) (insert_nonempty ..), meanWidth_pair, meanWidth_pair,
    meanWidth_pair, dist_zero_left, dist_zero_left, dist_zero_left] at h
  change meanWidth T = _
  simp only [dist_eq_norm']
  linarith

/-- A finite Minkowski sum of triangles, including the empty sum, is nonempty. -/
theorem triangleSum_nonempty {ι : Type*} (F : Finset ι) (a b c : ι → EuclideanSpace ℝ (Fin k)) :
    (∑ i ∈ F, ({a i, b i, c i} : Finset (EuclideanSpace ℝ (Fin k)))).Nonempty :=
  sum_induction _ _ (fun _ _ => Finset.Nonempty.add) (singleton_nonempty 0)
    fun _ _ => insert_nonempty ..

end Cslib.DiagonalRate

namespace Cslib.PartyTensor.SpectralSpace

open Cslib.DiagonalRate

variable {K Y : Type*} [Field K] [Infinite K] [PseudoMetricSpace Y] [DecidableEq Y]

/-- Every finite Minkowski sum of triangles contributes exactly its Gaussian mean width to
the price of an arbitrary nonempty base configuration. Degenerate triangles include segments,
so the result also applies to zonotopes in any dimension. -/
theorem delta_image_add_sum_triangles (S : SpectralSpace K Y) {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) → Y) (he : Isometry e)
    (hadd : ∀ {A B : Finset (EuclideanSpace ℝ (Fin k))}, A.Nonempty → B.Nonempty →
      S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))
    {ι : Type*} (F : Finset ι) (a b c : ι → EuclideanSpace ℝ (Fin k))
    {A : Finset (EuclideanSpace ℝ (Fin k))} (hA : A.Nonempty) :
    S.delta ((A + ∑ i ∈ F, {a i, b i, c i}).image e) =
      S.delta (A.image e) + meanWidth (∑ i ∈ F, {a i, b i, c i}) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [sum_empty, add_zero, ← singleton_zero, meanWidth_singleton, add_zero]
  | insert i F hi ih =>
    have hF := triangleSum_nonempty F a b c
    rw [sum_insert hi, add_comm ({a i, b i, c i} : Finset _), ← add_assoc,
      S.delta_image_add_triple e hadd he (hA.add hF), ih,
      meanWidth_add hF (insert_nonempty ..), meanWidth_triple, add_assoc]

end Cslib.PartyTensor.SpectralSpace
