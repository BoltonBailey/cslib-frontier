/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.DiagonalRate
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CslibFrontier.Foundations.Geometry.MeanWidthSupport
import CslibFrontier.Foundations.Geometry.SegmentWidth

/-!
# Gaussian mean width of triangles

The sum of a triangle and its reflection is a sum of three edge segments.
By additivity and reflection invariance its Gaussian mean width is half its perimeter.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

open Finset
open scoped Pointwise

namespace Cslib.DiagonalRate

/-- The difference body of a triangle has the same finite vertex generators as the sum of
its three oriented edge segments. The zero vector is retained in both finite sets. -/
theorem triangle_add_reflection {G : Type*} [AddCommGroup G] [DecidableEq G] (a b c : G) :
    ({a, b, c} : Finset G) + {-a, -b, -c} = {0, b - a} + {0, c - b} + {0, a - c} := by
  ext w
  simp only [insert_eq, union_add, add_union, singleton_add_singleton, mem_union, mem_singleton]
  abel_nf
  tauto

/-- If adding a segment costs its length and triangles cost at most half their
perimeter, subadditivity forces exact increments for triangles. -/
theorem add_triangle_of_add_segment {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
    (d : Finset E → ℝ)
    (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty → d (A + B) ≤ d A + d B)
    (hseg : ∀ {A : Finset E}, A.Nonempty → ∀ v, d (A + {0, v}) = d A + ‖v‖)
    (htr : ∀ x y z, 2 * d {x, y, z} ≤ dist x y + dist y z + dist z x)
    {A : Finset E} (hA : A.Nonempty) (a b c : E) :
    d (A + {a, b, c}) = d A + (dist a b + dist b c + dist c a) / 2 := by
  let T : Finset E := {a, b, c}
  let R : Finset E := {-a, -b, -c}
  let p := dist a b + dist b c + dist c a
  have hT : T.Nonempty := insert_nonempty ..
  have hR : R.Nonempty := insert_nonempty ..
  have hneg : 2 * d R ≤ p := by simpa only [R, p, dist_neg_neg] using htr (-a) (-b) (-c)
  have hpos : 2 * d T ≤ p := htr a b c
  have hupper : d (A + T) ≤ d A + d T := hadd hA hT
  have hboth : d (A + T + R) ≤ d (A + T) + d R := hadd (hA.add hT) hR
  have hfull : d (A + T + R) = d A + p := by
    rw [add_assoc, show T + R = _ from triangle_add_reflection a b c, ← add_assoc, ← add_assoc]
    rw [hseg
        ((hA.add (insert_nonempty ..)).add (insert_nonempty ..)),
      hseg (hA.add (insert_nonempty ..)),
      hseg hA]
    simp only [p, dist_eq_norm']
    ring
  change d (A + T) = d A + p / 2
  linarith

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
    triangle_add_reflection a b c,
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
