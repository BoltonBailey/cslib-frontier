/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.DiagonalCopying
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle

/-!
# Minkowski addition of spectral diagonals on a homogeneous flat

Joint convexity at the midpoint and homogeneity under doubling bound the price of a Minkowski
sum by the sum of the prices. Translation therefore preserves the price. When one summand is a
segment, the reverse bound follows by chaining translates and applying submodularity
[OpenAI2026EuclideanSpectrum, Mean width on Euclidean flats].
The triangle case combines the segment result with a perimeter upper bound.

## Main results

* `delta_image_add_le` derives subadditivity from the price laws and a compatible flat.
* `delta_image_translate` gives translation invariance under subadditivity.
* `delta_image_add_zero_pair` and `delta_image_add_triple` give exact price increments for
  an isometric flat. The latter uses the finite-set identity `triangle_add_reflection`.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset SubspaceExpr
open scoped Pointwise

variable {K E Y : Type*} [Field K] [DecidableEq E]
  [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y) (e : E → Y)

/-- Homogeneous and jointly convex prices give Minkowski subadditivity on a flat respecting
midpoints and doubling. The diagonal for the product index set simultaneously prices both
lists of summands. -/
theorem delta_image_add_le [Add E] [MulAction ℝ E] (C : SiteCone Y)
    (hhom : S.HasHomogeneousPrice C)
    (hconv : S.HasConvexPrice C) (hdouble : ∀ x, C.dil 2 (e x) = e ((2 : ℝ) • x))
    (hmid : ∀ x y, C.geo (e x) (e y) (1 / 2) = e ((1 / 2 : ℝ) • (x + y)))
    (A B : Finset E) :
    S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [S.delta_empty, S.delta_nonneg]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [S.delta_empty, S.delta_nonneg]
  let J := Fin (Fintype.card (A × B))
  let ij : J ≃ A × B := (Fintype.equivFin _).symm
  have img (f : A × B → Y) : univ.image (f ∘ ij) = univ.image f := by
    rw [← image_image, image_univ_equiv]
  have : Nonempty A := hA.to_subtype
  have : Nonempty B := hB.to_subtype
  let x (p : J) : E := (ij p).1
  let y (p : J) : E := (ij p).2
  let m (p : J) := e ((1 / 2 : ℝ) • (x p + y p))
  let T := unit K J 2
  have ht : T.entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [T, unit_entry]
  have hc := hconv (e ∘ x) (e ∘ y) T _ ht (1 / 2) (by norm_num) (by norm_num)
  have hd := hhom m T _ ht 2 (by norm_num)
  have hm : (fun j => C.geo ((e ∘ x) j) ((e ∘ y) j) (1 / 2)) = m :=
    funext fun j => hmid (x j) (y j)
  have hh : (fun j => C.dil 2 (m j)) = fun j => e (x j + y j) := by
    funext j
    simp [m, hdouble, smul_smul]
  rw [hm] at hc
  rw [hh] at hd
  have hx : univ.image (e ∘ x) = A.image e := by
    rw [show e ∘ x = (fun p : A × B => e p.1) ∘ ij from rfl, img]
    ext a
    simp
  have hy : univ.image (e ∘ y) = B.image e := by
    rw [show e ∘ y = (fun p : A × B => e p.2) ∘ ij from rfl, img]
    ext b
    simp
  have hxy : univ.image (fun j => e (x j + y j)) = (A + B).image e := by
    change univ.image ((fun p : A × B => e (p.1 + p.2 : E)) ∘ ij) = _
    rw [img]
    ext v
    simp [mem_add]
  simp only [T, S.price_unit_two, hx, hy, hxy] at hc hd
  exact (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (by linarith)

/-- Common translation preserves a Minkowski-subadditive spectral diagonal price. -/
theorem delta_image_translate [AddGroup E]
    (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty →
      S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))
    (A : Finset E) (v : E) :
    S.delta ((A.image (· + v)).image e) = S.delta (A.image e) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have ht : A + {v} = A.image (· + v) := image₂_singleton_right
  rw [← ht]
  refine le_antisymm ?_ ?_
  · simpa only [image_singleton, S.delta_singleton, add_zero] using hadd hA (singleton_nonempty v)
  · simpa only [add_assoc, singleton_add_singleton, add_neg_cancel, singleton_zero, add_zero,
      image_singleton, S.delta_singleton] using
      hadd (hA.add (singleton_nonempty v)) (singleton_nonempty (-v))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty →
  S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))

include hadd in
/-- Adding a segment with one endpoint at the origin increases the diagonal rate by its
length. The two translates of `A` generate the Minkowski sum. -/
theorem delta_image_add_zero_pair [Infinite K] (he : Isometry e) {A : Finset E}
    (hA : A.Nonempty) (v : E) :
    S.delta ((A + {0, v}).image e) = S.delta (A.image e) + ‖v‖ := by
  refine Cslib.Geometry.add_segment_of_submodular (fun F => S.delta (F.image e))
    (S.delta_image_translate e hadd) (fun _ _ _ h => S.delta_mono (image_subset_image h))
    (fun _ _ hF hG => hadd hF hG) ?_ ?_ hA v
  · intro x y
    rw [image_insert, image_singleton, S.delta_pair, he.dist_eq]
  · intro F G h
    rw [image_union, image_inter _ _ he.injective]
    apply S.delta_submod_of_infinite
    rw [← image_inter _ _ he.injective]
    exact h.image e

/-- The difference body of a triangle has the same finite vertex generators as the sum of
its three oriented edge segments. The zero vector is retained in both finite sets. -/
theorem triangle_add_reflection {G : Type*} [AddCommGroup G] [DecidableEq G] (a b c : G) :
    ({a, b, c} : Finset G) + {-a, -b, -c} = {0, b - a} + {0, c - b} + {0, a - c} := by
  ext w
  simp only [insert_eq, union_add, add_union, singleton_add_singleton, mem_union, mem_singleton]
  abel_nf
  tauto

include hadd in
/-- Adding a triangle increases the diagonal price by half its perimeter. This applies to
degenerate triangles, including repeated vertices. -/
theorem delta_image_add_triple [Infinite K] (he : Isometry e) {A : Finset E} (hA : A.Nonempty)
    (a b c : E) :
    S.delta ((A + {a, b, c}).image e) = S.delta (A.image e) +
      (dist a b + dist b c + dist c a) / 2 := by
  classical
  let d (F : Finset E) := S.delta (F.image e)
  let T : Finset E := {a, b, c}
  let R : Finset E := {-a, -b, -c}
  let p := dist a b + dist b c + dist c a
  have hT : T.Nonempty := insert_nonempty ..
  have hR : R.Nonempty := insert_nonempty ..
  have htr (x y z : E) :
      2 * d {x, y, z} ≤ dist x y + dist y z + dist z x := by
    have ht := S.two_mul_delta_le_perimeter ![e x, e y, e z]
    rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide] at ht
    simp only [image_insert, Matrix.cons_val_zero, Matrix.cons_val_one, image_singleton,
      Matrix.cons_val, he.dist_eq, dist_comm x z] at ht
    simpa only [d, image_insert, image_singleton, add_comm, add_left_comm, add_assoc] using ht
  have hneg : 2 * d R ≤ p := by simpa only [R, p, dist_neg_neg] using htr (-a) (-b) (-c)
  have hpos : 2 * d T ≤ p := htr a b c
  have hupper : d (A + T) ≤ d A + d T := hadd hA hT
  have hboth : d (A + T + R) ≤ d (A + T) + d R := hadd (hA.add hT) hR
  have hfull : d (A + T + R) = d A + p := by
    rw [add_assoc, show T + R = _ from triangle_add_reflection a b c, ← add_assoc, ← add_assoc]
    unfold d
    rw [S.delta_image_add_zero_pair e hadd he
        ((hA.add (insert_nonempty ..)).add (insert_nonempty ..)),
      S.delta_image_add_zero_pair e hadd he (hA.add (insert_nonempty ..)),
      S.delta_image_add_zero_pair e hadd he hA]
    simp only [p, dist_eq_norm']
    ring
  change d (A + T) = d A + p / 2
  linarith

end Cslib.PartyTensor.SpectralSpace
