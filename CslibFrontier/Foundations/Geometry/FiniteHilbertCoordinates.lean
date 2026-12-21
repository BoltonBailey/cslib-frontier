/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Mathlib.Analysis.InnerProductSpace.Basic
import CslibFrontier.Foundations.Geometry.DiagonalCoordinates
public import CslibFrontier.Foundations.Geometry.CAT0.ProdLp

/-!
# Realizing finite Hilbert coordinates with one metric segment

The span of a finite Hilbert configuration has an orthonormal basis. A translation and
one common positive change of scale send each coordinate of each vertex into the unit
interval. Thus a finite Euclidean product of copies of any nontrivial geodesic segment
recovers the entire squared-distance table, up to that common scale.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 2.3][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CAT0

open Finset
open Cslib.ForMathlib.WithLp (prod_dist_sq_eq_add)
open Cslib.ForMathlib.PiLp (dist_sq_eq_sum)

variable {I H Z : Type*} [Finite I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every finite Hilbert configuration is represented, up to one positive rescaling,
by coordinates in copies of any given nontrivial constant-speed segment. -/
theorem exists_finite_hilbert_segment_coordinates [Dist Z] (p : I → H)
    (γ : ℝ → Z) {D : ℝ} (hD : 0 < D)
    (hγ : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, dist (γ a) (γ b) = |a - b| * D) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∃ f : I → Fin n → Z, ∀ i j,
      dist (p i) (p j) ^ 2 = ∑ k, (c * dist (f i k) (f j k)) ^ 2 := by
  classical
  let := Fintype.ofFinite I
  let U := Submodule.span ℝ (Set.range p)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  let n := Module.finrank ℝ U
  let u (i : I) : U := ⟨p i, Submodule.subset_span ⟨i, rfl⟩⟩
  let q (i : I) : EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ U).repr (u i)
  have hq (i j : I) : dist (q i) (q j) = dist (p i) (p j) :=
    (stdOrthonormalBasis ℝ U).repr.isometry.dist_eq (u i) (u j)
  let B := ∑ i : I, ∑ k : Fin n, |q i k|
  let L := B + 1
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hL : 0 < L := by dsimp [L]; linarith
  have hbound (i : I) (k : Fin n) : |q i k| ≤ B :=
    (single_le_sum (f := fun j => |q i j|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
      (single_le_sum (f := fun a => ∑ j, |q a j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  let t (i : I) (k : Fin n) := (q i k + L) / (2 * L)
  have hpos : 0 < 2 * L := by positivity
  have ht (i : I) (k : Fin n) : t i k ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hh, hh'⟩ := abs_le.mp (hbound i k)
    exact ⟨div_nonneg (by dsimp [L]; linarith) hpos.le,
      (div_le_one hpos).mpr (by dsimp [L]; linarith)⟩
  refine ⟨n, 2 * L / D, div_pos hpos hD, fun i k => γ (t i k), fun i j => ?_⟩
  rw [← hq, dist_sq_eq_sum]
  apply sum_congr rfl
  intro k _
  rw [hγ _ (ht i k) _ (ht j k)]
  have hsub : t i k - t j k = (q i k - q j k) / (2 * L) := by
    dsimp only [t]
    rw [← sub_div, add_sub_add_right_eq_sub]
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hpos]
  field_simp [hpos.ne', hD.ne']

/-- A single nontrivial member of a complete CAT(0) class supplies the coordinates
for any finite Hilbert configuration. -/
theorem exists_finite_hilbert_coordinates_of_ne [MetricSpace Z] [CompleteCAT0Space Z]
    (p : I → H) {a b : Z} (hab : a ≠ b) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∃ f : I → Fin n → Z, ∀ i j,
      dist (p i) (p j) ^ 2 = ∑ k, (c * dist (f i k) (f j k)) ^ 2 := by
  obtain ⟨γ, _, _, hγ⟩ := DiagonalRate.exists_arclength a b
  let D := dist a b
  have hD : 0 < D := dist_pos.mpr hab
  apply exists_finite_hilbert_segment_coordinates p (fun t => γ (t * D)) hD
  intro x hx y hy
  have hint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * D ∈ Set.Icc 0 (dist a b) :=
    ⟨mul_nonneg ht.1 hD.le, mul_le_of_le_one_left hD.le ht.2⟩
  rw [hγ _ (hint _ hx) _ (hint _ hy), ← sub_mul, abs_mul, abs_of_pos hD]

/-- For Hilbert-padded sites, their squared distance is the original squared distance
plus a finite sum of squared distances in the same rescaled member. -/
theorem exists_finite_padded_hilbert_coordinates {Y : Type*} [Dist Y]
    [MetricSpace Z] [CompleteCAT0Space Z] (p : I → WithLp 2 (Y × H)) {a b : Z} (hab : a ≠ b) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ ∃ f : I → Fin n → Z, ∀ i j,
      dist (p i) (p j) ^ 2 = dist (p i).fst (p j).fst ^ 2 +
        ∑ k, (c * dist (f i k) (f j k)) ^ 2 := by
  obtain ⟨n, c, hc, f, hf⟩ := exists_finite_hilbert_coordinates_of_ne (fun i => (p i).snd) hab
  exact ⟨n, c, hc, f, fun i j => (prod_dist_sq_eq_add _ _).trans
    (congrArg (dist (p i).fst (p j).fst ^ 2 + ·) (hf i j))⟩

end Cslib.CAT0
