/-
Copyright (c) 2026 PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Complex.Convex`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Basic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Rectangle borders and neighborhoods in `ℂ`

Geometry of the boundary `RectangleBorder z w` of Mathlib's axis-parallel complex rectangle
`Complex.Rectangle z w = [[z.re, w.re]] ×ℂ [[z.im, w.im]]`: membership, boundary-to-interior
neighborhood criteria, and segment `MapsTo` lemmas for the four oriented sides.

Adapted from `Rectangle.lean` in `PrimeNumberTheoremAnd`
(commit `471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0), dropping lemmas already present in
Mathlib
(`Complex.rectangle_eq_convexHull`, `Complex.Convex.rectangle_subset`, `Set.left_notMem_uIoo`,
`Set.right_notMem_uIoo`).

## Main definitions

* `Cslib.ForMathlib.Complex.RectangleBorder`: union of the four closed sides of `Rectangle z w`.

## Main results

* `Cslib.ForMathlib.Complex.rectangle_mem_nhds_iff`: interior characterization via `Set.uIoo`.
* `Cslib.ForMathlib.Complex.rectangle_mem_nhds_of_interior`: closed rectangle membership away from
  `RectangleBorder` yields a neighborhood.
* `Cslib.ForMathlib.Complex.not_mem_rectangleBorder_of_rectangle_mem_nhds`: interior points avoid
  `RectangleBorder`.
-/

public section

open Complex Set Topology
open scoped Interval

namespace Cslib.ForMathlib.Complex

/-- The boundary of the axis-parallel complex rectangle `Rectangle z w`, as the union of its four
closed horizontal and vertical sides. -/
@[expose] def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

/-- Every point of `RectangleBorder z w` belongs to `Rectangle z w`. -/
theorem rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  rcases hx with ((h | h) | h) | h
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

/-- A point whose real and imaginary parts differ from those of both corners `z` and `w` is
disjoint from `RectangleBorder z w`. -/
theorem rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc => h.2.2.1 hc.2, fun hc => h.1 hc.1⟩, fun hc => h.2.2.2 hc.2⟩,
    fun hc => h.2.1 hc.1⟩

/-- A closed rectangle is a neighborhood of `p` if and only if `p` lies in the open coordinate box
`Set.uIoo z.re w.re ×ℂ Set.uIoo z.im w.im`. -/
theorem rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ Set.uIoo z.re w.re ×ℂ Set.uIoo z.im w.im := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

private theorem mem_uIoo_of_mem_uIcc {a b x : ℝ} (hx : x ∈ [[a, b]]) (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ Set.uIoo a b := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · rcases min_choice a b with h | h <;> rw [h]
    · exact ha.symm
    · exact hb.symm
  · rcases max_choice a b with h | h <;> rw [h]
    · exact ha
    · exact hb

/-- A point in `Rectangle z w` that does not lie on `RectangleBorder z w` lies in the interior of
the rectangle. -/
theorem rectangle_mem_nhds_of_interior {z w p : ℂ}
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ 𝓝 p := by
  refine rectangle_mem_nhds_iff.mpr ⟨mem_uIoo_of_mem_uIcc hpR.1 ?_ ?_,
    mem_uIoo_of_mem_uIcc hpR.2 ?_ ?_⟩
  · exact fun h => hpnot (Or.inl (Or.inl (Or.inr ⟨h, hpR.2⟩)))
  · exact fun h => hpnot (Or.inr ⟨h, hpR.2⟩)
  · exact fun h => hpnot (Or.inl (Or.inl (Or.inl ⟨hpR.1, h⟩)))
  · exact fun h => hpnot (Or.inl (Or.inr ⟨hpR.1, h⟩))

/-- Interior points of a rectangle do not lie on `RectangleBorder`. -/
theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) : p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h := rectangle_mem_nhds_iff.mp hp
  exact ⟨fun e => Set.left_notMem_uIoo (e ▸ h.1), fun e => Set.right_notMem_uIoo (e ▸ h.1),
    fun e => Set.left_notMem_uIoo (e ▸ h.2), fun e => Set.right_notMem_uIoo (e ▸ h.2)⟩

/-- Parameterization of the left vertical edge `{z.re} ×ℂ [[z.im, w.im]]`. -/
theorem mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * I) [[z.im, w.im]] (RectangleBorder z w) :=
  fun _ hy => Or.inl (Or.inl (Or.inr ⟨by simp, by simp [hy]⟩))

/-- Parameterization of the right vertical edge `{w.re} ×ℂ [[z.im, w.im]]`. -/
theorem mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun y : ℝ => (w.re : ℂ) + (y : ℂ) * I) [[z.im, w.im]] (RectangleBorder z w) :=
  fun _ hy => Or.inr ⟨by simp, by simp [hy]⟩

/-- Parameterization of the bottom horizontal edge `[[z.re, w.re]] ×ℂ {z.im}`. -/
theorem mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * I) [[z.re, w.re]] (RectangleBorder z w) :=
  fun _ hx => Or.inl (Or.inl (Or.inl ⟨by simp [hx], by simp⟩))

/-- Parameterization of the top horizontal edge `[[z.re, w.re]] ×ℂ {w.im}`. -/
theorem mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I) [[z.re, w.re]] (RectangleBorder z w) :=
  fun _ hx => Or.inl (Or.inr ⟨by simp [hx], by simp⟩)

end Cslib.ForMathlib.Complex
