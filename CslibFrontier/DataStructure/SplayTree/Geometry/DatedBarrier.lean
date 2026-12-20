/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Touched keys and dated-barrier capture in a space-time slab

This module defines `touchedKeysInSlab` (exact keys touched in a fine history `G` within a closed
time slab `[lo, hi]` and a spatial region) and `NoOriginalInSlab` (absence of any point of
`initialGrid X` in `(lo, hi]` with key inside `keyBetween a e`), and proves the disjoint-piece
charging bound `sum_card_touchedKeysInSlab_le` and dated-barrier capture
`exists_touch_in_earlier_slab` for weakly visible histories.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.touchedKeysInSlab`: exact keys touched in `G` during
  `[lo, hi]` within `region`.
* `Cslib.DataStructure.SplayTree.Geometry.NoOriginalInSlab`: absence of any point of
  `initialGrid X` in `(lo, hi]` with key inside `keyBetween a e`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.sum_card_touchedKeysInSlab_le`: disjoint slab-region
  pieces have total touched-key count at most `G.card`.
* `Cslib.DataStructure.SplayTree.Geometry.exists_touch_in_earlier_slab`: dated-barrier capture for
  weakly visible histories.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- Exact keys touched in a closed time slab `[lo, hi]` and belonging to a chosen spatial region. -/
@[expose] def touchedKeysInSlab {n : ℕ} (G : History n) (lo hi : ℤ)
    (region : Finset (Fin n)) : Finset (Fin n) :=
  ((G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi).image Prod.fst) ∩ region

theorem mem_touchedKeysInSlab {n : ℕ} {G : History n} {lo hi : ℤ}
    {region : Finset (Fin n)} {x : Fin n} :
    x ∈ touchedKeysInSlab G lo hi region ↔
      x ∈ region ∧ ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  classical
  simp only [touchedKeysInSlab, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Prod.exists]
  grind

/-- Disjoint slab-region pieces charge every touched key in every piece to a distinct fine-grid
point of `G`. -/
theorem sum_card_touchedKeysInSlab_le {n : ℕ} {J : Type*}
    (G : History n) (pieces : Finset J) (first last : J → ℤ)
    (region : J → Finset (Fin n))
    (hunique : ∀ i ∈ pieces, ∀ j ∈ pieces, ∀ p ∈ G,
      first i ≤ p.2 → p.2 ≤ last i → p.1 ∈ region i →
      first j ≤ p.2 → p.2 ≤ last j → p.1 ∈ region j → i = j) :
    (∑ i ∈ pieces, (touchedKeysInSlab G (first i) (last i) (region i)).card) ≤ G.card := by
  classical
  let box i := G.filter fun p => first i ≤ p.2 ∧ p.2 ≤ last i ∧ p.1 ∈ region i
  have hdisj : (↑pieces : Set J).PairwiseDisjoint box := fun i hi j hj hne =>
    Finset.disjoint_left.mpr fun p hp hq => by
      simp only [box, Finset.mem_filter] at hp hq
      exact hne (hunique i hi j hj p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq.2.1 hq.2.2.1 hq.2.2.2)
  exact ((Finset.sum_le_sum fun i _ =>
      (Finset.card_le_card (t := (box i).image Prod.fst) fun x hx => by
        obtain ⟨hxr, v, hlo, hhi, hxv⟩ := mem_touchedKeysInSlab.mp hx
        exact Finset.mem_image.mpr ⟨(x, v), Finset.mem_filter.mpr ⟨hxv, hlo, hhi, hxr⟩, rfl⟩).trans
        Finset.card_image_le).trans_eq (Finset.card_biUnion hdisj).symm).trans
    (Finset.card_le_card fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_biUnion.mp hp).choose_spec.2).1)

/-! ### Dated barriers -/

/-- Absence of any original access in the half-open time slab `(lo, hi]` and closed key bracket
`keyBetween a e`. -/
@[expose] def NoOriginalInSlab {n : ℕ} (X : List (Fin n)) (lo hi : ℤ) (a e : Fin n) : Prop :=
  ∀ p ∈ initialGrid X, lo < p.2 → p.2 ≤ hi → ¬ keyBetween a e p.1

/-- Dated-barrier capture specialized to any weakly visible history `G`. -/
theorem exists_touch_in_earlier_slab {n : ℕ} {X : List (Fin n)} {G : History n}
    (hG : WeaklyVisible X G) {a e x : Fin n} {lo hi ta te u : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (hxu : (x, u) ∈ G) (hhiu : hi < u)
    (hempty : NoOriginalInSlab X hi u a e) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  classical
  let V := (colRowsBelow G x (u + 1)).filter (lo ≤ ·)
  have hV : V.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨mem_colRowsBelow.mpr ⟨hxu, by omega⟩, by omega⟩⟩
  let v := V.min' hV
  obtain ⟨hvrows, hlov⟩ := Finset.mem_filter.mp (Finset.min'_mem V hV)
  obtain ⟨hxv, hvu⟩ := mem_colRowsBelow.mp hvrows
  by_cases hvhi : v ≤ hi
  · exact ⟨v, hlov, hvhi, hxv⟩
  · exfalso
    obtain ⟨k, hk, hvk, hdom⟩ := hG (x, v) hxv
    dsimp only at hvk hdom
    have hraw : ¬ keyBetween a e (X[k]'hk) := hempty (X[k]'hk, v)
      (mem_initialGrid_iff.mpr ⟨k, hk, Prod.ext rfl hvk⟩) (by omega) (by omega)
    have hheight : colHeightBelow G x v < lo := by_contra fun h => by
      obtain ⟨hmem, hlt⟩ := colHeightBelow_mem_of_pos (by omega : 0 < colHeightBelow G x v)
      have := Finset.min'_le V _
        (Finset.mem_filter.mpr ⟨mem_colRowsBelow.mpr ⟨hmem, by omega⟩, by omega⟩)
      omega
    have hxraw : x ≠ X[k]'hk := fun h =>
      hraw (h ▸ (keyBetween_iff_of_le (hax.trans hxe).le).mpr ⟨hax.le, hxe.le⟩)
    have hbar (b : Fin n) (tb : ℤ) (hb : (b, tb) ∈ G) (hlob : lo ≤ tb) (hbhi : tb ≤ hi) :
        ¬ keyBetween (X[k]'hk) x b := fun hkey => by
      have := (le_colHeightBelow_of_mem hb (by omega)).trans (hdom hxraw b hkey)
      omega
    rw [keyBetween_iff_of_le (hax.trans hxe).le] at hraw
    by_cases hxa' : X[k]'hk < a
    · exact hbar a ta ha hloa hahi
        ((keyBetween_iff_of_le (hxa'.trans hax).le).mpr ⟨hxa'.le, hax.le⟩)
    · have her : e < X[k]'hk := by omega
      exact hbar e te he hloe hehi ((keyBetween_comm _ _ _).mpr
        ((keyBetween_iff_of_le (hxe.trans her).le).mpr ⟨hxe.le, her.le⟩))

end Cslib.DataStructure.SplayTree.Geometry
