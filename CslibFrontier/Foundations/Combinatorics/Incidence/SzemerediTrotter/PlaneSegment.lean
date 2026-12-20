/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Open-Segment Coordinates and Finite Real-Order Enumerations

Internal support lemmas for `CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`:
2D real cross products, parametric open-segment characterization, collinear overlapping-segment
endpoint containment, and order-preserving enumeration of finite sets under injective real-valued
keys.

## Main definitions

* `Cslib.Incidence.PlanarEuler.cross2`: 2D determinant / cross product on `ℝ × ℝ`.
* `Cslib.Incidence.PlanarEuler.sub2`: componentwise difference on `ℝ × ℝ`.
* `Cslib.Incidence.PlanarEuler.lineCoord`: signed affine coordinate along the line through `a, b`.

## Main results

* `Cslib.Incidence.PlanarEuler.mem_openSegment_prod_iff`: parametric description of
  `openSegment ℝ a b` in `ℝ × ℝ`.
* `Cslib.Incidence.PlanarEuler.line_coord_repr`: affine reconstruction of a collinear point from
  its `lineCoord`.
* `Cslib.Incidence.PlanarEuler.mem_openSegment_or_of_collinear_inter`: two distinct overlapping
  collinear open segments have an endpoint of one inside the other.
* `Cslib.Incidence.PlanarEuler.sortedFinsetFun`: order-preserving `Fin S.card → V` enumeration of
  a finite set `S` with respect to an injective key `f : V → ℝ`.

## Implementation notes

* The definitions `cross2`, `sub2`, and `lineCoord` are marked `@[expose]` so sibling proof
  modules can unfold them algebraically without adding `simp` wrappers.
-/

namespace Cslib.Incidence.PlanarEuler

/-- 2D cross product (signed area determinant) on `ℝ × ℝ`. -/
@[expose] public def cross2 (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

/-- Componentwise difference on `ℝ × ℝ`. -/
@[expose] public def sub2 (a b : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 - b.1, a.2 - b.2)

private def distSq2 (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Parametric characterization of membership in `openSegment ℝ a b` on `ℝ × ℝ`. -/
public theorem mem_openSegment_prod_iff {a b q : ℝ × ℝ} :
    q ∈ openSegment ℝ a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
  simp only [openSegment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨v, hv, by linarith only [hu, huv], ?_⟩
    have hu_eq : u = 1 - v := by linarith only [huv]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hu_eq]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, t, sub_pos.mpr ht1, ht0, by ring, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]

private theorem distSq2_pos {a b : ℝ × ℝ} (hab : a ≠ b) : 0 < distSq2 b a := by
  have hne : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hab (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  exact hne.elim
    (fun h => add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
    (fun h => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))

/-- Signed affine coordinate of `p` along the directed line from `a` to `b`. -/
@[expose] public noncomputable def lineCoord (a b p : ℝ × ℝ) : ℝ :=
  ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) /
    ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)

/-- A point collinear with distinct points `a, b` equals `a + lineCoord a b p * (b - a)`. -/
public theorem line_coord_repr {a b p : ℝ × ℝ} (hab : a ≠ b)
    (hcol : cross2 (sub2 b a) (sub2 p a) = 0) :
    p = (a.1 + lineCoord a b p * (b.1 - a.1), a.2 + lineCoord a b p * (b.2 - a.2)) := by
  have hne : distSq2 b a ≠ 0 := (distSq2_pos hab).ne'
  simp only [cross2, sub2, lineCoord, distSq2] at hcol hne ⊢
  ext <;> dsimp only
  · field_simp
    linear_combination -(b.2 - a.2) * hcol
  · field_simp
    linear_combination (b.1 - a.1) * hcol

/-- Two distinct collinear open segments that intersect must contain an endpoint of one inside the
other. -/
public theorem mem_openSegment_or_of_collinear_inter {a b c d : ℝ × ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hc : cross2 (sub2 b a) (sub2 c a) = 0)
    (hd : cross2 (sub2 b a) (sub2 d a) = 0)
    (hq : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) :
    a ∈ openSegment ℝ c d ∨ b ∈ openSegment ℝ c d ∨
      c ∈ openSegment ℝ a b ∨ d ∈ openSegment ℝ a b := by
  -- Project all points onto the line `ab` using `coord := lineCoord a b` and orient `c < d`.
  let coord : ℝ × ℝ → ℝ := lineCoord a b
  have hcoord_cd : coord c ≠ coord d := fun heq => hcd <| by
    rw [line_coord_repr hab hc, line_coord_repr hab hd]
    exact congrArg (fun r => (a.1 + r * (b.1 - a.1), a.2 + r * (b.2 - a.2))) heq
  wlog hcd_lt : coord c < coord d generalizing c d with H
  · rcases H hcd.symm (fun h => hne h.symm) hd hc (by rwa [openSegment_symm ℝ d c])
      hcoord_cd.symm (lt_of_le_of_ne (not_lt.mp hcd_lt) hcoord_cd.symm) with h | h | h | h
    · exact Or.inl (openSegment_symm ℝ d c ▸ h)
    · exact Or.inr (Or.inl (openSegment_symm ℝ d c ▸ h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  rcases hq with ⟨q, hq1, hq2⟩
  rcases mem_openSegment_prod_iff.mp hq1 with ⟨s, hs0, hs1, hqs⟩
  rcases mem_openSegment_prod_iff.mp hq2 with ⟨t, ht0, ht1, hqt⟩
  have hca : coord a = 0 := by simp only [coord, lineCoord, sub_self, zero_mul, add_zero, zero_div]
  have hcb : coord b = 1 := by
    simp only [coord, lineCoord, ← sq]
    exact div_self (distSq2_pos hab).ne'
  have hcoord_seg {x y z : ℝ × ℝ} {r : ℝ}
      (hz : z = ((1 - r) * x.1 + r * y.1, (1 - r) * x.2 + r * y.2)) :
      coord z = (1 - r) * coord x + r * coord y := by
    simp only [hz, coord, lineCoord]
    ring
  have hq_ab : coord q = s := by
    rw [hcoord_seg hqs, hca, hcb]
    ring
  have hq_eq : s = (1 - t) * coord c + t * coord d := hq_ab.symm.trans (hcoord_seg hqt)
  have hcq : coord c < s := by nlinarith only [ht0, hcd_lt, hq_eq]
  have hqd : s < coord d := by nlinarith only [ht1, hcd_lt, hq_eq]
  have ha0 : cross2 (sub2 b a) (sub2 a a) = 0 := by simp only [cross2, sub2, sub_self, mul_zero]
  have hb0 : cross2 (sub2 b a) (sub2 b a) = 0 := by
    simp only [cross2, sub2]
    ring
  have hmem {x y z : ℝ × ℝ} (hx : cross2 (sub2 b a) (sub2 x a) = 0)
      (hy : cross2 (sub2 b a) (sub2 y a) = 0) (hz : cross2 (sub2 b a) (sub2 z a) = 0)
      (h1 : coord x < coord z) (h2 : coord z < coord y) : z ∈ openSegment ℝ x y := by
    have hden : 0 < coord y - coord x := sub_pos.mpr (h1.trans h2)
    let r := (coord z - coord x) / (coord y - coord x)
    have hr_lin : coord z = (1 - r) * coord x + r * coord y := by
      dsimp only [r]
      field_simp [hden.ne']
      ring
    refine mem_openSegment_prod_iff.mpr ⟨r, div_pos (sub_pos.mpr h1) hden,
      (div_lt_one hden).mpr (sub_lt_sub_right h2 _), ?_⟩
    conv_lhs => rw [line_coord_repr hab hz]
    rw [line_coord_repr hab hx, line_coord_repr hab hy]
    dsimp only [coord] at hr_lin
    ext <;> dsimp only <;> rw [hr_lin] <;> ring
  rcases lt_trichotomy (coord c) 0 with hc_neg | hc_zero | hc_pos
  · exact Or.inl (hmem hc hd ha0 (hca.symm ▸ hc_neg) (hca.symm ▸ hs0.trans hqd))
  · rcases lt_trichotomy (coord d) 1 with hd_lt | hd_one | hd_gt
    · exact Or.inr (Or.inr (Or.inr
        (hmem ha0 hb0 hd (hca.symm ▸ hc_zero ▸ hcd_lt) (hcb.symm ▸ hd_lt))))
    · refine False.elim (hne (Or.inl ⟨?_, ?_⟩))
      · rw [line_coord_repr hab hc, show lineCoord a b c = 0 from hc_zero]
        ext <;> dsimp only <;> ring
      · rw [line_coord_repr hab hd, show lineCoord a b d = 1 from hd_one]
        ext <;> dsimp only <;> ring
    · exact Or.inr (Or.inl (hmem hc hd hb0 (hcb.symm ▸ hc_zero ▸ zero_lt_one) (hcb.symm ▸ hd_gt)))
  · exact Or.inr (Or.inr (Or.inl (hmem ha0 hb0 hc (hca.symm ▸ hc_pos) (hcb.symm ▸ hcq.trans hs1))))

/-- Enumerate a finite set `S` in strictly increasing order of an injective real-valued key `f`. -/
public theorem sortedFinsetFun {V : Type*} (S : Finset V) (f : V → ℝ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∃ g : Fin S.card → V,
      (∀ i, g i ∈ S) ∧
      Function.Injective g ∧
      (∀ i j : Fin S.card, i < j → f (g i) < f (g j)) ∧
      (∀ x ∈ S, ∃ i, g i = x) := by
  classical
  have himg : (S.image f).card = S.card := Finset.card_image_of_injOn hf
  let emb := (S.image f).orderEmbOfFin himg
  let g : Fin S.card → V := fun i =>
    Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image f) himg i))
  have hg_spec : ∀ i, g i ∈ S ∧ f (g i) = emb i := fun i =>
    Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image f) himg i))
  have hmono : ∀ i j : Fin S.card, i < j → f (g i) < f (g j) := fun i j hij => by
    rw [(hg_spec i).2, (hg_spec j).2]
    exact emb.strictMono hij
  refine ⟨g, fun i => (hg_spec i).1, (StrictMono.injective hmono).of_comp, hmono, fun x hx => ?_⟩
  have hfx : f x ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem f hx
  rcases hfx with ⟨i, hi⟩
  exact ⟨i, hf _ (hg_spec i).1 x hx ((hg_spec i).2.trans hi)⟩

end Cslib.Incidence.PlanarEuler
