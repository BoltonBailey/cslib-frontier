/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Visibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left Empty Triangles of Maximal Crossing-Free Straight-Line Drawings

Proves existence, uniqueness, and angular emptiness of the unique left-adjacent empty triangle
`IsLeftEmptyTri` attached to any directed edge of a maximal crossing-free straight-line drawing
that has at least one vertex strictly to its left.

## Main definitions

* `Cslib.Incidence.PlanarEuler.IsLeftEmptyTri`: `Prop`-valued structure packaging a positively
  oriented empty triangle `(u, v, w)` whose sides `(u, w)` and `(v, w)` are edges of `H`.

## Main results

* `Cslib.Incidence.PlanarEuler.exists_adj_in_leftHalf`: in a maximal crossing-free drawing, every
  directed edge `(u, v)` with a vertex strictly to its left bounds a left empty triangle.
* `Cslib.Incidence.PlanarEuler.exists_adj_in_leftHalf_unique`: the left empty triangle on `(u, v)`
  is unique.
* `Cslib.Incidence.PlanarEuler.no_neighbor_between_of_leftTri`: no neighbor `v'` of `u` can lie
  strictly inside the angular sector from `(u, v)` to `(u, w)`.

## Implementation notes

* Modeling `IsLeftEmptyTri` as a `Prop`-valued `structure` with named fields (`pos_area`, `adj_uw`,
  `adj_vw`, `empty`) replaces multi-conjunct projection chains throughout the triangulation proof.
-/

namespace Cslib.Incidence.PlanarEuler

/-- `w` forms a positively oriented empty triangle on the left of directed edge `(u, v)` in `H`. -/
public structure IsLeftEmptyTri {V : Type*} (p : V → ℂ) (H : SimpleGraph V) (u v w : V) :
    Prop where
  /-- The oriented triangle `(u, v, w)` has strictly positive signed area. -/
  pos_area : 0 < zcross (p v - p u) (p w - p u)
  /-- Vertex `w` is adjacent to `u` in `H`. -/
  adj_uw : H.Adj u w
  /-- Vertex `w` is adjacent to `v` in `H`. -/
  adj_vw : H.Adj v w
  /-- No vertex other than `u, v, w` lies in `closedTri (p u) (p v) (p w)`. -/
  empty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → p z ∉ closedTri (p u) (p v) (p w)

section LeftEmptyTriangle

variable {V : Type*} {H : SimpleGraph V}

/-- Shared data for either half-triangle `(a₁, m, c₁)` obtained by splitting `(u, v, w)` along the
median `m = midC (p u) (p v)` to `p w`. -/
private structure HalfTri (D : StraightLineDrawing V H) (u v w a₀ : V) (a₁ c₁ : ℂ) : Prop where
  huv : H.Adj u v
  hw_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u)
  hw_nov : ∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w)
  hw_disj : ∀ c d : V, H.Adj c d →
    Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
      (openSegC (zpos D.pos c) (zpos D.pos d))
  hΔ : 0 < zcross (midC (zpos D.pos u) (zpos D.pos v) - a₁) (c₁ - a₁)
  hside : (a₀ = u ∧ a₁ = zpos D.pos u ∧ c₁ = zpos D.pos w) ∨
    (a₀ = v ∧ a₁ = zpos D.pos w ∧ c₁ = zpos D.pos v)
  hsub : closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁ ⊆
    closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w)
  hno_sides : ∀ z : V,
    zpos D.pos z ∉ openSegC a₁ (midC (zpos D.pos u) (zpos D.pos v)) ∧
    zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) c₁

private theorem HalfTri.triSet_eq {D : StraightLineDrawing V H} {u v w a₀ : V} {a₁ c₁ : ℂ}
    (ht : HalfTri D u v w a₀ a₁ c₁) :
    zcross (zpos D.pos a₀ - midC (zpos D.pos u) (zpos D.pos v))
        (zpos D.pos w - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0 ∧
      triSet (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos a₀) (zpos D.pos w) =
        closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁ := by
  rcases ht.hside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hneg : zcross (zpos D.pos a₀ - midC (zpos D.pos a₀) (zpos D.pos v))
        (zpos D.pos w - midC (zpos D.pos a₀) (zpos D.pos v)) < 0 := by
      rw [zcross_sub_swap]
      linarith only [ht.hΔ]
    exact ⟨hneg.ne, (ite_eq_right hneg.not_ge).trans
      ((closedTri_rot_eq _ _ _).trans (closedTri_rot_eq _ _ _))⟩
  · have hpos := zcross_tri_rot (zpos D.pos w) (midC (zpos D.pos u) (zpos D.pos a₀))
      (zpos D.pos a₀) ▸ ht.hΔ
    exact ⟨hpos.ne', (ite_eq_left hpos.le).trans
      ((closedTri_rot_eq _ _ _).trans (closedTri_rot_eq _ _ _))⟩

private theorem HalfTri.sdiff_ne {D : StraightLineDrawing V H} {u v w a₀ y : V} {a₁ c₁ : ℂ}
    (ht : HalfTri D u v w a₀ a₁ c₁)
    (hy : zpos D.pos y ∈ closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁ \
      {a₁, midC (zpos D.pos u) (zpos D.pos v), c₁}) :
    y ≠ u ∧ y ≠ v ∧ y ≠ w := by
  rcases ht.hside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨fun h => hy.2 (Or.inl (congrArg _ h)), fun h => ?_,
      fun h => hy.2 (Or.inr (Or.inr (congrArg _ h)))⟩
    have h1 := h ▸ hy.1.2.1
    rw [zcross_antisymm (zpos D.pos v - _) (zpos D.pos w - _), zcross_mid_right] at h1
    linarith only [h1, ht.hw_lh]
  · refine ⟨fun h => ?_, fun h => hy.2 (Or.inr (Or.inr (congrArg _ h))),
      fun h => hy.2 (Or.inl (congrArg _ h))⟩
    have h1 := h ▸ hy.1.1
    rw [zcross_tri_rot (zpos D.pos u) (zpos D.pos w) (midC _ _),
      zcross_tri_rot (midC _ _) (zpos D.pos u) (zpos D.pos w), zcross_sub_swap,
      zcross_mid_left] at h1
    linarith only [h1, ht.hw_lh]

private theorem HalfTri.disj_sides {D : StraightLineDrawing V H} {u v w a₀ : V} {a₁ c₁ : ℂ}
    (ht : HalfTri D u v w a₀ a₁ c₁) (hdisj : HasDisjointEdges D) {c d : V} (hcd : H.Adj c d)
    (hsne : s(c, d) ≠ s(u, v)) :
    Disjoint (openSegC (zpos D.pos c) (zpos D.pos d))
        (openSegC a₁ (midC (zpos D.pos u) (zpos D.pos v))) ∧
      Disjoint (openSegC (zpos D.pos c) (zpos D.pos d))
        (openSegC (midC (zpos D.pos u) (zpos D.pos v)) c₁) ∧
      a₁ ∉ openSegC (zpos D.pos c) (zpos D.pos d) ∧
      c₁ ∉ openSegC (zpos D.pos c) (zpos D.pos d) := by
  have hmuv := openSegC_disjoint_mid_side D hdisj ht.huv (ht.hside.imp (·.1) (·.1)) hcd hsne
  rcases ht.hside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hmuv, (ht.hw_disj c d hcd).symm,
      zpos_notMem_openSegC_of_adj D hcd a₀, zpos_notMem_openSegC_of_adj D hcd w⟩
  · exact ⟨openSegC_symm (zpos D.pos w) _ ▸ (ht.hw_disj c d hcd).symm,
      openSegC_symm _ (zpos D.pos a₀) ▸ hmuv,
      zpos_notMem_openSegC_of_adj D hcd w, zpos_notMem_openSegC_of_adj D hcd a₀⟩

private theorem HalfTri.adj_side {D : StraightLineDrawing V H} {u v w a₀ : V} {a₁ c₁ : ℂ}
    (ht : HalfTri D u v w a₀ a₁ c₁) (hmcf : IsMaxCrossingFree D) (hwu : w ≠ u) (hwv : w ≠ v)
    (hempty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w →
      zpos D.pos z ∉ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w)) :
    H.Adj a₀ w := by
  let p := zpos D.pos
  let m := midC (p u) (p v)
  have hp_inj := zpos_inj D.inj
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D ht.huv
  by_contra hnadj
  have ha0w : a₀ ≠ w := ht.hside.elim (fun h => h.1 ▸ hwu.symm) (fun h => h.1 ▸ hwv.symm)
  have seg_lh {q : ℂ} (hq : q ∈ openSegC (p a₀) (p w)) : 0 < zcross (p v - p u) (q - p u) := by
    rcases hq with ⟨t, ht0, _, rfl⟩
    rw [zcross_sub_combo]
    rcases ht.hside with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h]
    · simp only [sub_self, zcross_zero_right, mul_zero, zero_add]
      exact mul_pos ht0 ht.hw_lh
    · simp only [zcross_self, mul_zero, zero_add]
      exact mul_pos ht0 ht.hw_lh
  rcases hmcf.maximal a₀ w ha0w hnadj with ⟨z, _, hzw, hzseg⟩ | ⟨c, d, hcd, hnd⟩
  · have hz_segC : p z ∈ openSegC (p a₀) (p w) := (zpos_mem_openSegC_iff D.pos a₀ w z).mpr hzseg
    have hzlh := seg_lh hz_segC
    have hzu : z ≠ u := fun h => by simp [h] at hzlh
    have hzv : z ≠ v := fun h => by simp [h] at hzlh
    rcases hz_segC with ⟨t, ht0, ht1, hzeq⟩
    have ha0_mem : p a₀ ∈ closedTri (p u) (p v) (p w) := by
      rcases ht.hside with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · rw [h]
        exact left_mem_closedTri ht.hw_lh.le
      · rw [h]
        exact mid_mem_closedTri ht.hw_lh.le
    exact hempty z hzu hzv hzw (by
      change p z ∈ closedTri (p u) (p v) (p w)
      rw [hzeq]
      exact closedTri_convex ha0_mem (right_mem_closedTri ht.hw_lh.le) ht0.le ht1.le)
  · rcases exists_mem_openSegC_of_not_disjoint D hnd with ⟨q, hqaw, hqcd⟩
    have hqac : q ∈ openSegC a₁ c₁ := ht.hside.elim (fun ⟨h0, h1, h2⟩ => h1 ▸ h2 ▸ h0 ▸ hqaw)
      (fun ⟨h0, h1, h2⟩ => h1 ▸ h2 ▸ openSegC_symm _ _ ▸ h0 ▸ hqaw)
    have hsne_uv : s(c, d) ≠ s(u, v) := fun heq => (seg_lh hqaw).ne' <| zcross_of_mem_openSegC <|
      (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hqcd)
        (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hqcd)
    have hne_pair : ¬ ((a₁ = p c ∧ c₁ = p d) ∨ (a₁ = p d ∧ c₁ = p c)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases ht.hside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hnadj (hp_inj h1 ▸ hp_inj h2 ▸ hcd)
      · exact hnadj (hp_inj h1 ▸ hp_inj h2 ▸ hcd.symm)
      · exact hnadj (hp_inj h1 ▸ hp_inj h2 ▸ hcd.symm)
      · exact hnadj (hp_inj h1 ▸ hp_inj h2 ▸ hcd)
    obtain ⟨hdisjAB, hdisjBC, ha₁_not, hc₁_not⟩ := ht.disj_sides hmcf.disjoint hcd hsne_uv
    have hm_not : m ∉ openSegC (p c) (p d) := fun h => Set.disjoint_left.mp
      (openSegC_disjoint_of_adj D hmcf.disjoint hcd ht.huv hsne_uv) h (midC_mem_openSegC _ _)
    have hnot_in (y : V) (hy : p y ∈ closedTri a₁ m c₁ \ {a₁, m, c₁}) : False :=
      let ⟨hyu, hyv, hyw⟩ := ht.sdiff_ne hy
      hempty y hyu hyv hyw (ht.hsub hy.1)
    exact tri_boundary_ac_no_cross ht.hΔ (fun h => hcd.ne (hp_inj h)) hne_pair hdisjAB hdisjBC
      ha₁_not hm_not hc₁_not (hnot_in c) (hnot_in d) (hm_not_v c).symm (hm_not_v d).symm hqac hqcd

private theorem HalfTri.ray_cross_has_vertex {D : StraightLineDrawing V H} {u v w a₀ z₀ x₂ y₂ : V}
    {a₁ c₁ r₂ : ℂ} (ht : HalfTri D u v w a₀ a₁ c₁) (hdisj : HasDisjointEdges D)
    (hz0_tri : zpos D.pos z₀ ∈ closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁)
    (hz0u : z₀ ≠ u) (hz0v : z₀ ≠ v) (hz0w : z₀ ≠ w)
    (hx₂y₂ : H.Adj x₂ y₂)
    (hr₂mz : r₂ ∈ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos z₀))
    (hr₂xy : r₂ ∈ openSegC (zpos D.pos x₂) (zpos D.pos y₂))
    (hr₂_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (r₂ - zpos D.pos u))
    (hm_nc : midC (zpos D.pos u) (zpos D.pos v) ∉ openSegC (zpos D.pos x₂) (zpos D.pos y₂)) :
    zpos D.pos x₂ ∈ closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁ \
        {a₁, midC (zpos D.pos u) (zpos D.pos v), c₁} ∨
      zpos D.pos y₂ ∈ closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁ \
        {a₁, midC (zpos D.pos u) (zpos D.pos v), c₁} := by
  have hm := midC_ne_zpos D ht.huv
  have hz0_ne : zpos D.pos z₀ ≠ a₁ ∧ zpos D.pos z₀ ≠ c₁ := ht.hside.elim
    (fun ⟨_, h1, h2⟩ => ⟨h1 ▸ (zpos_inj D.inj).ne hz0u, h2 ▸ (zpos_inj D.inj).ne hz0w⟩)
    (fun ⟨_, h1, h2⟩ => ⟨h1 ▸ (zpos_inj D.inj).ne hz0w, h2 ▸ (zpos_inj D.inj).ne hz0v⟩)
  obtain ⟨hdisj_ab, hdisj_bc, ha₁_not, hc₁_not⟩ := ht.disj_sides hdisj hx₂y₂ fun heq =>
    hr₂_lh.ne' (zcross_of_mem_openSegC <| (Sym2.eq_iff.mp heq).elim
      (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hr₂xy) (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hr₂xy))
  rcases hr₂mz with ⟨tr, htr0, htr1, rfl⟩
  have hz0A := baryA_pos_of_not_edge_bc ht.hΔ hz0_tri (hm z₀).symm hz0_ne.2 (ht.hno_sides z₀).2
  have hz0C := baryC_pos_of_not_edge_ab ht.hΔ hz0_tri hz0_ne.1 (hm z₀).symm (ht.hno_sides z₀).1
  exact tri_strict_inter_vertex_mem ht.hΔ ((zpos_inj D.inj).ne hx₂y₂.ne) hdisj_ab hdisj_bc
    ha₁_not hm_nc hc₁_not (hm x₂).symm (hm y₂).symm
    (by simp only [baryA_combo, baryA_self_b ht.hΔ.ne', mul_zero, zero_add, mul_pos htr0 hz0A])
    (by simp only [baryB_combo, baryB_self_b ht.hΔ.ne', mul_one, add_pos_of_pos_of_nonneg
      (sub_pos.mpr htr1) (mul_nonneg htr0.le ((mem_closedTri_iff_bary ht.hΔ).mp hz0_tri).2.1)])
    (by simp only [baryC_combo, baryC_self_b, mul_zero, zero_add, mul_pos htr0 hz0C]) hr₂xy

private theorem HalfTri.empty [Finite V] {D : StraightLineDrawing V H} {u v w a₀ z : V}
    {a₁ c₁ : ℂ} (ht : HalfTri D u v w a₀ a₁ c₁) (hdisj : HasDisjointEdges D)
    (hmin_contra : ∀ w' : V,
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w' - zpos D.pos u) →
      (∀ y : V, zpos D.pos y ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w')) →
      (∀ c d : V, H.Adj c d →
        Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w'))
          (openSegC (zpos D.pos c) (zpos D.pos d))) →
      zpos D.pos w' ∈ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w) →
      w' ≠ u → w' ≠ v → w' ≠ w → False)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w)
    (hz₁ : zpos D.pos z ∈ closedTri a₁ (midC (zpos D.pos u) (zpos D.pos v)) c₁) : False := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m := midC (p u) (p v)
  have hm_not_v := midC_ne_zpos D ht.huv
  have hne_uv (y : V) (hy : 0 < zcross (p v - p u) (p y - p u)) : y ≠ u ∧ y ≠ v :=
    ⟨fun h => by simp [h] at hy, fun h => by simp [h] at hy⟩
  obtain ⟨hnc_a0w, htri_a1c1⟩ := ht.triSet_eq
  let S0 := Finset.univ.filter fun y : V => y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ p y ∈ closedTri a₁ m c₁
  rcases ray_closest_vertex p m S0 (fun y _ h => hm_not_v y h.symm)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hzv, hzw, hz₁⟩) with
    ⟨z₀, hz0S0, _, _, hz0_close⟩
  obtain ⟨hz0u, hz0v, hz0w, hz0_tri⟩ := (Finset.mem_filter.mp hz0S0).2
  have hlh {y : V} (hyu : y ≠ u) (hyv : y ≠ v) (hyt : p y ∈ closedTri (p u) (p v) (p w)) :=
    baryC_mul (p u) (p v) (p w) (p y) ht.hw_lh.ne' ▸ mul_pos (baryC_pos_of_not_edge_ab ht.hw_lh hyt
      (fun h => hyu (zpos_inj D.inj h)) (fun h => hyv (zpos_inj D.inj h))
      (zpos_notMem_openSegC_of_adj D ht.huv y)) ht.hw_lh
  have hz0_lh := hlh hz0u hz0v (ht.hsub hz0_tri)
  have hno_v_z0 : ∀ y : V, p y ∉ openSegC m (p z₀) := fun y ⟨t, ht0, ht1, hy_eq⟩ =>
    have ⟨hyu, hyv⟩ := hne_uv y (by
      rw [hy_eq, zcross_sub_combo, zcross_mid_zero (p u) (p v), mul_zero, zero_add]
      exact mul_pos ht0 hz0_lh)
    have hyw : y ≠ w := fun hyw => (triSet_swap_bc hnc_a0w ▸
      not_z_mem_triSet_of_subseg (zcross_antisymm (p a₀ - m) (p w - m) ▸ neg_ne_zero.mpr hnc_a0w)
        (hyw ▸ (⟨t, ht0, ht1, hy_eq⟩ : p y ∈ openSegC m (p z₀)))) (htri_a1c1.symm ▸ hz0_tri)
    hz0_close y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu, hyv, hyw,
      hy_eq ▸ closedTri_convex (mid_mem_closedTri ht.hΔ.le) hz0_tri ht0.le ht1.le⟩)
      ⟨t, ht0, ht1, hy_eq⟩
  by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z₀)) (openSegC (p c) (p d))
  · rcases first_edge_crossing_leftHalf D hdisj ht.huv rfl hz0_lh hno_v_z0 hex with
      ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh, hm_nc, hmr₂⟩
    by_cases h_in_S0 : x₂ ∈ S0 ∨ y₂ ∈ S0
    · rcases exists_oriented_edge_of_or (p := p) h_in_S0 hx₂y₂ hr₂xy with
        ⟨c₂, d₂, hc₂S, hc₂d₂, hr₂c₂d₂⟩
      obtain ⟨hc₂u, hc₂v, hc₂w, hc₂_tri⟩ := (Finset.mem_filter.mp hc₂S).2
      have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hc₂d₂ (Or.inl rfl) (hm_not_v z₀) hr₂mz hr₂c₂d₂
        hm_not_v hno_v_z0 (notMem_openSegC_of_mid_ray D hdisj ht.huv (midC_mem_openSegC _ _) hz0_lh
          hc₂d₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂c₂d₂⟩))
        (zpos_notMem_openSegC_of_adj D hc₂d₂ z₀)
      have hr₂_tri0 : r₂ ∈ closedTri a₁ m c₁ :=
        let ⟨_, ht0, ht1, h⟩ := hr₂mz
        h ▸ closedTri_convex (mid_mem_closedTri ht.hΔ.le) hz0_tri ht0.le ht1.le
      rcases exists_unblocked_ray_in_tri D hdisj ht.huv _ r₂ c₂ c₂ d₂ hc₂d₂ (Or.inl rfl) hr₂c₂d₂
          hr₂_lh (hlh hc₂u hc₂v (ht.hsub hc₂_tri)) hnc₂ hmr₂ le_rfl with ⟨w', hw'T, h1, h2, h3⟩
      exact hmin_contra w' h1 h2 h3 (ht.hsub (htri_a1c1 ▸
        triSet_subset_of_vertices hnc₂ (htri_a1c1 ▸ mid_mem_closedTri ht.hΔ.le)
          (htri_a1c1 ▸ hr₂_tri0) (htri_a1c1 ▸ hc₂_tri) hw'T))
        (hne_uv w' h1).1 (hne_uv w' h1).2 (fun h => not_c_mem_triSet_of_sub hnc_a0w hnc₂
          (htri_a1c1 ▸ hr₂_tri0) (htri_a1c1 ▸ hc₂_tri)
          (not_eq_zpos_of_mem_openSegC D hx₂y₂ hr₂xy w) (fun heq => hc₂w (zpos_inj D.inj heq))
          (h ▸ hw'T))
    · push Not at h_in_S0
      have memS0 {y : V} (hy : p y ∈ closedTri a₁ m c₁ \ {a₁, m, c₁}) : y ∈ S0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ht.sdiff_ne hy).1, (ht.sdiff_ne hy).2.1,
          (ht.sdiff_ne hy).2.2, hy.1⟩
      exact (ht.ray_cross_has_vertex hdisj hz0_tri hz0u hz0v hz0w hx₂y₂ hr₂mz hr₂xy hr₂_lh
        hm_nc).elim (fun h => h_in_S0.1 (memS0 h)) (fun h => h_in_S0.2 (memS0 h))
  · push Not at hex
    exact hmin_contra z₀ hz0_lh hno_v_z0 hex (ht.hsub hz0_tri) hz0u hz0v hz0w

/-- In a maximal crossing-free drawing, every directed edge `(u, v)` with a vertex strictly in its
left half-plane bounds a left empty triangle `(u, v, w)`. -/
public theorem exists_adj_in_leftHalf [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) {u v w₀ : V} (huv : H.Adj u v)
    (hw₀ : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    ∃ w : V, IsLeftEmptyTri (zpos D.pos) H u v w := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  let good : Finset V := Finset.univ.filter fun w : V =>
    0 < zcross (p v - p u) (p w - p u) ∧ (∀ z : V, p z ∉ openSegC m (p w)) ∧
      ∀ c d : V, H.Adj c d → Disjoint (openSegC m (p w)) (openSegC (p c) (p d))
  let S (w : V) : Finset V := Finset.univ.filter fun z : V =>
    z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ p z ∈ closedTri (p u) (p v) (p w)
  have hgood_ne : good.Nonempty :=
    let ⟨w, h1, h2, h3⟩ := exists_unblocked_ray_from_mid D hmcf.disjoint huv hw₀
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  rcases Finset.exists_min_image good (fun w => (S w).card) hgood_ne with ⟨w, hwg, hmin⟩
  obtain ⟨hw_lh, hw_nov, hw_disj⟩ := (Finset.mem_filter.mp hwg).2
  have hwu : w ≠ u := fun h => by simp [h] at hw_lh
  have hwv : w ≠ v := fun h => by simp [h] at hw_lh
  have hhalf_lt (w' : V) (hw'_lh : 0 < zcross (p v - p u) (p w' - p u))
      (hw'_nov : ∀ y : V, p y ∉ openSegC m (p w'))
      (hw'_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (p w')) (openSegC (p c) (p d)))
      (hw'tri : p w' ∈ closedTri (p u) (p v) (p w)) (hw'u : w' ≠ u) (hw'v : w' ≠ v)
      (hw'w : w' ≠ w) : False := by
    have htri_eq : triSet (p u) (p v) (p w) = closedTri (p u) (p v) (p w) := ite_eq_left hw_lh.le
    have hsub := closedTri_subset_of_vertices hw'_lh (left_mem_closedTri hw_lh.le)
      (mid_mem_closedTri hw_lh.le) hw'tri
    have hnotw : p w ∉ closedTri (p u) (p v) (p w') :=
      (ite_eq_left hw'_lh.le : triSet (p u) (p v) (p w') = _) ▸
        not_c_mem_triSet_of_sub hw_lh.ne' hw'_lh.ne' (htri_eq ▸ mid_mem_closedTri hw_lh.le)
          (htri_eq ▸ hw'tri) (fun h => hwv (zpos_inj D.inj h.symm))
          (fun h => hw'w (zpos_inj D.inj h))
    exact (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz =>
      let ⟨h1, h2, _, h4⟩ := (Finset.mem_filter.mp hz).2
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, fun hzw => hnotw (hzw ▸ h4), hsub h4⟩).mpr
      ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'u, hw'v, hw'w, hw'tri⟩, by simp⟩)).not_ge
      (hmin w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_lh, hw'_nov, hw'_disj⟩))
  have hposL : 0 < zcross (m - p u) (p w - p u) := by
    rw [zcross_mid_left]
    linarith only [hw_lh]
  have hposR : 0 < zcross (m - p w) (p v - p w) := by
    rw [zcross_tri_rot (p v) (p w) m, zcross_tri_rot m (p v) (p w), zcross_mid_right]
    linarith only [hw_lh]
  have hm_seg := midC_mem_openSegC (p u) (p v)
  have hm_tri_w : midC (p u) (p v) ∈ closedTri (p u) (p v) (p w) :=
    let ⟨_, ht0, ht1, hm_eq⟩ := hm_seg
    hm_eq ▸ closedTri_convex (left_mem_closedTri hw_lh.le) (mid_mem_closedTri hw_lh.le)
      ht0.le ht1.le
  have htL : HalfTri D u v w u (p u) (p w) := ⟨huv, hw_lh, hw_nov, hw_disj, hposL,
    Or.inl ⟨rfl, rfl, rfl⟩,
    closedTri_subset_of_vertices hposL (left_mem_closedTri hw_lh.le) hm_tri_w
      (right_mem_closedTri hw_lh.le),
    fun z => ⟨fun hz => zpos_notMem_openSegC_of_adj D huv z (openSegC_left_sub hm_seg hz),
      hw_nov z⟩⟩
  have htR : HalfTri D u v w v (p w) (p v) := ⟨huv, hw_lh, hw_nov, hw_disj, hposR,
    Or.inr ⟨rfl, rfl, rfl⟩,
    closedTri_subset_of_vertices hposR (right_mem_closedTri hw_lh.le) hm_tri_w
      (mid_mem_closedTri hw_lh.le),
    fun z => ⟨fun hz => hw_nov z (openSegC_symm _ _ ▸ hz), fun hz =>
      zpos_notMem_openSegC_of_adj D huv z (openSegC_symm _ _ ▸
        openSegC_left_sub (openSegC_symm _ _ ▸ hm_seg) (openSegC_symm _ _ ▸ hz))⟩⟩
  have hempty (z : V) (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w)
      (hztri : p z ∈ closedTri (p u) (p v) (p w)) : False := by
    have htri_w : triSet (p u) (p v) (p w) = closedTri (p u) (p v) (p w) := ite_eq_left hw_lh.le
    rcases triSet_split_mid (u := p u) (v := p v) (w := p w) (m := m) rfl
        (htri_w.symm ▸ hztri) with hzL | hzR
    · exact htL.empty hmcf.disjoint hhalf_lt hzu hzv hzw
        ((ite_eq_left hposL.le : triSet (p u) m (p w) = _) ▸ hzL)
    · exact htR.empty hmcf.disjoint hhalf_lt hzu hzv hzw (htR.triSet_eq.2 ▸ hzR)
  exact ⟨w, ⟨hw_lh, htL.adj_side hmcf hwu hwv hempty, htR.adj_side hmcf hwu hwv hempty, hempty⟩⟩

/-- No neighbor `v'` of `u` can lie strictly inside the sector between `(u, v)` and the left
empty-triangle edge `(u, w)`. -/
public theorem no_neighbor_between_of_leftTri (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w v' : V} (hw : IsLeftEmptyTri (zpos D.pos) H u v w)
    (hadj : H.Adj u v')
    (h1 : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos v' - zpos D.pos u))
    (h2 : 0 < zcross (zpos D.pos v' - zpos D.pos u) (zpos D.pos w - zpos D.pos u)) :
    False := by
  let p := zpos D.pos
  have hv'v : v' ≠ v := fun h => by simp [h] at h1
  have hv'w : v' ≠ w := fun h => by simp [h] at h2
  have hbC : 0 < baryC (p u) (p v) (p w) (p v') :=
    (mul_pos_iff_of_pos_right hw.pos_area).mp
      ((baryC_mul (p u) (p v) (p w) (p v') hw.pos_area.ne').symm ▸ h1)
  have hbB : 0 < baryB (p u) (p v) (p w) (p v') := by
    refine (mul_pos_iff_of_pos_right hw.pos_area).mp ?_
    rw [baryB_mul (p u) (p v) (p w) (p v') hw.pos_area.ne']
    have hrot : zcross (p u - p w) (p v' - p w) = zcross (p v' - p u) (p w - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]
      ring
    linarith only [h2, hrot]
  have hbA : baryA (p u) (p v) (p w) (p v') < 0 := by_contra fun hge =>
    hw.empty v' hadj.ne' hv'v hv'w
      ((mem_closedTri_iff_bary hw.pos_area).mpr ⟨not_lt.mp hge, hbB.le, hbC.le⟩)
  have hsum_gt : 1 < baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v') := by
    dsimp only [baryA] at hbA
    linarith only [hbA]
  have hden : 0 < baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v') := by
    linarith only [hsum_gt]
  let S := baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v')
  let t := 1 / S
  let s := baryC (p u) (p v) (p w) (p v') / S
  have hq_eq : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' =
      ((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p w := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hden.ne')
    have h1t : (S : ℂ) * ((1 - t : ℝ) : ℂ) = ((S - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [t]
      rw [mul_sub, mul_one, mul_one_div_cancel hden.ne']
    have hst : (S : ℂ) * (t : ℂ) = 1 := by
      dsimp only [t]
      rw [← Complex.ofReal_mul, one_div, mul_inv_cancel₀ hden.ne', Complex.ofReal_one]
    have h1s : (S : ℂ) * ((1 - s : ℝ) : ℂ) = (baryB (p u) (p v) (p w) (p v') : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [s, S]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hden.ne']
      ring
    have hss : (S : ℂ) * (s : ℂ) = (baryC (p u) (p v) (p w) (p v') : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hden.ne']
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1t, hst, h1s, hss,
      one_mul]
    nth_rw 1 [bary_repr hw.pos_area.ne' (p v')]
    dsimp only [S, baryA]
    push_cast
    ring
  have hqu : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' ∈ openSegC (p u) (p v') :=
    ⟨t, div_pos one_pos hden, (div_lt_one hden).mpr hsum_gt, rfl⟩
  have hqv : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' ∈ openSegC (p v) (p w) :=
    ⟨s, div_pos hbC hden, (div_lt_one hden).mpr (by linarith only [hbB]), hq_eq⟩
  have hsne : s(u, v') ≠ s(v, w) := by
    have huv_ne : u ≠ v := fun h => by simp [h, zcross_zero_left] at h1
    simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
    exact ⟨fun h _ => huv_ne h, fun h _ => hw.adj_uw.ne h⟩
  exact Set.disjoint_left.mp (openSegC_disjoint_of_adj D hdisj hadj hw.adj_vw hsne) hqu hqv

/-- In a crossing-free drawing, at most one vertex forms a left empty triangle with `(u, v)`. -/
public theorem exists_adj_in_leftHalf_unique (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w₁ w₂ : V} (huv : H.Adj u v)
    (hw₁ : IsLeftEmptyTri (zpos D.pos) H u v w₁)
    (hw₂ : IsLeftEmptyTri (zpos D.pos) H u v w₂) :
    w₁ = w₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  rcases lt_trichotomy (zcross (p w₁ - p u) (p w₂ - p u)) 0 with hlt | heq | hgt
  · exact (no_neighbor_between_of_leftTri D hdisj hw₁ hw₂.adj_uw hw₂.pos_area (by
      rw [zcross_antisymm]
      linarith only [hlt])).elim
  · have hd₀ : p v - p u ≠ 0 := sub_ne_zero.mpr fun h => huv.ne' (hp_inj h)
    have hw1_ne : p w₁ - p u ≠ 0 := sub_ne_zero.mpr fun h => hw₁.adj_uw.ne' (hp_inj h)
    have hw2_ne : p w₂ - p u ≠ 0 := sub_ne_zero.mpr fun h => hw₂.adj_uw.ne' (hp_inj h)
    have hlt_pi {w : V} (hw_ne : p w - p u ≠ 0) (hw_pos : 0 < zcross (p v - p u) (p w - p u)) :
        dirAngle (p v - p u) (p w - p u) < Real.pi := by
      rw [dirAngle_eq_angle_of_nonneg hd₀ hw_ne hw_pos.le,
        angle_eq_arg_div hd₀ hw_ne hw_pos.le, Complex.arg_lt_pi_iff]
      exact Or.inr <| (zcross_div hd₀).symm ▸
        (div_pos hw_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hd₀))).ne'
    have hda_eq : dirAngle (p v - p u) (p w₁ - p u) = dirAngle (p v - p u) (p w₂ - p u) :=
      le_antisymm
        (dirAngle_le_of_zcross_nonneg hd₀ hw1_ne hw2_ne (hlt_pi hw1_ne hw₁.pos_area) heq.symm.le)
        (dirAngle_le_of_zcross_nonneg hd₀ hw2_ne hw1_ne (hlt_pi hw2_ne hw₂.pos_area)
          (by rw [zcross_antisymm, heq, neg_zero]))
    exact neighbor_dirAngle_inj D hd₀ hw₁.adj_uw hw₂.adj_uw hda_eq
  · exact (no_neighbor_between_of_leftTri D hdisj hw₂ hw₁.adj_uw hw₁.pos_area hgt).elim

end LeftEmptyTriangle

end Cslib.Incidence.PlanarEuler
