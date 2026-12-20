/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.LeftTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Hull Boundary Cycle and Fan Triangulation Coverage

Constructs the counter-clockwise convex hull boundary cycle `IsHullCycle` of a noncollinear
maximal crossing-free straight-line drawing, proves angular monotonicity of hull vertices around
`v 0`, shows that the fan triangles `(v 0, v (j + 1), v (j + 2))` cover all vertices, and proves
that no non-arc vertex can lie collinearly between the endpoints of a collinear hull arc.

## Main definitions

* `Cslib.Incidence.PlanarEuler.IsHullEdge`: `Prop`-valued structure for a directed edge `(u, v)`
  whose closed left half-plane contains every vertex.
* `Cslib.Incidence.PlanarEuler.IsHullCycle`: `Prop`-valued structure packaging a counter-clockwise
  boundary cycle `v : Fin (r + 3) → V` of hull edges in `H`.

## Main results

* `Cslib.Incidence.PlanarEuler.exists_hullCycle`: every noncollinear maximal crossing-free drawing
  on `n ≥ 3` vertices has an `IsHullCycle`.
* `Cslib.Incidence.PlanarEuler.hullCycle_mono`: directional angles of `v 1, …, v (r + 2)` from
  `v 0` are nondecreasing.
* `Cslib.Incidence.PlanarEuler.mem_hullFanTri_of_cycle`: every vertex lies in at least one fan
  triangle `(v 0, v (j + 1), v (j + 2))`.
* `Cslib.Incidence.PlanarEuler.hullArc_notMem`: no vertex off a collinear hull arc lies between
  its endpoints along the supporting line.

## Implementation notes

* Packaging hull edges (`IsHullEdge`) and boundary cycles (`IsHullCycle`) as `Prop`-valued
  structures keeps downstream signatures in `HullAngleSum` and `PlanarEuler` concise and free of
  positional projection chains.
-/

namespace Cslib.Incidence.PlanarEuler

/-- Directed edge `(u, v)` on the convex hull boundary: `u ≠ v` and every vertex lies in the closed
left half-plane of `(u, v)`. -/
public structure IsHullEdge {V : Type*} (p : V → ℂ) (u v : V) : Prop where
  /-- Endpoints of a hull edge are distinct. -/
  ne : u ≠ v
  /-- Every vertex lies on or to the left of the directed edge `(u, v)`. -/
  nonneg_zcross : ∀ z : V, 0 ≤ zcross (p v - p u) (p z - p u)

/-- Counter-clockwise convex-hull boundary cycle `v : Fin (r + 3) → V` of a drawing `D`. -/
public structure IsHullCycle {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {r : ℕ} (v : Fin (r + 3) → V) : Prop where
  /-- Hull cycle vertices are pairwise distinct. -/
  inj : Function.Injective v
  /-- Every consecutive pair `(v k, v (k + 1))` is a hull edge. -/
  hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1))
  /-- Every consecutive pair `(v k, v (k + 1))` is an edge of `H`. -/
  adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1))
  /-- Every vertex `z ≠ v 0` has directional angle `< π` from edge `(v 0, v 1)`. -/
  start_lt_pi : ∀ z : V, z ≠ v 0 →
    dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0)) (zpos D.pos z - zpos D.pos (v 0)) < Real.pi
  /-- Every consecutive turn angle along the hull cycle is strictly less than `π`. -/
  turn_lt_pi : ∀ k : Fin (r + 3),
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
      (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi

/-! ### Constructing the convex hull cycle -/

section HullConstruction

variable {V : Type*} {H : SimpleGraph V}

private theorem adj_of_hull_seg_empty (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    {u w : V} (huw : u ≠ w)
    (hleft : ∀ z : V, 0 ≤ zcross (zpos D.pos w - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hnobet : ∀ z : V, zpos D.pos z ∉ openSegC (zpos D.pos u) (zpos D.pos w)) :
    H.Adj u w := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  by_contra hnadj
  rcases hmcf.maximal u w huw hnadj with ⟨z, _, _, hzseg⟩ | ⟨a, b, hab, hnd⟩
  · exact hnobet z ((zpos_mem_openSegC_iff D.pos u w z).mpr hzseg)
  · rcases exists_mem_openSegC_of_not_disjoint D hnd with ⟨q, hquw, hqab⟩
    have ⟨ha_col, hb_col⟩ :
        zcross (p w - p u) (p a - p u) = 0 ∧ zcross (p w - p u) (p b - p u) = 0 := by
      rcases hqab with ⟨s, hs0, hs1, hqs⟩
      have hlin := zcross_sub_combo (p u) (p w - p u) (p a) (p b) s
      rw [← hqs, zcross_of_mem_openSegC hquw] at hlin
      have ha0 := mul_nonneg (sub_nonneg.mpr hs1.le) (hleft a)
      have hb0 := mul_nonneg hs0.le (hleft b)
      exact ⟨(mul_eq_zero.mp (by linarith only [hlin, ha0, hb0])).resolve_left
          (sub_ne_zero.mpr hs1.ne'),
        (mul_eq_zero.mp (by linarith only [hlin, ha0, hb0])).resolve_left hs0.ne'⟩
    have hne_pair : ¬ ((p u = p a ∧ p w = p b) ∨ (p u = p b ∧ p w = p a)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnadj (hp_inj h1 ▸ hp_inj h2 ▸ hab)
      · exact hnadj (hp_inj h1 ▸ hp_inj h2 ▸ hab.symm)
    rcases mem_openSegC_or_of_collinear_inter (fun h => huw (hp_inj h))
        (fun h => hab.ne (hp_inj h)) hne_pair ha_col hb_col ⟨q, hquw, hqab⟩ with h | h | h | h
    · exact hnobet a h
    · exact hnobet b h
    · exact zpos_notMem_openSegC_of_adj D hab u h
    · exact zpos_notMem_openSegC_of_adj D hab w h

private theorem exists_hullStep_from_ray [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) (v : V) (d₀ : ℂ) (hd₀ : d₀ ≠ 0)
    (hdir_le_pi : ∀ z : V, z ≠ v → dirAngle d₀ (zpos D.pos z - zpos D.pos v) ≤ Real.pi)
    (z₀ : V) (hz₀_v : z₀ ≠ v)
    (hz₀_lt_pi : dirAngle d₀ (zpos D.pos z₀ - zpos D.pos v) < Real.pi) :
    ∃ w : V, IsHullEdge (zpos D.pos) v w ∧ H.Adj v w ∧
      dirAngle d₀ (zpos D.pos w - zpos D.pos v) < Real.pi ∧
      ∀ z : V, z ≠ v →
        dirAngle d₀ (zpos D.pos w - zpos D.pos v) ≤ dirAngle d₀ (zpos D.pos z - zpos D.pos v) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let S₀ : Finset V := Finset.univ.erase v
  rcases Finset.exists_min_image S₀ (fun x => dirAngle d₀ (p x - p v))
      ⟨z₀, Finset.mem_erase.mpr ⟨hz₀_v, Finset.mem_univ _⟩⟩ with ⟨m₁, hm1_S0, hm1_min⟩
  let S₁ : Finset V := S₀.filter fun x => dirAngle d₀ (p x - p v) = dirAngle d₀ (p m₁ - p v)
  rcases Finset.exists_min_image S₁ (fun x => Complex.normSq (p x - p v))
      ⟨m₁, Finset.mem_filter.mpr ⟨hm1_S0, rfl⟩⟩ with ⟨w, hw_S1, hw_min⟩
  obtain ⟨hw_S0, hw_ang_eq⟩ := Finset.mem_filter.mp hw_S1
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_S0).1
  have hw_dir (z : V) (hzv : z ≠ v) :
      dirAngle d₀ (p w - p v) ≤ dirAngle d₀ (p z - p v) :=
    hw_ang_eq ▸ hm1_min z (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩)
  have hleft (z : V) : 0 ≤ zcross (p w - p v) (p z - p v) := by
    by_cases hzv : z = v
    · simp [hzv]
    · exact zcross_nonneg_of_dirAngle_le hd₀ (sub_ne_zero.mpr fun h => hwv (hp_inj h))
        (sub_ne_zero.mpr fun h => hzv (hp_inj h)) (hw_dir z hzv) (hdir_le_pi z hzv)
  have hnobet : ∀ z : V, p z ∉ openSegC (p v) (p w) := by
    intro z ⟨t, ht0, ht1, hz_eq⟩
    have hzv : z ≠ v := by
      intro h
      rw [h] at hz_eq
      exact left_notMem_openSegC (fun heq => hwv (hp_inj heq.symm)) ⟨t, ht0, ht1, hz_eq⟩
    have hsub := openSegC_sub_left hz_eq
    have hzS1 : z ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩,
        (by rw [hsub, dirAngle_real_mul ht0] : dirAngle d₀ (p z - p v) = _).trans hw_ang_eq⟩
    have hns : Complex.normSq (p z - p v) = t ^ 2 * Complex.normSq (p w - p v) := by
      rw [hsub, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have hpos_ns := Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => hwv (hp_inj h))
    exact ((hns ▸ (mul_lt_mul_of_pos_right (pow_lt_one₀ ht0.le ht1 two_ne_zero) hpos_ns).trans_eq
      (one_mul _))).not_ge (hw_min z hzS1)
  exact ⟨w, ⟨hwv.symm, hleft⟩, adj_of_hull_seg_empty D hmcf hwv.symm hleft hnobet,
    lt_of_le_of_lt (hw_dir z₀ hz₀_v) hz₀_lt_pi, hw_dir⟩

private theorem exists_hullStart [Fintype V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) (hn : 3 ≤ Fintype.card V) :
    ∃ v₀ v₁ : V, IsHullEdge (zpos D.pos) v₀ v₁ ∧ H.Adj v₀ v₁ ∧
      (∀ z : V, z ≠ v₀ → dirAngle (zpos D.pos v₁ - zpos D.pos v₀)
        (zpos D.pos z - zpos D.pos v₀) < Real.pi) := by
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  -- Choose the lexicographically lowest-then-leftmost vertex `v₀` so all rays lie in `[0, π)`.
  rcases Finset.exists_min_image (Finset.univ : Finset V) (fun x => (p x).im)
      (Finset.card_pos.mp (by
        rw [Finset.card_univ]
        omega)) with ⟨ymin_v, _, hymin⟩
  let bottom : Finset V := Finset.univ.filter fun x => (p x).im = (p ymin_v).im
  rcases Finset.exists_min_image bottom (fun x => (p x).re)
      ⟨ymin_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ with ⟨v₀, hv0_bot, hv0_re⟩
  have hv0_im_eq : (p v₀).im = (p ymin_v).im := (Finset.mem_filter.mp hv0_bot).2
  have hv0_min (z : V) : (p v₀).im ≤ (p z).im ∧ ((p v₀).im = (p z).im → (p v₀).re ≤ (p z).re) :=
    ⟨hv0_im_eq ▸ hymin z (Finset.mem_univ _), fun him =>
      hv0_re z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_im_eq ▸ him.symm⟩)⟩
  have hS0_ne : (Finset.univ.erase v₀).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega)
  have hdir_Ico (z : V) (_ : z ≠ v₀) : dirAngle (1 : ℂ) (p z - p v₀) ∈ Set.Ico 0 Real.pi := by
    have hm := hv0_min z
    have hnn : 0 ≤ Complex.arg ((p z - p v₀) / (1 : ℂ)) := Complex.arg_nonneg_iff.mpr (by
      rw [div_one, Complex.sub_im]
      exact sub_nonneg.mpr hm.1)
    have hlt_pi : Complex.arg ((p z - p v₀) / (1 : ℂ)) < Real.pi := by
      rw [div_one, Complex.arg_lt_pi_iff, Complex.sub_re, Complex.sub_im]
      exact if h : (p z).im = (p v₀).im then Or.inl (sub_nonneg.mpr (hm.2 h.symm))
        else Or.inr (sub_ne_zero.mpr h)
    rw [dirAngle, ite_eq_left hnn]
    exact ⟨hnn, hlt_pi⟩
  let z₀ := hS0_ne.choose
  have hz₀_v : z₀ ≠ v₀ := (Finset.mem_erase.mp hS0_ne.choose_spec).1
  rcases exists_hullStep_from_ray D hmcf v₀ 1 one_ne_zero
      (fun z hzv => (hdir_Ico z hzv).2.le) z₀ hz₀_v (hdir_Ico z₀ hz₀_v).2 with
    ⟨v₁, hv1_hull, hadj, _, hv1_dir⟩
  refine ⟨v₀, v₁, hv1_hull, hadj, fun z hzv => ?_⟩
  have hd1 : p v₁ - p v₀ ≠ 0 := sub_ne_zero.mpr fun h => hv1_hull.ne.symm (hp_inj h)
  have hdz : p z - p v₀ ≠ 0 := sub_ne_zero.mpr fun h => hzv (hp_inj h)
  rw [dirAngle_eq_angle_of_nonneg hd1 hdz (hv1_hull.nonneg_zcross z),
    angle_eq_arg_div hd1 hdz (hv1_hull.nonneg_zcross z), Complex.arg_lt_pi_iff]
  by_cases him0 : ((p z - p v₀) / (p v₁ - p v₀)).im = 0
  · left
    rw [zcross_div hd1] at him0
    have hzc0 : zcross (p v₁ - p v₀) (p z - p v₀) = 0 :=
      (div_eq_zero_iff.mp him0).resolve_right (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hd1)).ne'
    have harg_z : dirAngle (1 : ℂ) (p z - p v₀) = dirAngle (1 : ℂ) (p v₁ - p v₀) :=
      le_antisymm (dirAngle_le_of_zcross_nonneg one_ne_zero hdz hd1 (hdir_Ico z hzv).2
        (by rw [zcross_antisymm, hzc0, neg_zero])) (hv1_dir z hzv)
    obtain ⟨r, hr, hvec⟩ := exists_pos_scale_of_dirAngle_eq one_ne_zero hd1 hdz harg_z
    rw [hvec, mul_div_cancel_right₀ _ hd1, Complex.ofReal_re]
    exact hr.le
  · exact Or.inr him0

private theorem exists_hullNext [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v : V} (hhull : IsHullEdge (zpos D.pos) u v) :
    ∃ w : V, IsHullEdge (zpos D.pos) v w ∧ H.Adj v w ∧
      dirAngle (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos v) < Real.pi := by
  have := Fintype.ofFinite V
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hduv : p v - p u ≠ 0 := sub_ne_zero.mpr fun h => hhull.ne (hp_inj h).symm
  have hshift (z : V) : zcross (p v - p u) (p z - p v) = zcross (p v - p u) (p z - p u) := by
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring
  have hleft_v (z : V) : 0 ≤ zcross (p v - p u) (p z - p v) :=
    hshift z ▸ hhull.nonneg_zcross z
  have hdir_le (z : V) (hzv : z ≠ v) : dirAngle (p v - p u) (p z - p v) ≤ Real.pi := by
    rw [dirAngle_eq_angle_of_nonneg hduv (sub_ne_zero.mpr fun h => hzv (hp_inj h)) (hleft_v z)]
    exact InnerProductGeometry.angle_le_pi _ _
  rcases zcross_noncollinear_left D hnoncol hhull.ne hhull.nonneg_zcross with ⟨z₀, hz₀⟩
  have hz₀_v : z₀ ≠ v := fun h => by simp [h] at hz₀
  have hz₀_lt_pi : dirAngle (p v - p u) (p z₀ - p v) < Real.pi := by
    have hdz : p z₀ - p v ≠ 0 := sub_ne_zero.mpr fun h => hz₀_v (hp_inj h)
    rw [dirAngle_eq_angle_of_nonneg hduv hdz (hleft_v z₀),
      angle_eq_arg_div hduv hdz (hleft_v z₀), Complex.arg_lt_pi_iff]
    refine Or.inr ?_
    rw [zcross_div hduv, hshift z₀]
    exact (div_pos hz₀ (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hduv))).ne'
  rcases exists_hullStep_from_ray D hmcf v (p v - p u) hduv hdir_le z₀ hz₀_v hz₀_lt_pi with
    ⟨w, hw_hull, hadj, hw_lt_pi, _⟩
  exact ⟨w, hw_hull, hadj, hw_lt_pi⟩

private theorem exists_pos_scale_of_zcross_nonneg {a₁ a₂ z₀ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hz12 : 0 ≤ zcross a₁ a₂) (hz21 : 0 ≤ zcross a₂ a₁) (hz0_ne : zcross a₁ z₀ ≠ 0)
    (hz0_prod : 0 ≤ zcross a₁ z₀ * zcross a₂ z₀) :
    ∃ t : ℝ, 0 < t ∧ a₂ = (t : ℂ) * a₁ := by
  have hzc0 : zcross a₁ a₂ = 0 := by
    linarith only [hz12, hz21, zcross_antisymm a₁ a₂]
  let t := (a₂ / a₁).re
  have hdiv_eq : a₂ / a₁ = (t : ℂ) :=
    Complex.ext rfl (by rw [zcross_div ha₁, hzc0, zero_div, Complex.ofReal_im])
  have hvec : a₂ = (t : ℂ) * a₁ := by rw [← hdiv_eq, div_mul_cancel₀ _ ha₁]
  have ht_ne : t ≠ 0 := fun h => ha₂ (by rw [hvec, h, Complex.ofReal_zero, zero_mul])
  rcases lt_or_gt_of_ne ht_ne with htneg | htpos
  · rw [hvec, zcross_real_mul_left, mul_left_comm, ← sq] at hz0_prod
    exact ((mul_neg_of_neg_of_pos htneg (sq_pos_of_ne_zero hz0_ne)).not_ge hz0_prod).elim
  · exact ⟨t, htpos, hvec⟩

/-- In a noncollinear drawing, at most one outgoing adjacent hull edge leaves any vertex `u`. -/
public theorem adj_eq_of_isHullEdge_eq_fst (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u w₁ w₂ : V} (hw₁ : IsHullEdge (zpos D.pos) u w₁) (hw₂ : IsHullEdge (zpos D.pos) u w₂)
    (hadj1 : H.Adj u w₁) (hadj2 : H.Adj u w₂) :
    w₁ = w₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hd1 : p w₁ - p u ≠ 0 := sub_ne_zero.mpr fun h => hw₁.ne (hp_inj h).symm
  have hd2 : p w₂ - p u ≠ 0 := sub_ne_zero.mpr fun h => hw₂.ne (hp_inj h).symm
  rcases zcross_noncollinear_left D hnoncol hw₁.ne hw₁.nonneg_zcross with ⟨z₀, hz₀⟩
  obtain ⟨t, htpos, hvec⟩ := exists_pos_scale_of_zcross_nonneg hd1 hd2 (hw₁.nonneg_zcross w₂)
    (hw₂.nonneg_zcross w₁) hz₀.ne' (mul_nonneg (hw₁.nonneg_zcross z₀) (hw₂.nonneg_zcross z₀))
  exact neighbor_dirAngle_inj D hd1 hadj1 hadj2 (by rw [hvec, dirAngle_real_mul htpos])

private theorem adj_eq_of_isHullEdge_eq_snd (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u₁ u₂ v : V} (hu₁ : IsHullEdge (zpos D.pos) u₁ v) (hu₂ : IsHullEdge (zpos D.pos) u₂ v)
    (hadj1 : H.Adj u₁ v) (hadj2 : H.Adj u₂ v) :
    u₁ = u₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hd1 : p u₁ - p v ≠ 0 := sub_ne_zero.mpr fun h => hu₁.ne (hp_inj h)
  have hd2 : p u₂ - p v ≠ 0 := sub_ne_zero.mpr fun h => hu₂.ne (hp_inj h)
  have hz12 : 0 ≤ zcross (p u₁ - p v) (p u₂ - p v) :=
    zcross_tri_rot (p u₂) (p v) (p u₁) ▸ hu₂.nonneg_zcross u₁
  have hz21 : 0 ≤ zcross (p u₂ - p v) (p u₁ - p v) :=
    zcross_tri_rot (p u₁) (p v) (p u₂) ▸ hu₁.nonneg_zcross u₂
  rcases zcross_noncollinear_left D hnoncol hu₁.ne hu₁.nonneg_zcross with ⟨z₀, hz₀⟩
  have hz1_neg : zcross (p u₁ - p v) (p z₀ - p v) < 0 := by
    rw [zcross_antisymm, zcross_tri_rot (p u₁) (p v) (p z₀)]
    linarith only [hz₀]
  have hz2_np : zcross (p u₂ - p v) (p z₀ - p v) ≤ 0 := by
    rw [zcross_antisymm, zcross_tri_rot (p u₂) (p v) (p z₀)]
    linarith only [hu₂.nonneg_zcross z₀]
  obtain ⟨t, htpos, hvec⟩ := exists_pos_scale_of_zcross_nonneg hd1 hd2 hz12 hz21 hz1_neg.ne
    (mul_nonneg_of_nonpos_of_nonpos hz1_neg.le hz2_np)
  exact neighbor_dirAngle_inj D hd1 hadj1.symm hadj2.symm (by rw [hvec, dirAngle_real_mul htpos])

private theorem exists_period_of_orbit {α : Type*} [Finite α] (f : α → α) (step : ℕ → α)
    (hstep : ∀ k : ℕ, step (k + 1) = f (step k))
    (hinj : ∀ {i j : ℕ}, step (i + 1) = step (j + 1) → step i = step j) :
    ∃ h : ℕ, 0 < h ∧ step h = step 0 ∧ (∀ m : ℕ, step (m % h) = step m) ∧
      (∀ i j : ℕ, i < h → j < h → step i = step j → i = j) := by
  have := Fintype.ofFinite α
  classical
  have shift_eq_of_lt : ∀ {i j : ℕ}, i < j → step i = step j → step (j - i) = step 0 := by
    intro i j _ heq
    have hshift : ∀ m : ℕ, m ≤ i → step (i - m) = step (j - m) := by
      intro m
      induction m with
      | zero => exact fun _ => heq
      | succ m ih =>
        intro hm
        have heq_m := ih (by omega)
        rw [show i - m = i - (m + 1) + 1 by omega, show j - m = j - (m + 1) + 1 by omega] at heq_m
        exact hinj heq_m
    exact (Nat.sub_self i ▸ hshift i le_rfl).symm
  have hex_rep : ∃ d : ℕ, 0 < d ∧ step d = step 0 := by
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card α + 1) => step i.val)
        (by simp) with ⟨a, b, hab, heq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact ⟨b.val - a.val, by omega, shift_eq_of_lt hlt heq⟩
    · exact ⟨a.val - b.val, by omega, shift_eq_of_lt hlt heq.symm⟩
  let h := Nat.find hex_rep
  obtain ⟨hh_pos, hh_eq⟩ := Nat.find_spec hex_rep
  have hadd : ∀ t : ℕ, step (h + t) = step t := fun t => by
    induction t with
    | zero => exact hh_eq
    | succ t ih => rw [← add_assoc, hstep, hstep, ih]
  have hstep_mod (m : ℕ) : step (m % h) = step m := by
    have hmul : ∀ q : ℕ, step (q * h + m % h) = step (m % h) := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, add_assoc, add_comm h _, ← add_assoc, add_comm _ h, hadd, ih]
    have hm := hmul (m / h)
    rw [mul_comm _ h, Nat.div_add_mod] at hm
    exact hm.symm
  refine ⟨h, hh_pos, hh_eq, hstep_mod, fun i j hi hj heq => by_contra fun hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Nat.find_min hex_rep (by omega) ⟨by omega, shift_eq_of_lt hlt heq⟩
  · exact Nat.find_min hex_rep (by omega) ⟨by omega, shift_eq_of_lt hlt heq.symm⟩

/-- Modular increment on `Fin (r + 3)` without wraparound when `m + 1 < r + 3`. -/
public theorem fin_mk_add_one {r m : ℕ} (hm : m + 1 < r + 3) :
    (⟨m, by omega⟩ : Fin (r + 3)) + 1 = ⟨m + 1, hm⟩ :=
  Fin.ext (by
    change (m + (1 : Fin (r + 3)).val) % (r + 3) = m + 1
    rw [Fin.val_one]
    exact Nat.mod_eq_of_lt hm)

/-- Modular decrement on `Fin (r + 3)` without wraparound when `m + 1 < r + 3`. -/
public theorem fin_mk_sub_one {r m : ℕ} (hm : m + 1 < r + 3) :
    (⟨m + 1, hm⟩ : Fin (r + 3)) - 1 = ⟨m, by omega⟩ :=
  sub_eq_iff_eq_add.mpr (fin_mk_add_one hm).symm

/-- Wrapping around from the last index `r + 2` in `Fin (r + 3)` returns `0`. -/
public theorem hull_lastIdx_add_one (r : ℕ) : (⟨r + 2, by omega⟩ : Fin (r + 3)) + 1 = 0 :=
  Fin.ext (by
    change (r + 2 + 1) % (r + 3) = 0
    simp only [Nat.mod_self])

/-- Every noncollinear maximal crossing-free straight-line drawing admits a
counter-clockwise convex-hull boundary cycle `IsHullCycle D v`. -/
public theorem exists_hullCycle [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0) :
    ∃ (r : ℕ) (v : Fin (r + 3) → V), IsHullCycle D v := by
  have := Fintype.ofFinite V
  classical
  have hn : 3 ≤ Fintype.card V := by
    have ⟨a, b, c, hne⟩ :
        ∃ a b c : V, cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) ≠ 0 := by
      simpa using hnoncol
    have hab : a ≠ b := fun h => hne (h ▸ by simp [sub2, cross2])
    have hac : a ≠ c := fun h => hne (h ▸ by simp [sub2, cross2])
    have hbc : b ≠ c := fun h => hne (h ▸ by simp [sub2, cross2, mul_comm])
    simpa [hab, hac, hbc] using Finset.card_le_univ ({a, b, c} : Finset V)
  let p := zpos D.pos
  rcases exists_hullStart D hmcf hn with ⟨v₀, v₁, hv01_hull, hv01_adj, hv0_lt⟩
  let nextEdge : V × V → V × V := fun e =>
    if h : IsHullEdge p e.1 e.2 then (e.2, Classical.choose (exists_hullNext D hmcf hnoncol h))
    else e
  have hnext_spec {e : V × V} (he : IsHullEdge p e.1 e.2) :
      (nextEdge e).1 = e.2 ∧ IsHullEdge p e.2 (nextEdge e).2 ∧ H.Adj e.2 (nextEdge e).2 ∧
        dirAngle (p e.2 - p e.1) (p (nextEdge e).2 - p e.2) < Real.pi := by
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (exists_hullNext D hmcf hnoncol he)
    dsimp only [nextEdge]
    rw [dite_eq_left he]
    exact ⟨rfl, h1, h2, h3⟩
  let step : ℕ → V × V := Nat.rec (v₀, v₁) (fun _ e => nextEdge e)
  have hstep_inv : ∀ k : ℕ, IsHullEdge p (step k).1 (step k).2 ∧ H.Adj (step k).1 (step k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hv01_hull, hv01_adj⟩
    | succ k ih =>
      obtain ⟨hs1, h1, h2, _⟩ := hnext_spec ih.1
      exact ⟨hs1.symm ▸ h1, hs1.symm ▸ h2⟩
  have hstep_turn (k : ℕ) : (step (k + 1)).1 = (step k).2 ∧
      dirAngle (p (step k).2 - p (step k).1) (p (step (k + 1)).2 - p (step k).2) < Real.pi :=
    let ⟨hs1, _, _, ht⟩ := hnext_spec (hstep_inv k).1
    ⟨hs1, ht⟩
  have hnext_inj {i j : ℕ} (hij : step (i + 1) = step (j + 1)) : step i = step j :=
    have hfst : (step i).2 = (step j).2 := by rw [← (hstep_turn i).1, ← (hstep_turn j).1, hij]
    Prod.ext (adj_eq_of_isHullEdge_eq_snd D hnoncol (hfst ▸ (hstep_inv i).1) (hstep_inv j).1
      (hfst ▸ (hstep_inv i).2) (hstep_inv j).2) hfst
  obtain ⟨h, hh_pos, hh_eq, hstep_mod, hstep_inj_h⟩ :=
    exists_period_of_orbit nextEdge step (fun _ => rfl) hnext_inj
  have hh_ge3 : 3 ≤ h := by
    by_contra hh_lt
    have ht0 : (step 1).1 = (step 0).2 := (hstep_turn 0).1
    rcases (by omega : h = 1 ∨ h = 2) with rfl | rfl
    · exact hv01_hull.ne (ht0.symm.trans (congrArg Prod.fst hh_eq)).symm
    · have h12 : (step 1).2 = (step 0).1 := (hstep_turn 1).1.symm.trans (congrArg Prod.fst hh_eq)
      have hv10 : IsHullEdge p v₁ v₀ := by
        have hinv := (hstep_inv 1).1
        rwa [ht0, h12] at hinv
      rcases zcross_noncollinear_left D hnoncol hv01_hull.ne hv01_hull.nonneg_zcross with ⟨z₀, hz₀⟩
      linarith only [hz₀, hv10.nonneg_zcross z₀, zcross_sub_swap (p v₀) (p v₁) (p z₀)]
  let r := h - 3
  let v : Fin (r + 3) → V := fun k => (step k.val).1
  have hk_add (k : Fin (r + 3)) : (k + 1).val = (k.val + 1) % h := by
    rw [Fin.val_add, Fin.val_one]
    exact congrArg ((k.val + 1) % ·) (by omega)
  have hv_snd (k : Fin (r + 3)) : (step k.val).2 = v (k + 1) := by
    dsimp only [v]
    rw [← (hstep_turn k.val).1, hk_add k, hstep_mod]
  have hv_hull (k : Fin (r + 3)) : IsHullEdge p (v k) (v (k + 1)) := hv_snd k ▸ (hstep_inv k.val).1
  have hv_adj (k : Fin (r + 3)) : H.Adj (v k) (v (k + 1)) := hv_snd k ▸ (hstep_inv k.val).2
  refine ⟨r, v, ⟨fun i j hij => Fin.ext (hstep_inj_h i.val j.val (by omega) (by omega)
      (Prod.ext hij (by
        rw [hv_snd i, hv_snd j, adj_eq_of_isHullEdge_eq_fst D hnoncol (hv_hull i)
          (hij ▸ hv_hull j) (hv_adj i) (hij ▸ hv_adj j)]))),
    hv_hull, hv_adj, fun z hz => (zero_add (1 : Fin (r + 3)) ▸ hv_snd 0) ▸ hv0_lt z hz,
    fun k => ?_⟩⟩
  have ht := hv_snd k ▸ (hstep_turn k.val).2
  have htwo : (1 : Fin (r + 3)) + 1 = 2 := Fin.ext (by
    rw [Fin.val_add, Fin.val_one]
    simp [Nat.mod_eq_of_lt (by omega : 2 < r + 3)])
  have hk2 : (step (k.val + 1)).2 = v (k + 2) := by
    rw [← hstep_mod (k.val + 1), ← hk_add k, hv_snd (k + 1), add_assoc, htwo]
  rwa [hk2] at ht

end HullConstruction

/-! ### Hull cycle monotonicity, fan coverage, and collinear arc exclusion -/

section HullProperties

variable {V : Type*} {H : SimpleGraph V}

/-- Every hull vertex `v k` with `k ≠ 0` is distinct from `v 0` and has nonzero offset from
`v 0`. -/
public theorem hull_v_sub_v0_ne_zero (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v) (k : Fin (r + 3)) (hk : k.val ≠ 0) :
    v k ≠ v 0 ∧ zpos D.pos (v k) - zpos D.pos (v 0) ≠ 0 := by
  have hne : v k ≠ v 0 := fun h => hk (congrArg Fin.val (hv_inj h))
  exact ⟨hne, sub_ne_zero.mpr fun h => hne (zpos_inj D.inj h)⟩

/-- The initial hull edge vector `p (v 1) - p (v 0)` is nonzero. -/
public theorem hull_v_one_sub_v0_ne_zero (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hv_inj : Function.Injective v) :
    zpos D.pos (v 1) - zpos D.pos (v 0) ≠ 0 :=
  (hull_v_sub_v0_ne_zero D hv_inj 1 (by
    rw [Fin.val_one]
    exact Nat.one_ne_zero)).2

/-- Directional angles of `v 1, …, v (r + 2)` from `v 0` are nondecreasing along the hull cycle. -/
public theorem hullCycle_mono (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r + 1) :
    dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨a + 1, by omega⟩) - zpos D.pos (v 0)) ≤
    dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨b + 1, by omega⟩) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  have hd0 := hull_v_one_sub_v0_ne_zero D hc.inj
  have hstep (m : ℕ) (hm : m + 1 ≤ r + 1) :
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m + 1, by omega⟩) - p (v 0)) ≤
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m + 2, by omega⟩) - p (v 0)) := by
    let k : Fin (r + 3) := ⟨m + 1, by omega⟩
    have ⟨hvk_ne, hvk_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj k (Nat.succ_ne_zero m)
    have ⟨_, hvk1_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj ⟨m + 2, by omega⟩ (Nat.succ_ne_zero _)
    have hz := (hc.hull k).nonneg_zcross (v 0)
    rw [fin_mk_add_one (by omega), zcross_tri_rot (p (v 0)) (p (v k))] at hz
    exact dirAngle_le_of_zcross_nonneg hd0 hvk_sub hvk1_sub (hc.start_lt_pi (v k) hvk_ne) hz
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega) hstep).trans (hstep b hb)

/-- Every vertex `x : V` lies in at least one fan triangle `(v 0, v (j + 1), v (j + 2))`. -/
public theorem mem_hullFanTri_of_cycle (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v) (x : V) :
    ∃ j : Fin (r + 1),
      zpos D.pos x ∈ closedTri (zpos D.pos (v 0))
        (zpos D.pos (v ⟨j.val + 1, by omega⟩))
        (zpos D.pos (v ⟨j.val + 2, by omega⟩)) := by
  let p := zpos D.pos
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hd0 := hull_v_one_sub_v0_ne_zero D hc.inj
  by_cases hxv0 : x = v 0
  · subst hxv0
    refine ⟨0, left_mem_closedTri ?_⟩
    have hhv := (hc.hull 1).nonneg_zcross (v 0)
    have h2 : (1 : Fin (r + 3)) + 1 = ⟨2, by omega⟩ := h1_fin ▸ fin_mk_add_one (by omega)
    rw [h2, zcross_tri_rot (p (v 0)) (p (v 1)) (p (v ⟨2, by omega⟩))] at hhv
    simpa only [Fin.val_zero, zero_add, h1_fin] using hhv
  · classical
    let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
    have ⟨_, hlast_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj lastIdx (Nat.succ_ne_zero _)
    have hx_sub : p x - p (v 0) ≠ 0 := sub_ne_zero.mpr fun h => hxv0 (zpos_inj D.inj h)
    have hx_le_last : dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) ≤
        dirAngle (p (v 1) - p (v 0)) (p (v lastIdx) - p (v 0)) := by
      have hz := (hc.hull lastIdx).nonneg_zcross x
      rw [hull_lastIdx_add_one r, zcross_tri_rot (p x), zcross_tri_rot (p (v 0))] at hz
      exact dirAngle_le_of_zcross_nonneg hd0 hx_sub hlast_sub (hc.start_lt_pi x hxv0) hz
    let θv : Fin (r + 2) → ℝ := fun m =>
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m.val + 1, by omega⟩) - p (v 0))
    let S := Finset.univ.filter fun m : Fin (r + 2) =>
      θv m ≤ dirAngle (p (v 1) - p (v 0)) (p x - p (v 0))
    have h0S : (0 : Fin (r + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change dirAngle (p (v 1) - p (v 0)) (p (v ⟨1, by omega⟩) - p (v 0)) ≤ _
      rw [h1_fin, dirAngle_self hd0]
      exact (dirAngle_mem_Ico _ _).1⟩
    let k := S.max' ⟨0, h0S⟩
    have hkle : θv k ≤ dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) :=
      (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
    let j : Fin (r + 1) := if hk : k.val = r + 1 then Fin.last r else ⟨k.val, by omega⟩
    have ⟨hj_lo, hj_hi⟩ :
        dirAngle (p (v 1) - p (v 0)) (p (v ⟨j.val + 1, by omega⟩) - p (v 0)) ≤
          dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) ∧
        dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) ≤
          dirAngle (p (v 1) - p (v 0)) (p (v ⟨j.val + 2, by omega⟩) - p (v 0)) := by
      by_cases hk : k.val = r + 1
      · have hjv : j.val = r := by simp [j, hk]
        have hlo := (hullCycle_mono D hc r (r + 1) (by omega) le_rfl).trans
          ((Fin.ext hk : k = (⟨r + 1, by omega⟩ : Fin (r + 2))) ▸ hkle)
        exact ⟨by simpa only [hjv] using hlo, by simpa only [hjv] using hx_le_last⟩
      · have hjv : j.val = k.val := by simp [j, hk]
        have hk1_not : (⟨k.val + 1, by omega⟩ : Fin (r + 2)) ∉ S := fun hm =>
          (by omega : ¬ k.val + 1 ≤ k.val) (Finset.le_max' S ⟨k.val + 1, by omega⟩ hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk1_not
        exact ⟨by simpa only [hjv] using hkle, by simpa only [hjv, Nat.add_assoc] using hk1_not.le⟩
    have ⟨_, hxj1_sub⟩ := hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero _)
    have ⟨hxj2_ne, hxj2_sub⟩ :=
      hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 2, by omega⟩ (Nat.succ_ne_zero _)
    refine ⟨j, zcross_nonneg_of_dirAngle_le hd0 hxj1_sub hx_sub hj_lo
      (hc.start_lt_pi x hxv0).le, ?_, ?_⟩
    · have hz := (hc.hull ⟨j.val + 1, by omega⟩).nonneg_zcross x
      rwa [fin_mk_add_one (by omega)] at hz
    · rw [zcross_tri_rot (p x), zcross_tri_rot (p (v 0))]
      exact zcross_nonneg_of_dirAngle_le hd0 hx_sub hxj2_sub hj_hi
        (hc.start_lt_pi (v ⟨j.val + 2, by omega⟩) hxj2_ne).le

/-- No vertex `b` off a collinear hull arc can lie between its endpoints along the supporting
line. -/
public theorem hullArc_notMem (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v) (s0 : Fin (r + 3)) {m : ℕ} (hm_le : m ≤ r + 2)
    {q₀ d : ℂ} (hd : d ≠ 0)
    (hcol : ∀ i : Fin (m + 1), zcross d (zpos D.pos (v (s0 + ⟨i.val, by omega⟩)) - q₀) = 0)
    {b : V} (hb_col : zcross d (zpos D.pos b - q₀) = 0)
    (hb_not : ∀ i : Fin (m + 1), b ≠ v (s0 + ⟨i.val, by omega⟩))
    (hb_lo :
      min (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2) ≤
        zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2)
    (hb_hi :
      zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2 ≤
      max (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2)) :
    False := by
  classical
  let p := zpos D.pos
  let arc : Fin (m + 1) → Fin (r + 3) := fun i => s0 + ⟨i.val, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hz0 : (⟨0, by omega⟩ : Fin (r + 3)) = 0 := Fin.ext rfl
    simp only [hz0, add_zero, min_self, max_self] at hb_lo hb_hi
    have h0 : zcross d (zpos D.pos (v s0) - q₀) = 0 := by
      simpa only [Fin.val_zero, hz0, add_zero] using hcol 0
    exact hb_not 0 (zpos_inj D.inj (by
      simp only [Fin.val_zero, hz0, add_zero]
      rw [eq_add_of_sub_eq' (complex_eq_proj_of_zcross_zero hd hb_col),
        eq_add_of_sub_eq' (complex_eq_proj_of_zcross_zero hd h0), le_antisymm hb_hi hb_lo]))
  have harc_succ (i : Fin m) : arc i.succ = arc i.castSucc + 1 := Fin.ext (by
    simp only [arc, Fin.val_add, Fin.val_one, Fin.val_succ, Fin.val_castSucc,
      Nat.mod_add_mod, Nat.add_assoc])
  wlog h01 : zdot d (p (v (arc ⟨0, by omega⟩)) - q₀) / ‖d‖ ^ 2 <
      zdot d (p (v (arc ⟨1, by omega⟩)) - q₀) / ‖d‖ ^ 2 generalizing d with hW
  · have hneg (w : ℂ) : zdot (-d) w / ‖-d‖ ^ 2 = -(zdot d w / ‖d‖ ^ 2) := by
      simp only [zdot, Complex.neg_re, Complex.neg_im, norm_neg]
      ring
    refine hW (neg_ne_zero.mpr hd) (fun i => by simp [hcol i]) (by simp [hb_col])
      (by simpa only [hneg, min_neg_neg] using neg_le_neg hb_hi)
      (by simpa only [hneg, max_neg_neg] using neg_le_neg hb_lo) (by
        rw [hneg, hneg]
        exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp h01) fun h0 =>
          (harc_succ ⟨0, hm0⟩ ▸ hc.adj (arc ⟨0, by omega⟩)).ne (zpos_inj D.inj (by
            have h0' := eq_add_of_sub_eq' (complex_eq_proj_of_zcross_zero hd (hcol ⟨0, by omega⟩))
            have h1' := eq_add_of_sub_eq' (complex_eq_proj_of_zcross_zero hd (hcol ⟨1, by omega⟩))
            exact h0'.trans ((congrArg (fun x : ℝ => q₀ + (x : ℂ) * d) h0.symm).trans h1'.symm)))))
  let t : Fin (m + 1) → ℝ := fun i => zdot d (p (v (arc i)) - q₀) / ‖d‖ ^ 2
  let tb := zdot d (p b - q₀) / ‖d‖ ^ 2
  have hpb : p b = q₀ + (tb : ℂ) * d := eq_add_of_sub_eq' (complex_eq_proj_of_zcross_zero hd hb_col)
  have hpv (i : Fin (m + 1)) : p (v (arc i)) = q₀ + (t i : ℂ) * d :=
    eq_add_of_sub_eq' (complex_eq_proj_of_zcross_zero hd (hcol i))
  have hcol_inj {x y : V} {tx ty : ℝ} (hx : p x = q₀ + (tx : ℂ) * d)
      (hy : p y = q₀ + (ty : ℂ) * d) (h : tx = ty) : x = y :=
    zpos_inj D.inj (hx.trans ((congrArg (fun z : ℝ => q₀ + (z : ℂ) * d) h).trans hy.symm))
  have ht_step : ∀ k : ℕ, (hk : k < m) → t ⟨k, by omega⟩ < t ⟨k + 1, by omega⟩ := fun k => by
    induction k with
    | zero => exact fun _ => h01
    | succ k ih =>
      intro hk
      have hprev : t ⟨k, by omega⟩ < t ⟨k + 1, by omega⟩ := ih (by omega)
      by_contra hle
      have hneg : t ⟨k + 2, by omega⟩ < t ⟨k + 1, by omega⟩ :=
        lt_of_le_of_ne (not_lt.mp hle) fun h0 =>
          (harc_succ ⟨k + 1, hk⟩ ▸ hc.adj (arc ⟨k + 1, by omega⟩)).ne
            (hcol_inj (hpv ⟨k + 1, by omega⟩) (hpv ⟨k + 2, by omega⟩) h0.symm)
      have hdiff (j : ℕ) (hj : j < m) :
          p (v (arc ⟨j + 1, by omega⟩)) - p (v (arc ⟨j, by omega⟩)) =
            ((t ⟨j + 1, by omega⟩ - t ⟨j, by omega⟩ : ℝ) : ℂ) * d := by
        rw [hpv ⟨j + 1, by omega⟩, hpv ⟨j, by omega⟩]
        push_cast
        ring
      have harg_pi : dirAngle (p (v (arc ⟨k + 1, by omega⟩)) - p (v (arc ⟨k, by omega⟩)))
          (p (v (arc ⟨k + 2, by omega⟩)) - p (v (arc ⟨k + 1, by omega⟩))) = Real.pi := by
        rw [dirAngle, hdiff k (by omega), hdiff (k + 1) hk, mul_div_mul_right _ _ hd,
          ← Complex.ofReal_div, Complex.arg_ofReal_of_neg
            (div_neg_of_neg_of_pos (sub_neg.mpr hneg) (sub_pos.mpr hprev)),
          ite_eq_left Real.pi_pos.le]
      have ht := hc.turn_lt_pi (arc ⟨k, by omega⟩)
      rw [show arc ⟨k, by omega⟩ + 1 = arc ⟨k + 1, by omega⟩ from (harc_succ ⟨k, by omega⟩).symm,
        show arc ⟨k, by omega⟩ + 2 = arc ⟨k + 2, by omega⟩ from Fin.ext (by
          have h2 : (2 : Fin (r + 3)).val = 2 := Nat.mod_eq_of_lt (show (2 : ℕ) < r + 3 by omega)
          simp only [arc, Fin.val_add, h2, Nat.mod_add_mod, Nat.add_assoc])] at ht
      linarith only [harg_pi, ht]
  have ht0 : t 0 = zdot d (p (v s0) - q₀) / ‖d‖ ^ 2 := by
    dsimp only [t, arc]
    rw [show (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (r + 3)) = 0 from Fin.ext rfl, add_zero]
  have h0m : t 0 ≤ t ⟨m, by omega⟩ :=
    (Fin.strictMono_iff_lt_succ.mpr (fun i => ht_step i.val i.isLt) (Fin.mk_lt_mk.mpr hm0)).le
  rw [← ht0, min_eq_left h0m] at hb_lo
  rw [← ht0, max_eq_right h0m] at hb_hi
  have ht_ne_tb (i : Fin (m + 1)) : t i ≠ tb := fun h => hb_not i (hcol_inj hpb (hpv i) h.symm)
  have hex : ∃ j : ℕ, ∃ _ : j ≤ m, tb < t ⟨j, by omega⟩ :=
    ⟨m, le_rfl, lt_of_le_of_ne hb_hi (ht_ne_tb ⟨m, by omega⟩).symm⟩
  let j := Nat.find hex
  obtain ⟨hj_le, hj_gt⟩ := Nat.find_spec hex
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 =>
    (lt_of_le_of_ne hb_lo (ht_ne_tb 0)).not_gt
      ((Fin.ext h0 : (⟨j, by omega⟩ : Fin (m + 1)) = 0) ▸ hj_gt)
  let k' : Fin m := ⟨j - 1, by omega⟩
  have hk_lt : t k'.castSucc < tb := lt_of_le_of_ne (not_lt.mp fun h =>
    Nat.find_min hex (by omega : j - 1 < j) ⟨by omega, h⟩) (ht_ne_tb k'.castSucc)
  have hk1_gt : tb < t k'.succ :=
    (Fin.ext (Nat.sub_add_cancel hj_pos) : k'.succ = ⟨j, by omega⟩) ▸ hj_gt
  let α := (tb - t k'.castSucc) / (t k'.succ - t k'.castSucc)
  have hden : 0 < t k'.succ - t k'.castSucc := sub_pos.mpr (ht_step k'.val k'.isLt)
  refine zpos_notMem_openSegC_of_adj D (harc_succ k' ▸ hc.adj (arc k'.castSucc)) b
    ⟨α, div_pos (sub_pos.mpr hk_lt) hden, (div_lt_one hden).mpr (sub_lt_sub_right hk1_gt _), ?_⟩
  have hα_lin : (1 - α) * t k'.castSucc + α * t k'.succ = tb := by
    rw [show (1 - α) * t k'.castSucc + α * t k'.succ =
        t k'.castSucc + α * (t k'.succ - t k'.castSucc) by ring,
      div_mul_cancel₀ _ hden.ne', add_sub_cancel]
  change p b = ((1 - α : ℝ) : ℂ) * p (v (arc k'.castSucc)) + (α : ℂ) * p (v (arc k'.succ))
  rw [hpb, hpv k'.castSucc, hpv k'.succ, ← hα_lin]
  push_cast
  ring

end HullProperties

end Cslib.Incidence.PlanarEuler
