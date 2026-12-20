/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.ConvexHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Hull Edge Characterization and Interior Angle Sum

Proves two structural properties of the convex hull boundary cycle `IsHullCycle D v` built in
`ConvexHull`:

1. Every directed hull edge `(b, a)` of `H` occurs as a consecutive pair `(v k, v (k + 1))` along
   the hull cycle (so the reverse hull edges exhaust the outer directed edges of `H`).
2. The sum of the interior angles at all `r + 3` hull vertices equals `(r + 1) * π`.

## Main results

* `Cslib.Incidence.PlanarEuler.hullEdge_eq_of_isHullEdge`: any graph edge `(b, a)` that is a hull
  edge equals `(v k, v (k + 1))` for some `k : Fin (r + 3)`.
* `Cslib.Incidence.PlanarEuler.hull_interior_angle_sum`: the interior angles of a convex hull cycle
  on `r + 3` vertices sum to `(r + 1) * π`.

## Implementation notes

* Hull-edge uniqueness proceeds by placing a hypothetical off-cycle vertex `b` inside a fan triangle
  `(v 0, v (j + 1), v (j + 2))` via `mem_hullFanTri_of_cycle` and ruling out both nondegenerate
  and degenerate triangles using barycentric coordinates and `hullArc_notMem`.
* The interior angle sum telescopes the `r + 1` fan triangles anchored at `v 0`.
-/

namespace Cslib.Incidence.PlanarEuler

/-! ### Characterizing all hull edges along the boundary cycle -/

section HullEdgeUniqueness

variable {V : Type*} {H : SimpleGraph V}

private theorem hull_first_last_zcross_pos (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v) :
    0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  have ⟨hlast_ne, hd_last⟩ := hull_v_sub_v0_ne_zero D hc.inj lastIdx (Nat.succ_ne_zero _)
  have hd0 := hull_v_one_sub_v0_ne_zero D hc.inj
  refine lt_of_le_of_ne ((hc.hull 0).nonneg_zcross (v lastIdx)) fun h0 => ?_
  let t : ℝ := zdot (p (v 1) - p (v 0)) (p (v lastIdx) - p (v 0)) / ‖p (v 1) - p (v 0)‖ ^ 2
  have ht_eq : p (v lastIdx) - p (v 0) = (t : ℂ) * (p (v 1) - p (v 0)) :=
    complex_eq_proj_of_zcross_zero hd0 h0.symm
  have ht_pos : 0 < t := lt_of_le_of_ne (not_lt.mp fun ht_neg => by
    have hlt := hc.start_lt_pi (v lastIdx) hlast_ne
    rw [dirAngle, ht_eq, mul_div_cancel_right₀ _ hd0, Complex.arg_ofReal_of_neg ht_neg,
      ite_eq_left Real.pi_pos.le] at hlt
    exact lt_irrefl _ hlt) fun ht0 => hd_last (by rw [ht_eq, ← ht0, Complex.ofReal_zero, zero_mul])
  rcases zcross_noncollinear_left D hnoncol (hc.hull 0).ne (hc.hull 0).nonneg_zcross with ⟨w, hw⟩
  have hz := (hc.hull lastIdx).nonneg_zcross w
  rw [hull_lastIdx_add_one r, zcross_tri_rot (p w), zcross_tri_rot (p (v 0)), ht_eq,
    zcross_real_mul_right, zcross_antisymm, mul_neg] at hz
  rw [zero_add] at hw
  exact (mul_pos ht_pos hw).not_ge (neg_nonneg.mp hz)

/-- For `a, b` on the ray `q + ℝ·d` with coordinates `tA, tb`, `zcross (c - a) (b - a)` equals
`(tb - tA) * zcross (c - q) d`. -/
private theorem zcross_collinear_shift {q d a b c : ℂ} {tA tb : ℝ}
    (ha : a - q = (tA : ℂ) * d) (hb : b - q = (tb : ℂ) * d) :
    zcross (c - a) (b - a) = (tb - tA) * zcross (c - q) d := by
  have hba : b - a = ((tb - tA : ℝ) : ℂ) * d := by
    rw [show b - a = (b - q) - (a - q) by ring, ha, hb]
    push_cast
    ring
  rw [show c - a = (c - q) - (tA : ℂ) * d by
      rw [← ha]
      ring, hba,
    zcross_real_mul_right, zcross_sub_left, zcross_real_mul_left, zcross_self, mul_zero, sub_zero]

private theorem hull_line0_notMem (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    (hb_col : zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos b - zpos D.pos (v 0)) = 0) :
    False := by
  classical
  let p := zpos D.pos
  let d₀ := p (v 1) - p (v 0)
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hd0 := hull_v_one_sub_v0_ne_zero D hc.inj
  let tb : ℝ := zdot d₀ (p b - p (v 0)) / ‖d₀‖ ^ 2
  have hpb : p b - p (v 0) = (tb : ℂ) * d₀ := complex_eq_proj_of_zcross_zero hd0 hb_col
  have htb_nonneg : 0 ≤ tb := by
    have hz := (hc.hull lastIdx).nonneg_zcross b
    rw [hull_lastIdx_add_one r, zcross_tri_rot (p b), zcross_tri_rot (p (v 0)), hpb,
      zcross_real_mul_left] at hz
    exact nonneg_of_mul_nonneg_left hz hlast_pos
  let S : Finset (Fin (r + 1)) := Finset.univ.filter fun i =>
    dirAngle d₀ (p (v ⟨i.val + 1, by omega⟩) - p (v 0)) = 0
  have h0S : (0 : Fin (r + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change dirAngle d₀ (p (v ⟨1, by omega⟩) - p (v 0)) = 0
    rw [h1_fin, dirAngle_self hd0]⟩
  let m₀Idx : Fin (r + 1) := S.max' ⟨0, h0S⟩
  let m₀ : ℕ := m₀Idx.val
  have hm₀_da : dirAngle d₀ (p (v ⟨m₀ + 1, by omega⟩) - p (v 0)) = 0 :=
    (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hnext_pos : 0 < zcross d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) := by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp m₀Idx.isLt) with hm₀_eq | hm₀_lt
    · exact (Fin.ext (by
        dsimp only [lastIdx]
        omega) : (⟨m₀ + 2, by omega⟩ : Fin (r + 3)) = lastIdx) ▸ hlast_pos
    · have hda_ne : dirAngle d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) ≠ 0 := fun heq =>
        (by omega : ¬ m₀ + 1 ≤ m₀) (S.le_max' ⟨m₀ + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
      have ⟨hne0, hne⟩ := hull_v_sub_v0_ne_zero D hc.inj ⟨m₀ + 2, by omega⟩ (Nat.succ_ne_zero _)
      exact zcross_pos_of_dirAngle_lt hd0 hd0 hne
        (by
          rw [dirAngle_self hd0]
          exact lt_of_le_of_ne (dirAngle_mem_Ico _ _).1 hda_ne.symm)
        (by
          rw [dirAngle_self hd0, sub_zero]
          exact hc.start_lt_pi _ hne0)
  let tEnd : ℝ := zdot d₀ (p (v ⟨m₀ + 1, by omega⟩) - p (v 0)) / ‖d₀‖ ^ 2
  have hpEnd : p (v ⟨m₀ + 1, by omega⟩) - p (v 0) = (tEnd : ℂ) * d₀ :=
    complex_eq_proj_of_zcross_zero hd0 (zcross_eq_zero_of_dirAngle_eq hd0 hd0
      (hull_v_sub_v0_ne_zero D hc.inj ⟨m₀ + 1, by omega⟩ (Nat.succ_ne_zero _)).2
      (by rw [dirAngle_self hd0, hm₀_da]))
  have htb_le : tb ≤ tEnd := by
    have hz := (hc.hull ⟨m₀ + 1, by omega⟩).nonneg_zcross b
    rw [fin_mk_add_one (by omega), zcross_collinear_shift hpEnd hpb, zcross_antisymm d₀] at hz
    have hnn := nonneg_of_mul_nonneg_left (show 0 ≤ -(tb - tEnd) *
      zcross d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) by linarith only [hz]) hnext_pos
    linarith only [hnn]
  have hcol_arc : ∀ i : Fin ((m₀ + 1) + 1),
      zcross d₀ (p (v (0 + ⟨i.val, by omega⟩)) - p (v 0)) = 0 := fun i => by
    rw [zero_add]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp [show (⟨i.val, by omega⟩ : Fin (r + 3)) = 0 from Fin.ext hi0]
    · have hmo := hullCycle_mono D hc (i.val - 1) m₀ (by omega) (by omega)
      rw [show (⟨(i.val - 1) + 1, by omega⟩ : Fin (r + 3)) = ⟨i.val, by omega⟩ from
        Fin.ext (Nat.sub_add_cancel hipos)] at hmo
      exact zcross_eq_zero_of_dirAngle_eq hd0 hd0
        (hull_v_sub_v0_ne_zero D hc.inj ⟨i.val, by omega⟩ hipos.ne').2
        (by rw [dirAngle_self hd0, le_antisymm (hmo.trans hm₀_da.le) (dirAngle_mem_Ico _ _).1])
  exact hullArc_notMem D hc 0 (m := m₀ + 1) (by omega) hd0 hcol_arc hb_col (fun _ => hb_not _)
    (by
      rw [sub_self, zero_add, zdot_zero_right, zero_div]
      exact (min_le_left 0 tEnd).trans htb_nonneg)
    (by
      rw [sub_self, zero_add, zdot_zero_right, zero_div]
      exact htb_le.trans (le_max_right 0 tEnd))

private theorem hull_lineLast_notMem (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    (hb_col : zcross (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0))
      (zpos D.pos b - zpos D.pos (v 0)) = 0) :
    False := by
  classical
  let p := zpos D.pos
  let d₀ := p (v 1) - p (v 0)
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  let dLast := p (v lastIdx) - p (v 0)
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have ⟨hlast_ne, hdLast⟩ := hull_v_sub_v0_ne_zero D hc.inj lastIdx (Nat.succ_ne_zero _)
  have hd0 := hull_v_one_sub_v0_ne_zero D hc.inj
  let tb : ℝ := zdot dLast (p b - p (v 0)) / ‖dLast‖ ^ 2
  have hpb : p b - p (v 0) = (tb : ℂ) * dLast := complex_eq_proj_of_zcross_zero hdLast hb_col
  have htb_nonneg : 0 ≤ tb := by
    have hz : 0 ≤ zcross d₀ (p b - p (v 0)) := by
      simpa only [zero_add] using (hc.hull 0).nonneg_zcross b
    rw [hpb, zcross_real_mul_right] at hz
    exact nonneg_of_mul_nonneg_left hz hlast_pos
  let θ_last := dirAngle d₀ dLast
  let S : Finset (Fin (r + 2)) := Finset.univ.filter fun i =>
    dirAngle d₀ (p (v ⟨i.val + 1, by omega⟩) - p (v 0)) = θ_last
  have hrS : (⟨r + 1, by omega⟩ : Fin (r + 2)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let m₁Idx : Fin (r + 2) := S.min' ⟨⟨r + 1, by omega⟩, hrS⟩
  let m₁ : ℕ := m₁Idx.val
  have hm₁_da : dirAngle d₀ (p (v ⟨m₁ + 1, by omega⟩) - p (v 0)) = θ_last :=
    (Finset.mem_filter.mp (S.min'_mem ⟨⟨r + 1, by omega⟩, hrS⟩)).2
  have hm₁_pos : 0 < m₁ := by_contra fun hm0 => by
    rw [show (⟨m₁ + 1, by omega⟩ : Fin (r + 3)) = 1 from
      (Fin.ext (by omega : m₁ + 1 = 1)).trans h1_fin] at hm₁_da
    exact hlast_pos.ne' (zcross_eq_zero_of_dirAngle_eq hd0 hd0 hdLast hm₁_da)
  have hprev_pos : 0 < zcross (p (v ⟨m₁, by omega⟩) - p (v 0)) dLast := by
    have hf : (⟨(m₁ - 1) + 1, by omega⟩ : Fin (r + 3)) = ⟨m₁, by omega⟩ :=
      Fin.ext (Nat.sub_add_cancel hm₁_pos)
    have hda_ne : dirAngle d₀ (p (v ⟨m₁, by omega⟩) - p (v 0)) ≠ θ_last := fun heq =>
      (by omega : ¬ m₁ ≤ m₁ - 1) (S.min'_le ⟨m₁ - 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm ▸ heq⟩))
    exact zcross_pos_of_dirAngle_lt hd0
      (hull_v_sub_v0_ne_zero D hc.inj ⟨m₁, by omega⟩ hm₁_pos.ne').2 hdLast
      (lt_of_le_of_ne (hf ▸ hullCycle_mono D hc (m₁ - 1) (r + 1) (by omega) le_rfl) hda_ne)
      (by linarith only [hc.start_lt_pi (v lastIdx) hlast_ne,
        (dirAngle_mem_Ico d₀ (p (v ⟨m₁, by omega⟩) - p (v 0))).1])
  let tStart : ℝ := zdot dLast (p (v ⟨m₁ + 1, by omega⟩) - p (v 0)) / ‖dLast‖ ^ 2
  have hpStart : p (v ⟨m₁ + 1, by omega⟩) - p (v 0) = (tStart : ℂ) * dLast :=
    complex_eq_proj_of_zcross_zero hdLast (zcross_eq_zero_of_dirAngle_eq hd0 hdLast
      (hull_v_sub_v0_ne_zero D hc.inj ⟨m₁ + 1, by omega⟩ (Nat.succ_ne_zero _)).2 hm₁_da.symm)
  have htb_le : tb ≤ tStart := by
    have hz := (hc.hull ⟨m₁, by omega⟩).nonneg_zcross b
    rw [fin_mk_add_one (by omega), ← zcross_tri_rot, zcross_antisymm,
      zcross_collinear_shift hpStart hpb] at hz
    have hnn := nonneg_of_mul_nonneg_left (show 0 ≤ (tStart - tb) *
      zcross (p (v ⟨m₁, by omega⟩) - p (v 0)) dLast by linarith only [hz]) hprev_pos
    linarith only [hnn]
  let s0 : Fin (r + 3) := ⟨m₁ + 1, by omega⟩
  let m : ℕ := r + 2 - m₁
  have hm_eq : s0 + ⟨m, by omega⟩ = 0 := Fin.ext (by
    change (m₁ + 1 + m) % (r + 3) = 0
    have hsum : m₁ + 1 + m = r + 3 := by
      dsimp only [m]
      omega
    rw [hsum, Nat.mod_self])
  have hcol_arc : ∀ i : Fin (m + 1),
      zcross dLast (p (v (s0 + ⟨i.val, by omega⟩)) - p (v 0)) = 0 := fun i => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with him | hilt
    · simp [show (⟨i.val, by omega⟩ : Fin (r + 3)) = ⟨m, by omega⟩ from Fin.ext him, hm_eq]
    · have hi_idx : s0 + ⟨i.val, by omega⟩ = ⟨(m₁ + i.val) + 1, by omega⟩ := Fin.ext (by
        change (m₁ + 1 + i.val) % (r + 3) = (m₁ + i.val) + 1
        rw [Nat.mod_eq_of_lt (by omega)]
        ring)
      rw [hi_idx]
      have hda_eq := le_antisymm (hullCycle_mono D hc (m₁ + i.val) (r + 1) (by omega) le_rfl)
        (hm₁_da.ge.trans (hullCycle_mono D hc m₁ (m₁ + i.val) (by omega) (by omega)))
      exact zcross_eq_zero_of_dirAngle_eq hd0 hdLast
        (hull_v_sub_v0_ne_zero D hc.inj ⟨(m₁ + i.val) + 1, by omega⟩ (Nat.succ_ne_zero _)).2
        hda_eq.symm
  exact hullArc_notMem D hc s0 (by omega) hdLast hcol_arc hb_col (fun _ => hb_not _)
    (by
      rw [hm_eq, sub_self, zdot_zero_right, zero_div]
      exact (min_le_right tStart 0).trans htb_nonneg)
    (by
      rw [hm_eq, sub_self, zdot_zero_right, zero_div]
      exact htb_le.trans (le_max_left tStart 0))

private theorem hullSeg_from_v0_notMem (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hc : IsHullCycle D v)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b a : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    (hba_hull : IsHullEdge (zpos D.pos) b a)
    {k : Fin (r + 3)} (hk1 : 1 ≤ k.val)
    (hb_seg : zpos D.pos b ∈ openSegC (zpos D.pos (v 0)) (zpos D.pos (v k)))
    (hLk : zcross (zpos D.pos a - zpos D.pos b) (zpos D.pos (v k) - zpos D.pos b) = 0) :
    False := by
  let p := zpos D.pos
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  rcases hb_seg with ⟨t, _, ht1, hpb_eq⟩
  let dw := p (v k) - p (v 0)
  have hdw : dw ≠ 0 := (hull_v_sub_v0_ne_zero D hc.inj k (by omega)).2
  have hpb_sub : p b - p (v 0) = (t : ℂ) * dw := openSegC_sub_left hpb_eq
  have hwk_b : p (v k) - p b = ((1 - t : ℝ) : ℂ) * dw := by
    rw [show p (v k) - p b = dw - (p b - p (v 0)) by
        dsimp only [dw]
        ring,
      hpb_sub]
    push_cast
    ring
  have hzc_ba_dw : zcross (p a - p b) dw = 0 :=
    (mul_eq_zero.mp (by rwa [hwk_b, zcross_real_mul_right] at hLk)).resolve_left
      (sub_pos.mpr ht1).ne'
  let s : ℝ := zdot dw (p a - p b) / ‖dw‖ ^ 2
  have hpa_sub : p a - p b = (s : ℂ) * dw :=
    complex_eq_proj_of_zcross_zero hdw (by rw [zcross_antisymm, hzc_ba_dw, neg_zero])
  have hs_ne : s ≠ 0 := fun hs0 => hba_hull.ne <| zpos_inj D.inj <|
    (sub_eq_zero.mp (by rw [hpa_sub, hs0, Complex.ofReal_zero, zero_mul] : p a - p b = 0)).symm
  have hba_zcross (z : V) : 0 ≤ s * zcross dw (p z - p (v 0)) := by
    have hz := hba_hull.nonneg_zcross z
    rw [show p z - p b = (p z - p (v 0)) - (t : ℂ) * dw by
        rw [← hpb_sub]
        ring,
      hpa_sub, zcross_real_mul_left, zcross_sub_right, zcross_real_mul_right,
      zcross_self, mul_zero, sub_zero] at hz
    exact hz
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · have h2 := (hc.hull lastIdx).nonneg_zcross (v k)
    rw [hull_lastIdx_add_one r, zcross_tri_rot (p (v k)), zcross_tri_rot (p (v 0))] at h2
    have hzc0 := le_antisymm (nonpos_of_mul_nonneg_right (hba_zcross (v lastIdx)) hs_neg) h2
    exact hull_lineLast_notMem D hc hlast_pos hb_not
      (by rw [hpb_sub, zcross_real_mul_right, zcross_antisymm, hzc0, neg_zero, mul_zero])
  · have h1 := nonneg_of_mul_nonneg_right (hba_zcross (v 1)) hs_pos
    have h2 := (hc.hull 0).nonneg_zcross (v k)
    rw [zero_add] at h2
    rw [zcross_antisymm] at h1
    have hzc0 : zcross (p (v 1) - p (v 0)) dw = 0 := by linarith only [h1, h2]
    exact hull_line0_notMem D hc hlast_pos hb_not
      (by rw [hpb_sub, zcross_real_mul_right, hzc0, mul_zero])

private theorem hullEdge_notMem_nondeg_fanTri (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b a : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k) (hba_hull : IsHullEdge (zpos D.pos) b a)
    {j : Fin (r + 1)}
    (hb_tri : zpos D.pos b ∈ closedTri (zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 1, by omega⟩)) (zpos D.pos (v ⟨j.val + 2, by omega⟩)))
    (hΔ_pos : 0 < zcross (zpos D.pos (v ⟨j.val + 1, by omega⟩) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 2, by omega⟩) - zpos D.pos (v 0))) :
    False := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let k₁ : Fin (r + 3) := ⟨j.val + 1, by omega⟩
  let k₂ : Fin (r + 3) := ⟨j.val + 2, by omega⟩
  let x₁ := v k₁
  let x₂ := v k₂
  rcases (mem_closedTri_iff_bary hΔ_pos).mp hb_tri with ⟨hα0, hβ0, hγ0⟩
  let α := baryA (p (v 0)) (p x₁) (p x₂) (p b)
  let β := baryB (p (v 0)) (p x₁) (p x₂) (p b)
  let γ := baryC (p (v 0)) (p x₁) (p x₂) (p b)
  have hsum1 : α + β + γ = 1 := by
    dsimp only [α, β, γ, baryA]
    ring
  have hL_combo := zcross_bary_sub hΔ_pos.ne' (p a - p b) (p b) (p b)
  simp only [sub_self, zcross_zero_right] at hL_combo
  have hαL0 := mul_nonneg hα0 (hba_hull.nonneg_zcross (v 0))
  have hβL0 := mul_nonneg hβ0 (hba_hull.nonneg_zcross x₁)
  have hγL0 := mul_nonneg hγ0 (hba_hull.nonneg_zcross x₂)
  have hαL : α * zcross (p a - p b) (p (v 0) - p b) = 0 := by
    linarith only [hL_combo, hαL0, hβL0, hγL0]
  have hβL : β * zcross (p a - p b) (p x₁ - p b) = 0 := by
    linarith only [hL_combo, hαL0, hβL0, hγL0]
  have hγL : γ * zcross (p a - p b) (p x₂ - p b) = 0 := by
    linarith only [hL_combo, hαL0, hβL0, hγL0]
  have hα_lt1 : α < 1 := by_contra fun h1 => hb_not 0 (hp_inj (bary_eq_a hΔ_pos.ne'
    (by linarith only [h1, hsum1, hβ0, hγ0]) (by linarith only [h1, hsum1, hβ0, hγ0])))
  have hβ_lt1 : β < 1 := by_contra fun h1 => hb_not k₁ (hp_inj (bary_eq_b hΔ_pos.ne'
    (by linarith only [h1, hsum1, hα0, hγ0]) (by linarith only [h1, hsum1, hα0, hγ0])))
  have hγ_lt1 : γ < 1 := by_contra fun h1 => hb_not k₂ (hp_inj (bary_eq_c hΔ_pos.ne'
    (by linarith only [h1, hsum1, hα0, hβ0]) (by linarith only [h1, hsum1, hα0, hβ0])))
  rcases eq_or_lt_of_le hα0 with hαz | hαp
  · exact zpos_notMem_openSegC_of_adj D
      (congrArg v (fin_mk_add_one (r := r) (m := j.val + 1) (by omega)) ▸ hc.adj k₁) b
      (mem_openSegC_bc_of_bary_pos hΔ_pos hαz.symm (by linarith only [hsum1, hαz, hγ_lt1])
        (by linarith only [hsum1, hαz, hβ_lt1]))
  · rcases eq_or_lt_of_le hγ0 with hγz | hγp
    · have hβp : 0 < β := by linarith only [hsum1, hγz, hα_lt1]
      exact hullSeg_from_v0_notMem D hc hlast_pos hb_not hba_hull (k := k₁) (Nat.succ_pos _)
        (mem_openSegC_ab_of_bary_pos hΔ_pos hγz.symm hαp hβp)
        ((mul_eq_zero.mp hβL).resolve_left hβp.ne')
    · rcases eq_or_lt_of_le hβ0 with hβz | hβp
      · exact hullSeg_from_v0_notMem D hc hlast_pos hb_not hba_hull (k := k₂) (Nat.succ_pos _)
          (mem_openSegC_ac_of_bary_pos hΔ_pos hβz.symm hαp hγp)
          ((mul_eq_zero.mp hγL).resolve_left hγp.ne')
      · have hba_ne : p a - p b ≠ 0 := sub_ne_zero.mpr fun h => hba_hull.ne (hp_inj h).symm
        have hcol : zcross (p x₁ - p (v 0)) (p x₂ - p (v 0)) = 0 := by
          rw [show p x₁ - p (v 0) = (p x₁ - p b) - (p (v 0) - p b) by ring,
            show p x₂ - p (v 0) = (p x₂ - p b) - (p (v 0) - p b) by ring,
            complex_eq_proj_of_zcross_zero hba_ne ((mul_eq_zero.mp hβL).resolve_left hβp.ne'),
            complex_eq_proj_of_zcross_zero hba_ne ((mul_eq_zero.mp hαL).resolve_left hαp.ne'),
            complex_eq_proj_of_zcross_zero hba_ne ((mul_eq_zero.mp hγL).resolve_left hγp.ne'),
            ← sub_mul, ← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
            zcross_real_mul_left, zcross_real_mul_right, zcross_self, mul_zero, mul_zero]
        exact hΔ_pos.ne' hcol

private theorem hullEdge_notMem_deg_fanTri (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    {j : Fin (r + 1)}
    (hb_tri : zpos D.pos b ∈ closedTri (zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 1, by omega⟩)) (zpos D.pos (v ⟨j.val + 2, by omega⟩)))
    (hΔ_zero : 0 = zcross (zpos D.pos (v ⟨j.val + 1, by omega⟩) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 2, by omega⟩) - zpos D.pos (v 0))) :
    False := by
  let p := zpos D.pos
  let d₀ := p (v 1) - p (v 0)
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  let dLast := p (v lastIdx) - p (v 0)
  let k₁ : Fin (r + 3) := ⟨j.val + 1, by omega⟩
  let k₂ : Fin (r + 3) := ⟨j.val + 2, by omega⟩
  let x₁ := v k₁
  let x₂ := v k₂
  have hd0 := hull_v_one_sub_v0_ne_zero D hc.inj
  have ⟨hx1_ne, hu1⟩ := hull_v_sub_v0_ne_zero D hc.inj k₁ (Nat.succ_ne_zero _)
  have ⟨hx2_ne, hu2⟩ := hull_v_sub_v0_ne_zero D hc.inj k₂ (Nat.succ_ne_zero _)
  have hx1_nonneg : 0 ≤ dirAngle d₀ (p x₁ - p (v 0)) := (dirAngle_mem_Ico _ _).1
  have hda_eq : dirAngle d₀ (p x₁ - p (v 0)) = dirAngle d₀ (p x₂ - p (v 0)) :=
    (eq_or_lt_of_le (hullCycle_mono D hc j.val (j.val + 1) (by omega) (by omega))).resolve_right
      fun hlt => (zcross_pos_of_dirAngle_lt hd0 hu1 hu2 hlt
        (by linarith only [hx1_nonneg, hc.start_lt_pi x₂ hx2_ne])).ne hΔ_zero
  have hb_zc {d : ℂ} (hd : d ≠ 0) (h1 : dirAngle d₀ (p x₁ - p (v 0)) = dirAngle d₀ d) :
      zcross d (p b - p (v 0)) = 0 := by
    obtain ⟨r1, hr1, hr1_eq⟩ := exists_pos_scale_of_dirAngle_eq hd0 hd hu1 h1
    obtain ⟨r2, hr2, hr2_eq⟩ := exists_pos_scale_of_dirAngle_eq hd0 hd hu2 (hda_eq.symm.trans h1)
    have h1' : 0 ≤ zcross d (p b - p (v 0)) := nonneg_of_mul_nonneg_right
      (by
        have h := hb_tri.1
        rwa [hr1_eq, zcross_real_mul_left] at h) hr1
    have h2' : zcross d (p b - p (v 0)) ≤ 0 := nonpos_of_mul_nonpos_right (neg_nonneg.mp (by
      have h := hb_tri.2.2
      rwa [zcross_sub_swap (p (v 0)) (p x₂) (p b), hr2_eq, zcross_real_mul_left] at h)) hr2
    exact le_antisymm h2' h1'
  rcases eq_or_lt_of_le hx1_nonneg with hx1_0 | hx1_pos
  · exact hull_line0_notMem D hc hlast_pos hb_not
      (hb_zc hd0 (by rw [dirAngle_self hd0, ← hx1_0]))
  · have ⟨hlast_ne, hdLast⟩ := hull_v_sub_v0_ne_zero D hc.inj lastIdx (Nat.succ_ne_zero _)
    rcases eq_or_lt_of_le (hullCycle_mono D hc (j.val + 1) (r + 1) (by omega) le_rfl) with
        hx2_last | hx2_lt_last
    · exact hull_lineLast_notMem D hc hlast_pos hb_not (hb_zc hdLast (hda_eq.trans hx2_last))
    · obtain ⟨t, _, ht_eq⟩ := exists_pos_scale_of_dirAngle_eq hd0 hu1 hu2 hda_eq.symm
      have ht_ne1 : t ≠ 1 := fun h1 => by
        rw [h1, Complex.ofReal_one, one_mul] at ht_eq
        have := congrArg Fin.val (hc.inj (zpos_inj D.inj (sub_left_injective ht_eq.symm)))
        dsimp only [k₁, k₂] at this
        omega
      have h1_pos := zcross_pos_of_dirAngle_lt hd0 hd0 hu1 (dirAngle_self hd0 ▸ hx1_pos)
        (by
          rw [dirAngle_self hd0, sub_zero]
          exact hc.start_lt_pi x₁ hx1_ne)
      have h1_last := zcross_pos_of_dirAngle_lt hd0 hu1 hdLast (hda_eq ▸ hx2_lt_last)
        (by linarith only [hx1_pos, hc.start_lt_pi (v lastIdx) hlast_ne])
      have hzc_id (q : ℂ) : zcross (p x₂ - p x₁) (q - p x₁) =
          (t - 1) * zcross (p x₁ - p (v 0)) (q - p (v 0)) := by
        rw [show p x₂ - p x₁ = ((t - 1 : ℝ) : ℂ) * (p x₁ - p (v 0)) by
            rw [show p x₂ - p x₁ = (p x₂ - p (v 0)) - (p x₁ - p (v 0)) by ring, ht_eq]
            push_cast
            ring,
          show q - p x₁ = (q - p (v 0)) - (p x₁ - p (v 0)) by ring,
          zcross_real_mul_left, zcross_sub_right, zcross_self, sub_zero]
      have hx2_eq : v (k₁ + 1) = x₂ := congrArg v (fin_mk_add_one (by omega))
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr ht_ne1) with hlt1 | hgt1
      · exact (mul_neg_of_neg_of_pos hlt1 h1_last).not_ge
          (hzc_id _ ▸ hx2_eq ▸ (hc.hull k₁).nonneg_zcross (v lastIdx))
      · have hz1 := hx2_eq ▸ (hc.hull k₁).nonneg_zcross (v 1)
        rw [hzc_id, zcross_antisymm (p (v 1) - p (v 0)) (p x₁ - p (v 0))] at hz1
        exact (mul_neg_of_pos_of_neg hgt1 (neg_lt_zero.mpr h1_pos)).not_ge hz1

/-- Every directed hull edge `(b, a)` present in `H` equals `(v k, v (k + 1))` for some `k` along
the convex hull cycle. -/
public theorem hullEdge_eq_of_isHullEdge (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    {b a : V} (hba_hull : IsHullEdge (zpos D.pos) b a) (hba_adj : H.Adj b a) :
    ∃ k : Fin (r + 3), b = v k ∧ a = v (k + 1) := by
  classical
  by_cases hmem : ∃ k : Fin (r + 3), b = v k
  · rcases hmem with ⟨k, rfl⟩
    exact ⟨k, rfl, adj_eq_of_isHullEdge_eq_fst D hnoncol hba_hull (hc.hull k) hba_adj (hc.adj k)⟩
  · exfalso
    have hb_not : ∀ k : Fin (r + 3), b ≠ v k := fun k h => hmem ⟨k, h⟩
    have hlast_pos := hull_first_last_zcross_pos D hnoncol hc
    rcases mem_hullFanTri_of_cycle D hc b with ⟨j, hb_tri⟩
    have ⟨hx2_ne, hu2⟩ := hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 2, by omega⟩ (Nat.succ_ne_zero _)
    have hΔ_nonneg := zcross_nonneg_of_dirAngle_le (hull_v_one_sub_v0_ne_zero D hc.inj)
      (hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero _)).2 hu2
      (hullCycle_mono D hc j.val (j.val + 1) (by omega) (by omega)) (hc.start_lt_pi _ hx2_ne).le
    rcases lt_or_eq_of_le hΔ_nonneg with hΔ_pos | hΔ_zero
    · exact hullEdge_notMem_nondeg_fanTri D hc hlast_pos hb_not hba_hull hb_tri hΔ_pos
    · exact hullEdge_notMem_deg_fanTri D hc hlast_pos hb_not hb_tri hΔ_zero

end HullEdgeUniqueness

/-! ### Interior angle sum of the convex hull cycle -/

section HullAngleSum

variable {V : Type*} {H : SimpleGraph V}

private theorem hull_fan_angle_sum_eq_v0 (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v) :
    (∑ j : Fin (r + 1),
      InnerProductGeometry.angle (zpos D.pos (v ⟨j.val + 1, by omega⟩) - zpos D.pos (v 0))
        (zpos D.pos (v ⟨j.val + 2, by omega⟩) - zpos D.pos (v 0))) =
      InnerProductGeometry.angle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos (v (0 - 1)) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  let u : Fin (r + 2) → ℂ := fun m => p (v ⟨m.val + 1, by omega⟩) - p (v 0)
  have hu_ne (m : Fin (r + 2)) : u m ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hc.inj ⟨m.val + 1, by omega⟩ (Nat.succ_ne_zero _)).2
  have hd0_eq : u 0 = p (v 1) - p (v 0) :=
    congrArg (fun k => p (v k) - p (v 0)) (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm)
  have hmo_u (a b : Fin (r + 2)) (hab : a ≤ b) : dirAngle (u 0) (u a) ≤ dirAngle (u 0) (u b) :=
    hd0_eq.symm ▸ hullCycle_mono D hc a.val b.val hab (by omega)
  have hzc_u (a b : Fin (r + 2)) (hab : a ≤ b) : 0 ≤ zcross (u a) (u b) :=
    zcross_nonneg_of_dirAngle_le (hu_ne 0) (hu_ne a) (hu_ne b) (hmo_u a b hab)
      (hd0_eq ▸ (hc.start_lt_pi _
        (hull_v_sub_v0_ne_zero D hc.inj ⟨b.val + 1, by omega⟩ (Nat.succ_ne_zero _)).1).le)
  have htele : ∀ m : ℕ, (hm : m ≤ r + 1) →
      (∑ j : Fin m, InnerProductGeometry.angle (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩)) =
      InnerProductGeometry.angle (u 0) (u ⟨m, by omega⟩) := fun m => by
    induction m with
    | zero => exact fun _ => by simp [InnerProductGeometry.angle_self (hu_ne 0)]
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have ha1 := hzc_u 0 ⟨m, by omega⟩ (Fin.zero_le _)
      have ha3 := hzc_u 0 ⟨m + 1, by omega⟩ (Fin.zero_le _)
      exact angle_add_angle_eq_of_nonneg_zcross (hu_ne 0) (hu_ne ⟨m, by omega⟩)
        (hu_ne ⟨m + 1, by omega⟩) ha1
        (hzc_u ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))) ha3 (by
          rw [← dirAngle_eq_angle_of_nonneg (hu_ne 0) (hu_ne ⟨m, by omega⟩) ha1,
            ← dirAngle_eq_angle_of_nonneg (hu_ne 0) (hu_ne ⟨m + 1, by omega⟩) ha3]
          exact hmo_u ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)))
  have h0m1 : (0 : Fin (r + 3)) - 1 = ⟨r + 2, by omega⟩ :=
    sub_eq_iff_eq_add.mpr (hull_lastIdx_add_one r).symm
  simpa only [u, hd0_eq, h0m1] using htele (r + 1) le_rfl

private theorem hull_mid_vertex_angle_add (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v) (k : Fin r) :
    InnerProductGeometry.angle
        (zpos D.pos (v ⟨k.val + 3, by omega⟩) - zpos D.pos (v ⟨k.val + 2, by omega⟩))
        (zpos D.pos (v 0) - zpos D.pos (v ⟨k.val + 2, by omega⟩)) +
      InnerProductGeometry.angle
        (zpos D.pos (v ⟨k.val + 1, by omega⟩) - zpos D.pos (v ⟨k.val + 2, by omega⟩))
        (zpos D.pos (v 0) - zpos D.pos (v ⟨k.val + 2, by omega⟩)) =
      InnerProductGeometry.angle
        (zpos D.pos (v ((⟨k.val + 2, by omega⟩ : Fin (r + 3)) + 1)) -
          zpos D.pos (v ⟨k.val + 2, by omega⟩))
        (zpos D.pos (v ((⟨k.val + 2, by omega⟩ : Fin (r + 3)) - 1)) -
          zpos D.pos (v ⟨k.val + 2, by omega⟩)) := by
  let p := zpos D.pos
  let w := v ⟨k.val + 2, by omega⟩
  let prev := v ⟨k.val + 1, by omega⟩
  let next := v ⟨k.val + 3, by omega⟩
  let a := p prev - p w
  let b := p (v 0) - p w
  let c := p next - p w
  have hv_ne {i j : Fin (r + 3)} (h : i.val ≠ j.val) : p (v i) - p (v j) ≠ 0 :=
    sub_ne_zero.mpr fun heq => h (congrArg Fin.val (hc.inj (zpos_inj D.inj heq)))
  have ha : a ≠ 0 := hv_ne (by
    dsimp
    omega)
  have hb : b ≠ 0 := hv_ne (by
    dsimp
    omega)
  have hc_ne : c ≠ 0 := hv_ne (by
    dsimp
    omega)
  have hzc_u (i j : Fin (r + 2)) (hij : i ≤ j) :
      0 ≤ zcross (p (v ⟨i.val + 1, by omega⟩) - p (v 0))
        (p (v ⟨j.val + 1, by omega⟩) - p (v 0)) :=
    zcross_nonneg_of_dirAngle_le (hull_v_one_sub_v0_ne_zero D hc.inj)
      (hull_v_sub_v0_ne_zero D hc.inj ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero _)).2
      (hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero _)).2
      (hullCycle_mono D hc i.val j.val hij (by omega))
      (hc.start_lt_pi _
        (hull_v_sub_v0_ne_zero D hc.inj ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero _)).1).le
  have hcb : 0 ≤ zcross c b := zcross_tri_rot (p (v 0)) (p w) (p next) ▸
    hzc_u ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hba : 0 ≤ zcross b a := by
    dsimp only [b, a]
    rw [zcross_tri_rot (p prev) (p w) (p (v 0)), zcross_tri_rot (p (v 0)) (p prev) (p w)]
    exact hzc_u ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hca : 0 ≤ zcross c a := by
    have hz := (hc.hull ⟨k.val + 2, by omega⟩).nonneg_zcross prev
    rwa [fin_mk_add_one (by omega)] at hz
  have hle : InnerProductGeometry.angle c b ≤ InnerProductGeometry.angle c a := by
    by_cases hlt : dirAngle c b < Real.pi
    · rw [← dirAngle_eq_angle_of_nonneg hc_ne hb hcb, ← dirAngle_eq_angle_of_nonneg hc_ne ha hca]
      exact dirAngle_le_of_zcross_nonneg hc_ne hb ha hlt hba
    · have hang_cb : InnerProductGeometry.angle c b = Real.pi := by
        linarith only [not_lt.mp hlt, dirAngle_eq_angle_of_nonneg hc_ne hb hcb,
          InnerProductGeometry.angle_le_pi c b]
      rcases InnerProductGeometry.angle_eq_pi_iff.mp hang_cb with ⟨_, s, hs_neg, hb_eq⟩
      have hzc_ca0 : zcross c a = 0 :=
        le_antisymm (nonpos_of_mul_nonneg_right
          (by rwa [hb_eq, Complex.real_smul, zcross_real_mul_left] at hba) hs_neg) hca
      let t := zdot c a / ‖c‖ ^ 2
      have ha_eq : a = (t : ℂ) * c := complex_eq_proj_of_zcross_zero hc_ne hzc_ca0
      have ht_ne : t ≠ 0 := fun h0 => ha (by rw [ha_eq, h0, Complex.ofReal_zero, zero_mul])
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · rw [hang_cb, InnerProductGeometry.angle_eq_pi_iff.mpr
          ⟨hc_ne, t, ht_neg, by rw [ha_eq, ← Complex.real_smul]⟩]
      · exfalso
        have hturn := hc.turn_lt_pi ⟨k.val + 1, by omega⟩
        have hk1_p2 : (⟨k.val + 1, by omega⟩ : Fin (r + 3)) + 2 = ⟨k.val + 3, by omega⟩ :=
          Fin.ext (by
            have h2 : (2 : Fin (r + 3)).val = 2 := Nat.mod_eq_of_lt (show (2 : ℕ) < r + 3 by omega)
            simp only [Fin.val_add, h2, Nat.mod_eq_of_lt (by omega : k.val + 1 + 2 < r + 3)])
        rw [fin_mk_add_one (by omega), hk1_p2] at hturn
        have hdiv : c / (p w - p prev) = ((-t⁻¹ : ℝ) : ℂ) := by
          rw [show p w - p prev = c * ((-t : ℝ) : ℂ) by
              rw [show p w - p prev = -a by
                  dsimp only [a]
                  ring,
                ha_eq]
              push_cast
              ring,
            div_mul_eq_div_div, div_self hc_ne, one_div]
          push_cast
          rw [inv_neg]
        rw [dirAngle, hdiv, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (inv_pos.mpr ht_pos)),
          ite_eq_left Real.pi_pos.le] at hturn
        exact lt_irrefl _ hturn
  rw [fin_mk_add_one (by omega), fin_mk_sub_one (by omega),
    ← angle_add_angle_eq_of_nonneg_zcross hc_ne hb ha hcb hba hca hle,
    InnerProductGeometry.angle_comm b a]

/-- The interior angles at all `r + 3` vertices of a convex hull cycle sum to `(r + 1) * π`. -/
public theorem hull_interior_angle_sum (D : StraightLineDrawing V H) {r : ℕ}
    {v : Fin (r + 3) → V} (hc : IsHullCycle D v) :
    (∑ k : Fin (r + 3),
      InnerProductGeometry.angle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k))) =
      ((r + 1 : ℕ) : ℝ) * Real.pi := by
  let p := zpos D.pos
  let u : Fin (r + 2) → ℂ := fun m => p (v ⟨m.val + 1, by omega⟩) - p (v 0)
  let ang : Fin (r + 3) → ℝ := fun k =>
    InnerProductGeometry.angle (p (v (k + 1)) - p (v k)) (p (v (k - 1)) - p (v k))
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hu_ne (m : Fin (r + 2)) : u m ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hc.inj ⟨m.val + 1, by omega⟩ (Nat.succ_ne_zero _)).2
  have htri (j : Fin (r + 1)) :
      InnerProductGeometry.angle (u j.castSucc) (u j.succ) +
      InnerProductGeometry.angle (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
        (p (v 0) - p (v ⟨j.val + 1, by omega⟩)) +
      InnerProductGeometry.angle (p (v ⟨j.val + 1, by omega⟩) - p (v ⟨j.val + 2, by omega⟩))
        (p (v 0) - p (v ⟨j.val + 2, by omega⟩)) = Real.pi := by
    have hpi := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi (u j.castSucc)
      (hu_ne j.succ)
    have hsub_ang (a b : Fin (r + 2)) :
        InnerProductGeometry.angle (u a) (u a - u b) =
          InnerProductGeometry.angle (p (v ⟨b.val + 1, by omega⟩) - p (v ⟨a.val + 1, by omega⟩))
            (p (v 0) - p (v ⟨a.val + 1, by omega⟩)) := by
      rw [← InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm,
        show -(u a - u b) = p (v ⟨b.val + 1, by omega⟩) - p (v ⟨a.val + 1, by omega⟩) by
          dsimp only [u]
          ring,
        show -(u a) = p (v 0) - p (v ⟨a.val + 1, by omega⟩) by
          dsimp only [u]
          ring]
    rwa [hsub_ang j.castSucc j.succ, hsub_ang j.succ j.castSucc] at hpi
  have hsum_tri :
      (∑ j : Fin (r + 1), InnerProductGeometry.angle (u j.castSucc) (u j.succ)) +
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 1, by omega⟩))) +
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 1, by omega⟩) - p (v ⟨j.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 2, by omega⟩))) = ((r + 1 : ℕ) : ℝ) * Real.pi := by
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (r + 1))) = Finset.univ)
      (fun j _ => htri j)
    rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
  have hsum2 :
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 1, by omega⟩))) =
      ang 1 + ∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 3, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩)) := by
    rw [Fin.sum_univ_succ]
    refine congrArg (· + _) ?_
    dsimp only [ang]
    rw [show (1 : Fin (r + 3)) + 1 = ⟨2, by omega⟩ from h1_fin ▸ fin_mk_add_one (by omega),
      sub_self, show (⟨(0 : Fin (r + 1)).val + 1, by omega⟩ : Fin (r + 3)) = 1 from h1_fin]
    rfl
  have hsum3 :
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 1, by omega⟩) - p (v ⟨j.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 2, by omega⟩))) =
      (∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 1, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩))) + ang ⟨r + 2, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    refine congrArg (_ + ·) ?_
    dsimp only [ang]
    rw [hull_lastIdx_add_one r, fin_mk_sub_one (by omega), InnerProductGeometry.angle_comm]
    rfl
  have hmid_sum :
      (∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 3, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩))) +
      (∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 1, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩))) = ∑ k : Fin r, ang ⟨k.val + 2, by omega⟩ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hull_mid_vertex_angle_add D hc k
  have hsplit_all : (∑ k : Fin (r + 3), ang k) =
      ang 0 + (ang 1 + ((∑ k : Fin r, ang ⟨k.val + 2, by omega⟩) + ang ⟨r + 2, by omega⟩)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    rfl
  have hsum1 : (∑ j : Fin (r + 1), InnerProductGeometry.angle (u j.castSucc) (u j.succ)) = ang 0 :=
    hull_fan_angle_sum_eq_v0 D hc
  rw [hsum1, hsum2, hsum3] at hsum_tri
  rw [hsplit_all]
  linarith only [hsum_tri, hmid_sum]

end HullAngleSum

end Cslib.Incidence.PlanarEuler
