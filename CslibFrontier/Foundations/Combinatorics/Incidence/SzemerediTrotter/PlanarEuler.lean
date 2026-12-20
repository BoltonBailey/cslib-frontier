/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Drawing
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.HullAngleSum
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Straight-Line Euler Bound and Linear Crossing Lower Bound

Assembles the convex hull boundary cycle (`HullAngleSum`) and left-empty triangulation
(`LeftTriangle`) to prove the planar straight-line edge bound `e ≤ 3n - 6` and the base linear
crossing-number lower bound `e - 3n ≤ cr(D)`.

## Main results

* `Cslib.Incidence.StraightLineDrawing.edgeCount_le_three_mul_sub_six`: every crossing-free
  straight-line drawing on `n ≥ 3` vertices has at most `3n - 6` edges.
* `Cslib.Incidence.StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount`: every
  straight-line drawing on `n` vertices with `e` edges satisfies `(e : ℤ) - 3n ≤ D.crossingCount`.

## Implementation notes

* For a noncollinear maximal crossing-free drawing, every inner directed edge `(u, v)` belongs to
  a unique left empty triangle `{u, v, w}`, partitioning inner directed edges into 3-element fibers
  whose interior angles each sum to `π`.
* Comparing the triangle-wise angle sum `|T| * π` against the vertex-wise sum (bounded by `2π` at
  each interior vertex and equal to `(r + 1) * π` across the `r + 3` hull vertices) yields
  `e ≤ 3n - 6` without topological Jordan-curve machinery.
-/

namespace Cslib.Incidence

namespace PlanarEuler

section TriangulationAccounting

variable {V : Type*} {H : SimpleGraph V}

open Classical in
/-- The unique vertex forming a left empty triangle with an inner directed edge `(u, v)`, or `u`
as a fallback for non-inner pairs. -/
private noncomputable def leftTriVertex [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) (u v : V) : V :=
  if h : H.Adj u v ∧
      ∃ w₀ : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)
  then Classical.choose (exists_adj_in_leftHalf D hmcf h.1 h.2.choose_spec)
  else u

open Classical in
/-- The set of inner directed edges of `D`: directed edges `(u, v)` of `H` that have at least one
vertex strictly to their left. -/
private noncomputable def innerDirEdges [Fintype V] (D : StraightLineDrawing V H) :
    Finset (V × V) :=
  ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter fun e =>
    ∃ w : V, 0 < zcross (zpos D.pos e.2 - zpos D.pos e.1) (zpos D.pos w - zpos D.pos e.1)

private theorem mem_innerDirEdges_iff [Fintype V] (D : StraightLineDrawing V H) {u v : V} :
    (u, v) ∈ innerDirEdges D ↔
      H.Adj u v ∧
        ∃ w : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) := by
  classical
  simp only [innerDirEdges, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- The 3-vertex face finset `{e.1, e.2, leftTriVertex D hmcf e.1 e.2}` attached to a directed
edge `e`. -/
private noncomputable def leftTriFinset [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) (e : V × V) : Finset V :=
  {e.1, e.2, leftTriVertex D hmcf e.1 e.2}

private theorem leftTriVertex_spec [Finite V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) {u v : V} (huv : H.Adj u v)
    (hex : ∃ w₀ : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    IsLeftEmptyTri (zpos D.pos) H u v (leftTriVertex D hmcf u v) := by
  dsimp only [leftTriVertex]
  rw [dite_eq_left ⟨huv, hex⟩]
  exact Classical.choose_spec (exists_adj_in_leftHalf D hmcf huv hex.choose_spec)

private theorem leftTriVertex_rot [Fintype V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) {u v : V} (huv : (u, v) ∈ innerDirEdges D) :
    (v, leftTriVertex D hmcf u v) ∈ innerDirEdges D ∧
    leftTriVertex D hmcf v (leftTriVertex D hmcf u v) = u := by
  obtain ⟨huv_adj, hex⟩ := (mem_innerDirEdges_iff D).mp huv
  have hw := leftTriVertex_spec D hmcf huv_adj hex
  have hzc : 0 < zcross (zpos D.pos (leftTriVertex D hmcf u v) - zpos D.pos v)
      (zpos D.pos u - zpos D.pos v) := by
    rw [zcross_tri_rot]
    exact hw.pos_area
  have hrot : IsLeftEmptyTri (zpos D.pos) H v (leftTriVertex D hmcf u v) u :=
    ⟨hzc, huv_adj.symm, hw.adj_uw.symm, fun z hzv hzw hzu hz_mem =>
      hw.empty z hzu hzv hzw (closedTri_rot.mpr hz_mem)⟩
  exact ⟨(mem_innerDirEdges_iff D).mpr ⟨hw.adj_vw, ⟨u, hzc⟩⟩,
    exists_adj_in_leftHalf_unique D hmcf.disjoint hw.adj_vw
      (leftTriVertex_spec D hmcf hw.adj_vw ⟨u, hzc⟩) hrot⟩

private theorem leftTriVertex_eq_sorted_next_inner [Fintype V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    {u : V} {d₀ : ℂ} (hd0 : d₀ ≠ 0)
    (hall : ∀ x : V, H.Adj u x →
      ∃ w₀ : V, 0 < zcross (zpos D.pos x - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u))
    {k : ℕ} (hk3 : 3 ≤ k) {g : Fin k → V}
    (hg_mem : ∀ i, g i ∈ H.neighborFinset u)
    (hg_mono : ∀ i j : Fin k, i < j →
      dirAngle d₀ (zpos D.pos (g i) - zpos D.pos u) <
        dirAngle d₀ (zpos D.pos (g j) - zpos D.pos u))
    (hg_surj : ∀ x ∈ H.neighborFinset u, ∃ i, g i = x) (i : Fin k) :
    leftTriVertex D hmcf u (g i) = g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
    0 < zcross (zpos D.pos (g i) - zpos D.pos u)
      (zpos D.pos (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) - zpos D.pos u) := by
  let p := zpos D.pos
  let α : V → ℝ := fun x => dirAngle d₀ (p x - p u)
  let nextIdx : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let x := g i
  let y := g nextIdx
  let w := leftTriVertex D hmcf u x
  have hne_sub (t : Fin k) : p (g t) - p u ≠ 0 := sub_ne_zero.mpr fun h =>
    (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u (g t)).mp (hg_mem t))).symm (zpos_inj D.inj h)
  have hx_adj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp (hg_mem i)
  have hy_adj : H.Adj u y := (SimpleGraph.mem_neighborFinset H u y).mp (hg_mem nextIdx)
  have hw_spec := leftTriVertex_spec D hmcf hx_adj (hall x hx_adj)
  rcases hg_surj w ((SimpleGraph.mem_neighborFinset H u w).mpr hw_spec.adj_uw) with ⟨j, hjw⟩
  have hji : j ≠ i := fun hEq => hw_spec.pos_area.ne' (by
    have hwx : leftTriVertex D hmcf u x = x := hjw.symm.trans (congrArg g hEq)
    rw [hwx, zcross_self])
  have hj_eq : j = nextIdx := by
    by_contra hj_ne
    let cdist (a b : ℝ) : ℝ := if a < b then b - a else b + 2 * Real.pi - a
    have hww_ne : p w - p u ≠ 0 := hjw ▸ hne_sub j
    have hcd_xw : cdist (α x) (α w) < Real.pi := by
      dsimp only [cdist, α]
      rw [← angle_eq_dirAngle_sub hd0 (hne_sub i) hww_ne hw_spec.pos_area]
      refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi => ?_
      rcases InnerProductGeometry.angle_eq_pi_iff.mp hpi with ⟨_, s, _, hs⟩
      exact hw_spec.pos_area.ne' (by simp [p, x, w, hs, Complex.real_smul])
    have hcd_pos (a b : V) : 0 < cdist (α a) (α b) := by
      dsimp only [cdist]
      split_ifs with h
      · linarith only [h]
      · linarith only [(dirAngle_mem_Ico d₀ (p a - p u)).2, (dirAngle_mem_Ico d₀ (p b - p u)).1]
    have hzcross_of_cdist {a b : V} (ha : p a - p u ≠ 0) (hb : p b - p u ≠ 0)
        (hab : α a ≠ α b) (hpi : cdist (α a) (α b) < Real.pi) :
        0 < zcross (p a - p u) (p b - p u) := by
      dsimp only [cdist] at hpi
      split_ifs at hpi with hlt
      · exact zcross_pos_of_dirAngle_lt hd0 ha hb hlt hpi
      · exact zcross_pos_of_dirAngle_wrap hd0 ha hb (lt_of_le_of_ne (not_lt.mp hlt) hab.symm) hpi
    have hord : (α x < α y ∧ α y < α w) ∨ (α w < α x ∧ α x < α y) ∨
        (α y < α w ∧ α w < α x) := by
      have hne_val : j.val ≠ nextIdx.val := fun h => hj_ne (Fin.ext h)
      have hji_val : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rcases Nat.lt_or_ge (i.val + 1) k with hilt | hige
      · have hn_val : nextIdx.val = i.val + 1 := Nat.mod_eq_of_lt hilt
        have hxy : α x < α y := hg_mono i nextIdx (Fin.lt_def.mpr (by omega))
        rcases lt_or_gt_of_ne hji_val with hlt | hgt
        · exact Or.inr (Or.inl ⟨hjw ▸ hg_mono j i (Fin.lt_def.mpr hlt), hxy⟩)
        · exact Or.inl ⟨hxy, hjw ▸ hg_mono nextIdx j (Fin.lt_def.mpr (by omega))⟩
      · have hn_val : nextIdx.val = 0 :=
          (Nat.mod_eq_zero_of_dvd (by rw [show i.val + 1 = k by omega]))
        exact Or.inr (Or.inr ⟨hjw ▸ hg_mono nextIdx j (Fin.lt_def.mpr (by omega)),
          hjw ▸ hg_mono j i (Fin.lt_def.mpr (by omega))⟩)
    have ⟨hadd, hne_xy, hne_yw⟩ :
        cdist (α x) (α y) + cdist (α y) (α w) = cdist (α x) (α w) ∧ α x ≠ α y ∧ α y ≠ α w := by
      dsimp only [cdist]
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (h1.trans h2)]
        exact ⟨by ring, h1.ne, h2.ne⟩
      · rw [ite_eq_left h2, ite_eq_right (h1.trans h2).not_gt, ite_eq_right h1.not_gt]
        exact ⟨by ring, h2.ne, (h1.trans h2).ne'⟩
      · rw [ite_eq_right (h1.trans h2).not_gt, ite_eq_left h1, ite_eq_right h2.not_gt]
        exact ⟨by ring, (h1.trans h2).ne', h1.ne⟩
    exact no_neighbor_between_of_leftTri D hmcf.disjoint hw_spec hy_adj
      (hzcross_of_cdist (hne_sub i) (hne_sub nextIdx) hne_xy
        (by linarith only [hadd, hcd_xw, hcd_pos y w]))
      (hzcross_of_cdist (hne_sub nextIdx) hww_ne hne_yw
        (by linarith only [hadd, hcd_xw, hcd_pos x y]))
  have hwy : leftTriVertex D hmcf u (g i) = g nextIdx := hjw.symm.trans (congrArg g hj_eq)
  have hpos := hw_spec.pos_area
  rw [hwy] at hpos
  exact ⟨hwy, hpos⟩

private theorem inner_vertex_angle_sum_le [Fintype V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D) (u : V)
    (hall : ∀ x : V, H.Adj u x →
      ∃ w₀ : V, 0 < zcross (zpos D.pos x - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    (∑ x ∈ H.neighborFinset u,
      InnerProductGeometry.angle (zpos D.pos x - zpos D.pos u)
        (zpos D.pos (leftTriVertex D hmcf u x) - zpos D.pos u)) ≤
      2 * Real.pi := by
  classical
  let p := zpos D.pos
  let N := H.neighborFinset u
  by_cases hk2 : N.card ≤ 2
  · have hs := Finset.sum_le_sum fun x (_ : x ∈ N) =>
      InnerProductGeometry.angle_le_pi (p x - p u) (p (leftTriVertex D hmcf u x) - p u)
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hcast : (N.card : ℝ) ≤ 2 := by exact_mod_cast hk2
    linarith only [hs, mul_le_mul_of_nonneg_right hcast Real.pi_pos.le]
  · have hk3 : 3 ≤ N.card := by omega
    rcases Finset.card_pos.mp (by omega : 0 < N.card) with ⟨x₀, hx₀⟩
    have hd0 : p x₀ - p u ≠ 0 := sub_ne_zero.mpr fun h =>
      (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u x₀).mp hx₀)).symm (zpos_inj D.inj h)
    rcases sortedFinsetFun N (fun x => dirAngle (p x₀ - p u) (p x - p u))
        (fun x hx y hy => neighbor_dirAngle_inj D hd0
          ((SimpleGraph.mem_neighborFinset H u x).mp hx)
          ((SimpleGraph.mem_neighborFinset H u y).mp hy)) with
      ⟨g, hg_mem, hg_inj, hg_mono, hg_surj⟩
    let k := N.card
    let xs : Fin k → ℂ := fun i => p (g i) - p u
    have hxs_ne (i : Fin k) : xs i ≠ 0 := sub_ne_zero.mpr fun h =>
      (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u (g i)).mp (hg_mem i))).symm
        (zpos_inj D.inj h)
    have hnext (i : Fin k) :=
      leftTriVertex_eq_sorted_next_inner D hmcf hd0 hall hk3 hg_mem hg_mono hg_surj i
    have htele := telescoping_cycle_angle_sum hk3 (p x₀ - p u) hd0 xs hxs_ne hg_mono
      (fun i => (hnext i).2)
    have hbij : (∑ x ∈ N,
          InnerProductGeometry.angle (p x - p u) (p (leftTriVertex D hmcf u x) - p u)) =
        ∑ i : Fin k, InnerProductGeometry.angle (xs i)
          (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :=
      (Finset.sum_bij (fun i _ => g i) (fun i _ => hg_mem i) (fun _ _ _ _ h => hg_inj h)
        (fun x hx => (hg_surj x hx).elim fun i hi => ⟨i, Finset.mem_univ _, hi⟩)
        (fun i _ => by
          dsimp only [xs]
          rw [(hnext i).1])).symm
    linarith only [htele, hbij]

private theorem hull_next_ne_prev {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v) (k : Fin (r + 3)) : v (k + 1) ≠ v (k - 1) := fun h => by
  have h2 := congrArg (· - (k - 1)) (hv_inj h)
  rw [show k + 1 - (k - 1) = (2 : Fin (r + 3)) by abel, sub_self] at h2
  have h4 : (2 : ℕ) % (r + 3) = 0 := congrArg Fin.val h2
  rw [Nat.mod_eq_of_lt (by omega)] at h4
  omega

/-- Angular ordering invariants for a neighbor `x` of a hull vertex `v k`, bounded between the
outgoing hull ray `(v k, v (k + 1))` and the incoming hull ray `(v k, v (k - 1))`. -/
private structure HullNeighborBounds (D : StraightLineDrawing V H) {r : ℕ}
    (v : Fin (r + 3) → V) (k : Fin (r + 3)) (x : V) : Prop where
  left_of_next :
    0 ≤ zcross (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos x - zpos D.pos (v k))
  right_of_prev :
    0 ≤ zcross (zpos D.pos x - zpos D.pos (v k)) (zpos D.pos (v (k - 1)) - zpos D.pos (v k))
  angle_le_prev :
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos x - zpos D.pos (v k)) ≤
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k))
  prev_angle_le_pi :
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
      (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) ≤ Real.pi

private theorem hull_vertex_neighbor_dirAngle_bounds [Fintype V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (k : Fin (r + 3)) {x : V} (hx : x ∈ H.neighborFinset (v k)) :
    HullNeighborBounds D v k x := by
  let p := zpos D.pos
  let u := v k
  let nxt := v (k + 1)
  let prv := v (k - 1)
  let d₀ := p nxt - p u
  have hprv_adj : H.Adj u prv := (sub_add_cancel k 1 ▸ hc.adj (k - 1)).symm
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj (hc.adj k)).symm (zpos_inj D.inj h)
  have hprv_ne : p prv - p u ≠ 0 :=
    sub_ne_zero.mpr fun h => (H.ne_of_adj hprv_adj).symm (zpos_inj D.inj h)
  have hx_ne : p x - p u ≠ 0 := sub_ne_zero.mpr fun h =>
    (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u x).mp hx)).symm (zpos_inj D.inj h)
  have hzc1 : 0 ≤ zcross d₀ (p x - p u) := (hc.hull k).nonneg_zcross x
  have hzc2 : 0 ≤ zcross (p x - p u) (p prv - p u) := by
    have hz := (hc.hull (k - 1)).nonneg_zcross x
    rw [sub_add_cancel] at hz
    exact zcross_tri_rot (p prv) (p u) (p x) ▸ hz
  have hprv_zc : 0 ≤ zcross d₀ (p prv - p u) := (hc.hull k).nonneg_zcross prv
  have hprv_pi : dirAngle d₀ (p prv - p u) ≤ Real.pi := by
    rw [dirAngle_eq_angle_of_nonneg hd0 hprv_ne hprv_zc]
    exact InnerProductGeometry.angle_le_pi _ _
  refine ⟨hzc1, hzc2, ?_, hprv_pi⟩
  by_cases hpi : dirAngle d₀ (p x - p u) < Real.pi
  · exact dirAngle_le_of_zcross_nonneg hd0 hx_ne hprv_ne hpi hzc2
  · have hx_ang : InnerProductGeometry.angle d₀ (p x - p u) = Real.pi := by
      linarith only [hpi, dirAngle_eq_angle_of_nonneg hd0 hx_ne hzc1,
        InnerProductGeometry.angle_le_pi d₀ (p x - p u)]
    rcases InnerProductGeometry.angle_eq_pi_iff.mp hx_ang with ⟨_, s, hs_neg, hx_eq⟩
    have hzc_p : zcross d₀ (p prv - p u) = 0 := le_antisymm (nonpos_of_mul_nonneg_right
      (by rwa [hx_eq, Complex.real_smul, zcross_real_mul_left] at hzc2) hs_neg) hprv_zc
    let t := zdot d₀ (p prv - p u) / ‖d₀‖ ^ 2
    have hs_zc : p prv - p u = (t : ℂ) * d₀ := complex_eq_proj_of_zcross_zero hd0 hzc_p
    have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp fun ht_pos => hull_next_ne_prev hc.inj k
      (neighbor_dirAngle_inj D hd0 (hc.adj k) hprv_adj (by rw [hs_zc, dirAngle_real_mul ht_pos])))
      fun h0 => hprv_ne (by rw [hs_zc, h0, Complex.ofReal_zero, zero_mul])
    have hprv_eq : dirAngle d₀ (p prv - p u) = Real.pi := by
      rw [dirAngle_eq_angle_of_nonneg hd0 hprv_ne hprv_zc]
      exact InnerProductGeometry.angle_eq_pi_iff.mpr
        ⟨hd0, t, ht_neg, by rw [hs_zc, ← Complex.real_smul]⟩
    linarith only [hx_ang, dirAngle_eq_angle_of_nonneg hd0 hx_ne hzc1, hprv_eq]

private theorem hull_vertex_alpha_lt_prv [Fintype V] [DecidableEq V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (k : Fin (r + 3)) {x : V} (hx : x ∈ H.neighborFinset (v k) \ {v (k - 1)}) :
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos x - zpos D.pos (v k)) <
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) :=
  lt_of_le_of_ne
    (hull_vertex_neighbor_dirAngle_bounds D hc k (Finset.sdiff_subset hx)).angle_le_prev
    fun heq => (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr (neighbor_dirAngle_inj D
      (sub_ne_zero.mpr fun h => (H.ne_of_adj (hc.adj k)).symm (zpos_inj D.inj h))
      ((SimpleGraph.mem_neighborFinset H (v k) x).mp (Finset.sdiff_subset hx))
      (sub_add_cancel k 1 ▸ hc.adj (k - 1)).symm heq))

private theorem hull_vertex_exists_left_of_neighbor [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (k : Fin (r + 3)) {x : V} (hx : x ∈ H.neighborFinset (v k) \ {v (k - 1)}) :
    ∃ w₀ : V, 0 < zcross (zpos D.pos x - zpos D.pos (v k)) (zpos D.pos w₀ - zpos D.pos (v k)) := by
  let p := zpos D.pos
  let u := v k
  let d₀ := p (v (k + 1)) - p u
  let prv := v (k - 1)
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj (hc.adj k)).symm (zpos_inj D.inj h)
  have hprv_ne : p prv - p u ≠ 0 := sub_ne_zero.mpr fun h =>
    (H.ne_of_adj (sub_add_cancel k 1 ▸ hc.adj (k - 1)).symm).symm (zpos_inj D.inj h)
  have hxN : x ∈ H.neighborFinset u := Finset.sdiff_subset hx
  have hx_ne : p x - p u ≠ 0 := sub_ne_zero.mpr fun h =>
    (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u x).mp hxN)).symm (zpos_inj D.inj h)
  have hbd := hull_vertex_neighbor_dirAngle_bounds D hc k hxN
  by_cases hdiff : dirAngle d₀ (p prv - p u) - dirAngle d₀ (p x - p u) < Real.pi
  · exact ⟨prv, zcross_pos_of_dirAngle_lt hd0 hx_ne hprv_ne
      (hull_vertex_alpha_lt_prv D hc k hx) hdiff⟩
  · have hx0 : dirAngle d₀ (p x - p u) = 0 := by
      linarith only [(dirAngle_mem_Ico d₀ (p x - p u)).1, hbd.prev_angle_le_pi, hdiff]
    rcases exists_pos_scale_of_dirAngle_eq hd0 hd0 hx_ne (by rw [dirAngle_self hd0, hx0]) with
      ⟨rx, hrx, hpx⟩
    rcases zcross_noncollinear_left D hnoncol (hc.hull k).ne (hc.hull k).nonneg_zcross with
      ⟨w₀, hw₀⟩
    exact ⟨w₀, by
      rw [hpx, zcross_real_mul_left]
      exact mul_pos hrx hw₀⟩

private theorem hull_vertex_leftTri_eq_next [Fintype V] [DecidableEq V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v)
    (k : Fin (r + 3)) {m : ℕ} {g : Fin m → V}
    (hg_mem : ∀ j, g j ∈ H.neighborFinset (v k) \ {v (k - 1)})
    (hg_mono : ∀ i j : Fin m, i < j →
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos (g i) - zpos D.pos (v k)) <
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos (g j) - zpos D.pos (v k)))
    (hg_surj : ∀ x ∈ H.neighborFinset (v k) \ {v (k - 1)}, ∃ i, g i = x) (j : Fin m) :
    leftTriVertex D hmcf (v k) (g j) =
      if h : j.val + 1 < m then g ⟨j.val + 1, h⟩ else v (k - 1) := by
  let p := zpos D.pos
  let u := v k
  let prv := v (k - 1)
  let d₀ := p (v (k + 1)) - p u
  let α : V → ℝ := fun x => dirAngle d₀ (p x - p u)
  let x := g j
  let w := leftTriVertex D hmcf u x
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj (hc.adj k)).symm (zpos_inj D.inj h)
  have hxN : x ∈ H.neighborFinset u := Finset.sdiff_subset (hg_mem j)
  have hx_adj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp hxN
  have hx_ne : p x - p u ≠ 0 :=
    sub_ne_zero.mpr fun h => (H.ne_of_adj hx_adj).symm (zpos_inj D.inj h)
  have hw_spec := leftTriVertex_spec D hmcf hx_adj
    (hull_vertex_exists_left_of_neighbor D hnoncol hc k (hg_mem j))
  have hw_N : w ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u w).mpr hw_spec.adj_uw
  have hw_ne : p w - p u ≠ 0 :=
    sub_ne_zero.mpr fun h => (H.ne_of_adj hw_spec.adj_uw).symm (zpos_inj D.inj h)
  have hbd_x := hull_vertex_neighbor_dirAngle_bounds D hc k hxN
  have hbd_w := hull_vertex_neighbor_dirAngle_bounds D hc k hw_N
  have hx_lt_w : α x < α w := dirAngle_lt_of_zcross_pos hd0 hx_ne hw_ne
    (hbd_x.angle_le_prev.trans hbd_x.prev_angle_le_pi) hw_spec.pos_area
  have hdiff_lt : α w - α x < Real.pi := by
    rcases eq_or_lt_of_le (hbd_w.angle_le_prev.trans hbd_w.prev_angle_le_pi) with hw_eq | hw_lt
    · rcases eq_or_lt_of_le (dirAngle_mem_Ico d₀ (p x - p u)).1 with hx0 | hx_pos
      · exfalso
        rcases exists_pos_scale_of_dirAngle_eq hd0 hd0 hx_ne (by rw [dirAngle_self hd0, ← hx0]) with
          ⟨sx, _, hsx⟩
        rcases InnerProductGeometry.angle_eq_pi_iff.mp
            ((dirAngle_eq_angle_of_nonneg hd0 hw_ne hbd_w.left_of_next).symm.trans hw_eq) with
          ⟨_, sw, _, hsw⟩
        exact hw_spec.pos_area.ne' (by simp [p, u, x, w, hsx, hsw, Complex.real_smul])
      · linarith only [hw_eq, hx_pos]
    · linarith only [hw_lt, (dirAngle_mem_Ico d₀ (p x - p u)).1]
  split_ifs with hjm
  · let y := g ⟨j.val + 1, hjm⟩
    have hy_adj : H.Adj u y :=
      (SimpleGraph.mem_neighborFinset H u y).mp (Finset.sdiff_subset (hg_mem ⟨j.val + 1, hjm⟩))
    have hy_ne : p y - p u ≠ 0 :=
      sub_ne_zero.mpr fun h => (H.ne_of_adj hy_adj).symm (zpos_inj D.inj h)
    have hxy_α : α x < α y := hg_mono j ⟨j.val + 1, hjm⟩ (Fin.mk_lt_mk.mpr (by omega))
    by_contra hwy
    have hyw_α : α y < α w := by
      by_cases hwp : w = prv
      · exact hwp ▸ hull_vertex_alpha_lt_prv D hc k (hg_mem ⟨j.val + 1, hjm⟩)
      · rcases hg_surj w (Finset.mem_sdiff.mpr ⟨hw_N, Finset.mem_singleton.not.mpr hwp⟩) with
          ⟨i, hiw⟩
        have hj_lt_i : j < i := by_contra fun hle => (eq_or_lt_of_le (not_lt.mp hle)).elim
          (fun h => hx_lt_w.ne (congrArg α ((congrArg g h).symm.trans hiw)))
          (fun h => hx_lt_w.not_gt (hiw ▸ hg_mono i j h))
        exact hiw ▸ hg_mono ⟨j.val + 1, hjm⟩ i (Fin.mk_lt_mk.mpr (lt_of_le_of_ne
          (Nat.succ_le_of_lt hj_lt_i)
          fun heq => hwy (hiw.symm.trans (congrArg g (Fin.ext heq.symm)))))
    exact no_neighbor_between_of_leftTri D hmcf.disjoint hw_spec hy_adj
      (zcross_pos_of_dirAngle_lt hd0 hx_ne hy_ne hxy_α (by linarith only [hdiff_lt, hyw_α]))
      (zcross_pos_of_dirAngle_lt hd0 hy_ne hw_ne hyw_α (by linarith only [hdiff_lt, hxy_α]))
  · by_contra hwp
    rcases hg_surj w (Finset.mem_sdiff.mpr ⟨hw_N, Finset.mem_singleton.not.mpr hwp⟩) with ⟨i, hiw⟩
    exact (eq_or_lt_of_le (Fin.le_iff_val_le_val.mpr (by omega : i.val ≤ j.val))).elim
      (fun h => hx_lt_w.ne (congrArg α ((congrArg g h).symm.trans hiw)))
      (fun h => hx_lt_w.not_gt (hiw ▸ hg_mono i j h))

private theorem hull_vertex_angle_sum_eq [Fintype V] [DecidableEq V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v) (k : Fin (r + 3)) :
    (∑ x ∈ H.neighborFinset (v k) \ {v (k - 1)},
      InnerProductGeometry.angle (zpos D.pos x - zpos D.pos (v k))
        (zpos D.pos (leftTriVertex D hmcf (v k) x) - zpos D.pos (v k))) =
      InnerProductGeometry.angle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) := by
  classical
  let p := zpos D.pos
  let u := v k
  let nxt := v (k + 1)
  let prv := v (k - 1)
  let N_in := H.neighborFinset u \ {prv}
  let d₀ := p nxt - p u
  have hprv_adj : H.Adj u prv := (sub_add_cancel k 1 ▸ hc.adj (k - 1)).symm
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj (hc.adj k)).symm (zpos_inj D.inj h)
  have hnxt_mem : nxt ∈ N_in := Finset.mem_sdiff.mpr
    ⟨(SimpleGraph.mem_neighborFinset H u nxt).mpr (hc.adj k),
      Finset.mem_singleton.not.mpr (hull_next_ne_prev hc.inj k)⟩
  rcases sortedFinsetFun N_in (fun x => dirAngle d₀ (p x - p u))
      (fun x hx y hy => neighbor_dirAngle_inj D hd0
        ((SimpleGraph.mem_neighborFinset H u x).mp (Finset.sdiff_subset hx))
        ((SimpleGraph.mem_neighborFinset H u y).mp (Finset.sdiff_subset hy))) with
    ⟨g, hg_mem, hg_inj, hg_mono, hg_surj⟩
  let m := N_in.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨nxt, hnxt_mem⟩
  have hg0 : g ⟨0, hm_pos⟩ = nxt := by_contra fun hne => by
    rcases hg_surj nxt hnxt_mem with ⟨i0, hi0⟩
    have hlt := hg_mono ⟨0, hm_pos⟩ i0 (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _))
      fun h0 => hne ((congrArg g h0).trans hi0))
    rw [hi0, dirAngle_self hd0] at hlt
    linarith only [hlt, (dirAngle_mem_Ico d₀ (p (g ⟨0, hm_pos⟩) - p u)).1]
  let xs : Fin (m + 1) → ℂ := fun i =>
    if h : i.val < m then p (g ⟨i.val, h⟩) - p u else p prv - p u
  have hxs0 : xs 0 = d₀ := by simp only [xs, Fin.val_zero, hm_pos, ↓reduceDIte, hg0, d₀]
  have hlast : xs (Fin.last m) = p prv - p u := by
    simp only [xs, Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hxs_ne (i : Fin (m + 1)) : xs i ≠ 0 := by
    dsimp only [xs]
    split_ifs with hi
    · exact sub_ne_zero.mpr fun h => (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u _).mp
        (Finset.sdiff_subset (hg_mem ⟨i.val, hi⟩)))).symm (zpos_inj D.inj h)
    · exact sub_ne_zero.mpr fun h => (H.ne_of_adj hprv_adj).symm (zpos_inj D.inj h)
  have hxs_mono (i j : Fin (m + 1)) (hij : i < j) :
      dirAngle (xs 0) (xs i) < dirAngle (xs 0) (xs j) := by
    rw [hxs0]
    dsimp only [xs]
    split_ifs with hi hj hj
    · exact hg_mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · exact hull_vertex_alpha_lt_prv D hc k (hg_mem ⟨i.val, hi⟩)
    · exact absurd (Fin.lt_def.mp hij) (by omega)
    · exact absurd (Fin.lt_def.mp hij) (by omega)
  have hxs_succ (j : Fin m) : xs j.succ = p (leftTriVertex D hmcf u (g j)) - p u := by
    dsimp only [xs]
    rw [hull_vertex_leftTri_eq_next D hmcf hnoncol hc k hg_mem hg_mono hg_surj j]
    simp only [Fin.val_succ]
    split_ifs <;> rfl
  have hxs_cast (j : Fin m) : xs j.castSucc = p (g j) - p u := by
    simp only [xs, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
  have htele := telescoping_arc_angle_sum xs hxs_ne hxs_mono (fun j => by
      rw [hxs_cast j, hxs_succ j]
      exact (leftTriVertex_spec D hmcf
        ((SimpleGraph.mem_neighborFinset H u _).mp (Finset.sdiff_subset (hg_mem j)))
        (hull_vertex_exists_left_of_neighbor D hnoncol hc k (hg_mem j))).pos_area)
    (by
      rw [hxs0, hlast]
      exact (hc.hull k).nonneg_zcross prv)
  rw [hxs0, hlast] at htele
  rw [← htele]
  exact (Finset.sum_bij (fun j _ => g j) (fun j _ => hg_mem j) (fun _ _ _ _ h => hg_inj h)
    (fun x hx => (hg_surj x hx).elim fun j hj => ⟨j, Finset.mem_univ _, hj⟩)
    (fun j _ => by rw [hxs_cast j, hxs_succ j])).symm

open Classical in
private theorem outer_dirEdges_eq_rev_hull [Fintype V] (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v) :
    ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
        (fun e => ¬ ∃ w : V, 0 < zcross (zpos D.pos e.2 - zpos D.pos e.1)
          (zpos D.pos w - zpos D.pos e.1)) =
      (Finset.univ : Finset (Fin (r + 3))).image fun k => (v (k + 1), v k) := by
  let p := zpos D.pos
  ext ⟨b, a⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_lt]
  constructor
  · rintro ⟨hba, hle⟩
    have hab_hull : IsHullEdge p a b := ⟨H.ne_of_adj hba.symm, fun w => by
      linarith only [hle w, zcross_sub_swap (p a) (p b) (p w)]⟩
    rcases hullEdge_eq_of_isHullEdge D hnoncol hc hab_hull hba.symm with ⟨k, rfl, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, hEq⟩
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
    exact ⟨(hc.adj k).symm, fun w => by
      linarith only [(hc.hull k).nonneg_zcross w, zcross_sub_swap (p (v (k + 1))) (p (v k)) (p w)]⟩

open Classical in
private theorem leftTri_fiber_eq [Fintype V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) {u x : V} (hux : (u, x) ∈ innerDirEdges D) :
    (innerDirEdges D).filter (fun e' => leftTriFinset D hmcf e' = leftTriFinset D hmcf (u, x)) =
      {(u, x), (x, leftTriVertex D hmcf u x), (leftTriVertex D hmcf u x, u)} := by
  let p := zpos D.pos
  obtain ⟨hux_adj, hux_in⟩ := (mem_innerDirEdges_iff D).mp hux
  let w := leftTriVertex D hmcf u x
  have hw := leftTriVertex_spec D hmcf hux_adj hux_in
  obtain ⟨hx_in, hrot1⟩ := leftTriVertex_rot D hmcf hux
  obtain ⟨hw_in', hwu'⟩ := leftTriVertex_rot D hmcf hx_in
  have hw_in : (w, u) ∈ innerDirEdges D := hrot1 ▸ hw_in'
  have hwu : leftTriVertex D hmcf w u = x := hrot1 ▸ hwu'
  have het_xw : leftTriFinset D hmcf (x, w) = leftTriFinset D hmcf (u, x) := by
    dsimp only [leftTriFinset]
    rw [hrot1, Finset.pair_comm w u, Finset.insert_comm x u]
  have het_wu : leftTriFinset D hmcf (w, u) = leftTriFinset D hmcf (u, x) := by
    dsimp only [leftTriFinset]
    rw [hwu, Finset.insert_comm w u, Finset.pair_comm w x]
  ext ⟨u', x'⟩
  rw [Finset.mem_filter]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨he'_in, het'⟩
    obtain ⟨he'_adj, he'_left⟩ := (mem_innerDirEdges_iff D).mp he'_in
    have hw' := leftTriVertex_spec D hmcf he'_adj he'_left
    have hmem {a : V} (ha : a ∈ leftTriFinset D hmcf (u', x')) : a = u ∨ a = x ∨ a = w := by
      rw [het'] at ha
      simpa only [leftTriFinset, Finset.mem_insert, Finset.mem_singleton] using ha
    have hu' : u' = u ∨ u' = x ∨ u' = w := hmem (Finset.mem_insert_self _ _)
    have hx' : x' = u ∨ x' = x ∨ x' = w :=
      hmem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hw'm : leftTriVertex D hmcf u' x' = u ∨ leftTriVertex D hmcf u' x' = x ∨
        leftTriVertex D hmcf u' x' = w :=
      hmem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hpos := hw.pos_area
    have hpos' := hw'.pos_area
    have hne_ux : u' ≠ x' := he'_adj.ne
    have hne_uw : u' ≠ leftTriVertex D hmcf u' x' := hw'.adj_uw.ne
    have hne_xw : x' ≠ leftTriVertex D hmcf u' x' := hw'.adj_vw.ne
    rcases hu' with hu' | hu' | hu'
    · rcases hx' with hx' | hx' | hx'
      · exact (hne_ux (hu'.trans hx'.symm)).elim
      · exact Or.inl ⟨hu', hx'⟩
      · rcases hw'm with hw'm | hw'm | hw'm
        · exact (hne_uw (hu'.trans hw'm.symm)).elim
        · rw [hw'm, hu', hx', zcross_antisymm] at hpos'
          linarith only [hpos, hpos']
        · exact (hne_xw (hx'.trans hw'm.symm)).elim
    · rcases hx' with hx' | hx' | hx'
      · rcases hw'm with hw'm | hw'm | hw'm
        · exact (hne_xw (hx'.trans hw'm.symm)).elim
        · exact (hne_uw (hu'.trans hw'm.symm)).elim
        · rw [hw'm, hu', hx', zcross_antisymm, zcross_tri_rot] at hpos'
          linarith only [hpos, hpos']
      · exact (hne_ux (hu'.trans hx'.symm)).elim
      · exact Or.inr (Or.inl ⟨hu', hx'⟩)
    · rcases hx' with hx' | hx' | hx'
      · exact Or.inr (Or.inr ⟨hu', hx'⟩)
      · rcases hw'm with hw'm | hw'm | hw'm
        · rw [hw'm, hu', hx', zcross_antisymm, zcross_tri_rot, zcross_tri_rot] at hpos'
          linarith only [hpos, hpos']
        · exact (hne_xw (hx'.trans hw'm.symm)).elim
        · exact (hne_uw (hu'.trans hw'm.symm)).elim
      · exact (hne_ux (hu'.trans hx'.symm)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hux, rfl⟩
    · exact ⟨hx_in, het_xw⟩
    · exact ⟨hw_in, het_wu⟩

open Classical in
private theorem inner_dirEdges_card_and_angle_sum [Fintype V] (D : StraightLineDrawing V H)
    (hmcf : IsMaxCrossingFree D) :
    (innerDirEdges D).card = 3 * ((innerDirEdges D).image (leftTriFinset D hmcf)).card ∧
    (∑ e ∈ innerDirEdges D,
      InnerProductGeometry.angle (zpos D.pos e.2 - zpos D.pos e.1)
        (zpos D.pos (leftTriVertex D hmcf e.1 e.2) - zpos D.pos e.1)) =
      (((innerDirEdges D).image (leftTriFinset D hmcf)).card : ℝ) * Real.pi := by
  let p := zpos D.pos
  let triNext := leftTriVertex D hmcf
  let E_in := innerDirEdges D
  let edgeTri := leftTriFinset D hmcf
  let T := E_in.image edgeTri
  have hfiber (t : Finset V) (ht : t ∈ T) : ∃ u x : V,
      (u, x) ∈ E_in ∧
      E_in.filter (fun e' => edgeTri e' = t) = {(u, x), (x, triNext u x), (triNext u x, u)} ∧
      (u, x) ∉ ({(x, triNext u x), (triNext u x, u)} : Finset (V × V)) ∧
      (x, triNext u x) ∉ ({(triNext u x, u)} : Finset (V × V)) := by
    rcases Finset.mem_image.mp ht with ⟨⟨u, x⟩, hux, rfl⟩
    obtain ⟨hux_adj, hux_in⟩ := (mem_innerDirEdges_iff D).mp hux
    have hw := leftTriVertex_spec D hmcf hux_adj hux_in
    refine ⟨u, x, hux, leftTri_fiber_eq D hmcf hux, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact H.ne_of_adj hux_adj h
      · exact H.ne_of_adj hw.adj_uw h
    · simp only [Finset.mem_singleton, Prod.ext_iff]
      exact fun ⟨h, _⟩ => H.ne_of_adj hw.adj_vw h
  constructor
  · rw [Finset.card_eq_sum_card_image edgeTri E_in]
    have hfc (t : Finset V) (ht : t ∈ T) : (E_in.filter (fun e' => edgeTri e' = t)).card = 3 := by
      rcases hfiber t ht with ⟨_, _, _, hfeq, h12, h23⟩
      rw [hfeq, Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
        Finset.card_singleton]
    rw [Finset.sum_congr rfl hfc, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := E_in) (t := T)
      (fun e he => Finset.mem_image_of_mem edgeTri he)]
    have hterm (t : Finset V) (ht : t ∈ T) :
        ∑ e ∈ E_in.filter (fun e' => edgeTri e' = t),
          InnerProductGeometry.angle (p e.2 - p e.1) (p (triNext e.1 e.2) - p e.1) = Real.pi := by
      rcases hfiber t ht with ⟨u, x, hux, hfeq, h12, h23⟩
      obtain ⟨hux_adj, hux_in⟩ := (mem_innerDirEdges_iff D).mp hux
      have hw := leftTriVertex_spec D hmcf hux_adj hux_in
      obtain ⟨hx_in, hrot1⟩ := leftTriVertex_rot D hmcf hux
      obtain ⟨_, hwu'⟩ := leftTriVertex_rot D hmcf hx_in
      have hwu : leftTriVertex D hmcf (leftTriVertex D hmcf u x) u = x := by rwa [hrot1] at hwu'
      rw [hfeq, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      dsimp only [triNext]
      rw [hrot1, hwu]
      have hpi := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi
        (p x - p u) (y := p (triNext u x) - p u)
        (fun h0 => hw.pos_area.ne' (by simp [p, triNext, h0]))
      have h2 : InnerProductGeometry.angle (p x - p u) ((p x - p u) - (p (triNext u x) - p u)) =
          InnerProductGeometry.angle (p (triNext u x) - p x) (p u - p x) := by
        rw [← InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm,
          show -((p x - p u) - (p (triNext u x) - p u)) = p (triNext u x) - p x by ring,
          show -(p x - p u) = p u - p x by ring]
      have h3 : InnerProductGeometry.angle (p (triNext u x) - p u)
          ((p (triNext u x) - p u) - (p x - p u)) =
          InnerProductGeometry.angle (p u - p (triNext u x)) (p x - p (triNext u x)) := by
        rw [← InnerProductGeometry.angle_neg_neg,
          show -(p (triNext u x) - p u) = p u - p (triNext u x) by ring,
          show -((p (triNext u x) - p u) - (p x - p u)) = p x - p (triNext u x) by ring]
      rw [h2, h3] at hpi
      linarith only [hpi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private theorem max_crossingFree_edgeCount_le_aux [Fintype V] [DecidableRel H.Adj]
    (D : StraightLineDrawing V H) (hmcf : IsMaxCrossingFree D)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hc : IsHullCycle D v) :
    H.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  let p := zpos D.pos
  let E_dir : Finset (V × V) := Finset.univ.filter fun e => H.Adj e.1 e.2
  have hE_dir : E_dir.card = 2 * H.edgeFinset.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow (u : V) : (∑ w : V, if H.Adj u w then 1 else 0) = H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (Finset.ext fun w => by simp [SimpleGraph.mem_neighborFinset])
        fun _ _ => rfl
    simp_rw [hrow, SimpleGraph.sum_degrees_eq_twice_card_edges]
  let isInner : V × V → Prop := fun e => ∃ w : V, 0 < zcross (p e.2 - p e.1) (p w - p e.1)
  let E_in := innerDirEdges D
  let E_out := E_dir.filter fun e => ¬ isInner e
  have hE_split : E_dir.card = E_in.card + E_out.card :=
    (Finset.card_filter_add_card_filter_not (p := isInner) (s := E_dir)).symm.trans
      (congrArg (· + E_out.card) (congrArg Finset.card (Finset.ext fun ⟨u, w⟩ => by
        simp only [E_in, E_dir, isInner, p, mem_innerDirEdges_iff, Finset.mem_filter,
          Finset.mem_univ, true_and])))
  have hE_out_eq : E_out = Finset.univ.image fun k : Fin (r + 3) => (v (k + 1), v k) := by
    convert outer_dirEdges_eq_rev_hull D hnoncol hc
  have hE_out_card : E_out.card = r + 3 := by
    rw [hE_out_eq, Finset.card_image_of_injective _ (fun _ _ h => hc.inj (Prod.ext_iff.mp h).2),
      Finset.card_univ, Fintype.card_fin]
  let T := E_in.image (leftTriFinset D hmcf)
  let triAngle : V × V → ℝ := fun e =>
    InnerProductGeometry.angle (p e.2 - p e.1) (p (leftTriVertex D hmcf e.1 e.2) - p e.1)
  obtain ⟨hE_in_card, hT_angle⟩ := inner_dirEdges_card_and_angle_sum D hmcf
  change E_in.card = 3 * T.card at hE_in_card
  let S_hull : Finset V := Finset.univ.image v
  have hS_card : S_hull.card = r + 3 := by
    rw [Finset.card_image_of_injective _ hc.inj, Finset.card_univ, Fintype.card_fin]
  have hr_le_n : r + 3 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S_hull
  have hV_sum : (∑ e ∈ E_in, triAngle e) =
      ∑ u : V, ∑ x ∈ Finset.univ.filter (fun y => (u, y) ∈ E_in), triAngle (u, x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := E_in) (t := Finset.univ) (g := Prod.fst)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => Eq.symm <| Finset.sum_bij (fun x _ => (u, x))
      (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).2)
      (fun ⟨_, y'⟩ he =>
        let ⟨h1, h2⟩ := Finset.mem_filter.mp he
        ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ h1⟩, Prod.ext h2.symm rfl⟩)
      (fun _ _ => rfl)
  have hmem_out (u y : V) : (u, y) ∈ E_out ↔ ∃ k : Fin (r + 3), v (k + 1) = u ∧ v k = y := by
    rw [hE_out_eq, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.ext_iff]
  have hN_in_not_hull (u : V) (hu : u ∉ S_hull) :
      Finset.univ.filter (fun y => (u, y) ∈ E_in) = H.neighborFinset u := Finset.ext fun y => by
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_innerDirEdges_iff]
    refine ⟨fun ⟨_, hadj, _⟩ => hadj,
      fun hadj => ⟨Finset.mem_univ _, hadj, by_contra fun hnot => ?_⟩⟩
    obtain ⟨k, hk, _⟩ := (hmem_out u y).mp (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hnot⟩)
    exact hu (Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, hk⟩)
  have hN_in_hull (k : Fin (r + 3)) :
      Finset.univ.filter (fun y => (v k, y) ∈ E_in) = H.neighborFinset (v k) \ {v (k - 1)} :=
    Finset.ext fun y => by
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset, mem_innerDirEdges_iff]
      refine ⟨fun ⟨_, hadj, hleft⟩ => ⟨hadj, fun hyeq =>
        (Finset.mem_filter.mp ((hmem_out (v k) (v (k - 1))).mpr
          ⟨k - 1, by rw [sub_add_cancel], rfl⟩)).2 (hyeq ▸ hleft)⟩,
        fun ⟨hadj, hne⟩ => ⟨Finset.mem_univ _, hadj, by_contra fun hnot => ?_⟩⟩
      obtain ⟨m, hm1, hm2⟩ := (hmem_out (v k) y).mp (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hnot⟩)
      exact hne (hm2.symm.trans (congrArg v (eq_sub_of_add_eq (hc.inj hm1))))
  have hsplit_V : (∑ e ∈ E_in, triAngle e) =
      (∑ u ∈ Finset.univ \ S_hull, ∑ x ∈ H.neighborFinset u, triAngle (u, x)) +
      (∑ k : Fin (r + 3),
        InnerProductGeometry.angle (p (v (k + 1)) - p (v k)) (p (v (k - 1)) - p (v k))) := by
    rw [hV_sum, ← Finset.sum_sdiff (Finset.subset_univ S_hull)]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun u hu => by rw [hN_in_not_hull u (Finset.mem_sdiff.mp hu).2]) ?_
    rw [Finset.sum_image (fun _ _ _ _ h => hc.inj h)]
    exact Finset.sum_congr rfl fun k _ =>
      (hN_in_hull k).symm ▸ hull_vertex_angle_sum_eq D hmcf hnoncol hc k
  have hbd_inner : (∑ u ∈ Finset.univ \ S_hull, ∑ x ∈ H.neighborFinset u, triAngle (u, x)) ≤
      ((Fintype.card V - (r + 3) : ℕ) : ℝ) * (2 * Real.pi) := by
    have hs := Finset.sum_le_sum (s := Finset.univ \ S_hull) fun u hu =>
      inner_vertex_angle_sum_le D hmcf u fun x hadj => by
        have hmem := (SimpleGraph.mem_neighborFinset H u x).mpr hadj
        rw [← hN_in_not_hull u (Finset.mem_sdiff.mp hu).2] at hmem
        exact ((mem_innerDirEdges_iff D).mp (Finset.mem_filter.mp hmem).2).2
    rwa [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S_hull),
      Finset.card_univ, hS_card, nsmul_eq_mul] at hs
  have hT_pi_le : (T.card : ℝ) * Real.pi ≤
      ((2 * (Fintype.card V - (r + 3)) + (r + 1) : ℕ) : ℝ) * Real.pi := by
    cast_linarith only [hT_angle, hsplit_V, hbd_inner, hull_interior_angle_sum D hc]
  have hT_le : T.card ≤ 2 * (Fintype.card V - (r + 3)) + (r + 1) :=
    Nat.cast_le.mp (le_of_mul_le_mul_right hT_pi_le Real.pi_pos)
  omega

end TriangulationAccounting

end PlanarEuler

/-- Euler straight-line planar edge bound: any crossing-free straight-line drawing
on `n ≥ 3` vertices has at most `3n - 6` edges. -/
public theorem StraightLineDrawing.edgeCount_le_three_mul_sub_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hn : 3 ≤ Fintype.card V) (hcr : D.crossingCount = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  rcases PlanarEuler.exists_max_crossingFree D hcr with ⟨H, DH, hGH, _, hmcf⟩
  refine le_trans (Finset.card_le_card (SimpleGraph.edgeFinset_mono hGH)) ?_
  by_cases hcol : ∀ a b c : V,
      PlanarEuler.cross2 (PlanarEuler.sub2 (DH.pos b) (DH.pos a))
        (PlanarEuler.sub2 (DH.pos c) (DH.pos a)) = 0
  · exact PlanarEuler.edgeCount_le_three_mul_sub_six_of_collinear DH hn hcol
  · rcases PlanarEuler.exists_hullCycle DH hmcf hcol with ⟨_, _, hc⟩
    exact PlanarEuler.max_crossingFree_edgeCount_le_aux DH hmcf hcol hc

/-- Weak planar edge bound for all `n`: any crossing-free straight-line drawing
on `n` vertices has at most `3n` edges. -/
private theorem edgeCount_le_three_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V := by
  by_cases hn : 3 ≤ Fintype.card V
  · exact le_trans (StraightLineDrawing.edgeCount_le_three_mul_sub_six D hn hcr) (by omega)
  · have hdeg : ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
      Finset.sum_le_sum fun v _ => Nat.le_pred_of_lt (G.degree_lt_card_verts v)
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hdeg
    have hle2 := le_trans hdeg (Nat.mul_le_mul_left _ (by omega : Fintype.card V - 1 ≤ 1))
    omega

/-- Base linear crossing lower bound: for every straight-line drawing of `G` on `n` vertices
with `e` edges, `cr(D) ≥ e - 3n`. -/
public theorem StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) :
    (G.edgeFinset.card : ℤ) - 3 * Fintype.card V ≤ D.crossingCount := by
  classical
  suffices h : ∀ k : ℕ, ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj]
      (D' : StraightLineDrawing V G'), D'.crossingCount = k →
      (G'.edgeFinset.card : ℤ) - 3 * Fintype.card V ≤ D'.crossingCount from
    h D.crossingCount G D rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G' _ D' hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have he := edgeCount_le_three_mul D' hk
      omega
    · have hnon : D'.crossingPairs.Nonempty := Finset.card_pos.mp (by
        rw [← StraightLineDrawing.crossingCount_eq_card]
        omega)
      rcases hnon with ⟨p, hp⟩
      induction p using Sym2.ind with | _ e₁ e₂
      obtain ⟨he₁_mem, _, _, _⟩ := (StraightLineDrawing.mem_crossingPairs_mk D' e₁ e₂).mp hp
      let s₁ : Finset (Sym2 V) := {e₁}
      let G'' := G'.deleteEdges (s₁ : Set (Sym2 V))
      let D'' : StraightLineDrawing V G'' := D'.ofLE (G'.deleteEdges_le (s₁ : Set (Sym2 V)))
      have hsub : G''.edgeFinset = G'.edgeFinset \ s₁ := G'.edgeFinset_deleteEdges s₁
      have hcard_lt : D''.crossingCount < k := by
        rw [← hk, StraightLineDrawing.crossingCount_eq_card,
          StraightLineDrawing.crossingCount_eq_card]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨s(e₁, e₂), hp, fun hmem =>
            (Finset.mem_sdiff.mp (hsub ▸ ((StraightLineDrawing.mem_crossingPairs_mk D'' e₁ e₂).mp
              hmem).1)).2 (Finset.mem_singleton_self e₁)⟩)
        intro q hq
        induction q using Sym2.ind with | _ a b
        obtain ⟨ha, hb, hne, hcr⟩ := (StraightLineDrawing.mem_crossingPairs_mk D'' a b).mp hq
        have hcr' : D'.Crosses a b := by
          induction a using Sym2.ind with | _ u₁ v₁
          induction b using Sym2.ind with | _ u₂ v₂
          rw [StraightLineDrawing.crosses_mk] at hcr ⊢
          simpa only [D'', StraightLineDrawing.ofLE_pos] using hcr
        exact (StraightLineDrawing.mem_crossingPairs_mk D' a b).mpr
          ⟨SimpleGraph.edgeFinset_mono (SimpleGraph.deleteEdges_le _) ha,
            SimpleGraph.edgeFinset_mono (SimpleGraph.deleteEdges_le _) hb, hne, hcr'⟩
      have hih := ih D''.crossingCount hcard_lt G'' D'' rfl
      have hdel_card : G''.edgeFinset.card + 1 = G'.edgeFinset.card := by
        rw [hsub, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he₁_mem),
          Finset.card_singleton]
        have he1_pos : 0 < G'.edgeFinset.card := Finset.card_pos.mpr ⟨e₁, he₁_mem⟩
        omega
      omega

end Cslib.Incidence
