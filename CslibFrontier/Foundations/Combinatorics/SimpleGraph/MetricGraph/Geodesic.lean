/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MetricGraph/Geodesic.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Geodesics and shortest paths in metric graphs

This module develops unit-speed geodesics, `PathConnectedSpace`, and metric intervals
(shortest paths through a point) in `SimpleGraph.MetricGraph`.

## Main definitions

* `SimpleGraph.MetricGraph.IsGeodesic`: predicate for a unit-speed geodesic between two points.
* `SimpleGraph.MetricGraph.IsGeodesic.toPath`: turn a geodesic into a continuous `_root_.Path`.
* `SimpleGraph.MetricGraph.interval`: the metric interval `{ z | dist x z + dist z y = dist x y }`
  of points lying on a shortest path between `x` and `y`.

## Main results

* `SimpleGraph.MetricGraph.isGeodesic_of_lip`: a 1-Lipschitz curve between `x` and `y` of total
  parameter length `dist x y` is a geodesic.
* `SimpleGraph.MetricGraph.exists_isGeodesic`: every pair of points in `MetricGraph W` is joined
  by a unit-speed geodesic.
* `SimpleGraph.MetricGraph.instPathConnectedSpace`: `MetricGraph W` is path-connected.
* `SimpleGraph.MetricGraph.mem_interval_iff_exists_isGeodesic`: `z ∈ interval x y` holds if and
  only if there exists a geodesic from `x` to `y` passing through `z`.
* `SimpleGraph.MetricGraph.dist_edgePoint_eq_min_of_edge_ne`,
  `SimpleGraph.MetricGraph.dist_edgePoint_eq_min_same`: vertex-factored distance formulas for
  arbitrary fixed points along an edge.
* `SimpleGraph.MetricGraph.edgePoint_mem_interval_of_fst`,
  `SimpleGraph.MetricGraph.edgePoint_mem_interval_of_snd`: intermediate edge points on shortest
  paths routing through edge endpoints.
-/

public section

open scoped unitInterval

universe u

namespace SimpleGraph

namespace MetricGraph

variable {V : Type u} {W : WeightedGraph V}

/-! ### Unit-speed geodesics -/

/-- A unit-speed geodesic from `x` to `y` in `MetricGraph W`: a map `γ : ℝ → MetricGraph W`
starting at `x`, reaching `y` at time `dist x y`, and preserving Euclidean distance on
`[0, dist x y]`. -/
structure IsGeodesic [Finite V] (x y : MetricGraph W)
    (γ : ℝ → MetricGraph W) : Prop where
  /-- A geodesic starts at `x`. -/
  map_zero : γ 0 = x
  /-- A geodesic ends at `y` at parameter `dist x y`. -/
  map_dist : γ (dist x y) = y
  /-- A geodesic preserves Euclidean distance on `[0, dist x y]`. -/
  dist_eq : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc 0 (dist x y) → t ∈ Set.Icc 0 (dist x y) →
    dist (γ s) (γ t) = |s - t|

theorem isGeodesic_of_lip [Finite V] {x y : MetricGraph W} {γ : ℝ → MetricGraph W}
    (h0 : γ 0 = x) (hL : γ (dist x y) = y)
    (hlip : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ dist x y → dist (γ s) (γ t) ≤ t - s) :
    IsGeodesic x y γ := by
  refine ⟨h0, hL, fun s t hs ht => ?_⟩
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm, abs_sub_comm] using this t s ht hs (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  linarith [dist_triangle4 x (γ s) (γ t) y, h0 ▸ hlip le_rfl hs.1 hs.2, hlip hs.1 hst ht.2,
    hL ▸ hlip ht.1 ht.2 le_rfl]

namespace IsGeodesic

variable [Finite V] {x y : MetricGraph W} {γ : ℝ → MetricGraph W}

theorem isometry (h : IsGeodesic x y γ) :
    Isometry (fun t : Set.Icc 0 (dist x y) => γ t) :=
  Isometry.of_dist_eq fun s t => by
    simp [Subtype.dist_eq, Real.dist_eq, h.dist_eq s.property t.property]

theorem continuousOn (h : IsGeodesic x y γ) : ContinuousOn γ (Set.Icc 0 (dist x y)) :=
  continuousOn_iff_continuous_domRestrict.mpr h.isometry.continuous

/-- Turn a unit-speed geodesic from `x` to `y` into a continuous path. -/
noncomputable def toPath (h : IsGeodesic x y γ) : _root_.Path x y where
  toFun t := γ ((t : ℝ) * dist x y)
  continuous_toFun := by
    have hcont : Continuous (fun t : unitInterval =>
        (⟨(t : ℝ) * dist x y,
          mul_nonneg t.property.1 dist_nonneg,
          mul_le_of_le_one_left dist_nonneg t.property.2⟩ : Set.Icc 0 (dist x y))) :=
      Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _
    exact h.isometry.continuous.comp hcont
  source' := by simp [h.map_zero]
  target' := by simp [h.map_dist]

theorem reverse (h : IsGeodesic x y γ) :
    IsGeodesic y x (fun t => γ (dist x y - t)) :=
  ⟨by simp [h.map_dist], by simp [dist_comm, h.map_zero], fun s t hs ht => by
    rw [h.dist_eq ⟨by linarith [hs.2, dist_comm x y], by linarith [hs.1]⟩
      ⟨by linarith [ht.2, dist_comm x y], by linarith [ht.1]⟩,
      show dist x y - s - (dist x y - t) = -(s - t) by ring, abs_neg]⟩

theorem subsegment (h : IsGeodesic x y γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ dist x y) : IsGeodesic (γ a) (γ b) (fun t => γ (a + t)) := by
  have hd : dist (γ a) (γ b) = b - a := by
    rw [h.dist_eq ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  exact ⟨by simp, by simp [hd], fun s t hs ht => by
    rw [h.dist_eq ⟨by linarith [hs.1], by linarith [hs.2, hd]⟩
      ⟨by linarith [ht.1], by linarith [ht.2, hd]⟩, show a + s - (a + t) = s - t by ring]⟩

private theorem dist_le_sub (h : IsGeodesic x y γ) {L : ℝ} (hL : dist x y = L) :
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ L → dist (γ s) (γ t) ≤ t - s := fun s t hs hst ht => by
  rw [h.dist_eq ⟨hs, hst.trans (ht.trans_eq hL.symm)⟩ ⟨hs.trans hst, ht.trans_eq hL.symm⟩,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

end IsGeodesic

end MetricGraph

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic

open _root_.SimpleGraph.MetricGraph

/-- Distance from the start point `x` of a unit-speed geodesic to `γ s`. -/
theorem dist_left {V : Type u} [Finite V] {W : _root_.SimpleGraph.WeightedGraph V}
    {x y : _root_.SimpleGraph.MetricGraph W} {γ : ℝ → _root_.SimpleGraph.MetricGraph W}
    (h : IsGeodesic x y γ) {s : ℝ} (hs : s ∈ Set.Icc 0 (dist x y)) :
    dist x (γ s) = s := by
  rw [← h.map_zero, h.dist_eq ⟨le_rfl, dist_nonneg⟩ hs, zero_sub, abs_neg, abs_of_nonneg hs.1]

/-- Distance from `γ s` to the end point `y` of a unit-speed geodesic. -/
theorem dist_right {V : Type u} [Finite V] {W : _root_.SimpleGraph.WeightedGraph V}
    {x y : _root_.SimpleGraph.MetricGraph W} {γ : ℝ → _root_.SimpleGraph.MetricGraph W}
    (h : IsGeodesic x y γ) {s : ℝ} (hs : s ∈ Set.Icc 0 (dist x y)) :
    dist (γ s) y = dist x y - s := by
  conv_lhs => rw [← h.map_dist (x := x)]
  rw [h.dist_eq hs ⟨dist_nonneg, le_rfl⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]

end Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic

namespace SimpleGraph

namespace MetricGraph

variable {V : Type u} {W : WeightedGraph V}

/-! ### Construction of geodesics -/

private noncomputable def dartRay (W : WeightedGraph V) (d : W.graph.Dart) (t₀ : unitInterval)
    (s : ℝ) : MetricGraph W :=
  edgePoint d (Set.projIcc 0 1 zero_le_one ((t₀ : ℝ) + s / W.weight d.edge))

private theorem dartRay_zero (W : WeightedGraph V) (d : W.graph.Dart) (t₀ : unitInterval) :
    dartRay W d t₀ 0 = edgePoint d t₀ := by
  simp only [dartRay, zero_div, add_zero, Set.projIcc_val]

private theorem dartRay_dist_le [Finite V] (W : WeightedGraph V) (d : W.graph.Dart)
    (t₀ : unitInterval) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    dist (dartRay W d t₀ s₁) (dartRay W d t₀ s₂) ≤ s₂ - s₁ := by
  have hw := W.dart_weight_pos d
  refine (dist_edgePoint_self_le d _ _).trans ((mul_le_mul_of_nonneg_left (by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc zero_le_one).dist_le_mul
        ((t₀ : ℝ) + s₁ / W.weight d.edge) ((t₀ : ℝ) + s₂ / W.weight d.edge)) hw.le).trans_eq ?_)
  rw [show (t₀ : ℝ) + s₁ / W.weight d.edge - ((t₀ : ℝ) + s₂ / W.weight d.edge) =
      -((s₂ - s₁) / W.weight d.edge) by ring, abs_neg, abs_div,
    abs_of_nonneg (sub_nonneg.mpr hs), abs_of_pos hw, mul_div_cancel₀ _ hw.ne']

private noncomputable def splice (L₁ : ℝ) (γ₁ γ₂ : ℝ → MetricGraph W) (s : ℝ) :
    MetricGraph W :=
  if s ≤ L₁ then γ₁ s else γ₂ (s - L₁)

private theorem splice_zero {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (γ₁ γ₂ : ℝ → MetricGraph W) :
    splice L₁ γ₁ γ₂ 0 = γ₁ 0 :=
  ite_eq_left_iff.mpr fun h => absurd hL₁ h

private theorem splice_end {L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂) {γ₁ γ₂ : ℝ → MetricGraph W}
    (hjoin : γ₁ L₁ = γ₂ 0) :
    splice L₁ γ₁ γ₂ (L₁ + L₂) = γ₂ L₂ := by
  rcases eq_or_lt_of_le hL₂ with rfl | hpos
  · simp [splice, hjoin]
  · simp [splice, show ¬(L₁ + L₂ ≤ L₁) by linarith]

private theorem splice_lip [Finite V] {L₁ L₂ : ℝ} {γ₁ γ₂ : ℝ → MetricGraph W}
    (hjoin : γ₁ L₁ = γ₂ 0)
    (hlip₁ : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ L₁ → dist (γ₁ s) (γ₁ t) ≤ t - s)
    (hlip₂ : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ L₂ → dist (γ₂ s) (γ₂ t) ≤ t - s) :
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ L₁ + L₂ →
      dist (splice L₁ γ₁ γ₂ s) (splice L₁ γ₁ γ₂ t) ≤ t - s := fun s t hs hst ht => by
  unfold splice
  split_ifs with hsL htL htL
  · exact hlip₁ hs hst htL
  · linarith [dist_triangle (γ₁ s) (γ₂ 0) (γ₂ (t - L₁)), hjoin ▸ hlip₁ hs hsL le_rfl,
      hlip₂ (t := t - L₁) le_rfl (by linarith) (by linarith)]
  · exact absurd (hst.trans htL) hsL
  · exact (hlip₂ (by linarith) (by linarith) (by linarith)).trans_eq (by ring)

private theorem isGeodesic_splice_geodesic [Finite V] {x y z : MetricGraph W}
    {γ₁ γ₂ : ℝ → MetricGraph W} (h₁ : IsGeodesic x z γ₁) (h₂ : IsGeodesic z y γ₂)
    (h : dist x z + dist z y = dist x y) :
    IsGeodesic x y (splice (dist x z) γ₁ γ₂) :=
  isGeodesic_of_lip (by rw [splice_zero dist_nonneg, h₁.map_zero])
    (by rw [← h, splice_end dist_nonneg (h₁.map_dist.trans h₂.map_zero.symm), h₂.map_dist])
    fun _ _ hs hst ht => splice_lip (h₁.map_dist.trans h₂.map_zero.symm)
      (h₁.dist_le_sub rfl) (h₂.dist_le_sub rfl) hs hst (ht.trans_eq h.symm)

private noncomputable def walkCurve (W : WeightedGraph V) :
    ∀ {u v : V}, W.graph.Walk u v → ℝ → MetricGraph W
  | u, _, .nil => fun _ => vertex u
  | u, _, .cons (v := x) h q =>
    splice (W.weight s(u, x)) (dartRay W ⟨(u, x), h⟩ 0) (walkCurve W q)

private theorem walkCurve_zero (W : WeightedGraph V) {u v : V} :
    ∀ (p : W.graph.Walk u v), walkCurve W p 0 = vertex u
  | .nil => rfl
  | .cons h _ => by rw [walkCurve, splice_zero (W.weight_nonneg h), dartRay_zero, edgePoint_zero]

private theorem walkCurve_cons_join (W : WeightedGraph V) {u x z : V} (h : W.graph.Adj u x)
    (q : W.graph.Walk x z) :
    dartRay W ⟨(u, x), h⟩ 0 (W.weight s(u, x)) = walkCurve W q 0 := by
  simp only [walkCurve_zero, dartRay, Set.Icc.coe_zero, zero_add, Dart.edge_mk,
    div_self (W.weight_pos h).ne', Set.projIcc_right zero_le_one]
  exact edgePoint_one ⟨(u, x), h⟩

private theorem walkCurve_end (W : WeightedGraph V) {u v : V} :
    ∀ (p : W.graph.Walk u v), walkCurve W p (walkLength W.weight p) = vertex v
  | .nil => rfl
  | .cons h q => by
    rw [walkLength_cons, walkCurve, splice_end (walkLength_nonneg W.weight W.weight_nonneg q)
      (walkCurve_cons_join W h q), walkCurve_end W q]

private theorem walkCurve_lip [Finite V] (W : WeightedGraph V) {u v : V} :
    ∀ (p : W.graph.Walk u v) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ walkLength W.weight p →
      dist (walkCurve W p s) (walkCurve W p t) ≤ t - s
  | .nil, _, _, _, hst, _ => by simpa only [walkCurve, dist_self, sub_nonneg]
  | .cons h q, _, _, hs, hst, ht =>
    splice_lip (walkCurve_cons_join W h q) (fun _ _ _ h' _ => dartRay_dist_le W _ 0 h')
      (walkCurve_lip W q) hs hst (walkLength_cons W.weight h q ▸ ht)

private theorem exists_isGeodesic_vertex_vertex [Finite V] (u v : V) :
    ∃ γ : ℝ → MetricGraph W, IsGeodesic (vertex u : MetricGraph W) (vertex v) γ := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected u v)
  have hlen : walkLength W.weight p = dist (vertex u : MetricGraph W) (vertex v) := by
    rw [dist_vertex, ← hp, ENNReal.toReal_ofReal (walkLength_nonneg W.weight W.weight_nonneg p)]
  exact ⟨walkCurve W p, isGeodesic_of_lip (walkCurve_zero W p) (hlen ▸ walkCurve_end W p)
    fun _ _ hs hst ht => walkCurve_lip W p hs hst (ht.trans_eq hlen.symm)⟩

private theorem dist_vertex_fst_edgePoint_le [Finite V] (d : W.graph.Dart) (t : unitInterval) :
    dist (vertex d.fst : MetricGraph W) (edgePoint d t) ≤ (t : ℝ) * W.weight d.edge := by
  simpa only [edgePoint_zero, Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.property.1,
    mul_comm] using dist_edgePoint_self_le d 0 t

private theorem exists_isGeodesic_edgePoint_direct [Finite V] (d : W.graph.Dart)
    (t₁ t₂ : unitInterval)
    (hdist : dist (edgePoint d t₁ : MetricGraph W) (edgePoint d t₂) =
      |(t₁ : ℝ) - t₂| * W.weight d.edge) :
    ∃ γ : ℝ → MetricGraph W, IsGeodesic (edgePoint d t₁ : MetricGraph W) (edgePoint d t₂) γ := by
  wlog hle : (t₁ : ℝ) ≤ t₂ generalizing t₁ t₂
  · exact (this t₂ t₁ (by rw [dist_comm, hdist, abs_sub_comm]) (le_of_not_ge hle)).elim
      fun _ hγ => ⟨_, hγ.reverse⟩
  refine ⟨dartRay W d t₁, isGeodesic_of_lip (dartRay_zero W d t₁) ?_
    fun _ _ _ hst _ => dartRay_dist_le W d t₁ hst⟩
  rw [hdist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  simp [dartRay, mul_div_cancel_right₀ _ (W.dart_weight_pos d).ne']

private theorem exists_isGeodesic_to_edgePoint [Finite V] {x : MetricGraph W}
    (hx : ∀ v : V, ∃ γ : ℝ → MetricGraph W, IsGeodesic x (vertex v) γ)
    (d : W.graph.Dart) (t : unitInterval)
    (hd : dist x (edgePoint d t) =
      min (dist x (vertex d.fst) + (t : ℝ) * W.weight d.edge)
          (dist x (vertex d.snd) + (1 - (t : ℝ)) * W.weight d.edge)) :
    ∃ γ : ℝ → MetricGraph W, IsGeodesic x (edgePoint d t) γ := by
  wlog hmin : dist x (edgePoint d t) = dist x (vertex d.fst) + (t : ℝ) * W.weight d.edge
    generalizing d t
  · rw [← edgePoint_symm d t]
    exact this d.symm (unitInterval.symm t)
      (by simpa only [edgePoint_symm, Dart.fst_symm, Dart.edge_symm,
        show d.symm.snd = d.fst from rfl, unitInterval.coe_symm_eq, sub_sub_cancel, min_comm]
        using hd)
      (by simpa only [edgePoint_symm, Dart.fst_symm, Dart.edge_symm, unitInterval.coe_symm_eq]
        using hd.trans ((min_choice _ _).resolve_left fun h => hmin (hd.trans h)))
  have hd' : dist (vertex d.fst : MetricGraph W) (edgePoint d t) = (t : ℝ) * W.weight d.edge := by
    linarith [dist_vertex_fst_edgePoint_le d t, dist_triangle x (vertex d.fst) (edgePoint d t)]
  exact (hx d.fst).elim fun _ hγ₁ => (exists_isGeodesic_edgePoint_direct d 0 t (by
    simpa only [edgePoint_zero, Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.property.1]
      using hd')).elim fun _ hγ₂ =>
    ⟨_, isGeodesic_splice_geodesic hγ₁ (edgePoint_zero d ▸ hγ₂) (by linarith)⟩

theorem dist_edgePoint_eq_min_of_edge_ne [Finite V] {d₀ d : W.graph.Dart}
    (hne : d₀.edge ≠ d.edge) (s t : unitInterval) :
    dist (edgePoint d₀ s : MetricGraph W) (edgePoint d t) =
      min (dist (edgePoint d₀ s : MetricGraph W) (vertex d.fst) + (t : ℝ) * W.weight d.edge)
          (dist (edgePoint d₀ s : MetricGraph W) (vertex d.snd) +
            (1 - (t : ℝ)) * W.weight d.edge) := by
  rw [dist_edgePoint_edgePoint_of_edge_ne hne, dist_edgePoint_vertex, dist_edgePoint_vertex]
  simp only [min_add, add_assoc]
  ac_rfl

theorem dist_edgePoint_eq_min_same [Finite V] (d : W.graph.Dart) (s t : unitInterval) :
    dist (edgePoint d s : MetricGraph W) (edgePoint d t) =
      min (|(s : ℝ) - t| * W.weight d.edge)
        (min (dist (edgePoint d s : MetricGraph W) (vertex d.fst) + (t : ℝ) * W.weight d.edge)
             (dist (edgePoint d s : MetricGraph W) (vertex d.snd) +
               (1 - (t : ℝ)) * W.weight d.edge)) := by
  rw [dist_edgePoint_edgePoint_same, dist_edgePoint_vertex, dist_edgePoint_vertex]
  simp only [min_add, add_assoc]
  ac_rfl

/-- Every pair of points in `MetricGraph W` is connected by a unit-speed geodesic. -/
theorem exists_isGeodesic [Finite V] (x y : MetricGraph W) :
    ∃ γ : ℝ → MetricGraph W, IsGeodesic x y γ := by
  have hve (u : V) (d : W.graph.Dart) (t : unitInterval) :=
    exists_isGeodesic_to_edgePoint (exists_isGeodesic_vertex_vertex u) d t
      (by simpa only [dist_vertex] using dist_vertex_edgePoint u d t)
  refine ind_simple (motive := fun x => ∃ γ, IsGeodesic x y γ)
    (fun u => ind_simple (motive := fun y => ∃ γ, IsGeodesic (vertex u : MetricGraph W) y γ)
      (exists_isGeodesic_vertex_vertex u) (hve u) y)
    (fun d₁ t₁ => ?_) x
  have hev (v : V) : ∃ γ, IsGeodesic (edgePoint d₁ t₁ : MetricGraph W) (vertex v) γ :=
    (hve v d₁ t₁).elim fun _ h => ⟨_, h.reverse⟩
  refine ind_simple (motive := fun y => ∃ γ, IsGeodesic (edgePoint d₁ t₁ : MetricGraph W) y γ)
    hev (fun d₂ t₂ => ?_) y
  by_cases he : d₁.edge = d₂.edge
  · obtain ⟨t', ht'⟩ : ∃ t', (edgePoint d₂ t₂ : MetricGraph W) = edgePoint d₁ t' :=
      ((dart_edge_eq_iff d₁ d₂).mp he).elim (fun h => h ▸ ⟨t₂, rfl⟩)
        (fun h => h ▸ ⟨unitInterval.symm t₂, (edgePoint_symm d₂ t₂).symm⟩)
    exact ht' ▸ (min_choice (|(t₁ : ℝ) - t'| * W.weight d₁.edge) _).elim
      (fun h => exists_isGeodesic_edgePoint_direct d₁ t₁ t'
        ((dist_edgePoint_eq_min_same d₁ t₁ t').trans h))
      (fun h => exists_isGeodesic_to_edgePoint hev d₁ t'
        ((dist_edgePoint_eq_min_same d₁ t₁ t').trans h))
  · exact exists_isGeodesic_to_edgePoint hev d₂ t₂ (dist_edgePoint_eq_min_of_edge_ne he t₁ t₂)

instance instPathConnectedSpace [Finite V] : PathConnectedSpace (MetricGraph W) where
  nonempty := inferInstance
  joined x y :=
    let ⟨_, hγ⟩ := exists_isGeodesic x y
    ⟨hγ.toPath⟩

/-! ### Shortest paths through a point (metric intervals) -/

/-- The metric interval `{ z | dist x z + dist z y = dist x y }` of points lying on a shortest
path between `x` and `y`. -/
@[expose] def interval [Finite V] (x y : MetricGraph W) : Set (MetricGraph W) :=
  { z | dist x z + dist z y = dist x y }

@[simp]
theorem mem_interval_iff [Finite V] {x y z : MetricGraph W} :
    z ∈ interval x y ↔ dist x z + dist z y = dist x y := Iff.rfl

theorem left_mem_interval [Finite V] (x y : MetricGraph W) : x ∈ interval x y := by
  simp [interval]

theorem right_mem_interval [Finite V] (x y : MetricGraph W) : y ∈ interval x y := by
  simp [interval]

theorem interval_comm [Finite V] (x y : MetricGraph W) : interval x y = interval y x := by
  ext z
  simp only [mem_interval_iff, dist_comm, add_comm]

theorem interval_eq_singleton_self [Finite V] (x : MetricGraph W) : interval x x = {x} :=
  Set.ext fun z => by
    simp only [mem_interval_iff, dist_self, Set.mem_singleton_iff]
    exact ⟨fun h => (dist_eq_zero.mp (by
      linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := x)])).symm,
      fun h => by simp [h]⟩

theorem IsGeodesic.mem_interval [Finite V] {x y : MetricGraph W} {γ : ℝ → MetricGraph W}
    (h : IsGeodesic x y γ) {s : ℝ} (hs : s ∈ Set.Icc 0 (dist x y)) :
    γ s ∈ interval x y := by
  rw [mem_interval_iff, Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic.dist_left h hs,
    Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic.dist_right h hs, add_sub_cancel]

/-- A point `z` lies in the metric interval `interval x y` if and only if some unit-speed geodesic
from `x` to `y` passes through `z` at some `s ∈ [0, dist x y]`. -/
theorem mem_interval_iff_exists_isGeodesic [Finite V] {x y z : MetricGraph W} :
    z ∈ interval x y ↔
      ∃ γ : ℝ → MetricGraph W, IsGeodesic x y γ ∧ ∃ s ∈ Set.Icc 0 (dist x y), γ s = z :=
  ⟨fun hz => (exists_isGeodesic x z).elim fun _ hγ₁ => (exists_isGeodesic z y).elim fun _ hγ₂ =>
    ⟨_, isGeodesic_splice_geodesic hγ₁ hγ₂ hz, dist x z,
      ⟨dist_nonneg, by linarith [mem_interval_iff.mp hz, dist_nonneg (x := z) (y := y)]⟩,
      by simp [splice, hγ₁.map_dist]⟩,
   fun ⟨_, hγ, _, hs, h⟩ => h ▸ hγ.mem_interval hs⟩

theorem exists_isGeodesic_through_of_mem_interval [Finite V] {x y z : MetricGraph W}
    (hz : z ∈ interval x y) :
    ∃ γ : ℝ → MetricGraph W, IsGeodesic x y γ ∧ γ (dist x z) = z :=
  (mem_interval_iff_exists_isGeodesic.mp hz).elim fun γ ⟨hγ, _, hs, h⟩ =>
    ⟨γ, hγ, h ▸ congrArg γ (Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic.dist_left hγ hs)⟩

theorem exists_mem_interval_dist_eq [Finite V] (x y : MetricGraph W) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (dist x y)) :
    ∃ z ∈ interval x y, dist x z = r ∧ dist z y = dist x y - r :=
  (exists_isGeodesic x y).elim fun γ hγ => ⟨γ r, hγ.mem_interval hr,
    Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic.dist_left hγ hr,
    Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic.dist_right hγ hr⟩

theorem mem_interval_trans_left [Finite V] {x y z w : MetricGraph W}
    (hz : z ∈ interval x y) (hw : w ∈ interval x z) : w ∈ interval x y := by
  rw [mem_interval_iff] at hz hw ⊢
  linarith [dist_triangle x w z, dist_triangle w z y, dist_triangle x w y]

theorem mem_interval_trans_right [Finite V] {x y z w : MetricGraph W}
    (hz : z ∈ interval x y) (hw : w ∈ interval x z) : z ∈ interval w y := by
  rw [mem_interval_iff] at hz hw ⊢
  linarith [dist_triangle x w z, dist_triangle w z y, dist_triangle x w y]

/-! ### Shortest paths and vertex-factored edge distances -/

/-- Two points of one dart whose parameters differ by at most `1 / 2` are at distance
`|s - t|` times the dart's weight: no detour through the endpoints is shorter. -/
theorem dist_edgePoint_edgePoint_of_abs_sub_le_half [Finite V] (d : W.graph.Dart)
    {s t : unitInterval} (hst : |(s : ℝ) - t| ≤ 1 / 2) :
    dist (edgePoint d s : MetricGraph W) (edgePoint d t) = |(s : ℝ) - t| * W.weight d.edge := by
  rw [dist_edgePoint_edgePoint_same, vertexDist_self, vertexDist_self, ENNReal.toReal_zero]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hst
  have step (a b c : ℝ) (hc : 0 ≤ c) (h1 : -(a + b) ≤ (s : ℝ) - t) (h2 : (s : ℝ) - t ≤ a + b) :
      |(s : ℝ) - t| * W.weight d.edge ≤ a * W.weight d.edge + c + b * W.weight d.edge := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h1, h2⟩) (W.dart_weight_nonneg d)]
  refine min_eq_left (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;> apply step <;>
    first | exact ENNReal.toReal_nonneg | exact le_rfl | linarith [s.property.1, s.property.2,
      t.property.1, t.property.2]

/-- Points on two darts that leave a common vertex along distinct edges, each in the first half of
its dart, are at distance the sum of their offsets from that vertex. -/
theorem dist_edgePoint_edgePoint_of_fst_eq [Finite V] {d₁ d₂ : W.graph.Dart}
    (hne : d₁.edge ≠ d₂.edge) (hfst : d₁.fst = d₂.fst) {t₁ t₂ : unitInterval}
    (ht₁ : (t₁ : ℝ) ≤ 1 / 2) (ht₂ : (t₂ : ℝ) ≤ 1 / 2) :
    dist (edgePoint d₁ t₁ : MetricGraph W) (edgePoint d₂ t₂) =
      t₁ * W.weight d₁.edge + t₂ * W.weight d₂.edge := by
  rw [dist_edgePoint_edgePoint_of_edge_ne hne, hfst, vertexDist_self, ENNReal.toReal_zero, add_zero]
  have e₁ := mul_le_mul_of_nonneg_right (by linarith : (t₁ : ℝ) ≤ 1 - t₁) (W.dart_weight_nonneg d₁)
  have e₂ := mul_le_mul_of_nonneg_right (by linarith : (t₂ : ℝ) ≤ 1 - t₂) (W.dart_weight_nonneg d₂)
  refine le_antisymm ((min_le_left _ _).trans (min_le_left _ _))
    (le_min (le_min le_rfl ?_) (le_min ?_ ?_)) <;>
    linarith [ENNReal.toReal_nonneg (a := vertexDist W.graph W.weight d₂.fst d₂.snd),
      ENNReal.toReal_nonneg (a := vertexDist W.graph W.weight d₁.snd d₂.fst),
      ENNReal.toReal_nonneg (a := vertexDist W.graph W.weight d₁.snd d₂.snd)]

theorem edgePoint_mem_interval_of_fst [Finite V] {x : MetricGraph W} {d : W.graph.Dart}
    {s t : unitInterval} (hst : (s : ℝ) ≤ t)
    (hx : dist x (edgePoint d t) = dist x (vertex d.fst) + (t : ℝ) * W.weight d.edge) :
    edgePoint d s ∈ interval x (edgePoint d t) := by
  rw [mem_interval_iff]
  have h2 := (dist_edgePoint_self_le d s t).trans_eq
    (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm])
  linarith [dist_triangle x (vertex d.fst) (edgePoint d s), dist_vertex_fst_edgePoint_le d s,
    dist_triangle x (edgePoint d s) (edgePoint d t)]

theorem edgePoint_mem_interval_of_snd [Finite V] {x : MetricGraph W} {d : W.graph.Dart}
    {s t : unitInterval} (hst : (t : ℝ) ≤ s)
    (hx : dist x (edgePoint d t) = dist x (vertex d.snd) + (1 - (t : ℝ)) * W.weight d.edge) :
    edgePoint d s ∈ interval x (edgePoint d t) := by
  rw [← edgePoint_symm d s, ← edgePoint_symm d t]
  refine edgePoint_mem_interval_of_fst
    (by linarith [unitInterval.coe_symm_eq s, unitInterval.coe_symm_eq t]) ?_
  simpa only [edgePoint_symm, Dart.fst_symm, Dart.edge_symm, unitInterval.coe_symm_eq] using hx

theorem edgePoint_mem_interval_edgePoint_of_direct [Finite V] {d : W.graph.Dart}
    {a b t : unitInterval}
    (hd : dist (edgePoint d a : MetricGraph W) (edgePoint d b) =
      |(a : ℝ) - b| * W.weight d.edge)
    (ht : ((a : ℝ) ≤ t ∧ (t : ℝ) ≤ b) ∨ ((b : ℝ) ≤ t ∧ (t : ℝ) ≤ a)) :
    edgePoint d t ∈ interval (edgePoint d a) (edgePoint d b) := by
  wlog hle : (a : ℝ) ≤ t ∧ (t : ℝ) ≤ b generalizing a b
  · rw [interval_comm]
    exact this (by rw [dist_comm, hd, abs_sub_comm]) ht.symm (ht.resolve_left hle)
  rw [abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0)] at hd
  rw [mem_interval_iff, hd]
  linarith [(dist_edgePoint_self_le d a t).trans_eq (by rw [abs_of_nonpos (by linarith)]),
    (dist_edgePoint_self_le d t b).trans_eq (by rw [abs_of_nonpos (by linarith)]),
    hd ▸ dist_triangle (edgePoint d a : MetricGraph W) (edgePoint d t) (edgePoint d b),
    show W.weight d.edge * -((a : ℝ) - t) + W.weight d.edge * -((t : ℝ) - b) =
      -((a : ℝ) - b) * W.weight d.edge by ring]

end MetricGraph

end SimpleGraph
