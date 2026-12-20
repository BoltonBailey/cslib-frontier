/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Geodesic
import Mathlib.Tactic.Linarith

/-!
# Points near a vertex of a metric graph

A point `p` of `MetricGraph W` that is closer to a vertex `v` than every other vertex is, is either
`v` itself or an interior point of an edge at `v`, and its distance from `v` is its offset along
that edge. The hypotheses only compare `dist (vertex v) p` with the distances from `v` to the other
vertices, so they follow both from a uniform lower bound on the distances between distinct vertices
(`exists_pos_le_dist_vertex`) and from a bound below every edge weight.

This module also provides arc-length dart coordinates (`dartPoint`) and a re-orientation lemma for
pairs of close points on distinct edges (`exists_reorient_of_dist_edgePoint_le`).

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.MetricGraph.dartPoint`: point at arc-length offset `r` along a
  dart `d`, clamped to `[0, W.weight d.edge]`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.MetricGraph.fst_eq_or_snd_eq_of_dist_vertex_edgePoint_lt`: an edge
  point closer to `v` than every other vertex lies on an edge at `v`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_vertex_edgePoint_of_fst_eq`,
  `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_vertex_edgePoint_of_snd_eq`: the distance from an
  endpoint of an edge to a point on it, when that point is closer than the other endpoint.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.eq_vertex_or_edgePoint_of_dist_vertex_lt`: a point
  closer to `v` than every other vertex is `v` or an interior point of a dart out of `v`, at
  distance its offset.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.dart_eq_of_edge_eq_of_fst_eq`: darts carrying the same
  edge and sharing their starting vertex are equal.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_vertex_dartPoint`,
  `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_dartPoint_same`,
  `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_dartPoint_of_edge_ne`: exact distances for
  `dartPoint` within half the edge weight.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.exists_reorient_of_dist_edgePoint_le`: two points on
  distinct edges closer than every distinct pair of vertices re-orient to share a starting vertex.
-/

public section

open SimpleGraph SimpleGraph.MetricGraph

namespace Cslib.ForMathlib.SimpleGraph.MetricGraph

section DartCoordinates

variable {V : Type*} {W : WeightedGraph V}

/-- Two darts carrying the same edge and sharing their starting vertex are equal. -/
theorem dart_eq_of_edge_eq_of_fst_eq {G : SimpleGraph V} {d₁ d₂ : G.Dart}
    (he : d₁.edge = d₂.edge) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ :=
  ((dart_edge_eq_iff d₁ d₂).mp he).resolve_right fun hsym =>
    d₂.adj.ne (by rw [← hfst, hsym]; rfl)

/-- Point at arc-length offset `r` along dart `d`, clamped to `[0, W.weight d.edge]`. -/
noncomputable def dartPoint (d : W.graph.Dart) (r : ℝ) : MetricGraph W :=
  edgePoint d (Set.projIcc 0 1 zero_le_one (r / W.weight d.edge))

/-- For `0 ≤ r ≤ W.weight d.edge`, `dartPoint d r` equals `edgePoint d` at `r / W.weight d.edge`.
-/
theorem dartPoint_eq_edgePoint (d : W.graph.Dart) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ W.weight d.edge) :
    dartPoint d r = edgePoint d
      ⟨r / W.weight d.edge, div_nonneg hr0 (W.dart_weight_pos d).le,
        (div_le_one (W.dart_weight_pos d)).mpr hr⟩ := by
  simp only [dartPoint, Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg hr0 (W.dart_weight_pos d).le, (div_le_one (W.dart_weight_pos d)).mpr hr⟩]

/-- At offset `0`, `dartPoint d 0` is the starting vertex `vertex d.fst`. -/
@[simp]
theorem dartPoint_zero (d : W.graph.Dart) : dartPoint d 0 = vertex d.fst := by
  rw [dartPoint_eq_edgePoint d le_rfl (W.dart_weight_nonneg d)]
  exact (congrArg (edgePoint d) (by ext; simp)).trans (edgePoint_zero d)

/-- Every `edgePoint d t` is `dartPoint d (t * W.weight d.edge)`. -/
theorem edgePoint_eq_dartPoint (d : W.graph.Dart) (t : unitInterval) :
    edgePoint d t = dartPoint d ((t : ℝ) * W.weight d.edge) := by
  simp only [dartPoint, mul_div_cancel_right₀ _ (W.dart_weight_pos d).ne', Set.projIcc_val]

end DartCoordinates

variable {V : Type*} {W : WeightedGraph V} [Finite V]

/-- An edge point closer to `v` than every other vertex lies on an edge at `v`. -/
theorem fst_eq_or_snd_eq_of_dist_vertex_edgePoint_lt {v : V} {d : W.graph.Dart}
    {t : unitInterval}
    (h : ∀ u, u ≠ v → dist (vertex v : MetricGraph W) (edgePoint d t) <
      dist (vertex v : MetricGraph W) (vertex u)) :
    d.fst = v ∨ d.snd = v := by
  by_contra hne
  push Not at hne
  have h₁ := h d.fst hne.1
  have h₂ := h d.snd hne.2
  rw [dist_vertex, dist_vertex_edgePoint] at h₁ h₂
  rcases min_choice ((vertexDist W.graph W.weight v d.fst).toReal + (t : ℝ) * W.weight d.edge)
      ((vertexDist W.graph W.weight v d.snd).toReal + (1 - (t : ℝ)) * W.weight d.edge) with
    hm | hm <;>
    rw [hm] at h₁ h₂
  · linarith [mul_nonneg t.property.1 (W.dart_weight_nonneg d)]
  · linarith [mul_nonneg (sub_nonneg.mpr t.property.2) (W.dart_weight_nonneg d)]

/-- A point on a dart out of `v` that is closer to `v` than the other endpoint is at distance its
offset along the dart. -/
theorem dist_vertex_edgePoint_of_fst_eq {v : V} {d : W.graph.Dart} {t : unitInterval}
    (hfst : d.fst = v)
    (h : dist (vertex v : MetricGraph W) (edgePoint d t) <
      dist (vertex v : MetricGraph W) (vertex d.snd)) :
    dist (vertex v : MetricGraph W) (edgePoint d t) = (t : ℝ) * W.weight d.edge := by
  rw [dist_vertex] at h
  rw [dist_vertex_edgePoint, hfst, vertexDist_self, ENNReal.toReal_zero, zero_add] at h ⊢
  refine min_eq_left (le_of_not_gt fun hlt => ?_)
  rw [min_eq_right hlt.le] at h
  linarith [mul_nonneg (sub_nonneg.mpr t.property.2) (W.dart_weight_nonneg d)]

/-- A point on a dart into `v` that is closer to `v` than the other endpoint is at distance its
offset from the end of the dart. -/
theorem dist_vertex_edgePoint_of_snd_eq {v : V} {d : W.graph.Dart} {t : unitInterval}
    (hsnd : d.snd = v)
    (h : dist (vertex v : MetricGraph W) (edgePoint d t) <
      dist (vertex v : MetricGraph W) (vertex d.fst)) :
    dist (vertex v : MetricGraph W) (edgePoint d t) = (1 - (t : ℝ)) * W.weight d.edge := by
  rw [← edgePoint_symm d t] at h ⊢
  rw [dist_vertex_edgePoint_of_fst_eq (d := d.symm) hsnd h, unitInterval.coe_symm_eq,
    Dart.edge_symm]

/-- A point closer to `v` than every other vertex is `v` itself or an interior point of a dart out
of `v`, at distance its offset along the dart. -/
theorem eq_vertex_or_edgePoint_of_dist_vertex_lt {v : V} {p : MetricGraph W}
    (h : ∀ u, u ≠ v →
      dist (vertex v : MetricGraph W) p < dist (vertex v : MetricGraph W) (vertex u)) :
    p = vertex v ∨ ∃ (d : W.graph.Dart) (t : unitInterval),
      d.fst = v ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ p = edgePoint d t ∧
        dist (vertex v : MetricGraph W) p = (t : ℝ) * W.weight d.edge := by
  induction p using ind with
  | vertex u =>
    by_cases huv : u = v
    · left; rw [huv]
    · exact absurd (h u huv) (lt_irrefl _)
  | edgePoint d t ht0 ht1 =>
    right
    rcases fst_eq_or_snd_eq_of_dist_vertex_edgePoint_lt h with hfst | hsnd
    · exact ⟨d, t, hfst, ht0, ht1, rfl,
        dist_vertex_edgePoint_of_fst_eq hfst (h _ fun h' => d.adj.ne (hfst.trans h'.symm))⟩
    · rw [← edgePoint_symm d t] at h ⊢
      exact ⟨d.symm, unitInterval.symm t, hsnd, sub_pos.mpr ht1, sub_lt_self 1 ht0, rfl,
        dist_vertex_edgePoint_of_fst_eq (d := d.symm) hsnd
          (h _ fun h' => d.adj.ne (h'.trans hsnd.symm))⟩

/-- Distance from `vertex v` to `dartPoint d r` for a dart out of `v` and `0 ≤ r ≤ W.weight d.edge
/ 2`. -/
theorem dist_vertex_dartPoint {v : V} {d : W.graph.Dart} (hfst : d.fst = v) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ W.weight d.edge / 2) :
    dist (vertex v : MetricGraph W) (dartPoint d r) = r := by
  have hw := W.dart_weight_pos d
  have hr_le : r ≤ W.weight d.edge := by linarith
  rw [dartPoint_eq_edgePoint d hr0 hr_le, dist_vertex_edgePoint, hfst,
    vertexDist_self, ENNReal.toReal_zero, zero_add]
  simp only [div_mul_cancel₀ _ hw.ne', sub_mul, one_mul]
  exact min_eq_left (by linarith [ENNReal.toReal_nonneg (a := vertexDist W.graph W.weight v d.snd)])

/-- Distance between two points on the same dart within half its edge weight of the start. -/
theorem dist_dartPoint_same (d : W.graph.Dart) {r₁ r₂ : ℝ}
    (h10 : 0 ≤ r₁) (h1 : r₁ ≤ W.weight d.edge / 2)
    (h20 : 0 ≤ r₂) (h2 : r₂ ≤ W.weight d.edge / 2) :
    dist (dartPoint d r₁) (dartPoint d r₂) = |r₁ - r₂| := by
  have hw := W.dart_weight_pos d
  have h1_le : r₁ ≤ W.weight d.edge := by linarith
  have h2_le : r₂ ≤ W.weight d.edge := by linarith
  have hh1 : r₁ / W.weight d.edge ≤ 1 / 2 := (div_le_iff₀ hw).mpr (by linarith)
  have hh2 : r₂ / W.weight d.edge ≤ 1 / 2 := (div_le_iff₀ hw).mpr (by linarith)
  rw [dartPoint_eq_edgePoint d h10 h1_le, dartPoint_eq_edgePoint d h20 h2_le,
    dist_edgePoint_edgePoint_of_abs_sub_le_half d
      (abs_sub_le_iff.mpr ⟨by linarith [div_nonneg h20 hw.le], by linarith [div_nonneg h10 hw.le]⟩)]
  simp only [← sub_div, abs_div, abs_of_pos hw, div_mul_cancel₀ _ hw.ne']

/-- Distance between points on two distinct edges sharing a starting vertex, each within half its
edge weight. -/
theorem dist_dartPoint_of_edge_ne {d₁ d₂ : W.graph.Dart} (hfst : d₁.fst = d₂.fst)
    (hne : d₁.edge ≠ d₂.edge) {r₁ r₂ : ℝ}
    (h10 : 0 ≤ r₁) (h1 : r₁ ≤ W.weight d₁.edge / 2)
    (h20 : 0 ≤ r₂) (h2 : r₂ ≤ W.weight d₂.edge / 2) :
    dist (dartPoint d₁ r₁) (dartPoint d₂ r₂) = r₁ + r₂ := by
  have hw1 := W.dart_weight_pos d₁
  have hw2 := W.dart_weight_pos d₂
  have h1_le : r₁ ≤ W.weight d₁.edge := by linarith
  have h2_le : r₂ ≤ W.weight d₂.edge := by linarith
  rw [dartPoint_eq_edgePoint d₁ h10 h1_le, dartPoint_eq_edgePoint d₂ h20 h2_le,
    dist_edgePoint_edgePoint_of_fst_eq hne hfst
      ((div_le_iff₀ hw1).mpr (by linarith)) ((div_le_iff₀ hw2).mpr (by linarith))]
  simp only [div_mul_cancel₀ _ hw1.ne', div_mul_cancel₀ _ hw2.ne']

/-- Two points on distinct edges closer than every distinct pair of vertices can be re-oriented to
emerge from a shared starting vertex with combined offsets at most `r`. -/
theorem exists_reorient_of_dist_edgePoint_le {d₁ d₂ : W.graph.Dart}
    (hne : d₁.edge ≠ d₂.edge) {t₁ t₂ : unitInterval} {r : ℝ}
    (hv : ∀ u w : V, u ≠ w → r < dist (vertex u : MetricGraph W) (vertex w))
    (hd : dist (edgePoint d₁ t₁) (edgePoint d₂ t₂) ≤ r) :
    ∃ (d₁' d₂' : W.graph.Dart) (u₁ u₂ : unitInterval),
      ((d₁' = d₁ ∧ u₁ = t₁) ∨ (d₁' = d₁.symm ∧ u₁ = unitInterval.symm t₁)) ∧
      ((d₂' = d₂ ∧ u₂ = t₂) ∨ (d₂' = d₂.symm ∧ u₂ = unitInterval.symm t₂)) ∧
      edgePoint d₁' u₁ = edgePoint d₁ t₁ ∧ edgePoint d₂' u₂ = edgePoint d₂ t₂ ∧
      d₁'.edge = d₁.edge ∧ d₂'.edge = d₂.edge ∧ d₁'.fst = d₂'.fst ∧
      (u₁ : ℝ) * W.weight d₁'.edge + (u₂ : ℝ) * W.weight d₂'.edge ≤ r := by
  rw [dist_edgePoint_edgePoint_of_edge_ne hne, min_le_iff, min_le_iff, min_le_iff] at hd
  suffices ∀ (d₁' d₂' : W.graph.Dart) (u₁ u₂ : unitInterval),
      ((d₁' = d₁ ∧ u₁ = t₁) ∨ (d₁' = d₁.symm ∧ u₁ = unitInterval.symm t₁)) →
      ((d₂' = d₂ ∧ u₂ = t₂) ∨ (d₂' = d₂.symm ∧ u₂ = unitInterval.symm t₂)) →
      (u₁ : ℝ) * W.weight d₁'.edge + (W.graph.vertexDist W.weight d₁'.fst d₂'.fst).toReal +
        (u₂ : ℝ) * W.weight d₂'.edge ≤ r → _ by
    rcases hd with (h | h) | (h | h)
    · exact this d₁ d₂ t₁ t₂ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h
    · exact this d₁ d₂.symm t₁ (unitInterval.symm t₂) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
        (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm,
          show d₂.symm.fst = d₂.snd from rfl] using h)
    · exact this d₁.symm d₂ (unitInterval.symm t₁) t₂ (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
        (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm,
          show d₁.symm.fst = d₁.snd from rfl] using h)
    · exact this d₁.symm d₂.symm (unitInterval.symm t₁) (unitInterval.symm t₂)
        (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
        (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm,
          show d₁.symm.fst = d₁.snd from rfl, show d₂.symm.fst = d₂.snd from rfl] using h)
  intro d₁' d₂' u₁ u₂ h1 h2 hle
  have hfst : d₁'.fst = d₂'.fst := by
    by_contra hne_v
    have hdv := hv d₁'.fst d₂'.fst hne_v
    rw [dist_vertex] at hdv
    linarith [mul_nonneg u₁.property.1 (W.dart_weight_pos d₁').le,
      mul_nonneg u₂.property.1 (W.dart_weight_pos d₂').le]
  rw [hfst, vertexDist_self, ENNReal.toReal_zero, add_zero] at hle
  have hp1 : edgePoint d₁' u₁ = edgePoint d₁ t₁ ∧ d₁'.edge = d₁.edge := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨rfl, rfl⟩, ⟨edgePoint_symm d₁ t₁, Dart.edge_symm d₁⟩]
  have hp2 : edgePoint d₂' u₂ = edgePoint d₂ t₂ ∧ d₂'.edge = d₂.edge := by
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨rfl, rfl⟩, ⟨edgePoint_symm d₂ t₂, Dart.edge_symm d₂⟩]
  exact ⟨d₁', d₂', u₁, u₂, h1, h2, hp1.1, hp2.1, hp1.2, hp2.2, hfst, hle⟩

end Cslib.ForMathlib.SimpleGraph.MetricGraph
