/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MetricGraph/Bipartite.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Subdivision
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Bipartite equal-length metric graphs

This module specializes metric graphs to connected graphs whose edges all have equal positive
weight `ℓ`, and especially bipartite equal-length graphs.
In a connected bipartite graph with uniform edge length `ℓ`, vertex distances equal `ℓ * G.dist`,
distances from any vertex differ by exactly `ℓ` across every edge, and hence the distance from any
vertex is affine on every edge without requiring subdivision. Moreover, bisecting every edge of an
arbitrary equal-length graph at its midpoint produces a bipartite equal-length subdivision with edge
length `ℓ / 2`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.MetricGraph.equalLength`: a finite/connected simple graph equipped
  with constant positive edge length `ℓ`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.midpointPoints`: vertices together with edge midpoints
  `1 / 2`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.midpointSubdivision`: the midpoint subdivision of a
  weighted graph.

## Main results

* `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_vertex_eq_of_const_weight`: vertex distance equals
  `ℓ * G.dist` when all edges have weight `ℓ`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.bipartite_dist_vertex_adj_diff`: in a bipartite
  equal-length graph, `|dist (vertex t) (vertex u) - dist (vertex t) (vertex v)| = ℓ` for every
  edge `u ~ v`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.bipartite_const_weight_dist_edgePoint_affine`: in a
  bipartite equal-length graph, `s ↦ dist (vertex t) (edgePoint d s)` is affine on every edge
  without subdivision.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.midpointSubdivision_isBipartite`: the midpoint
  subdivision is bipartite.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.midpointSubdivision_weight_eq`: when `W` has constant
  edge length `ℓ`, every edge of `midpointSubdivision W` has length `ℓ / 2`.

## References

* STOC 2027 submission 1056, Appendix M / Corollary 5.3 (locator from Issue #4324 context; primary
  manuscript not inspected here).
-/

public section

open scoped unitInterval
open SimpleGraph SimpleGraph.MetricGraph

namespace Cslib.ForMathlib.SimpleGraph.MetricGraph

universe u

variable {V : Type u}

/-! ### Constant edge weights and graph distance -/

/-- Equip a connected simple graph `G` with constant positive edge length `ℓ`. -/
@[expose] def equalLength (G : SimpleGraph V) (hconn : G.Connected) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    WeightedGraph V where
  graph := G
  weight _ := ℓ
  weight_pos := fun {_ _} _ => hℓ
  connected := hconn

private theorem walkLength_eq_of_const_weight {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {ℓ : ℝ} (hconst : ∀ e ∈ G.edgeSet, w e = ℓ) {u v : V} (p : G.Walk u v) :
    walkLength w p = (p.length : ℝ) * ℓ := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [walkLength_cons, Walk.length_cons, ih, hconst _ (G.mem_edgeSet.mpr h)]
    simp [add_mul, add_comm]

private theorem const_weight_pos {W : WeightedGraph V} {ℓ : ℝ}
    (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ) {u v : V} (huv : u ≠ v) : 0 < ℓ := by
  obtain ⟨p⟩ := W.connected u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact hconst _ (W.graph.mem_edgeSet.mpr hadj) ▸ W.weight_pos hadj

theorem vertexDist_eq_of_const_weight {W : WeightedGraph V} {ℓ : ℝ}
    (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ) (u v : V) :
    vertexDist W.graph W.weight u v = ENNReal.ofReal (ℓ * (W.graph.dist u v : ℝ)) := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · obtain ⟨p, hp⟩ := W.connected.exists_walk_length_eq_dist u v
    refine le_antisymm
      ((vertexDist_le p).trans_eq (by rw [walkLength_eq_of_const_weight hconst p, hp, mul_comm]))
      (le_vertexDist_iff.2 fun q => ?_)
    rw [walkLength_eq_of_const_weight hconst q, mul_comm ℓ]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (W.graph.dist_le q))
        (const_weight_pos hconst huv).le)

theorem dist_vertex_eq_of_const_weight [Finite V] {W : WeightedGraph V} {ℓ : ℝ}
    (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ) (u v : V) :
    Dist.dist (vertex u : MetricGraph W) (vertex v) = ℓ * (W.graph.dist u v : ℝ) := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · rw [dist_vertex, vertexDist_eq_of_const_weight hconst,
      ENNReal.toReal_ofReal (mul_nonneg (const_weight_pos hconst huv).le (Nat.cast_nonneg _))]

/-! ### Bipartite parity and affine vertex distances -/

theorem bipartite_graph_dist_adj_ne {G : SimpleGraph V} (hbip : G.IsBipartite)
    (hconn : G.Connected) (t₀ : V) {u v : V} (hadj : G.Adj u v) :
    G.dist t₀ u ≠ G.dist t₀ v := by
  obtain ⟨c⟩ := hbip
  have hwalk : ∀ {a b : V} (p : G.Walk a b), (c b : ℕ) % 2 = ((c a : ℕ) + p.length) % 2 :=
    fun p => by
      induction p with
      | nil => simp
      | cons hxy _ ih =>
        have := Fin.val_ne_of_ne (c.valid hxy)
        rw [Walk.length_cons, ih]
        omega
  obtain ⟨pu, hpu⟩ := hconn.exists_walk_length_eq_dist t₀ u
  obtain ⟨pv, hpv⟩ := hconn.exists_walk_length_eq_dist t₀ v
  intro heq
  have := hwalk pu
  have := hwalk pv
  have := Fin.val_ne_of_ne (c.valid hadj)
  omega

theorem bipartite_graph_dist_adj_succ {G : SimpleGraph V} (hbip : G.IsBipartite)
    (hconn : G.Connected) (t₀ : V) {u v : V} (hadj : G.Adj u v) :
    G.dist t₀ v = G.dist t₀ u + 1 ∨ G.dist t₀ u = G.dist t₀ v + 1 := by
  have hne := bipartite_graph_dist_adj_ne hbip hconn t₀ hadj
  have hdiff := hadj.diff_dist_adj (u := t₀)
  omega

theorem bipartite_dist_vertex_adj_diff [Finite V] {W : WeightedGraph V} (hbip : W.graph.IsBipartite)
    {ℓ : ℝ} (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ)
    (t₀ : V) {u v : V} (hadj : W.graph.Adj u v) :
    |Dist.dist (vertex t₀ : MetricGraph W) (vertex u) -
      Dist.dist (vertex t₀ : MetricGraph W) (vertex v)| = ℓ := by
  have hℓ : 0 < ℓ := hconst _ (W.graph.mem_edgeSet.mpr hadj) ▸ W.weight_pos hadj
  rw [dist_vertex_eq_of_const_weight hconst, dist_vertex_eq_of_const_weight hconst]
  rcases bipartite_graph_dist_adj_succ hbip W.connected t₀ hadj with h | h <;>
    simp [h, mul_add, abs_of_pos hℓ]

theorem bipartite_const_weight_dist_edgePoint_affine [Finite V] {W : WeightedGraph V}
    (hbip : W.graph.IsBipartite) {ℓ : ℝ}
    (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ)
    (t₀ : V) (d : W.graph.Dart) (s : unitInterval) :
    Dist.dist (vertex t₀ : MetricGraph W) (edgePoint d s) =
      (1 - (s : ℝ)) * Dist.dist (vertex t₀ : MetricGraph W) (vertex d.fst) +
        (s : ℝ) * Dist.dist (vertex t₀ : MetricGraph W) (vertex d.snd) := by
  have hw : W.weight d.edge = ℓ := hconst d.edge d.edge_mem
  have hℓ : 0 < ℓ := hw ▸ W.dart_weight_pos d
  rw [dist_vertex_edgePoint, hw, ← dist_vertex, ← dist_vertex,
    dist_vertex_eq_of_const_weight hconst, dist_vertex_eq_of_const_weight hconst]
  rcases bipartite_graph_dist_adj_succ hbip W.connected t₀ d.adj with h | h <;>
    rw [h, Nat.cast_add, Nat.cast_one]
  · rw [min_eq_left (by nlinarith [hℓ, s.property.1, s.property.2])]
    ring
  · rw [min_eq_right (by nlinarith [hℓ, s.property.1, s.property.2])]
    ring

theorem bipartite_equalLength_dist_edgePoint_affine [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (t₀ : V) (d : G.Dart) (s : unitInterval) :
    Dist.dist (vertex t₀ : MetricGraph (equalLength G hconn ℓ hℓ)) (edgePoint d s) =
      (1 - (s : ℝ)) *
          Dist.dist (vertex t₀ : MetricGraph (equalLength G hconn ℓ hℓ)) (vertex d.fst) +
        (s : ℝ) *
          Dist.dist (vertex t₀ : MetricGraph (equalLength G hconn ℓ hℓ)) (vertex d.snd) :=
  bipartite_const_weight_dist_edgePoint_affine
    (W := equalLength G hconn ℓ hℓ) hbip (fun _ _ => rfl) t₀ d s

/-! ### Midpoint subdivision of an equal-length graph -/

private noncomputable def halfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfUnit_pos : (0 : ℝ) < halfUnit := by
  norm_num [halfUnit]

private theorem halfUnit_lt_one : (halfUnit : ℝ) < 1 := by
  norm_num [halfUnit]

open Classical in
/-- Finite set of all vertices together with the midpoint `edgePoint _ (1 / 2)` of each edge. -/
noncomputable def midpointPoints [Finite V] (W : WeightedGraph V) : Finset (MetricGraph W) :=
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W.graph.edgeSet := Fintype.ofFinite _
  Finset.univ.image vertex ∪
    Finset.univ.image (fun e : W.graph.edgeSet => edgePoint (edgeDartOfSym2 e) halfUnit)

theorem vertex_mem_midpointPoints [Finite V] (W : WeightedGraph V) (v : V) :
    vertex v ∈ midpointPoints W := by
  classical
  simp [midpointPoints]

/-- The subdivision of `W` obtained by inserting the midpoint of every edge. -/
@[expose] noncomputable def midpointSubdivision [Finite V] (W : WeightedGraph V) :
    WeightedGraph { z : MetricGraph W // z ∈ midpointPoints W } :=
  subdivide W (midpointPoints W) (vertex_mem_midpointPoints W)

private theorem mem_midpointPoints_on_dart_iff [Finite V] (W : WeightedGraph V)
    (e : W.graph.edgeSet) (u : unitInterval) :
    edgePoint (edgeDartOfSym2 e) u ∈ midpointPoints W ↔
      u = 0 ∨ u = halfUnit ∨ u = 1 := by
  classical
  simp only [midpointPoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro (⟨v, hv⟩ | ⟨e', he'⟩)
    · rcases edgePoint_eq_vertex_iff.mp hv.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · obtain ⟨rfl, rfl⟩ :=
        (edgePoint_edgeDartOfSym2_eq_iff_of_mem_Ioo halfUnit_pos halfUnit_lt_one).mp he'.symm
      simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨_, (edgePoint_zero _).symm⟩
    · exact Or.inr ⟨e, rfl⟩
    · exact Or.inl ⟨_, (edgePoint_one _).symm⟩

private theorem midpoint_forward_cases [Finite V] (W : WeightedGraph V)
    {e : W.graph.edgeSet} {s t : unitInterval} (hst : (s : ℝ) < t)
    (hs : edgePoint (edgeDartOfSym2 e) s ∈ midpointPoints W)
    (ht : edgePoint (edgeDartOfSym2 e) t ∈ midpointPoints W)
    (hno : ∀ r : unitInterval, (s : ℝ) < r → (r : ℝ) < t →
      edgePoint (edgeDartOfSym2 e) r ∉ midpointPoints W) :
    (s = 0 ∧ t = halfUnit) ∨ (s = halfUnit ∧ t = 1) := by
  have hmid := (mem_midpointPoints_on_dart_iff W e halfUnit).mpr (Or.inr (Or.inl rfl))
  rcases (mem_midpointPoints_on_dart_iff W e s).mp hs with rfl | rfl | rfl <;>
    rcases (mem_midpointPoints_on_dart_iff W e t).mp ht with rfl | rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exact absurd hmid (hno halfUnit halfUnit_pos halfUnit_lt_one)
    | exact absurd hst (by norm_num [halfUnit])

private theorem midpoint_witness_diff [Finite V] (W : WeightedGraph V)
    {x y : { z : MetricGraph W // z ∈ midpointPoints W }}
    {d : W.graph.Dart} {s t : unitInterval} (hst : (s : ℝ) < t)
    (hs : edgePoint d s = x.val) (ht : edgePoint d t = y.val)
    (hno : ∀ r : unitInterval, (s : ℝ) < r → (r : ℝ) < t →
      edgePoint d r ∉ midpointPoints W) :
    ((t : ℝ) - s = 1 / 2) ∧
      (((∃ v : V, x.val = vertex v) ∧ (∃ e : W.graph.edgeSet,
          y.val = edgePoint (edgeDartOfSym2 e) halfUnit)) ∨
       ((∃ e : W.graph.edgeSet, x.val = edgePoint (edgeDartOfSym2 e) halfUnit) ∧
          (∃ v : V, y.val = vertex v))) := by
  wlog hd : ∃ e : W.graph.edgeSet, d = edgeDartOfSym2 e generalizing x y d s t
  · let e : W.graph.edgeSet := ⟨d.edge, d.edge_mem⟩
    have hsym : d = (edgeDartOfSym2 e).symm :=
      ((dart_edge_eq_iff d (edgeDartOfSym2 e)).mp (edgeDartOfSym2_edge e).symm).resolve_left
        fun h => hd ⟨e, h⟩
    obtain ⟨hdiff, hbip⟩ := this (x := y) (y := x) (d := d.symm)
      (s := unitInterval.symm t) (t := unitInterval.symm s)
      (by linarith [unitInterval.coe_symm_eq s, unitInterval.coe_symm_eq t])
      ((edgePoint_symm d t).trans ht) ((edgePoint_symm d s).trans hs)
      (fun r hr1 hr2 hr => hno (unitInterval.symm r)
        (by linarith [unitInterval.coe_symm_eq s, unitInterval.coe_symm_eq r])
        (by linarith [unitInterval.coe_symm_eq t, unitInterval.coe_symm_eq r])
        (edgePoint_symm' d r ▸ hr))
      ⟨e, by rw [hsym, Dart.symm_symm]⟩
    exact ⟨by linarith [unitInterval.coe_symm_eq s, unitInterval.coe_symm_eq t],
      hbip.symm.imp And.symm And.symm⟩
  · obtain ⟨e, rfl⟩ := hd
    rcases midpoint_forward_cases W hst (hs ▸ x.property) (ht ▸ y.property) hno with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num [halfUnit], Or.inl
        ⟨⟨_, hs.symm.trans (edgePoint_zero _)⟩, ⟨e, ht.symm⟩⟩⟩
    · exact ⟨by norm_num [halfUnit], Or.inr
        ⟨⟨e, hs.symm⟩, ⟨_, ht.symm.trans (edgePoint_one _)⟩⟩⟩

theorem midpointSubdivision_isBipartite [Finite V] (W : WeightedGraph V) :
    (midpointSubdivision W).graph.IsBipartite :=
  SimpleGraph.IsBipartiteWith.isBipartite
    (s := { x | ∃ v : V, x.val = vertex v })
    (t := { x | ∃ e : W.graph.edgeSet, x.val = edgePoint (edgeDartOfSym2 e) halfUnit })
    { disjoint := Set.disjoint_left.mpr fun _ ⟨v, hv⟩ ⟨e, he⟩ => by
        rcases edgePoint_eq_vertex_iff.mp (he.symm.trans hv) with ⟨h0, _⟩ | ⟨h1, _⟩ <;>
          exact absurd (congrArg Subtype.val ‹_›) (by norm_num [halfUnit])
      mem_of_adj := fun _ _ hadj => by
        rcases (subdivide_adj_iff ..).mp hadj with ⟨_, d, s, t, hst, hs, ht, hno⟩
        exact (midpoint_witness_diff W hst hs ht hno).2 }

theorem midpointSubdivision_weight_eq [Finite V] {W : WeightedGraph V} {ℓ : ℝ}
    (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ)
    {e' : Sym2 { z : MetricGraph W // z ∈ midpointPoints W }}
    (he' : e' ∈ (midpointSubdivision W).graph.edgeSet) :
    (midpointSubdivision W).weight e' = ℓ / 2 := by
  let d' := edgeDartOfSym2 ⟨e', he'⟩
  have he_eq : d'.edge = e' := edgeDartOfSym2_edge ⟨e', he'⟩
  obtain ⟨d, s, t, hst, hs, ht, hno, hw, _⟩ :=
    subdivideEquiv_edgePoint (vertex_mem_midpointPoints W) d' 0
  rw [← he_eq, show (midpointSubdivision W).weight d'.edge = _ from hw,
    (midpoint_witness_diff W hst hs ht hno).1, hconst d.edge d.edge_mem]
  ring

theorem midpointSubdivision_dist_edgePoint_affine [Finite V] {W : WeightedGraph V} {ℓ : ℝ}
    (hconst : ∀ e ∈ W.graph.edgeSet, W.weight e = ℓ)
    (t₀ : { z : MetricGraph W // z ∈ midpointPoints W })
    (d' : (midpointSubdivision W).graph.Dart) (s : unitInterval) :
    Dist.dist (vertex t₀ : MetricGraph (midpointSubdivision W)) (edgePoint d' s) =
      (1 - (s : ℝ)) *
          Dist.dist (vertex t₀ : MetricGraph (midpointSubdivision W)) (vertex d'.fst) +
        (s : ℝ) *
          Dist.dist (vertex t₀ : MetricGraph (midpointSubdivision W)) (vertex d'.snd) :=
  bipartite_const_weight_dist_edgePoint_affine
    (midpointSubdivision_isBipartite W)
    (fun _ he => midpointSubdivision_weight_eq hconst he) t₀ d' s

end Cslib.ForMathlib.SimpleGraph.MetricGraph
