/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.Cycle
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.CycleDarts
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.NearVertex
import CslibFrontier.GameTheory.Mechanism.FacilityLocation.Interval
import Mathlib.Tactic.Linarith

/-!
# Arbitrary-cycle dictatorship on metric graphs (Schummer–Vohra Theorem 2)

This module proves the full arbitrary-cycle dictatorship theorem of [SchummerVohra2002],
Theorem 2 (Section 4, p. 21 of the January 2001 author preprint; surveyed in
[SchummerVohra2007], §10.6, p. 263), superseding the shortest-cycle-only step in
`CslibFrontier.GameTheory.Mechanism.FacilityLocation.Cycle`:

On any finite connected weighted metric graph `MetricGraph W` containing at least one cycle, every
deterministic strategyproof and onto facility-location mechanism has a **single** dictator `i₀`
whose report determines the outcome simultaneously on **every** cycle `c.IsCycle` in `W.graph` —
and in fact on the entire **cycle core** `cycleCore W` (the union of all cycles and all simple
paths connecting cycles).

## Proof structure

1. **Cycle core geometry (`InCycleCore`, `cycleCore`)**: every edge outside `InCycleCore W` is a
   bridge separating an acyclic tail from `cycleCore W`. Consequently, `cycleCore W` is
   geodesically convex (`isConvex_cycleCore`), and leaving `cycleCore W` along a non-core dart `d'`
   moves strictly away from every point of `cycleCore W`
   (`dist_cycleCore_edgePoint_of_not_inCycleCore`).
2. **Two-agent dart and vertex propagation**: starting from a shortest cycle `c₀` where a two-agent
   strategyproof mechanism unanimous on `cycleCore W` is dictatorial (by
   `finTwo_cycleDictator_of_isShortestCycle`), local Moulin monotonicity propagates unilateral
   pulling along every dart of `InCycleCore W` (`dartProp0_of_fst_fixed`) and across every vertex
   of `cycleCore W` (`vertex_propagation`), yielding uniform local dictatorship on `cycleCore W`.
3. **Distance induction on `cycleCore W`**: because `cycleCore W` is geodesically convex and
   non-core darts move strictly farther from every point in `cycleCore W`, natural-number induction
   in fixed increments `η / 2` extends local dictatorship to global two-agent dictatorship on all
   of `cycleCore W` (`finTwo_cycleCoreDictator`).
4. **Finite-agent lifting**: `exists_dictator_on_of_finTwo` lifts two-agent dictatorship on
   `cycleCore W` to any finite nonempty electorate (`exists_cycleCoreDictator`), yielding
   simultaneous arbitrary-cycle dictatorship (`exists_cycleDictator_forall`) and the verbatim
   single-cycle statement of Theorem 2 (`exists_cycleDictator`).

## Main definitions

* `Cslib.GameTheory.FacilityLocation.InCycleCore`: predicate that an edge belongs to a simple path
  between two (not necessarily distinct) cycle vertices of `W.graph`.
* `Cslib.GameTheory.FacilityLocation.cycleCore`: the subset of `MetricGraph W` formed by all
  closed edges in `InCycleCore W`.

## Main results

* `Cslib.GameTheory.FacilityLocation.range_circleMap_subset_cycleCore`: every cycle `c.IsCycle`
  lies inside `cycleCore W`.
* `Cslib.GameTheory.FacilityLocation.isConvex_cycleCore`: `cycleCore W` is geodesically convex in
  `MetricGraph W`.
* `Cslib.GameTheory.FacilityLocation.exists_cycleCoreDictator`: every deterministic strategyproof
  onto mechanism on a finite non-acyclic metric graph is dictatorial on `cycleCore W`.
* `Cslib.GameTheory.FacilityLocation.exists_cycleDictator_forall`: a single agent dictates
  simultaneously on every cycle `c.IsCycle` of `W.graph`.
* `Cslib.GameTheory.FacilityLocation.exists_cycleDictator`: **Theorem 2** of [SchummerVohra2002]
  for any arbitrary cycle `c.IsCycle` in a finite connected metric graph.

## References

* [J. Schummer and R. V. Vohra, *Strategy-proof Location on a Network*][SchummerVohra2002]
* [J. Schummer and R. V. Vohra, *Mechanism Design without Money*][SchummerVohra2007]
-/

public section

namespace Cslib.GameTheory.FacilityLocation

open SimpleGraph SimpleGraph.MetricGraph

/-! ### Cycle core of a weighted graph -/

/-- An edge `e` lies in the **cycle core** of `W.graph` if it belongs to a simple path between
two (not necessarily distinct) vertices that each lie on a cycle of `W.graph`. This comprises
every edge of every cycle and every edge on any simple path connecting two cycles. -/
@[expose] def InCycleCore {V : Type*} (W : WeightedGraph V) (e : Sym2 V) : Prop :=
  ∃ (u v : V) (c₁ : W.graph.Walk u u) (c₂ : W.graph.Walk v v) (p : W.graph.Walk u v),
    c₁.IsCycle ∧ c₂.IsCycle ∧ p.IsPath ∧ e ∈ p.edges

/-- The **cycle core** of `MetricGraph W`: the union of all closed edges whose underlying edge
lies in `InCycleCore W`. -/
@[expose] def cycleCore {V : Type*} (W : WeightedGraph V) : Set (MetricGraph W) :=
  { x | ∃ (d : W.graph.Dart) (t : unitInterval), InCycleCore W d.edge ∧ x = edgePoint d t }

section CycleCoreGeometry

variable {V : Type*} {W : WeightedGraph V}

/-- Every edge of any cycle lies in `InCycleCore W`. -/
theorem inCycleCore_of_mem_cycle {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    {e : Sym2 V} (he : e ∈ c.edges) : InCycleCore W e := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : W.graph.Adj a b := c.adj_of_mem_edges he
    have ha : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
    have hb : b ∈ c.support := Walk.snd_mem_support_of_mem_edges c he
    exact ⟨a, b, c.rotate a ha, c.rotate b hb, Walk.cons hadj .nil,
      (c.isCycle_rotate ha).mpr hc, (c.isCycle_rotate hb).mpr hc,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), by simp⟩

/-- Every point on any cycle `c.IsCycle` belongs to `cycleCore W`. -/
theorem range_circleMap_subset_cycleCore {v₀ : V} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) : Set.range (circleMap hc) ⊆ cycleCore W := by
  classical
  rintro _ ⟨s, rfl⟩
  rcases circleMap_local_dichotomy hc s with
    ⟨d, t, δ, hd_mem, ht0, ht1, hδ, hmap⟩ |
    ⟨v, d₁, _, _, _, hd₁_fst, _, _, hd₁_mem, _, hs_v, _, _⟩
  · obtain ⟨_, _, h0, h1, hcm⟩ := hmap 0 ⟨by linarith, hδ.le⟩
    simp only [add_zero, zero_div] at hcm
    exact ⟨d, ⟨t, ht0.le, ht1.le⟩,
      inCycleCore_of_mem_cycle hc (by rw [Walk.edges]; exact List.mem_map.mpr ⟨d, hd_mem, rfl⟩),
      hcm⟩
  · refine ⟨d₁, 0, inCycleCore_of_mem_cycle hc hd₁_mem, ?_⟩
    rw [hs_v, ← hd₁_fst, edgePoint_zero]

private lemma vertex_mem_cycleCore_iff (v : V) :
    (vertex v : MetricGraph W) ∈ cycleCore W ↔
      ∃ d : W.graph.Dart, d.fst = v ∧ InCycleCore W d.edge := by
  constructor
  · rintro ⟨d, t, hcore, heq⟩
    rcases edgePoint_eq_vertex_iff.mp heq.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨d, rfl, hcore⟩
    · exact ⟨d.symm, rfl, by simpa only [Dart.edge_symm] using hcore⟩
  · rintro ⟨d, rfl, hcore⟩
    exact ⟨d, 0, hcore, (edgePoint_zero d).symm⟩

private lemma inCycleCore_of_reachable_deleteEdges (d : W.graph.Dart)
    (hreach : (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd) :
    InCycleCore W d.edge := by
  have hnb : ¬ W.graph.IsBridge d.edge := fun hb => (isBridge_iff.mp hb) hreach
  have hmem : d.edge ∈ W.graph.edgeSet := d.adj
  rw [isBridge_iff_forall_cycle_notMem hmem] at hnb
  push Not at hnb
  obtain ⟨u, c, hc, hed⟩ := hnb
  exact inCycleCore_of_mem_cycle hc hed

private lemma reachable_deleteEdges_of_walk_notMem {u v : V} {e : Sym2 V}
    (p : W.graph.Walk u v) (hp : e ∉ p.edges) :
    (W.graph.deleteEdges {e}).Reachable u v := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hp
    have hadj' : (W.graph.deleteEdges {e}).Adj a b := ⟨hadj, by simp [Ne.symm hp.1]⟩
    exact hadj'.reachable.trans (ih hp.2)

private lemma exists_cycle_reachable_deleteEdges {x : V}
    (hx : (vertex x : MetricGraph W) ∈ cycleCore W) (e : Sym2 V) :
    ∃ (u : V) (c : W.graph.Walk u u), c.IsCycle ∧ (W.graph.deleteEdges {e}).Reachable x u := by
  classical
  obtain ⟨d, rfl, u₁, u₂, c₁, c₂, p, hc₁, hc₂, hp, hdp⟩ := (vertex_mem_cycleCore_iff x).mp hx
  have hx_sup : d.fst ∈ p.support := Walk.fst_mem_support_of_mem_edges p hdp
  let p₁ := p.takeUntil d.fst hx_sup
  let p₂ := p.dropUntil d.fst hx_sup
  have hspec : p₁.append p₂ = p := p.take_spec hx_sup
  have hnd : (p₁.edges ++ p₂.edges).Nodup := by
    rw [← Walk.edges_append, hspec]
    exact hp.isTrail.edges_nodup
  by_cases he1 : e ∈ p₁.edges
  · have he2 : e ∉ p₂.edges := fun h => (List.nodup_append.mp hnd).2.2 e he1 e h rfl
    exact ⟨u₂, c₂, hc₂, reachable_deleteEdges_of_walk_notMem p₂ he2⟩
  · have he1' : e ∉ p₁.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
    exact ⟨u₁, c₁, hc₁, reachable_deleteEdges_of_walk_notMem p₁.reverse he1'⟩

private lemma not_reachable_deleteEdges_of_not_inCycleCore {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {w : V} (hw : (vertex w : MetricGraph W) ∈ cycleCore W) :
    ¬ (W.graph.deleteEdges {d.edge}).Reachable d.snd w := by
  classical
  intro hreach
  have hbridge : ¬ (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd := fun h =>
    hnot (inCycleCore_of_reachable_deleteEdges d h)
  obtain ⟨u₁, c₁, hc₁, hr₁⟩ := exists_cycle_reachable_deleteEdges hfst d.edge
  obtain ⟨u₂, c₂, hc₂, hr₂⟩ := exists_cycle_reachable_deleteEdges hw d.edge
  obtain ⟨p₁, hp₁⟩ := hr₁.symm.exists_isPath
  obtain ⟨p₂, hp₂⟩ := (hreach.trans hr₂).exists_isPath
  let q₁ : W.graph.Walk u₁ d.fst := p₁.mapLe (deleteEdges_le {d.edge})
  let q₂ : W.graph.Walk d.snd u₂ := p₂.mapLe (deleteEdges_le {d.edge})
  have hq₁ : q₁.IsPath := hp₁.mapLe (deleteEdges_le {d.edge})
  have hq₂ : q₂.IsPath := hp₂.mapLe (deleteEdges_le {d.edge})
  have hdisj : ∀ z, z ∈ q₁.support → z ∉ q₂.support := fun z hz1 hz2 => by
    have hz1' : z ∈ p₁.support := by simpa [q₁, Walk.mapLe] using hz1
    have hz2' : z ∈ p₂.support := by simpa [q₂, Walk.mapLe] using hz2
    have h1 : (W.graph.deleteEdges {d.edge}).Reachable z d.fst :=
      ⟨p₁.dropUntil z hz1'⟩
    have h2 : (W.graph.deleteEdges {d.edge}).Reachable d.snd z :=
      ⟨p₂.takeUntil z hz2'⟩
    exact hbridge (h1.symm.trans h2.symm)
  have happ : (q₁.append (Walk.cons d.adj q₂)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnd1 : q₁.support.Nodup := hq₁.support_nodup
    have hnd2 : q₂.support.Nodup := hq₂.support_nodup
    rw [Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    exact hdisj a ha (hab ▸ hb)
  refine hnot ⟨u₁, u₂, c₁, c₂, q₁.append (Walk.cons d.adj q₂), hc₁, hc₂, happ, ?_⟩
  rw [Walk.edges_append, Walk.edges_cons]
  exact List.mem_append_right _ (List.mem_cons_self ..)

private lemma walkLength_ge_of_reachable_deleteEdges {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {w : V} (hw : (vertex w : MetricGraph W) ∈ cycleCore W) :
    ∀ {a : V} (p : W.graph.Walk a w),
      (W.graph.deleteEdges {d.edge}).Reachable d.snd a →
      W.weight d.edge + W.graph.vertexDist W.weight d.fst w ≤ walkLength W.weight p := by
  have hbridge : ¬ (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd := fun h =>
    hnot (inCycleCore_of_reachable_deleteEdges d h)
  have hnw : ¬ (W.graph.deleteEdges {d.edge}).Reachable d.snd w :=
    not_reachable_deleteEdges_of_not_inCycleCore hnot hfst hw
  intro a p
  induction p with
  | nil => intro h; exact absurd h hnw
  | @cons x y z hadj q ih =>
    intro hreach
    rw [walkLength_cons]
    by_cases he : s(x, y) = d.edge
    · rw [he]
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hreach.symm hbridge
      · have hle := vertexDist_le W.weight_nonneg q
        linarith
    · have hadj' : (W.graph.deleteEdges {d.edge}).Adj x y := ⟨hadj, by simp [he]⟩
      have hreach' : (W.graph.deleteEdges {d.edge}).Reachable d.snd y :=
        hreach.trans hadj'.reachable
      have hpos : 0 ≤ W.weight s(x, y) := (W.dart_weight_pos ⟨(x, y), hadj⟩).le
      linarith [ih hw hnw hreach']

private lemma vertexDist_ge_of_reachable_deleteEdges [Finite V] {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {w : V} (hw : (vertex w : MetricGraph W) ∈ cycleCore W)
    {a : V} (hreach : (W.graph.deleteEdges {d.edge}).Reachable d.snd a) :
    W.weight d.edge + W.graph.vertexDist W.weight d.fst w ≤ W.graph.vertexDist W.weight a w := by
  obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected a w)
  rw [← hp]
  exact walkLength_ge_of_reachable_deleteEdges hnot hfst hw p hreach

private lemma dist_cycleCore_vertex_ge_of_reachable_deleteEdges [Finite V] {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {b : MetricGraph W} (hb : b ∈ cycleCore W)
    {u : V} (hreach : (W.graph.deleteEdges {d.edge}).Reachable d.snd u) :
    dist b (vertex d.fst) + W.weight d.edge ≤ dist b (vertex u) := by
  obtain ⟨d_b, t_b, hcore_b, rfl⟩ := hb
  have hfst_b : (vertex d_b.fst : MetricGraph W) ∈ cycleCore W :=
    (vertex_mem_cycleCore_iff _).mpr ⟨d_b, rfl, hcore_b⟩
  have hsnd_b : (vertex d_b.snd : MetricGraph W) ∈ cycleCore W :=
    (vertex_mem_cycleCore_iff _).mpr ⟨d_b.symm, rfl, by simpa only [Dart.edge_symm] using hcore_b⟩
  have hge_fst := vertexDist_ge_of_reachable_deleteEdges hnot hfst hfst_b hreach
  have hge_snd := vertexDist_ge_of_reachable_deleteEdges hnot hfst hsnd_b hreach
  rw [dist_edgePoint_vertex, dist_edgePoint_vertex,
    vertexDist_comm d_b.fst d.fst, vertexDist_comm d_b.snd d.fst,
    vertexDist_comm d_b.fst u, vertexDist_comm d_b.snd u]
  have hml := min_le_left
    ((t_b : ℝ) * W.weight d_b.edge + W.graph.vertexDist W.weight d.fst d_b.fst)
    ((1 - (t_b : ℝ)) * W.weight d_b.edge + W.graph.vertexDist W.weight d.fst d_b.snd)
  have hmr := min_le_right
    ((t_b : ℝ) * W.weight d_b.edge + W.graph.vertexDist W.weight d.fst d_b.fst)
    ((1 - (t_b : ℝ)) * W.weight d_b.edge + W.graph.vertexDist W.weight d.fst d_b.snd)
  exact le_min (by linarith) (by linarith)

/-- Moving from a cycle-core vertex `d.fst` along a non-core dart `d` moves strictly away from
every point `b ∈ cycleCore W`: `dist b (edgePoint d t) = dist b (vertex d.fst) + t * w`. -/
private lemma dist_cycleCore_edgePoint_of_not_inCycleCore [Finite V] {d : W.graph.Dart}
    (hnot : ¬ InCycleCore W d.edge)
    (hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W)
    {b : MetricGraph W} (hb : b ∈ cycleCore W) (t : unitInterval) :
    dist b (edgePoint d t) = dist b (vertex d.fst) + (t : ℝ) * W.weight d.edge := by
  have hdb_snd := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hnot hfst hb (.refl _)
  obtain ⟨d_b, t_b, hcore_b, rfl⟩ := hb
  have hne : d_b.edge ≠ d.edge := fun h => hnot (h ▸ hcore_b)
  rw [dist_edgePoint_eq_min_of_edge_ne hne]
  have hw := (W.dart_weight_pos d).le
  exact min_eq_left (by nlinarith [t.property.1, t.property.2, hdb_snd])

private lemma exists_exit_bridge_of_not_mem_cycleCore {v₀ u : V}
    (hv₀ : (vertex v₀ : MetricGraph W) ∈ cycleCore W)
    (hu : (vertex u : MetricGraph W) ∉ cycleCore W) :
    ∃ d₀ : W.graph.Dart, (vertex d₀.fst : MetricGraph W) ∈ cycleCore W ∧
      ¬ InCycleCore W d₀.edge ∧ (W.graph.deleteEdges {d₀.edge}).Reachable d₀.snd u := by
  classical
  have hdirect : ∀ n : ℕ, ∀ v : V, (vertex v : MetricGraph W) ∈ cycleCore W →
      ∀ p : W.graph.Walk v u, p.length = n →
      ∃ d₀ : W.graph.Dart, (vertex d₀.fst : MetricGraph W) ∈ cycleCore W ∧
        ¬ InCycleCore W d₀.edge ∧ (W.graph.deleteEdges {d₀.edge}).Reachable d₀.snd u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv p hlen
      cases p with
      | nil => exact absurd hv hu
      | @cons _ b _ hadj q =>
        by_cases hall : ∀ z ∈ q.support, (vertex z : MetricGraph W) ∉ cycleCore W
        · let d₀ : W.graph.Dart := ⟨(v, b), hadj⟩
          have hb : (vertex b : MetricGraph W) ∉ cycleCore W := hall b (Walk.start_mem_support q)
          have hnot : ¬ InCycleCore W d₀.edge := fun hcore =>
            hb ((vertex_mem_cycleCore_iff b).mpr
              ⟨d₀.symm, rfl, by simpa only [Dart.edge_symm] using hcore⟩)
          refine ⟨d₀, hv, hnot, reachable_deleteEdges_of_walk_notMem q fun hed => ?_⟩
          exact hall v (Walk.fst_mem_support_of_mem_edges q hed) hv
        · push Not at hall
          obtain ⟨z, hz_sup, hz_core⟩ := hall
          have hlen_lt : (q.dropUntil z hz_sup).length < n := by
            have h1 := congrArg Walk.length (q.take_spec hz_sup)
            rw [Walk.length_append] at h1
            rw [← hlen, Walk.length_cons]
            omega
          exact ih (q.dropUntil z hz_sup).length hlen_lt z hz_core (q.dropUntil z hz_sup) rfl
  obtain ⟨p⟩ := W.connected v₀ u
  exact hdirect p.length v₀ hv₀ p rfl

/-- `cycleCore W` is geodesically convex in `MetricGraph W`: every shortest path between two
points of `cycleCore W` stays inside `cycleCore W`. -/
theorem isConvex_cycleCore [Finite V] {a b : MetricGraph W}
    (ha : a ∈ cycleCore W) (hb : b ∈ cycleCore W) :
    interval a b ⊆ cycleCore W := by
  rcases ha with ⟨d_a, t_a, hcore_a, rfl⟩
  have ha' : (edgePoint d_a t_a : MetricGraph W) ∈ cycleCore W := ⟨d_a, t_a, hcore_a, rfl⟩
  have hv₀ : (vertex d_a.fst : MetricGraph W) ∈ cycleCore W :=
    (vertex_mem_cycleCore_iff _).mpr ⟨d_a, rfl, hcore_a⟩
  intro z hz
  by_contra hz_not
  rw [mem_interval_iff] at hz
  induction z using MetricGraph.ind with
  | vertex u =>
    obtain ⟨d₀, hd₀_fst, hd₀_not, hreach⟩ := exists_exit_bridge_of_not_mem_cycleCore hv₀ hz_not
    have h1 := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst ha' hreach
    have h2 := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst hb hreach
    have htri := dist_triangle (edgePoint d_a t_a : MetricGraph W) (vertex d₀.fst) b
    have hpos := W.dart_weight_pos d₀
    linarith [_root_.dist_comm (vertex u) b, _root_.dist_comm (vertex d₀.fst) b]
  | edgePoint d t ht0 ht1 =>
    have hnot_d : ¬ InCycleCore W d.edge := fun h => hz_not ⟨d, t, h, rfl⟩
    by_cases hfst : (vertex d.fst : MetricGraph W) ∈ cycleCore W
    · have h1 := dist_cycleCore_edgePoint_of_not_inCycleCore hnot_d hfst ha' t
      have h2 := dist_cycleCore_edgePoint_of_not_inCycleCore hnot_d hfst hb t
      have htri := dist_triangle (edgePoint d_a t_a : MetricGraph W) (vertex d.fst) b
      have hpos : 0 < (t : ℝ) * W.weight d.edge := mul_pos ht0 (W.dart_weight_pos d)
      linarith [_root_.dist_comm (edgePoint d t) b, _root_.dist_comm (vertex d.fst) b]
    · by_cases hsnd : (vertex d.snd : MetricGraph W) ∈ cycleCore W
      · have hnot_ds : ¬ InCycleCore W d.symm.edge := by
          simpa only [Dart.edge_symm] using hnot_d
        have h1 :=
          dist_cycleCore_edgePoint_of_not_inCycleCore hnot_ds hsnd ha' (unitInterval.symm t)
        have h2 := dist_cycleCore_edgePoint_of_not_inCycleCore hnot_ds hsnd hb (unitInterval.symm t)
        rw [edgePoint_symm, Dart.fst_symm] at h1 h2
        have htri := dist_triangle (edgePoint d_a t_a : MetricGraph W) (vertex d.snd) b
        have hpos : 0 < ((unitInterval.symm t : unitInterval) : ℝ) * W.weight d.symm.edge :=
          mul_pos (sub_pos.mpr ht1) (W.dart_weight_pos d.symm)
        linarith [_root_.dist_comm (edgePoint d t) b, _root_.dist_comm (vertex d.snd) b]
      · obtain ⟨d₀, hd₀_fst, hd₀_not, hr_fst⟩ := exists_exit_bridge_of_not_mem_cycleCore hv₀ hfst
        have hne_d0 : d.edge ≠ d₀.edge := fun he => by
          rcases (dart_edge_eq_iff d d₀).mp he with rfl | hsym
          · exact hfst hd₀_fst
          · exact hsnd (by rw [show d.snd = d₀.fst from by rw [hsym]; rfl]; exact hd₀_fst)
        have hadj_del : (W.graph.deleteEdges {d₀.edge}).Adj d.fst d.snd :=
          ⟨d.adj, by simp [hne_d0]⟩
        have hr_snd : (W.graph.deleteEdges {d₀.edge}).Reachable d₀.snd d.snd :=
          hr_fst.trans hadj_del.reachable
        have hbound (x : MetricGraph W) (hx : x ∈ cycleCore W) :
            dist x (vertex d₀.fst) + W.weight d₀.edge ≤ dist x (edgePoint d t) := by
          obtain ⟨d_x, t_x, hcore_x, rfl⟩ := hx
          have hne_xd : d_x.edge ≠ d.edge := fun h => hnot_d (h ▸ hcore_x)
          rw [dist_edgePoint_eq_min_of_edge_ne hne_xd]
          have h1 := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst
            ⟨d_x, t_x, hcore_x, rfl⟩ hr_fst
          have h2 := dist_cycleCore_vertex_ge_of_reachable_deleteEdges hd₀_not hd₀_fst
            ⟨d_x, t_x, hcore_x, rfl⟩ hr_snd
          exact le_min
            (by linarith [mul_nonneg t.property.1 (W.dart_weight_nonneg d)])
            (by linarith [mul_nonneg (sub_nonneg.mpr t.property.2) (W.dart_weight_nonneg d)])
        have h1 := hbound _ ha'
        have h2 := hbound b hb
        have htri := dist_triangle (edgePoint d_a t_a : MetricGraph W) (vertex d₀.fst) b
        have hpos := W.dart_weight_pos d₀
        linarith [_root_.dist_comm (edgePoint d t) b, _root_.dist_comm (vertex d₀.fst) b]

end CycleCoreGeometry

/-! ### Two-agent dart propagation and vertex propagation on the cycle core -/

section TwoAgentPropagation

variable {V : Type*} (W : WeightedGraph V) [Finite V]

private lemma sp_left [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof) (a b a' : MetricGraph W) :
    dist a (f ![a, b]) ≤ dist a (f ![a', b]) := by
  have hupd : Function.update ![a, b] 0 a' = ![a', b] := by ext i; fin_cases i <;> rfl
  simpa only [hupd, Matrix.cons_val_zero] using
    (Mechanism.isStrategyProof_deterministic_iff f).mp hf_sp ![a, b] 0 a'

private lemma sp_right [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof) (a b b' : MetricGraph W) :
    dist b (f ![a, b]) ≤ dist b (f ![a, b']) := by
  have hupd : Function.update ![a, b] 1 b' = ![a, b'] := by ext i; fin_cases i <;> rfl
  simpa only [hupd, Matrix.cons_val_one, Matrix.cons_val_zero] using
    (Mechanism.isStrategyProof_deterministic_iff f).mp hf_sp ![a, b] 1 b'

omit [Finite V] in
private lemma pair_unam {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p) {p : MetricGraph W} (hp : p ∈ cycleCore W) :
    f ![p, p] = p := by
  have hconst : (![p, p] : Fin 2 → MetricGraph W) = fun _ => p := by ext i; fin_cases i <;> rfl
  rw [hconst, hf_unam p hp]

omit [Finite V] in
private lemma dart_eq_of_edge_fst {d₁ d₂ : W.graph.Dart}
    (he : d₁.edge = d₂.edge) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ :=
  ((dart_edge_eq_iff d₁ d₂).mp he).resolve_right fun hsym =>
    d₂.adj.ne (by rw [← hfst, hsym]; rfl)

/-- Point at arc-length offset `r` along dart `d` (clamped to `[0, W.weight d.edge]`). -/
private noncomputable def dartPt (d : W.graph.Dart) (r : ℝ) : MetricGraph W :=
  edgePoint d (Set.projIcc 0 1 zero_le_one (r / W.weight d.edge))

omit [Finite V] in
private lemma dartPt_eq_edgePoint (d : W.graph.Dart) {r : ℝ}
    (h0 : 0 ≤ r / W.weight d.edge) (h1 : r / W.weight d.edge ≤ 1) :
    dartPt W d r = edgePoint d ⟨r / W.weight d.edge, h0, h1⟩ := by
  simp only [dartPt, Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

omit [Finite V] in
private lemma dartPt_zero (d : W.graph.Dart) : dartPt W d 0 = vertex d.fst := by
  rw [dartPt_eq_edgePoint W d (by simp) (by simp)]
  exact (congrArg (edgePoint d) (by ext; simp)).trans (edgePoint_zero d)

omit [Finite V] in
private lemma edgePoint_eq_dartPt (d : W.graph.Dart) (t : unitInterval) :
    edgePoint d t = dartPt W d ((t : ℝ) * W.weight d.edge) := by
  have hm : (t : ℝ) * W.weight d.edge / W.weight d.edge = t :=
    mul_div_cancel_right₀ _ (W.dart_weight_pos d).ne'
  rw [dartPt, Set.projIcc_of_mem zero_le_one (by rw [hm]; exact t.property)]
  exact congrArg (edgePoint d) (Subtype.ext hm.symm)

private lemma dist_vertex_dartPt {v : V} {d : W.graph.Dart} (hfst : d.fst = v) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ W.weight d.edge / 2) :
    dist (vertex v : MetricGraph W) (dartPt W d r) = r := by
  have hw := W.dart_weight_pos d
  have h1 : r / W.weight d.edge ≤ 1 := (div_le_one hw).mpr (by linarith)
  rw [dartPt_eq_edgePoint W d (div_nonneg hr0 hw.le) h1, dist_vertex_edgePoint, hfst,
    vertexDist_self W.weight_nonneg, zero_add]
  have hdiv : r / W.weight d.edge * W.weight d.edge = r := div_mul_cancel₀ _ hw.ne'
  change min (r / W.weight d.edge * W.weight d.edge)
    (W.graph.vertexDist W.weight v d.snd + (1 - r / W.weight d.edge) * W.weight d.edge) = r
  rw [hdiv, sub_mul, one_mul, hdiv]
  exact min_eq_left (by linarith [vertexDist_nonneg W.weight_nonneg (G := W.graph) v d.snd])

private lemma dist_dartPt_same (d : W.graph.Dart) {r₁ r₂ : ℝ}
    (h10 : 0 ≤ r₁) (h1 : r₁ ≤ W.weight d.edge / 2)
    (h20 : 0 ≤ r₂) (h2 : r₂ ≤ W.weight d.edge / 2) :
    dist (dartPt W d r₁) (dartPt W d r₂) = |r₁ - r₂| := by
  have hw := W.dart_weight_pos d
  rw [dartPt_eq_edgePoint W d (div_nonneg h10 hw.le) ((div_le_one hw).mpr (by linarith)),
    dartPt_eq_edgePoint W d (div_nonneg h20 hw.le) ((div_le_one hw).mpr (by linarith)),
    dist_edgePoint_edgePoint_of_abs_sub_le_half d (by
      rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw, abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩),
    ← sub_div, abs_div, abs_of_pos hw, div_mul_cancel₀ _ hw.ne']

private lemma dist_dartPt_ne {d₁ d₂ : W.graph.Dart} (hfst : d₁.fst = d₂.fst)
    (hne : d₁.edge ≠ d₂.edge) {r₁ r₂ : ℝ}
    (h10 : 0 ≤ r₁) (h1 : r₁ ≤ W.weight d₁.edge / 2)
    (h20 : 0 ≤ r₂) (h2 : r₂ ≤ W.weight d₂.edge / 2) :
    dist (dartPt W d₁ r₁) (dartPt W d₂ r₂) = r₁ + r₂ := by
  have hw1 := W.dart_weight_pos d₁
  have hw2 := W.dart_weight_pos d₂
  rw [dartPt_eq_edgePoint W d₁ (div_nonneg h10 hw1.le) ((div_le_one hw1).mpr (by linarith)),
    dartPt_eq_edgePoint W d₂ (div_nonneg h20 hw2.le) ((div_le_one hw2).mpr (by linarith)),
    dist_edgePoint_edgePoint_of_fst_eq hne hfst
      ((div_le_iff₀ hw1).mpr (by linarith)) ((div_le_iff₀ hw2).mpr (by linarith)),
    div_mul_cancel₀ _ hw1.ne', div_mul_cancel₀ _ hw2.ne']

/-- Single-dart local invariance: on any subsegment `[a, b] ⊆ [0, 1]` of a cycle-core dart `d`
of length at most `min(wmin, vmin) / 16`, a two-agent strategyproof mechanism unanimous on
`cycleCore W` keeps outcomes inside `edgePoint d '' [a, b]`. -/
private lemma single_dart_invariance
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {wmin vmin : ℝ} (hwmin_pos : 0 < wmin) (hvmin_pos : 0 < vmin)
    (hwmin : ∀ d' : W.graph.Dart, wmin ≤ W.weight d'.edge)
    (hvmin : ∀ u w : V, u ≠ w → vmin ≤ dist (vertex u : MetricGraph W) (vertex w))
    {a b : unitInterval} (hab : (a : ℝ) ≤ b)
    (hlen : ((b : ℝ) - a) * W.weight d.edge ≤ min (wmin / 16) (vmin / 16))
    {u v : unitInterval} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    f ![edgePoint d u, edgePoint d v] ∈
      (fun t : Set.Icc (a : ℝ) (b : ℝ) =>
        edgePoint d ⟨t.val, a.property.1.trans t.property.1, t.property.2.trans b.property.2⟩) ''
        Set.univ := by
  have hu1 : (a : ℝ) ≤ u := hu.1
  have hu2 : (u : ℝ) ≤ b := hu.2
  have hv1 : (a : ℝ) ≤ v := hv.1
  have hv2 : (v : ℝ) ≤ b := hv.2
  have hw := W.dart_weight_pos d
  have hlen_w : ((b : ℝ) - a) * W.weight d.edge ≤ wmin / 16 := hlen.trans (min_le_left _ _)
  have hlen_v : ((b : ℝ) - a) * W.weight d.edge ≤ vmin / 16 := hlen.trans (min_le_right _ _)
  have hba_half : (b : ℝ) - a ≤ 1 / 2 := by have := hwmin d; nlinarith
  have huv_half : |(u : ℝ) - v| ≤ 1 / 2 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hduv : dist (edgePoint d u) (edgePoint d v) = |(u : ℝ) - v| * W.weight d.edge :=
    dist_edgePoint_edgePoint_of_abs_sub_le_half d huv_half
  have hduv_le : dist (edgePoint d u) (edgePoint d v) ≤ ((b : ℝ) - a) * W.weight d.edge := by
    rw [hduv]
    refine mul_le_mul_of_nonneg_right ?_ hw.le
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  set y := f ![edgePoint d u, edgePoint d v]
  have hdy_u : dist (edgePoint d u) y ≤ |(u : ℝ) - v| * W.weight d.edge := by
    have h := sp_left W hf_sp (edgePoint d u) (edgePoint d v) (edgePoint d v)
    rwa [pair_unam W hf_unam ⟨d, v, hcore, rfl⟩, hduv] at h
  have hdy_v : dist (edgePoint d v) y ≤ |(u : ℝ) - v| * W.weight d.edge := by
    have h := sp_right W hf_sp (edgePoint d u) (edgePoint d v) (edgePoint d u)
    rwa [pair_unam W hf_unam ⟨d, u, hcore, rfl⟩,
      _root_.dist_comm (edgePoint d v) (edgePoint d u), hduv] at h
  have hdy_u' : dist (edgePoint d u) y ≤ ((b : ℝ) - a) * W.weight d.edge :=
    hdy_u.trans (hduv ▸ hduv_le)
  have hdy_v' : dist (edgePoint d v) y ≤ ((b : ℝ) - a) * W.weight d.edge :=
    hdy_v.trans (hduv ▸ hduv_le)
  have hy_on_d : ∃ s : unitInterval, y = edgePoint d s := by
    revert hdy_u hdy_v hdy_u' hdy_v'
    induction y using MetricGraph.ind with
    | vertex w =>
      intro _ _ hdu _
      have hvw : w = d.fst ∨ w = d.snd := by
        by_contra hne
        push Not at hne
        rw [_root_.dist_comm, dist_vertex_edgePoint] at hdu
        have h1 := hvmin w d.fst hne.1; rw [dist_vertex] at h1
        have h2 := hvmin w d.snd hne.2; rw [dist_vertex] at h2
        rcases min_choice (W.graph.vertexDist W.weight w d.fst + (u : ℝ) * W.weight d.edge)
          (W.graph.vertexDist W.weight w d.snd + (1 - (u : ℝ)) * W.weight d.edge) with hm | hm
        · rw [hm] at hdu; linarith [mul_nonneg u.property.1 hw.le]
        · rw [hm] at hdu; linarith [mul_nonneg (sub_nonneg.mpr u.property.2) hw.le]
      rcases hvw with rfl | rfl
      · exact ⟨0, (edgePoint_zero d).symm⟩
      · exact ⟨1, (edgePoint_one d).symm⟩
    | edgePoint d' t' ht'0 ht'1 =>
      intro hdu hdv hdu' hdv'
      by_cases hde : d'.edge = d.edge
      · rcases (dart_edge_eq_iff d' d).mp hde with rfl | rfl
        · exact ⟨t', rfl⟩
        · exact ⟨unitInterval.symm t', by
            rw [← edgePoint_symm d (unitInterval.symm t'), unitInterval.symm_symm]⟩
      · exfalso
        have hw' := W.dart_weight_pos d'
        have hmatch {x x' : V} {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
            (h : p + W.graph.vertexDist W.weight x x' + q ≤ ((b : ℝ) - a) * W.weight d.edge) :
            x = x' ∧ p + q ≤ ((b : ℝ) - a) * W.weight d.edge := by
          have hxx : x = x' := by
            by_contra hne; have hv_m := hvmin x x' hne; rw [dist_vertex] at hv_m; linarith
          subst hxx; rw [vertexDist_self W.weight_nonneg, add_zero] at h; exact ⟨rfl, h⟩
        have kill (d₀ d'' : W.graph.Dart) (t'' : unitInterval)
            (he0 : d₀.edge = d.edge) (he'' : d''.edge = d'.edge)
            (hu₀ hv₀ : unitInterval)
            (hpt_u : edgePoint d₀ hu₀ = edgePoint d u)
            (hpt_v : edgePoint d₀ hv₀ = edgePoint d v)
            (hpt'' : edgePoint d'' t'' = edgePoint d' t')
            (hdiff : |(hu₀ : ℝ) - hv₀| = |(u : ℝ) - v|)
            (hfst : d₀.fst = d''.fst) (ht''0 : 0 < (t'' : ℝ))
            (hsum : (hu₀ : ℝ) * W.weight d₀.edge + (t'' : ℝ) * W.weight d''.edge ≤
              ((b : ℝ) - a) * W.weight d.edge) : False := by
          have hw0 := W.dart_weight_pos d₀
          have hw'' := W.dart_weight_pos d''
          have hne'' : d₀.edge ≠ d''.edge := by rw [he0, he'']; exact Ne.symm hde
          have hwu_le : (hu₀ : ℝ) * W.weight d₀.edge ≤ wmin / 16 := by
            linarith [mul_nonneg ht''0.le hw''.le]
          have hwt_le : (t'' : ℝ) * W.weight d''.edge ≤ wmin / 16 := by
            linarith [mul_nonneg hu₀.property.1 hw0.le]
          have hv_sub : |(hu₀ : ℝ) - hv₀| * W.weight d₀.edge ≤ wmin / 16 := by
            rw [hdiff, he0]
            have : |(u : ℝ) - v| ≤ (b : ℝ) - a := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
            nlinarith
          have hwv_le : (hv₀ : ℝ) * W.weight d₀.edge ≤ wmin / 8 := by
            have := (le_abs_self ((hv₀ : ℝ) - hu₀)).trans_eq (abs_sub_comm _ _)
            nlinarith [mul_le_mul_of_nonneg_right this hw0.le]
          have hdu_eq : dist (edgePoint d₀ hu₀) (edgePoint d'' t'') =
              (hu₀ : ℝ) * W.weight d₀.edge + (t'' : ℝ) * W.weight d''.edge :=
            dist_edgePoint_edgePoint_of_fst_eq hne'' hfst
              (show (hu₀ : ℝ) ≤ 1 / 2 by have := hwmin d₀; nlinarith)
              (show (t'' : ℝ) ≤ 1 / 2 by have := hwmin d''; nlinarith)
          have hdv_eq : dist (edgePoint d₀ hv₀) (edgePoint d'' t'') =
              (hv₀ : ℝ) * W.weight d₀.edge + (t'' : ℝ) * W.weight d''.edge :=
            dist_edgePoint_edgePoint_of_fst_eq hne'' hfst
              (show (hv₀ : ℝ) ≤ 1 / 2 by have := hwmin d₀; nlinarith)
              (show (t'' : ℝ) ≤ 1 / 2 by have := hwmin d''; nlinarith)
          rw [← hpt_u, ← hpt'', hdu_eq, ← hdiff, ← he0] at hdu
          rw [← hpt_v, ← hpt'', hdv_eq, ← hdiff, ← he0] at hdv
          have hpos : 0 < (t'' : ℝ) * W.weight d''.edge := mul_pos ht''0 hw''
          rcases le_total (hu₀ : ℝ) hv₀ with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdv; nlinarith [hu₀.property.1]
          · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdu; nlinarith [hv₀.property.1]
        rw [dist_edgePoint_edgePoint_of_edge_ne (Ne.symm hde), min_le_iff, min_le_iff,
          min_le_iff] at hdu'
        have hdiff_symm : |((unitInterval.symm u : unitInterval) : ℝ) - unitInterval.symm v| =
            |(u : ℝ) - v| := by
          simp only [unitInterval.coe_symm_eq]
          rw [show 1 - (u : ℝ) - (1 - v) = -((u : ℝ) - v) by ring, abs_neg]
        rcases hdu' with (h | h) | (h | h)
        · obtain ⟨hfst, hsum⟩ :=
            hmatch (mul_nonneg u.property.1 hw.le) (mul_nonneg ht'0.le hw'.le) h
          exact kill d d' t' rfl rfl u v rfl rfl rfl rfl hfst ht'0 hsum
        · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg u.property.1 hw.le)
            (mul_nonneg (sub_nonneg.mpr ht'1.le) hw'.le) h
          exact kill d d'.symm (unitInterval.symm t') rfl (Dart.edge_symm d') u v rfl rfl
            (edgePoint_symm d' t') rfl hfst (sub_pos.mpr ht'1)
            (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
        · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg (sub_nonneg.mpr u.property.2) hw.le)
            (mul_nonneg ht'0.le hw'.le) h
          exact kill d.symm d' t' (Dart.edge_symm d) rfl (unitInterval.symm u) (unitInterval.symm v)
            (edgePoint_symm d u) (edgePoint_symm d v) rfl hdiff_symm hfst ht'0
            (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
        · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg (sub_nonneg.mpr u.property.2) hw.le)
            (mul_nonneg (sub_nonneg.mpr ht'1.le) hw'.le) h
          exact kill d.symm d'.symm (unitInterval.symm t') (Dart.edge_symm d) (Dart.edge_symm d')
            (unitInterval.symm u) (unitInterval.symm v) (edgePoint_symm d u) (edgePoint_symm d v)
            (edgePoint_symm d' t') hdiff_symm hfst (sub_pos.mpr ht'1)
            (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
  obtain ⟨s, hy_eq⟩ := hy_on_d
  rw [hy_eq] at hdy_u hdy_v hdy_u' hdy_v' ⊢
  have hs_le_half : |(u : ℝ) - s| ≤ 1 / 2 ∧ |(v : ℝ) - s| ≤ 1 / 2 := by
    have h1 (z : unitInterval)
        (hz : dist (edgePoint d z) (edgePoint d s) ≤ ((b : ℝ) - a) * W.weight d.edge) :
        |(z : ℝ) - s| ≤ 1 / 2 := by
      rw [dist_edgePoint_edgePoint_same, vertexDist_self W.weight_nonneg,
        vertexDist_self W.weight_nonneg, min_le_iff, min_le_iff, min_le_iff, min_le_iff] at hz
      have hne := hvmin d.fst d.snd d.adj.ne; rw [dist_vertex] at hne
      have hne' := hvmin d.snd d.fst d.adj.ne.symm; rw [dist_vertex] at hne'
      have hwm := hwmin d
      rcases hz with h | ((h | h) | (h | h))
      · nlinarith
      · rw [add_zero] at h
        have : (z : ℝ) + s ≤ 1 / 16 := by nlinarith
        exact abs_sub_le_iff.mpr ⟨by linarith [z.property.1, s.property.1],
          by linarith [z.property.1, s.property.1]⟩
      · exfalso
        linarith [mul_nonneg z.property.1 hw.le, mul_nonneg (sub_nonneg.mpr s.property.2) hw.le]
      · exfalso
        linarith [mul_nonneg (sub_nonneg.mpr z.property.2) hw.le, mul_nonneg s.property.1 hw.le]
      · rw [add_zero] at h
        have : (1 - (z : ℝ)) + (1 - (s : ℝ)) ≤ 1 / 16 := by nlinarith
        exact abs_sub_le_iff.mpr ⟨by linarith [z.property.2, s.property.2],
          by linarith [z.property.2, s.property.2]⟩
    exact ⟨h1 u hdy_u', h1 v hdy_v'⟩
  rw [dist_edgePoint_edgePoint_of_abs_sub_le_half d hs_le_half.1] at hdy_u
  rw [dist_edgePoint_edgePoint_of_abs_sub_le_half d hs_le_half.2] at hdy_v
  have h1 : |(u : ℝ) - s| ≤ |(u : ℝ) - v| := (mul_le_mul_iff_left₀ hw).mp hdy_u
  have h2 : |(v : ℝ) - s| ≤ |(u : ℝ) - v| := (mul_le_mul_iff_left₀ hw).mp hdy_v
  have hs_mem : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := by
    rw [abs_le] at h1 h2
    rcases le_total (u : ℝ) v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1 h2
      exact ⟨by linarith, by linarith⟩
  exact ⟨⟨s, hs_mem⟩, Set.mem_univ _, rfl⟩

/-- Local Moulin characterization on any short subsegment `[a, b] ⊆ [0, 1]` of a cycle-core dart. -/
private lemma single_dart_moulin
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {wmin vmin : ℝ} (hwmin_pos : 0 < wmin) (hvmin_pos : 0 < vmin)
    (hwmin : ∀ d' : W.graph.Dart, wmin ≤ W.weight d'.edge)
    (hvmin : ∀ u w : V, u ≠ w → vmin ≤ dist (vertex u : MetricGraph W) (vertex w))
    {a b : unitInterval} (hab : (a : ℝ) ≤ b)
    (hlen : ((b : ℝ) - a) * W.weight d.edge ≤ min (wmin / 16) (vmin / 16)) :
    ∃ α : ℝ, α ∈ Set.Icc (a : ℝ) (b : ℝ) ∧
      ∀ u v : unitInterval, u ∈ Set.Icc a b → v ∈ Set.Icc a b → (u : ℝ) ≤ v →
        f ![edgePoint d u, edgePoint d v] =
          edgePoint d ⟨min (max α u) v,
            le_min (le_max_of_le_right u.property.1) v.property.1,
            (min_le_right _ _).trans v.property.2⟩ := by
  -- Using `φ : Set.Icc (a * w) (b * w) → MetricGraph W`, an isometry onto the segment.
  have hw := W.dart_weight_pos d
  let L : ℝ := ((b : ℝ) - a) * W.weight d.edge
  have hL_nn : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hab) hw.le
  let φ : Set.Icc (0 : ℝ) L → MetricGraph W := fun t =>
    edgePoint d ⟨(a : ℝ) + (t : ℝ) / W.weight d.edge,
      a.property.1.trans (by linarith [div_nonneg t.property.1 hw.le]),
      by
        have ht : (t : ℝ) / W.weight d.edge ≤ (b : ℝ) - a :=
          (div_le_iff₀ hw).mpr t.property.2
        linarith [b.property.2]⟩
  have hφ_iso : Isometry φ := isometry_iff_dist_eq.mpr fun t₁ t₂ => by
    have hdiff : ((a : ℝ) + (t₁ : ℝ) / W.weight d.edge) - ((a : ℝ) + (t₂ : ℝ) / W.weight d.edge) =
        ((t₁ : ℝ) - t₂) / W.weight d.edge := by ring
    have hhalf : |((a : ℝ) + (t₁ : ℝ) / W.weight d.edge) - ((a : ℝ) + (t₂ : ℝ) / W.weight d.edge)| ≤
        1 / 2 := by
      rw [hdiff, abs_div, abs_of_pos hw, div_le_iff₀ hw]
      have h1 : |(t₁ : ℝ) - t₂| ≤ L := abs_sub_le_iff.mpr
        ⟨by linarith [t₁.property.2, t₂.property.1], by linarith [t₁.property.1, t₂.property.2]⟩
      have h2 : L ≤ wmin / 16 := hlen.trans (min_le_left _ _)
      linarith [hwmin d]
    change dist (edgePoint d _) (edgePoint d _) = dist t₁ t₂
    rw [dist_edgePoint_edgePoint_of_abs_sub_le_half d hhalf, hdiff, abs_div, abs_of_pos hw,
      div_mul_cancel₀ _ hw.ne', Subtype.dist_eq, Real.dist_eq]
  have hrange : ∀ x : Fin 2 → MetricGraph W, (∀ i, x i ∈ Set.range φ) → f x ∈ Set.range φ := by
    intro x hx
    obtain ⟨t0, h0⟩ := hx 0
    obtain ⟨t1, h1⟩ := hx 1
    let u0 : unitInterval := ⟨(a : ℝ) + (t0 : ℝ) / W.weight d.edge,
      a.property.1.trans (by linarith [div_nonneg t0.property.1 hw.le]),
      by have := (div_le_iff₀ hw).mpr t0.property.2; linarith [b.property.2]⟩
    let u1 : unitInterval := ⟨(a : ℝ) + (t1 : ℝ) / W.weight d.edge,
      a.property.1.trans (by linarith [div_nonneg t1.property.1 hw.le]),
      by have := (div_le_iff₀ hw).mpr t1.property.2; linarith [b.property.2]⟩
    have hx_eq : x = ![edgePoint d u0, edgePoint d u1] := by
      ext i; fin_cases i
      · exact h0.symm
      · exact h1.symm
    have hu0 : u0 ∈ Set.Icc a b :=
      ⟨by change (a : ℝ) ≤ _; linarith [div_nonneg t0.property.1 hw.le],
       by change _ ≤ (b : ℝ); have := (div_le_iff₀ hw).mpr t0.property.2; linarith⟩
    have hu1 : u1 ∈ Set.Icc a b :=
      ⟨by change (a : ℝ) ≤ _; linarith [div_nonneg t1.property.1 hw.le],
       by change _ ≤ (b : ℝ); have := (div_le_iff₀ hw).mpr t1.property.2; linarith⟩
    obtain ⟨s, _, hs⟩ :=
      single_dart_invariance W hf_sp hf_unam hcore hwmin_pos hvmin_pos hwmin hvmin hab hlen hu0 hu1
    refine ⟨⟨((s : ℝ) - a) * W.weight d.edge,
      mul_nonneg (sub_nonneg.mpr s.property.1) hw.le,
      mul_le_mul_of_nonneg_right (sub_le_sub_right s.property.2 a) hw.le⟩, ?_⟩
    rw [hx_eq, ← hs]
    dsimp only [φ]
    congr 1
    ext
    simp [mul_div_cancel_right₀ _ hw.ne']
  have honto : ∀ y ∈ Set.range φ,
      ∃ x : Fin 2 → MetricGraph W, (∀ i, x i ∈ Set.range φ) ∧ f x = y := by
    rintro y ⟨t, rfl⟩
    exact ⟨fun _ => φ t, fun _ => ⟨t, rfl⟩, hf_unam (φ t) ⟨d, _, hcore, rfl⟩⟩
  obtain ⟨E, hE⟩ := moulinScheme_of_isometry hL_nn φ hφ_iso hf_sp hrange honto
  refine ⟨(a : ℝ) + E.alpha {0} / W.weight d.edge,
    ⟨by linarith [div_nonneg (E.mem_Icc {0}).1 hw.le],
     by have := (div_le_iff₀ hw).mpr (E.mem_Icc {0}).2; linarith⟩,
    fun u v hu hv huv => ?_⟩
  let tu : Set.Icc (0 : ℝ) L := ⟨((u : ℝ) - a) * W.weight d.edge,
    mul_nonneg (sub_nonneg.mpr hu.1) hw.le,
    mul_le_mul_of_nonneg_right (sub_le_sub_right (show (u : ℝ) ≤ b from hu.2) (a : ℝ)) hw.le⟩
  let tv : Set.Icc (0 : ℝ) L := ⟨((v : ℝ) - a) * W.weight d.edge,
    mul_nonneg (sub_nonneg.mpr hv.1) hw.le,
    mul_le_mul_of_nonneg_right (sub_le_sub_right (show (v : ℝ) ≤ b from hv.2) (a : ℝ)) hw.le⟩
  have hphi_u : φ tu = edgePoint d u := by
    dsimp only [φ, tu]; congr 1; ext; simp [mul_div_cancel_right₀ _ hw.ne']
  have hphi_v : φ tv = edgePoint d v := by
    dsimp only [φ, tv]; congr 1; ext; simp [mul_div_cancel_right₀ _ hw.ne']
  have hcm : (fun i => φ (![tu, tv] i)) = ![edgePoint d u, edgePoint d v] := by
    ext i; fin_cases i <;> [exact hphi_u; exact hphi_v]
  have hm := moulinScheme_finTwo_eq E ![tu, tv]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  rw [max_eq_right
        (show (tu : ℝ) ≤ tv from mul_le_mul_of_nonneg_right (sub_le_sub_right huv a) hw.le),
    min_eq_right (le_max_right (E.alpha {1}) (tv : ℝ))] at hm
  rw [← hcm, hE ![tu, tv]]
  dsimp only [φ]
  congr 1
  ext
  change (a : ℝ) + (E.eval ![tu, tv] : ℝ) / W.weight d.edge = _
  rw [hm]
  dsimp only [tu, tv]
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hw.le),
    max_mul_of_nonneg _ _ (inv_nonneg.mpr hw.le), ← div_eq_mul_inv, ← div_eq_mul_inv,
    ← div_eq_mul_inv, mul_div_cancel_right₀ _ hw.ne', mul_div_cancel_right₀ _ hw.ne',
    add_min, add_max, add_sub_cancel, add_sub_cancel]

/-- **Dart propagation**: if `f ![vertex d.fst, dartPt d r₀] = vertex d.fst` for some positive
`r₀ ≤ min(wmin, vmin) / 16`, then agent `0` pulls backward along the entire dart `d` (with a
uniform step size `min(wmin, vmin) / 32`). -/
private lemma dartProp0_of_fst_fixed
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    {d : W.graph.Dart} (hcore : InCycleCore W d.edge)
    {wmin vmin : ℝ} (hwmin_pos : 0 < wmin) (hvmin_pos : 0 < vmin)
    (hwmin : ∀ d' : W.graph.Dart, wmin ≤ W.weight d'.edge)
    (hvmin : ∀ u w : V, u ≠ w → vmin ≤ dist (vertex u : MetricGraph W) (vertex w))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ min (wmin / 16) (vmin / 16))
    (hfix : f ![vertex d.fst, dartPt W d r₀] = vertex d.fst) :
    ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ →
      ((t₂ : ℝ) - t₁) * W.weight d.edge ≤ min (wmin / 32) (vmin / 32) →
      f ![edgePoint d t₁, edgePoint d t₂] = edgePoint d t₁ := by
  have hw := W.dart_weight_pos d
  let η : ℝ := min (wmin / 16) (vmin / 16)
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * W.weight d.edge / η)
  have hN_ge : 2 ≤ N := by
    have h1 : 2 < 2 * W.weight d.edge / η := by
      rw [lt_div_iff₀ hη_pos]
      have h2 : η ≤ wmin / 16 := min_le_left _ _
      linarith [hwmin d]
    have : (2 : ℝ) < N := h1.trans hN
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_le : 2 * (W.weight d.edge / N) ≤ η := by
    have h1 : 2 * W.weight d.edge < N * η := (div_lt_iff₀ hη_pos).mp hN
    rw [mul_div_assoc', div_le_iff₀ hN_pos]
    linarith
  let grid (k : ℕ) (hk : k ≤ N) : unitInterval :=
    ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg k) hN_pos.le,
      (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hseg : ∀ k : ℕ, (hk : k + 2 ≤ N) →
      (∀ u v : unitInterval, u ∈ Set.Icc (grid k (by omega)) (grid (k + 1) (by omega)) →
        v ∈ Set.Icc (grid k (by omega)) (grid (k + 1) (by omega)) → (u : ℝ) ≤ v →
        f ![edgePoint d u, edgePoint d v] = edgePoint d u) →
      ∀ u v : unitInterval, u ∈ Set.Icc (grid k (by omega)) (grid (k + 2) hk) →
        v ∈ Set.Icc (grid k (by omega)) (grid (k + 2) hk) → (u : ℝ) ≤ v →
        f ![edgePoint d u, edgePoint d v] = edgePoint d u := by
    intro k hk hprev
    have hlen : ((grid (k + 2) hk : ℝ) - grid k (by omega)) * W.weight d.edge ≤ η := by
      dsimp only [grid]
      rw [← sub_div, show ((k + 2 : ℕ) : ℝ) - (k : ℝ) = 2 by push_cast; ring, mul_comm,
        mul_div_assoc', mul_comm (W.weight d.edge) 2]
      simpa only [mul_div_assoc'] using hstep_le
    obtain ⟨α, hα, hm⟩ := single_dart_moulin W hf_sp hf_unam hcore hwmin_pos hvmin_pos hwmin hvmin
      (show (grid k (by omega) : ℝ) ≤ grid (k + 2) hk from
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 2)) hN_pos.le) hlen
    have hstep_val := hm (grid k (by omega)) (grid (k + 1) (by omega))
      ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 2)) hN_pos.le⟩
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hN_pos.le,
       div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ k + 2)) hN_pos.le⟩
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hN_pos.le)
    have hprev_val := hprev (grid k (by omega)) (grid (k + 1) (by omega))
      ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hN_pos.le⟩
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hN_pos.le, le_rfl⟩
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hN_pos.le)
    have hmin_eq : min (max α (grid k (by omega) : ℝ)) (grid (k + 1) (by omega) : ℝ) =
        (grid k (by omega) : ℝ) :=
      congrArg Subtype.val (edgePoint_injective d (hstep_val.symm.trans hprev_val))
    have hlt_k : (grid k (by omega) : ℝ) < grid (k + 1) (by omega) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hN_pos
    have hα_eq : α = (grid k (by omega) : ℝ) := by
      have hmax : max α (grid k (by omega) : ℝ) = α := max_eq_left hα.1
      rw [hmax] at hmin_eq
      rcases le_or_gt α (grid (k + 1) (by omega) : ℝ) with hle | hgt
      · rwa [min_eq_left hle] at hmin_eq
      · rw [min_eq_right hgt.le] at hmin_eq; linarith
    intro u v hu hv huv
    rw [hm u v hu hv huv]
    congr 1; ext
    change min (max α (u : ℝ)) (v : ℝ) = u
    rw [hα_eq, max_eq_right (show (grid k (by omega) : ℝ) ≤ u from hu.1), min_eq_left huv]
  -- Base on `[0, 1/N]` using `hfix` and `single_dart_moulin` on `[0, max(r₀/w, 1/N)]`.
  have hbase : ∀ u v : unitInterval, u ∈ Set.Icc (grid 0 (by omega)) (grid 1 (by omega)) →
      v ∈ Set.Icc (grid 0 (by omega)) (grid 1 (by omega)) → (u : ℝ) ≤ v →
      f ![edgePoint d u, edgePoint d v] = edgePoint d u := by
    let b0 : unitInterval := ⟨max (r₀ / W.weight d.edge) (1 / N),
      le_max_of_le_left (div_nonneg hr₀_pos.le hw.le),
      max_le ((div_le_one hw).mpr (by linarith [hr₀_le.trans (min_le_left _ _), hwmin d]))
        ((div_le_one hN_pos).mpr (by exact_mod_cast (by omega : 1 ≤ N)))⟩
    have hlen0 : ((b0 : ℝ) - (0 : unitInterval)) * W.weight d.edge ≤ η := by
      change (max (r₀ / W.weight d.edge) (1 / N) - 0) * W.weight d.edge ≤ η
      rw [sub_zero, max_mul_of_nonneg _ _ hw.le, div_mul_cancel₀ _ hw.ne', one_div_mul_eq_div]
      exact max_le hr₀_le (by linarith)
    obtain ⟨α, hα, hm⟩ :=
      single_dart_moulin W hf_sp hf_unam hcore hwmin_pos hvmin_pos hwmin hvmin b0.property.1 hlen0
    let ur₀ : unitInterval := ⟨r₀ / W.weight d.edge, div_nonneg hr₀_pos.le hw.le,
      (div_le_one hw).mpr (by linarith [hr₀_le.trans (min_le_left _ _), hwmin d])⟩
    have hval := hm 0 ur₀ ⟨le_rfl, b0.property.1⟩ ⟨ur₀.property.1, le_max_left _ _⟩ ur₀.property.1
    have hfix' : f ![edgePoint d 0, edgePoint d ur₀] = edgePoint d 0 := by
      rw [edgePoint_zero, ← dartPt_eq_edgePoint W d ur₀.property.1 ur₀.property.2]; exact hfix
    have hmin0 : min (max α 0) (r₀ / W.weight d.edge) = 0 :=
      congrArg Subtype.val (edgePoint_injective d (hval.symm.trans hfix'))
    have hα0 : α = 0 := by
      have hα_nn : (0 : ℝ) ≤ α := hα.1
      rw [max_eq_left hα_nn] at hmin0
      rcases le_or_gt α (r₀ / W.weight d.edge) with hle | hgt
      · rwa [min_eq_left hle] at hmin0
      · rw [min_eq_right hgt.le] at hmin0; linarith [div_pos hr₀_pos hw]
    have hgrid1_le : grid 1 (by omega) ≤ b0 := by
      change ((1 : ℕ) : ℝ) / N ≤ max (r₀ / W.weight d.edge) (1 / N)
      rw [Nat.cast_one]
      exact le_max_right _ _
    intro u v hu hv huv
    have hu' : u ∈ Set.Icc (0 : unitInterval) b0 := ⟨u.property.1, hu.2.trans hgrid1_le⟩
    have hv' : v ∈ Set.Icc (0 : unitInterval) b0 := ⟨v.property.1, hv.2.trans hgrid1_le⟩
    rw [hm u v hu' hv' huv]
    congr 1; ext
    change min (max α (u : ℝ)) (v : ℝ) = u
    rw [hα0, max_eq_right u.property.1, min_eq_left huv]
  -- Induction on `k ≤ N - 2` giving the rule on every double block `[k/N, (k+2)/N]`.
  have hblocks : ∀ k : ℕ, (hk : k + 2 ≤ N) →
      ∀ u v : unitInterval, u ∈ Set.Icc (grid k (by omega)) (grid (k + 2) hk) →
        v ∈ Set.Icc (grid k (by omega)) (grid (k + 2) hk) → (u : ℝ) ≤ v →
        f ![edgePoint d u, edgePoint d v] = edgePoint d u := by
    intro k
    induction k with
    | zero => intro hk; exact hseg 0 hk hbase
    | succ k ih =>
      intro hk
      have hgk : (grid k (by omega) : ℝ) ≤ grid (k + 1) (by omega) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hN_pos.le
      refine hseg (k + 1) hk fun u v hu hv huv =>
        ih (by omega) u v ⟨hgk.trans hu.1, hu.2⟩ ⟨hgk.trans hv.1, hv.2⟩ huv
  -- Any `t₁ ≤ t₂` with `(t₂ - t₁) * w ≤ η` gives `f ![edgePoint d t₁, edgePoint d t₂] = ...`.
  have hsmall : ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ → (t₂ : ℝ) - t₁ ≤ 1 / N →
      f ![edgePoint d t₁, edgePoint d t₂] = edgePoint d t₁ := by
    intro t₁ t₂ ht12 hgap
    let k : ℕ := min (N - 2) ⌊(t₁ : ℝ) * N⌋₊
    have hk2 : k + 2 ≤ N := by dsimp only [k]; omega
    have hfl_le : (⌊(t₁ : ℝ) * N⌋₊ : ℝ) ≤ (t₁ : ℝ) * N :=
      Nat.floor_le (mul_nonneg t₁.property.1 hN_pos.le)
    have hlt_fl : (t₁ : ℝ) * N < (⌊(t₁ : ℝ) * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_le_t1 : (grid k (by omega) : ℝ) ≤ t₁ := by
      dsimp only [grid]
      rw [div_le_iff₀ hN_pos]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans hfl_le
    have ht2_le_k2 : (t₂ : ℝ) ≤ grid (k + 2) hk2 := by
      dsimp only [grid]
      rw [le_div_iff₀ hN_pos]
      by_cases hmin : ⌊(t₁ : ℝ) * N⌋₊ ≤ N - 2
      · have hk_eq : k = ⌊(t₁ : ℝ) * N⌋₊ := min_eq_right hmin
        rw [hk_eq]
        have hgapN : ((t₂ : ℝ) - t₁) * N ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hgap hN_pos.le
          rwa [one_div_mul_cancel hN_pos.ne'] at this
        push_cast; linarith
      · have hk_eq : k = N - 2 := min_eq_left (by omega)
        have hsum : k + 2 = N := by omega
        rw [hsum]
        have : (t₂ : ℝ) * N ≤ 1 * N := mul_le_mul_of_nonneg_right t₂.property.2 hN_pos.le
        linarith
    exact hblocks k hk2 t₁ t₂ ⟨hk_le_t1, ht12.trans ht2_le_k2⟩ ⟨hk_le_t1.trans ht12, ht2_le_k2⟩ ht12
  intro t₁ t₂ ht12 hlen'
  have hlen_η : ((t₂ : ℝ) - t₁) * W.weight d.edge ≤ η := hlen'.trans (by
    dsimp only [η]
    exact min_le_min (by linarith) (by linarith))
  rcases eq_or_lt_of_le ht12 with heq | hlt
  · rw [Subtype.ext heq]
    exact pair_unam W hf_unam ⟨d, t₂, hcore, rfl⟩
  · obtain ⟨α, hα, hm⟩ :=
      single_dart_moulin W hf_sp hf_unam hcore hwmin_pos hvmin_pos hwmin hvmin ht12 hlen_η
    let tmid : unitInterval := ⟨min (t₂ : ℝ) ((t₁ : ℝ) + 1 / N),
      le_min t₂.property.1 (by linarith [t₁.property.1, div_nonneg zero_le_one hN_pos.le]),
      (min_le_left _ _).trans t₂.property.2⟩
    have ht1_lt_mid : (t₁ : ℝ) < tmid := lt_min hlt (by linarith [div_pos zero_lt_one hN_pos])
    have hmid_le_t2 : (tmid : ℝ) ≤ t₂ := min_le_left _ _
    have hmid_gap : (tmid : ℝ) - t₁ ≤ 1 / N := by
      have : (tmid : ℝ) ≤ (t₁ : ℝ) + 1 / N := min_le_right _ _
      linarith
    have hval := hm t₁ tmid ⟨le_rfl, ht12⟩ ⟨ht1_lt_mid.le, hmid_le_t2⟩ ht1_lt_mid.le
    have hsm := hsmall t₁ tmid ht1_lt_mid.le hmid_gap
    have hmin_eq : min (max α (t₁ : ℝ)) (tmid : ℝ) = (t₁ : ℝ) :=
      congrArg Subtype.val (edgePoint_injective d (hval.symm.trans hsm))
    have hα_eq : α = (t₁ : ℝ) := by
      rw [max_eq_left hα.1] at hmin_eq
      rcases le_or_gt α (tmid : ℝ) with hle | hgt
      · rwa [min_eq_left hle] at hmin_eq
      · rw [min_eq_right hgt.le] at hmin_eq; linarith
    rw [hm t₁ t₂ ⟨le_rfl, ht12⟩ ⟨ht12, le_rfl⟩ ht12]
    congr 1; ext
    change min (max α (t₁ : ℝ)) (t₂ : ℝ) = t₁
    rw [hα_eq, max_eq_right le_rfl, min_eq_left ht12]

/-- **Vertex propagation** (part 1): if `f ![dartPt d₁ r, vertex v] = dartPt d₁ r` for `0 ≤ r ≤ δ`
along a dart `d₁` out of `v`, then for any other core dart `d₂` out of `v` (`d₁.edge ≠ d₂.edge`),
`f ![vertex v, dartPt d₂ r₂] = vertex v` for all `0 ≤ r₂ ≤ δ / 2`. -/
private lemma vertex_propagation_fixed
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    {v : V} {d₁ d₂ : W.graph.Dart}
    (hd₁_fst : d₁.fst = v) (hd₂_fst : d₂.fst = v) (hd₁₂ : d₁.edge ≠ d₂.edge)
    (hcore₂ : InCycleCore W d₂.edge)
    {wmin vmin δ : ℝ}
    (hwmin : ∀ d' : W.graph.Dart, wmin ≤ W.weight d'.edge)
    (hvmin : ∀ u w : V, u ≠ w → vmin ≤ dist (vertex u : MetricGraph W) (vertex w))
    (hδ16 : 16 * δ ≤ wmin) (hδv : 16 * δ ≤ vmin)
    (hd₁_fix : ∀ r ∈ Set.Icc 0 δ, f ![dartPt W d₁ r, vertex v] = dartPt W d₁ r)
    {r₂ : ℝ} (hr₂_0 : 0 ≤ r₂) (hr₂_le : r₂ ≤ δ / 2) :
    f ![vertex v, dartPt W d₂ r₂] = vertex v := by
  have hhalf (d' : W.graph.Dart) (r : ℝ) (hr : r ≤ 4 * δ) : r ≤ W.weight d'.edge / 2 := by
    linarith [hδ16.trans (hwmin d')]
  have hv_core : (vertex v : MetricGraph W) ∈ cycleCore W :=
    (vertex_mem_cycleCore_iff v).mpr ⟨d₂, hd₂_fst, hcore₂⟩
  rcases eq_or_lt_of_le hr₂_0 with rfl | hr₂_pos
  · rw [dartPt_zero, hd₂_fst]
    exact pair_unam W hf_unam hv_core
  have hδ_pos : 0 < δ := by linarith
  have hb_core : dartPt W d₂ r₂ ∈ cycleCore W := by
    have h0 : 0 ≤ r₂ / W.weight d₂.edge := div_nonneg hr₂_0 (W.dart_weight_pos d₂).le
    have h1 : r₂ / W.weight d₂.edge ≤ 1 :=
      (div_le_one (W.dart_weight_pos d₂)).mpr
        (by linarith [hhalf d₂ r₂ (by linarith), W.dart_weight_pos d₂])
    exact ⟨d₂, ⟨r₂ / W.weight d₂.edge, h0, h1⟩, hcore₂, dartPt_eq_edgePoint W d₂ h0 h1⟩
  let b := dartPt W d₂ r₂
  set y := f ![vertex v, b]
  have hvb : dist (vertex v : MetricGraph W) b = r₂ :=
    dist_vertex_dartPt W hd₂_fst hr₂_0 (hhalf d₂ r₂ (by linarith))
  have hvy_le : dist (vertex v : MetricGraph W) y ≤ r₂ := by
    have h := sp_left W hf_sp (vertex v) b b
    rwa [pair_unam W hf_unam hb_core, hvb] at h
  rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := y)
      (fun u hu => by linarith [hvmin v u hu.symm]) with
    hy_v | ⟨d', t', hd'_fst, ht'0, _, hy_eq, hvy_eq⟩
  · exact hy_v
  exfalso
  let r_y := (t' : ℝ) * W.weight d'.edge
  have hry_pos : 0 < r_y := mul_pos ht'0 (W.dart_weight_pos d')
  have hry_le : r_y ≤ r₂ := hvy_eq.symm.le.trans hvy_le
  have hy_ray : y = dartPt W d' r_y := hy_eq.trans (edgePoint_eq_dartPt W d' t')
  by_cases hd'_d1 : d'.edge = d₁.edge
  · obtain rfl := dart_eq_of_edge_fst W hd'_d1 (hd'_fst.trans hd₁_fst.symm)
    have hby : dist b y = r₂ + r_y := by
      rw [hy_ray]
      exact dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
        hr₂_0 (hhalf d₂ r₂ (by linarith)) hry_pos.le (hhalf d' r_y (by linarith))
    have hsp := sp_right W hf_sp (vertex v) b (vertex v)
    rw [pair_unam W hf_unam hv_core, _root_.dist_comm b (vertex v), hvb] at hsp
    linarith
  · -- `d'.edge ≠ d₁.edge`: compare `a' = dartPt d₁ (11/10 * r_y)` and `a₃ = dartPt d₁ (4/5 * r_y)`.
    let a' := dartPt W d₁ (11 / 10 * r_y)
    set z' := f ![a', b]
    have ha'_fix : f ![a', vertex v] = a' := hd₁_fix (11 / 10 * r_y) ⟨by linarith, by linarith⟩
    have ha'y : dist a' y = 21 / 10 * r_y := by
      rw [hy_ray, dist_dartPt_ne W (hd₁_fst.trans hd'_fst.symm) (Ne.symm hd'_d1)
        (by linarith) (hhalf d₁ (11 / 10 * r_y) (by linarith)) hry_pos.le
        (hhalf d' r_y (by linarith))]
      ring
    have ha'z' : dist a' z' ≤ 21 / 10 * r_y := by
      have h := sp_left W hf_sp a' b (vertex v); rwa [ha'y] at h
    have hvz'_ge : 11 / 10 * r_y ≤ dist (vertex v : MetricGraph W) z' := by
      have h := sp_right W hf_sp a' (vertex v) b
      rw [ha'_fix, dist_vertex_dartPt W hd₁_fst (by linarith)
        (hhalf d₁ (11 / 10 * r_y) (by linarith))] at h
      exact h
    have hvd1_a' : dist (vertex v : MetricGraph W) a' = 11 / 10 * r_y :=
      dist_vertex_dartPt W hd₁_fst (by linarith) (hhalf d₁ (11 / 10 * r_y) (by linarith))
    have hvz'_le : dist (vertex v : MetricGraph W) z' ≤ 32 / 10 * r_y := by
      linarith [dist_triangle (vertex v : MetricGraph W) a' z']
    rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := z')
        (fun u hu => by linarith [hvmin v u hu.symm]) with
      hz'_v | ⟨d_z, t_z, hdz_fst, htz0, _, hz'_eq, hvz'_eq⟩
    · rw [hz'_v, _root_.dist_self] at hvz'_ge; linarith
    let r_z := (t_z : ℝ) * W.weight d_z.edge
    have hrz_ge : 11 / 10 * r_y ≤ r_z := by dsimp only [r_z]; linarith
    have hrz_le32 : r_z ≤ 32 / 10 * r_y := by dsimp only [r_z]; linarith
    have hz'_ray : z' = dartPt W d_z r_z := hz'_eq.trans (edgePoint_eq_dartPt W d_z t_z)
    have hdz_d1 : d_z.edge = d₁.edge := by
      by_contra hne
      have hd_az : dist a' z' = 11 / 10 * r_y + r_z := by
        rw [hz'_ray]
        exact dist_dartPt_ne W (hd₁_fst.trans hdz_fst.symm) (Ne.symm hne)
          (by linarith) (hhalf d₁ (11 / 10 * r_y) (by linarith)) (by linarith)
          (hhalf d_z r_z (by linarith))
      linarith
    have hd_eq : d_z = d₁ := dart_eq_of_edge_fst W hdz_d1 (hdz_fst.trans hd₁_fst.symm)
    rw [hd_eq] at hz'_ray
    have hbz'_le : dist b z' ≤ r₂ + 11 / 10 * r_y := by
      have h := sp_right W hf_sp a' b (vertex v)
      rw [ha'_fix, dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
        hr₂_0 (hhalf d₂ r₂ (by linarith)) (by linarith)
        (hhalf d₁ (11 / 10 * r_y) (by linarith))] at h
      exact h
    have hbz'_eq : dist b z' = r₂ + r_z := by
      rw [hz'_ray]
      exact dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
        hr₂_0 (hhalf d₂ r₂ (by linarith)) (by linarith) (hhalf d₁ r_z (by linarith))
    have hz'_eq_a' : f ![a', b] = a' := by
      change z' = a'
      rw [hz'_ray, show r_z = 11 / 10 * r_y by linarith]
    -- Now test `a₃ = dartPt d₁ (4/5 * r_y)`.
    let a₃ := dartPt W d₁ (4 / 5 * r_y)
    set z₃ := f ![a₃, b]
    have ha₃_fix : f ![a₃, vertex v] = a₃ := hd₁_fix (4 / 5 * r_y) ⟨by linarith, by linarith⟩
    have ha₃_a' : dist a₃ a' = 3 / 10 * r_y := by
      rw [dist_dartPt_same W d₁ (by linarith) (hhalf d₁ (4 / 5 * r_y) (by linarith))
        (by linarith) (hhalf d₁ (11 / 10 * r_y) (by linarith)), abs_of_nonpos (by linarith)]
      ring
    have ha₃z₃ : dist a₃ z₃ ≤ 3 / 10 * r_y := by
      have h := sp_left W hf_sp a₃ b a'
      rwa [hz'_eq_a', ha₃_a'] at h
    have hvd1_a₃ : dist (vertex v : MetricGraph W) a₃ = 4 / 5 * r_y :=
      dist_vertex_dartPt W hd₁_fst (by linarith) (hhalf d₁ (4 / 5 * r_y) (by linarith))
    have hvz₃_le : dist (vertex v : MetricGraph W) z₃ ≤ 11 / 10 * r_y := by
      linarith [dist_triangle (vertex v : MetricGraph W) a₃ z₃]
    have hvz₃_ge : r_y ≤ dist (vertex v : MetricGraph W) z₃ := by
      have h := sp_left W hf_sp (vertex v) b a₃
      rwa [hvy_eq] at h
    rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := z₃)
        (fun u hu => by linarith [hvmin v u hu.symm]) with
      hz₃_v | ⟨d₃, t₃, hd₃_fst, ht₃0, _, hz₃_eq, hvz₃_eq⟩
    · rw [hz₃_v, _root_.dist_self] at hvz₃_ge; linarith
    let r₃ := (t₃ : ℝ) * W.weight d₃.edge
    have hr₃_ge : r_y ≤ r₃ := by dsimp only [r₃]; linarith
    have hr₃_le : r₃ ≤ 11 / 10 * r_y := by dsimp only [r₃]; linarith
    have hz₃_ray : z₃ = dartPt W d₃ r₃ := hz₃_eq.trans (edgePoint_eq_dartPt W d₃ t₃)
    have hd₃_d1 : d₃.edge = d₁.edge := by
      by_contra hne
      have h := dist_dartPt_ne W (hd₁_fst.trans hd₃_fst.symm) (Ne.symm hne)
        (by linarith) (hhalf d₁ (4 / 5 * r_y) (by linarith)) (by linarith)
        (hhalf d₃ r₃ (by linarith))
      rw [← hz₃_ray] at h
      linarith
    have hd₃_eq : d₃ = d₁ := dart_eq_of_edge_fst W hd₃_d1 (hd₃_fst.trans hd₁_fst.symm)
    rw [hd₃_eq] at hz₃_ray
    have hbz₃_le : dist b z₃ ≤ r₂ + 4 / 5 * r_y := by
      have h := sp_right W hf_sp a₃ b (vertex v)
      rw [ha₃_fix, dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
        hr₂_0 (hhalf d₂ r₂ (by linarith)) (by linarith)
        (hhalf d₁ (4 / 5 * r_y) (by linarith))] at h
      exact h
    have hbz₃_eq : dist b z₃ = r₂ + r₃ := by
      rw [hz₃_ray]
      exact dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
        hr₂_0 (hhalf d₂ r₂ (by linarith)) (by linarith) (hhalf d₁ r₃ (by linarith))
    linarith

/-- **Vertex propagation** (part 2, crossing a vertex): under the hypotheses of
`vertex_propagation_fixed`, `f ![dartPt d₁ r₁, dartPt d₂ r₂] = dartPt d₁ r₁` for all
`0 ≤ r₁, r₂ ≤ δ / 4`. -/
private lemma vertex_propagation_cross
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    {v : V} {d₁ d₂ : W.graph.Dart}
    (hd₁_fst : d₁.fst = v) (hd₂_fst : d₂.fst = v) (hd₁₂ : d₁.edge ≠ d₂.edge)
    (hcore₂ : InCycleCore W d₂.edge)
    {wmin vmin δ : ℝ}
    (hwmin : ∀ d' : W.graph.Dart, wmin ≤ W.weight d'.edge)
    (hvmin : ∀ u w : V, u ≠ w → vmin ≤ dist (vertex u : MetricGraph W) (vertex w))
    (hδ16 : 16 * δ ≤ wmin) (hδv : 16 * δ ≤ vmin)
    (hd₁_fix : ∀ r ∈ Set.Icc 0 δ, f ![dartPt W d₁ r, vertex v] = dartPt W d₁ r)
    {r₁ r₂ : ℝ} (hr₁_0 : 0 ≤ r₁) (hr₁_le : r₁ ≤ δ / 4)
    (hr₂_0 : 0 ≤ r₂) (hr₂_le : r₂ ≤ δ / 4) :
    f ![dartPt W d₁ r₁, dartPt W d₂ r₂] = dartPt W d₁ r₁ := by
  have hhalf (d' : W.graph.Dart) (r : ℝ) (hr : r ≤ 4 * δ) : r ≤ W.weight d'.edge / 2 := by
    linarith [hδ16.trans (hwmin d')]
  have hv_fix : f ![vertex v, dartPt W d₂ r₂] = vertex v :=
    vertex_propagation_fixed W hf_sp hf_unam hd₁_fst hd₂_fst hd₁₂ hcore₂ hwmin hvmin hδ16 hδv
      hd₁_fix hr₂_0 (by linarith)
  rcases eq_or_lt_of_le hr₁_0 with rfl | hr₁_pos
  · rwa [dartPt_zero, hd₁_fst]
  have hδ_pos : 0 < δ := by linarith
  let a := dartPt W d₁ r₁
  let b := dartPt W d₂ r₂
  set z := f ![a, b]
  have ha_fix : f ![a, vertex v] = a := hd₁_fix r₁ ⟨hr₁_0, by linarith⟩
  have hva : dist (vertex v : MetricGraph W) a = r₁ :=
    dist_vertex_dartPt W hd₁_fst hr₁_0 (hhalf d₁ r₁ (by linarith))
  have haz : dist a z ≤ r₁ := by
    have h := sp_left W hf_sp a b (vertex v)
    rwa [hv_fix, _root_.dist_comm a (vertex v), hva] at h
  have hvz_ge : r₁ ≤ dist (vertex v : MetricGraph W) z := by
    have h := sp_right W hf_sp a (vertex v) b
    rwa [ha_fix, hva] at h
  have hvz_le : dist (vertex v : MetricGraph W) z ≤ 2 * r₁ := by
    linarith [dist_triangle (vertex v : MetricGraph W) a z]
  rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := z)
      (fun u hu => by linarith [hvmin v u hu.symm]) with
    hz_v | ⟨d_z, t_z, hdz_fst, htz0, _, hz_eq, hvz_eq⟩
  · rw [hz_v, _root_.dist_self] at hvz_ge; linarith
  let r_z := (t_z : ℝ) * W.weight d_z.edge
  have hrz_ge : r₁ ≤ r_z := by dsimp only [r_z]; linarith
  have hrz_le : r_z ≤ 2 * r₁ := by dsimp only [r_z]; linarith
  have hz_ray : z = dartPt W d_z r_z := hz_eq.trans (edgePoint_eq_dartPt W d_z t_z)
  have hdz_d1 : d_z.edge = d₁.edge := by
    by_contra hne
    have h := dist_dartPt_ne W (hd₁_fst.trans hdz_fst.symm) (Ne.symm hne)
      hr₁_0 (hhalf d₁ r₁ (by linarith)) (by linarith) (hhalf d_z r_z (by linarith))
    rw [← hz_ray] at h
    linarith
  have hdz_eq : d_z = d₁ := dart_eq_of_edge_fst W hdz_d1 (hdz_fst.trans hd₁_fst.symm)
  rw [hdz_eq] at hz_ray
  have hbz_le : dist b z ≤ r₂ + r₁ := by
    have h := sp_right W hf_sp a b (vertex v)
    rw [ha_fix, dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
      hr₂_0 (hhalf d₂ r₂ (by linarith)) hr₁_0 (hhalf d₁ r₁ (by linarith))] at h
    exact h
  have hbz_eq : dist b z = r₂ + r_z := by
    rw [hz_ray]
    exact dist_dartPt_ne W (hd₂_fst.trans hd₁_fst.symm) hd₁₂.symm
      hr₂_0 (hhalf d₂ r₂ (by linarith)) (by linarith) (hhalf d₁ r_z (by linarith))
  rw [hz_ray, show r_z = r₁ by linarith]

/-! ### Inductive dart propagation across the entire cycle core -/

omit [Finite V] in
private lemma firstDart_mem_darts {u v : V} (p : W.graph.Walk u v) (hp : ¬ p.Nil) :
    p.firstDart hp ∈ p.darts := by
  cases p with
  | nil => exact absurd .nil hp
  | cons _ _ => simp [Walk.firstDart]

/-- Darts reachable from a base cycle `c₀` by stepping between consecutive non-backtracking darts
inside `InCycleCore W`. -/
private inductive Propagated {v₀ : V} (c₀ : W.graph.Walk v₀ v₀) : W.graph.Dart → Prop
  | base {d : W.graph.Dart} : d.edge ∈ c₀.edges → Propagated c₀ d
  | step {d₁ d₂ : W.graph.Dart} : Propagated c₀ d₁ → d₁.snd = d₂.fst → d₁.edge ≠ d₂.edge →
      InCycleCore W d₂.edge → Propagated c₀ d₂

omit [Finite V] in
private lemma firstDart_edge_ne_of_cons_isPath {a b b' c : V} {hadj : W.graph.Adj a b}
    {hadj' : W.graph.Adj b b'} {q' : W.graph.Walk b' c}
    (hp : (Walk.cons hadj (Walk.cons hadj' q')).IsPath)
    (hne' : ¬ (Walk.cons hadj' q').Nil) :
    (⟨(a, b), hadj⟩ : W.graph.Dart).edge ≠ ((Walk.cons hadj' q').firstDart hne').edge := by
  intro heq
  have hnd := hp.isTrail.edges_nodup
  rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
  have heq' : s(a, b) = s(b, b') := by
    simpa only [Walk.firstDart, Walk.snd_cons, Dart.edge] using heq
  exact hnd.1 (by rw [heq']; exact List.mem_cons_self ..)

omit [Finite V] in
private lemma propagated_walk_of_isPath {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} :
    ∀ {u w : V} (p : W.graph.Walk u w), p.IsPath →
      (∀ e ∈ p.edges, InCycleCore W e) →
      ∀ (d_in : W.graph.Dart), Propagated W c₀ d_in → d_in.snd = u →
        (∀ hne : ¬ p.Nil, d_in.edge ≠ (p.firstDart hne).edge) →
        ¬ p.Nil → ∃ d_last : W.graph.Dart,
          Propagated W c₀ d_last ∧ d_last.snd = w ∧ d_last.edge ∈ p.edges := by
  intro u w p hp hcore d_in hd_in hd_snd hd_ne hne
  induction p generalizing d_in with
  | nil => exact absurd .nil hne
  | @cons a b c hadj q ih =>
    let d₁ : W.graph.Dart := ⟨(a, b), hadj⟩
    have hd₁_core : InCycleCore W d₁.edge := hcore d₁.edge (by simp [d₁])
    have hd₁_ne : d_in.edge ≠ d₁.edge := by
      simpa only [d₁, Walk.firstDart, Walk.snd_cons] using hd_ne (fun h => by cases h)
    have hd₁_prop : Propagated W c₀ d₁ := Propagated.step hd_in hd_snd hd₁_ne hd₁_core
    cases q with
    | nil => exact ⟨d₁, hd₁_prop, rfl, by simp [d₁]⟩
    | @cons _ b' _ hadj' q' =>
      obtain ⟨d_last, hdl_prop, hdl_snd, hdl_mem⟩ :=
        ih hp.of_cons (fun e he => hcore e (List.mem_cons_of_mem _ he)) d₁ hd₁_prop rfl
          (firstDart_edge_ne_of_cons_isPath W hp) (fun h => by cases h)
      exact ⟨d_last, hdl_prop, hdl_snd, List.mem_cons_of_mem _ hdl_mem⟩

omit [Finite V] in
/-- Propagation along every forward dart of a simple path `p` inside `InCycleCore W`, given a
propagated incoming dart whose edge differs from the first edge of `p`. -/
private lemma propagated_of_path_forward {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} :
    ∀ {u w : V} (p : W.graph.Walk u w), p.IsPath →
      (∀ e ∈ p.edges, InCycleCore W e) →
      ∀ (d_in : W.graph.Dart), Propagated W c₀ d_in → d_in.snd = u →
        (∀ hne : ¬ p.Nil, d_in.edge ≠ (p.firstDart hne).edge) →
        ∀ d : W.graph.Dart, d ∈ p.darts → Propagated W c₀ d := by
  intro u w p hp hcore d_in hd_in hd_snd hd_ne
  induction p generalizing d_in with
  | nil => intro d hd; simp at hd
  | @cons a b c hadj q ih =>
    let d₁ : W.graph.Dart := ⟨(a, b), hadj⟩
    have hd₁_core : InCycleCore W d₁.edge := hcore d₁.edge (by simp [d₁])
    have hd₁_ne : d_in.edge ≠ d₁.edge := by
      simpa only [d₁, Walk.firstDart, Walk.snd_cons] using hd_ne (fun h => by cases h)
    have hd₁_prop : Propagated W c₀ d₁ := Propagated.step hd_in hd_snd hd₁_ne hd₁_core
    intro d hd
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · exact hd₁_prop
    · cases q with
      | nil => simp at hd'
      | @cons _ b' _ hadj' q' =>
        exact ih hp.of_cons (fun e he => hcore e (List.mem_cons_of_mem _ he))
          d₁ hd₁_prop rfl (firstDart_edge_ne_of_cons_isPath W hp) d hd'

omit [Finite V] in
/-- Propagation around a cycle `c` in its forward direction starting from an incoming propagated
dart at `u` whose edge differs from `c.firstDart`. -/
private lemma propagated_of_cycle_darts {v₀ u : V} {c₀ : W.graph.Walk v₀ v₀}
    {c : W.graph.Walk u u} (hc : c.IsCycle)
    {d_in : W.graph.Dart} (hd_in : Propagated W c₀ d_in) (hd_snd : d_in.snd = u)
    (hd_ne : d_in.edge ≠ (c.firstDart hc.not_nil).edge)
    {d : W.graph.Dart} (hd : d ∈ c.darts) : Propagated W c₀ d := by
  cases c with
  | nil => exact absurd .nil hc.not_nil
  | @cons _ b _ hadj q =>
    let d₁ : W.graph.Dart := ⟨(u, b), hadj⟩
    have hd₁_ne : d_in.edge ≠ d₁.edge := by
      simpa only [d₁, Walk.firstDart, Walk.snd_cons] using hd_ne
    have hd₁_prop : Propagated W c₀ d₁ :=
      Propagated.step hd_in hd_snd hd₁_ne (inCycleCore_of_mem_cycle hc (by simp [d₁]))
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · exact hd₁_prop
    · have hq_path : q.IsPath := by simpa using hc.isPath_tail
      have hq_core : ∀ e ∈ q.edges, InCycleCore W e :=
        fun e he => inCycleCore_of_mem_cycle hc (List.mem_cons_of_mem _ he)
      refine propagated_of_path_forward W q hq_path hq_core d₁ hd₁_prop rfl (fun hne => ?_) d hd'
      have hnd := hc.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      have hmem : (q.firstDart hne).edge ∈ q.edges := by
        rw [Walk.edges]; exact List.mem_map.mpr ⟨q.firstDart hne, firstDart_mem_darts W q hne, rfl⟩
      exact fun heq => hnd.1 (by rwa [show s(u, b) = (q.firstDart hne).edge from heq])

omit [Finite V] in
/-- At any vertex `u` on a cycle `c`, there exist two distinct darts of `c` ending at `u`. -/
private lemma exists_two_incoming_cycle_darts {v₀ u : V} {c : W.graph.Walk v₀ v₀}
    (hc : c.IsCycle) (hu : u ∈ c.support) :
    ∃ d₁ d₂ : W.graph.Dart, d₁.snd = u ∧ d₂.snd = u ∧ d₁.edge ≠ d₂.edge ∧
      d₁.edge ∈ c.edges ∧ d₂.edge ∈ c.edges := by
  classical
  let cu := c.rotate u hu
  have hcu : cu.IsCycle := (c.isCycle_rotate hu).mpr hc
  have hperm : cu.edges.Perm c.edges := (c.rotate_edges u hu).perm
  let d₁ : W.graph.Dart := ⟨(cu.snd, u), (cu.adj_snd hcu.not_nil).symm⟩
  let d₂ : W.graph.Dart := ⟨(cu.penultimate, u), cu.adj_penultimate hcu.not_nil⟩
  have hne_v : cu.snd ≠ cu.penultimate := hcu.snd_ne_penultimate
  have h1_mem : d₁.edge ∈ c.edges := by
    refine hperm.mem_iff.mp ?_
    change s(cu.snd, u) ∈ cu.edges
    rw [Sym2.eq_swap]
    cases hcu_eq : cu with
    | nil => exact absurd (hcu_eq ▸ Walk.Nil.nil) hcu.not_nil
    | cons _ _ => simp
  have h2_mem : d₂.edge ∈ c.edges := by
    refine hperm.mem_iff.mp ?_
    change s(cu.penultimate, u) ∈ cu.edges
    rw [← List.mem_reverse, ← Walk.edges_reverse, ← Walk.snd_reverse, Sym2.eq_swap]
    have hrev_nn : ¬ cu.reverse.Nil := by simpa using hcu.not_nil
    cases hrev_eq : cu.reverse with
    | nil => exact absurd (hrev_eq ▸ Walk.Nil.nil) hrev_nn
    | cons _ _ => simp
  have h12 : d₁.edge ≠ d₂.edge := fun heq => by
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hne_v h
    · exact (cu.adj_snd hcu.not_nil).ne h.symm
  exact ⟨d₁, d₂, rfl, rfl, h12, h1_mem, h2_mem⟩

omit [Finite V] in
private lemma mem_darts_or_reverse_of_mem_edges {u v : V} (p : W.graph.Walk u v)
    {d : W.graph.Dart} (hd : d.edge ∈ p.edges) : d ∈ p.darts ∨ d ∈ p.reverse.darts := by
  rw [Walk.edges, List.mem_map] at hd
  obtain ⟨d₀, hd₀_mem, hd₀_edge⟩ := hd
  rcases (dart_edge_eq_iff d d₀).mp hd₀_edge.symm with rfl | rfl
  · exact Or.inl hd₀_mem
  · exact Or.inr (by
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]; exact ⟨d₀, hd₀_mem, rfl⟩)

omit [Finite V] in
/-- Every dart of every cycle `c` in `W.graph` is `Propagated W c₀` (in both orientations). -/
private lemma propagated_of_mem_cycle {v₀ v₁ : V} {c₀ : W.graph.Walk v₀ v₀} (hc₀ : c₀.IsCycle)
    {c : W.graph.Walk v₁ v₁} (hc : c.IsCycle) {d : W.graph.Dart} (hd : d.edge ∈ c.edges) :
    Propagated W c₀ d := by
  classical
  -- Find a minimal-length path from `c₀.support` to `c.support`.
  have hmin : ∀ n : ℕ, ∀ (a b : V), a ∈ c₀.support → b ∈ c.support →
      ∀ p : W.graph.Walk a b, p.length = n →
      ∀ (d' : W.graph.Dart), d'.edge ∈ c.edges → Propagated W c₀ d' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b ha hb p hlen d' hd'
      cases p with
      | nil =>
        -- `a = b ∈ c₀.support ∩ c.support`.
        obtain ⟨d₀₁, d₀₂, h1_snd, h2_snd, h12_ne, h1_mem, h2_mem⟩ :=
          exists_two_incoming_cycle_darts W hc₀ ha
        let cb := c.rotate a hb
        have hcb : cb.IsCycle := (c.isCycle_rotate hb).mpr hc
        have hperm : cb.edges.Perm c.edges := (c.rotate_edges a hb).perm
        have hd'_cb : d'.edge ∈ cb.edges := hperm.mem_iff.mpr hd'
        rcases mem_darts_or_reverse_of_mem_edges W cb hd'_cb with hfwd | hbwd
        · by_cases he1 : d₀₁.edge = (cb.firstDart hcb.not_nil).edge
          · exact propagated_of_cycle_darts W hcb (Propagated.base h2_mem) h2_snd
              (fun h => h12_ne (he1.trans h.symm)) hfwd
          · exact propagated_of_cycle_darts W hcb (Propagated.base h1_mem) h1_snd he1 hfwd
        · have hcb_rev : cb.reverse.IsCycle := hcb.reverse
          by_cases he1 : d₀₁.edge = (cb.reverse.firstDart hcb_rev.not_nil).edge
          · exact propagated_of_cycle_darts W hcb_rev (Propagated.base h2_mem) h2_snd
              (fun h => h12_ne (he1.trans h.symm)) hbwd
          · exact propagated_of_cycle_darts W hcb_rev (Propagated.base h1_mem) h1_snd he1 hbwd
      | @cons _ x _ hadj q =>
        -- Check whether `q` stays disjoint from `c₀.support` and hits `c.support` only at `b`.
        by_cases hpath : (Walk.cons hadj q).IsPath
        · by_cases hx0 : ∃ z ∈ q.support, z ∈ c₀.support
          · obtain ⟨z, hz_sup, hz_c0⟩ := hx0
            have hlt : (q.dropUntil z hz_sup).length < n := by
              have h1 := congrArg Walk.length (q.take_spec hz_sup)
              rw [Walk.length_append] at h1; rw [← hlen, Walk.length_cons]; omega
            exact ih _ hlt z b hz_c0 hb (q.dropUntil z hz_sup) rfl d' hd'
          · by_cases hxc : ∃ z ∈ (Walk.cons hadj q).support, z ≠ b ∧ z ∈ c.support
            · obtain ⟨z, hz_sup, hzb, hz_c⟩ := hxc
              have hlt : ((Walk.cons hadj q).takeUntil z hz_sup).length < n := by
                have h1 := congrArg Walk.length ((Walk.cons hadj q).take_spec hz_sup)
                rw [Walk.length_append] at h1
                have hdrop_pos : 0 < ((Walk.cons hadj q).dropUntil z hz_sup).length := by
                  cases hd_eq : (Walk.cons hadj q).dropUntil z hz_sup with
                  | nil => exact absurd rfl hzb
                  | cons _ _ => simp
                omega
              exact ih _ hlt a z ha hz_c ((Walk.cons hadj q).takeUntil z hz_sup) rfl d' hd'
            · -- `cons hadj q` is a simple path from `c₀` to `c` meeting `c₀, c` only at endpoints.
              have hp_core : ∀ e ∈ (Walk.cons hadj q).edges, InCycleCore W e := fun e he =>
                ⟨a, b, c₀.rotate a ha, c.rotate b hb, Walk.cons hadj q,
                  (c₀.isCycle_rotate ha).mpr hc₀, (c.isCycle_rotate hb).mpr hc, hpath, he⟩
              obtain ⟨d₀₁, d₀₂, h1_snd, h2_snd, h12_ne, h1_mem, h2_mem⟩ :=
                exists_two_incoming_cycle_darts W hc₀ ha
              obtain ⟨d_in, hd_in_prop, hd_in_snd, hd_in_ne⟩ :
                  ∃ d_in : W.graph.Dart, Propagated W c₀ d_in ∧ d_in.snd = a ∧
                    d_in.edge ≠ ((Walk.cons hadj q).firstDart (fun h => by cases h)).edge := by
                by_cases he :
                    d₀₁.edge = ((Walk.cons hadj q).firstDart (fun h => by cases h)).edge
                · exact ⟨d₀₂, Propagated.base h2_mem, h2_snd, fun h => h12_ne (he.trans h.symm)⟩
                · exact ⟨d₀₁, Propagated.base h1_mem, h1_snd, he⟩
              obtain ⟨d_last, hdl_prop, hdl_snd, hdl_mem⟩ :=
                propagated_walk_of_isPath W (Walk.cons hadj q) hpath hp_core d_in hd_in_prop
                  hd_in_snd (fun _ => hd_in_ne) (fun h => by cases h)
              have hdl_not_c : d_last.edge ∉ c.edges := by
                intro hmem_c
                have hfst_p : d_last.fst ∈ (Walk.cons hadj q).support :=
                  Walk.fst_mem_support_of_mem_edges _ hdl_mem
                have hfst_c : d_last.fst ∈ c.support :=
                  Walk.fst_mem_support_of_mem_edges c hmem_c
                have hfst_ne_b : d_last.fst ≠ b := by
                  rw [← hdl_snd]; exact d_last.adj.ne
                exact hxc ⟨d_last.fst, hfst_p, hfst_ne_b, hfst_c⟩
              let cb := c.rotate b hb
              have hcb : cb.IsCycle := (c.isCycle_rotate hb).mpr hc
              have hperm : cb.edges.Perm c.edges := (c.rotate_edges b hb).perm
              have hd'_cb : d'.edge ∈ cb.edges := hperm.mem_iff.mpr hd'
              rcases mem_darts_or_reverse_of_mem_edges W cb hd'_cb with hfwd | hbwd
              · refine propagated_of_cycle_darts W hcb hdl_prop hdl_snd
                  (fun heq => hdl_not_c ?_) hfwd
                rw [heq]; refine hperm.mem_iff.mp ?_
                rw [Walk.edges, List.mem_map]
                exact ⟨cb.firstDart hcb.not_nil, firstDart_mem_darts W cb hcb.not_nil, rfl⟩
              · have hcb_rev : cb.reverse.IsCycle := hcb.reverse
                refine propagated_of_cycle_darts W hcb_rev hdl_prop hdl_snd
                  (fun heq => hdl_not_c ?_) hbwd
                have h1 : (cb.reverse.firstDart hcb_rev.not_nil).edge ∈ cb.reverse.edges := by
                  rw [Walk.edges, List.mem_map]
                  exact ⟨cb.reverse.firstDart hcb_rev.not_nil,
                    firstDart_mem_darts W cb.reverse hcb_rev.not_nil, rfl⟩
                rw [Walk.edges_reverse, List.mem_reverse] at h1
                exact hperm.mem_iff.mp (heq ▸ h1)
        · -- `cons hadj q` is not a path, so `bypass` is strictly shorter!
          let p' := (Walk.cons hadj q).bypass
          have hlt : p'.length < n := by
            have hle := Walk.length_bypass_le_length (Walk.cons hadj q)
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlen ▸ hlt
            · exfalso
              have hsub := Walk.support_bypass_sublist_support (Walk.cons hadj q)
              have hlen_s : p'.support.length = (Walk.cons hadj q).support.length := by
                simp only [Walk.length_support, p', heq]
              have heq_s := hsub.eq_of_length hlen_s
              exact hpath (by
                rw [Walk.isPath_def, ← heq_s]; exact (Walk.bypass_isPath _).support_nodup)
          exact ih _ hlt a b ha hb p' rfl d' hd'
  obtain ⟨p⟩ := W.connected v₀ v₁
  exact hmin p.length v₀ v₁ (Walk.start_mem_support c₀) (Walk.start_mem_support c) p rfl d hd

omit [Finite V] in
/-- **Completeness of propagation**: every dart whose edge lies in `InCycleCore W` is
`Propagated W c₀`. -/
private lemma propagated_of_inCycleCore {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} (hc₀ : c₀.IsCycle)
    {d : W.graph.Dart} (hcore : InCycleCore W d.edge) : Propagated W c₀ d := by
  classical
  obtain ⟨u, v, c₁, c₂, p, hc₁, hc₂, hp, hdp⟩ := hcore
  have hmem_or : d ∈ p.darts ∨ d ∈ p.reverse.darts :=
    mem_darts_or_reverse_of_mem_edges W p hdp
  have run_from : ∀ {a b : V} (ca : W.graph.Walk a a) (cb : W.graph.Walk b b)
      (q : W.graph.Walk a b), ca.IsCycle → cb.IsCycle → q.IsPath → d ∈ q.darts →
      Propagated W c₀ d := by
    intro a b ca cb q hca hcb hq hdq
    obtain ⟨d₁, d₂, h1_snd, h2_snd, h12_ne, h1_mem, h2_mem⟩ :=
      exists_two_incoming_cycle_darts W hca (Walk.start_mem_support ca)
    have h1_prop : Propagated W c₀ d₁ := propagated_of_mem_cycle W hc₀ hca h1_mem
    have h2_prop : Propagated W c₀ d₂ := propagated_of_mem_cycle W hc₀ hca h2_mem
    have hq_core : ∀ e ∈ q.edges, InCycleCore W e := fun e he => ⟨a, b, ca, cb, q, hca, hcb, hq, he⟩
    have hq_ne : ¬ q.Nil := by
      cases q with | nil => simp at hdq | cons _ _ => exact fun h => by cases h
    by_cases he : d₁.edge = (q.firstDart hq_ne).edge
    · exact propagated_of_path_forward W q hq hq_core d₂ h2_prop h2_snd
        (fun _ => fun h => h12_ne (he.trans h.symm)) d hdq
    · exact propagated_of_path_forward W q hq hq_core d₁ h1_prop h1_snd (fun _ => he) d hdq
  rcases hmem_or with hfwd | hbwd
  · exact run_from c₁ c₂ p hc₁ hc₂ hp hfwd
  · exact run_from c₂ c₁ p.reverse hc₂ hc₁ hp.reverse hbwd

/-- **Uniform local dictatorship on `cycleCore W`**: if agent `0` dictates on a shortest cycle
`c₀`, then there is a uniform `δ₀ > 0` such that `f ![a, b] = a` for all `a, b ∈ cycleCore W`
with `dist a b ≤ δ₀`. -/
private lemma exists_local_dictator_cycleCore
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} (hs : IsShortestCycle W c₀)
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    (hdict0 : ∀ a ∈ Set.range (circleMap hs.1), ∀ b ∈ Set.range (circleMap hs.1), f ![a, b] = a) :
    ∃ δ₀ > 0, ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, dist a b ≤ δ₀ → f ![a, b] = a := by
  obtain ⟨wmin, hwmin_pos, hwmin⟩ := exists_min_dart_weight (c₀.firstDart hs.1.not_nil)
  obtain ⟨vmin, hvmin_pos, hvmin⟩ := exists_pos_le_dist_vertex (W := W)
  let δ : ℝ := min (wmin / 32) (vmin / 32)
  have hδ_pos : 0 < δ := by positivity
  have hδ16 : 16 * δ ≤ wmin := by linarith [min_le_left (wmin / 32) (vmin / 32)]
  have hδv : 16 * δ ≤ vmin := by linarith [min_le_right (wmin / 32) (vmin / 32)]
  -- Soundness of `Propagated W c₀`: every propagated dart has uniform step `δ`.
  have hsound : ∀ d : W.graph.Dart, Propagated W c₀ d →
      ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ → ((t₂ : ℝ) - t₁) * W.weight d.edge ≤ δ →
        f ![edgePoint d t₁, edgePoint d t₂] = edgePoint d t₁ := by
    intro d hprop
    induction hprop with
    | @base d hd_mem =>
      -- Every point on `d` lies in `Set.range (circleMap hs.1)` because `d.edge ∈ c₀.edges`.
      have hmem_cm : ∀ t : unitInterval, edgePoint d t ∈ Set.range (circleMap hs.1) := by
        classical
        have hfst_sup : d.fst ∈ c₀.support := Walk.fst_mem_support_of_mem_edges c₀ hd_mem
        let p₁ := c₀.takeUntil d.fst hfst_sup
        let p₂ := c₀.dropUntil d.fst hfst_sup
        have happ : p₁.append p₂ = c₀ := c₀.take_spec hfst_sup
        let s : ℝ := walkLength W.weight p₁
        have hs0 : 0 ≤ s := walkLength_nonneg W.weight W.weight_nonneg p₁
        have hsL : s ≤ walkLength W.weight c₀ := by
          rw [← happ, walkLength_append]; linarith [walkLength_nonneg W.weight W.weight_nonneg p₂]
        have hcm_v : circleMap hs.1 s = vertex d.fst := by
          rw [circleMap_eq_walkPoint hs.1 hs0 hsL, ← happ, walkPoint_append_of_le p₁ p₂ le_rfl,
            walkPoint_ge p₁ le_rfl]
        rcases circleMap_local_dichotomy hs.1 s with
          ⟨d', t', δ', _, ht'0, ht'1, hδ', hmap'⟩ |
          ⟨v', d₁, d₂, δ₁, _, hd₁_fst, hd₂_fst, hd₁₂, hd₁_mem, hd₂_mem, hs_v', hδ₁, hmap_v⟩
        · exfalso
          obtain ⟨_, _, _, _, hcm0⟩ := hmap' 0 ⟨by linarith, hδ'.le⟩
          simp only [add_zero, zero_div] at hcm0
          rcases edgePoint_eq_vertex_iff.mp (hcm0.symm.trans hcm_v) with ⟨h, _⟩ | ⟨h, _⟩
          · exact ht'0.ne' (congrArg Subtype.val h)
          · exact ht'1.ne (congrArg Subtype.val h)
        · obtain rfl : v' = d.fst := vertex_injective (hs_v'.symm.trans hcm_v)
          have hfull := circleMap_eq_edgePoint_of_vertex hs.1 hδ₁ hmap_v
          rcases hs.1.edge_eq_or_eq_of_fst_eq hd₁_fst hd₂_fst rfl hd₁₂ hd₁_mem hd₂_mem hd_mem with
            h1 | h2
          · obtain rfl := dart_eq_of_edge_fst W h1 hd₁_fst.symm
            exact fun t => ⟨s - (t : ℝ) * W.weight d.edge, hfull.1 t⟩
          · obtain rfl := dart_eq_of_edge_fst W h2 hd₂_fst.symm
            exact fun t => ⟨s + (t : ℝ) * W.weight d.edge, hfull.2 t⟩
      intro t₁ t₂ _ _
      exact hdict0 _ (hmem_cm t₁) _ (hmem_cm t₂)
    | @step d₁ d₂ _ h12_snd h12_ne hcore₂ ih₁ =>
      have hd₁_symm_fix : ∀ r ∈ Set.Icc 0 δ,
          f ![dartPt W d₁.symm r, vertex d₁.snd] = dartPt W d₁.symm r := by
        intro r hr
        have hw1 := W.dart_weight_pos d₁
        have hr_le : r / W.weight d₁.edge ≤ 1 := (div_le_one hw1).mpr (by linarith [hr.2, hwmin d₁])
        let u : unitInterval := ⟨1 - r / W.weight d₁.edge, sub_nonneg.mpr hr_le,
          sub_le_self 1 (div_nonneg hr.1 hw1.le)⟩
        have hlen_u : ((1 : unitInterval) - (u : ℝ)) * W.weight d₁.edge ≤ δ := by
          dsimp only [u]
          rw [Set.Icc.coe_one, sub_sub_cancel, div_mul_cancel₀ _ hw1.ne']
          exact hr.2
        have hcall := ih₁ u 1 u.property.2 hlen_u
        have hu_eq : edgePoint d₁ u = dartPt W d₁.symm r := by
          rw [← edgePoint_symm d₁ u,
            dartPt_eq_edgePoint W d₁.symm
              (by simpa only [Dart.edge_symm] using div_nonneg hr.1 hw1.le)
              (by simpa only [Dart.edge_symm] using hr_le)]
          congr 1; ext; simp [u, unitInterval.coe_symm_eq, Dart.edge_symm]
        rw [hu_eq, edgePoint_one] at hcall
        exact hcall
      have hv_fix := vertex_propagation_fixed W hf_sp hf_unam (v := d₁.snd) (d₁ := d₁.symm)
        (d₂ := d₂) rfl h12_snd.symm (by simpa only [Dart.edge_symm] using h12_ne) hcore₂
        hwmin hvmin hδ16 hδv hd₁_symm_fix (r₂ := δ / 2) (by linarith) le_rfl
      rw [h12_snd] at hv_fix
      exact dartProp0_of_fst_fixed W hf_sp hf_unam hcore₂ hwmin_pos hvmin_pos hwmin hvmin
        (by positivity : 0 < δ / 2)
        (le_min (by linarith [min_le_left (wmin / 32) (vmin / 32)])
          (by linarith [min_le_right (wmin / 32) (vmin / 32)]))
        hv_fix
  -- Every core dart `d` has `hsound d` in BOTH orientations (`d` and `d.symm`).
  have hall_dart : ∀ d : W.graph.Dart, InCycleCore W d.edge →
      ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ → ((t₂ : ℝ) - t₁) * W.weight d.edge ≤ δ →
        f ![edgePoint d t₁, edgePoint d t₂] = edgePoint d t₁ :=
    fun d hcore => hsound d (propagated_of_inCycleCore W hs.1 hcore)
  -- Conclude uniform local dictatorship for `δ₀ := δ / 4`.
  refine ⟨δ / 4, by positivity, fun a ha b hb hdab => ?_⟩
  obtain ⟨d_a, t_a, hcore_a, rfl⟩ := ha
  obtain ⟨d_b, t_b, hcore_b, rfl⟩ := hb
  by_cases he : d_a.edge = d_b.edge
  · -- Same edge: reorient `d_b` to `d_a` and apply `hall_dart d_a` or `hall_dart d_a.symm`.
    obtain ⟨u_b, hub_eq⟩ : ∃ u_b : unitInterval, edgePoint d_b t_b = edgePoint d_a u_b := by
      rcases (dart_edge_eq_iff d_b d_a).mp he.symm with rfl | rfl
      · exact ⟨t_b, rfl⟩
      · exact ⟨unitInterval.symm t_b, by
          rw [← edgePoint_symm d_a (unitInterval.symm t_b), unitInterval.symm_symm]⟩
    rw [hub_eq] at hdab ⊢
    have hwa := W.dart_weight_pos d_a
    have hdiff_le : |(t_a : ℝ) - u_b| * W.weight d_a.edge ≤ δ / 4 := by
      rw [dist_edgePoint_edgePoint_same, vertexDist_self W.weight_nonneg,
        vertexDist_self W.weight_nonneg, min_le_iff, min_le_iff, min_le_iff, min_le_iff] at hdab
      have hne1 := hvmin d_a.fst d_a.snd d_a.adj.ne; rw [dist_vertex] at hne1
      have hne2 := hvmin d_a.snd d_a.fst d_a.adj.ne.symm; rw [dist_vertex] at hne2
      rcases hdab with h | ((h | h) | (h | h))
      · exact h
      · rw [add_zero] at h
        have h1 : |(t_a : ℝ) - u_b| ≤ (t_a : ℝ) + u_b := abs_sub_le_iff.mpr
          ⟨by linarith [t_a.property.1, u_b.property.1],
           by linarith [t_a.property.1, u_b.property.1]⟩
        nlinarith
      · exfalso
        linarith [mul_nonneg t_a.property.1 hwa.le,
          mul_nonneg (sub_nonneg.mpr u_b.property.2) hwa.le]
      · exfalso
        linarith [mul_nonneg (sub_nonneg.mpr t_a.property.2) hwa.le,
          mul_nonneg u_b.property.1 hwa.le]
      · rw [add_zero] at h
        have h1 : |(t_a : ℝ) - u_b| ≤ (1 - (t_a : ℝ)) + (1 - (u_b : ℝ)) := abs_sub_le_iff.mpr
          ⟨by linarith [t_a.property.2, u_b.property.2],
           by linarith [t_a.property.2, u_b.property.2]⟩
        nlinarith
    rcases le_total (t_a : ℝ) u_b with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdiff_le
      exact hall_dart d_a hcore_a t_a u_b hle (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff_le
      have h := hall_dart d_a.symm (by simpa only [Dart.edge_symm] using hcore_a)
        (unitInterval.symm t_a) (unitInterval.symm u_b)
        (by change 1 - (t_a : ℝ) ≤ 1 - u_b; linarith)
        (by simp only [unitInterval.coe_symm_eq, Dart.edge_symm]; linarith)
      simpa only [edgePoint_symm] using h
  · -- Distinct edges: `dist ≤ δ / 4 < vmin` forces a shared endpoint, then apply cross propagation.
    have hwa := W.dart_weight_pos d_a
    have hwb := W.dart_weight_pos d_b
    rw [dist_edgePoint_edgePoint_of_edge_ne he, min_le_iff, min_le_iff, min_le_iff] at hdab
    have hmatch {x y : V} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
        (h : p + W.graph.vertexDist W.weight x y + q ≤ δ / 4) : x = y ∧ p + q ≤ δ / 4 := by
      have hxy : x = y := by
        by_contra hne; have hv := hvmin x y hne; rw [dist_vertex] at hv; linarith
      subst hxy; rw [vertexDist_self W.weight_nonneg, add_zero] at h; exact ⟨rfl, h⟩
    have cross_oriented (d₁ d₂ : W.graph.Dart) (u₁ u₂ : unitInterval)
        (h12_fst : d₁.fst = d₂.fst) (h12_ne : d₁.edge ≠ d₂.edge)
        (hc₁ : InCycleCore W d₁.edge) (hc₂ : InCycleCore W d₂.edge)
        (hsum : (u₁ : ℝ) * W.weight d₁.edge + (u₂ : ℝ) * W.weight d₂.edge ≤ δ / 4) :
        f ![edgePoint d₁ u₁, edgePoint d₂ u₂] = edgePoint d₁ u₁ := by
      have hr₁_le : (u₁ : ℝ) * W.weight d₁.edge ≤ δ / 4 :=
        by linarith [mul_nonneg u₂.property.1 (W.dart_weight_pos d₂).le]
      have hr₂_le : (u₂ : ℝ) * W.weight d₂.edge ≤ δ / 4 :=
        by linarith [mul_nonneg u₁.property.1 (W.dart_weight_pos d₁).le]
      have hd₁_fix : ∀ r ∈ Set.Icc 0 δ, f ![dartPt W d₁ r, vertex d₁.fst] = dartPt W d₁ r := by
        intro r hr
        have hw1 := W.dart_weight_pos d₁
        have hr_le : r / W.weight d₁.edge ≤ 1 := (div_le_one hw1).mpr (by linarith [hr.2, hwmin d₁])
        let w' : unitInterval := ⟨1 - r / W.weight d₁.edge, sub_nonneg.mpr hr_le,
          sub_le_self 1 (div_nonneg hr.1 hw1.le)⟩
        have hcall :=
          hall_dart d₁.symm (by simpa only [Dart.edge_symm] using hc₁) w' 1 w'.property.2 (by
            simp only [Set.Icc.coe_one, Dart.edge_symm, w']
            rw [sub_sub_cancel, div_mul_cancel₀ _ hw1.ne']; exact hr.2)
        have hw_eq : edgePoint d₁.symm w' = dartPt W d₁ r := by
          rw [← edgePoint_symm d₁.symm w', Dart.symm_symm,
            dartPt_eq_edgePoint W d₁ (div_nonneg hr.1 hw1.le) hr_le]
          congr 1; ext; simp [w', unitInterval.coe_symm_eq]
        rw [hw_eq, edgePoint_one] at hcall
        exact hcall
      rw [edgePoint_eq_dartPt W d₁ u₁, edgePoint_eq_dartPt W d₂ u₂]
      exact vertex_propagation_cross W hf_sp hf_unam rfl h12_fst.symm h12_ne hc₂
        hwmin hvmin hδ16 hδv hd₁_fix
        (mul_nonneg u₁.property.1 (W.dart_weight_pos d₁).le) hr₁_le
        (mul_nonneg u₂.property.1 (W.dart_weight_pos d₂).le) hr₂_le
    rcases hdab with (h | h) | (h | h)
    · obtain ⟨hfst, hsum⟩ :=
        hmatch (mul_nonneg t_a.property.1 hwa.le) (mul_nonneg t_b.property.1 hwb.le) h
      exact cross_oriented d_a d_b t_a t_b hfst he hcore_a hcore_b hsum
    · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg t_a.property.1 hwa.le)
        (mul_nonneg (sub_nonneg.mpr t_b.property.2) hwb.le) h
      have hres := cross_oriented d_a d_b.symm t_a (unitInterval.symm t_b) hfst
        (by simpa only [Dart.edge_symm] using he) hcore_a
        (by simpa only [Dart.edge_symm] using hcore_b)
        (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
      simpa only [edgePoint_symm] using hres
    · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg (sub_nonneg.mpr t_a.property.2) hwa.le)
        (mul_nonneg t_b.property.1 hwb.le) h
      have hres := cross_oriented d_a.symm d_b (unitInterval.symm t_a) t_b hfst
        (by simpa only [Dart.edge_symm] using he)
        (by simpa only [Dart.edge_symm] using hcore_a) hcore_b
        (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
      simpa only [edgePoint_symm] using hres
    · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg (sub_nonneg.mpr t_a.property.2) hwa.le)
        (mul_nonneg (sub_nonneg.mpr t_b.property.2) hwb.le) h
      have hres := cross_oriented d_a.symm d_b.symm (unitInterval.symm t_a)
        (unitInterval.symm t_b) hfst (by simpa only [Dart.edge_symm] using he)
        (by simpa only [Dart.edge_symm] using hcore_a)
        (by simpa only [Dart.edge_symm] using hcore_b)
        (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
      simpa only [edgePoint_symm] using hres

/-! ### Global two-agent dictatorship on `cycleCore W` by distance induction -/

private lemma finTwo_cycleCoreDictator_of_agent0
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {v₀ : V} {c₀ : W.graph.Walk v₀ v₀} (hs : IsShortestCycle W c₀)
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p)
    (hdict0 : ∀ a ∈ Set.range (circleMap hs.1), ∀ b ∈ Set.range (circleMap hs.1), f ![a, b] = a) :
    ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, f ![a, b] = a := by
  obtain ⟨δ₀, hδ₀_pos, hloc⟩ := exists_local_dictator_cycleCore W hs hf_sp hf_unam hdict0
  obtain ⟨wmin, hwmin_pos, hwmin⟩ := exists_min_dart_weight (c₀.firstDart hs.1.not_nil)
  obtain ⟨vmin, hvmin_pos, hvmin⟩ := exists_pos_le_dist_vertex (W := W)
  let η : ℝ := min (δ₀ / 2) (min (wmin / 8) (vmin / 8))
  have hη_pos : 0 < η := by positivity
  have hη_δ : η ≤ δ₀ / 2 := min_le_left _ _
  have hη_w : η ≤ wmin / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_v : η ≤ vmin / 8 := (min_le_right _ _).trans (min_le_right _ _)
  -- Induction step: `Q R → Q (R + η / 2)`.
  have hstep : ∀ R : ℝ, δ₀ ≤ R →
      (∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, dist a b ≤ R → f ![a, b] = a) →
      ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, dist a b ≤ R + η / 2 → f ![a, b] = a := by
    intro R hR_ge hQR
    -- Step A: vertices `a = vertex v ∈ cycleCore W` up to `R + η`.
    have hvert : ∀ v : V, (vertex v : MetricGraph W) ∈ cycleCore W →
        ∀ b ∈ cycleCore W, dist (vertex v : MetricGraph W) b ≤ R + η →
        f ![vertex v, b] = vertex v := by
      intro v hv b hb hdb
      rcases le_or_gt (dist (vertex v : MetricGraph W) b) R with hle | hgt
      · exact hQR _ hv b hb hle
      · let η' := dist (vertex v : MetricGraph W) b - R
        have hη'0 : 0 < η' := sub_pos.mpr hgt
        have hη'_le : η' ≤ η := by dsimp only [η']; linarith
        obtain ⟨a₁, ha₁_int, ha₁_d1, ha₁_d2⟩ := exists_mem_interval_dist_eq (vertex v) b
          ⟨hη'0.le, by dsimp only [η']; linarith [hR_ge, hδ₀_pos]⟩
        have ha₁_core : a₁ ∈ cycleCore W := isConvex_cycleCore hv hb ha₁_int
        have hfa1 : f ![a₁, b] = a₁ := hQR a₁ ha₁_core b hb (by dsimp only [η'] at ha₁_d2; linarith)
        set y := f ![vertex v, b]
        have hvy : dist (vertex v : MetricGraph W) y ≤ η' := by
          have h := sp_left W hf_sp (vertex v) b a₁; rwa [hfa1, ha₁_d1] at h
        have hby : dist b y ≤ dist (vertex v : MetricGraph W) b := by
          have h := sp_right W hf_sp (vertex v) b (vertex v)
          rwa [pair_unam W hf_unam hv, _root_.dist_comm b (vertex v)] at h
        by_cases hy_core : y ∈ cycleCore W
        · have hfy : f ![vertex v, y] = vertex v := hloc _ hv y hy_core (by linarith)
          have hsp := sp_right W hf_sp (vertex v) y b
          rw [hfy, _root_.dist_self] at hsp
          exact dist_eq_zero.mp (le_antisymm hsp dist_nonneg)
        · exfalso
          rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v) (p := y)
              (fun u hu => by linarith [hvmin v u hu.symm]) with
            hy_v | ⟨d', t', hd'_fst, ht'0, _, hy_eq, _⟩
          · exact hy_core (hy_v ▸ hv)
          · have hnot : ¬ InCycleCore W d'.edge := fun hc => hy_core ⟨d', t', hc, hy_eq⟩
            have hdist := dist_cycleCore_edgePoint_of_not_inCycleCore hnot (hd'_fst ▸ hv) hb t'
            rw [← hy_eq, hd'_fst, _root_.dist_comm b (vertex v)] at hdist
            linarith [mul_pos ht'0 (W.dart_weight_pos d')]
    -- Step B: arbitrary `a ∈ cycleCore W` up to `R + η / 2`.
    intro a ha b hb hdb
    rcases le_or_gt (dist a b) R with hle | hgt
    · exact hQR a ha b hb hle
    · let η' := dist a b - R
      have hη'0 : 0 < η' := sub_pos.mpr hgt
      have hη'_le : η' ≤ η / 2 := by dsimp only [η']; linarith
      obtain ⟨a₁, ha₁_int, ha₁_d1, ha₁_d2⟩ := exists_mem_interval_dist_eq a b
        ⟨hη'0.le, by dsimp only [η']; linarith [hR_ge, hδ₀_pos]⟩
      have ha₁_core : a₁ ∈ cycleCore W := isConvex_cycleCore ha hb ha₁_int
      have hfa1 : f ![a₁, b] = a₁ := hQR a₁ ha₁_core b hb (by dsimp only [η'] at ha₁_d2; linarith)
      set y := f ![a, b]
      have hay : dist a y ≤ η' := by
        have h := sp_left W hf_sp a b a₁; rwa [hfa1, ha₁_d1] at h
      by_cases hy_core : y ∈ cycleCore W
      · have hfy : f ![a, y] = a := hloc a ha y hy_core (by linarith)
        have hsp := sp_right W hf_sp a y b
        rw [hfy, _root_.dist_self] at hsp
        exact dist_eq_zero.mp (le_antisymm hsp dist_nonneg)
      · exfalso
        obtain ⟨d_a, t_a, hcore_a, rfl⟩ := ha
        -- `y ∉ cycleCore W` and `dist (edgePoint d_a t_a) y ≤ η / 2 < vmin`: `y` lies on a
        -- non-core edge sharing an endpoint `v` with `d_a`.
        have hwa := W.dart_weight_pos d_a
        have hy_vert : ∃ v : V, (vertex v : MetricGraph W) ∈ cycleCore W ∧
            dist (edgePoint d_a t_a : MetricGraph W) (vertex v) <
              dist (edgePoint d_a t_a : MetricGraph W) y ∧
            dist (edgePoint d_a t_a : MetricGraph W) (vertex v) ≤ η / 2 := by
          revert hay hy_core
          induction y using MetricGraph.ind with
          | vertex u =>
            intro hdu hu_not
            exfalso
            have h1 : dist (vertex u : MetricGraph W) (edgePoint d_a t_a) ≤ η / 2 := by
              rw [_root_.dist_comm]; linarith
            rcases fst_eq_or_snd_eq_of_dist_vertex_edgePoint_lt (v := u) (d := d_a) (t := t_a)
                (fun w hw => by linarith [hvmin u w hw.symm]) with hfst | hsnd
            · exact hu_not ((vertex_mem_cycleCore_iff u).mpr ⟨d_a, hfst, hcore_a⟩)
            · exact hu_not ((vertex_mem_cycleCore_iff u).mpr
                ⟨d_a.symm, hsnd, by simpa only [Dart.edge_symm] using hcore_a⟩)
          | edgePoint d' t' ht'0 ht'1 =>
            intro hdu hnot_y
            have hne : d_a.edge ≠ d'.edge := fun h => hnot_y ⟨d', t', h ▸ hcore_a, rfl⟩
            have hdu_le : dist (edgePoint d_a t_a) (edgePoint d' t') ≤ η / 2 := hdu.trans hη'_le
            have hw' := W.dart_weight_pos d'
            rw [dist_edgePoint_edgePoint_of_edge_ne hne] at hdu_le
            have hda_fst : (vertex d_a.fst : MetricGraph W) ∈ cycleCore W :=
              (vertex_mem_cycleCore_iff _).mpr ⟨d_a, rfl, hcore_a⟩
            have hda_snd : (vertex d_a.snd : MetricGraph W) ∈ cycleCore W :=
              (vertex_mem_cycleCore_iff _).mpr
                ⟨d_a.symm, rfl, by simpa only [Dart.edge_symm] using hcore_a⟩
            have hmatch {x y_v : V} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
                (h : p + W.graph.vertexDist W.weight x y_v + q ≤ η / 2) :
                x = y_v ∧ p + q ≤ η / 2 := by
              have hxy : x = y_v := by
                by_contra hne_v; have hv := hvmin x y_v hne_v; rw [dist_vertex] at hv; linarith
              subst hxy; rw [vertexDist_self W.weight_nonneg, add_zero] at h; exact ⟨rfl, h⟩
            rw [min_le_iff, min_le_iff, min_le_iff] at hdu_le
            have hgoal (d₀ d'' : W.graph.Dart) (u₀ u'' : unitInterval)
                (h0_eq : edgePoint d₀ u₀ = edgePoint d_a t_a)
                (h''_eq : edgePoint d'' u'' = edgePoint d' t')
                (h0_core : (vertex d₀.fst : MetricGraph W) ∈ cycleCore W)
                (h0''_ne : d₀.edge ≠ d''.edge) (h0''_fst : d₀.fst = d''.fst)
                (hu''0 : 0 < (u'' : ℝ))
                (hsum : (u₀ : ℝ) * W.weight d₀.edge + (u'' : ℝ) * W.weight d''.edge ≤ η / 2) :
                ∃ v : V, (vertex v : MetricGraph W) ∈ cycleCore W ∧
                  dist (edgePoint d_a t_a : MetricGraph W) (vertex v) <
                    dist (edgePoint d_a t_a : MetricGraph W) (edgePoint d' t') ∧
                  dist (edgePoint d_a t_a : MetricGraph W) (vertex v) ≤ η / 2 := by
              have hw0 := W.dart_weight_pos d₀
              have hw'' := W.dart_weight_pos d''
              have hu0_le : (u₀ : ℝ) * W.weight d₀.edge ≤ η / 2 := by
                linarith [mul_nonneg hu''0.le hw''.le]
              have hu''_le : (u'' : ℝ) * W.weight d''.edge ≤ η / 2 := by
                linarith [mul_nonneg u₀.property.1 hw0.le]
              have hd_v : dist (edgePoint d₀ u₀ : MetricGraph W) (vertex d₀.fst) =
                  (u₀ : ℝ) * W.weight d₀.edge := by
                rw [_root_.dist_comm, edgePoint_eq_dartPt W d₀ u₀]
                exact dist_vertex_dartPt W rfl (mul_nonneg u₀.property.1 hw0.le)
                  (by linarith [hwmin d₀])
              have hd_p : dist (edgePoint d₀ u₀) (edgePoint d'' u'') =
                  (u₀ : ℝ) * W.weight d₀.edge + (u'' : ℝ) * W.weight d''.edge :=
                dist_edgePoint_edgePoint_of_fst_eq h0''_ne h0''_fst
                  (show (u₀ : ℝ) ≤ 1 / 2 by have := hwmin d₀; nlinarith)
                  (show (u'' : ℝ) ≤ 1 / 2 by have := hwmin d''; nlinarith)
              refine ⟨d₀.fst, h0_core, ?_, ?_⟩
              · rw [← h0_eq, ← h''_eq, hd_v, hd_p]; linarith [mul_pos hu''0 hw'']
              · rw [← h0_eq, hd_v]; exact hu0_le
            rcases hdu_le with (h | h) | (h | h)
            · obtain ⟨hfst, hsum⟩ :=
                hmatch (mul_nonneg t_a.property.1 hwa.le) (mul_nonneg ht'0.le hw'.le) h
              exact hgoal d_a d' t_a t' rfl rfl hda_fst hne hfst ht'0 hsum
            · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg t_a.property.1 hwa.le)
                (mul_nonneg (sub_nonneg.mpr ht'1.le) hw'.le) h
              exact hgoal d_a d'.symm t_a (unitInterval.symm t') rfl (edgePoint_symm d' t') hda_fst
                (by simpa only [Dart.edge_symm] using hne) hfst (sub_pos.mpr ht'1)
                (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
            · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg (sub_nonneg.mpr t_a.property.2) hwa.le)
                (mul_nonneg ht'0.le hw'.le) h
              exact hgoal d_a.symm d' (unitInterval.symm t_a) t'
                (edgePoint_symm d_a t_a) rfl hda_snd
                (by simpa only [Dart.edge_symm] using hne) hfst ht'0
                (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
            · obtain ⟨hfst, hsum⟩ := hmatch (mul_nonneg (sub_nonneg.mpr t_a.property.2) hwa.le)
                (mul_nonneg (sub_nonneg.mpr ht'1.le) hw'.le) h
              exact hgoal d_a.symm d'.symm (unitInterval.symm t_a) (unitInterval.symm t')
                (edgePoint_symm d_a t_a) (edgePoint_symm d' t') hda_snd
                (by simpa only [Dart.edge_symm] using hne) hfst (sub_pos.mpr ht'1)
                (by simpa only [unitInterval.coe_symm_eq, Dart.edge_symm] using hsum)
        obtain ⟨v, hv_core, hlt_v, hle_v⟩ := hy_vert
        have hvb_le : dist (vertex v : MetricGraph W) b ≤ R + η := by
          linarith [dist_triangle (vertex v : MetricGraph W) (edgePoint d_a t_a) b,
            _root_.dist_comm (vertex v : MetricGraph W) (edgePoint d_a t_a)]
        have hfv : f ![vertex v, b] = vertex v := hvert v hv_core b hb hvb_le
        have hsp := sp_left W hf_sp (edgePoint d_a t_a) b (vertex v)
        rw [hfv] at hsp
        exact hlt_v.not_ge hsp
  have hind : ∀ k : ℕ, ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W,
      dist a b ≤ δ₀ + (k : ℝ) * (η / 2) → f ![a, b] = a := by
    intro k
    induction k with
    | zero =>
      intro a ha b hb hd
      exact hloc a ha b hb (by simpa using hd)
    | succ k ih =>
      intro a ha b hb hd
      have hge : δ₀ ≤ δ₀ + (k : ℝ) * (η / 2) := by
        linarith [mul_nonneg (Nat.cast_nonneg k) (show 0 ≤ η / 2 by positivity)]
      refine hstep (δ₀ + (k : ℝ) * (η / 2)) hge ih a ha b hb ?_
      push_cast at hd; linarith
  intro a ha b hb
  obtain ⟨k, hk⟩ := exists_nat_gt ((dist a b - δ₀) / (η / 2))
  refine hind k a ha b hb ?_
  have h1 : dist a b - δ₀ < (k : ℝ) * (η / 2) := (div_lt_iff₀ (by positivity : 0 < η / 2)).mp hk
  linarith

/-- Two-agent dictatorship on the entire cycle core `cycleCore W` of any finite non-acyclic metric
graph `MetricGraph W`. -/
private lemma finTwo_cycleCoreDictator
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hcyc : ¬ W.graph.IsAcyclic)
    {f : (Fin 2 → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_unam : ∀ p ∈ cycleCore W, f (fun _ => p) = p) :
    ∃ k : Fin 2, ∀ a ∈ cycleCore W, ∀ b ∈ cycleCore W, f ![a, b] = ![a, b] k := by
  obtain ⟨v₀, c₀, hs⟩ := exists_isShortestCycle (W := W) hcyc
  have hc₀_unam : ∀ p ∈ Set.range (circleMap hs.1), f (fun _ => p) = p :=
    fun p hp => hf_unam p (range_circleMap_subset_cycleCore hs.1 hp)
  obtain ⟨k, hk⟩ := finTwo_cycleDictator_of_isShortestCycle W hs hf_sp hc₀_unam
  fin_cases k
  · exact ⟨0, finTwo_cycleCoreDictator_of_agent0 W hs hf_sp hf_unam hk⟩
  · let f_swap : (Fin 2 → MetricGraph W) → MetricGraph W := fun x => f ![x 1, x 0]
    have hsp_s : (Mechanism.deterministic f_swap).IsStrategyProof := by
      rw [Mechanism.isStrategyProof_deterministic_iff]
      intro x j z
      fin_cases j
      · have hupd : Function.update x 0 z = ![z, x 1] := by ext i; fin_cases i <;> rfl
        have h := sp_right W hf_sp (x 1) (x 0) z
        change dist (x 0) (f ![x 1, x 0]) ≤
          dist (x 0) (f ![Function.update x 0 z 1, Function.update x 0 z 0])
        simpa only [hupd, Matrix.cons_val_zero, Matrix.cons_val_one] using h
      · have hupd : Function.update x 1 z = ![x 0, z] := by ext i; fin_cases i <;> rfl
        have h := sp_left W hf_sp (x 1) (x 0) z
        change dist (x 1) (f ![x 1, x 0]) ≤
          dist (x 1) (f ![Function.update x 1 z 1, Function.update x 1 z 0])
        simpa only [hupd, Matrix.cons_val_zero, Matrix.cons_val_one] using h
    have hunam_s : ∀ p ∈ cycleCore W, f_swap (fun _ => p) = p := fun p hp =>
      pair_unam W hf_unam hp
    have hdict_s : ∀ a ∈ Set.range (circleMap hs.1), ∀ b ∈ Set.range (circleMap hs.1),
        f_swap ![a, b] = a := fun a ha b hb => hk b hb a ha
    have hres := finTwo_cycleCoreDictator_of_agent0 W hs hsp_s hunam_s hdict_s
    exact ⟨1, fun a ha b hb => hres b hb a ha⟩

end TwoAgentPropagation

/-! ### Main theorems: Schummer–Vohra (2002) Theorem 2 on arbitrary cycles -/

section MainTheorems

variable {V : Type*} (W : WeightedGraph V) [Finite V]

private lemma exists_two_distinct_in_cycleCore (hcyc : ¬ W.graph.IsAcyclic) :
    ∃ p₀ p₁ : MetricGraph W, p₀ ∈ cycleCore W ∧ p₁ ∈ cycleCore W ∧ p₀ ≠ p₁ := by
  obtain ⟨v₀, c₀, hs⟩ := exists_isShortestCycle (W := W) hcyc
  let d := c₀.firstDart hs.1.not_nil
  have hd_mem : d.edge ∈ c₀.edges := by
    cases c₀ with | nil => exact absurd .nil hs.1.not_nil | cons _ _ => simp [d, Walk.firstDart]
  have hd_core : InCycleCore W d.edge := inCycleCore_of_mem_cycle hs.1 hd_mem
  refine ⟨vertex d.fst, vertex d.snd, ⟨d, 0, hd_core, (edgePoint_zero d).symm⟩,
    ⟨d, 1, hd_core, (edgePoint_one d).symm⟩, fun h => d.adj.ne (vertex_injective h)⟩

/-- **Cycle-core dictatorship**: on any finite connected non-acyclic metric graph `MetricGraph W`,
every deterministic strategyproof onto facility-location mechanism acts as a dictatorship on the
entire cycle core `cycleCore W` (the union of all cycles and all simple paths connecting cycles).
-/
theorem exists_cycleCoreDictator
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hcyc : ¬ W.graph.IsAcyclic)
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {f : (ι → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    ∃ i₀ : ι, ∀ x : ι → MetricGraph W, (∀ i, x i ∈ cycleCore W) → f x = x i₀ :=
  exists_dictator_on_of_finTwo (exists_two_distinct_in_cycleCore W hcyc)
    (fun _ hg_sp hg_unam => finTwo_cycleCoreDictator W hcyc hg_sp hg_unam)
    hf_sp (fun p _ => unanimous_of_surjective_isStrategyProof hf_sp hf_onto p)

/-- **Simultaneous arbitrary-cycle dictatorship** ([SchummerVohra2002], Theorem 2, strengthened to
a single shared dictator): on any finite connected non-acyclic metric graph `MetricGraph W`, there
is a single agent `i₀` who simultaneously dictates on **every** cycle `c.IsCycle` in `W.graph`. -/
theorem exists_cycleDictator_forall
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hcyc : ¬ W.graph.IsAcyclic)
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {f : (ι → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    ∃ i₀ : ι, ∀ {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle),
      ∀ x : ι → MetricGraph W, (∀ i, x i ∈ Set.range (circleMap hc)) → f x = x i₀ := by
  obtain ⟨i₀, hi₀⟩ := exists_cycleCoreDictator W hcyc hf_sp hf_onto
  exact ⟨i₀, fun hc x hx => hi₀ x fun i => range_circleMap_subset_cycleCore hc (hx i)⟩

/-- **Schummer–Vohra cycle dictatorship theorem** ([SchummerVohra2002], Theorem 2, Section 4,
p. 21 of the January 2001 author preprint; [SchummerVohra2007], §10.6, p. 263): for **any**
cycle `c.IsCycle` (not necessarily shortest) in a finite connected metric graph `MetricGraph W`,
every deterministic strategyproof and onto facility-location mechanism acts as a dictatorship on
the points of `c`. -/
theorem exists_cycleDictator
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    {v₀ : V} {c : W.graph.Walk v₀ v₀} (hc : c.IsCycle)
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {f : (ι → MetricGraph W) → MetricGraph W}
    (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_onto : Function.Surjective f) :
    ∃ i₀ : ι, ∀ x : ι → MetricGraph W,
      (∀ i, x i ∈ Set.range (circleMap hc)) → f x = x i₀ := by
  have hcyc : ¬ W.graph.IsAcyclic := fun h => h c hc
  obtain ⟨i₀, hi₀⟩ := exists_cycleDictator_forall W hcyc hf_sp hf_onto
  exact ⟨i₀, hi₀ hc⟩

end MainTheorems

end Cslib.GameTheory.FacilityLocation

