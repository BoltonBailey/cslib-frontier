/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MetricGraph/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Continuous metric graphs

Given a finite connected simple graph `G` on `V` with positive edge weights `w : Sym2 V → ℝ`,
`SimpleGraph.MetricGraph` turns `(G, w)` into a compact geodesic `MetricSpace` by gluing an edge
segment isometric to `[0, w e]` for each edge `e` of `G` at its endpoint vertices.

The discrete extended shortest-path distance `SimpleGraph.vertexDist G w u v : ℝ≥0∞` is the infimum
of `ENNReal.ofReal (SimpleGraph.walkLength w p)` over all walks `p : G.Walk u v`, returning `⊤`
when `u` and `v` are unreachable (and attained by a simple path when `V` is finite, weights are
nonnegative, and `u` and `v` are reachable). The distance on `SimpleGraph.MetricGraph W` is given
in closed form from `vertexDist` and the local edge coordinates, yielding `MetricSpace` and
`CompactSpace` instances directly.

## Main definitions

* `SimpleGraph.walkLength`: the sum of edge weights along a walk.
* `SimpleGraph.vertexDist`: the extended (`ℝ≥0∞`) shortest-path distance between vertices under
  real edge weights, returning `⊤` for unreachable pairs.
* `SimpleGraph.WeightedGraph`: a connected simple graph equipped with positive edge weights.
* `SimpleGraph.MetricGraph`: the continuous metric space realization of a `WeightedGraph`.
* `SimpleGraph.MetricGraph.vertex`: the embedding of vertices into `MetricGraph`.
* `SimpleGraph.MetricGraph.edgePoint`: the point along a dart at parameter `t : unitInterval`.
* `SimpleGraph.MetricGraph.lift`: universal property for defining functions out of `MetricGraph`.

## Main results

* `SimpleGraph.vertexDist_eq_top_iff`: `vertexDist` is `⊤` iff the endpoints are unreachable.
* `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`: shortest walks between reachable vertices
  are attained by simple paths on finite graphs with nonnegative weights.
* `SimpleGraph.MetricGraph.instMetricSpace`: `MetricGraph W` is a `MetricSpace`.
* `SimpleGraph.MetricGraph.instCompactSpace`: `MetricGraph W` is a `CompactSpace`.
* `SimpleGraph.MetricGraph.edist_vertex`, `SimpleGraph.MetricGraph.dist_vertex`: extended and
  real distances between vertices equal `vertexDist` and `(vertexDist ...).toReal`.
* `SimpleGraph.MetricGraph.dist_vertex_edgePoint`: closed-form distance from a vertex to an edge
  point.
* `SimpleGraph.MetricGraph.dist_edgePoint_edgePoint_of_edge_ne`,
  `SimpleGraph.MetricGraph.dist_edgePoint_edgePoint_same`: closed-form distances between edge
  points.
* `SimpleGraph.MetricGraph.dist_map_le_of_edgePoint_dist_le`: a map into a pseudometric space
  that is `1`-Lipschitz along every edge segment is globally `1`-Lipschitz.
-/

public section

open scoped unitInterval ENNReal

namespace SimpleGraph

universe u

section WalkLength

variable {V : Type u} {G : SimpleGraph V}

/-- The total weight of a walk, summing edge weights with multiplicity. -/
@[expose] def walkLength (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map w).sum

variable (w : Sym2 V → ℝ)

@[simp]
theorem walkLength_nil {u : V} : walkLength w (Walk.nil : G.Walk u u) = 0 := rfl

@[simp]
theorem walkLength_cons {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    walkLength w (Walk.cons h p) = w s(u, v) + walkLength w p := by
  simp [walkLength]

theorem walkLength_toWalk {u v : V} (h : G.Adj u v) : walkLength w h.toWalk = w s(u, v) := by
  simp [walkLength]

theorem walkLength_append {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    walkLength w (p.append q) = walkLength w p + walkLength w q := by
  simp [walkLength, Walk.edges_append]

theorem walkLength_reverse {u v : V} (p : G.Walk u v) :
    walkLength w p.reverse = walkLength w p := by
  simp [walkLength, Walk.edges_reverse]

theorem walkLength_nonneg {u v : V} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (p : G.Walk u v) : 0 ≤ walkLength w p := by
  induction p with
  | nil => simp
  | cons h _ ih => exact add_nonneg (hw h) ih

theorem walkLength_bypass_le {u v : V} [DecidableEq V]
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (p : G.Walk u v) :
    walkLength w p.bypass ≤ walkLength w p := by
  refine List.Sublist.sum_le_sum (p.edges_bypass_sublist_edges.map w) fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact Sym2.ind (fun _ _ h => hw h) e (p.edges_subset_edgeSet he)

end WalkLength

section VertexDist

variable {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)

/-- The extended shortest-path distance between two vertices in `G` under nonnegative edge weights
`w`, returning `⊤` when `u` and `v` are unreachable (`ENNReal.ofReal` clamps negative walk lengths
to `0`). -/
noncomputable def vertexDist (u v : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk u v, ENNReal.ofReal (walkLength w p)

variable {G w}

theorem vertexDist_le {u v : V} (p : G.Walk u v) :
    vertexDist G w u v ≤ ENNReal.ofReal (walkLength w p) :=
  iInf_le _ p

theorem le_vertexDist_iff {u v : V} {c : ℝ≥0∞} :
    c ≤ vertexDist G w u v ↔ ∀ p : G.Walk u v, c ≤ ENNReal.ofReal (walkLength w p) :=
  le_iInf_iff

/-- `vertexDist G w u v` is `⊤` if and only if `u` and `v` are unreachable in `G`. -/
theorem vertexDist_eq_top_iff (u v : V) : vertexDist G w u v = ⊤ ↔ ¬ G.Reachable u v := by
  constructor
  · intro h ⟨p⟩
    exact absurd (le_top.antisymm (h ▸ vertexDist_le p)) ENNReal.ofReal_ne_top
  · intro h
    have : IsEmpty (G.Walk u v) := ⟨fun p => h ⟨p⟩⟩
    exact iInf_of_empty _

@[simp]
theorem vertexDist_self (u : V) : vertexDist G w u u = 0 :=
  le_antisymm ((vertexDist_le Walk.nil).trans_eq (by simp)) bot_le

theorem vertexDist_adj_le {u v : V} (h : G.Adj u v) :
    vertexDist G w u v ≤ ENNReal.ofReal (w s(u, v)) :=
  (vertexDist_le h.toWalk).trans_eq (by rw [walkLength_toWalk])

theorem vertexDist_comm (u v : V) : vertexDist G w u v = vertexDist G w v u :=
  le_antisymm
    (le_iInf fun p => (vertexDist_le p.reverse).trans_eq (by rw [walkLength_reverse]))
    (le_iInf fun p => (vertexDist_le p.reverse).trans_eq (by rw [walkLength_reverse]))

theorem vertexDist_triangle {u v x : V} :
    vertexDist G w u x ≤ vertexDist G w u v + vertexDist G w v x := by
  by_cases h1 : G.Reachable u v
  · by_cases h2 : G.Reachable v x
    · have : Nonempty (G.Walk u v) := h1
      have : Nonempty (G.Walk v x) := h2
      conv_rhs => rw [vertexDist, vertexDist, ENNReal.iInf_add]
      refine le_iInf fun p => ?_
      rw [ENNReal.add_iInf]
      exact le_iInf fun q =>
        (vertexDist_le (p.append q)).trans (walkLength_append w p q ▸ ENNReal.ofReal_add_le)
    · simp [(vertexDist_eq_top_iff v x).2 h2]
  · simp [(vertexDist_eq_top_iff u v).2 h1]

/-- On a finite graph with nonnegative edge weights, every reachable pair of vertices has a
simple path achieving `vertexDist`. -/
theorem exists_isPath_walkLength_eq_vertexDist [Finite V]
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ENNReal.ofReal (walkLength w p) = vertexDist G w u v := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let f : { p : G.Walk u v // p.IsPath } → Fin (Fintype.card V) × (Fin (Fintype.card V) → V) :=
    fun p => (⟨p.val.length, p.property.length_lt⟩, fun i => p.val.getVert i)
  have hf : Function.Injective f := fun ⟨p, hp⟩ ⟨q, hq⟩ h => by
    have hlen : p.length = q.length := by simpa [f] using congrArg (·.1.val) h
    refine Subtype.ext (Walk.ext_support (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_))
    have hi' : i < Fintype.card V :=
      lt_of_lt_of_le (by simpa only [Walk.length_support] using hi) hp.length_lt
    simpa only [f, Walk.support_getElem_eq_getVert] using congrFun (congrArg Prod.snd h) ⟨i, hi'⟩
  have : Finite { p : G.Walk u v // p.IsPath } := Finite.of_injective f hf
  let : Fintype { p : G.Walk u v // p.IsPath } := Fintype.ofFinite _
  obtain ⟨p₀⟩ := hr
  have : Nonempty { p : G.Walk u v // p.IsPath } := ⟨⟨p₀.bypass, p₀.bypass_isPath⟩⟩
  obtain ⟨⟨p, hp⟩, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun q : { q : G.Walk u v // q.IsPath } => ENNReal.ofReal (walkLength w q.val))
    Finset.univ_nonempty
  refine ⟨p, hp, le_antisymm ?_ (vertexDist_le p)⟩
  exact le_iInf fun q => (hmin ⟨q.bypass, q.bypass_isPath⟩ (Finset.mem_univ _)).trans
    (ENNReal.ofReal_le_ofReal (walkLength_bypass_le w hw q))

theorem vertexDist_pos_of_ne [Finite V] (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {u v : V} (hne : u ≠ v) : 0 < vertexDist G w u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist (fun _ _ h => (hw h).le) hr
    rw [← hp, ENNReal.ofReal_pos]
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj q =>
      rw [walkLength_cons]
      linarith [hw hadj, walkLength_nonneg w (fun _ _ h => (hw h).le) q]
  · simp [(vertexDist_eq_top_iff u v).2 hr]

theorem vertexDist_eq_zero_iff [Finite V] (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    {u v : V} : vertexDist G w u v = 0 ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ vertexDist_self u⟩
  by_contra hne
  exact (vertexDist_pos_of_ne hw hne).ne' h

end VertexDist

/-- A connected simple graph equipped with positive real edge weights. -/
structure WeightedGraph (V : Type u) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Positive real edge lengths on `Sym2 V`. -/
  weight : Sym2 V → ℝ
  /-- Every edge has strictly positive length. -/
  weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight s(u, v)
  /-- The underlying graph is connected. -/
  connected : graph.Connected

namespace WeightedGraph

variable {V : Type u} (W : WeightedGraph V)

theorem weight_nonneg ⦃u v : V⦄ (h : W.graph.Adj u v) : 0 ≤ W.weight s(u, v) :=
  (W.weight_pos h).le

theorem dart_weight_pos (d : W.graph.Dart) : 0 < W.weight d.edge :=
  W.weight_pos d.adj

theorem dart_weight_nonneg (d : W.graph.Dart) : 0 ≤ W.weight d.edge :=
  (W.dart_weight_pos d).le

/-- Since a `WeightedGraph` is connected, `vertexDist` between any two vertices is finite. -/
theorem vertexDist_ne_top (u v : V) : vertexDist W.graph W.weight u v ≠ ⊤ :=
  (vertexDist_eq_top_iff u v).not.mpr (not_not.mpr (W.connected u v))

end WeightedGraph

/-! ### Raw points and equivalence relation -/

private inductive RawPoint {V : Type u} (G : SimpleGraph V) : Type u
  | vertex : V → RawPoint G
  | edge : G.Dart → unitInterval → RawPoint G

private noncomputable def RawPoint.toVertex? {V : Type u} {G : SimpleGraph V} :
    RawPoint G → Option V
  | .vertex v => some v
  | .edge d t => if t = 0 then some d.fst else if t = 1 then some d.snd else none

private theorem RawPoint.toVertex?_eq_some_iff {V : Type u} {G : SimpleGraph V}
    {p : RawPoint G} {u : V} :
    p.toVertex? = some u ↔
      p = .vertex u ∨ ∃ d, (p = .edge d 0 ∧ d.fst = u) ∨ (p = .edge d 1 ∧ d.snd = u) := by
  cases p with
  | vertex v => simp [RawPoint.toVertex?]
  | edge d t =>
    simp only [RawPoint.toVertex?, reduceCtorEq, false_or, RawPoint.edge.injEq]
    split_ifs with h0 h1
    · subst h0
      simp [eq_comm]
    · subst h1
      simp [h0, eq_comm]
    · simp [h0, h1]

private theorem RawPoint.toVertex?_eq_none_iff {V : Type u} {G : SimpleGraph V}
    {p : RawPoint G} :
    p.toVertex? = none ↔ ∃ d t, p = .edge d t ∧ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  cases p with
  | vertex v => simp [RawPoint.toVertex?]
  | edge d t =>
    simp only [RawPoint.toVertex?, RawPoint.edge.injEq, existsAndEq, true_and]
    split_ifs with h0 h1
    · subst h0
      simp
    · subst h1
      simp
    · exact iff_of_true rfl
        ⟨lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm)),
         lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))⟩

private def rawRel {V : Type u} {G : SimpleGraph V} (p q : RawPoint G) : Prop :=
  match p.toVertex?, q.toVertex? with
  | some u, some v => u = v
  | none, none =>
    ∃ d₁ t₁ d₂ t₂, p = .edge d₁ t₁ ∧ q = .edge d₂ t₂ ∧
      ((d₁ = d₂ ∧ t₁ = t₂) ∨ (d₁ = d₂.symm ∧ t₁ = unitInterval.symm t₂))
  | _, _ => False

private theorem rawRel_iff {V : Type u} {G : SimpleGraph V} {p q : RawPoint G} :
    rawRel p q ↔
      (∃ u, p.toVertex? = some u ∧ q.toVertex? = some u) ∨
      (p.toVertex? = none ∧ q.toVertex? = none ∧
        ∃ d₁ t₁ d₂ t₂, p = .edge d₁ t₁ ∧ q = .edge d₂ t₂ ∧
          ((d₁ = d₂ ∧ t₁ = t₂) ∨ (d₁ = d₂.symm ∧ t₁ = unitInterval.symm t₂))) := by
  unfold rawRel
  cases hp : p.toVertex? <;> cases hq : q.toVertex? <;> simp [eq_comm]

private theorem rawRel_equivalence {V : Type u} (G : SimpleGraph V) :
    Equivalence (rawRel (G := G)) where
  refl p := rawRel_iff.mpr <| by
    cases hp : p.toVertex? with
    | some u => exact Or.inl ⟨u, rfl, rfl⟩
    | none =>
      obtain ⟨d, t, rfl, -, -⟩ := RawPoint.toVertex?_eq_none_iff.mp hp
      exact Or.inr ⟨rfl, rfl, d, t, d, t, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  symm {p q} h := rawRel_iff.mpr <| by
    rcases rawRel_iff.mp h with ⟨u, hp, hq⟩ | ⟨hp, hq, d₁, t₁, d₂, t₂, rfl, rfl, hpair⟩
    · exact Or.inl ⟨u, hq, hp⟩
    · refine Or.inr ⟨hq, hp, d₂, t₂, d₁, t₁, rfl, rfl, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨(Dart.symm_symm _).symm, (unitInterval.symm_symm _).symm⟩
  trans {p q r} hpq hqr := rawRel_iff.mpr <| by
    rcases rawRel_iff.mp hpq with ⟨u, hp, hq⟩ | ⟨hp, hq, d₁, t₁, d₂, t₂, rfl, hq1, h12⟩ <;>
      rcases rawRel_iff.mp hqr with ⟨v, hq', hr⟩ | ⟨hq', hr, d₂', t₂', d₃, t₃, hq2, rfl, h23⟩
    · exact Or.inl ⟨u, hp, Option.some.inj (hq.symm.trans hq') ▸ hr⟩
    · exact absurd (hq.symm.trans hq') (by simp)
    · exact absurd (hq.symm.trans hq') (by simp)
    · cases hq1.symm.trans hq2
      refine Or.inr ⟨hp, hr, d₁, t₁, d₃, t₃, rfl, rfl, ?_⟩
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def rawSetoid {V : Type u} (G : SimpleGraph V) : Setoid (RawPoint G) :=
  ⟨rawRel, rawRel_equivalence G⟩

private def RawPoint.endV {V : Type u} {G : SimpleGraph V} : Bool → RawPoint G → V
  | false, .vertex v => v
  | true, .vertex v => v
  | false, .edge d _ => d.fst
  | true, .edge d _ => d.snd

private def RawPoint.endOff {V : Type u} (W : WeightedGraph V) : Bool → RawPoint W.graph → ℝ
  | false, .vertex _ => 0
  | true, .vertex _ => 0
  | false, .edge d t => (t : ℝ) * W.weight d.edge
  | true, .edge d t => (1 - (t : ℝ)) * W.weight d.edge

private theorem RawPoint.endOff_nonneg {V : Type u} (W : WeightedGraph V) (b : Bool)
    (p : RawPoint W.graph) : 0 ≤ p.endOff W b := by
  cases p with
  | vertex _ => cases b <;> exact le_rfl
  | edge d t =>
    cases b
    · exact mul_nonneg t.property.1 (W.dart_weight_nonneg d)
    · exact mul_nonneg (unitInterval.one_sub_nonneg t) (W.dart_weight_nonneg d)

private theorem RawPoint.vertexDist_endV_le {V : Type u} (W : WeightedGraph V) (a b : Bool)
    (p : RawPoint W.graph) :
    (vertexDist W.graph W.weight (p.endV a) (p.endV b)).toReal ≤ p.endOff W a + p.endOff W b := by
  cases p with
  | vertex v => cases a <;> cases b <;> simp [RawPoint.endV, RawPoint.endOff]
  | edge d t =>
    have hsum : (t : ℝ) * W.weight d.edge + (1 - (t : ℝ)) * W.weight d.edge = W.weight d.edge := by
      ring
    have hadj : (vertexDist W.graph W.weight d.fst d.snd).toReal ≤ W.weight d.edge :=
      ENNReal.toReal_le_of_le_ofReal (W.dart_weight_nonneg d) (vertexDist_adj_le d.adj)
    cases a <;> cases b
    · simpa only [RawPoint.endV, vertexDist_self, ENNReal.toReal_zero] using
        add_nonneg (RawPoint.endOff_nonneg W false (.edge d t))
          (RawPoint.endOff_nonneg W false (.edge d t))
    · simpa only [RawPoint.endV, RawPoint.endOff, hsum] using hadj
    · simpa only [RawPoint.endV, RawPoint.endOff, vertexDist_comm d.snd d.fst, add_comm, hsum]
        using hadj
    · simpa only [RawPoint.endV, vertexDist_self, ENNReal.toReal_zero] using
        add_nonneg (RawPoint.endOff_nonneg W true (.edge d t))
          (RawPoint.endOff_nonneg W true (.edge d t))

/-- The continuous metric graph associated with a finite connected edge-weighted simple graph `W`.
Points are vertices `MetricGraph.vertex v` and points along edges `MetricGraph.edgePoint d t`,
glued at shared endpoints and under dart reversal `d.symm` with `t ↦ 1 - t`. -/
def MetricGraph {V : Type u} (W : WeightedGraph V) : Type u :=
  Quotient (rawSetoid W.graph)

namespace MetricGraph

variable {V : Type u} {W : WeightedGraph V}

/-- Embed a vertex of `W` into `MetricGraph W`. -/
def vertex (v : V) : MetricGraph W :=
  Quotient.mk (rawSetoid W.graph) (.vertex v)

/-- The point on dart `d` at parameter `t : unitInterval` (`0` is `d.fst`, `1` is `d.snd`). -/
def edgePoint (d : W.graph.Dart) (t : unitInterval) : MetricGraph W :=
  Quotient.mk (rawSetoid W.graph) (.edge d t)

/-- Convenience constructor for a point on the edge `s(u, v)` at parameter `t : unitInterval`. -/
def point {u v : V} (hadj : W.graph.Adj u v) (t : unitInterval) : MetricGraph W :=
  edgePoint ⟨(u, v), hadj⟩ t

private abbrev liftRaw {α : Sort*} (fV : V → α) (fE : W.graph.Dart → unitInterval → α) :
    RawPoint W.graph → α
  | .vertex v => fV v
  | .edge d t => fE d t

private theorem lift_sound {α : Sort*} (fV : V → α) (fE : W.graph.Dart → unitInterval → α)
    (h0 : ∀ d, fE d 0 = fV d.fst) (h1 : ∀ d, fE d 1 = fV d.snd)
    (hsymm : ∀ d t, fE d.symm (unitInterval.symm t) = fE d t)
    (p q : RawPoint W.graph) (hpq : rawRel p q) :
    liftRaw fV fE p = liftRaw fV fE q := by
  rcases rawRel_iff.mp hpq with ⟨u, hp, hq⟩ | ⟨-, -, d₁, t₁, d₂, t₂, rfl, rfl, hpair⟩
  · have eval_some {r : RawPoint W.graph} (hr : r.toVertex? = some u) : liftRaw fV fE r = fV u := by
      rcases RawPoint.toVertex?_eq_some_iff.mp hr with rfl | ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [rfl, h0 d, h1 d]
    exact (eval_some hp).trans (eval_some hq).symm
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, hsymm d₂ t₂]

/-- Universal property of `MetricGraph W`: a map out of vertices and darts that agrees at
endpoints and under dart reversal descends to `MetricGraph W`. -/
def lift {α : Sort*} (fV : V → α) (fE : W.graph.Dart → unitInterval → α)
    (h0 : ∀ d, fE d 0 = fV d.fst) (h1 : ∀ d, fE d 1 = fV d.snd)
    (hsymm : ∀ d t, fE d.symm (unitInterval.symm t) = fE d t) :
    MetricGraph W → α :=
  Quotient.lift (liftRaw fV fE) (lift_sound fV fE h0 h1 hsymm)

@[simp]
theorem lift_vertex {α : Sort*} (fV : V → α) (fE : W.graph.Dart → unitInterval → α)
    (h0 : ∀ d, fE d 0 = fV d.fst) (h1 : ∀ d, fE d 1 = fV d.snd)
    (hsymm : ∀ d t, fE d.symm (unitInterval.symm t) = fE d t) (v : V) :
    lift fV fE h0 h1 hsymm (vertex v) = fV v := by
  unfold lift vertex
  rfl

@[simp]
theorem lift_edgePoint {α : Sort*} (fV : V → α) (fE : W.graph.Dart → unitInterval → α)
    (h0 : ∀ d, fE d 0 = fV d.fst) (h1 : ∀ d, fE d 1 = fV d.snd)
    (hsymm : ∀ d t, fE d.symm (unitInterval.symm t) = fE d t)
    (d : W.graph.Dart) (t : unitInterval) :
    lift fV fE h0 h1 hsymm (edgePoint d t) = fE d t := by
  unfold lift edgePoint
  rfl

@[simp]
theorem edgePoint_zero (d : W.graph.Dart) : edgePoint d 0 = (vertex d.fst : MetricGraph W) :=
  Quotient.sound (show rawRel _ _ by simp [rawRel, RawPoint.toVertex?])

@[simp]
theorem edgePoint_one (d : W.graph.Dart) : edgePoint d 1 = (vertex d.snd : MetricGraph W) :=
  Quotient.sound (show rawRel _ _ by simp [rawRel, RawPoint.toVertex?])

theorem edgePoint_symm (d : W.graph.Dart) (t : unitInterval) :
    edgePoint d.symm (unitInterval.symm t) = (edgePoint d t : MetricGraph W) := by
  refine Quotient.sound (rawRel_iff.mpr ?_)
  by_cases ht0 : t = 0
  · subst ht0
    exact Or.inl ⟨d.fst, by simp [RawPoint.toVertex?]⟩
  · by_cases ht1 : t = 1
    · subst ht1
      exact Or.inl ⟨d.snd, by simp [RawPoint.toVertex?]⟩
    · exact Or.inr ⟨by simp [RawPoint.toVertex?, ht0, ht1], by simp [RawPoint.toVertex?, ht0, ht1],
        d.symm, unitInterval.symm t, d, t, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem edgePoint_symm' (d : W.graph.Dart) (t : unitInterval) :
    edgePoint d (unitInterval.symm t) = (edgePoint d.symm t : MetricGraph W) := by
  rw [← edgePoint_symm d.symm t, Dart.symm_symm]

@[elab_as_elim]
theorem ind {motive : MetricGraph W → Prop}
    (vertex : ∀ v, motive (vertex v))
    (edgePoint : ∀ d (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → motive (edgePoint d t))
    (x : MetricGraph W) : motive x :=
  Quotient.ind (fun p => by
    cases hp : p.toVertex? with
    | some u =>
      rcases RawPoint.toVertex?_eq_some_iff.mp hp with rfl | ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact vertex u
      · change motive (MetricGraph.edgePoint d 0)
        simpa only [edgePoint_zero] using vertex d.fst
      · change motive (MetricGraph.edgePoint d 1)
        simpa only [edgePoint_one] using vertex d.snd
    | none =>
      obtain ⟨d, t, rfl, h0, h1⟩ := RawPoint.toVertex?_eq_none_iff.mp hp
      exact edgePoint d t h0 h1) x

theorem ind_simple {motive : MetricGraph W → Prop}
    (vertex : ∀ v, motive (vertex v))
    (edgePoint : ∀ d (t : unitInterval), motive (edgePoint d t))
    (x : MetricGraph W) : motive x :=
  ind vertex (fun d t _ _ => edgePoint d t) x

instance : Nonempty (MetricGraph W) :=
  ⟨vertex W.connected.nonempty.some⟩

theorem vertex_injective : Function.Injective (vertex (W := W)) := fun u v h => by
  have hrel : rawRel (.vertex u : RawPoint W.graph) (.vertex v) := Quotient.exact h
  simpa [rawRel, RawPoint.toVertex?] using hrel

@[simp]
theorem vertex_inj {u v : V} : (vertex u : MetricGraph W) = vertex v ↔ u = v :=
  vertex_injective.eq_iff

theorem edgePoint_eq_vertex_iff {d : W.graph.Dart} {t : unitInterval} {v : V} :
    (edgePoint d t : MetricGraph W) = vertex v ↔ (t = 0 ∧ v = d.fst) ∨ (t = 1 ∧ v = d.snd) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases rawRel_iff.mp (Quotient.exact h) with ⟨u, hp, hq⟩ | ⟨-, hq, -⟩
    · simp only [RawPoint.toVertex?, Option.some.injEq] at hq
      subst hq
      rcases RawPoint.toVertex?_eq_some_iff.mp hp with h | ⟨_, ⟨h, h1⟩ | ⟨h, h1⟩⟩ <;> cases h
      exacts [Or.inl ⟨rfl, h1.symm⟩, Or.inr ⟨rfl, h1.symm⟩]
    · simp [RawPoint.toVertex?] at hq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [edgePoint_zero d, edgePoint_one d]

theorem edgePoint_eq_edgePoint_iff {d₁ d₂ : W.graph.Dart} {t₁ t₂ : unitInterval} :
    (edgePoint d₁ t₁ : MetricGraph W) = edgePoint d₂ t₂ ↔
      (t₁ = 0 ∧ (t₂ = 0 ∧ d₁.fst = d₂.fst ∨ t₂ = 1 ∧ d₁.fst = d₂.snd)) ∨
      (t₁ = 1 ∧ (t₂ = 0 ∧ d₁.snd = d₂.fst ∨ t₂ = 1 ∧ d₁.snd = d₂.snd)) ∨
      (0 < (t₁ : ℝ) ∧ (t₁ : ℝ) < 1 ∧ 0 < (t₂ : ℝ) ∧ (t₂ : ℝ) < 1 ∧
        ((d₁ = d₂ ∧ t₁ = t₂) ∨ (d₁ = d₂.symm ∧ t₁ = unitInterval.symm t₂))) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases rawRel_iff.mp (Quotient.exact h) with ⟨u, hp, hq⟩ | ⟨hp, hq, _, _, _, _, ha, hb, hpair⟩
    · rcases RawPoint.toVertex?_eq_some_iff.mp hp with h | ⟨_, ⟨h, hu⟩ | ⟨h, hu⟩⟩
      · cases h
      · cases h
        rw [edgePoint_zero, eq_comm, edgePoint_eq_vertex_iff] at h
        exact Or.inl ⟨rfl, h⟩
      · cases h
        rw [edgePoint_one, eq_comm, edgePoint_eq_vertex_iff] at h
        exact Or.inr (Or.inl ⟨rfl, h⟩)
    · cases ha
      cases hb
      obtain ⟨_, _, h1, h10, h11⟩ := RawPoint.toVertex?_eq_none_iff.mp hp
      obtain ⟨_, _, h2, h20, h21⟩ := RawPoint.toVertex?_eq_none_iff.mp hq
      cases h1
      cases h2
      exact Or.inr (Or.inr ⟨h10, h11, h20, h21, hpair⟩)
  · rintro (⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ |
      ⟨_, _, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      first | simp [h] | rfl | exact edgePoint_symm d₂ t₂

theorem edgePoint_injective (d : W.graph.Dart) :
    Function.Injective (edgePoint d : unitInterval → MetricGraph W) := by
  intro t₁ t₂ h
  rcases edgePoint_eq_edgePoint_iff.mp h with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, hd⟩⟩ |
      ⟨rfl, ⟨rfl, hd⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨hsym, _⟩⟩
  · rfl
  · exact absurd hd d.fst_ne_snd
  · exact absurd hd d.snd_ne_fst
  · rfl
  · rfl
  · exact absurd hsym.symm d.symm_ne

/-! ### Geodesic distance on raw points -/

private noncomputable def viaEndpoints (W : WeightedGraph V) (p q : RawPoint W.graph) : ℝ :=
  let vd u v := (vertexDist W.graph W.weight u v).toReal
  min
    (min (p.endOff W false + vd (p.endV false) (q.endV false) + q.endOff W false)
         (p.endOff W false + vd (p.endV false) (q.endV true) + q.endOff W true))
    (min (p.endOff W true + vd (p.endV true) (q.endV false) + q.endOff W false)
         (p.endOff W true + vd (p.endV true) (q.endV true) + q.endOff W true))

private theorem viaEndpoints_le (W : WeightedGraph V) (p q : RawPoint W.graph) (a b : Bool) :
    viaEndpoints W p q ≤
      p.endOff W a + (vertexDist W.graph W.weight (p.endV a) (q.endV b)).toReal + q.endOff W b := by
  cases a <;> cases b <;> simp only [viaEndpoints]
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem viaEndpoints_nonneg (W : WeightedGraph V) (p q : RawPoint W.graph) :
    0 ≤ viaEndpoints W p q := by
  simp only [viaEndpoints, le_min_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    exact add_nonneg (add_nonneg (RawPoint.endOff_nonneg W _ p) ENNReal.toReal_nonneg)
      (RawPoint.endOff_nonneg W _ q)

private theorem viaEndpoints_comm (W : WeightedGraph V) (p q : RawPoint W.graph) :
    viaEndpoints W p q = viaEndpoints W q p := by
  have swap (a b : Bool) :
      p.endOff W a + (vertexDist W.graph W.weight (p.endV a) (q.endV b)).toReal + q.endOff W b =
      q.endOff W b + (vertexDist W.graph W.weight (q.endV b) (p.endV a)).toReal + p.endOff W a := by
    rw [vertexDist_comm]
    ring
  simp only [viaEndpoints, swap]
  ac_rfl

private theorem viaEndpoints_le_branch_add_branch (W : WeightedGraph V)
    (p q r : RawPoint W.graph) (a b c e : Bool) :
    viaEndpoints W p r ≤
      (p.endOff W a + (vertexDist W.graph W.weight (p.endV a) (q.endV b)).toReal + q.endOff W b) +
      (q.endOff W c + (vertexDist W.graph W.weight (q.endV c) (r.endV e)).toReal +
        r.endOff W e) := by
  refine (viaEndpoints_le W p r a e).trans ?_
  have hne := W.vertexDist_ne_top
  have htri (u v x : V) :
      (vertexDist W.graph W.weight u x).toReal ≤
        (vertexDist W.graph W.weight u v).toReal + (vertexDist W.graph W.weight v x).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne u v, hne v x⟩)
      vertexDist_triangle).trans_eq (ENNReal.toReal_add (hne u v) (hne v x))
  linarith [htri (p.endV a) (q.endV b) (r.endV e), htri (q.endV b) (q.endV c) (r.endV e),
    RawPoint.vertexDist_endV_le W b c q]

open Classical in
private noncomputable def directDist (W : WeightedGraph V)
    (d₁ d₂ : W.graph.Dart) (t₁ t₂ : unitInterval) : ℝ :=
  if d₁ = d₂ then |(t₁ : ℝ) - t₂| * W.weight d₁.edge
  else |(t₁ : ℝ) - (1 - t₂)| * W.weight d₁.edge

open Classical in
private noncomputable def edgeCoord {G : SimpleGraph V} (d₀ d : G.Dart) (t : unitInterval) : ℝ :=
  if d = d₀ then (t : ℝ) else 1 - t

private theorem directDist_eq_abs (W : WeightedGraph V) {d₀ d₁ d₂ : W.graph.Dart}
    (h1 : d₁.edge = d₀.edge) (h2 : d₂.edge = d₀.edge) (t₁ t₂ : unitInterval) :
    directDist W d₁ d₂ t₁ t₂ = |edgeCoord d₀ d₁ t₁ - edgeCoord d₀ d₂ t₂| * W.weight d₀.edge := by
  classical
  have hne : d₀.symm ≠ d₀ := d₀.symm_ne
  have hne' : d₀ ≠ d₀.symm := hne.symm
  rcases (dart_edge_eq_iff d₁ d₀).mp h1 with h1 | h1 <;>
    rcases (dart_edge_eq_iff d₂ d₀).mp h2 with h2 | h2 <;>
    subst h1 h2 <;>
    simp only [directDist, edgeCoord, ↓reduceIte, hne, hne', Dart.edge_symm] <;>
    rw [abs_sub_comm] <;>
    congr 2 <;>
    ring

private theorem directDist_self (W : WeightedGraph V) (d : W.graph.Dart) (t : unitInterval) :
    directDist W d d t t = 0 := by
  simp [directDist]

private theorem directDist_nonneg (W : WeightedGraph V) (d₁ d₂ : W.graph.Dart)
    (t₁ t₂ : unitInterval) : 0 ≤ directDist W d₁ d₂ t₁ t₂ := by
  unfold directDist
  split_ifs <;> exact mul_nonneg (abs_nonneg _) (W.dart_weight_nonneg d₁)

private theorem directDist_comm (W : WeightedGraph V) {d₁ d₂ : W.graph.Dart}
    (he : d₁.edge = d₂.edge) (t₁ t₂ : unitInterval) :
    directDist W d₁ d₂ t₁ t₂ = directDist W d₂ d₁ t₂ t₁ := by
  rw [directDist_eq_abs W he rfl, directDist_eq_abs W rfl he, abs_sub_comm]

private theorem directDist_triangle (W : WeightedGraph V) {d₁ d₂ d₃ : W.graph.Dart}
    (h12 : d₁.edge = d₂.edge) (h23 : d₂.edge = d₃.edge) (t₁ t₂ t₃ : unitInterval) :
    directDist W d₁ d₃ t₁ t₃ ≤ directDist W d₁ d₂ t₁ t₂ + directDist W d₂ d₃ t₂ t₃ := by
  rw [directDist_eq_abs W h12 h23.symm, directDist_eq_abs W h12 rfl,
    directDist_eq_abs W rfl h23.symm, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (W.dart_weight_nonneg d₂)

open Classical in
private theorem endOff_le_directDist_add_endOff (W : WeightedGraph V)
    {d₁ d₂ : W.graph.Dart} (he : d₁.edge = d₂.edge) (t₁ t₂ : unitInterval) (b : Bool) :
    (RawPoint.edge d₁ t₁).endOff W (if d₁ = d₂ then b else !b) ≤
      directDist W d₁ d₂ t₁ t₂ + (RawPoint.edge d₂ t₂).endOff W b ∧
    (RawPoint.edge d₁ t₁).endV (if d₁ = d₂ then b else !b) = (RawPoint.edge d₂ t₂).endV b := by
  classical
  have hdir := directDist_eq_abs W he rfl t₁ t₂
  rcases (dart_edge_eq_iff d₁ d₂).mp he with rfl | rfl <;>
    simp only [↓reduceIte, Dart.symm_ne, hdir, edgeCoord] <;>
    cases b <;> refine ⟨?_, rfl⟩ <;>
    simp only [Bool.not_false, Bool.not_true, RawPoint.endOff, Dart.edge_symm, ← add_mul] <;>
    exact mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self ((t₁ : ℝ) - t₂), neg_le_abs ((t₁ : ℝ) - t₂),
        le_abs_self (1 - (t₁ : ℝ) - t₂), neg_le_abs (1 - (t₁ : ℝ) - t₂)])
      (W.dart_weight_nonneg _)

open Classical in
private noncomputable def rawDist (W : WeightedGraph V) :
    RawPoint W.graph → RawPoint W.graph → ℝ
  | .edge d₁ t₁, .edge d₂ t₂ =>
    if d₁.edge = d₂.edge then
      min (directDist W d₁ d₂ t₁ t₂) (viaEndpoints W (.edge d₁ t₁) (.edge d₂ t₂))
    else
      viaEndpoints W (.edge d₁ t₁) (.edge d₂ t₂)
  | p, q => viaEndpoints W p q

private theorem rawDist_le_viaEndpoints (W : WeightedGraph V) (p q : RawPoint W.graph) :
    rawDist W p q ≤ viaEndpoints W p q := by
  cases p <;> cases q <;> simp only [rawDist]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · split_ifs
    · exact min_le_right _ _
    · exact le_rfl

private theorem rawDist_cases (W : WeightedGraph V) (p q : RawPoint W.graph) :
    rawDist W p q = viaEndpoints W p q ∨ ∃ d₁ t₁ d₂ t₂, p = .edge d₁ t₁ ∧ q = .edge d₂ t₂ ∧
      d₁.edge = d₂.edge ∧ rawDist W p q = directDist W d₁ d₂ t₁ t₂ := by
  cases p <;> cases q <;> simp only [rawDist, true_or]
  split_ifs with he
  · rcases min_choice (directDist W _ _ _ _) (viaEndpoints W _ _) with h | h
    · exact Or.inr ⟨_, _, _, _, rfl, rfl, he, h⟩
    · exact Or.inl h
  · exact Or.inl rfl

private theorem rawDist_le_directDist (W : WeightedGraph V) {d₁ d₂ : W.graph.Dart}
    (he : d₁.edge = d₂.edge) (t₁ t₂ : unitInterval) :
    rawDist W (.edge d₁ t₁) (.edge d₂ t₂) ≤ directDist W d₁ d₂ t₁ t₂ := by
  rw [rawDist, ite_eq_left he]
  exact min_le_left _ _

private theorem rawDist_self (W : WeightedGraph V) (p : RawPoint W.graph) :
    rawDist W p p = 0 := by
  classical
  cases p with
  | vertex v =>
    simp only [rawDist, viaEndpoints, RawPoint.endOff, RawPoint.endV,
      vertexDist_self, ENNReal.toReal_zero, add_zero, min_self]
  | edge d t =>
    simp only [rawDist, ↓reduceIte, directDist_self]
    exact min_eq_left (viaEndpoints_nonneg W _ _)

private theorem rawDist_comm (W : WeightedGraph V) (p q : RawPoint W.graph) :
    rawDist W p q = rawDist W q p := by
  classical
  cases p with
  | vertex u => cases q <;> exact viaEndpoints_comm W _ _
  | edge d₁ t₁ =>
    cases q with
    | vertex v => exact viaEndpoints_comm W _ _
    | edge d₂ t₂ =>
      simp only [rawDist]
      by_cases he : d₁.edge = d₂.edge
      · have he' : d₂.edge = d₁.edge := he.symm
        rw [ite_eq_left he, ite_eq_left he', directDist_comm W he, viaEndpoints_comm W]
      · have he' : d₂.edge ≠ d₁.edge := fun h => he h.symm
        rw [ite_eq_right he, ite_eq_right he', viaEndpoints_comm W]

private theorem rawDist_nonneg (W : WeightedGraph V) (p q : RawPoint W.graph) :
    0 ≤ rawDist W p q := by
  rcases rawDist_cases W p q with h | ⟨_, _, _, _, -, -, -, h⟩ <;> rw [h]
  exacts [viaEndpoints_nonneg W _ _, directDist_nonneg W _ _ _ _]

private theorem exists_min_bool_eq (f : Bool → ℝ) : ∃ b, min (f false) (f true) = f b :=
  (min_choice (f false) (f true)).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩

private theorem viaEndpoints_case (W : WeightedGraph V) (p q : RawPoint W.graph) :
    ∃ a b : Bool, viaEndpoints W p q =
      p.endOff W a + (vertexDist W.graph W.weight (p.endV a) (q.endV b)).toReal + q.endOff W b := by
  let g : Bool → Bool → ℝ := fun a b =>
    p.endOff W a + (vertexDist W.graph W.weight (p.endV a) (q.endV b)).toReal + q.endOff W b
  change ∃ a b, min (min (g false false) (g false true)) (min (g true false) (g true true)) = g a b
  obtain ⟨a, ha⟩ := exists_min_bool_eq fun a => min (g a false) (g a true)
  obtain ⟨b, hb⟩ := exists_min_bool_eq (g a)
  exact ⟨a, b, ha.trans hb⟩

private theorem rawDist_triangle (W : WeightedGraph V) (p q r : RawPoint W.graph) :
    rawDist W p r ≤ rawDist W p q + rawDist W q r := by
  classical
  have hvv : viaEndpoints W p r ≤ viaEndpoints W p q + viaEndpoints W q r := by
    obtain ⟨a, b, hab⟩ := viaEndpoints_case W p q
    obtain ⟨c, e, hce⟩ := viaEndpoints_case W q r
    rw [hab, hce]
    exact viaEndpoints_le_branch_add_branch W p q r a b c e
  have hdv : ∀ (r : RawPoint W.graph) d₁ t₁ d₂ t₂, d₁.edge = d₂.edge →
      viaEndpoints W (.edge d₁ t₁) r ≤
        directDist W d₁ d₂ t₁ t₂ + viaEndpoints W (.edge d₂ t₂) r := by
    intro r d₁ t₁ d₂ t₂ he
    obtain ⟨c, e, hce⟩ := viaEndpoints_case W (.edge d₂ t₂) r
    rw [hce]
    obtain ⟨hoff, hv⟩ := endOff_le_directDist_add_endOff W he t₁ t₂ c
    have hle := viaEndpoints_le W (.edge d₁ t₁) r (if d₁ = d₂ then c else !c) e
    rw [hv] at hle
    linarith
  have hvd : ∀ (p : RawPoint W.graph) d₂ t₂ d₃ t₃, d₂.edge = d₃.edge →
      viaEndpoints W p (.edge d₃ t₃) ≤
        viaEndpoints W p (.edge d₂ t₂) + directDist W d₂ d₃ t₂ t₃ := by
    intro p d₂ t₂ d₃ t₃ he
    rw [viaEndpoints_comm W p (.edge d₃ t₃), viaEndpoints_comm W p (.edge d₂ t₂), add_comm,
      directDist_comm W he]
    exact hdv p d₃ t₃ d₂ t₂ he.symm
  rcases rawDist_cases W q r with h2 | ⟨d₂, t₂, d₃, t₃, rfl, rfl, he23, h2⟩
  · rcases rawDist_cases W p q with h1 | ⟨d₁, t₁, d₂, t₂, rfl, rfl, he12, h1⟩ <;> rw [h1, h2]
    · exact (rawDist_le_viaEndpoints W _ _).trans hvv
    · exact (rawDist_le_viaEndpoints W _ _).trans (hdv _ _ _ _ _ he12)
  · rcases rawDist_cases W p (.edge d₂ t₂) with h1 | ⟨d₁, t₁, d₂', t₂', rfl, ⟨⟩, he12, h1⟩ <;>
      rw [h1, h2]
    · exact (rawDist_le_viaEndpoints W _ _).trans (hvd p _ _ _ _ he23)
    · exact (rawDist_le_directDist W (he12.trans he23) _ _).trans
        (directDist_triangle W he12 he23 _ _ _)

private theorem rawDist_eq_zero_of_rel (W : WeightedGraph V) {p q : RawPoint W.graph}
    (h : rawRel p q) : rawDist W p q = 0 := by
  classical
  refine le_antisymm ?_ (rawDist_nonneg W p q)
  rcases rawRel_iff.mp h with ⟨u, hp, hq⟩ | ⟨-, -, d₁, t₁, d₂, t₂, rfl, rfl, hpair⟩
  · have end_of_some {r : RawPoint W.graph} (hr : r.toVertex? = some u) :
        ∃ b : Bool, r.endV b = u ∧ r.endOff W b = 0 := by
      rcases RawPoint.toVertex?_eq_some_iff.mp hr with rfl | ⟨d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [⟨false, rfl, rfl⟩, ⟨false, rfl, by simp [RawPoint.endOff]⟩,
        ⟨true, rfl, by simp [RawPoint.endOff]⟩]
    obtain ⟨bp, hvp, hop⟩ := end_of_some hp
    obtain ⟨bq, hvq, hoq⟩ := end_of_some hq
    refine (rawDist_le_viaEndpoints W p q).trans ((viaEndpoints_le W p q bp bq).trans ?_)
    simp [hvp, hvq, hop, hoq]
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (rawDist_self W _).le
    · refine (rawDist_le_directDist W (Dart.edge_symm d₂) _ _).trans ?_
      simp [directDist, Dart.symm_ne]

private theorem rawDist_well_defined (W : WeightedGraph V) {p₁ p₂ q₁ q₂ : RawPoint W.graph}
    (hp : rawRel p₁ p₂) (hq : rawRel q₁ q₂) : rawDist W p₁ q₁ = rawDist W p₂ q₂ := by
  have d12 := rawDist_eq_zero_of_rel W hp
  have d34 := rawDist_eq_zero_of_rel W hq
  linarith [rawDist_triangle W p₁ p₂ q₁, rawDist_triangle W p₂ q₂ q₁,
    rawDist_triangle W p₂ p₁ q₂, rawDist_triangle W p₁ q₁ q₂,
    rawDist_comm W p₁ p₂, rawDist_comm W q₁ q₂]

private theorem rel_of_rawDist_eq_zero [Finite V] (W : WeightedGraph V)
    {p q : RawPoint W.graph} (h : rawDist W p q = 0) : rawRel p q := by
  classical
  rcases rawDist_cases W p q with h' | ⟨d₁, t₁, d₂, t₂, rfl, rfl, he, h'⟩
  · obtain ⟨ba, bb, hba⟩ := viaEndpoints_case W p q
    rw [h', hba] at h
    have h1 : p.endOff W ba = 0 := by
      linarith [RawPoint.endOff_nonneg W ba p, RawPoint.endOff_nonneg W bb q, ENNReal.toReal_nonneg
        (a := vertexDist W.graph W.weight (p.endV ba) (q.endV bb))]
    have h3 : q.endOff W bb = 0 := by
      linarith [RawPoint.endOff_nonneg W ba p, RawPoint.endOff_nonneg W bb q, ENNReal.toReal_nonneg
        (a := vertexDist W.graph W.weight (p.endV ba) (q.endV bb))]
    have h2 : (vertexDist W.graph W.weight (p.endV ba) (q.endV bb)).toReal = 0 := by linarith
    have heqV : p.endV ba = q.endV bb :=
      (vertexDist_eq_zero_iff W.weight_pos).mp
        (((ENNReal.toReal_eq_zero_iff _).mp h2).resolve_right (W.vertexDist_ne_top _ _))
    have toVertex_of_endOff (r : RawPoint W.graph) (br : Bool) (hbr : r.endOff W br = 0) :
        r.toVertex? = some (r.endV br) := by
      cases r with
      | vertex v => cases br <;> rfl
      | edge d t =>
        cases br <;>
          simp only [RawPoint.endOff, mul_eq_zero, (W.dart_weight_pos d).ne', or_false] at hbr
        · simp [RawPoint.toVertex?, RawPoint.endV, (Subtype.ext hbr : t = 0)]
        · simp [RawPoint.toVertex?, RawPoint.endV, (Subtype.ext (sub_eq_zero.mp hbr).symm : t = 1)]
    exact rawRel_iff.mpr (Or.inl ⟨_, toVertex_of_endOff p ba h1, heqV ▸ toVertex_of_endOff q bb h3⟩)
  · rw [h', directDist_eq_abs W he rfl, mul_eq_zero, abs_eq_zero, sub_eq_zero] at h
    have hc := h.resolve_right (W.dart_weight_pos d₂).ne'
    rcases (dart_edge_eq_iff d₁ d₂).mp he with rfl | rfl
    · simp only [edgeCoord, ↓reduceIte] at hc
      exact (Subtype.ext hc : t₁ = t₂) ▸ (rawRel_equivalence W.graph).refl _
    · simp only [edgeCoord, Dart.symm_ne, ↓reduceIte] at hc
      have ht : t₁ = unitInterval.symm t₂ := Subtype.ext (by linarith [unitInterval.coe_symm_eq t₂])
      exact ht ▸ Quotient.exact (edgePoint_symm d₂ t₂)

/-- Geodesic distance on `MetricGraph W`. -/
noncomputable def metricDist (W : WeightedGraph V) : MetricGraph W → MetricGraph W → ℝ :=
  Quotient.lift₂ (rawDist W) fun _ _ _ _ hp hq => rawDist_well_defined W hp hq

noncomputable instance instMetricSpace [Finite V] : MetricSpace (MetricGraph W) where
  dist := metricDist W
  dist_self := by exact Quotient.ind (rawDist_self W)
  dist_comm := by exact Quotient.ind₂ (rawDist_comm W)
  dist_triangle := by exact Quotient.ind₂ fun p q => Quotient.ind (rawDist_triangle W p q)
  eq_of_dist_eq_zero {x y} := by
    refine Quotient.inductionOn₂ x y fun p q h => Quotient.sound ?_
    exact rel_of_rawDist_eq_zero W h

/-! ### Closed-form distance formulas -/

@[simp]
theorem dist_vertex [Finite V] (u v : V) :
    dist (vertex u : MetricGraph W) (vertex v) = (vertexDist W.graph W.weight u v).toReal := by
  change metricDist W _ _ = _
  dsimp only [vertex, metricDist]
  rw [Quotient.lift₂_mk]
  simp [rawDist, viaEndpoints, RawPoint.endOff, RawPoint.endV]

@[simp]
theorem edist_vertex [Finite V] (u v : V) :
    edist (vertex u : MetricGraph W) (vertex v) = vertexDist W.graph W.weight u v := by
  rw [edist_dist, dist_vertex, ENNReal.ofReal_toReal (W.vertexDist_ne_top u v)]

theorem dist_vertex_edgePoint [Finite V] (u : V) (d : W.graph.Dart) (t : unitInterval) :
    dist (vertex u : MetricGraph W) (edgePoint d t) =
      min ((vertexDist W.graph W.weight u d.fst).toReal + (t : ℝ) * W.weight d.edge)
          ((vertexDist W.graph W.weight u d.snd).toReal + (1 - (t : ℝ)) * W.weight d.edge) := by
  change metricDist W _ _ = _
  dsimp only [vertex, edgePoint, metricDist]
  rw [Quotient.lift₂_mk]
  simp [rawDist, viaEndpoints, RawPoint.endOff, RawPoint.endV, min_self]

theorem dist_edgePoint_vertex [Finite V] (d : W.graph.Dart) (t : unitInterval) (u : V) :
    dist (edgePoint d t : MetricGraph W) (vertex u) =
      min ((t : ℝ) * W.weight d.edge + (vertexDist W.graph W.weight d.fst u).toReal)
          ((1 - (t : ℝ)) * W.weight d.edge + (vertexDist W.graph W.weight d.snd u).toReal) := by
  rw [dist_comm, dist_vertex_edgePoint]
  simp [vertexDist_comm, add_comm]

theorem dist_edgePoint_self_le [Finite V] (d : W.graph.Dart) (s t : unitInterval) :
    dist (edgePoint d s : MetricGraph W) (edgePoint d t) ≤ W.weight d.edge * |(s : ℝ) - t| := by
  classical
  change metricDist W _ _ ≤ _
  dsimp only [edgePoint, metricDist]
  rw [Quotient.lift₂_mk]
  simp only [rawDist, ↓reduceIte, directDist]
  refine (min_le_left _ _).trans ?_
  rw [mul_comm]

theorem dist_edgePoint_edgePoint_of_edge_ne [Finite V] {d₁ d₂ : W.graph.Dart}
    (hne : d₁.edge ≠ d₂.edge) (t₁ t₂ : unitInterval) :
    dist (edgePoint d₁ t₁ : MetricGraph W) (edgePoint d₂ t₂) =
      min
        (min ((t₁ : ℝ) * W.weight d₁.edge + (vertexDist W.graph W.weight d₁.fst d₂.fst).toReal +
                (t₂ : ℝ) * W.weight d₂.edge)
             ((t₁ : ℝ) * W.weight d₁.edge + (vertexDist W.graph W.weight d₁.fst d₂.snd).toReal +
                (1 - (t₂ : ℝ)) * W.weight d₂.edge))
        (min ((1 - (t₁ : ℝ)) * W.weight d₁.edge +
                (vertexDist W.graph W.weight d₁.snd d₂.fst).toReal +
                (t₂ : ℝ) * W.weight d₂.edge)
             ((1 - (t₁ : ℝ)) * W.weight d₁.edge +
                (vertexDist W.graph W.weight d₁.snd d₂.snd).toReal +
                (1 - (t₂ : ℝ)) * W.weight d₂.edge)) := by
  classical
  change metricDist W _ _ = _
  dsimp only [edgePoint, metricDist]
  rw [Quotient.lift₂_mk]
  simp [rawDist, hne, viaEndpoints, RawPoint.endOff, RawPoint.endV]

theorem dist_edgePoint_edgePoint_same [Finite V] (d : W.graph.Dart) (s t : unitInterval) :
    dist (edgePoint d s : MetricGraph W) (edgePoint d t) =
      min (|(s : ℝ) - t| * W.weight d.edge)
        (min
          (min ((s : ℝ) * W.weight d.edge + (vertexDist W.graph W.weight d.fst d.fst).toReal +
                  (t : ℝ) * W.weight d.edge)
               ((s : ℝ) * W.weight d.edge + (vertexDist W.graph W.weight d.fst d.snd).toReal +
                  (1 - (t : ℝ)) * W.weight d.edge))
          (min ((1 - (s : ℝ)) * W.weight d.edge + (vertexDist W.graph W.weight d.snd d.fst).toReal +
                  (t : ℝ) * W.weight d.edge)
               ((1 - (s : ℝ)) * W.weight d.edge + (vertexDist W.graph W.weight d.snd d.snd).toReal +
                  (1 - (t : ℝ)) * W.weight d.edge))) := by
  classical
  change metricDist W _ _ = _
  dsimp only [edgePoint, metricDist]
  rw [Quotient.lift₂_mk]
  simp [rawDist, directDist, viaEndpoints, RawPoint.endOff, RawPoint.endV]

theorem dist_edgePoint_eq_direct_of_vertexDist_eq [Finite V] {d : W.graph.Dart}
    (hd : vertexDist W.graph W.weight d.fst d.snd = ENNReal.ofReal (W.weight d.edge))
    (s t : unitInterval) :
    dist (edgePoint d s : MetricGraph W) (edgePoint d t) = W.weight d.edge * |(s : ℝ) - t| := by
  have hw := W.dart_weight_nonneg d
  rw [dist_edgePoint_edgePoint_same, vertexDist_self, vertexDist_self, ENNReal.toReal_zero,
    vertexDist_comm d.snd d.fst, hd, ENNReal.toReal_ofReal hw, mul_comm (W.weight d.edge),
    min_eq_left_iff]
  have hbound : ∀ c : ℝ, -c ≤ (s : ℝ) - t → (s : ℝ) - t ≤ c →
      |(s : ℝ) - t| * W.weight d.edge ≤ c * W.weight d.edge := fun _ h1 h2 =>
    mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h1, h2⟩) hw
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have ht1 := t.property.2
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (hbound ((s : ℝ) + t) (by linarith) (by linarith)).trans_eq (by ring)
  · exact (hbound ((s : ℝ) + 1 + (1 - t)) (by linarith) (by linarith)).trans_eq (by ring)
  · exact (hbound ((1 - (s : ℝ)) + 1 + t) (by linarith) (by linarith)).trans_eq (by ring)
  · exact (hbound ((1 - (s : ℝ)) + (1 - t)) (by linarith) (by linarith)).trans_eq (by ring)

/-! ### Continuity and compactness -/

theorem continuous_edgePoint [Finite V] (d : W.graph.Dart) :
    Continuous (edgePoint d : unitInterval → MetricGraph W) := by
  refine Metric.continuous_iff.mpr fun s ε hε => ?_
  have hw := W.dart_weight_pos d
  refine ⟨ε / W.weight d.edge, div_pos hε hw, fun t ht => ?_⟩
  refine (dist_edgePoint_self_le d t s).trans_lt ?_
  rw [Subtype.dist_eq, Real.dist_eq] at ht
  calc W.weight d.edge * |(t : ℝ) - s|
      < W.weight d.edge * (ε / W.weight d.edge) := mul_lt_mul_of_pos_left ht hw
    _ = ε := mul_div_cancel₀ ε hw.ne'

noncomputable instance instCompactSpace [Finite V] : CompactSpace (MetricGraph W) := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let : TopologicalSpace W.graph.Dart := ⊥
  let : DiscreteTopology W.graph.Dart := ⟨rfl⟩
  have hfinDart : Finite W.graph.Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  have hcV : CompactSpace V := Finite.compactSpace
  have hcD : CompactSpace W.graph.Dart := Finite.compactSpace
  let f : V ⊕ (Σ _ : W.graph.Dart, unitInterval) → MetricGraph W :=
    Sum.elim vertex (fun p => edgePoint p.1 p.2)
  have hf_cont : Continuous f :=
    Continuous.sumElim continuous_of_discreteTopology
      (continuous_sigma fun d => continuous_edgePoint d)
  have hf_surj : Function.Surjective f := fun x =>
    ind_simple (motive := fun y => ∃ a, f a = y)
      (fun v => ⟨.inl v, rfl⟩) (fun d t => ⟨.inr ⟨d, t⟩, rfl⟩) x
  rw [← isCompact_univ_iff, ← hf_surj.range_eq]
  exact isCompact_range hf_cont

/-- Minimum weight among all darts in a nonempty finite weighted graph. -/
theorem exists_min_dart_weight [Finite V] (d₀ : W.graph.Dart) :
    ∃ wmin : ℝ, 0 < wmin ∧ ∀ d : W.graph.Dart, wmin ≤ W.weight d.edge := by
  classical
  have : Finite W.graph.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfin : (Set.univ : Set W.graph.Dart).Finite := Set.finite_univ
  obtain ⟨d₁, _, hd₁⟩ := hfin.toFinset.exists_min_image (fun d : W.graph.Dart => W.weight d.edge)
    ⟨d₀, hfin.mem_toFinset.mpr (Set.mem_univ d₀)⟩
  exact ⟨W.weight d₁.edge, W.dart_weight_pos d₁, fun d =>
    hd₁ d (hfin.mem_toFinset.mpr (Set.mem_univ d))⟩

/-- Distinct vertices of a finite metric graph are uniformly separated: some `vmin > 0` bounds
the distance between any two of them from below. When there are two vertices, `vmin` is the
`Set.infsep` of the finite vertex set. -/
theorem exists_pos_le_dist_vertex [Finite V] :
    ∃ vmin : ℝ, 0 < vmin ∧
      ∀ u v : V, u ≠ v → vmin ≤ dist (vertex u : MetricGraph W) (vertex v) := by
  let S := Set.range (vertex : V → MetricGraph W)
  by_cases hS : S.Nontrivial
  · exact ⟨S.infsep, (Set.finite_range _).infsep_pos_iff_nontrivial.mpr hS, fun u v huv =>
      Set.infsep_le_dist_of_mem ⟨u, rfl⟩ ⟨v, rfl⟩ (vertex_inj.ne.mpr huv)⟩
  · exact ⟨1, one_pos, fun u v huv =>
      (hS ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, vertex_inj.ne.mpr huv⟩).elim⟩

end MetricGraph

/-! ### Non-expansive maps out of metric graphs -/

namespace MetricGraph

variable {V : Type*} {α : Type*} [PseudoMetricSpace α]

/-- Any map from a finite metric graph into a pseudometric space that is `1`-Lipschitz along
every edge segment is globally `1`-Lipschitz (`dist (f p) (f q) ≤ dist p q`). -/
theorem dist_map_le_of_edgePoint_dist_le [Finite V] {W : WeightedGraph V}
    (f : MetricGraph W → α)
    (hdart : ∀ (d : W.graph.Dart) (s t : unitInterval),
      dist (f (edgePoint d s)) (f (edgePoint d t)) ≤ |(s : ℝ) - t| * W.weight d.edge)
    (p q : MetricGraph W) :
    dist (f p) (f q) ≤ dist p q := by
  have hend (d : W.graph.Dart) (r : unitInterval) :
      dist (f (edgePoint d r)) (f (vertex d.fst)) ≤ (r : ℝ) * W.weight d.edge ∧
      dist (f (edgePoint d r)) (f (vertex d.snd)) ≤ (1 - (r : ℝ)) * W.weight d.edge := by
    rw [← edgePoint_zero d, ← edgePoint_one d]
    exact ⟨(hdart d r 0).trans_eq (by rw [Set.Icc.coe_zero, sub_zero, abs_of_nonneg r.property.1]),
      (hdart d r 1).trans_eq
        (by rw [Set.Icc.coe_one, abs_sub_comm, abs_of_nonneg (unitInterval.one_sub_nonneg r)])⟩
  have hvertex (u v : V) :
      dist (f (vertex u)) (f (vertex v)) ≤ dist (vertex u : MetricGraph W) (vertex v) := by
    obtain ⟨w, -, hw⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected u v)
    rw [dist_vertex, ← hw, ENNReal.toReal_ofReal (walkLength_nonneg W.weight W.weight_nonneg w)]
    clear hw
    induction w with
    | nil => simp
    | @cons u v _ hadj _ ih =>
      have hstep := (hend ⟨(u, v), hadj⟩ 1).1
      rw [edgePoint_one, Set.Icc.coe_one, one_mul, dist_comm] at hstep
      exact (dist_triangle _ (f (vertex v)) _).trans (walkLength_cons W.weight hadj _ ▸
        add_le_add hstep ih)
  have hvia (d₁ : W.graph.Dart) (r₁ : unitInterval) (q : MetricGraph W)
      (hq : ∀ x, dist (f (vertex x)) (f q) ≤ dist (vertex x : MetricGraph W) q) :
      dist (f (edgePoint d₁ r₁)) (f q) ≤
        min ((r₁ : ℝ) * W.weight d₁.edge + dist (vertex d₁.fst : MetricGraph W) q)
          ((1 - (r₁ : ℝ)) * W.weight d₁.edge + dist (vertex d₁.snd : MetricGraph W) q) := by
    obtain ⟨h0, h1⟩ := hend d₁ r₁
    refine le_min ?_ ?_ <;> linarith [hq d₁.fst, hq d₁.snd,
      dist_triangle (f (edgePoint d₁ r₁)) (f (vertex d₁.fst)) (f q),
      dist_triangle (f (edgePoint d₁ r₁)) (f (vertex d₁.snd)) (f q)]
  have hve (x : V) (q : MetricGraph W) :
      dist (f (vertex x)) (f q) ≤ dist (vertex x : MetricGraph W) q := by
    induction q using ind_simple with
    | vertex y => exact hvertex x y
    | edgePoint d r =>
      rw [dist_comm, dist_comm (vertex x : MetricGraph W)]
      exact (hvia d r _ (hvertex · x)).trans_eq
        (by rw [dist_edgePoint_vertex, dist_vertex, dist_vertex])
  have hvia_ep (d₁ d₂ : W.graph.Dart) (r₁ r₂ : unitInterval) := by
    have h := hvia d₁ r₁ (edgePoint d₂ r₂) (hve · _)
    simp only [dist_vertex_edgePoint, ← min_add_add_left, ← add_assoc] at h
    exact h
  induction p using ind_simple with
  | vertex x => exact hve x q
  | edgePoint d₁ r₁ =>
    induction q using ind_simple with
    | vertex y =>
      rw [dist_comm, dist_comm (edgePoint d₁ r₁ : MetricGraph W)]
      exact hve y _
    | edgePoint d₂ r₂ =>
      by_cases he : d₁.edge = d₂.edge
      · obtain ⟨r, hr⟩ : ∃ r, (edgePoint d₂ r₂ : MetricGraph W) = edgePoint d₁ r :=
          ((dart_edge_eq_iff d₁ d₂).mp he).elim (fun h => h ▸ ⟨r₂, rfl⟩)
            (fun h => h ▸ ⟨unitInterval.symm r₂, (edgePoint_symm d₂ r₂).symm⟩)
        rw [hr, dist_edgePoint_edgePoint_same]
        exact le_min (hdart d₁ r₁ r) (hvia_ep d₁ d₁ r₁ r)
      · rw [dist_edgePoint_edgePoint_of_edge_ne he]
        exact hvia_ep d₁ d₂ r₁ r₂

end MetricGraph

end SimpleGraph
