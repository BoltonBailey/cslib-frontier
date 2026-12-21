/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Metric.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Closed graph balls around vertex sets and set extended distances

This module defines the closed radius-`ℓ` ball `SimpleGraph.graphBall G S ℓ` around a finite
vertex set `S : Finset V` in a finite simple graph `G : SimpleGraph V`, together with the extended
graph distance `SimpleGraph.setEdist G X Y : ℕ∞` between two finite vertex sets `X, Y : Finset V`.

## Main definitions

* `SimpleGraph.graphBall`: the closed `ℓ`-ball `{v | ∃ u ∈ S, G.edist u v ≤ ℓ}` around a vertex
  set `S` in a finite simple graph.
* `SimpleGraph.setEdist`: the infimum of `G.edist u v` over `u ∈ X` and `v ∈ Y`.

## Main results

* `SimpleGraph.mem_graphBall_iff`, `SimpleGraph.subset_graphBall`, `SimpleGraph.graphBall_zero`,
  `SimpleGraph.graphBall_mono`, `SimpleGraph.graphBall_graphBall_subset`: basic membership,
  monotonicity, and radius-addition properties of `graphBall`.
* `SimpleGraph.le_setEdist_iff`, `SimpleGraph.lt_setEdist_iff`, `SimpleGraph.setEdist_comm`,
  `SimpleGraph.setEdist_le_of_mem`: characterizations and symmetry of `setEdist`.
* `SimpleGraph.le_setEdist_of_not_subset_graphBall`: sets of diameter at most `r` escaping
  `G.graphBall X ℓ` lie at distance at least `ℓ + 1 - r` from `X`.
* `SimpleGraph.disjoint_graphBall_of_lt_setEdist`: balls of radii `a` and `b` around sets at
  distance strictly exceeding `a + b` are disjoint.
* `SimpleGraph.card_graphBall_le`: in a graph of maximum degree at most `Δ`,
  `(G.graphBall S ℓ).card ≤ S.card * (Δ + 1) ^ ℓ`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The closed graph ball of radius `ℓ` around a vertex set `S` in `G`: all vertices at extended
graph distance at most `ℓ` from some vertex in `S`. -/
@[expose] noncomputable def graphBall [Fintype V] (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) :
    Finset V :=
  open Classical in Finset.univ.filter fun v => ∃ u ∈ S, G.edist u v ≤ ℓ

/-- The extended graph distance between two vertex sets `X, Y : Finset V`, defined as the infimum
of `G.edist u v` over `u ∈ X` and `v ∈ Y` (equal to `⊤` if either set is empty or no pair is
connected). -/
@[expose] noncomputable def setEdist (G : SimpleGraph V) (X Y : Finset V) : ℕ∞ :=
  (X ×ˢ Y).inf fun p => G.edist p.fst p.snd

theorem mem_graphBall_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) (v : V) :
    v ∈ G.graphBall S ℓ ↔ ∃ u ∈ S, G.edist u v ≤ ℓ := by
  simp [graphBall]

theorem subset_graphBall [Fintype V] (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) :
    S ⊆ G.graphBall S ℓ :=
  fun v hv => (mem_graphBall_iff G S ℓ v).mpr ⟨v, hv, G.edist_self.trans_le bot_le⟩

theorem graphBall_zero [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.graphBall S 0 = S := by
  ext v
  simp [mem_graphBall_iff, edist_eq_zero_iff]

theorem graphBall_mono [Fintype V] (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T)
    {a b : ℕ} (hab : a ≤ b) :
    G.graphBall S a ⊆ G.graphBall T b :=
  fun _ hv =>
    let ⟨u, hu, hle⟩ := (mem_graphBall_iff ..).mp hv
    (mem_graphBall_iff ..).mpr ⟨u, hST hu, hle.trans (Nat.cast_le.mpr hab)⟩

theorem graphBall_graphBall_subset [Fintype V] (G : SimpleGraph V) (S : Finset V) (a b : ℕ) :
    G.graphBall (G.graphBall S a) b ⊆ G.graphBall S (a + b) :=
  fun _ hv =>
    let ⟨_, hw, hwv⟩ := (mem_graphBall_iff ..).mp hv
    let ⟨u, hu, huw⟩ := (mem_graphBall_iff ..).mp hw
    (mem_graphBall_iff ..).mpr ⟨u, hu,
      G.edist_triangle.trans ((add_le_add huw hwv).trans_eq (Nat.cast_add a b).symm)⟩

private theorem forall_mem_product {X Y : Finset V} {P : V → V → Prop} :
    (∀ p ∈ X ×ˢ Y, P p.1 p.2) ↔ ∀ u ∈ X, ∀ v ∈ Y, P u v :=
  ⟨fun h u hu v hv => h (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩),
    fun h _ hp => h _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hp).2⟩

theorem le_setEdist_iff (G : SimpleGraph V) (X Y : Finset V) (d : ℕ∞) :
    d ≤ G.setEdist X Y ↔ ∀ u ∈ X, ∀ v ∈ Y, d ≤ G.edist u v :=
  (Finset.le_inf_iff (f := fun p : V × V => G.edist p.1 p.2)).trans
    (forall_mem_product (P := (d ≤ G.edist · ·)))

theorem lt_setEdist_iff (G : SimpleGraph V) (X Y : Finset V) (d : ℕ) :
    (d : ℕ∞) < G.setEdist X Y ↔ ∀ u ∈ X, ∀ v ∈ Y, (d : ℕ∞) < G.edist u v :=
  (Finset.lt_inf_iff (ENat.natCast_lt_top d)).trans
    (forall_mem_product (P := ((d : ℕ∞) < G.edist · ·)))

theorem setEdist_comm (G : SimpleGraph V) (X Y : Finset V) :
    G.setEdist X Y = G.setEdist Y X :=
  have h (A B : Finset V) : G.setEdist A B ≤ G.setEdist B A :=
    (le_setEdist_iff ..).mpr fun v hv u hu =>
      ((le_setEdist_iff ..).mp le_rfl u hu v hv).trans_eq G.edist_comm
  le_antisymm (h X Y) (h Y X)

theorem setEdist_le_of_mem (G : SimpleGraph V) {X Y : Finset V} {u v : V}
    (hu : u ∈ X) (hv : v ∈ Y) :
    G.setEdist X Y ≤ G.edist u v :=
  (le_setEdist_iff G X Y (G.setEdist X Y)).mp le_rfl u hu v hv

/-- If a vertex set `Y` of diameter at most `r` is not contained in the closed `ℓ`-ball around `X`,
then every point of `Y` is at extended graph distance at least `ℓ + 1 - r` from `X`. -/
theorem le_setEdist_of_not_subset_graphBall [Fintype V] (G : SimpleGraph V) {X Y : Finset V}
    {ℓ r : ℕ} (hnot : ¬ Y ⊆ G.graphBall X ℓ) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, G.edist u v ≤ r) :
    ((ℓ + 1 - r : ℕ) : ℕ∞) ≤ G.setEdist X Y := by
  obtain ⟨v, hv, hvB⟩ := Finset.not_subset.mp hnot
  refine (le_setEdist_iff ..).mpr fun x hx w hw => ?_
  have hlt := (lt_of_not_ge fun h => hvB ((mem_graphBall_iff ..).mpr ⟨x, hx, h⟩)).trans_le <|
    G.edist_triangle.trans (add_le_add le_rfl (hdiam w hw v hv))
  exact ENat.natCast_sub (ℓ + 1) r ▸ tsub_le_iff_right.mpr
    ((Nat.cast_add (R := ℕ∞) ℓ 1).symm ▸ Order.add_one_le_of_lt hlt)

theorem setEdist_eq_zero_of_not_disjoint (G : SimpleGraph V) {X Y : Finset V}
    (h : ¬ Disjoint X Y) :
    G.setEdist X Y = 0 :=
  let ⟨_, huX, huY⟩ := Finset.not_disjoint_iff.mp h
  le_antisymm ((setEdist_le_of_mem G huX huY).trans_eq G.edist_self) bot_le

theorem disjoint_of_zero_lt_setEdist (G : SimpleGraph V) {X Y : Finset V}
    (h : 0 < G.setEdist X Y) :
    Disjoint X Y :=
  by_contra fun hnd => h.ne' (setEdist_eq_zero_of_not_disjoint G hnd)

/-- If the graph distance between `X` and `Y` strictly exceeds `a + b`, then the closed `a`-ball
around `X` and closed `b`-ball around `Y` are disjoint. -/
theorem disjoint_graphBall_of_lt_setEdist [Fintype V] (G : SimpleGraph V) {X Y : Finset V}
    {a b : ℕ} (h : ((a + b : ℕ) : ℕ∞) < G.setEdist X Y) :
    Disjoint (G.graphBall X a) (G.graphBall Y b) := by
  refine Finset.disjoint_left.mpr fun w hwX hwY => ?_
  obtain ⟨u, hu, huw⟩ := (mem_graphBall_iff ..).mp hwX
  obtain ⟨v, hv, hvw⟩ := (mem_graphBall_iff ..).mp hwY
  exact not_lt_of_ge (G.edist_triangle.trans <|
    (add_le_add huw (G.edist_comm.trans_le hvw)).trans_eq (Nat.cast_add a b).symm)
    ((lt_setEdist_iff ..).mp h u hu v hv)

/-- In a graph of maximum degree at most `Δ`, the closed `ℓ`-ball around `S` has at most
`|S| * (Δ + 1) ^ ℓ` vertices. -/
theorem card_graphBall_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (S : Finset V) (ℓ : ℕ) :
    (G.graphBall S ℓ).card ≤ S.card * (Δ + 1) ^ ℓ := by
  classical
  refine ((Finset.card_le_card (t := S.biUnion fun u => {v | G.edist u v ≤ ℓ}) fun v hv => ?_).trans
    Finset.card_biUnion_le).trans ?_
  · obtain ⟨u, hu, hle⟩ := (mem_graphBall_iff ..).mp hv
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩⟩
  · simpa only [smul_eq_mul] using
      Finset.sum_le_card_nsmul S _ ((Δ + 1) ^ ℓ) fun u _ => G.card_edist_le_le hΔ u ℓ

end SimpleGraph
