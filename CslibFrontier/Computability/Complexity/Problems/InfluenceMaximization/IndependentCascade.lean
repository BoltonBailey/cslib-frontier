/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.GameTheory.Network.InfluenceMaximization
import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization.Internal.BipartiteGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sigma

/-!
# Independent Cascade Influence Maximization (Exercise 24.3(a))

This module formalizes exact `NP`-hardness of Independent Cascade influence maximization
([Kleinberg2007], Section 24.4, p. 623, and Exercise 24.3(a), p. 632; [KempeKleinbergTardos2003]):

* `Cslib.Complexity.ICEdge`, `Cslib.Complexity.ICNetwork`, `Cslib.Complexity.InfluenceMaxInstance`,
  `Cslib.Complexity.ICInfluence`: encoded Independent Cascade networks and decision instances.
* `Cslib.Complexity.influence_eq_card_liveReachable_of_unit`: deterministic (`0`/`1`) Independent
  Cascade expected influence equals reachable-set cardinality `|liveReachable G S|`, proved via
  `Cslib.GameTheory.Network.IndependentCascadeModel.influence_eq_sum_liveGraphWeight`.
* `Cslib.Complexity.vertexCoverToIC`, `Cslib.Complexity.polyTimeReducible_VertexCover_ICInfluence`,
  `Cslib.Complexity.ICInfluence_npHard`: polynomial-time bipartite reduction from `VertexCover`
  establishing `NP`-hardness of `ICInfluence`.

## References

* [KempeKleinbergTardos2003]
* [Kleinberg2007]
* [Karp1972]
-/

public section

namespace Cslib.Complexity

open Cslib.GameTheory.Network Cslib.Complexity.InfluenceMaximization.Internal
open Turing.MultiTapeTM ComputableInPolyTime

/-- A directed edge `(src, dst)` carrying a rational activation probability `weight`. -/
@[ext]
structure ICEdge where
  /-- Source vertex label. -/
  src : ℕ
  /-- Destination vertex label. -/
  dst : ℕ
  /-- Rational edge weight / activation probability. -/
  weight : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ICEdge` with binary endpoints and rational weight. -/
enc_structure encICEdge : ICEdge where
  src : encNat,
  dst : encNat,
  weight : encRat

attribute [fun_prop] encICEdge_src_polyTime encICEdge_dst_polyTime
  encICEdge_weight_polyTime encICEdge_mk_polyTime

/-- A finite directed network on vertices `0, ..., numVertices - 1` with rational edge weights. -/
@[ext]
structure ICNetwork where
  /-- Number of vertices `n`, encoded in unary so input length is at least `n`. -/
  numVertices : ℕ
  /-- Directed weighted edges. -/
  edges : List ICEdge
  deriving DecidableEq, Repr, Inhabited

/-- Framed unary vertex count followed by the framed list of `ICEdge`s. -/
enc_structure encICNetwork : ICNetwork where
  numVertices : encUnary,
  edges : (encList encICEdge)

attribute [fun_prop] encICNetwork_numVertices_polyTime encICNetwork_edges_polyTime
  encICNetwork_mk_polyTime

/-- An instance of decision influence maximization: a weighted directed network, a seed budget `k`,
and an integer target expected influence. -/
@[ext]
structure InfluenceMaxInstance where
  /-- The underlying weighted directed network. -/
  network : ICNetwork
  /-- Maximum number of initial seed vertices. -/
  budget : ℕ
  /-- Target lower bound on expected activated nodes. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed `encICNetwork` followed by binary `budget` and binary `target`. -/
enc_structure encInfluenceMaxInstance : InfluenceMaxInstance where
  network : encICNetwork,
  budget : encNat,
  target : encNat

attribute [fun_prop] encInfluenceMaxInstance_network_polyTime
  encInfluenceMaxInstance_budget_polyTime encInfluenceMaxInstance_target_polyTime
  encInfluenceMaxInstance_mk_polyTime

namespace ICNetwork

/-- Well-formedness for an Independent Cascade network: all edge endpoints are in bounds, all edge
probabilities lie in `[0, 1]`, and no directed pair `(src, dst)` appears twice. -/
@[expose] def IsValidIC (N : ICNetwork) : Prop :=
  (∀ e ∈ N.edges, e.src < N.numVertices ∧ e.dst < N.numVertices ∧ 0 ≤ e.weight ∧ e.weight ≤ 1) ∧
    (N.edges.map fun e => (e.src, e.dst)).Nodup

/-- Directed graph on `Fin N.numVertices` induced by `N.edges`. -/
@[expose] def toDigraph (N : ICNetwork) : Digraph (Fin N.numVertices) where
  Adj u v := (N.edges.any fun e => e.src == u.val && e.dst == v.val) = true

instance instDecidableRelToDigraph (N : ICNetwork) : DecidableRel N.toDigraph.Adj :=
  fun u v => inferInstanceAs
    (Decidable ((N.edges.any fun e => e.src == u.val && e.dst == v.val) = true))

theorem toDigraph_adj_iff (N : ICNetwork) (u v : Fin N.numVertices) :
    N.toDigraph.Adj u v ↔ ∃ e ∈ N.edges, e.src = u.val ∧ e.dst = v.val := by
  simp [toDigraph]

/-- Edge activation probability extracted from `N.edges`, defaulting to `0` when absent or outside
`[0, 1]`. -/
noncomputable def edgeProbAt (N : ICNetwork) (u v : Fin N.numVertices) : ℝ :=
  match N.edges.find? fun e => e.src == u.val && e.dst == v.val with
  | some e => if 0 ≤ e.weight ∧ e.weight ≤ 1 then (e.weight : ℝ) else 0
  | none => 0

private theorem edgeProbAt_mem_Icc (N : ICNetwork) (u v : Fin N.numVertices) :
    N.edgeProbAt u v ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [edgeProbAt]
  split
  · split_ifs with hb
    · exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Interpret any `ICNetwork` as an `IndependentCascadeModel` on `N.toDigraph`. -/
noncomputable def toIndependentCascadeModel (N : ICNetwork) :
    IndependentCascadeModel N.toDigraph where
  edgeProb := N.edgeProbAt
  edgeProb_nonneg u v := (N.edgeProbAt_mem_Icc u v).1
  edgeProb_le_one u v := (N.edgeProbAt_mem_Icc u v).2
  edgeProb_eq_zero_of_not_adj u v hnot := by
    have hnone : (N.edges.find? fun e => e.src == u.val && e.dst == v.val) = none :=
      List.find?_eq_none.2 fun e he hmatch =>
        hnot ((N.toDigraph_adj_iff u v).2 ⟨e, he, by simpa using hmatch⟩)
    simp [edgeProbAt, hnone]

/-- On a valid Independent Cascade network, `toIndependentCascadeModel.edgeProb` agrees with the
listed edge weight on every listed edge. -/
theorem toIndependentCascadeModel_edgeProb_of_mem {N : ICNetwork} (hN : N.IsValidIC)
    {e : ICEdge} (he : e ∈ N.edges) (hu : e.src < N.numVertices)
    (hv : e.dst < N.numVertices) :
    N.toIndependentCascadeModel.edgeProb ⟨e.src, hu⟩ ⟨e.dst, hv⟩ = (e.weight : ℝ) := by
  have hne : (N.edges.find? fun e' => e'.src == e.src && e'.dst == e.dst) ≠ none := fun hnone =>
    (List.find?_eq_none.1 hnone e he) (by simp)
  obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hne
  have he'_eq : e'.src = e.src ∧ e'.dst = e.dst := by simpa using List.find?_some he'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some he')
  have hmap : (N.edges.map fun x => (x.src, x.dst))[j]'(by simp [hj]) =
      (N.edges.map fun x => (x.src, x.dst))[i]'(by simp [hi]) := by
    simp [he'_eq.1, he'_eq.2]
  have hij : i = j := ((List.Nodup.getElem_inj_iff hN.2).1 hmap).symm
  subst hij
  have hb := (hN.1 _ he).2.2
  simp [toIndependentCascadeModel, edgeProbAt, he', hb.1, hb.2]

end ICNetwork

/-- **Independent Cascade Influence Maximization** ([Kleinberg2007], Section 24.4, p. 623, and
Exercise 24.3(a), p. 632; [KempeKleinbergTardos2003]): valid rational IC instances admitting a seed
set of size at most `budget` with expected influence at least `target`. -/
@[expose] def ICInfluence : Set InfluenceMaxInstance :=
  {x | x.network.IsValidIC ∧
    ∃ S : Finset (Fin x.network.numVertices),
      S.card ≤ x.budget ∧ (x.target : ℝ) ≤ x.network.toIndependentCascadeModel.influence S}

theorem mem_ICInfluence_iff {x : InfluenceMaxInstance} :
    x ∈ ICInfluence ↔ x.network.IsValidIC ∧
      ∃ S : Finset (Fin x.network.numVertices),
        S.card ≤ x.budget ∧ (x.target : ℝ) ≤ x.network.toIndependentCascadeModel.influence S :=
  Iff.rfl

/-- On any deterministic (`0`/`1`) Independent Cascade model where every edge of `G` has probability
`1`, expected influence from `S` equals the deterministic reachable-set size
`|liveReachable G S|`. -/
theorem influence_eq_card_liveReachable_of_unit {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] (IC : IndependentCascadeModel G)
    (hunit : ∀ u v, G.Adj u v → IC.edgeProb u v = 1) (S : Finset V) :
    IC.influence S = ((liveReachable G S).card : ℝ) := by
  classical
  rw [IC.influence_eq_sum_liveGraphWeight, Finset.sum_eq_single G]
  · have hG : liveGraphWeight IC G = 1 :=
      Finset.prod_eq_one fun e _ => by
        by_cases h : G.Adj e.1 e.2
        · simp [h, hunit e.1 e.2 h]
        · simp [h, IC.edgeProb_eq_zero_of_not_adj e.1 e.2 h]
    rw [hG, one_mul]
  · intro H _ hne
    have hdiff : ∃ e : V × V, ¬ (H.Adj e.1 e.2 ↔ G.Adj e.1 e.2) := by
      by_contra h
      push Not at h
      exact hne (Digraph.ext (funext fun u => funext fun v => propext (h (u, v))))
    obtain ⟨e, he⟩ := hdiff
    have hzero : liveGraphWeight IC H = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      by_cases hH : H.Adj e.1 e.2
      · have hG : ¬ G.Adj e.1 e.2 := fun hG => he ⟨fun _ => hG, fun _ => hH⟩
        simp [hH, IC.edgeProb_eq_zero_of_not_adj e.1 e.2 hG]
      · have hG : G.Adj e.1 e.2 :=
          by_contra fun hG => he ⟨fun h => absurd h hH, fun h => absurd h hG⟩
        simp [hH, hunit e.1 e.2 hG]
    rw [hzero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ G) h

/-! ### Reduction `VertexCover ≤ₚ ICInfluence` (Exercise 24.3(a)) -/

/-- Bipartite Independent Cascade reduction from `VertexCover`: vertices `0, ..., m_V - 1` represent
`G.distinctVertices`, vertices `m_V, ..., m_V + m_E - 1` represent `VertexCover.properEdges G`,
each proper edge `e = (a, b)` receives unit-probability directed edges from its two endpoints, the
budget is `x.k`, and the target is `x.k + m_E`. -/
def vertexCoverToIC (x : VertexCoverInstance) : InfluenceMaxInstance :=
  let vs := x.graph.distinctVertices
  let es := VertexCover.properEdges x.graph
  let mV := vs.length
  let edges : List ICEdge :=
    es.zipIdx.flatMap fun ((a, b), j) =>
      [⟨vs.idxOf a, mV + j, 1⟩, ⟨vs.idxOf b, mV + j, 1⟩]
  ⟨⟨mV + es.length, edges⟩, x.k, x.k + es.length⟩

private theorem vertexCoverToIC_edges_eq (x : VertexCoverInstance) :
    (vertexCoverToIC x).network.edges =
      (bipartiteEdgesUW x.graph).map fun e => (⟨e.1, e.2, 1⟩ : ICEdge) := by
  simp [vertexCoverToIC, bipartiteEdgesUW, List.map_flatMap]

private theorem vertexCoverToIC_isValidIC (x : VertexCoverInstance) :
    (vertexCoverToIC x).network.IsValidIC := by
  set vs := x.graph.distinctVertices
  set es := VertexCover.properEdges x.graph
  set mV := vs.length
  refine ⟨fun e he => ?_, ?_⟩
  · rw [vertexCoverToIC_edges_eq] at he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.1 he
    have hb := bipartiteEdgesUW_bounds huv
    exact ⟨Nat.lt_add_right _ hb.1, hb.2.2, zero_le_one, le_rfl⟩
  · have hmap : ((vertexCoverToIC x).network.edges.map fun e => (e.src, e.dst)) =
        bipartiteEdgesUW x.graph := by
      simp [vertexCoverToIC_edges_eq, Function.comp_def]
    rw [hmap, bipartiteEdgesUW]
    refine List.nodup_flatMap.2 ⟨fun ⟨⟨a, b⟩, j⟩ hmem => ?_, ?_⟩
    · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
      have hprop := VertexCover.mem_properEdges.1 (hget ▸ List.getElem_mem hj)
      have ha := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.2 hprop.2.1)
      have hb := List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.2 hprop.2.2.1)
      have hne : x.graph.distinctVertices.idxOf a ≠ x.graph.distinctVertices.idxOf b := fun h =>
        hprop.2.2.2 <| by
          have h1 := List.getElem_idxOf ha
          have h2 := List.getElem_idxOf hb
          dsimp only at h1 h2
          rw [← h1, ← h2]
          simp [h]
      simp [hne]
    · refine (List.pairwise_map.1 (List.nodup_zipIdx_map_snd es)).imp
        fun {p₁ p₂} hdisj q hq₁ hq₂ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₁ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with h | h <;>
        exact hdisj (by have := congrArg Prod.snd h; dsimp at this; omega)

private theorem vertexCoverToIC_adj_iff (x : VertexCoverInstance)
    (u v : Fin (vertexCoverToIC x).network.numVertices) :
    (vertexCoverToIC x).network.toDigraph.Adj u v ↔ (u.val, v.val) ∈ bipartiteEdgesUW x.graph := by
  rw [ICNetwork.toDigraph_adj_iff, vertexCoverToIC_edges_eq]
  exact ⟨fun ⟨_, he, hu, hv⟩ => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 he
      simpa [← hu, ← hv] using hab,
    fun huv => ⟨⟨u.val, v.val, 1⟩, List.mem_map.2 ⟨(u.val, v.val), huv, rfl⟩, rfl, rfl⟩⟩

private theorem vertexCoverToIC_influence_eq (x : VertexCoverInstance)
    (S : Finset (Fin (vertexCoverToIC x).network.numVertices)) :
    (vertexCoverToIC x).network.toIndependentCascadeModel.influence S =
      ((liveReachable (vertexCoverToIC x).network.toDigraph S).card : ℝ) := by
  refine influence_eq_card_liveReachable_of_unit _ (fun ⟨u, hu⟩ ⟨v, hv⟩ huv => ?_) S
  obtain ⟨e, he, rfl, rfl⟩ := ((vertexCoverToIC x).network.toDigraph_adj_iff _ _).1 huv
  rw [(vertexCoverToIC x).network.toIndependentCascadeModel_edgeProb_of_mem
    (vertexCoverToIC_isValidIC x) he hu hv]
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 (vertexCoverToIC_edges_eq x ▸ he)
  exact Rat.cast_one

private theorem vertexCoverToIC_seed_of_lt {x : VertexCoverInstance}
    {S : Finset (Fin (vertexCoverToIC x).network.numVertices)}
    {v : Fin (vertexCoverToIC x).network.numVertices}
    (hv : v ∈ liveReachable (vertexCoverToIC x).network.toDigraph S)
    (hlt : v.val < x.graph.distinctVertices.length) : v ∈ S := by
  obtain ⟨s, hs, hp⟩ := mem_liveReachable.1 hv
  cases hp with
  | refl => exact hs
  | tail _ h =>
    exact absurd (bipartiteEdgesUW_bounds ((vertexCoverToIC_adj_iff x _ _).1 h)).2.1
      (Nat.not_le_of_lt hlt)

private theorem vertexCoverToIC_mem_of_mem {x : VertexCoverInstance} (hx : x ∈ VertexCover) :
    vertexCoverToIC x ∈ ICInfluence := by
  set G := x.graph
  set mV := G.distinctVertices.length
  set mE := (VertexCover.properEdges G).length
  set N := (vertexCoverToIC x).network
  obtain ⟨C, hCV, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
  let S : Finset (Fin N.numVertices) := coverSeedFinset G C N.numVertices
  let W : Finset (Fin N.numVertices) := Finset.univ.filter fun v => mV ≤ v.val
  have hScard : S.card = x.k := (card_coverSeedFinset (Nat.le_add_right _ _) hCV).trans hcard
  have hW_card : W.card = mE := card_filter_ge_fin N.numVertices mV mE rfl
  have hdisj : Disjoint S W := Finset.disjoint_left.2 fun v hvS hvW =>
    (Nat.not_le_of_lt (Finset.mem_filter.1 hvS).2.choose) (Finset.mem_filter.1 hvW).2
  have hW_sub : W ⊆ liveReachable N.toDigraph S := fun v hvW => by
    have hvge : mV ≤ v.val := (Finset.mem_filter.1 hvW).2
    have hvlt : v.val < mV + mE := v.isLt
    let j : Fin mE := ⟨v.val - mV, by omega⟩
    obtain ⟨u, huS, hu_eq⟩ := exists_mem_coverSeedFinset_of_covers (n := N.numVertices)
      (Nat.le_add_right _ _) (VertexCover.covers_properEdges_iff.2 hcov) j
    have hadj : N.toDigraph.Adj u v :=
      (vertexCoverToIC_adj_iff x u v).2 <|
        (mem_bipartiteEdgesUW_iff G u v).2 ⟨j, (Nat.add_sub_cancel' hvge).symm, hu_eq⟩
    exact mem_liveReachable.2 ⟨u, huS, Relation.ReflTransGen.single hadj⟩
  refine ⟨vertexCoverToIC_isValidIC x, S, hScard.le, ?_⟩
  rw [vertexCoverToIC_influence_eq]
  have hcard_le : S.card + W.card ≤ (liveReachable N.toDigraph S).card := by
    have hsub := Finset.union_subset (subset_liveReachable _ S) hW_sub
    finset_card
  exact_mod_cast (show x.k + mE ≤ (liveReachable N.toDigraph S).card by omega)

private theorem mem_of_vertexCoverToIC_mem {x : VertexCoverInstance}
    (hx : vertexCoverToIC x ∈ ICInfluence) : x ∈ VertexCover := by
  set G := x.graph
  set vs := G.distinctVertices
  set mV := vs.length
  set mE := (VertexCover.properEdges G).length
  set N := (vertexCoverToIC x).network
  obtain ⟨_, S, hScard, hinf⟩ := mem_ICInfluence_iff.1 hx
  rw [vertexCoverToIC_influence_eq] at hinf
  let R := liveReachable N.toDigraph S
  let W : Finset (Fin N.numVertices) := Finset.univ.filter fun v => mV ≤ v.val
  have hW_card : W.card = mE := card_filter_ge_fin N.numVertices mV mE rfl
  have htgt : x.k + mE ≤ R.card := by exact_mod_cast hinf
  have hsub : R ⊆ S ∪ W := fun v hv =>
    if h : v.val < mV then Finset.mem_union_left _ (vertexCoverToIC_seed_of_lt hv h)
    else Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_not_lt h⟩)
  have hScard' : S.card ≤ x.k := hScard
  have hReq : R = S ∪ W := Finset.eq_of_subset_of_card_le hsub (by finset_card)
  have hdisj : Disjoint S W := Finset.card_union_eq_card_add_card.1 (by finset_card)
  have hS_lt {v : Fin N.numVertices} (hv : v ∈ S) : v.val < mV :=
    Nat.lt_of_not_ge fun h =>
      Finset.disjoint_left.1 hdisj hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hkV : x.k ≤ mV := by
    have hcard : R.card ≤ mV + mE := (Finset.card_le_univ R).trans_eq (Fintype.card_fin _)
    omega
  refine mem_VertexCover_iff_exists_card_le.2 ⟨(Graph.length_distinctVertices G).symm ▸ hkV,
    S.image fun i => vs.getD i.val 0, fun v hvC => ?_, VertexCover.covers_properEdges_iff.1 ?_,
    Finset.card_image_le.trans hScard'⟩
  · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hvC
    rw [List.getD_eq_getElem _ _ (hS_lt hiS)]
    exact Graph.mem_distinctVertices.1 (List.getElem_mem (hS_lt hiS))
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨s, hs, hp⟩ := mem_liveReachable.1 (show (⟨mV + j, Nat.add_lt_add_left hj mV⟩ :
      Fin N.numVertices) ∈ R from hReq ▸ Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩))
    cases hp with
    | refl => exact absurd (hS_lt hs) (by dsimp; omega)
    | @tail b _ hpb hbv =>
      have hbS : b ∈ S := vertexCoverToIC_seed_of_lt (mem_liveReachable.2 ⟨s, hs, hpb⟩)
        (bipartiteEdgesUW_bounds ((vertexCoverToIC_adj_iff x _ _).1 hbv)).1
      obtain ⟨j', hj'eq, hb_eq⟩ :=
        (mem_bipartiteEdgesUW_iff G b _).1 ((vertexCoverToIC_adj_iff x b _).1 hbv)
      obtain rfl : j' = ⟨j, hj⟩ := Fin.ext (Nat.add_left_cancel hj'eq).symm
      exact hb_eq.elim
        (fun hb => Or.inl <| Finset.mem_image.2
          ⟨b, hbS, hb ▸ List.getD_idxOf (properEdge_fst_mem hj) 0⟩)
        (fun hb => Or.inr <| Finset.mem_image.2
          ⟨b, hbS, hb ▸ List.getD_idxOf (properEdge_snd_mem hj) 0⟩)

/-- **Correctness of `vertexCoverToIC`** ([Kleinberg2007], Exercise 24.3(a), p. 632):
`x ∈ VertexCover` if and only if `vertexCoverToIC x ∈ ICInfluence`. -/
theorem vertexCoverToIC_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vertexCoverToIC x ∈ ICInfluence :=
  ⟨vertexCoverToIC_mem_of_mem, mem_of_vertexCoverToIC_mem⟩

/-- `vertexCoverToIC` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToIC :
    ComputableInPolyTime vertexCoverToIC encVertexCoverInstance encInfluenceMaxInstance := by
  have hedges : ComputableInPolyTime
      (fun x : VertexCoverInstance => (vertexCoverToIC x).network.edges)
      encVertexCoverInstance (encList encICEdge) :=
    ((map (encICEdge_mk_polyTime (fst encNat encNat) (snd encNat encNat) (const 1))).comp
      (by polytime)).of_enc_eq fun x => congrArg (encList encICEdge) (vertexCoverToIC_edges_eq x)
  exact encInfluenceMaxInstance_mk_polyTime
    (encICNetwork_mk_polyTime (by polytime) hedges) (by polytime)
    (binary_add' (by polytime) (unary_to_binary.comp (by polytime)))

/-- Polynomial-time many-one reduction `VertexCover ≤ₚ ICInfluence`. -/
theorem polyTimeReducible_VertexCover_ICInfluence :
    PolyTimeReducible encVertexCoverInstance encInfluenceMaxInstance VertexCover ICInfluence :=
  ⟨vertexCoverToIC, computableInPolyTime_vertexCoverToIC, vertexCoverToIC_mem_iff⟩

/-- **NP-hardness of Independent Cascade Influence Maximization** ([Kleinberg2007], Section 24.4,
p. 623, and Exercise 24.3(a), p. 632; [KempeKleinbergTardos2003]). -/
theorem ICInfluence_npHard : NPHard encInfluenceMaxInstance ICInfluence :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_ICInfluence

end Cslib.Complexity
