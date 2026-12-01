/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSubgraph
public import CslibFrontier.GameTheory.Cooperative.MoulinCostSharing
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex cover cost-sharing games, ghost primal-dual scheme, and `Ω(1)` impossibility

This module formalizes **Exercise 15.3** of [JainMahdian2007] (p. 410; Immorlica, Mahdian, and
Mirrokni 2005):

1. **Vertex cover cooperative cost-sharing game (`vertexCoverCostSharingGame`)**: agents are the
   edges `G.edgeSet` of a simple graph `G : SimpleGraph V`, and the cost `c(S)` of a finite edge
   coalition `S : Finset G.edgeSet` is the minimum size of a vertex cover of the spanning subgraph
   `G.edgeSubgraph S` (via `SimpleGraph.edgeSubgraph` and Mathlib's `SimpleGraph.vertexCoverNum`).
   We prove nonnegativity, monotonicity, subadditivity, weak LP duality for vertex-cover dual
   feasible allocations (`IsVertexCoverDualFeasible.sum_le_cost`), and the tight-dual
   2-approximation bound (`IsVertexCoverDualFeasible.card_le_two_mul_sum_of_tight`).
2. **Ghost primal-dual cross-monotonic cost-sharing scheme (`vertexCoverGhostScheme`)**: modifying
   the standard primal-dual 2-approximation by growing ghost duals `α'_e(t) = t` for every `e ∈ S`
   even after `e` freezes, each vertex `v` incident to `S` becomes tight at exact time
   `vertexTightTime S v = 1 / deg_S(v)` (`sum_vertexTightTime_eq_one`,
   `eq_vertexTightTime_of_sum_eq_one`), and each edge `e = {u, v} ∈ S` freezes at
   `min (vertexTightTime S u) (vertexTightTime S v) = 1 / max (deg_S u) (deg_S v)`.
   We prove that `vertexCoverGhostScheme G` is nonnegative, cross-monotone (hence yields a
   group-strategyproof Moulin mechanism via `moulinMechanism_isGroupStrategyproof`), dual-feasible
   (`∑_{e ∈ S} ξ(S, e) ≤ c(S)`), and `(1 / Δ)`-budget-balanced whenever all vertex degrees are at
   most `Δ`.
3. **Explicit `O(1)`-budget-balance failure of `vertexCoverGhostScheme` (`vcTightGraph`)**: on the
   bipartite graph `vcTightGraph m k` on `Fin m ⊕ Fin (k + m)` consisting of `K_{m, k}` between
   `Fin m` and the first `k` right vertices together with an `m`-edge matching into the remaining
   `m` right vertices:
   * the optimal grand-coalition vertex cover cost is `m` (`vcTightGraph_cost_univ`);
   * for `k + 1 ≤ m`, `vertexCoverGhostScheme` recovers total cost exactly `k + m / (k + 1)`
     (`vcTightGraph_ghostScheme_sum`), so the budget-balance ratio `k / m + 1 / (k + 1)` vanishes
     as `k → ∞` and `m / k → ∞`.
4. **General `Ω(1)` budget-balance impossibility (`vcHostGraph`, `vcHostGraph_budgetBalance_le`,
   `not_exists_vertexCover_crossMonotone_isBudgetBalanced`)**: embedding random permutations of
   `vcTightGraph` into `vcHostGraph m k = completeBipartiteGraph (Fin m) (Fin (k + m))` and
   applying the Section 15.5 averaging method (implemented via exact permutation double-counting
   over `Equiv.Perm (Fin (k + m))`), we prove that **every** cross-monotonic `γ`-budget-balanced
   cost-sharing scheme on `vcHostGraph m k` (without assuming nonnegativity) satisfies
   `γ ≤ k / m + 1 / (k + 1)`. Consequently, for every `γ > 0`, there exists a finite simple
   bipartite graph admitting **no** cross-monotonic `γ`-budget-balanced cost-sharing scheme.

## Main definitions

* `Cslib.GameTheory.vertexCoverCostSharingGame`: cooperative vertex cover cost-sharing game
  ([JainMahdian2007], Exercise 15.3, p. 410).
* `Cslib.GameTheory.incidentEdges`, `Cslib.GameTheory.incidentDegree`,
  `Cslib.GameTheory.IsVertexCoverDualFeasible`: incident edges, coalition degrees, and vertex cover
  dual LP feasibility.
* `Cslib.GameTheory.vertexTightTime`, `Cslib.GameTheory.vertexCoverGhostScheme`: ghost primal-dual
  cross-monotonic cost-sharing scheme.
* `Cslib.GameTheory.vcTightGraph`, `Cslib.GameTheory.vcHostGraph`: bipartite counterexample and
  Section 15.5 host graph families.

## Main results

* `Cslib.GameTheory.vertexCoverCostSharingGame_isSubadditive`: subadditivity of vertex cover cost.
* `Cslib.GameTheory.IsVertexCoverDualFeasible.sum_le_cost`,
  `Cslib.GameTheory.IsVertexCoverDualFeasible.card_le_two_mul_sum_of_tight`: weak LP duality and
  tight-dual 2-approximation bound.
* `Cslib.GameTheory.sum_vertexTightTime_eq_one`,
  `Cslib.GameTheory.vertexCoverGhostScheme_isCrossMonotone`,
  `Cslib.GameTheory.vertexCoverGhostScheme_sum_le_cost`,
  `Cslib.GameTheory.vertexCoverGhostScheme_isBudgetBalanced_of_degree_le`: properties of the ghost
  primal-dual cost-sharing scheme.
* `Cslib.GameTheory.vcTightGraph_cost_univ`,
  `Cslib.GameTheory.vcTightGraph_ghostScheme_sum`: exact optimal cost `m` vs. ghost recovery
  `k + m / (k + 1)` on `vcTightGraph m k`.
* `Cslib.GameTheory.vcHostGraph_budgetBalance_le`,
  `Cslib.GameTheory.not_exists_vertexCover_crossMonotone_isBudgetBalanced`: **Exercise 15.3**
  ([JainMahdian2007], p. 410) — no cross-monotonic cost-sharing scheme for vertex cover is
  `Ω(1)`-budget-balanced.

## References

* [JainMahdian2007]
-/

public section

namespace Cslib.GameTheory

open Finset

/-! ## 1. Vertex cover cooperative cost-sharing game -/

section VertexCoverGame

variable {V : Type*}

/-- A set of vertices `c : Set V` is a vertex cover of `G.edgeSubgraph S` iff every edge
`e ∈ S` has an endpoint in `c`. -/
theorem isVertexCover_edgeSubgraph_iff (G : SimpleGraph V) (S : Finset G.edgeSet)
    (c : Set V) :
    (G.edgeSubgraph S).IsVertexCover c ↔ ∀ e ∈ S, ∃ v ∈ c, v ∈ e.val := by
  constructor
  · intro hc e he
    rcases e with ⟨e, hmem⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : (G.edgeSubgraph S).Adj u w :=
        (G.edgeSubgraph_adj S).2 ⟨⟨s(u, w), hmem⟩, he, rfl⟩
      rcases hc hadj with hu | hw
      · exact ⟨u, hu, Sym2.mem_mk_left u w⟩
      · exact ⟨w, hw, Sym2.mem_mk_right u w⟩
  · intro hc u w hadj
    obtain ⟨e, he, hval⟩ := (G.edgeSubgraph_adj S).1 hadj
    obtain ⟨v, hvc, hve⟩ := hc e he
    rw [hval, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact Or.inl hvc
    · exact Or.inr hvc

/-- The **vertex cover cost-sharing game** on a simple graph `G` ([JainMahdian2007], Exercise 15.3,
p. 410): agents are the edges `G.edgeSet`, and the cost `c(S)` of a coalition `S` is the minimum
cardinality of a vertex cover of `S`. -/
noncomputable def vertexCoverCostSharingGame (G : SimpleGraph V) : CostSharingGame G.edgeSet where
  cost S := ((G.edgeSubgraph S).vertexCoverNum.toNat : ℝ)
  cost_empty := by simp

theorem vertexCoverCostSharingGame_isNonneg (G : SimpleGraph V) :
    (vertexCoverCostSharingGame G).IsNonneg :=
  fun _ => Nat.cast_nonneg _

theorem vertexCoverCostSharingGame_cost_le_card (G : SimpleGraph V) {S : Finset G.edgeSet}
    {C : Finset V} (hC : ∀ e ∈ S, ∃ v ∈ C, v ∈ e.val) :
    (vertexCoverCostSharingGame G).cost S ≤ (C.card : ℝ) := by
  have hvc : (G.edgeSubgraph S).IsVertexCover (C : Set V) :=
    (isVertexCover_edgeSubgraph_iff G S (C : Set V)).2 fun e he => by
      simpa only [Finset.mem_coe] using hC e he
  have hle : (G.edgeSubgraph S).vertexCoverNum ≤ (C.card : ℕ∞) := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hvc.vertexCoverNum_le
  have hnat : (G.edgeSubgraph S).vertexCoverNum.toNat ≤ C.card :=
    ENat.toNat_le_of_le_natCast hle
  dsimp only [vertexCoverCostSharingGame]
  exact_mod_cast hnat

theorem exists_isVertexCover_card_eq_cost (G : SimpleGraph V) (S : Finset G.edgeSet) :
    ∃ C : Finset V, (∀ e ∈ S, ∃ v ∈ C, v ∈ e.val) ∧
      (C.card : ℝ) = (vertexCoverCostSharingGame G).cost S := by
  obtain ⟨s, hs_card, hs_vc⟩ := (G.edgeSubgraph S).vertexCoverNum_exists
  have hne : (G.edgeSubgraph S).vertexCoverNum ≠ ⊤ :=
    SimpleGraph.vertexCoverNum_ne_top_of_finite_edgeSet (G.edgeSet_edgeSubgraph_finite S)
  have hfin : s.Finite := Set.encard_ne_top_iff.1 (hs_card.symm ▸ hne)
  refine ⟨hfin.toFinset, fun e he => ?_, ?_⟩
  · obtain ⟨v, hvs, hve⟩ := (isVertexCover_edgeSubgraph_iff G S s).1 hs_vc e he
    exact ⟨v, hfin.mem_toFinset.2 hvs, hve⟩
  · have hcard : (hfin.toFinset.card : ℕ∞) = (G.edgeSubgraph S).vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hs_card]
    have htoNat : hfin.toFinset.card = (G.edgeSubgraph S).vertexCoverNum.toNat := by
      rw [← hcard, ENat.toNat_natCast]
    dsimp only [vertexCoverCostSharingGame]
    exact_mod_cast htoNat

theorem vertexCoverCostSharingGame_cost_mono (G : SimpleGraph V) {S T : Finset G.edgeSet}
    (hST : S ⊆ T) :
    (vertexCoverCostSharingGame G).cost S ≤ (vertexCoverCostSharingGame G).cost T := by
  obtain ⟨C, hC, hC_eq⟩ := exists_isVertexCover_card_eq_cost G T
  exact (vertexCoverCostSharingGame_cost_le_card G fun e he => hC e (hST he)).trans_eq hC_eq

theorem vertexCoverCostSharingGame_cost_le_edgeCard (G : SimpleGraph V) (S : Finset G.edgeSet) :
    (vertexCoverCostSharingGame G).cost S ≤ (S.card : ℝ) := by
  have hle := (G.edgeSubgraph S).vertexCoverNum_le_encard_edgeSet
  rw [G.edgeSet_edgeSubgraph S] at hle
  have hcard : (Subtype.val '' (S : Set G.edgeSet)).encard ≤ (S.card : ℕ∞) := by
    calc
      (Subtype.val '' (S : Set G.edgeSet)).encard ≤ (S : Set G.edgeSet).encard :=
        Set.encard_image_le Subtype.val _
      _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
  have hnat : (G.edgeSubgraph S).vertexCoverNum.toNat ≤ S.card :=
    ENat.toNat_le_of_le_natCast (hle.trans hcard)
  dsimp only [vertexCoverCostSharingGame]
  exact_mod_cast hnat

/-- Vertex cover cost-sharing games are subadditive: taking the union of optimal covers for `S₁`
and `S₂` covers `S₁ ∪ S₂`. -/
theorem vertexCoverCostSharingGame_isSubadditive [DecidableEq V] (G : SimpleGraph V) :
    (vertexCoverCostSharingGame G).IsSubadditive := by
  intro S₁ S₂ _
  obtain ⟨C₁, hC₁, hC₁_eq⟩ := exists_isVertexCover_card_eq_cost G S₁
  obtain ⟨C₂, hC₂, hC₂_eq⟩ := exists_isVertexCover_card_eq_cost G S₂
  have hU : ∀ e ∈ S₁ ∪ S₂, ∃ v ∈ C₁ ∪ C₂, v ∈ e.val := fun e he => by
    rcases Finset.mem_union.1 he with h₁ | h₂
    · obtain ⟨v, hv, hve⟩ := hC₁ e h₁
      exact ⟨v, Finset.mem_union_left _ hv, hve⟩
    · obtain ⟨v, hv, hve⟩ := hC₂ e h₂
      exact ⟨v, Finset.mem_union_right _ hv, hve⟩
  calc
    (vertexCoverCostSharingGame G).cost (S₁ ∪ S₂) ≤ ((C₁ ∪ C₂).card : ℝ) :=
      vertexCoverCostSharingGame_cost_le_card G hU
    _ ≤ (C₁.card : ℝ) + (C₂.card : ℝ) := by exact_mod_cast Finset.card_union_le C₁ C₂
    _ = (vertexCoverCostSharingGame G).cost S₁ + (vertexCoverCostSharingGame G).cost S₂ := by
      rw [hC₁_eq, hC₂_eq]

/-- Matching lower bound: if `M ⊆ S` is a set of pairwise vertex-disjoint edges, then every vertex
cover of `S` has size at least `|M|`. -/
theorem card_le_vertexCoverCostSharingGame_cost_of_matching (G : SimpleGraph V)
    {S M : Finset G.edgeSet} (hMS : M ⊆ S)
    (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁.val → v ∉ e₂.val) :
    (M.card : ℝ) ≤ (vertexCoverCostSharingGame G).cost S := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simpa using vertexCoverCostSharingGame_isNonneg G S
  obtain ⟨C, hC, hC_eq⟩ := exists_isVertexCover_card_eq_cost G S
  rw [← hC_eq]
  obtain ⟨v₀, _, _⟩ := hC e₀ (hMS he₀)
  choose f hfC hfe using fun e (he : e ∈ M) => hC e (hMS he)
  let g : G.edgeSet → V := fun e => if h : e ∈ M then f e h else v₀
  have hg_inj : Set.InjOn g (M : Set G.edgeSet) := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ M := he₁
    have he₂' : e₂ ∈ M := he₂
    have hf_eq : f e₁ he₁' = f e₂ he₂' := by simpa only [g, he₁', he₂', ↓reduceDIte] using heq
    by_contra hne
    exact hdisj e₁ he₁' e₂ he₂' hne (f e₁ he₁') (hfe e₁ he₁') (hf_eq ▸ hfe e₂ he₂')
  have hg_maps : Set.MapsTo g (M : Set G.edgeSet) (C : Set V) := by
    intro e he
    have he' : e ∈ M := he
    simpa only [g, he', ↓reduceDIte, Finset.mem_coe] using hfC e he'
  exact_mod_cast Finset.card_le_card_of_injOn g hg_maps hg_inj

end VertexCoverGame

/-! ## 2. Incident degrees, vertex cover dual LP, and tight-dual 2-approximation -/

section DualLP

variable {V : Type*}

/-- Edges in coalition `S` incident to vertex `v`. -/
noncomputable def incidentEdges {G : SimpleGraph V} (S : Finset G.edgeSet) (v : V) :
    Finset G.edgeSet :=
  open Classical in S.filter fun e => v ∈ e.val

@[simp]
theorem mem_incidentEdges {G : SimpleGraph V} {S : Finset G.edgeSet} {v : V} {e : G.edgeSet} :
    e ∈ incidentEdges S v ↔ e ∈ S ∧ v ∈ e.val := by
  classical
  simp [incidentEdges]

/-- Degree of vertex `v` in the edge coalition `S : Finset G.edgeSet`. -/
noncomputable def incidentDegree {G : SimpleGraph V} (S : Finset G.edgeSet) (v : V) : ℕ :=
  (incidentEdges S v).card

theorem incidentDegree_eq_card {G : SimpleGraph V} (S : Finset G.edgeSet) (v : V) :
    incidentDegree S v = (incidentEdges S v).card := by
  rfl

theorem incidentDegree_mono {G : SimpleGraph V} {S T : Finset G.edgeSet} (hST : S ⊆ T) (v : V) :
    incidentDegree S v ≤ incidentDegree T v :=
  Finset.card_le_card fun _ he =>
    mem_incidentEdges.2 ⟨hST (mem_incidentEdges.1 he).1, (mem_incidentEdges.1 he).2⟩

theorem incidentDegree_pos_of_mem {G : SimpleGraph V} {S : Finset G.edgeSet} {e : G.edgeSet}
    (he : e ∈ S) {v : V} (hv : v ∈ e.val) : 0 < incidentDegree S v :=
  Finset.card_pos.2 ⟨e, mem_incidentEdges.2 ⟨he, hv⟩⟩

/-- Feasibility for the vertex cover dual LP on edge coalition `S`: nonnegative edge weights
`α_e ≥ 0` such that the total weight incident to every vertex `v` is at most `1`. -/
@[expose] def IsVertexCoverDualFeasible (G : SimpleGraph V) (S : Finset G.edgeSet)
    (α : G.edgeSet → ℝ) : Prop :=
  (∀ e ∈ S, 0 ≤ α e) ∧ ∀ v : V, ∑ e ∈ incidentEdges S v, α e ≤ 1

/-- **Weak LP duality for vertex cover**: every dual-feasible edge weighting `α` on `S` sums to at
most the minimum vertex cover cost `c(S)`. -/
theorem IsVertexCoverDualFeasible.sum_le_cost {G : SimpleGraph V} {S : Finset G.edgeSet}
    {α : G.edgeSet → ℝ} (hα : IsVertexCoverDualFeasible G S α) :
    ∑ e ∈ S, α e ≤ (vertexCoverCostSharingGame G).cost S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  obtain ⟨hnn, hdeg⟩ := hα
  obtain ⟨C, hC, hC_eq⟩ := exists_isVertexCover_card_eq_cost G S
  rw [← hC_eq]
  obtain ⟨v₀, _, _⟩ := hC e₀ he₀
  choose assign hassign_mem hassign_inc using hC
  let f : G.edgeSet → V := fun e => if h : e ∈ S then assign e h else v₀
  have hmaps : ∀ e ∈ S, f e ∈ C := fun e he => by
    simp only [f, he, ↓reduceDIte]
    exact hassign_mem e he
  calc
    ∑ e ∈ S, α e = ∑ v ∈ C, ∑ e ∈ S with f e = v, α e :=
      (Finset.sum_fiberwise_of_maps_to hmaps α).symm
    _ ≤ ∑ v ∈ C, ∑ e ∈ incidentEdges S v, α e := by
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun e he _ => hnn e (mem_incidentEdges.1 he).1
      intro e he
      obtain ⟨heS, hfev⟩ := Finset.mem_filter.1 he
      have hass : assign e heS = v := by simpa only [f, heS, ↓reduceDIte] using hfev
      exact mem_incidentEdges.2 ⟨heS, hass ▸ hassign_inc e heS⟩
    _ ≤ ∑ _v ∈ C, (1 : ℝ) := Finset.sum_le_sum fun v _ => hdeg v
    _ = (C.card : ℝ) := by simp

/-- **Primal-dual 2-approximation bound** ([JainMahdian2007], Exercise 15.3, p. 410): if `α` is
dual-feasible on `S` and every vertex in a finite vertex cover `C` is tight
(`∑_{e ∈ incidentEdges S v} α_e = 1`), then `|C| ≤ 2 ∑_{e ∈ S} α_e` (so `C` is a 2-approximation
and `α` recovers at least `1 / 2` of `c(S)`). -/
theorem IsVertexCoverDualFeasible.card_le_two_mul_sum_of_tight {G : SimpleGraph V}
    {S : Finset G.edgeSet} {α : G.edgeSet → ℝ} (hα : IsVertexCoverDualFeasible G S α)
    {C : Finset V} (htight : ∀ v ∈ C, ∑ e ∈ incidentEdges S v, α e = 1) :
    (C.card : ℝ) ≤ 2 * ∑ e ∈ S, α e := by
  classical
  have hnn := hα.1
  calc
    (C.card : ℝ) = ∑ _v ∈ C, (1 : ℝ) := by simp
    _ = ∑ v ∈ C, ∑ e ∈ incidentEdges S v, α e :=
      Finset.sum_congr rfl fun v hv => (htight v hv).symm
    _ = ∑ v ∈ C, ∑ e ∈ S, if v ∈ e.val then α e else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp [mem_incidentEdges]
    _ = ∑ e ∈ S, ∑ v ∈ C, if v ∈ e.val then α e else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, ((C.filter fun v => v ∈ e.val).card : ℝ) * α e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ S, 2 * α e := by
      refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right ?_ (hnn e he)
      have hsub : C.filter (fun v => v ∈ e.val) ⊆ e.val.toFinset := fun v hv =>
        Sym2.mem_toFinset.2 (Finset.mem_filter.1 hv).2
      have hcard : (C.filter fun v => v ∈ e.val).card ≤ 2 :=
        (Finset.card_le_card hsub).trans_eq
          (Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property))
      exact_mod_cast hcard
    _ = 2 * ∑ e ∈ S, α e := (Finset.mul_sum _ _ _).symm

end DualLP

/-! ## 3. Ghost primal-dual cross-monotonic cost-sharing scheme -/

section GhostScheme

variable {V : Type*}

/-- Vertex tightness time `t_v(S) = 1 / deg_S(v)` in the vertex-cover ghost primal-dual process
([JainMahdian2007], Exercise 15.3, p. 410): every edge `e ∈ S` grows a ghost dual `α'_e(t) = t` at
rate `1`, so vertex `v` reaches `∑_{e ∈ incidentEdges S v} α'_e(t) = 1` at time `1 / deg_S(v)`. -/
noncomputable def vertexTightTime {G : SimpleGraph V} (S : Finset G.edgeSet) (v : V) : ℝ :=
  if incidentDegree S v = 0 then 0 else 1 / (incidentDegree S v : ℝ)

theorem vertexTightTime_nonneg {G : SimpleGraph V} (S : Finset G.edgeSet) (v : V) :
    0 ≤ vertexTightTime S v := by
  unfold vertexTightTime
  split_ifs <;> positivity

theorem vertexTightTime_of_pos {G : SimpleGraph V} {S : Finset G.edgeSet} {v : V}
    (hpos : 0 < incidentDegree S v) :
    vertexTightTime S v = 1 / (incidentDegree S v : ℝ) := by
  simp [vertexTightTime, hpos.ne']

/-- **Ghost tightness equation**: for every vertex `v` incident to at least one edge of `S`,
`∑_{e ∈ incidentEdges S v} vertexTightTime S v = 1`. -/
theorem sum_vertexTightTime_eq_one {G : SimpleGraph V} {S : Finset G.edgeSet} {v : V}
    (hpos : 0 < incidentDegree S v) :
    ∑ _e ∈ incidentEdges S v, vertexTightTime S v = 1 := by
  have hcast : (incidentDegree S v : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Finset.sum_const, nsmul_eq_mul, vertexTightTime_of_pos hpos]
  change (incidentDegree S v : ℝ) * (1 / (incidentDegree S v : ℝ)) = 1
  field_simp [hcast]

/-- Uniqueness of the ghost vertex tightness time: if `0 < deg_S(v)` and
`∑_{e ∈ incidentEdges S v} t = 1`, then `t = vertexTightTime S v`. -/
theorem eq_vertexTightTime_of_sum_eq_one {G : SimpleGraph V} {S : Finset G.edgeSet} {v : V}
    (hpos : 0 < incidentDegree S v) {t : ℝ}
    (ht : ∑ _e ∈ incidentEdges S v, t = 1) :
    t = vertexTightTime S v := by
  have hcast : (incidentDegree S v : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  rw [vertexTightTime_of_pos hpos]
  exact eq_div_of_mul_eq hcast (mul_comm t (incidentDegree S v : ℝ) ▸ ht)

theorem vertexTightTime_antitone {G : SimpleGraph V} {S T : Finset G.edgeSet} (hST : S ⊆ T)
    {v : V} (hpos : 0 < incidentDegree S v) :
    vertexTightTime T v ≤ vertexTightTime S v := by
  have hle : incidentDegree S v ≤ incidentDegree T v := incidentDegree_mono hST v
  have hTpos : 0 < incidentDegree T v := lt_of_lt_of_le hpos hle
  rw [vertexTightTime_of_pos hpos, vertexTightTime_of_pos hTpos]
  exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hle)

/-- The **ghost primal-dual cost-sharing scheme** for vertex cover ([JainMahdian2007],
Exercise 15.3, p. 410): each edge `e = {u, v} ∈ S` freezes when the first of its endpoints goes
tight in the ghost process, paying
`min (1 / deg_S(u)) (1 / deg_S(v)) = 1 / max (deg_S u) (deg_S v)`. -/
noncomputable def vertexCoverGhostScheme (G : SimpleGraph V) : CostSharingScheme G.edgeSet where
  share S e :=
    open Classical in
    if e ∈ S then
      e.val.toFinset.inf' (Sym2.toFinset_nonempty e.val) (vertexTightTime S)
    else 0
  share_eq_zero_of_not_mem := fun _ _ he => by simp [he]

theorem vertexCoverGhostScheme_share_of_mem {G : SimpleGraph V} {S : Finset G.edgeSet}
    {e : G.edgeSet} (he : e ∈ S) :
    open Classical in
    (vertexCoverGhostScheme G).share S e =
      e.val.toFinset.inf' (Sym2.toFinset_nonempty e.val) (vertexTightTime S) := by
  classical
  simp [vertexCoverGhostScheme, he]

theorem vertexCoverGhostScheme_share_mk {G : SimpleGraph V} {S : Finset G.edgeSet}
    {u w : V} {hmem : s(u, w) ∈ G.edgeSet} (he : (⟨s(u, w), hmem⟩ : G.edgeSet) ∈ S) :
    (vertexCoverGhostScheme G).share S ⟨s(u, w), hmem⟩ =
      min (vertexTightTime S u) (vertexTightTime S w) := by
  classical
  rw [vertexCoverGhostScheme_share_of_mem he]
  have hto : (s(u, w) : Sym2 V).toFinset = {u, w} := by
    ext x
    simp
  have hpair : ({u, w} : Finset V).inf' (by simp) (vertexTightTime S) =
      min (vertexTightTime S u) (vertexTightTime S w) := by
    rw [Finset.inf'_insert (H := Finset.singleton_nonempty w), Finset.inf'_singleton]
  simpa only [hto] using hpair

theorem vertexCoverGhostScheme_share_mk_eq_one_div_max {G : SimpleGraph V} {S : Finset G.edgeSet}
    {u w : V} {hmem : s(u, w) ∈ G.edgeSet} (he : (⟨s(u, w), hmem⟩ : G.edgeSet) ∈ S) :
    (vertexCoverGhostScheme G).share S ⟨s(u, w), hmem⟩ =
      1 / ((max (incidentDegree S u) (incidentDegree S w) : ℕ) : ℝ) := by
  rw [vertexCoverGhostScheme_share_mk he]
  have hu : 0 < incidentDegree S u :=
    incidentDegree_pos_of_mem he (Sym2.mem_mk_left u w)
  have hw : 0 < incidentDegree S w :=
    incidentDegree_pos_of_mem he (Sym2.mem_mk_right u w)
  rw [vertexTightTime_of_pos hu, vertexTightTime_of_pos hw]
  rcases le_total (incidentDegree S u) (incidentDegree S w) with h | h
  · rw [max_eq_right h,
      min_eq_right (one_div_le_one_div_of_le (by exact_mod_cast hu) (by exact_mod_cast h))]
  · rw [max_eq_left h,
      min_eq_left (one_div_le_one_div_of_le (by exact_mod_cast hw) (by exact_mod_cast h))]

theorem vertexCoverGhostScheme_isNonneg (G : SimpleGraph V) :
    (vertexCoverGhostScheme G).IsNonneg := by
  classical
  intro S e
  by_cases he : e ∈ S
  · rw [vertexCoverGhostScheme_share_of_mem he]
    exact Finset.le_inf' _ _ fun v _ => vertexTightTime_nonneg S v
  · rw [(vertexCoverGhostScheme G).share_eq_zero_of_not_mem he]

/-- **Cross-monotonicity of `vertexCoverGhostScheme`** ([JainMahdian2007], Exercise 15.3, p. 410):
adding edges to `S` can only increase vertex degrees, lowering vertex tightness times and hence
lowering every edge's cost share. -/
theorem vertexCoverGhostScheme_isCrossMonotone (G : SimpleGraph V) :
    (vertexCoverGhostScheme G).IsCrossMonotone := by
  classical
  intro S T hST e heS
  rw [vertexCoverGhostScheme_share_of_mem heS, vertexCoverGhostScheme_share_of_mem (hST heS)]
  refine Finset.le_inf' _ _ fun v hv => ?_
  have hpos : 0 < incidentDegree S v :=
    incidentDegree_pos_of_mem heS (Sym2.mem_toFinset.1 hv)
  exact (Finset.inf'_le (vertexTightTime T) hv).trans (vertexTightTime_antitone hST hpos)

/-- Every coalition's ghost cost shares form a feasible solution to the vertex cover dual LP. -/
theorem vertexCoverGhostScheme_isDualFeasible (G : SimpleGraph V) (S : Finset G.edgeSet) :
    IsVertexCoverDualFeasible G S ((vertexCoverGhostScheme G).share S) := by
  classical
  refine ⟨fun e _ => vertexCoverGhostScheme_isNonneg G S e, fun v => ?_⟩
  by_cases hpos : 0 < incidentDegree S v
  · calc
      ∑ e ∈ incidentEdges S v, (vertexCoverGhostScheme G).share S e
          ≤ ∑ _e ∈ incidentEdges S v, vertexTightTime S v := by
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨heS, hve⟩ := mem_incidentEdges.1 he
            rw [vertexCoverGhostScheme_share_of_mem heS]
            exact Finset.inf'_le (vertexTightTime S) (Sym2.mem_toFinset.2 hve)
      _ = 1 := sum_vertexTightTime_eq_one hpos
  · have hzero : (incidentEdges S v).card = 0 := Nat.eq_zero_of_not_pos hpos
    simp [Finset.card_eq_zero.1 hzero]

/-- **Competitiveness (no overcharging)** of `vertexCoverGhostScheme`: on every coalition `S`, the
sum of ghost cost shares is at most the minimum vertex cover cost `c(S)`. -/
theorem vertexCoverGhostScheme_sum_le_cost (G : SimpleGraph V) (S : Finset G.edgeSet) :
    ∑ e ∈ S, (vertexCoverGhostScheme G).share S e ≤ (vertexCoverCostSharingGame G).cost S :=
  (vertexCoverGhostScheme_isDualFeasible G S).sum_le_cost

/-- Positive degree-bounded budget-balance guarantee: if every vertex has degree at most `Δ ≥ 1`
in `S` for all `S`, then `vertexCoverGhostScheme G` is `(1 / Δ)`-budget-balanced. -/
theorem vertexCoverGhostScheme_isBudgetBalanced_of_degree_le (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ (S : Finset G.edgeSet) (v : V), incidentDegree S v ≤ Δ) :
    (vertexCoverGhostScheme G).IsBudgetBalanced (vertexCoverCostSharingGame G) (1 / (Δ : ℝ)) := by
  classical
  intro S
  refine ⟨?_, vertexCoverGhostScheme_sum_le_cost G S⟩
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hshare_ge : ∀ e ∈ S, (1 / (Δ : ℝ)) ≤ (vertexCoverGhostScheme G).share S e := fun e he => by
    rw [vertexCoverGhostScheme_share_of_mem he]
    refine Finset.le_inf' _ _ fun v hv => ?_
    have hpos : 0 < incidentDegree S v :=
      incidentDegree_pos_of_mem he (Sym2.mem_toFinset.1 hv)
    rw [vertexTightTime_of_pos hpos]
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hdeg S v)
  calc
    (1 / (Δ : ℝ)) * (vertexCoverCostSharingGame G).cost S
        ≤ (1 / (Δ : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left (vertexCoverCostSharingGame_cost_le_edgeCard G S)
            (by positivity)
    _ = ∑ _e ∈ S, (1 / (Δ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ S, (vertexCoverGhostScheme G).share S e := Finset.sum_le_sum hshare_ge

end GhostScheme

/-! ## 4. Bipartite counterexample and `Ω(1)` impossibility (Exercise 15.3) -/

section LowerBound

/-- Complete bipartite host graph `K_{m, k + m}` on `Fin m ⊕ Fin (k + m)` used in the Section 15.5
averaging lower bound for vertex cover cost sharing ([JainMahdian2007], Exercise 15.3, p. 410). -/
abbrev vcHostGraph (m k : ℕ) : SimpleGraph (Fin m ⊕ Fin (k + m)) :=
  completeBipartiteGraph (Fin m) (Fin (k + m))

/-- The edge joining left vertex `inl i` and right vertex `inr j` in `vcHostGraph m k`. -/
private def bipartiteEdge (m k : ℕ) (i : Fin m) (j : Fin (k + m)) : (vcHostGraph m k).edgeSet :=
  ⟨s(Sum.inl i, Sum.inr j), Or.inl ⟨rfl, rfl⟩⟩

private theorem bipartiteEdge_eq_iff {m k : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin (k + m)} :
    bipartiteEdge m k i₁ j₁ = bipartiteEdge m k i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hs : s(Sum.inl i₁, Sum.inr j₁) = s(Sum.inl i₂, Sum.inr j₂) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨hi, hj⟩ | ⟨hbad, _⟩
    · exact ⟨Sum.inl.inj hi, Sum.inr.inj hj⟩
    · cases hbad
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The `m * k` complete-bipartite edges connecting every left vertex `inl i` to the first `k`
permuted right vertices `inr (π (castAdd m r))`. -/
private def vcBiEdges (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) :
    Finset (vcHostGraph m k).edgeSet :=
  (Finset.univ : Finset (Fin m × Fin k)).image fun p =>
    bipartiteEdge m k p.1 (π (Fin.castAdd m p.2))

/-- The `m`-edge matching connecting each left vertex `inl i` to `inr (π (natAdd k i))`. -/
private def vcMatchEdges (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) :
    Finset (vcHostGraph m k).edgeSet :=
  (Finset.univ : Finset (Fin m)).image fun i =>
    bipartiteEdge m k i (π (Fin.natAdd k i))

/-- The permuted sample coalition `S_π = vcBiEdges m k π ∪ vcMatchEdges m k π` inside
`vcHostGraph m k`. -/
private def vcSlice (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) :
    Finset (vcHostGraph m k).edgeSet :=
  vcBiEdges m k π ∪ vcMatchEdges m k π

/-- Standalone bipartite counterexample graph `vcTightGraph m k` on `Fin m ⊕ Fin (k + m)` for
**Exercise 15.3** ([JainMahdian2007], p. 410): complete bipartite `K_{m, k}` between left vertices
`Fin m` and the first `k` right vertices `Fin.castAdd m r`, plus an `m`-edge matching joining each
left vertex `i` to `Fin.natAdd k i`. -/
def vcTightGraph (m k : ℕ) : SimpleGraph (Fin m ⊕ Fin (k + m)) where
  Adj u w :=
    match u, w with
    | .inl i, .inr j => j.val < k ∨ j = Fin.natAdd k i
    | .inr j, .inl i => j.val < k ∨ j = Fin.natAdd k i
    | _, _ => False
  symm := ⟨fun u w h => by cases u <;> cases w <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

instance (m k : ℕ) : DecidableRel (vcTightGraph m k).Adj := fun u w =>
  match u, w with
  | .inl i, .inr j => inferInstanceAs (Decidable (j.val < k ∨ j = Fin.natAdd k i))
  | .inr j, .inl i => inferInstanceAs (Decidable (j.val < k ∨ j = Fin.natAdd k i))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private theorem vcBiEdges_disjoint_vcMatchEdges (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) :
    Disjoint (vcBiEdges m k π) (vcMatchEdges m k π) := by
  rw [Finset.disjoint_left]
  intro e hbi hmat
  obtain ⟨⟨i₁, r⟩, _, rfl⟩ := Finset.mem_image.1 hbi
  obtain ⟨i₂, _, heq⟩ := Finset.mem_image.1 hmat
  have hj : Fin.natAdd k i₂ = Fin.castAdd m r := π.injective (bipartiteEdge_eq_iff.1 heq).2
  have hval := congrArg Fin.val hj
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

/-- Shared exact-cost lemma for bipartite edge coalitions `S` on `Fin m ⊕ R` where every edge has
a left endpoint (`Sum.inl`) and `S` contains a matching `i ↦ {inl i, inr (w i)}` for an injective
`w : Fin m → R`: the minimum vertex cover size is exactly `m`. -/
private theorem cost_eq_left_card_of_bipartite_matching {m : ℕ} {R : Type*}
    (G : SimpleGraph (Fin m ⊕ R)) (S : Finset G.edgeSet)
    (hleft : ∀ e ∈ S, ∃ i : Fin m, Sum.inl i ∈ e.val)
    (w : Fin m → R) (hw_inj : Function.Injective w)
    (hw_mem : ∀ i : Fin m, ∃ h : s(Sum.inl i, Sum.inr (w i)) ∈ G.edgeSet,
      (⟨s(Sum.inl i, Sum.inr (w i)), h⟩ : G.edgeSet) ∈ S) :
    (vertexCoverCostSharingGame G).cost S = (m : ℝ) := by
  classical
  refine le_antisymm ?_ ?_
  · let L : Finset (Fin m ⊕ R) := Finset.univ.image Sum.inl
    have hLcard : L.card = m := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hLcover : ∀ e ∈ S, ∃ v ∈ L, v ∈ e.val := fun e he => by
      obtain ⟨i, hi⟩ := hleft e he
      exact ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
    exact (vertexCoverCostSharingGame_cost_le_card G hLcover).trans_eq (by exact_mod_cast hLcard)
  · choose hw_edge hw_in using hw_mem
    let matchEdge : Fin m → G.edgeSet := fun i => ⟨s(Sum.inl i, Sum.inr (w i)), hw_edge i⟩
    have hmatch_inj : Function.Injective matchEdge := fun i₁ i₂ h => by
      have hs : s(Sum.inl i₁, Sum.inr (w i₁)) = s(Sum.inl i₂, Sum.inr (w i₂)) :=
        congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨hi, _⟩ | ⟨hbad, _⟩
      · exact Sum.inl.inj hi
      · cases hbad
    let M : Finset G.edgeSet := Finset.univ.image matchEdge
    have hMsub : M ⊆ S := Finset.image_subset_iff.2 fun i _ => hw_in i
    have hMcard : M.card = m := by
      rw [Finset.card_image_of_injective _ hmatch_inj, Finset.card_univ, Fintype.card_fin]
    have hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v, v ∈ e₁.val → v ∉ e₂.val := by
      intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.1 he₂
      have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      simp only [matchEdge, Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact hi_ne (Sum.inl.inj h)
      · cases h
      · cases h
      · exact hi_ne (hw_inj (Sum.inr.inj h))
    simpa only [hMcard] using
      card_le_vertexCoverCostSharingGame_cost_of_matching G hMsub hMdisj

/-- Every permuted slice `vcSlice m k π` has exact minimum vertex cover cost `m`. -/
private theorem vcSlice_cost (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) :
    (vertexCoverCostSharingGame (vcHostGraph m k)).cost (vcSlice m k π) = (m : ℝ) :=
  cost_eq_left_card_of_bipartite_matching (vcHostGraph m k) (vcSlice m k π)
    (fun e he => by
      rcases Finset.mem_union.1 he with hbi | hmat
      · obtain ⟨⟨i, r⟩, _, rfl⟩ := Finset.mem_image.1 hbi
        exact ⟨i, Sym2.mem_mk_left _ _⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hmat
        exact ⟨i, Sym2.mem_mk_left _ _⟩)
    (fun i => π (Fin.natAdd k i))
    (fun i₁ i₂ h => Fin.ext (by
      have hval := congrArg Fin.val (π.injective h)
      simp only [Fin.val_natAdd] at hval
      omega))
    (fun i => ⟨Or.inl ⟨rfl, rfl⟩,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)

private theorem vcBiEdges_cost_le (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) :
    (vertexCoverCostSharingGame (vcHostGraph m k)).cost (vcBiEdges m k π) ≤ (k : ℝ) := by
  let B : Finset (Fin m ⊕ Fin (k + m)) :=
    (Finset.univ : Finset (Fin k)).image fun r => Sum.inr (π (Fin.castAdd m r))
  have hBcard : B.card = k := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have h' := π.injective (Sum.inr.inj h)
      exact Fin.ext (by simpa using congrArg Fin.val h')), Finset.card_univ, Fintype.card_fin]
  have hBcover : ∀ e ∈ vcBiEdges m k π, ∃ v ∈ B, v ∈ e.val := by
    intro e he
    obtain ⟨⟨i, r⟩, _, rfl⟩ := Finset.mem_image.1 he
    exact ⟨Sum.inr (π (Fin.castAdd m r)),
      Finset.mem_image_of_mem _ (Finset.mem_univ r), Sym2.mem_mk_right _ _⟩
  exact (vertexCoverCostSharingGame_cost_le_card (vcHostGraph m k) hBcover).trans_eq
    (by exact_mod_cast hBcard)

/-! ### Exact `O(1)`-budget-balance failure of `vertexCoverGhostScheme` on `vcTightGraph m k` -/

private def vcTightBiEdge (m k : ℕ) (i : Fin m) (r : Fin k) : (vcTightGraph m k).edgeSet :=
  ⟨s(Sum.inl i, Sum.inr (Fin.castAdd m r)), Or.inl r.isLt⟩

private def vcTightMatchEdge (m k : ℕ) (i : Fin m) : (vcTightGraph m k).edgeSet :=
  ⟨s(Sum.inl i, Sum.inr (Fin.natAdd k i)), Or.inr rfl⟩

private theorem vcTightBiEdge_eq_iff {m k : ℕ} {i₁ i₂ : Fin m} {r₁ r₂ : Fin k} :
    vcTightBiEdge m k i₁ r₁ = vcTightBiEdge m k i₂ r₂ ↔ i₁ = i₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    have hs := congrArg Subtype.val h
    simp only [vcTightBiEdge, Sym2.eq_iff] at hs
    rcases hs with ⟨hi, hr⟩ | ⟨hbad, _⟩
    · exact ⟨Sum.inl.inj hi, Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj hr))⟩
    · cases hbad
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem vcTightMatchEdge_injective (m k : ℕ) :
    Function.Injective (vcTightMatchEdge m k) := by
  intro i₁ i₂ h
  have hs := congrArg Subtype.val h
  simp only [vcTightMatchEdge, Sym2.eq_iff] at hs
  rcases hs with ⟨hi, _⟩ | ⟨hbad, _⟩
  · exact Sum.inl.inj hi
  · cases hbad

private theorem vcTightBiEdge_ne_matchEdge {m k : ℕ} (i₁ i₂ : Fin m) (r : Fin k) :
    vcTightBiEdge m k i₁ r ≠ vcTightMatchEdge m k i₂ := by
  intro h
  have hs := congrArg Subtype.val h
  simp only [vcTightBiEdge, vcTightMatchEdge, Sym2.eq_iff] at hs
  rcases hs with ⟨_, hj⟩ | ⟨hbad, _⟩
  · have hval := congrArg Fin.val (Sum.inr.inj hj)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  · cases hbad

/-- The bipartite edges of `vcTightGraph m k` connecting `Fin m` to the `k` hub vertices. -/
private def vcTightBiEdges (m k : ℕ) : Finset (vcTightGraph m k).edgeSet :=
  (Finset.univ : Finset (Fin m × Fin k)).image fun p => vcTightBiEdge m k p.1 p.2

/-- The `m`-edge matching of `vcTightGraph m k` connecting `i` to `Fin.natAdd k i`. -/
private def vcTightMatchEdges (m k : ℕ) : Finset (vcTightGraph m k).edgeSet :=
  (Finset.univ : Finset (Fin m)).image (vcTightMatchEdge m k)

private theorem vcTightGraph_edgeSet_eq_union (m k : ℕ) :
    (Finset.univ : Finset (vcTightGraph m k).edgeSet) =
      vcTightBiEdges m k ∪ vcTightMatchEdges m k := by
  ext ⟨e, hmem⟩
  simp only [Finset.mem_univ, Finset.mem_union, vcTightBiEdges, vcTightMatchEdges,
    Finset.mem_image, true_and, true_iff]
  induction e using Sym2.ind with
  | _ u w =>
    cases u with
    | inl i =>
      cases w with
      | inl _ => exact False.elim hmem
      | inr j =>
        rcases hmem with hlt | rfl
        · left
          refine ⟨(i, ⟨j.val, hlt⟩), Subtype.ext ?_⟩
          change s(Sum.inl i, Sum.inr (Fin.castAdd m ⟨j.val, hlt⟩)) = s(Sum.inl i, Sum.inr j)
          congr 2
        · right
          exact ⟨i, Subtype.ext rfl⟩
    | inr j =>
      cases w with
      | inl i =>
        rcases hmem with hlt | rfl
        · left
          refine ⟨(i, ⟨j.val, hlt⟩), Subtype.ext ?_⟩
          change s(Sum.inl i, Sum.inr (Fin.castAdd m ⟨j.val, hlt⟩)) = s(Sum.inr j, Sum.inl i)
          rw [Sym2.eq_swap]
          congr 2
        · right
          exact ⟨i, Subtype.ext (Sym2.eq_swap)⟩
      | inr _ => exact False.elim hmem

private theorem vcTightBiEdges_disjoint_vcTightMatchEdges (m k : ℕ) :
    Disjoint (vcTightBiEdges m k) (vcTightMatchEdges m k) := by
  rw [Finset.disjoint_left]
  intro e hbi hmat
  obtain ⟨⟨i₁, r⟩, _, rfl⟩ := Finset.mem_image.1 hbi
  obtain ⟨i₂, _, heq⟩ := Finset.mem_image.1 hmat
  exact vcTightBiEdge_ne_matchEdge i₁ i₂ r heq.symm

/-- **Optimal vertex cover cost of `vcTightGraph m k`**: the grand coalition has exact minimum
vertex cover size `m`. -/
theorem vcTightGraph_cost_univ (m k : ℕ) :
    (vertexCoverCostSharingGame (vcTightGraph m k)).cost Finset.univ = (m : ℝ) :=
  cost_eq_left_card_of_bipartite_matching (vcTightGraph m k) Finset.univ
    (fun e he => by
      rw [vcTightGraph_edgeSet_eq_union] at he
      rcases Finset.mem_union.1 he with hbi | hmat
      · obtain ⟨⟨i, r⟩, _, rfl⟩ := Finset.mem_image.1 hbi
        exact ⟨i, Sym2.mem_mk_left _ _⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hmat
        exact ⟨i, Sym2.mem_mk_left _ _⟩)
    (Fin.natAdd k)
    (fun i₁ i₂ h => Fin.ext (by
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hval
      omega))
    (fun i => ⟨Or.inr rfl, Finset.mem_univ _⟩)

private theorem vcTightGraph_deg_inl (m k : ℕ) (i : Fin m) :
    incidentDegree (G := vcTightGraph m k) Finset.univ (Sum.inl i) = k + 1 := by
  have hinc : incidentEdges (G := vcTightGraph m k) Finset.univ (Sum.inl i) =
      insert (vcTightMatchEdge m k i)
        ((Finset.univ : Finset (Fin k)).image (vcTightBiEdge m k i)) := by
    ext e
    simp only [mem_incidentEdges, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hmem
      have heU : e ∈ vcTightBiEdges m k ∪ vcTightMatchEdges m k := by
        rw [← vcTightGraph_edgeSet_eq_union]; exact Finset.mem_univ e
      rcases Finset.mem_union.1 heU with hbi | hmat
      · obtain ⟨⟨i', r⟩, _, rfl⟩ := Finset.mem_image.1 hbi
        simp only [vcTightBiEdge, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        subst hmem
        exact Or.inr ⟨r, rfl⟩
      · obtain ⟨i', _, rfl⟩ := Finset.mem_image.1 hmat
        simp only [vcTightMatchEdge, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        subst hmem
        exact Or.inl rfl
    · rintro (rfl | ⟨r, rfl⟩)
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_left _ _
  rw [incidentDegree, hinc, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective _ fun r₁ r₂ h => (vcTightBiEdge_eq_iff.1 h).2,
      Finset.card_univ, Fintype.card_fin]
  · intro hmem
    obtain ⟨r, _, heq⟩ := Finset.mem_image.1 hmem
    exact vcTightBiEdge_ne_matchEdge i i r heq

private theorem vcTightGraph_deg_inr_castAdd (m k : ℕ) (r : Fin k) :
    incidentDegree (G := vcTightGraph m k) Finset.univ (Sum.inr (Fin.castAdd m r)) = m := by
  have hinc : incidentEdges (G := vcTightGraph m k) Finset.univ (Sum.inr (Fin.castAdd m r)) =
      (Finset.univ : Finset (Fin m)).image fun i => vcTightBiEdge m k i r := by
    ext e
    simp only [mem_incidentEdges, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hmem
      have heU : e ∈ vcTightBiEdges m k ∪ vcTightMatchEdges m k := by
        rw [← vcTightGraph_edgeSet_eq_union]; exact Finset.mem_univ e
      rcases Finset.mem_union.1 heU with hbi | hmat
      · obtain ⟨⟨i, r'⟩, _, rfl⟩ := Finset.mem_image.1 hbi
        simp only [vcTightBiEdge, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        have hr : r = r' := Fin.ext (by simpa using congrArg Fin.val hmem)
        subst hr
        exact ⟨i, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hmat
        simp only [vcTightMatchEdge, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        have hval := congrArg Fin.val hmem
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
    · rintro ⟨i, rfl⟩
      exact Sym2.mem_mk_right _ _
  rw [incidentDegree, hinc,
    Finset.card_image_of_injective _ fun i₁ i₂ h => (vcTightBiEdge_eq_iff.1 h).1,
    Finset.card_univ, Fintype.card_fin]

private theorem vcTightGraph_deg_inr_natAdd (m k : ℕ) (i : Fin m) :
    incidentDegree (G := vcTightGraph m k) Finset.univ (Sum.inr (Fin.natAdd k i)) = 1 := by
  have hinc : incidentEdges (G := vcTightGraph m k) Finset.univ (Sum.inr (Fin.natAdd k i)) =
      {vcTightMatchEdge m k i} := by
    ext e
    simp only [mem_incidentEdges, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hmem
      have heU : e ∈ vcTightBiEdges m k ∪ vcTightMatchEdges m k := by
        rw [← vcTightGraph_edgeSet_eq_union]; exact Finset.mem_univ e
      rcases Finset.mem_union.1 heU with hbi | hmat
      · obtain ⟨⟨i', r⟩, _, rfl⟩ := Finset.mem_image.1 hbi
        simp only [vcTightBiEdge, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        have hval := congrArg Fin.val hmem
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      · obtain ⟨i', _, rfl⟩ := Finset.mem_image.1 hmat
        simp only [vcTightMatchEdge, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        have hval := congrArg Fin.val hmem
        simp only [Fin.val_natAdd] at hval
        have hi : i = i' := Fin.ext (by omega)
        subst hi
        rfl
    · rintro rfl
      exact Sym2.mem_mk_right _ _
  rw [incidentDegree, hinc, Finset.card_singleton]

/-- **Failure of `O(1)` budget balance for `vertexCoverGhostScheme`** ([JainMahdian2007],
Exercise 15.3, p. 410): on `vcTightGraph m k` with `k + 1 ≤ m`, optimal vertex cover cost is `m`
(`vcTightGraph_cost_univ`), whereas `vertexCoverGhostScheme` recovers exactly `k + m / (k + 1)`
(ratio `k / m + 1 / (k + 1) → 0`). -/
theorem vcTightGraph_ghostScheme_sum {m k : ℕ} (hkm : k + 1 ≤ m) :
    ∑ e : (vcTightGraph m k).edgeSet,
      (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e =
        (k : ℝ) + (m : ℝ) / ((k : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsplit :
      ∑ e : (vcTightGraph m k).edgeSet,
        (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e =
      (∑ e ∈ vcTightBiEdges m k,
        (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e) +
      ∑ e ∈ vcTightMatchEdges m k,
        (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e := by
    calc
      ∑ e : (vcTightGraph m k).edgeSet,
          (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e
          = ∑ e ∈ vcTightBiEdges m k ∪ vcTightMatchEdges m k,
              (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e :=
            Finset.sum_congr (vcTightGraph_edgeSet_eq_union m k) fun _ _ => rfl
      _ = _ := Finset.sum_union (vcTightBiEdges_disjoint_vcTightMatchEdges m k)
  have hbi : ∑ e ∈ vcTightBiEdges m k,
      (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e = (k : ℝ) := by
    rw [vcTightBiEdges, Finset.sum_image (fun p₁ _ p₂ _ h =>
      Prod.ext (vcTightBiEdge_eq_iff.1 h).1 (vcTightBiEdge_eq_iff.1 h).2)]
    have hterm (p : Fin m × Fin k) :
        (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ (vcTightBiEdge m k p.1 p.2) =
          1 / (m : ℝ) := by
      have hadj : (vcTightGraph m k).Adj (Sum.inl p.1) (Sum.inr (Fin.castAdd m p.2)) :=
        Or.inl p.2.isLt
      have hmem : (⟨s(Sum.inl p.1, Sum.inr (Fin.castAdd m p.2)), hadj⟩ :
          (vcTightGraph m k).edgeSet) ∈ Finset.univ := Finset.mem_univ _
      change (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ
        ⟨s(Sum.inl p.1, Sum.inr (Fin.castAdd m p.2)), hadj⟩ = 1 / (m : ℝ)
      rw [vertexCoverGhostScheme_share_mk_eq_one_div_max hmem,
        vcTightGraph_deg_inl, vcTightGraph_deg_inr_castAdd, max_eq_right hkm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hm_pos.ne']
  have hmat : ∑ e ∈ vcTightMatchEdges m k,
      (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ e =
        (m : ℝ) / ((k : ℝ) + 1) := by
    rw [vcTightMatchEdges, Finset.sum_image (fun i₁ _ i₂ _ h => vcTightMatchEdge_injective m k h)]
    have hterm (i : Fin m) :
        (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ (vcTightMatchEdge m k i) =
          1 / ((k : ℝ) + 1) := by
      have hadj : (vcTightGraph m k).Adj (Sum.inl i) (Sum.inr (Fin.natAdd k i)) := Or.inr rfl
      have hmem : (⟨s(Sum.inl i, Sum.inr (Fin.natAdd k i)), hadj⟩ :
          (vcTightGraph m k).edgeSet) ∈ Finset.univ := Finset.mem_univ _
      change (vertexCoverGhostScheme (vcTightGraph m k)).share Finset.univ
        ⟨s(Sum.inl i, Sum.inr (Fin.natAdd k i)), hadj⟩ = 1 / ((k : ℝ) + 1)
      rw [vertexCoverGhostScheme_share_mk_eq_one_div_max hmem,
        vcTightGraph_deg_inl, vcTightGraph_deg_inr_natAdd, max_eq_left (by omega : 1 ≤ k + 1),
        Nat.cast_add, Nat.cast_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
  rw [hsplit, hbi, hmat]

/-! ### General `Ω(1)` budget-balance impossibility for ALL cross-monotonic schemes -/

/-- Index map embedding `Fin (k + 1)` into `{0, …, k - 1} ∪ {k + i} ⊆ Fin (k + m)`. -/
private def starIndex (m k : ℕ) (i : Fin m) (r : Fin (k + 1)) : Fin (k + m) :=
  if h : r.val < k then Fin.castAdd m ⟨r.val, h⟩ else Fin.natAdd k i

private theorem starIndex_last (m k : ℕ) (i : Fin m) :
    starIndex m k i (Fin.last k) = Fin.natAdd k i := by
  simp [starIndex]

private theorem starIndex_injective (m k : ℕ) (i : Fin m) :
    Function.Injective (starIndex m k i) := by
  intro r₁ r₂ h
  unfold starIndex at h
  split_ifs at h with h₁ h₂ h₂
  · exact Fin.ext (by simpa using congrArg Fin.val h)
  · have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  · have hval := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  · exact Fin.ext (by omega)

/-- The `(k + 1)`-edge star centered at `inl i` inside `vcSlice m k π`. -/
private def vcStar (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) (i : Fin m) :
    Finset (vcHostGraph m k).edgeSet :=
  (Finset.univ : Finset (Fin (k + 1))).image fun r =>
    bipartiteEdge m k i (π (starIndex m k i r))

private theorem vcStar_subset_vcSlice (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) (i : Fin m) :
    vcStar m k π i ⊆ vcSlice m k π := by
  intro e he
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 he
  unfold starIndex
  split_ifs with hr
  · exact Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, (⟨r.val, hr⟩ : Fin k))))
  · exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem matchEdge_mem_vcStar (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) (i : Fin m) :
    bipartiteEdge m k i (π (Fin.natAdd k i)) ∈ vcStar m k π i := by
  rw [← starIndex_last m k i]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last k))

private theorem vcStar_cost_le_one (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) (i : Fin m) :
    (vertexCoverCostSharingGame (vcHostGraph m k)).cost (vcStar m k π i) ≤ 1 := by
  have hcov : ∀ e ∈ vcStar m k π i,
      ∃ v ∈ ({Sum.inl i} : Finset (Fin m ⊕ Fin (k + m))), v ∈ e.val := by
    intro e he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 he
    exact ⟨Sum.inl i, Finset.mem_singleton_self _, Sym2.mem_mk_left _ _⟩
  simpa only [Finset.card_singleton, Nat.cast_one] using
    vertexCoverCostSharingGame_cost_le_card (vcHostGraph m k) hcov

/-- Transposition swapping `starIndex m k i r` and `Fin.natAdd k i`, preserving the star
`vcStar m k π i` while cycling the distinguished matching edge across all `k + 1` star edges. -/
private def starSwap (m k : ℕ) (i : Fin m) (r : Fin (k + 1)) : Equiv.Perm (Fin (k + m)) :=
  Equiv.swap (starIndex m k i r) (Fin.natAdd k i)

private theorem starSwap_apply_starIndex (m k : ℕ) (i : Fin m) (r r' : Fin (k + 1)) :
    starSwap m k i r (starIndex m k i r') =
      starIndex m k i (Equiv.swap r (Fin.last k) r') := by
  have hinj := starIndex_injective m k i
  unfold starSwap
  rw [← starIndex_last m k i]
  by_cases h1 : r' = r
  · subst h1; simp
  · by_cases h2 : r' = Fin.last k
    · subst h2; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (hinj.ne h1) (hinj.ne h2),
        Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem vcStar_mul_starSwap (m k : ℕ) (π : Equiv.Perm (Fin (k + m))) (i : Fin m)
    (r : Fin (k + 1)) :
    vcStar m k (π * starSwap m k i r) i = vcStar m k π i := by
  ext e
  simp only [vcStar, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
    starSwap_apply_starIndex]
  constructor
  · rintro ⟨r', rfl⟩
    exact ⟨Equiv.swap r (Fin.last k) r', rfl⟩
  · rintro ⟨r', rfl⟩
    exact ⟨Equiv.swap r (Fin.last k) r', by simp⟩

/-- **Exact finite double-counting bound for vertex cover** ([JainMahdian2007], Exercise 15.3,
p. 410): for every `m ≥ 1`, `k ≥ 0`, and every cross-monotonic `γ`-budget-balanced cost-sharing
scheme `ξ` on `vcHostGraph m k` (without assuming nonnegativity),
`γ ≤ k / m + 1 / (k + 1)`. -/
theorem vcHostGraph_budgetBalance_le {m k : ℕ} [NeZero m]
    {ξ : CostSharingScheme (vcHostGraph m k).edgeSet} {γ : ℝ}
    (hcm : ξ.IsCrossMonotone)
    (hbb : ξ.IsBudgetBalanced (vertexCoverCostSharingGame (vcHostGraph m k)) γ) :
    γ ≤ (k : ℝ) / (m : ℝ) + 1 / ((k : ℝ) + 1) := by
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin (k + m))) : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (k + m)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- Pointwise upper bound on `∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e`.
  have hslice_le (π : Equiv.Perm (Fin (k + m))) :
      ∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e ≤
        (k : ℝ) + ∑ i : Fin m,
          ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) := by
    have hsplit : ∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e =
        (∑ e ∈ vcBiEdges m k π, ξ.share (vcSlice m k π) e) +
          ∑ e ∈ vcMatchEdges m k π, ξ.share (vcSlice m k π) e :=
      Finset.sum_union (f := ξ.share (vcSlice m k π)) (vcBiEdges_disjoint_vcMatchEdges m k π)
    have hbi_le : ∑ e ∈ vcBiEdges m k π, ξ.share (vcSlice m k π) e ≤ (k : ℝ) := by
      calc
        ∑ e ∈ vcBiEdges m k π, ξ.share (vcSlice m k π) e
            ≤ ∑ e ∈ vcBiEdges m k π, ξ.share (vcBiEdges m k π) e :=
              Finset.sum_le_sum fun e he => hcm Finset.subset_union_left he
        _ ≤ (vertexCoverCostSharingGame (vcHostGraph m k)).cost (vcBiEdges m k π) :=
              (hbb (vcBiEdges m k π)).2
        _ ≤ (k : ℝ) := vcBiEdges_cost_le m k π
    have hmat_le : ∑ e ∈ vcMatchEdges m k π, ξ.share (vcSlice m k π) e ≤
        ∑ i : Fin m, ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) := by
      rw [vcMatchEdges, Finset.sum_image (fun i₁ _ i₂ _ h => (bipartiteEdge_eq_iff.1 h).1)]
      exact Finset.sum_le_sum fun i _ =>
        hcm (vcStar_subset_vcSlice m k π i) (matchEdge_mem_vcStar m k π i)
    linarith
  -- Double-counting over permutations and star indices for each fixed `i : Fin m`.
  have hstar_sum (i : Fin m) :
      ((k : ℝ) + 1) * ∑ π : Equiv.Perm (Fin (k + m)),
          ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) ≤ N := by
    have hstep :
        ((k : ℝ) + 1) * ∑ π : Equiv.Perm (Fin (k + m)),
            ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) =
          ∑ π : Equiv.Perm (Fin (k + m)),
            ∑ e ∈ vcStar m k π i, ξ.share (vcStar m k π i) e := by
      calc
        ((k : ℝ) + 1) * ∑ π : Equiv.Perm (Fin (k + m)),
            ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i)))
            = ∑ _r : Fin (k + 1), ∑ π : Equiv.Perm (Fin (k + m)),
                ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Nat.cast_add, Nat.cast_one]
        _ = ∑ r : Fin (k + 1), ∑ π : Equiv.Perm (Fin (k + m)),
              ξ.share (vcStar m k (π * starSwap m k i r) i)
                (bipartiteEdge m k i ((π * starSwap m k i r) (Fin.natAdd k i))) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  exact (Equiv.sum_comp (Equiv.mulRight (starSwap m k i r))
                    (fun σ => ξ.share (vcStar m k σ i)
                      (bipartiteEdge m k i (σ (Fin.natAdd k i))))).symm
        _ = ∑ π : Equiv.Perm (Fin (k + m)), ∑ r : Fin (k + 1),
              ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (starIndex m k i r))) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun r _ => ?_
                  rw [vcStar_mul_starSwap, Equiv.Perm.mul_apply]
                  simp only [starSwap, Equiv.swap_apply_right]
        _ = ∑ π : Equiv.Perm (Fin (k + m)),
              ∑ e ∈ vcStar m k π i, ξ.share (vcStar m k π i) e := by
                  refine Finset.sum_congr rfl fun π _ => ?_
                  rw [vcStar, Finset.sum_image (fun r₁ _ r₂ _ h =>
                    starIndex_injective m k i (π.injective (bipartiteEdge_eq_iff.1 h).2))]
    rw [hstep]
    calc
      ∑ π : Equiv.Perm (Fin (k + m)), ∑ e ∈ vcStar m k π i, ξ.share (vcStar m k π i) e
          ≤ ∑ _π : Equiv.Perm (Fin (k + m)), (1 : ℝ) :=
            Finset.sum_le_sum fun π _ => (hbb (vcStar m k π i)).2.trans (vcStar_cost_le_one m k π i)
      _ = N := by simp [N]
  have htotal_star :
      ∑ π : Equiv.Perm (Fin (k + m)), ∑ i : Fin m,
          ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) ≤
        (m : ℝ) * (N / ((k : ℝ) + 1)) := by
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin m, ∑ π : Equiv.Perm (Fin (k + m)),
          ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i)))
          ≤ ∑ _i : Fin m, (N / ((k : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ => (le_div_iff₀' hk1_pos).2 (hstar_sum i)
      _ = (m : ℝ) * (N / ((k : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlhs_ge : N * (γ * (m : ℝ)) ≤
      ∑ π : Equiv.Perm (Fin (k + m)), ∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e := by
    calc
      N * (γ * (m : ℝ)) = ∑ _π : Equiv.Perm (Fin (k + m)), (γ * (m : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ π : Equiv.Perm (Fin (k + m)), ∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e :=
            Finset.sum_le_sum fun π _ => by rw [← vcSlice_cost m k π]; exact (hbb (vcSlice m k π)).1
  have hrhs_le :
      ∑ π : Equiv.Perm (Fin (k + m)), ∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e ≤
        N * ((k : ℝ) + (m : ℝ) / ((k : ℝ) + 1)) := by
    calc
      ∑ π : Equiv.Perm (Fin (k + m)), ∑ e ∈ vcSlice m k π, ξ.share (vcSlice m k π) e
          ≤ ∑ π : Equiv.Perm (Fin (k + m)),
              ((k : ℝ) + ∑ i : Fin m,
                ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i)))) :=
            Finset.sum_le_sum fun π _ => hslice_le π
      _ = N * (k : ℝ) + ∑ π : Equiv.Perm (Fin (k + m)), ∑ i : Fin m,
              ξ.share (vcStar m k π i) (bipartiteEdge m k i (π (Fin.natAdd k i))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (k : ℝ) + (m : ℝ) * (N / ((k : ℝ) + 1)) := by linarith
      _ = N * ((k : ℝ) + (m : ℝ) / ((k : ℝ) + 1)) := by ring
  have hmul : γ * (m : ℝ) ≤ ((k : ℝ) / (m : ℝ) + 1 / ((k : ℝ) + 1)) * (m : ℝ) :=
    (le_of_mul_le_mul_left (hlhs_ge.trans hrhs_le) hN_pos).trans_eq (by field_simp [hm_pos.ne'])
  exact le_of_mul_le_mul_right hmul hm_pos

/-- **Exercise 15.3** ([JainMahdian2007], p. 410; Immorlica–Mahdian–Mirrokni 2005): **no
cross-monotonic cost-sharing scheme for the vertex cover game is `Ω(1)`-budget-balanced**. For
every `γ > 0`, there exists a finite simple bipartite graph `vcHostGraph m k` admitting no
cross-monotonic `γ`-budget-balanced cost-sharing scheme. -/
theorem not_exists_vertexCover_crossMonotone_isBudgetBalanced {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m k : ℕ) (_ : NeZero m),
      ¬ ∃ ξ : CostSharingScheme (vcHostGraph m k).edgeSet,
          ξ.IsCrossMonotone ∧
            ξ.IsBudgetBalanced (vertexCoverCostSharingGame (vcHostGraph m k)) γ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / γ)
  let m : ℕ := (k + 1) * (k + 1)
  have hm_ne : NeZero m := ⟨Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.succ_ne_zero k)⟩
  refine ⟨m, k, hm_ne, fun ⟨ξ, hcm, hbb⟩ => ?_⟩
  have hbound := vcHostGraph_budgetBalance_le (m := m) (k := k) hcm hbb
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hm_eq : (m : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 1) := by
    dsimp only [m]
    push_cast
    ring
  rw [hm_eq] at hbound
  have hlt : 2 < γ * ((k : ℝ) + 1) := by
    have h1 : 2 / γ < (k : ℝ) + 1 := lt_trans hk (lt_add_one (k : ℝ))
    exact (div_lt_iff₀ hγ).1 h1 |>.trans_eq (mul_comm _ _)
  have hfrac : (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) <
      2 / ((k : ℝ) + 1) := by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 1) := mul_pos hk1_pos hk1_pos
    rw [div_add_div _ _ hpos.ne' hk1_pos.ne', div_lt_div_iff₀ (mul_pos hpos hk1_pos) hk1_pos]
    nlinarith
  have hγ_lt : γ < 2 / ((k : ℝ) + 1) := lt_of_le_of_lt hbound hfrac
  have h2 : γ * ((k : ℝ) + 1) < 2 := (lt_div_iff₀ hk1_pos).1 hγ_lt
  linarith

end LowerBound

end Cslib.GameTheory
