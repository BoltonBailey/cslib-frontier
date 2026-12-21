/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.NetworkFormation.LocalConnection
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilateral local connection games and Jackson–Wolinsky pairwise stability

In the **bilateral local connection game** (Corbo and Parkes 2005; [TardosWexler2007],
Section 19.5.1, p. 507), forming an undirected edge `s(u, v)` requires mutual agreement and costs
**each** endpoint `α ≥ 0` (so the combined construction cost of an edge is `2α`). Player `u`'s
cost in a simple graph `G : SimpleGraph V` is therefore
`playerECost α G u = α · deg_G(u) + ∑ v, edist_G(u, v)` in `ℝ≥0∞`, and the total social cost
`socialECost α G = ∑ u, playerECost α G u` equals `LocalConnection.networkECost (2 * α) G`
(`socialECost_eq_networkECost`), so optimal networks coincide with unilateral optima at edge cost
`2α` (stars for `α ≥ 1`, complete graphs for `0 ≤ α ≤ 1`).

Following Jackson and Wolinsky (1996) and [TardosWexler2007], Section 19.5.1, p. 507, a network
`G` is **pairwise stable** (`IsPairwiseStable α G`) if:
1. no player strictly reduces its cost by deleting a single incident edge; and
2. no pair of non-adjacent players `u ≠ v` can add the edge `s(u, v)` so that one endpoint strictly
   reduces its cost without the other endpoint's cost strictly increasing.

Note on connectivity: because unreachable pairs incur infinite cost `⊤` and pairwise stability
tests only single-edge additions, a graph with at least three connected components (e.g., `⊥` on
`≥ 3` vertices) is vacuously pairwise stable with infinite social cost
(`isPairwiseStable_bot_of_three_le`). Finite-cost efficiency bounds therefore assume `G.Connected`.

We formalize Section 19.5.1 and Exercises 19.5 and 19.8 of [TardosWexler2007] (pp. 507 and 513):

* **Price of stability `1` (Section 19.5.1, p. 507):** any star is pairwise stable and socially
  optimal for `α ≥ 1` (`isPairwiseStable_starGraph`), and `⊤` is pairwise stable and socially
  optimal for `0 ≤ α ≤ 1` (`isPairwiseStable_top`), so the price of stability is `1` for all
  `α ≥ 0` (`exists_isPairwiseStable_isOptimalNetwork`).
* **Any path is pairwise stable for large `α` (Exercise 19.5, p. 513):** in sharp contrast with
  unilateral instability (`LocalConnection.not_isStableNetwork_pathGraph`), every path
  `SimpleGraph.pathGraph n` (`n ≥ 1`) is pairwise stable whenever `α ≥ n * (n - 1)`
  (`isPairwiseStable_pathGraph`).
* **Exercise 19.8 — positive extensions of Lemma 19.4 and Theorem 19.5 (p. 513):** every connected
  pairwise stable network `G` of diameter `d` satisfies `SC(G) ≤ 3d · OPT`
  (`IsPairwiseStable.socialECost_le_three_mul_diam_mul`), `d ≤ √(4α + 1) ≤ 2√α + 1`
  (`IsPairwiseStable.diam_le_sqrt_four_mul_add_one`), and `PoA ≤ 6√α + 3 = O(√α)`
  (`IsPairwiseStable.socialECost_le_six_mul_sqrt_add_three_mul`).
* **Exercise 19.8 — refutation of Theorem 19.6 for Jackson–Wolinsky pairwise stability (p. 513):**
  Exercise 19.8 also asks to extend Theorem 19.6 (`PoA = O(1)` for `α = O(√n)`, or `O(1 + α/√n)`)
  to pairwise stable equilibria. That claim is **false** under Jackson–Wolinsky pairwise stability
  (consistent with the matching `Ω(√α)` bilateral lower bound of Demaine, Hajiaghayi, Mahini, and
  Zadimoghaddam 2007): the `m`-legged spider `spiderGraph m L` (`n = m * L + 1` vertices) is a
  connected tree that is pairwise stable whenever `α > 2 L²` (`isPairwiseStable_spiderGraph`), and
  setting `α = 3 L²`, `m = 9 L³` gives `α < √n` while `SC(spiderGraph m L) / OPT > L / 3 → ∞`
  (`exists_isPairwiseStable_poa_gt_of_alpha_lt_sqrt_card`).

## Main definitions

* `Cslib.GameTheory.BilateralLocalConnection.addEdge`: adds the undirected edge `s(u, v)` to `G`.
* `Cslib.GameTheory.BilateralLocalConnection.playerECost`,
  `Cslib.GameTheory.BilateralLocalConnection.playerCost`,
  `Cslib.GameTheory.BilateralLocalConnection.socialECost`,
  `Cslib.GameTheory.BilateralLocalConnection.socialCost`: bilateral individual and social costs.
* `Cslib.GameTheory.BilateralLocalConnection.IsPairwiseStable`: Jackson–Wolinsky pairwise stability.
* `Cslib.GameTheory.BilateralLocalConnection.spiderGraph`: `m`-legged spider of leg length `L` on
  `Option (Fin m × Fin L)`.

## Main results

* `Cslib.GameTheory.BilateralLocalConnection.socialECost_eq_networkECost`: bilateral social cost
  equals `LocalConnection.networkECost (2 * α)`.
* `Cslib.GameTheory.BilateralLocalConnection.isPairwiseStable_starGraph`,
  `Cslib.GameTheory.BilateralLocalConnection.isPairwiseStable_top`,
  `Cslib.GameTheory.BilateralLocalConnection.exists_isPairwiseStable_isOptimalNetwork`
  ([TardosWexler2007], Section 19.5.1, p. 507): bilateral price of stability is `1` for all `α ≥ 0`.
* `Cslib.GameTheory.BilateralLocalConnection.isPairwiseStable_pathGraph` ([TardosWexler2007],
  Exercise 19.5, p. 513): every nonempty path graph is pairwise stable for `α ≥ n * (n - 1)`.
* `Cslib.GameTheory.BilateralLocalConnection.IsPairwiseStable.socialECost_le_three_mul_diam_mul`,
  `IsPairwiseStable.diam_le_sqrt_four_mul_add_one`,
  `IsPairwiseStable.socialECost_le_six_mul_sqrt_add_three_mul`
  ([TardosWexler2007], Exercise 19.8, Lemma 19.4 & Theorem 19.5 parts, p. 513): connected pairwise
  stable networks have `SC(G) ≤ 3d · OPT`, `d ≤ √(4α + 1) ≤ 2√α + 1`, and `PoA ≤ 6√α + 3`.
* `Cslib.GameTheory.BilateralLocalConnection.isPairwiseStable_spiderGraph`,
  `Cslib.GameTheory.BilateralLocalConnection.exists_isPairwiseStable_poa_gt_of_alpha_lt_sqrt_card`
  ([TardosWexler2007], Exercise 19.8, counterexample to the Theorem 19.6 part, p. 513): connected
  pairwise stable spider trees with `α < √n` achieve arbitrarily large `PoA` (`Ω(n^{1/4})`).

## References

* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory.BilateralLocalConnection

open Finset SimpleGraph Cslib.GameTheory.LocalConnection
open scoped BigOperators ENNReal

/-! ### Single-edge addition and bilateral cost functions -/

section Model

variable {V : Type*}

/-- Add the single undirected edge `s(u, v)` to `G` (a no-op if `u = v` or `G.Adj u v`). -/
@[expose] def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

theorem le_addEdge (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

theorem addEdge_comm (G : SimpleGraph V) (u v : V) : addEdge G u v = addEdge G v u := by
  simp only [addEdge, Sym2.eq_swap]

theorem addEdge_adj {G : SimpleGraph V} {u v x y : V} :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (x ≠ y ∧ s(x, y) = s(u, v)) := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, and_comm]

theorem adj_addEdge {G : SimpleGraph V} {u v : V} (huv : u ≠ v) : (addEdge G u v).Adj u v :=
  addEdge_adj.mpr (Or.inr ⟨huv, rfl⟩)

private theorem neighborSet_deleteEdges_singleton {G : SimpleGraph V} {u v : V} :
    (G.deleteEdges {s(u, v)}).neighborSet u = G.neighborSet u \ {v} := by
  ext w
  simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_sdiff, Sym2.eq_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    exact ⟨hadj, fun h => hne (Or.inl ⟨trivial, h⟩)⟩
  · rintro ⟨hadj, hne⟩
    refine ⟨hadj, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne rfl
    · exact hadj.ne rfl

private theorem neighborSet_addEdge_of_ne {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    (addEdge G u v).neighborSet u = insert v (G.neighborSet u) := by
  ext w
  simp only [mem_neighborSet, addEdge_adj, Set.mem_insert_iff, Sym2.eq_iff]
  constructor
  · rintro (hadj | ⟨huw, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inr hadj
    · exact Or.inl rfl
    · exact absurd rfl huw
  · rintro (rfl | hadj)
    · exact Or.inr ⟨huv, Or.inl ⟨trivial, rfl⟩⟩
    · exact Or.inl hadj

private theorem ncard_neighborSet_deleteEdges [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    ((G.deleteEdges {s(u, v)}).neighborSet u).ncard + 1 = (G.neighborSet u).ncard := by
  rw [neighborSet_deleteEdges_singleton, Set.ncard_sdiff_singleton_add_one hadj]

private theorem ncard_neighborSet_addEdge [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ((addEdge G u v).neighborSet u).ncard = (G.neighborSet u).ncard + 1 := by
  rw [neighborSet_addEdge_of_ne huv, Set.ncard_insert_of_notMem hnadj]

variable [Fintype V]

/-- Player `u`'s extended cost in the bilateral local connection game (`ℝ≥0∞`):
`α · deg_G(u) + ∑ v, edist_G(u, v)` ([TardosWexler2007], Section 19.5.1, p. 507). -/
noncomputable def playerECost (α : ℝ) (G : SimpleGraph V) (u : V) : ℝ≥0∞ :=
  ENNReal.ofReal α * ((G.neighborSet u).ncard : ℝ≥0∞) + ∑ v : V, (G.edist u v : ℝ≥0∞)

/-- Player `u`'s real-valued bilateral cost `α · deg_G(u) + ∑ v, dist_G(u, v)`. -/
noncomputable def playerCost (α : ℝ) (G : SimpleGraph V) (u : V) : ℝ :=
  α * ((G.neighborSet u).ncard : ℝ) + ∑ v : V, (G.dist u v : ℝ)

/-- Extended social cost `∑ u, playerECost α G u` in the bilateral game. -/
noncomputable def socialECost (α : ℝ) (G : SimpleGraph V) : ℝ≥0∞ :=
  ∑ u : V, playerECost α G u

/-- Real-valued social cost `∑ u, playerCost α G u` in the bilateral game. -/
noncomputable def socialCost (α : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ u : V, playerCost α G u

@[simp]
theorem playerECost_def (α : ℝ) (G : SimpleGraph V) (u : V) :
    playerECost α G u =
      ENNReal.ofReal α * ((G.neighborSet u).ncard : ℝ≥0∞) + ∑ v : V, (G.edist u v : ℝ≥0∞) := by
  unfold playerECost; rfl

@[simp]
theorem playerCost_def (α : ℝ) (G : SimpleGraph V) (u : V) :
    playerCost α G u = α * ((G.neighborSet u).ncard : ℝ) + ∑ v : V, (G.dist u v : ℝ) := by
  unfold playerCost; rfl

@[simp]
theorem socialECost_def (α : ℝ) (G : SimpleGraph V) :
    socialECost α G = ∑ u : V, playerECost α G u := by
  unfold socialECost; rfl

@[simp]
theorem socialCost_def (α : ℝ) (G : SimpleGraph V) :
    socialCost α G = ∑ u : V, playerCost α G u := by
  unfold socialCost; rfl

theorem playerCost_nonneg {α : ℝ} (hα : 0 ≤ α) (G : SimpleGraph V) (u : V) :
    0 ≤ playerCost α G u := by
  rw [playerCost_def]; positivity

theorem playerECost_eq_top_iff {α : ℝ} {G : SimpleGraph V} {u : V} :
    playerECost α G u = ⊤ ↔ ∃ v : V, ¬ G.Reachable u v :=
  mul_natCast_add_sum_edist_eq_top_iff α _

theorem playerECost_eq_ofReal_of_forall_reachable {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V} {u : V}
    (hr : ∀ v : V, G.Reachable u v) :
    playerECost α G u = ENNReal.ofReal (playerCost α G u) :=
  mul_natCast_add_sum_edist_eq_ofReal hα _ hr

theorem playerECost_eq_ofReal_of_connected {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Connected) (u : V) :
    playerECost α G u = ENNReal.ofReal (playerCost α G u) :=
  playerECost_eq_ofReal_of_forall_reachable hα (hc u)

private theorem playerECost_le_deleteEdges_of_isTree {α : ℝ} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) :
    playerECost α G u ≤ playerECost α (G.deleteEdges {s(u, v)}) u := by
  have hbr : G.IsBridge s(u, v) :=
    (isBridge_iff_forall_cycle_notMem hadj).mpr fun _ p hp _ => hT.isAcyclic p hp
  rw [playerECost_eq_top_iff.mpr ⟨v, isBridge_iff.mp hbr⟩]
  exact le_top

private theorem playerECost_addEdge_lt_iff {α : ℝ} (hα₀ : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    playerECost α (addEdge G u v) u < playerECost α G u ↔
      α < (∑ w : V, (G.dist u w : ℝ)) - ∑ w : V, ((addEdge G u v).dist u w : ℝ) := by
  have hc' : (addEdge G u v).Connected := hc.mono (le_addEdge G u v)
  rw [playerECost_eq_ofReal_of_connected hα₀ hc' u, playerECost_eq_ofReal_of_connected hα₀ hc u,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (playerCost_nonneg hα₀ _ u),
    playerCost_def, playerCost_def, ncard_neighborSet_addEdge huv hnadj, Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

private theorem playerECost_lt_addEdge_iff {α : ℝ} (hα₀ : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    playerECost α G u < playerECost α (addEdge G u v) u ↔
      (∑ w : V, (G.dist u w : ℝ)) - ∑ w : V, ((addEdge G u v).dist u w : ℝ) < α := by
  have hc' : (addEdge G u v).Connected := hc.mono (le_addEdge G u v)
  rw [playerECost_eq_ofReal_of_connected hα₀ hc u, playerECost_eq_ofReal_of_connected hα₀ hc' u,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (playerCost_nonneg hα₀ G u),
    playerCost_def, playerCost_def, ncard_neighborSet_addEdge huv hnadj, Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

private theorem ncard_neighborSet_eq_card_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : (G.neighborSet u).ncard = (G.neighborFinset u).card := by
  rw [← Set.ncard_coe_finset, G.coe_neighborFinset]

private theorem sum_ncard_neighborSet (G : SimpleGraph V) :
    (∑ u : V, (G.neighborSet u).ncard) = 2 * G.edgeSet.ncard := by
  classical
  have h1 : ∀ u : V, (G.neighborSet u).ncard = G.degree u := fun u => by
    rw [ncard_neighborSet_eq_card_neighborFinset, G.card_neighborFinset_eq_degree]
  simp only [h1, G.sum_degrees_eq_twice_card_edges, ncard_edgeSet_eq_card_edgeFinset]

/-- Bilateral social cost equals unilateral `networkECost` at edge cost `2α`
([TardosWexler2007], Section 19.5.1, p. 507). -/
theorem socialECost_eq_networkECost (α : ℝ) (G : SimpleGraph V) :
    socialECost α G = networkECost (2 * α) G := by
  rw [socialECost_def, networkECost_def]
  simp only [playerECost_def, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_ncard_neighborSet,
    Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  ring

/-- Real-valued bilateral social cost equals unilateral `networkCost` at edge cost `2α`. -/
theorem socialCost_eq_networkCost (α : ℝ) (G : SimpleGraph V) :
    socialCost α G = networkCost (2 * α) G := by
  rw [socialCost_def, networkCost_def]
  simp only [playerCost_def, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_ncard_neighborSet,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Jackson–Wolinsky pairwise stability** ([TardosWexler2007], Section 19.5.1, p. 507):
1. no player strictly reduces its cost by deleting a single incident edge;
2. no non-adjacent pair `(u, v)` can add `s(u, v)` so that `u` strictly reduces its cost while `v`
   does not strictly increase its cost. -/
@[expose] def IsPairwiseStable (α : ℝ) (G : SimpleGraph V) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v →
    playerECost α G u ≤ playerECost α (G.deleteEdges {s(u, v)}) u) ∧
  (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    playerECost α (addEdge G u v) u < playerECost α G u →
    playerECost α G v < playerECost α (addEdge G u v) v)

/-- Boundary fact: with `⊤` unreachable penalties, the empty graph `⊥` on `|V| ≥ 3` vertices is
vacuously pairwise stable because adding any single edge leaves at least one vertex unreachable from
both endpoints. -/
theorem isPairwiseStable_bot_of_three_le (α : ℝ) (hV : 3 ≤ Fintype.card V) :
    IsPairwiseStable α (⊥ : SimpleGraph V) := by
  classical
  refine ⟨fun u v h => False.elim h, fun u v huv _ hlt => ?_⟩
  have htop : playerECost α (addEdge ⊥ u v) u = ⊤ := by
    rw [playerECost_eq_top_iff]
    have hcard : 1 ≤ ((univ.erase u).erase v).card := by
      have hv : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
      rw [card_erase_of_mem hv, card_erase_of_mem (mem_univ u), card_univ]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hcard
    obtain ⟨hwv, hwu⟩ := mem_erase.mp hw
    have hwu : w ≠ u := (mem_erase.mp hwu).1
    refine ⟨w, fun hr => ?_⟩
    obtain ⟨q⟩ := hr.symm
    cases q with
    | nil => exact hwu rfl
    | @cons _ z _ hadj _ =>
      rw [addEdge_adj] at hadj
      rcases hadj with hbot | ⟨_, hsym⟩
      · exact hbot
      · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwu h1
        · exact hwv h1
  rw [htop] at hlt
  exact absurd hlt not_top_lt

end Model

/-! ### Section 19.5.1: Price of stability is `1` -/

section PriceOfStability

variable {V : Type*} [Fintype V]

/-- **Stars are pairwise stable for `α ≥ 1`** ([TardosWexler2007], Section 19.5.1, p. 507). -/
theorem isPairwiseStable_starGraph {α : ℝ} (hα : 1 ≤ α) (r : V) :
    IsPairwiseStable α (starGraph r) := by
  have hα₀ : 0 ≤ α := by linarith
  have hc := connected_starGraph r
  refine ⟨fun _ _ hadj => playerECost_le_deleteEdges_of_isTree (isTree_starGraph r) hadj,
    fun u v huv hnadj hlt => ?_⟩
  exfalso
  rw [playerECost_addEdge_lt_iff hα₀ hc huv hnadj] at hlt
  have hdist_eq : ∀ w : V, w ≠ v →
      (addEdge (starGraph r) u v).dist u w = (starGraph r).dist u w := by
    intro w hwv
    rw [addEdge, dist_sup_fromEdgeSet_singleton (hc u w) (hc v w) huv, min_eq_left_iff]
    have hvw : 1 ≤ (starGraph r).dist v w := (hc v w).pos_dist_of_ne hwv.symm
    have huw : (starGraph r).dist u w ≤ 2 := isUniversal_starGraph_self.dist_le_two u w
    omega
  have hsum_le : (∑ w : V, ((starGraph r).dist u w : ℝ)) -
      ∑ w : V, ((addEdge (starGraph r) u v).dist u w : ℝ) ≤ 1 := by
    classical
    rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _ (mem_univ v)]
    have hrest : ∑ w ∈ univ.erase v, ((addEdge (starGraph r) u v).dist u w : ℝ) =
        ∑ w ∈ univ.erase v, ((starGraph r).dist u w : ℝ) :=
      sum_congr rfl fun w hw => by rw [hdist_eq w (ne_of_mem_erase hw)]
    rw [hrest]
    have huv1 : (addEdge (starGraph r) u v).dist u v = 1 :=
      dist_eq_one_iff_adj.mpr (adj_addEdge huv)
    cast_linarith only [huv1, (isUniversal_starGraph_self (r := r)).dist_le_two u v]
  linarith

/-- **The complete graph is pairwise stable for `0 ≤ α ≤ 1`** ([TardosWexler2007], Section 19.5.1,
p. 507). -/
theorem isPairwiseStable_top {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1) :
    IsPairwiseStable α (⊤ : SimpleGraph V) := by
  refine ⟨fun u v hadj => ?_, fun _ _ huv hnadj => False.elim (hnadj huv)⟩
  let G' := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
  by_cases htop : playerECost α G' u = ⊤
  · rw [htop]; exact le_top
  · have hr' : ∀ w : V, G'.Reachable u w := fun w => by
      by_contra h
      exact htop (playerECost_eq_top_iff.mpr ⟨w, h⟩)
    rw [playerECost_eq_ofReal_of_forall_reachable hα₀ (preconnected_top u),
      playerECost_eq_ofReal_of_forall_reachable hα₀ hr',
      ENNReal.ofReal_le_ofReal_iff (playerCost_nonneg hα₀ G' u),
      playerCost_def, playerCost_def, sum_dist_deleteEdges_top_eq hadj.ne hr']
    have hdegR : ((G'.neighborSet u).ncard : ℝ) + 1 =
        (((⊤ : SimpleGraph V).neighborSet u).ncard : ℝ) := by
      exact_mod_cast ncard_neighborSet_deleteEdges (G := (⊤ : SimpleGraph V)) hadj
    nlinarith

/-- **Bilateral price of stability is `1` for all `α ≥ 0`** ([TardosWexler2007], Section 19.5.1,
p. 507): for every `α ≥ 0`, there is a connected pairwise stable network that minimizes bilateral
social cost over all simple graphs on `V`. -/
theorem exists_isPairwiseStable_isOptimalNetwork [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) :
    ∃ G : SimpleGraph V, G.Connected ∧ IsPairwiseStable α G ∧
      ∀ G' : SimpleGraph V, socialECost α G ≤ socialECost α G' := by
  by_cases hα1 : α ≤ 1
  · refine ⟨⊤, connected_top, isPairwiseStable_top hα₀ hα1, fun G' => ?_⟩
    rw [socialECost_eq_networkECost, socialECost_eq_networkECost]
    exact isOptimalNetwork_top (by linarith) (by linarith) G'
  · obtain ⟨r⟩ := ‹Nonempty V›
    refine ⟨starGraph r, connected_starGraph r, isPairwiseStable_starGraph (by linarith) r,
      fun G' => ?_⟩
    rw [socialECost_eq_networkECost, socialECost_eq_networkECost]
    exact isOptimalNetwork_starGraph (by linarith) r G'

end PriceOfStability

/-! ### Exercise 19.5: Any path is pairwise stable for sufficiently large `α` -/

section PathPairwiseStable

/-- **Every path is pairwise stable for sufficiently large `α`** ([TardosWexler2007], Exercise 19.5,
p. 513): for every `n ≥ 1` and every `α ≥ n * (n - 1)`, `pathGraph n` is pairwise stable. -/
theorem isPairwiseStable_pathGraph {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ α) :
    IsPairwiseStable α (pathGraph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hα₀ : 0 ≤ α := le_trans (by positivity) hα
  have hT : (pathGraph (m + 1)).IsTree := isTree_pathGraph_add_one m
  refine ⟨fun _ _ hadj => playerECost_le_deleteEdges_of_isTree hT hadj, fun u v huv hnadj hlt => ?_⟩
  exfalso
  rw [playerECost_addEdge_lt_iff hα₀ hT.connected huv hnadj] at hlt
  have hdist_ub : ∑ w : Fin (m + 1), ((pathGraph (m + 1)).dist u w : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * ((m + 1 - 1 : ℕ) : ℝ) := by
    calc ∑ w : Fin (m + 1), ((pathGraph (m + 1)).dist u w : ℝ)
        ≤ ∑ _w : Fin (m + 1), ((m : ℕ) : ℝ) := sum_le_sum fun w _ => by
          have hed := edist_pathGraph u w
          rw [← (hT.connected u w).coe_dist_eq_edist] at hed
          have hd : (pathGraph (m + 1)).dist u w = (w : ℕ) - u + (u - w) := Nat.cast_injective hed
          exact_mod_cast (show (pathGraph (m + 1)).dist u w ≤ m by
            have := u.isLt; have := w.isLt; omega)
      _ = ((m + 1 : ℕ) : ℝ) * ((m + 1 - 1 : ℕ) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel]
  have hdist'_nn : (0 : ℝ) ≤ ∑ w : Fin (m + 1), ((addEdge (pathGraph (m + 1)) u v).dist u w : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

end PathPairwiseStable

/-! ### Exercise 19.8 (positive): Lemma 19.4 and Theorem 19.5 for pairwise stable networks -/

section BilateralPoAUpper

variable {V : Type*} [Fintype V]

private theorem IsPairwiseStable.two_mul_le_deleteEdges_dist_diff {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G)
    ⦃u v : V⦄ (hadj : G.Adj u v) (hnb : ¬ G.IsBridge s(u, v)) :
    2 * α ≤ ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist u w : ℝ)) - ∑ w : V, (G.dist u w : ℝ)) +
        ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist v w : ℝ)) - ∑ w : V, (G.dist v w : ℝ)) := by
  have hside : ∀ {a b : V}, G.Adj a b → ¬ G.IsBridge s(a, b) →
      α ≤ (∑ w : V, ((G.deleteEdges {s(a, b)}).dist a w : ℝ)) - ∑ w : V, (G.dist a w : ℝ) := by
    intro a b hab hnb'
    have hconn' := hc.preconnected.connected_deleteEdges_of_not_isBridge hnb'
    have hps := hs.1 hab
    rw [playerECost_eq_ofReal_of_connected hα₀ hc a,
      playerECost_eq_ofReal_of_connected hα₀ hconn' a,
      ENNReal.ofReal_le_ofReal_iff (playerCost_nonneg hα₀ _ a),
      playerCost_def, playerCost_def] at hps
    have hdegR : (((G.deleteEdges {s(a, b)}).neighborSet a).ncard : ℝ) + 1 =
        ((G.neighborSet a).ncard : ℝ) := by
      exact_mod_cast ncard_neighborSet_deleteEdges hab
    rw [← hdegR, mul_add, mul_one] at hps
    linarith
  have h2 := hside hadj.symm (by rwa [Sym2.eq_swap])
  rw [Sym2.eq_swap] at h2
  linarith [hside hadj hnb]

private theorem IsPairwiseStable.addEdge_dist_diff_le_or {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G)
    ⦃u v : V⦄ (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (∑ w : V, (G.dist u w : ℝ)) - ∑ w : V, ((G ⊔ fromEdgeSet {s(u, v)}).dist u w : ℝ) ≤ α ∨
      (∑ w : V, (G.dist v w : ℝ)) - ∑ w : V, ((G ⊔ fromEdgeSet {s(u, v)}).dist v w : ℝ) ≤ α := by
  by_contra! hboth
  have heu := (playerECost_addEdge_lt_iff hα₀ hc huv hnadj).mpr hboth.1
  have hev := hs.2 huv hnadj heu
  rw [addEdge_comm, playerECost_lt_addEdge_iff hα₀ hc huv.symm (fun h => hnadj h.symm),
    addEdge_comm, addEdge] at hev
  linarith [hboth.2]

/-- **Bilateral Lemma 19.4 (real-valued)** ([TardosWexler2007], Exercise 19.8, p. 513): if a
connected pairwise stable network `G` (`α ≥ 0`) has diameter `d`, its bilateral social cost is at
most `3d` times that of any connected network `G'`. -/
theorem IsPairwiseStable.socialCost_le_three_mul_diam_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G)
    {G' : SimpleGraph V} (hc' : G'.Connected) :
    socialCost α G ≤ (3 * G.diam : ℝ) * socialCost α G' := by
  rw [socialCost_eq_networkCost, socialCost_eq_networkCost]
  exact networkCost_le_three_mul_diam_mul_of_deleteEdges_le (by linarith) hc hc'
    (hs.two_mul_le_deleteEdges_dist_diff hα₀ hc)

/-- **Bilateral Lemma 19.4 (extended)** ([TardosWexler2007], Exercise 19.8, p. 513): every connected
pairwise stable network `G` (`α ≥ 0`) satisfies `socialECost α G ≤ 3 * G.diam * socialECost α G'`.
-/
theorem IsPairwiseStable.socialECost_le_three_mul_diam_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) (G' : SimpleGraph V) :
    socialECost α G ≤ ((3 * G.diam : ℕ) : ℝ≥0∞) * socialECost α G' := by
  rw [socialECost_eq_networkECost, socialECost_eq_networkECost]
  exact networkECost_le_three_mul_diam_mul_of_deleteEdges_le (by linarith) hc.preconnected
    (hs.two_mul_le_deleteEdges_dist_diff hα₀ hc) G'

/-- **Bilateral Theorem 19.5 (sharp diameter bound `√(4α + 1)`)** ([TardosWexler2007],
Exercise 19.8, p. 513): every connected pairwise stable network (`α ≥ 0`) has diameter at most
`√(4α + 1)`. -/
theorem IsPairwiseStable.diam_le_sqrt_four_mul_add_one {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) :
    (G.diam : ℝ) ≤ Real.sqrt (4 * α + 1) :=
  diam_le_sqrt_four_mul_add_one_of_addEdge_le hα₀ hc.preconnected
    (hs.addEdge_dist_diff_le_or hα₀ hc)

/-- **Bilateral Theorem 19.5 (diameter `≤ 2√α + 1`)** ([TardosWexler2007], Exercise 19.8, p. 513).
-/
theorem IsPairwiseStable.diam_le_two_mul_sqrt_add_one {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) :
    (G.diam : ℝ) ≤ 2 * Real.sqrt α + 1 :=
  (hs.diam_le_sqrt_four_mul_add_one hα₀ hc).trans
    (sqrt_four_mul_add_one_le_two_mul_sqrt_add_one hα₀)

/-- **Bilateral Theorem 19.5 (`PoA ≤ 6√α + 3 = O(√α)`)** ([TardosWexler2007], Exercise 19.8,
p. 513): every connected pairwise stable network (`α ≥ 0`) has bilateral social cost at most
`(6√α + 3)` times that of any network `G'`. -/
theorem IsPairwiseStable.socialECost_le_six_mul_sqrt_add_three_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) (G' : SimpleGraph V) :
    socialECost α G ≤ ENNReal.ofReal (6 * Real.sqrt α + 3) * socialECost α G' := by
  rw [socialECost_eq_networkECost, socialECost_eq_networkECost]
  exact networkECost_le_six_mul_sqrt_add_three_mul hα₀ (by linarith) hc.preconnected
    (hs.two_mul_le_deleteEdges_dist_diff hα₀ hc) (hs.addEdge_dist_diff_le_or hα₀ hc) G'

end BilateralPoAUpper

/-! ### Exercise 19.8 (refutation of Theorem 19.6): Spider counterexample -/

section SpiderCounterexample

/-- The `m`-legged **spider graph** of leg length `L` on `Option (Fin m × Fin L)`: `none` is the
central hub, and `some (i, r)` is the vertex at distance `r + 1` along leg `i`. -/
def spiderGraph (m L : ℕ) : SimpleGraph (Option (Fin m × Fin L)) where
  Adj x y :=
    match x, y with
    | none, some (_, r) => r.val = 0
    | some (_, r), none => r.val = 0
    | some (i, r), some (j, s) => i = j ∧ (r.val + 1 = s.val ∨ s.val + 1 = r.val)
    | none, none => False
  symm := ⟨fun x y h => by
    cases x with
    | none => cases y with | none => exact h | some p => exact h
    | some p => cases y with
      | none => exact h
      | some q => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some p => rcases h.2 with h1 | h1 <;> omega⟩

/-- Distance of a spider vertex from the central hub `none`. -/
private def spiderDepth {m L : ℕ} : Option (Fin m × Fin L) → ℕ
  | none => 0
  | some (_, r) => r.val + 1

private def spiderParent {m L : ℕ} : Option (Fin m × Fin L) → Option (Fin m × Fin L)
  | none => none
  | some (i, r) => if h : r.val = 0 then none else some (i, ⟨r.val - 1, by omega⟩)

private theorem isTree_spiderGraph (m L : ℕ) : (spiderGraph m L).IsTree := by
  have hrk : ∀ x : Option (Fin m × Fin L), x ≠ none →
      spiderDepth (spiderParent x) < spiderDepth x := by
    rintro (_ | ⟨i, r⟩) hx
    · exact absurd rfl hx
    · dsimp only [spiderParent]
      split_ifs <;> simp only [spiderDepth] <;> omega
  have heq : spiderGraph m L = parentGraph (spiderParent (m := m) (L := L)) := by
    ext (_ | ⟨i, r⟩) (_ | ⟨j, s⟩) <;>
      rw [parentGraph_adj_of_rank (r := none) (rk := spiderDepth) rfl hrk]
    · simp [spiderGraph]
    · simp only [spiderGraph, ne_eq, not_true_eq_false, false_and, reduceCtorEq,
        not_false_eq_true, true_and, false_or, spiderParent]
      split_ifs with hs <;> simp [hs]
    · simp only [spiderGraph, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        not_true_eq_false, false_and, or_false, spiderParent]
      split_ifs with hr <;> simp [hr]
    · have hpar : ∀ (a b : Fin m) (u v : Fin L),
          spiderParent (some (a, u)) = some (b, v) ↔ a = b ∧ v.val + 1 = u.val := fun a b u v => by
        simp only [spiderParent]
        split_ifs with hu
        · exact ⟨by simp, fun _ => by omega⟩
        · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact and_congr_right fun _ => by omega
      simp only [spiderGraph, ne_eq, reduceCtorEq, not_false_eq_true, true_and, hpar]
      tauto
  rw [heq]
  exact parentGraph_isTree_of_rank (r := none) (rk := spiderDepth) rfl hrk

theorem connected_spiderGraph (m L : ℕ) : (spiderGraph m L).Connected :=
  (isTree_spiderGraph m L).connected

private theorem spiderDepth_le_dist_none {m L : ℕ} (x : Option (Fin m × Fin L)) :
    spiderDepth x ≤ (spiderGraph m L).dist none x := by
  have hstep : ∀ {a b : Option (Fin m × Fin L)}, (spiderGraph m L).Adj a b →
      spiderDepth b ≤ spiderDepth a + 1 := by
    intro a b hab
    cases a with
    | none => cases b with | none => exact False.elim hab | some q =>
        change q.2.val = 0 at hab; simp [spiderDepth, hab]
    | some p => cases b with | none => simp [spiderDepth] | some q =>
        rcases hab with ⟨_, h | h⟩ <;> simp only [spiderDepth] <;> omega
  have hwalk : ∀ {a b : Option (Fin m × Fin L)} (p : (spiderGraph m L).Walk a b),
      spiderDepth b ≤ spiderDepth a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj _ ih =>
      simp only [Walk.length_cons]
      have := hstep hadj
      omega
  obtain ⟨p, hp⟩ := (connected_spiderGraph m L).exists_walk_length_eq_dist none x
  simpa only [spiderDepth, zero_add, hp] using hwalk p

private theorem dist_spiderGraph_none {m L : ℕ} (x : Option (Fin m × Fin L)) :
    (spiderGraph m L).dist none x = spiderDepth x := by
  refine le_antisymm ?_ (spiderDepth_le_dist_none x)
  cases x with
  | none => simp [spiderDepth]
  | some p =>
    rcases p with ⟨i, ⟨r, hr⟩⟩
    induction r with
    | zero =>
      have hadj : (spiderGraph m L).Adj none (some (i, ⟨0, hr⟩)) := rfl
      exact (dist_eq_one_iff_adj.mpr hadj).le
    | succ r ih =>
      have hadj : (spiderGraph m L).Adj (some (i, ⟨r, by omega⟩)) (some (i, ⟨r + 1, hr⟩)) :=
        ⟨rfl, Or.inl rfl⟩
      have htri := (connected_spiderGraph m L).dist_triangle
        (u := none) (v := some (i, ⟨r, by omega⟩)) (w := some (i, ⟨r + 1, hr⟩))
      have h1 := dist_eq_one_iff_adj.mpr hadj
      have hih := ih (by omega)
      simp only [spiderDepth] at hih ⊢
      omega

private theorem dist_spiderGraph_of_not_leg {m L : ℕ} (i : Fin m) (r : Fin L)
    {z : Option (Fin m × Fin L)} (hz : ∀ s : Fin L, z ≠ some (i, s)) :
    (spiderGraph m L).dist (some (i, r)) z = spiderDepth (some (i, r)) + spiderDepth z := by
  have hc := connected_spiderGraph m L
  refine le_antisymm ?_ ?_
  · have htri := hc.dist_triangle (u := some (i, r)) (v := none) (w := z)
    rw [SimpleGraph.dist_comm (v := none), dist_spiderGraph_none, dist_spiderGraph_none] at htri
    exact htri
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (some (i, r)) z
    let S : Set (Option (Fin m × Fin L)) := { w | ∃ s : Fin L, w = some (i, s) }
    have hnone : none ∈ p.support := by
      obtain ⟨d, hd, ⟨s, hfst⟩, hsnd⟩ := p.exists_boundary_dart S ⟨r, rfl⟩ (by simpa [S] using hz)
      have hadj := d.adj
      rw [hfst] at hadj
      cases h : d.snd with
      | none => exact h ▸ p.dart_snd_mem_support_of_mem_darts hd
      | some q =>
        rw [h] at hadj
        exact absurd ⟨q.2, by rw [h, hadj.1]⟩ hsnd
    have hlen : (p.takeUntil none hnone).length + (p.dropUntil none hnone).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have h1 : spiderDepth (some (i, r)) ≤ (p.takeUntil none hnone).length := by
      rw [← dist_spiderGraph_none]
      simpa only [Walk.length_reverse] using dist_le (p.takeUntil none hnone).reverse
    have h2 : spiderDepth z ≤ (p.dropUntil none hnone).length :=
      dist_spiderGraph_none z ▸ dist_le (p.dropUntil none hnone)
    omega

/-- Adding a non-edge `(x, y)` to `spiderGraph m L` yields distance savings `< α` for the shallower
endpoint `y` whenever `α > 2 L²`. -/
private theorem spider_addEdge_dist_savings_lt {m L : ℕ} {α : ℝ} (hα : 2 * (L : ℝ) ^ 2 < α)
    {x y : Option (Fin m × Fin L)} (hne : x ≠ y) (hdep : spiderDepth y ≤ spiderDepth x) :
    (∑ z : Option (Fin m × Fin L), ((spiderGraph m L).dist y z : ℝ)) -
      (∑ z : Option (Fin m × Fin L), ((addEdge (spiderGraph m L) x y).dist y z : ℝ)) < α := by
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hne
    | some p => simp only [spiderDepth] at hdep; omega
  | some p =>
    rcases p with ⟨i, r⟩
    let G := spiderGraph m L
    let G' := addEdge G (some (i, r)) y
    have hc : G.Connected := connected_spiderGraph m L
    have hno_save : ∀ z : Option (Fin m × Fin L), (∀ s : Fin L, z ≠ some (i, s)) →
        G'.dist y z = G.dist y z := by
      intro z hz_out
      have hG'_eq : G' = G ⊔ fromEdgeSet {s(y, some (i, r))} := by
        dsimp only [G']; rw [addEdge_comm]; rfl
      rw [hG'_eq, dist_sup_fromEdgeSet_singleton (hc y z) (hc (some (i, r)) z) hne.symm,
        min_eq_left_iff]
      have htri := hc.dist_triangle (u := y) (v := none) (w := z)
      rw [SimpleGraph.dist_comm (v := none), dist_spiderGraph_none, dist_spiderGraph_none] at htri
      have hxz : G.dist (some (i, r)) z = spiderDepth (some (i, r)) + spiderDepth z :=
        dist_spiderGraph_of_not_leg i r hz_out
      omega
    let legI : Finset (Option (Fin m × Fin L)) :=
      (univ : Finset (Fin L)).image fun s => some (i, s)
    have hleg_card : legI.card ≤ L := card_image_le.trans (by simp)
    have hsum_diff : (∑ z : Option (Fin m × Fin L), (G.dist y z : ℝ)) -
        (∑ z : Option (Fin m × Fin L), (G'.dist y z : ℝ)) ≤ 2 * (L : ℝ) ^ 2 := by
      rw [← sum_sub_distrib, ← sum_sdiff (subset_univ legI)]
      have hrest : ∑ z ∈ univ \ legI, ((G.dist y z : ℝ) - (G'.dist y z : ℝ)) = 0 :=
        sum_eq_zero fun z hz => by
          have hz_out : ∀ s : Fin L, z ≠ some (i, s) := fun s hs =>
            (mem_sdiff.mp hz).2 (mem_image.mpr ⟨s, mem_univ s, hs.symm⟩)
          rw [hno_save z hz_out, sub_self]
      rw [hrest, zero_add]
      calc ∑ z ∈ legI, ((G.dist y z : ℝ) - (G'.dist y z : ℝ))
          ≤ ∑ _z ∈ legI, (2 * (L : ℝ)) := sum_le_sum fun z hz => by
            obtain ⟨s, _, rfl⟩ := mem_image.mp hz
            have htri := hc.dist_triangle (u := y) (v := none) (w := some (i, s))
            rw [SimpleGraph.dist_comm (v := none), dist_spiderGraph_none,
              dist_spiderGraph_none] at htri
            have hyL : spiderDepth y ≤ L := by cases y with
              | none => simp [spiderDepth] | some q => exact q.2.isLt
            have hsL : spiderDepth (some (i, s)) ≤ L := s.isLt
            cast_linarith only [show G.dist y (some (i, s)) ≤ 2 * L by omega]
        _ = (legI.card : ℝ) * (2 * (L : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (2 * (L : ℝ)) := by cast_nlinarith only [hleg_card]
        _ = 2 * (L : ℝ) ^ 2 := by ring
    linarith

/-- **Pairwise stability of `spiderGraph m L`** for all `α > 2 L²`: every edge is a bridge, and for
every non-edge `(x, y)` the shallower endpoint strictly loses by adding `s(x, y)`. -/
theorem isPairwiseStable_spiderGraph {m L : ℕ} {α : ℝ} (hα : 2 * (L : ℝ) ^ 2 < α) :
    IsPairwiseStable α (spiderGraph m L) := by
  have hα₀ : 0 ≤ α := le_of_lt (lt_of_le_of_lt (by positivity) hα)
  have hT := isTree_spiderGraph m L
  refine ⟨fun _ _ hadj => playerECost_le_deleteEdges_of_isTree hT hadj,
    fun u v huv hnadj hlt => ?_⟩
  rcases le_total (spiderDepth v) (spiderDepth u) with hdep | hdep
  · rw [addEdge_comm, playerECost_lt_addEdge_iff hα₀ hT.connected huv.symm (fun h => hnadj h.symm),
      addEdge_comm]
    exact spider_addEdge_dist_savings_lt hα huv hdep
  · rw [playerECost_addEdge_lt_iff hα₀ hT.connected huv hnadj] at hlt
    have hlt' := spider_addEdge_dist_savings_lt hα huv.symm hdep
    rw [addEdge_comm] at hlt'
    linarith

/-- **Refutation of Theorem 19.6 for Jackson–Wolinsky pairwise stability** ([TardosWexler2007],
Exercise 19.8, p. 513): even under `α < √|V|`, connected pairwise stable networks can have
arbitrarily large Price of Anarchy (`SC(G) / OPT = Ω(n^{1/4}) → ∞`), refuting any `O(1 + α / √n)`
bound for pairwise stable equilibria of the bilateral local connection game. -/
theorem exists_isPairwiseStable_poa_gt_of_alpha_lt_sqrt_card (C : ℝ) :
    ∃ (m L : ℕ) (α : ℝ),
      0 < α ∧
      α < Real.sqrt (Fintype.card (Option (Fin m × Fin L))) ∧
      (spiderGraph m L).Connected ∧
      IsPairwiseStable α (spiderGraph m L) ∧
      C * socialCost α (starGraph (none : Option (Fin m × Fin L))) <
        socialCost α (spiderGraph m L) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max C 0)
  let L : ℕ := max 2 (3 * K + 1)
  let m : ℕ := 9 * L ^ 3
  let α : ℝ := 3 * (L : ℝ) ^ 2
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_gt_3C : 3 * max C 0 < (L : ℝ) := by
    have h3K : (3 * K + 1 : ℕ) ≤ L := le_max_right _ _
    cast_linarith only [hK, h3K]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_gt : 2 * (L : ℝ) ^ 2 < α := by dsimp only [α]; nlinarith
  have hcard : Fintype.card (Option (Fin m × Fin L)) = 9 * L ^ 4 + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, m]
    ring
  have hα_lt_sqrt : α < Real.sqrt (Fintype.card (Option (Fin m × Fin L))) := by
    rw [← Real.sqrt_sq hα_pos.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg α) ?_
    rw [hcard]; dsimp only [α]; cast_nlinarith
  -- Upper bound optimal (star) social cost: `≤ 216 L⁸`.
  have hopt_ub : socialCost α (starGraph (none : Option (Fin m × Fin L))) ≤ 216 * (L : ℝ) ^ 8 := by
    rw [socialCost_eq_networkCost, networkCost_starGraph, hcard, Nat.add_sub_cancel]
    dsimp only [α]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL6 : (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 8 :=
      pow_le_pow_right₀ hL1 (by norm_num : 6 ≤ 8)
    cast_nlinarith
  -- Lower bound spider social cost: `≥ 72 L⁹` from inter-leg distances.
  have hspider_lb : 72 * (L : ℝ) ^ 9 ≤ socialCost α (spiderGraph m L) := by
    have hsum_leg : (L : ℝ) ^ 3 ≤
        ∑ r : Fin L, ∑ s : Fin L, (((r.val + 1 : ℕ) : ℝ) + ((s.val + 1 : ℕ) : ℝ)) := by
      have hr_sum : (L : ℝ) ^ 2 ≤ 2 * ∑ r : Fin L, ((r.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by
          rw [Fin.sum_univ_eq_sum_range (fun k => k + 1), sum_add_distrib, sum_const, card_range,
            smul_eq_mul, mul_one, mul_add, mul_comm 2, sum_range_id_mul_two]
          cases hL : L with
          | zero => simp
          | succ L' => simp only [Nat.add_sub_cancel]; nlinarith
          : L ^ 2 ≤ 2 * ∑ r : Fin L, (r.val + 1))
      have hexp : ∑ r : Fin L, ∑ s : Fin L, (((r.val + 1 : ℕ) : ℝ) + ((s.val + 1 : ℕ) : ℝ)) =
          (L : ℝ) * (2 * ∑ r : Fin L, ((r.val + 1 : ℕ) : ℝ)) := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_sum]
        ring
      rw [hexp]
      calc (L : ℝ) ^ 3 = (L : ℝ) * (L : ℝ) ^ 2 := by ring
        _ ≤ (L : ℝ) * (2 * ∑ r : Fin L, ((r.val + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_sum hL_pos.le
    have hdist_lb : ((m * (m - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 ≤
        ∑ u : Option (Fin m × Fin L), ∑ v : Option (Fin m × Fin L),
          ((spiderGraph m L).dist u v : ℝ) := by
      rw [Fintype.sum_option]
      refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => Nat.cast_nonneg _))
      calc ((m * (m - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3
          = ∑ i : Fin m, ∑ j ∈ univ.erase i, (L : ℝ) ^ 3 := by
            simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]
            ring
        _ ≤ ∑ i : Fin m, ∑ j ∈ univ.erase i,
              ∑ r : Fin L, ∑ s : Fin L, (((r.val + 1 : ℕ) : ℝ) + ((s.val + 1 : ℕ) : ℝ)) :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => hsum_leg
        _ = ∑ i : Fin m, ∑ r : Fin L, ∑ j ∈ univ.erase i, ∑ s : Fin L,
              ((spiderGraph m L).dist (some (i, r)) (some (j, s)) : ℝ) := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm (s := univ.erase i)]
            refine sum_congr rfl fun r _ => sum_congr rfl fun j hj => sum_congr rfl fun s _ => ?_
            rw [dist_spiderGraph_of_not_leg i r fun t ht =>
              ne_of_mem_erase hj (congrArg Prod.fst (Option.some.inj ht))]
            simp only [spiderDepth, Nat.cast_add]
        _ ≤ ∑ p : Fin m × Fin L, ∑ v : Option (Fin m × Fin L),
              ((spiderGraph m L).dist (some p) v : ℝ) := by
            rw [Fintype.sum_prod_type]
            refine sum_le_sum fun i _ => sum_le_sum fun r _ => ?_
            rw [Fintype.sum_option, Fintype.sum_prod_type]
            refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
            exact sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hm_bound : 72 * (L : ℝ) ^ 6 ≤ ((m * (m - 1) : ℕ) : ℝ) := by
      have hnat : 72 * L ^ 6 ≤ m * (m - 1) := by
        have hm_ge : 8 * L ^ 3 ≤ m - 1 := by
          have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
          dsimp only [m]; omega
        calc 72 * L ^ 6 = (9 * L ^ 3) * (8 * L ^ 3) := by ring
          _ ≤ m * (m - 1) := Nat.mul_le_mul_left m hm_ge
      exact_mod_cast hnat
    have hmul : 72 * (L : ℝ) ^ 9 ≤ ((m * (m - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
      calc 72 * (L : ℝ) ^ 9 = (72 * (L : ℝ) ^ 6) * (L : ℝ) ^ 3 := by ring
        _ ≤ ((m * (m - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hm_bound (by positivity)
    rw [socialCost_eq_networkCost, networkCost_def]
    linarith [mul_nonneg (mul_nonneg zero_le_two hα_pos.le)
      (Nat.cast_nonneg (α := ℝ) (spiderGraph m L).edgeSet.ncard)]
  refine ⟨m, L, α, hα_pos, hα_lt_sqrt, connected_spiderGraph m L,
    isPairwiseStable_spiderGraph hα_gt, ?_⟩
  have hopt_nn : 0 ≤ socialCost α (starGraph (none : Option (Fin m × Fin L))) := by
    rw [socialCost_eq_networkCost]; exact networkCost_nonneg (by linarith) _
  have h1 : C * socialCost α (starGraph (none : Option (Fin m × Fin L))) ≤
      max C 0 * (216 * (L : ℝ) ^ 8) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hopt_nn).trans
      (mul_le_mul_of_nonneg_left hopt_ub (le_max_right C 0))
  have hgap : (216 * max C 0) * (L : ℝ) ^ 8 < (72 * (L : ℝ)) * (L : ℝ) ^ 8 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

end SpiderCounterexample

end Cslib.GameTheory.BilateralLocalConnection
