/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.NetworkFormation.LocalConnection
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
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
    playerECost α G u = ⊤ ↔ ∃ v : V, ¬ G.Reachable u v := by
  have hfin : ENNReal.ofReal α * ((G.neighborSet u).ncard : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  simp only [playerECost_def, ENNReal.add_eq_top, hfin, false_or, ENNReal.sum_eq_top, mem_univ,
    true_and, ENat.toENNReal_eq_top]
  exact ⟨fun ⟨v, hv⟩ => ⟨v, fun hr => edist_ne_top_iff_reachable.mpr hr hv⟩,
    fun ⟨v, hv⟩ => ⟨v, edist_eq_top_of_not_reachable hv⟩⟩

theorem playerECost_eq_ofReal_of_forall_reachable {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V} {u : V}
    (hr : ∀ v : V, G.Reachable u v) :
    playerECost α G u = ENNReal.ofReal (playerCost α G u) := by
  rw [playerECost_def, playerCost_def,
    ENNReal.ofReal_add (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _),
    ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
  congr 1
  exact sum_congr rfl fun v _ => by
    rw [← (hr v).coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

theorem playerECost_eq_ofReal_of_connected {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Connected) (u : V) :
    playerECost α G u = ENNReal.ofReal (playerCost α G u) :=
  playerECost_eq_ofReal_of_forall_reachable hα (hc u)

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
  refine ⟨fun u v hadj => ?_, fun u v huv hnadj hlt => ?_⟩
  · have hbr : (starGraph r).IsBridge s(u, v) :=
      (isBridge_iff_forall_cycle_notMem hadj).mpr fun _ p hp _ =>
        (isTree_starGraph r).isAcyclic p hp
    have htop : playerECost α ((starGraph r).deleteEdges {s(u, v)}) u = ⊤ :=
      playerECost_eq_top_iff.mpr ⟨v, isBridge_iff.mp hbr⟩
    rw [htop]; exact le_top
  · -- Neither `u` nor `v` is `r`; adding `(u, v)` reduces `u`'s distance only to `v` (from `2` to
    -- `1`), saving `1 ≤ α` so `u` cannot strictly improve.
    have hur : u ≠ r := fun h => hnadj (h ▸ starGraph_adj_center_iff.mpr huv)
    have hvr : v ≠ r := fun h => hnadj (h ▸ starGraph_center_adj' huv.symm)
    let G' := addEdge (starGraph r) u v
    have hc' : G'.Connected := hc.mono (le_addEdge _ _ _)
    have hpos : 0 < playerCost α (starGraph r) u := by
      rw [playerCost_def]
      have h1 : (1 : ℝ) ≤ ∑ w : V, ((starGraph r).dist u w : ℝ) :=
        calc (1 : ℝ) = ((starGraph r).dist u r : ℝ) := by
              rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj' hur.symm), Nat.cast_one]
          _ ≤ ∑ w : V, ((starGraph r).dist u w : ℝ) :=
              single_le_sum (fun _ _ => Nat.cast_nonneg _) (mem_univ r)
      have : 0 ≤ α * (((starGraph r).neighborSet u).ncard : ℝ) := by positivity
      linarith
    rw [playerECost_eq_ofReal_of_connected hα₀ hc' u,
      playerECost_eq_ofReal_of_connected hα₀ hc u,
      ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
    exfalso
    have hdeg : (G'.neighborSet u).ncard = ((starGraph r).neighborSet u).ncard + 1 :=
      ncard_neighborSet_addEdge huv hnadj
    have hdist_ge : ∀ w : V, w ≠ v → (starGraph r).dist u w ≤ G'.dist u w := by
      intro w hwv
      rcases eq_or_ne w u with rfl | hwu
      · simp
      · rcases eq_or_ne w r with rfl | hwr
        · rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj' hur.symm)]
          exact hc'.pos_dist_of_ne hur
        · have hnot : ¬ G'.Adj u w := by
            rw [addEdge_adj, starGraph_adj, Sym2.eq_iff]
            rintro (⟨_, rfl | rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩)
            · exact hur rfl
            · exact hwr rfl
            · exact hwv rfl
            · exact huv rfl
          have h2 : (starGraph r).dist u w ≤ 2 := by
            have htri := hc.dist_triangle (u := u) (v := r) (w := w)
            rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj' hur.symm),
              dist_eq_one_iff_adj.mpr (starGraph_adj_center_iff.mpr hwr.symm)] at htri
            omega
          have hge2 := hc'.one_lt_dist_of_ne_of_not_adj hwu.symm hnot
          omega
    have hsum_le : (∑ w : V, ((starGraph r).dist u w : ℝ)) ≤
        (∑ w : V, (G'.dist u w : ℝ)) + 1 := by
      classical
      rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _ (mem_univ v)]
      have hrest : ∑ w ∈ univ.erase v, ((starGraph r).dist u w : ℝ) ≤
          ∑ w ∈ univ.erase v, (G'.dist u w : ℝ) :=
        sum_le_sum fun w hw => Nat.cast_le.mpr (hdist_ge w (ne_of_mem_erase hw))
      have huv2 : (starGraph r).dist u v ≤ 2 := by
        have htri := hc.dist_triangle (u := u) (v := r) (w := v)
        rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj' hur.symm),
          dist_eq_one_iff_adj.mpr (starGraph_adj_center_iff.mpr hvr.symm)] at htri
        omega
      have huv1 : G'.dist u v = 1 := dist_eq_one_iff_adj.mpr (adj_addEdge huv)
      have hcast : ((starGraph r).dist u v : ℝ) ≤ (G'.dist u v : ℝ) + 1 := by
        rw [huv1]; exact_mod_cast (show (starGraph r).dist u v ≤ 1 + 1 by omega)
      linarith
    rw [playerCost_def, playerCost_def, hdeg, Nat.cast_add, Nat.cast_one] at hlt
    linarith

/-- **The complete graph is pairwise stable for `0 ≤ α ≤ 1`** ([TardosWexler2007], Section 19.5.1,
p. 507). -/
theorem isPairwiseStable_top {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1) :
    IsPairwiseStable α (⊤ : SimpleGraph V) := by
  refine ⟨fun u v hadj => ?_, fun u v huv hnadj => False.elim (hnadj huv)⟩
  let G' := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
  by_cases htop : playerECost α G' u = ⊤
  · rw [htop]; exact le_top
  · have hr' : ∀ w : V, G'.Reachable u w := fun w => by
      by_contra h
      exact htop (playerECost_eq_top_iff.mpr ⟨w, h⟩)
    rw [playerECost_eq_ofReal_of_forall_reachable hα₀ (preconnected_top u),
      playerECost_eq_ofReal_of_forall_reachable hα₀ hr',
      ENNReal.ofReal_le_ofReal_iff (playerCost_nonneg hα₀ G' u),
      playerCost_def, playerCost_def]
    have hdeg := ncard_neighborSet_deleteEdges (G := (⊤ : SimpleGraph V)) hadj
    have hdegR : ((G'.neighborSet u).ncard : ℝ) + 1 =
        (((⊤ : SimpleGraph V).neighborSet u).ncard : ℝ) := by exact_mod_cast hdeg
    have hdist_le : (∑ w : V, (((⊤ : SimpleGraph V).dist u w : ℝ))) + 1 ≤
        ∑ w : V, (G'.dist u w : ℝ) := by
      classical
      rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _ (mem_univ v)]
      have hrest : ∑ w ∈ univ.erase v, (((⊤ : SimpleGraph V).dist u w : ℝ)) ≤
          ∑ w ∈ univ.erase v, (G'.dist u w : ℝ) :=
        sum_le_sum fun w _ =>
          Nat.cast_le.mpr ((hr' w).dist_anti (deleteEdges_le _))
      have hv1 : (⊤ : SimpleGraph V).dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
      have hv2 : 2 ≤ G'.dist u v :=
        (hr' v).one_lt_dist_of_ne_of_not_adj hadj.ne (by simp [G', deleteEdges_adj])
      have hvR : (((⊤ : SimpleGraph V).dist u v : ℝ)) + 1 ≤ (G'.dist u v : ℝ) := by
        rw [hv1]; exact_mod_cast hv2
      linarith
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

private theorem pathGraph_isBridge_of_succ {n : ℕ} {u v : Fin n} (huv : u.val + 1 = v.val) :
    (pathGraph n).IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨q⟩
  obtain ⟨d, _, hd1, hd2⟩ := q.exists_boundary_dart {x : Fin n | x.val ≤ u.val}
    (Set.mem_ofPred_eq.mpr le_rfl) (by simp; omega)
  have hd_adj := deleteEdges_adj.mp d.adj
  have hpa := pathGraph_adj.mp hd_adj.1
  have h1 : d.fst.val ≤ u.val := hd1
  have h2 : ¬ d.snd.val ≤ u.val := hd2
  have hfst : d.fst = u := Fin.ext (by omega)
  have hsnd : d.snd = v := Fin.ext (by omega)
  exact hd_adj.2 (Set.mem_singleton_iff.mpr (by rw [hfst, hsnd]))

/-- **Every path is pairwise stable for sufficiently large `α`** ([TardosWexler2007], Exercise 19.5,
p. 513): for every `n ≥ 1` and every `α ≥ n * (n - 1)`, `pathGraph n` is pairwise stable. -/
theorem isPairwiseStable_pathGraph {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ α) :
    IsPairwiseStable α (pathGraph n) := by
  have hα₀ : 0 ≤ α := le_trans (by positivity) hα
  have hc : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine ⟨fun u v hadj => ?_, fun u v huv hnadj hlt => ?_⟩
  · -- Deleting any edge disconnects `pathGraph n`: every path edge is a bridge.
    have hbr : (pathGraph n).IsBridge s(u, v) :=
      (pathGraph_adj.mp hadj).elim pathGraph_isBridge_of_succ fun h => by
        rw [Sym2.eq_swap]; exact pathGraph_isBridge_of_succ h
    have htop : playerECost α ((pathGraph n).deleteEdges {s(u, v)}) u = ⊤ :=
      playerECost_eq_top_iff.mpr ⟨v, isBridge_iff.mp hbr⟩
    rw [htop]; exact le_top
  · -- Adding any non-edge saves at most `∑_w dist(u, w) ≤ n * (n - 1) ≤ α`, so `u` cannot strictly
    -- improve.
    exfalso
    let G' := addEdge (pathGraph n) u v
    have hc' : G'.Connected := hc.mono (le_addEdge _ _ _)
    rw [playerECost_eq_ofReal_of_connected hα₀ hc' u,
      playerECost_eq_ofReal_of_connected hα₀ hc u] at hlt
    have hcost_lt : playerCost α G' u < playerCost α (pathGraph n) u := by
      by_contra hge
      push Not at hge
      exact hlt.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hdeg := ncard_neighborSet_addEdge (G := pathGraph n) huv hnadj
    have hdist_ub : ∑ w : Fin n, ((pathGraph n).dist u w : ℝ) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      calc ∑ w : Fin n, ((pathGraph n).dist u w : ℝ)
          ≤ ∑ _w : Fin n, ((n - 1 : ℕ) : ℝ) := sum_le_sum fun w _ => by
            have hed := edist_pathGraph u w
            rw [← (hc u w).coe_dist_eq_edist] at hed
            have hd : (pathGraph n).dist u w = (w : ℕ) - u + (u - w) := Nat.cast_injective hed
            have hle : (pathGraph n).dist u w ≤ n - 1 := by
              have hu := u.isLt; have hw := w.isLt; omega
            exact_mod_cast hle
        _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdist'_nn : (0 : ℝ) ≤ ∑ w : Fin n, (G'.dist u w : ℝ) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [playerCost_def, playerCost_def, hdeg, Nat.cast_add, Nat.cast_one] at hcost_lt
    linarith

end PathPairwiseStable

/-! ### Exercise 19.8 (positive): Lemma 19.4 and Theorem 19.5 for pairwise stable networks -/

section BilateralPoAUpper

variable {V : Type*} [Fintype V]

/-- For a connected pairwise stable network `G`, the non-bridge incident edges of each vertex `u`
cost at most `2 * G.diam * (n - 1)` ([TardosWexler2007], Exercise 19.8 / Lemma 19.4, p. 513). -/
private theorem mul_nonBridge_degree_le {α : ℝ} (hα₀ : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Connected) (hs : IsPairwiseStable α G) (u : V) :
    α * ((open scoped Classical in
        #({ v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) })) : ℝ) ≤
      (2 * G.diam : ℝ) * (Fintype.card V - 1 : ℕ) := by
  classical
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · simp only [zero_mul]; positivity
  · let NB := { v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) }
    have hNB_eq : (open scoped Classical in
        #({ v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) })) = #NB := by congr
    rw [hNB_eq]
    refine mul_card_le_two_mul_diam_mul_card_sub_one hc u NB
      (fun v hv => ((mem_neighborFinset G u v).mp (mem_filter.mp hv).1).ne.symm) fun v hv_nb => ?_
    obtain ⟨hv_adj, hnb⟩ := mem_filter.mp hv_nb
    have hadj : G.Adj u v := (mem_neighborFinset G u v).mp hv_adj
    let Gv := G.deleteEdges {s(u, v)}
    have hGv_conn : Gv.Connected := hc.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hsum_Gv := sum_dist_deleteEdges_le_add_two_mul_diam hc hadj hnb
    have hps := hs.1 hadj
    rw [playerECost_eq_ofReal_of_connected hα₀ hc u,
      playerECost_eq_ofReal_of_connected hα₀ hGv_conn u,
      ENNReal.ofReal_le_ofReal_iff (playerCost_nonneg hα₀ Gv u),
      playerCost_def, playerCost_def] at hps
    have hdegR : ((Gv.neighborSet u).ncard : ℝ) + 1 = ((G.neighborSet u).ncard : ℝ) := by
      exact_mod_cast ncard_neighborSet_deleteEdges hadj
    have hsumR : (∑ w : V, (Gv.dist u w : ℝ)) ≤
        (∑ w : V, (G.dist u w : ℝ)) + (2 * G.diam : ℝ) *
          ((open scoped Classical in
            #(univ.filter fun w => G.dist u w < Gv.dist u w)) : ℝ) := by
      exact_mod_cast hsum_Gv
    dsimp only [Gv] at hps hdegR hsumR ⊢
    rw [← hdegR, mul_add, mul_one] at hps
    linarith

/-- **Bilateral Lemma 19.4 (real-valued)** ([TardosWexler2007], Exercise 19.8, p. 513): if a
connected pairwise stable network `G` (`α ≥ 0`) has diameter `d`, its bilateral social cost is at
most `3d` times that of any connected network `G'`. -/
theorem IsPairwiseStable.socialCost_le_three_mul_diam_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G)
    {G' : SimpleGraph V} (hc' : G'.Connected) :
    socialCost α G ≤ (3 * G.diam : ℝ) * socialCost α G' := by
  classical
  -- Split degree sum into bridge incidences (`≤ 2 (n - 1)`) and non-bridge incidences.
  have hdeg_split : ∀ u : V, (G.neighborSet u).ncard =
      #{ v ∈ G.neighborFinset u | G.IsBridge s(u, v) } +
        #{ v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) } := fun u => by
    rw [ncard_neighborSet_eq_card_neighborFinset, card_filter_add_card_filter_not]
  have hbr_sum : (∑ u : V, #{ v ∈ G.neighborFinset u | G.IsBridge s(u, v) }) ≤
      2 * (Fintype.card V - 1) := by
    obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
    have hsub : ∀ u : V,
        { v ∈ G.neighborFinset u | G.IsBridge s(u, v) } ⊆ T.neighborFinset u := by
      intro u v hv
      obtain ⟨_, hbr⟩ := mem_filter.mp hv
      rw [mem_neighborFinset]
      by_contra hnot
      exact isBridge_iff.mp hbr <| (hT.connected u v).mono fun a b hab =>
        deleteEdges_adj.mpr ⟨hTG hab, fun heq => by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot hab
          · exact hnot hab.symm⟩
    calc ∑ u : V, #{ v ∈ G.neighborFinset u | G.IsBridge s(u, v) }
        ≤ ∑ u : V, #(T.neighborFinset u) := sum_le_sum fun u _ => card_le_card (hsub u)
      _ = 2 * #T.edgeFinset := by
          simp only [T.card_neighborFinset_eq_degree, T.sum_degrees_eq_twice_card_edges]
      _ = 2 * (Fintype.card V - 1) := by have := hT.card_edgeFinset; omega
  have hedge_deg : α * ((∑ u : V, (G.neighborSet u).ncard : ℕ) : ℝ) ≤
      2 * α * (Fintype.card V - 1 : ℕ) +
        (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
    simp only [hdeg_split, sum_add_distrib, Nat.cast_add, mul_add]
    have hbrR : α * ((∑ u : V, #{ v ∈ G.neighborFinset u | G.IsBridge s(u, v) } : ℕ) : ℝ) ≤
        2 * α * (Fintype.card V - 1 : ℕ) := by
      have hcast : ((∑ u : V, #{ v ∈ G.neighborFinset u | G.IsBridge s(u, v) } : ℕ) : ℝ) ≤
          2 * ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hbr_sum
      nlinarith
    have hnbR : α * ((∑ u : V, #{ v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) } : ℕ) : ℝ) ≤
        (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
      rw [Nat.cast_sum, mul_sum]
      calc ∑ u : V, α * (#({ v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) }) : ℝ)
          ≤ ∑ _u : V, (2 * G.diam : ℝ) * (Fintype.card V - 1 : ℕ) :=
            sum_le_sum fun u _ => by convert mul_nonBridge_degree_le hα₀ hc hs u using 3
        _ = (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
            rw [sum_const, card_univ, nsmul_eq_mul]; ring
    linarith
  have hedge_eq : (2 * α) * (G.edgeSet.ncard : ℝ) =
      α * ((∑ u : V, (G.neighborSet u).ncard : ℕ) : ℝ) := by
    have h1 := socialCost_eq_networkCost α G
    rw [socialCost_def, networkCost_def] at h1
    simp only [playerCost_def, sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at h1
    linarith
  rw [socialCost_eq_networkCost, socialCost_eq_networkCost]
  exact networkCost_le_three_mul_diam_mul (by linarith) hc hc' (hedge_eq ▸ hedge_deg)

/-- **Bilateral Lemma 19.4 (extended)** ([TardosWexler2007], Exercise 19.8, p. 513): every connected
pairwise stable network `G` (`α ≥ 0`) satisfies `socialECost α G ≤ 3 * G.diam * socialECost α G'`.
-/
theorem IsPairwiseStable.socialECost_le_three_mul_diam_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) (G' : SimpleGraph V) :
    socialECost α G ≤ ((3 * G.diam : ℕ) : ℝ≥0∞) * socialECost α G' := by
  have : Nonempty V := hc.nonempty
  by_cases hnt : Nontrivial V
  · by_cases hc' : G'.Connected
    · rw [socialECost_eq_networkECost, socialECost_eq_networkECost,
        networkECost_eq_ofReal_of_connected (by linarith) hc,
        networkECost_eq_ofReal_of_connected (by linarith) hc',
        ← socialCost_eq_networkCost, ← socialCost_eq_networkCost,
        ← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hs.socialCost_le_three_mul_diam_mul hα₀ hc hc')
    · have hd_ne : G.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hc)
      rw [socialECost_eq_networkECost α G', networkECost_eq_top_iff.mpr hc',
        ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))]
      exact le_top
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have h0 : socialCost α G = 0 := by
      have := hs.socialCost_le_three_mul_diam_mul hα₀ hc hc
      rw [diam_eq_zero.mpr (Or.inr ‹Subsingleton V›), Nat.cast_zero, mul_zero, zero_mul] at this
      have hnn : 0 ≤ socialCost α G := by
        rw [socialCost_eq_networkCost]; exact networkCost_nonneg (by linarith) G
      linarith
    rw [socialECost_eq_networkECost, networkECost_eq_ofReal_of_connected (by linarith) hc,
      ← socialCost_eq_networkCost, h0, ENNReal.ofReal_zero]
    exact zero_le

/-- Real-valued distance savings from adding `s(x, y)` to a connected graph `G`. -/
private theorem sum_dist_sub_addEdge_ge {G : SimpleGraph V} (hc : G.Connected)
    {x y : V} (hxy : x ≠ y) :
    (((G.dist x y / 2) * (G.dist x y - G.dist x y / 2) : ℕ) : ℝ) ≤
      (∑ w : V, (G.dist x w : ℝ)) - ∑ w : V, ((addEdge G x y).dist x w : ℝ) := by
  have hle := le_addEdge G x y
  have hnat := sum_dist_sub_le_of_shortcut hc hle (adj_addEdge hxy)
  have hsum_eq : (∑ w : V, (G.dist x w - (addEdge G x y).dist x w)) +
      ∑ w : V, (addEdge G x y).dist x w = ∑ w : V, G.dist x w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => Nat.sub_add_cancel ((hc x w).dist_anti hle)
  have hsubR : (((G.dist x y / 2) * (G.dist x y - G.dist x y / 2) : ℕ) : ℝ) ≤
      ((∑ w : V, (G.dist x w - (addEdge G x y).dist x w) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hsumR : ((∑ w : V, (G.dist x w - (addEdge G x y).dist x w) : ℕ) : ℝ) +
      ∑ w : V, ((addEdge G x y).dist x w : ℝ) = ∑ w : V, (G.dist x w : ℝ) := by
    exact_mod_cast hsum_eq
  linarith

/-- **Bilateral Theorem 19.5 (sharp diameter bound `√(4α + 1)`)** ([TardosWexler2007],
Exercise 19.8, p. 513): every connected pairwise stable network (`α ≥ 0`) has diameter at most
`√(4α + 1)`. -/
theorem IsPairwiseStable.diam_le_sqrt_four_mul_add_one {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) :
    (G.diam : ℝ) ≤ Real.sqrt (4 * α + 1) := by
  refine nat_le_sqrt_four_mul_add_one_of_half_mul_le hα₀ fun hd2 => ?_
  have : Nonempty V := hc.nonempty
  obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam
  have huv : u ≠ v := fun h => by rw [h, SimpleGraph.dist_self] at huv_dist; omega
  have hnadj : ¬ G.Adj u v := fun h => by have := dist_eq_one_iff_adj.mpr h; omega
  by_contra hgt
  push Not at hgt
  let G' := addEdge G u v
  have hc' : G'.Connected := hc.mono (le_addEdge G u v)
  have hsave_u := sum_dist_sub_addEdge_ge hc huv
  rw [huv_dist] at hsave_u
  have hsave_v := sum_dist_sub_addEdge_ge hc huv.symm
  rw [SimpleGraph.dist_comm, huv_dist, addEdge_comm] at hsave_v
  have hdeg_u := ncard_neighborSet_addEdge (G := G) huv hnadj
  have hdeg_v : (G'.neighborSet v).ncard = (G.neighborSet v).ncard + 1 := by
    rw [show G' = addEdge G v u from addEdge_comm G u v]
    exact ncard_neighborSet_addEdge huv.symm (fun h => hnadj h.symm)
  have hcost_u : playerCost α G' u < playerCost α G u := by
    rw [playerCost_def, playerCost_def, hdeg_u, Nat.cast_add, Nat.cast_one]
    linarith
  have hcost_v : playerCost α G' v < playerCost α G v := by
    rw [playerCost_def, playerCost_def, hdeg_v, Nat.cast_add, Nat.cast_one]
    linarith
  have heu : playerECost α G' u < playerECost α G u := by
    rw [playerECost_eq_ofReal_of_connected hα₀ hc' u,
      playerECost_eq_ofReal_of_connected hα₀ hc u]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [playerCost_nonneg hα₀ G' u])).mpr hcost_u
  have hev := hs.2 huv hnadj heu
  rw [playerECost_eq_ofReal_of_connected hα₀ hc v,
    playerECost_eq_ofReal_of_connected hα₀ hc' v] at hev
  exact hev.not_ge (ENNReal.ofReal_le_ofReal hcost_v.le)

/-- **Bilateral Theorem 19.5 (diameter `≤ 2√α + 1`)** ([TardosWexler2007], Exercise 19.8, p. 513).
-/
theorem IsPairwiseStable.diam_le_two_mul_sqrt_add_one {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) :
    (G.diam : ℝ) ≤ 2 * Real.sqrt α + 1 := by
  calc (G.diam : ℝ)
      ≤ Real.sqrt (4 * α + 1) := hs.diam_le_sqrt_four_mul_add_one hα₀ hc
    _ ≤ Real.sqrt ((2 * Real.sqrt α + 1) ^ 2) := Real.sqrt_le_sqrt <| by
        have := Real.sq_sqrt hα₀; have := Real.sqrt_nonneg α; nlinarith
    _ = 2 * Real.sqrt α + 1 := Real.sqrt_sq (by positivity)

/-- **Bilateral Theorem 19.5 (`PoA ≤ 6√α + 3 = O(√α)`)** ([TardosWexler2007], Exercise 19.8,
p. 513): every connected pairwise stable network (`α ≥ 0`) has bilateral social cost at most
`(6√α + 3)` times that of any network `G'`. -/
theorem IsPairwiseStable.socialECost_le_six_mul_sqrt_add_three_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Connected) (hs : IsPairwiseStable α G) (G' : SimpleGraph V) :
    socialECost α G ≤ ENNReal.ofReal (6 * Real.sqrt α + 3) * socialECost α G' := by
  have h3d : (((3 * G.diam : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal (6 * Real.sqrt α + 3) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [hs.diam_le_two_mul_sqrt_add_one hα₀ hc]
  exact (hs.socialECost_le_three_mul_diam_mul hα₀ hc G').trans (by gcongr)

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

/-- Exact distance formula between vertices of `spiderGraph m L`. -/
private def spiderFormula {m L : ℕ} : Option (Fin m × Fin L) → Option (Fin m × Fin L) → ℕ
  | none, none => 0
  | none, some (_, r) => r.val + 1
  | some (_, r), none => r.val + 1
  | some (i, r), some (j, s) =>
      if i = j then (r.val - s.val) + (s.val - r.val) else (r.val + 1) + (s.val + 1)

private theorem spiderFormula_step {m L : ℕ} {x y z : Option (Fin m × Fin L)}
    (hadj : (spiderGraph m L).Adj x y) :
    spiderFormula x z ≤ 1 + spiderFormula y z := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim hadj
    | some q =>
      rcases q with ⟨j, s⟩
      change s.val = 0 at hadj
      cases z with
      | none => simp [spiderFormula, hadj]
      | some w =>
        rcases w with ⟨k, t⟩
        simp only [spiderFormula]
        split_ifs <;> omega
  | some p =>
    rcases p with ⟨i, r⟩
    cases y with
    | none =>
      change r.val = 0 at hadj
      cases z with
      | none => simp [spiderFormula, hadj]
      | some w =>
        rcases w with ⟨k, t⟩
        simp only [spiderFormula]
        split_ifs <;> omega
    | some q =>
      rcases q with ⟨j, s⟩
      obtain ⟨rfl, hstep⟩ := hadj
      cases z with
      | none => simp only [spiderFormula]; omega
      | some w =>
        rcases w with ⟨k, t⟩
        simp only [spiderFormula]
        split_ifs <;> omega

private theorem spiderFormula_le_walk_length {m L : ℕ} {x z : Option (Fin m × Fin L)}
    (p : (spiderGraph m L).Walk x z) : spiderFormula x z ≤ p.length := by
  induction p with
  | @nil u =>
    cases u with
    | none => simp [spiderFormula]
    | some q => simp [spiderFormula]
  | @cons _ _ w hadj _ ih =>
    simp only [Walk.length_cons]
    have := spiderFormula_step (z := w) hadj
    omega

private theorem spider_reachable_and_dist_to_none {m L : ℕ} (i : Fin m) :
    ∀ (r : Fin L),
      (spiderGraph m L).Reachable none (some (i, r)) ∧
      (spiderGraph m L).dist none (some (i, r)) ≤ r.val + 1 := by
  intro ⟨r, hr⟩
  induction r with
  | zero =>
    have hadj : (spiderGraph m L).Adj none (some (i, ⟨0, hr⟩)) := rfl
    exact ⟨hadj.reachable, (dist_eq_one_iff_adj.mpr hadj).le⟩
  | succ r ih =>
    obtain ⟨hreach, hdist⟩ := ih (by omega)
    have hadj : (spiderGraph m L).Adj (some (i, ⟨r, by omega⟩)) (some (i, ⟨r + 1, hr⟩)) :=
      ⟨rfl, Or.inl rfl⟩
    refine ⟨hreach.trans hadj.reachable, ?_⟩
    have htri := hreach.dist_triangle_left (some (i, ⟨r + 1, hr⟩))
    have h1 : (spiderGraph m L).dist (some (i, ⟨r, by omega⟩)) (some (i, ⟨r + 1, hr⟩)) = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    dsimp only at hdist ⊢
    omega

theorem connected_spiderGraph (m L : ℕ) : (spiderGraph m L).Connected := by
  have h0 : ∀ x : Option (Fin m × Fin L), (spiderGraph m L).Reachable none x := fun x => by
    cases x with
    | none => exact Reachable.rfl
    | some p => exact (spider_reachable_and_dist_to_none p.1 p.2).1
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private theorem spider_same_leg_dist_le {m L : ℕ} (i : Fin m) {r s : Fin L} (hrs : r.val ≤ s.val) :
    (spiderGraph m L).dist (some (i, r)) (some (i, s)) ≤ s.val - r.val := by
  suffices ∀ d : ℕ, ∀ (hd : r.val + d ≤ s.val),
      (spiderGraph m L).dist (some (i, r)) (some (i, ⟨r.val + d, by omega⟩)) ≤ d by
    have h := this (s.val - r.val) (by omega)
    have heq : (⟨r.val + (s.val - r.val), by omega⟩ : Fin L) = s := Fin.ext (by simp; omega)
    rwa [heq] at h
  intro d
  induction d with
  | zero =>
    intro _
    have heq : (⟨r.val + 0, by omega⟩ : Fin L) = r := Fin.ext (by simp)
    rw [heq, SimpleGraph.dist_self]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    have hadj : (spiderGraph m L).Adj (some (i, ⟨r.val + d, by omega⟩))
        (some (i, ⟨r.val + (d + 1), by omega⟩)) := ⟨rfl, Or.inl rfl⟩
    have htri := (connected_spiderGraph m L).dist_triangle (u := some (i, r))
      (v := some (i, ⟨r.val + d, by omega⟩)) (w := some (i, ⟨r.val + (d + 1), by omega⟩))
    have h1 := dist_eq_one_iff_adj.mpr hadj
    omega

/-- Exact shortest-path distance in `spiderGraph m L`. -/
private theorem dist_spiderGraph {m L : ℕ} (x y : Option (Fin m × Fin L)) :
    (spiderGraph m L).dist x y = spiderFormula x y := by
  have hc := connected_spiderGraph m L
  obtain ⟨w_walk, hw_len⟩ := hc.exists_walk_length_eq_dist x y
  have hlb : spiderFormula x y ≤ (spiderGraph m L).dist x y :=
    hw_len ▸ spiderFormula_le_walk_length w_walk
  refine le_antisymm ?_ hlb
  cases x with
  | none =>
    cases y with
    | none => simp [spiderFormula]
    | some q => exact (spider_reachable_and_dist_to_none q.1 q.2).2
  | some p =>
    rcases p with ⟨i, r⟩
    cases y with
    | none =>
      rw [SimpleGraph.dist_comm]
      exact (spider_reachable_and_dist_to_none i r).2
    | some q =>
      rcases q with ⟨j, s⟩
      simp only [spiderFormula]
      split_ifs with hij
      · subst hij
        rcases le_total r.val s.val with h | h
        · exact (spider_same_leg_dist_le i h).trans (by omega)
        · rw [SimpleGraph.dist_comm]
          exact (spider_same_leg_dist_le i h).trans (by omega)
      · have htri := hc.dist_triangle (u := some (i, r)) (v := none) (w := some (j, s))
        have h1 : (spiderGraph m L).dist (some (i, r)) none ≤ r.val + 1 := by
          rw [SimpleGraph.dist_comm]; exact (spider_reachable_and_dist_to_none i r).2
        have h2 : (spiderGraph m L).dist none (some (j, s)) ≤ s.val + 1 :=
          (spider_reachable_and_dist_to_none j s).2
        omega

/-- Every edge of `spiderGraph m L` is a bridge (deleting it disconnects the deeper endpoint from
`none`). -/
private theorem spiderGraph_isBridge {m L : ℕ} {u v : Option (Fin m × Fin L)}
    (hadj : (spiderGraph m L).Adj u v) : (spiderGraph m L).IsBridge s(u, v) := by
  rw [isBridge_iff]
  intro hr
  -- Orient `(a, b)` with `a` closer to `none` and `b = some (i, s)` deeper on leg `i`.
  have hcut : ∀ (i : Fin m) (s : Fin L) (a : Option (Fin m × Fin L)),
      (spiderGraph m L).Adj a (some (i, s)) →
      spiderDepth a + 1 = spiderDepth (some (i, s)) →
      ¬ ((spiderGraph m L).deleteEdges {s(a, some (i, s))}).Reachable a (some (i, s)) := by
    intro i s a hadj_as hdep ⟨q⟩
    let S : Set (Option (Fin m × Fin L)) := { x |
      match x with
      | none => False
      | some (j, t) => j = i ∧ s.val ≤ t.val }
    have ha_not : a ∉ S := by
      cases a with
      | none => simp [S]
      | some p =>
        rcases p with ⟨j, t⟩
        dsimp only [spiderDepth] at hdep
        simp only [S, Set.mem_ofPred_eq]
        rintro ⟨_, hle⟩; omega
    have hs_in : (some (i, s) : Option (Fin m × Fin L)) ∈ S :=
      Set.mem_ofPred_eq.mpr ⟨rfl, le_rfl⟩
    obtain ⟨d, _, hd1, hd2⟩ := q.exists_boundary_dart Sᶜ ha_not (not_not_intro hs_in)
    have hd2' : d.snd ∈ S := not_not.mp hd2
    have hda := deleteEdges_adj.mp d.adj
    cases hf : d.fst with
    | none =>
      cases hs' : d.snd with
      | none => rw [hs'] at hd2'; exact Set.mem_ofPred_eq.mp hd2'
      | some q' =>
        rcases q' with ⟨j, t⟩
        rw [hf, hs'] at hda
        have ht0_val : t.val = 0 := hda.1
        rw [hs'] at hd2'
        obtain ⟨rfl, hst⟩ := Set.mem_ofPred_eq.mp hd2'
        have hs0 : s = ⟨0, lt_of_le_of_lt (Nat.zero_le _) s.isLt⟩ := Fin.ext (by simp; omega)
        have ht0 : t = ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ := Fin.ext (by simp; omega)
        have ha_none : a = none := by
          cases a with
          | none => rfl
          | some p => dsimp only [spiderDepth] at hdep; rw [hs0] at hdep; simp at hdep
        exact hda.2 (Set.mem_singleton_iff.mpr (by rw [ha_none, hs0, ht0]))
    | some p' =>
      rcases p' with ⟨j₁, t₁⟩
      cases hs' : d.snd with
      | none => rw [hs'] at hd2'; exact Set.mem_ofPred_eq.mp hd2'
      | some q' =>
        rcases q' with ⟨j₂, t₂⟩
        rw [hf, hs'] at hda
        obtain ⟨rfl, hstep⟩ := hda.1
        rw [hs'] at hd2'
        obtain ⟨rfl, hst⟩ := Set.mem_ofPred_eq.mp hd2'
        have hnot1 : ¬ s.val ≤ t₁.val :=
          fun h => hd1 (by rw [hf]; exact Set.mem_ofPred_eq.mpr ⟨rfl, h⟩)
        have ht2_eq : t₂ = s := Fin.ext (by omega)
        have ht1_val : t₁.val + 1 = s.val := by omega
        have ha_eq : a = some (j₁, t₁) := by
          cases a with
          | none =>
            dsimp only [spiderDepth] at hdep; omega
          | some p =>
            rcases p with ⟨ja, ta⟩
            obtain ⟨rfl, hstep_a⟩ := hadj_as
            simp only [spiderDepth] at hdep
            exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        exact hda.2 (Set.mem_singleton_iff.mpr (by rw [ha_eq, ht2_eq]))
  cases u with
  | none =>
    cases v with
    | none => exact hadj
    | some p =>
      rcases p with ⟨i, s⟩
      change s.val = 0 at hadj
      exact hcut i s none hadj (by simp [spiderDepth, hadj]) hr
  | some p =>
    rcases p with ⟨i, r⟩
    cases v with
    | none =>
      change r.val = 0 at hadj
      have hr' : ((spiderGraph m L).deleteEdges {s(none, some (i, r))}).Reachable
          none (some (i, r)) := by
        simpa only [Sym2.eq_swap] using hr.symm
      exact hcut i r none hadj (by simp [spiderDepth, hadj]) hr'
    | some q =>
      rcases q with ⟨j, s⟩
      obtain ⟨rfl, hstep⟩ := hadj
      rcases hstep with hlt | hgt
      · exact hcut i s (some (i, r)) ⟨rfl, Or.inl hlt⟩ (by simp [spiderDepth, hlt]) hr
      · have hr' : ((spiderGraph m L).deleteEdges {s(some (i, s), some (i, r))}).Reachable
            (some (i, s)) (some (i, r)) := by
          simpa only [Sym2.eq_swap] using hr.symm
        exact hcut i r (some (i, s)) ⟨rfl, Or.inl hgt⟩ (by simp [spiderDepth, hgt]) hr'

/-- Adding a non-edge `(x, y)` to `spiderGraph m L` strictly increases the cost of the shallower
endpoint `y` whenever `α > 2 L²`. -/
private theorem spider_addEdge_playerCost_lt {m L : ℕ} {α : ℝ} (hα : 2 * (L : ℝ) ^ 2 < α)
    {x y : Option (Fin m × Fin L)} (hne : x ≠ y) (hnadj : ¬ (spiderGraph m L).Adj x y)
    (hdep : spiderDepth y ≤ spiderDepth x) :
    playerCost α (spiderGraph m L) y < playerCost α (addEdge (spiderGraph m L) x y) y := by
  cases hx : x with
  | none =>
    subst hx
    cases y with
    | none => exact absurd rfl hne
    | some p => simp only [spiderDepth] at hdep; omega
  | some p =>
    rcases p with ⟨i, r⟩
    subst hx
    let G := spiderGraph m L
    let G' := addEdge G (some (i, r)) y
    have hc : G.Connected := connected_spiderGraph m L
    have hc' : G'.Connected := hc.mono (le_addEdge G _ _)
    -- Vertices outside leg `i` suffer zero distance reduction from `y` when adding `(x, y)`.
    have hno_save : ∀ z : Option (Fin m × Fin L), (∀ s : Fin L, z ≠ some (i, s)) →
        G.dist y z ≤ G'.dist y z := by
      intro z hz_out
      obtain ⟨q, hq_path, hq_len⟩ := hc'.exists_path_of_dist y z
      by_cases hmem : s(some (i, r), y) ∈ q.edges
      · -- Since `q` is a simple path starting at `y`, its unique traversal of `s(x, y)` must be
        -- its very first edge, leaving a tail walk from `x` to `z` inside `G`.
        cases q with
        | nil => simp at hmem
        | @cons _ w _ hadj_yw q_tail =>
          have hnot_tail : s(some (i, r), y) ∉ q_tail.edges := fun hm =>
            ((Walk.cons_isPath_iff hadj_yw q_tail).mp hq_path).2
              (q_tail.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hm))
          simp only [Walk.edges_cons, List.mem_cons] at hmem
          have hwx : w = some (i, r) := by
            rcases Sym2.eq_iff.mp (hmem.resolve_right hnot_tail) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hne
            · exact h1.symm
          subst hwx
          have hqG : ∀ e ∈ q_tail.edges, e ∈ G.edgeSet := by
            intro e he
            have hmem' := q_tail.edges_subset_edgeSet he
            induction e using Sym2.ind with
            | h a b =>
              rcases addEdge_adj.mp ((mem_edgeSet _).mp hmem') with hG | ⟨_, hsym⟩
              · exact hG
              · exact absurd (hsym ▸ he) hnot_tail
          have htail_ge : G.dist (some (i, r)) z ≤ q_tail.length := by
            simpa only [Walk.length_transfer] using G.dist_le (q_tail.transfer G hqG)
          have hG_xz : G.dist (some (i, r)) z = spiderDepth (some (i, r)) + spiderDepth z := by
            rw [dist_spiderGraph]
            cases z with
            | none => simp [spiderFormula, spiderDepth]
            | some w' =>
              rcases w' with ⟨j, s⟩
              have hji : i ≠ j := fun h => hz_out s (by rw [h])
              simp [spiderFormula, spiderDepth, hji]
          have hG_yz : G.dist y z ≤ spiderDepth y + spiderDepth z := by
            have htri := hc.dist_triangle (u := y) (v := none) (w := z)
            have h1 : G.dist y none = spiderDepth y := by
              rw [dist_spiderGraph]; cases y <;> simp [spiderFormula, spiderDepth]
            have h2 : G.dist none z = spiderDepth z := by
              rw [dist_spiderGraph]; cases z <;> simp [spiderFormula, spiderDepth]
            omega
          simp only [Walk.length_cons] at hq_len
          omega
      · have hqG : ∀ e ∈ q.edges, e ∈ G.edgeSet := by
          intro e he
          have hmem' := q.edges_subset_edgeSet he
          induction e using Sym2.ind with
          | h a b =>
            rcases addEdge_adj.mp ((mem_edgeSet _).mp hmem') with hG | ⟨_, hsym⟩
            · exact hG
            · exact absurd (hsym ▸ he) hmem
        have := G.dist_le (q.transfer G hqG)
        simp only [Walk.length_transfer] at this
        omega
    -- On leg `i` (at most `L` vertices), each distance is at most `2L`.
    let legI : Finset (Option (Fin m × Fin L)) :=
      (univ : Finset (Fin L)).image fun s => some (i, s)
    have hleg_card : legI.card ≤ L := card_image_le.trans (by simp)
    have hsum_diff : (∑ z : Option (Fin m × Fin L), (G.dist y z : ℝ)) -
        (∑ z : Option (Fin m × Fin L), (G'.dist y z : ℝ)) ≤ 2 * (L : ℝ) ^ 2 := by
      rw [← sum_sub_distrib]
      have hsub_le : ∑ z : Option (Fin m × Fin L), ((G.dist y z : ℝ) - (G'.dist y z : ℝ)) ≤
          ∑ z ∈ legI, ((G.dist y z : ℝ) - (G'.dist y z : ℝ)) := by
        rw [← sum_sdiff (subset_univ legI)]
        have hrest : ∑ z ∈ univ \ legI, ((G.dist y z : ℝ) - (G'.dist y z : ℝ)) ≤ 0 :=
          sum_nonpos fun z hz => by
            have hz_out : ∀ s : Fin L, z ≠ some (i, s) := fun s hs =>
              (mem_sdiff.mp hz).2 (mem_image.mpr ⟨s, mem_univ s, hs.symm⟩)
            have : (G.dist y z : ℝ) ≤ (G'.dist y z : ℝ) :=
              Nat.cast_le.mpr (hno_save z hz_out)
            linarith
        linarith
      have hleg_ub : ∑ z ∈ legI, ((G.dist y z : ℝ) - (G'.dist y z : ℝ)) ≤
          2 * (L : ℝ) ^ 2 := by
        calc ∑ z ∈ legI, ((G.dist y z : ℝ) - (G'.dist y z : ℝ))
            ≤ ∑ _z ∈ legI, (2 * (L : ℝ)) := sum_le_sum fun z hz => by
              obtain ⟨s, _, rfl⟩ := mem_image.mp hz
              have htri := hc.dist_triangle (u := y) (v := none) (w := some (i, s))
              have h1 : G.dist y none ≤ L := by
                rw [dist_spiderGraph]; cases y with
                | none => simp [spiderFormula]
                | some q => simp only [spiderFormula]; exact q.2.isLt
              have h2 : G.dist none (some (i, s)) ≤ L := by
                rw [dist_spiderGraph]; simp only [spiderFormula]; exact s.isLt
              have hcast : (G.dist y (some (i, s)) : ℝ) ≤ 2 * (L : ℝ) := by
                exact_mod_cast (show G.dist y (some (i, s)) ≤ 2 * L by omega)
              linarith [Nat.cast_nonneg (α := ℝ) (G'.dist y (some (i, s)))]
          _ = (legI.card : ℝ) * (2 * (L : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (L : ℝ) * (2 * (L : ℝ)) := by
              have : (legI.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hleg_card
              nlinarith [Nat.cast_nonneg (α := ℝ) L]
          _ = 2 * (L : ℝ) ^ 2 := by ring
      linarith
    have hdeg_y : (G'.neighborSet y).ncard = (G.neighborSet y).ncard + 1 := by
      rw [show G' = addEdge G y (some (i, r)) from addEdge_comm G _ _]
      exact ncard_neighborSet_addEdge hne.symm (fun h => hnadj h.symm)
    rw [playerCost_def, playerCost_def, hdeg_y, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Pairwise stability of `spiderGraph m L`** for all `α > 2 L²`: every edge is a bridge, and for
every non-edge `(x, y)` the shallower endpoint strictly loses by adding `s(x, y)`. -/
theorem isPairwiseStable_spiderGraph {m L : ℕ} {α : ℝ} (hα : 2 * (L : ℝ) ^ 2 < α) :
    IsPairwiseStable α (spiderGraph m L) := by
  have hα₀ : 0 ≤ α := le_of_lt (lt_of_le_of_lt (by positivity) hα)
  have hc := connected_spiderGraph m L
  refine ⟨fun u v hadj => ?_, fun u v huv hnadj hlt => ?_⟩
  · have htop : playerECost α ((spiderGraph m L).deleteEdges {s(u, v)}) u = ⊤ :=
      playerECost_eq_top_iff.mpr ⟨v, isBridge_iff.mp (spiderGraph_isBridge hadj)⟩
    rw [htop]; exact le_top
  · let G' := addEdge (spiderGraph m L) u v
    have hc' : G'.Connected := hc.mono (le_addEdge _ _ _)
    rcases le_total (spiderDepth v) (spiderDepth u) with hdep | hdep
    · have hstrict := spider_addEdge_playerCost_lt hα huv hnadj hdep
      rw [playerECost_eq_ofReal_of_connected hα₀ hc v,
        playerECost_eq_ofReal_of_connected hα₀ hc' v]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (by linarith [playerCost_nonneg hα₀ (spiderGraph m L) v])).mpr hstrict
    · have hstrict := spider_addEdge_playerCost_lt hα huv.symm (fun h => hnadj h.symm) hdep
      rw [addEdge_comm] at hstrict
      rw [playerECost_eq_ofReal_of_connected hα₀ hc' u,
        playerECost_eq_ofReal_of_connected hα₀ hc u] at hlt
      exact absurd hlt (ENNReal.ofReal_le_ofReal hstrict.le).not_gt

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
  have hL_gt_3C : 3 * C < (L : ℝ) := by
    have hK_gt : C < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have h3K : (3 * K + 1 : ℕ) ≤ L := le_max_right _ _
    have hcast : (3 * (K : ℝ) + 1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h3K
    linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_gt : 2 * (L : ℝ) ^ 2 < α := by dsimp only [α]; nlinarith
  have hcard : Fintype.card (Option (Fin m × Fin L)) = 9 * L ^ 4 + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, m]
    ring
  have hα_lt_sqrt : α < Real.sqrt (Fintype.card (Option (Fin m × Fin L))) := by
    rw [← Real.sqrt_sq hα_pos.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg α) ?_
    rw [hcard]; push_cast; dsimp only [α]; nlinarith
  -- Upper bound optimal (star) social cost: `≤ 216 L⁸`.
  have hopt_ub : socialCost α (starGraph (none : Option (Fin m × Fin L))) ≤ 216 * (L : ℝ) ^ 8 := by
    rw [socialCost_eq_networkCost, networkCost_starGraph, hcard, Nat.add_sub_cancel]
    push_cast
    dsimp only [α]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL6 : (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 8 :=
      pow_le_pow_right₀ hL1 (by norm_num : 6 ≤ 8)
    nlinarith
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
            rw [dist_spiderGraph]
            simp only [spiderFormula, (ne_of_mem_erase hj).symm, ↓reduceIte, Nat.cast_add]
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
  by_cases hC : 0 ≤ C
  · have hC_opt : C * socialCost α (starGraph (none : Option (Fin m × Fin L))) ≤
        C * (216 * (L : ℝ) ^ 8) := mul_le_mul_of_nonneg_left hopt_ub hC
    have hL8_pos : (0 : ℝ) < (L : ℝ) ^ 8 := by positivity
    have hgap : C * (216 * (L : ℝ) ^ 8) < 72 * (L : ℝ) ^ 9 := by
      have : (216 * C) * (L : ℝ) ^ 8 < (72 * (L : ℝ)) * (L : ℝ) ^ 8 :=
        mul_lt_mul_of_pos_right (by linarith) hL8_pos
      linarith
    linarith
  · push Not at hC
    have hopt_nn : 0 ≤ socialCost α (starGraph (none : Option (Fin m × Fin L))) := by
      rw [socialCost_eq_networkCost]; exact networkCost_nonneg (by linarith) _
    have hneg : C * socialCost α (starGraph (none : Option (Fin m × Fin L))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC.le hopt_nn
    have hpos : (0 : ℝ) < 72 * (L : ℝ) ^ 9 := by positivity
    linarith

end SpiderCounterexample

end Cslib.GameTheory.BilateralLocalConnection
