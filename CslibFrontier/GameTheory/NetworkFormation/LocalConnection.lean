/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local connection game

In the **local connection game** (the unilateral network creation game of Fabrikant, Luthra,
Maneva, Papadimitriou and Shenker [FabrikantLuthraManevaPapadimitriouShenker2003];
[TardosWexler2007], Section 19.2, pp. 489–494), the players are the vertices of a finite set `V`,
and a strategy `s u : LinkSet V u` of player `u` is a set of incident undirected edges (`neighbors`
with `u ∉ neighbors`) that `u` builds and pays `α ≥ 0` each to maintain. Together the strategies
form the undirected simple graph `formedGraph s : SimpleGraph V` in which `v` and `w` are adjacent
whenever `w ∈ s v` or `v ∈ s w`.

Player `u` minimizes the sum of her edge-construction cost and shortest-path distances to all
vertices in `formedGraph s`. Disconnected pairs incur infinite distance cost ([TardosWexler2007],
Section 19.2.1, p. 490): we value individual and social costs in `ℝ≥0∞` using `SimpleGraph.edist`
(`playerECost`, `socialECost`, `networkECost`) so that unreachable pairs contribute `⊤` rather than
Mathlib's `0` convention on `SimpleGraph.dist`, and connect connected profiles to real-valued costs
(`playerCost`, `socialCost`, `networkCost`). Every ordered pair `(u, v)` with `u ≠ v` contributes
`dist(u, v)` once to `u` and once to `v` ([TardosWexler2007], Section 19.2.1, p. 490), placing the
social-optimality transition between cliques and stars at `α = 2` and the unilateral stability
transition at `α = 1`.

In Theorem 19.5 ([TardosWexler2007], p. 492), writing `dist(u, v) ≥ 2k` bounds `k ≤ √α` from the
`k²` distance savings along the second half of a shortest `u`–`v` path; for odd diameter
`d = 2k + 1`, the exact savings `0 + 2 + ⋯ + 2k = k(k + 1) = (d² - 1)/4` yield the sharp bound
`d ≤ √(4α + 1) ≤ 2√α + 1` of [FabrikantLuthraManevaPapadimitriouShenker2003] (attained
with equality on `P₄` at `α = 2`, where `d = 3 > 2√2`).

## Main definitions

* `Cslib.GameTheory.LocalConnection.LinkSet`, `Cslib.GameTheory.LocalConnection.Profile`: a
  player's loopless incident link set and a pure strategy profile `∀ u : V, LinkSet V u`.
* `Cslib.GameTheory.LocalConnection.formedGraph`: the undirected `SimpleGraph V` formed by a
  strategy profile.
* `Cslib.GameTheory.LocalConnection.NoDoubleEdges`: no undirected edge is paid for by both
  endpoints.
* `Cslib.GameTheory.LocalConnection.playerECost`, `Cslib.GameTheory.LocalConnection.socialECost`,
  `Cslib.GameTheory.LocalConnection.networkECost`: `ℝ≥0∞`-valued individual, profile-social, and
  graph-social costs (infinite when disconnected).
* `Cslib.GameTheory.LocalConnection.playerCost`, `Cslib.GameTheory.LocalConnection.socialCost`,
  `Cslib.GameTheory.LocalConnection.networkCost`: real-valued costs on connected networks.
* `Cslib.GameTheory.LocalConnection.IsPureNash`, `Cslib.GameTheory.LocalConnection.IsStableNetwork`,
  `Cslib.GameTheory.LocalConnection.IsSocialOptimum`,
  `Cslib.GameTheory.LocalConnection.IsOptimalNetwork`: Nash stability and social optimality for
  strategy profiles and networks.
* `Cslib.GameTheory.LocalConnection.orientProfile`,
  `Cslib.GameTheory.LocalConnection.starCenterProfile`,
  `Cslib.GameTheory.LocalConnection.starLeafProfile`,
  `Cslib.GameTheory.LocalConnection.completeProfile`: single-sponsor edge orientations and
  canonical star/complete profiles.

## Main results

* `Cslib.GameTheory.LocalConnection.sum_edist_eq_top_iff`,
  `Cslib.GameTheory.LocalConnection.sum_edist_eq_ofReal`,
  `Cslib.GameTheory.LocalConnection.mul_natCast_add_sum_edist_eq_top_iff`,
  `Cslib.GameTheory.LocalConnection.mul_natCast_add_sum_edist_eq_ofReal`: graph-level extended
  distance-sum reachability and `ENNReal.ofReal` bridges shared by unilateral and bilateral models.
* `Cslib.GameTheory.LocalConnection.dist_sup_fromEdgeSet_singleton`,
  `Cslib.GameTheory.LocalConnection.sum_dist_deleteEdges_top_eq`,
  `Cslib.GameTheory.LocalConnection.sum_dist_sub_ge_of_shortcut`,
  `Cslib.GameTheory.LocalConnection.card_mul_le_of_dist_savings`,
  `Cslib.GameTheory.LocalConnection.ncard_isBridge_le_card_sub_one`,
  `Cslib.GameTheory.LocalConnection.mul_ncard_edgeSet_le_of_deleteEdges_le`,
  `Cslib.GameTheory.LocalConnection.networkCost_le_three_mul_diam_mul_of_deleteEdges_le`,
  `Cslib.GameTheory.LocalConnection.networkECost_le_three_mul_diam_mul`,
  `Cslib.GameTheory.LocalConnection.networkECost_le_three_mul_diam_mul_of_deleteEdges_le`,
  `Cslib.GameTheory.LocalConnection.diam_le_sqrt_four_mul_add_one_of_addEdge_le`,
  `Cslib.GameTheory.LocalConnection.networkECost_le_six_mul_sqrt_add_three_mul`,
  `Cslib.GameTheory.LocalConnection.diam_le_four_mul_div_sqrt_card_add_nine_of_addEdge_le`:
  general undirected graph-level single-edge addition/deletion distance, diameter, and
  Price-of-Anarchy theorems instantiated by both unilateral pure Nash equilibria and bilateral
  pairwise stable networks.
* `Cslib.GameTheory.LocalConnection.IsPureNash.connected`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.noDoubleEdges`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.socialECost_eq_networkECost`: every pure Nash
  equilibrium on a nonempty vertex set forms a connected graph, has no double-bought edges when
  `α > 0`, and has profile social cost equal to `networkECost` when `α ≥ 0`.
* `Cslib.GameTheory.LocalConnection.isOptimalNetwork_starGraph`,
  `Cslib.GameTheory.LocalConnection.isOptimalNetwork_top`,
  `Cslib.GameTheory.LocalConnection.NoDoubleEdges.isSocialOptimum_of_formedGraph_eq_starGraph`,
  `Cslib.GameTheory.LocalConnection.NoDoubleEdges.isSocialOptimum_of_formedGraph_eq_top`
  ([TardosWexler2007], Lemma 19.1): stars are socially optimal for `α ≥ 2`, and the complete graph
  is socially optimal for `0 ≤ α ≤ 2`.
* `Cslib.GameTheory.LocalConnection.NoDoubleEdges.isPureNash_of_formedGraph_eq_starGraph`,
  `Cslib.GameTheory.LocalConnection.isStableNetwork_starGraph`,
  `Cslib.GameTheory.LocalConnection.NoDoubleEdges.isPureNash_of_formedGraph_eq_top`,
  `Cslib.GameTheory.LocalConnection.isStableNetwork_top`,
  `Cslib.GameTheory.LocalConnection.isStableNetwork_top_iff`
  ([TardosWexler2007], Lemma 19.2): stars are pure Nash equilibria for `α ≥ 1`, and the complete
  graph is a pure Nash equilibrium for `0 ≤ α ≤ 1` (and iff `α ≤ 1` when `|V| ≥ 3`).
* `Cslib.GameTheory.LocalConnection.exists_isPureNash_isSocialOptimum_of_le_one`,
  `Cslib.GameTheory.LocalConnection.exists_isPureNash_isSocialOptimum_of_two_le`,
  `Cslib.GameTheory.LocalConnection.exists_isPureNash_socialECost_le_four_thirds`,
  `Cslib.GameTheory.LocalConnection.socialCost_starCenterProfile_lt_four_thirds_mul`,
  `Cslib.GameTheory.LocalConnection.networkCost_one_starGraph_div_top`
  ([TardosWexler2007], Theorem 19.3): the price of stability is `1` for `0 ≤ α ≤ 1` and `α ≥ 2`,
  and at most `4/3` (strictly `< 4/3` for `|V| ≥ 2`) for `1 ≤ α ≤ 2`, with star-to-clique ratio
  `(4n² - 6n + 2)/(3n² - 3n) = 4/3 - 2/(3n)` at `α = 1`.
* `Cslib.GameTheory.LocalConnection.IsPureNash.socialECost_le_three_mul_diam_mul`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.socialCost_le_three_mul_diam_mul`
  ([TardosWexler2007], Lemma 19.4): a pure Nash equilibrium of diameter `d` has social cost at
  most `3d` times optimal.
* `Cslib.GameTheory.LocalConnection.IsPureNash.diam_le_sqrt_four_mul_add_one`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.diam_le_two_mul_sqrt_add_one`,
  `Cslib.GameTheory.LocalConnection.IsPureNash.socialECost_le_six_mul_sqrt_add_three_mul`
  ([FabrikantLuthraManevaPapadimitriouShenker2003]; [TardosWexler2007], Theorem 19.5):
  any pure Nash equilibrium has diameter at most `√(4α + 1) ≤ 2√α + 1` and social cost at most
  `6√α + 3` times optimal (`O(√α)`).
* `Cslib.GameTheory.LocalConnection.IsPureNash.diam_le_four_mul_div_sqrt_card_add_nine`,
  `IsPureNash.socialECost_le_twelve_mul_div_sqrt_card_add_twenty_seven_mul`
  ([AlbersEiltsEvenDarMansourRoditty2006]; [TardosWexler2007], Theorem 19.6): any pure Nash
  equilibrium on `n` players has diameter at most `4α / √n + 9` and social cost at most
  `(12α / √n + 27)` times optimal (`O(1 + α / √n)`).

## References

* [AlbersEiltsEvenDarMansourRoditty2006]
* [FabrikantLuthraManevaPapadimitriouShenker2003]
* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory.LocalConnection

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Link strategies, profiles, and formed graphs -/

/-- A pure strategy for player `u` in the local connection game on vertex set `V`: a finite set
`neighbors` of other vertices to which `u` builds undirected incident links, excluding self-loops
([TardosWexler2007], Section 19.2.1, p. 490). -/
@[ext]
structure LinkSet (V : Type*) (u : V) where
  /-- The target vertices of the undirected edges paid for by player `u`. -/
  neighbors : Finset V
  /-- Players cannot build self-loops. -/
  notMem_self : u ∉ neighbors
  deriving DecidableEq

namespace LinkSet

variable {V : Type*} {u v : V}

instance : Membership V (LinkSet V u) :=
  ⟨fun a w => w ∈ a.neighbors⟩

@[simp]
theorem mem_iff {a : LinkSet V u} {w : V} : w ∈ a ↔ w ∈ a.neighbors :=
  Iff.rfl

instance [DecidableEq V] (a : LinkSet V u) : DecidablePred (· ∈ a) :=
  fun w => inferInstanceAs (Decidable (w ∈ a.neighbors))

theorem ne_of_mem {a : LinkSet V u} (h : v ∈ a) : v ≠ u :=
  fun hvu => a.notMem_self (hvu ▸ h)

instance : EmptyCollection (LinkSet V u) :=
  ⟨⟨∅, notMem_empty u⟩⟩

@[simp]
theorem neighbors_empty : (∅ : LinkSet V u).neighbors = ∅ :=
  rfl

theorem notMem_empty (w : V) : w ∉ (∅ : LinkSet V u) :=
  Finset.notMem_empty w

/-- Build a `LinkSet V u` from an arbitrary `s : Finset V` by erasing `u`. -/
def ofFinset [DecidableEq V] (u : V) (s : Finset V) : LinkSet V u where
  neighbors := s.erase u
  notMem_self := notMem_erase u s

@[simp]
theorem neighbors_ofFinset [DecidableEq V] (u : V) (s : Finset V) :
    (ofFinset u s).neighbors = s.erase u := by
  unfold ofFinset; rfl

theorem mem_ofFinset [DecidableEq V] {s : Finset V} {w : V} :
    w ∈ ofFinset u s ↔ w ≠ u ∧ w ∈ s := by
  rw [mem_iff, neighbors_ofFinset, mem_erase]

/-- The strategy in which player `u` builds links to every other vertex in `V`. -/
def univ [Fintype V] [DecidableEq V] (u : V) : LinkSet V u :=
  ofFinset u Finset.univ

@[simp]
theorem neighbors_univ [Fintype V] [DecidableEq V] (u : V) :
    (univ u).neighbors = Finset.univ.erase u := by
  unfold univ; exact neighbors_ofFinset u Finset.univ

theorem mem_univ [Fintype V] [DecidableEq V] {w : V} :
    w ∈ univ u ↔ w ≠ u := by
  simp only [mem_iff, neighbors_univ, mem_erase, Finset.mem_univ, and_true]

/-- Remove vertex `w` from player `u`'s link set. -/
def erase [DecidableEq V] (a : LinkSet V u) (w : V) : LinkSet V u where
  neighbors := a.neighbors.erase w
  notMem_self := fun h => a.notMem_self (mem_of_mem_erase h)

@[simp]
theorem neighbors_erase [DecidableEq V] (a : LinkSet V u) (w : V) :
    (a.erase w).neighbors = a.neighbors.erase w := by
  unfold erase; rfl

theorem mem_erase_iff [DecidableEq V] {a : LinkSet V u} {w x : V} :
    x ∈ a.erase w ↔ x ≠ w ∧ x ∈ a := by
  rw [mem_iff, neighbors_erase, Finset.mem_erase, mem_iff]

instance [Fintype V] [DecidableEq V] (u : V) : Fintype (LinkSet V u) :=
  Fintype.ofEquiv { s : Finset V // u ∉ s }
    { toFun := fun s => ⟨s.val, s.property⟩
      invFun := fun a => ⟨a.neighbors, a.notMem_self⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

end LinkSet

/-- A pure strategy profile assigning a `LinkSet V u` to each player `u : V`. -/
abbrev Profile (V : Type*) := ∀ u : V, LinkSet V u

/-- The undirected simple graph formed by strategy profile `s`: an edge connects `v` and `w`
whenever `v` builds a link to `w` or `w` builds a link to `v` ([TardosWexler2007], Section 19.2.1,
p. 490). -/
def formedGraph {V : Type*} (s : Profile V) : SimpleGraph V where
  Adj v w := w ∈ s v ∨ v ∈ s w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (s v).notMem_self (s v).notMem_self⟩

@[simp]
theorem formedGraph_adj {V : Type*} {s : Profile V} {v w : V} :
    (formedGraph s).Adj v w ↔ w ∈ s v ∨ v ∈ s w := by
  unfold formedGraph; rfl

instance {V : Type*} [DecidableEq V] (s : Profile V) : DecidableRel (formedGraph s).Adj :=
  fun v w => decidable_of_iff' (w ∈ s v ∨ v ∈ s w) formedGraph_adj

@[simp]
theorem formedGraph_empty {V : Type*} : formedGraph (fun _ : V => (∅ : LinkSet V _)) = ⊥ := by
  ext v w
  simp only [formedGraph_adj, LinkSet.notMem_empty, or_self, bot_adj]

/-- A profile has **no double-bought edges** if no pair of players both pay for the undirected edge
between them. -/
@[expose] def NoDoubleEdges {V : Type*} (s : Profile V) : Prop :=
  ∀ ⦃u v : V⦄, v ∈ s u → u ∉ s v

/-! ### Individual, profile-social, and network-social costs -/

theorem ncard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private theorem two_mul_choose_two (n : ℕ) : 2 * (n.choose 2 : ℝ) = (n : ℝ) * (n - 1 : ℕ) := by
  exact_mod_cast (by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)

section Costs

variable {V : Type*} [Fintype V]

/-- Player `u`'s extended cost under edge price `α` and strategy profile `s` in `ℝ≥0∞`:
`ENNReal.ofReal α * #(s u).neighbors + ∑ v, (formedGraph s).edist u v`. Unreachable pairs have
`edist = ⊤`, giving disconnected players cost `⊤` ([TardosWexler2007], Section 19.2.1, p. 490). -/
noncomputable def playerECost (α : ℝ) (s : Profile V) (u : V) : ℝ≥0∞ :=
  ENNReal.ofReal α * ((s u).neighbors.card : ℝ≥0∞) +
    ∑ v : V, ((formedGraph s).edist u v : ℝ≥0∞)

/-- The extended social cost `∑ u, playerECost α s u` of strategy profile `s`. -/
noncomputable def socialECost (α : ℝ) (s : Profile V) : ℝ≥0∞ :=
  ∑ u : V, playerECost α s u

/-- The extended social cost `SC(G) = α |E| + ∑_{u, v} edist_G(u, v)` of a network `G`
([TardosWexler2007], Section 19.2.1, p. 490). -/
noncomputable def networkECost (α : ℝ) (G : SimpleGraph V) : ℝ≥0∞ :=
  ENNReal.ofReal α * (G.edgeSet.ncard : ℝ≥0∞) + ∑ u : V, ∑ v : V, (G.edist u v : ℝ≥0∞)

/-- Player `u`'s real-valued cost `α * #(s u).neighbors + ∑ v, (formedGraph s).dist u v`, which
agrees with `playerECost` when `formedGraph s` is connected and `0 ≤ α`. -/
noncomputable def playerCost (α : ℝ) (s : Profile V) (u : V) : ℝ :=
  α * ((s u).neighbors.card : ℝ) + ∑ v : V, ((formedGraph s).dist u v : ℝ)

/-- Real-valued social cost `∑ u, playerCost α s u` of a profile `s`. -/
noncomputable def socialCost (α : ℝ) (s : Profile V) : ℝ :=
  ∑ u : V, playerCost α s u

/-- Real-valued social cost `α * |E| + ∑_{u, v} dist_G(u, v)` of a network `G`. -/
noncomputable def networkCost (α : ℝ) (G : SimpleGraph V) : ℝ :=
  α * (G.edgeSet.ncard : ℝ) + ∑ u : V, ∑ v : V, (G.dist u v : ℝ)

@[simp]
theorem playerECost_def (α : ℝ) (s : Profile V) (u : V) :
    playerECost α s u =
      ENNReal.ofReal α * ((s u).neighbors.card : ℝ≥0∞) +
        ∑ v : V, ((formedGraph s).edist u v : ℝ≥0∞) := by
  unfold playerECost; rfl

@[simp]
theorem socialECost_def (α : ℝ) (s : Profile V) :
    socialECost α s = ∑ u : V, playerECost α s u := by
  unfold socialECost; rfl

@[simp]
theorem networkECost_def (α : ℝ) (G : SimpleGraph V) :
    networkECost α G =
      ENNReal.ofReal α * (G.edgeSet.ncard : ℝ≥0∞) + ∑ u : V, ∑ v : V, (G.edist u v : ℝ≥0∞) := by
  unfold networkECost; rfl

@[simp]
theorem playerCost_def (α : ℝ) (s : Profile V) (u : V) :
    playerCost α s u =
      α * ((s u).neighbors.card : ℝ) + ∑ v : V, ((formedGraph s).dist u v : ℝ) := by
  unfold playerCost; rfl

@[simp]
theorem socialCost_def (α : ℝ) (s : Profile V) :
    socialCost α s = ∑ u : V, playerCost α s u := by
  unfold socialCost; rfl

@[simp]
theorem networkCost_def (α : ℝ) (G : SimpleGraph V) :
    networkCost α G = α * (G.edgeSet.ncard : ℝ) + ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
  unfold networkCost; rfl

/-- The sum of extended distances from `u` equals `⊤` if and only if some vertex is unreachable
from `u`. -/
theorem sum_edist_eq_top_iff {G : SimpleGraph V} {u : V} :
    (∑ v : V, (G.edist u v : ℝ≥0∞)) = ⊤ ↔ ∃ v : V, ¬ G.Reachable u v := by
  simp only [ENNReal.sum_eq_top, mem_univ, true_and, ENat.toENNReal_eq_top]
  exact ⟨fun ⟨v, hv⟩ => ⟨v, fun hr => edist_ne_top_iff_reachable.mpr hr hv⟩,
    fun ⟨v, hv⟩ => ⟨v, edist_eq_top_of_not_reachable hv⟩⟩

/-- Adding a finite edge-cost term `ENNReal.ofReal α * k` to `u`'s extended distance sum equals `⊤`
if and only if some vertex is unreachable from `u`. -/
theorem mul_natCast_add_sum_edist_eq_top_iff (α : ℝ) (k : ℕ) {G : SimpleGraph V} {u : V} :
    ENNReal.ofReal α * (k : ℝ≥0∞) + ∑ v : V, (G.edist u v : ℝ≥0∞) = ⊤ ↔
      ∃ v : V, ¬ G.Reachable u v := by
  have hfin : ENNReal.ofReal α * (k : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  rw [ENNReal.add_eq_top, or_iff_right hfin, sum_edist_eq_top_iff]

/-- Player `u` has infinite extended cost if and only if some vertex is unreachable from `u`. -/
theorem playerECost_eq_top_iff {α : ℝ} {s : Profile V} {u : V} :
    playerECost α s u = ⊤ ↔ ∃ v : V, ¬ (formedGraph s).Reachable u v :=
  mul_natCast_add_sum_edist_eq_top_iff α _

theorem playerECost_ne_top_iff {α : ℝ} {s : Profile V} {u : V} :
    playerECost α s u ≠ ⊤ ↔ ∀ v : V, (formedGraph s).Reachable u v := by
  rw [ne_eq, playerECost_eq_top_iff, not_exists_not]

/-- On a nonempty vertex set, `socialECost α s = ⊤` if and only if `formedGraph s` is
disconnected. -/
theorem socialECost_eq_top_iff [Nonempty V] {α : ℝ} {s : Profile V} :
    socialECost α s = ⊤ ↔ ¬ (formedGraph s).Connected := by
  rw [socialECost_def, ENNReal.sum_eq_top, SimpleGraph.connected_iff]
  simp only [mem_univ, true_and, playerECost_eq_top_iff, ‹Nonempty V›, and_true, Preconnected,
    not_forall]

theorem networkECost_eq_top_iff [Nonempty V] {α : ℝ} {G : SimpleGraph V} :
    networkECost α G = ⊤ ↔ ¬ G.Connected := by
  have hfin : ENNReal.ofReal α * (G.edgeSet.ncard : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  rw [networkECost_def, ENNReal.add_eq_top, or_iff_right hfin, ENNReal.sum_eq_top,
    SimpleGraph.connected_iff]
  simp only [mem_univ, true_and, sum_edist_eq_top_iff, ‹Nonempty V›, and_true, Preconnected,
    not_forall]

theorem playerCost_nonneg {α : ℝ} (hα : 0 ≤ α) (s : Profile V) (u : V) :
    0 ≤ playerCost α s u := by
  rw [playerCost_def]; positivity

theorem socialCost_nonneg {α : ℝ} (hα : 0 ≤ α) (s : Profile V) :
    0 ≤ socialCost α s :=
  sum_nonneg fun u _ => playerCost_nonneg hα s u

theorem networkCost_nonneg {α : ℝ} (hα : 0 ≤ α) (G : SimpleGraph V) :
    0 ≤ networkCost α G := by
  rw [networkCost_def]; positivity

/-- When every vertex is reachable from `u`, the `ℝ≥0∞` sum of extended distances from `u` equals
`ENNReal.ofReal` of the real sum of graph distances. -/
theorem sum_edist_eq_ofReal {G : SimpleGraph V} {u : V} (hr : ∀ v, G.Reachable u v) :
    (∑ v : V, (G.edist u v : ℝ≥0∞)) = ENNReal.ofReal (∑ v : V, (G.dist u v : ℝ)) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
  exact sum_congr rfl fun v _ => by
    rw [← (hr v).coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

/-- When `0 ≤ α` and every vertex is reachable from `u`, `ENNReal.ofReal α * k + ∑ v, edist u v`
equals `ENNReal.ofReal (α * k + ∑ v, dist u v)`. -/
theorem mul_natCast_add_sum_edist_eq_ofReal {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {G : SimpleGraph V}
    {u : V} (hr : ∀ v, G.Reachable u v) :
    ENNReal.ofReal α * (k : ℝ≥0∞) + ∑ v : V, (G.edist u v : ℝ≥0∞) =
      ENNReal.ofReal (α * (k : ℝ) + ∑ v : V, (G.dist u v : ℝ)) := by
  rw [ENNReal.ofReal_add (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _),
    ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast, sum_edist_eq_ofReal hr]

/-- When every vertex is reachable from `u` and `0 ≤ α`, `playerECost` equals `ENNReal.ofReal` of
`playerCost`. -/
theorem playerECost_eq_ofReal_of_forall_reachable {α : ℝ} (hα : 0 ≤ α) {s : Profile V} {u : V}
    (hr : ∀ v, (formedGraph s).Reachable u v) :
    playerECost α s u = ENNReal.ofReal (playerCost α s u) :=
  mul_natCast_add_sum_edist_eq_ofReal hα _ hr

theorem playerECost_eq_ofReal_of_connected {α : ℝ} (hα : 0 ≤ α) {s : Profile V}
    (hc : (formedGraph s).Connected) (u : V) :
    playerECost α s u = ENNReal.ofReal (playerCost α s u) :=
  playerECost_eq_ofReal_of_forall_reachable hα (hc u)

/-- When `u` reaches every vertex in the original profile, comparing extended costs reduces
to comparing real costs whenever `u` still reaches every vertex in the alternative profile. -/
theorem playerECost_le_iff_of_forall_reachable {α : ℝ} (hα : 0 ≤ α) {s t : Profile V} {u : V}
    (hs : ∀ v, (formedGraph s).Reachable u v) :
    playerECost α s u ≤ playerECost α t u ↔
      ((∀ v, (formedGraph t).Reachable u v) → playerCost α s u ≤ playerCost α t u) := by
  by_cases ht : ∀ v, (formedGraph t).Reachable u v
  · rw [imp_iff_right ht, playerECost_eq_ofReal_of_forall_reachable hα hs,
      playerECost_eq_ofReal_of_forall_reachable hα ht,
      ENNReal.ofReal_le_ofReal_iff (playerCost_nonneg hα t u)]
  · rw [(playerECost_eq_top_iff (α := α)).mpr (not_forall.mp ht)]
    simp [ht]

theorem socialECost_eq_ofReal_of_connected {α : ℝ} (hα : 0 ≤ α) {s : Profile V}
    (hc : (formedGraph s).Connected) :
    socialECost α s = ENNReal.ofReal (socialCost α s) := by
  rw [socialECost_def, socialCost_def,
    ENNReal.ofReal_sum_of_nonneg fun u _ => playerCost_nonneg hα s u]
  exact sum_congr rfl fun u _ => playerECost_eq_ofReal_of_connected hα hc u

theorem networkECost_eq_ofReal_of_preconnected {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Preconnected) :
    networkECost α G = ENNReal.ofReal (networkCost α G) := by
  rw [networkECost_def, networkCost_def, ENNReal.ofReal_add (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _),
    ENNReal.ofReal_mul hα, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _]
  congr 1
  exact sum_congr rfl fun u _ => sum_edist_eq_ofReal (hc u)

theorem networkECost_eq_ofReal_of_connected {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V}
    (hc : G.Connected) :
    networkECost α G = ENNReal.ofReal (networkCost α G) :=
  networkECost_eq_ofReal_of_preconnected hα hc.preconnected

theorem socialECost_eq_add_sum_edist (α : ℝ) (s : Profile V) :
    socialECost α s =
      ENNReal.ofReal α * ((∑ u : V, (s u).neighbors.card : ℕ) : ℝ≥0∞) +
        ∑ u : V, ∑ v : V, ((formedGraph s).edist u v : ℝ≥0∞) := by
  simp only [socialECost_def, playerECost_def, sum_add_distrib, ← mul_sum, Nat.cast_sum]

theorem socialCost_eq_add_sum_dist (α : ℝ) (s : Profile V) :
    socialCost α s =
      α * ((∑ u : V, (s u).neighbors.card : ℕ) : ℝ) +
        ∑ u : V, ∑ v : V, ((formedGraph s).dist u v : ℝ) := by
  simp only [socialCost_def, playerCost_def, sum_add_distrib, ← mul_sum, Nat.cast_sum]

/-! ### Edge counting and single-sponsor orientations -/

/-- Every undirected edge of `formedGraph s` is sponsored by at least one endpoint, so
`(formedGraph s).edgeSet.ncard ≤ ∑ u, #(s u).neighbors`. -/
theorem ncard_edgeSet_formedGraph_le (s : Profile V) :
    (formedGraph s).edgeSet.ncard ≤ ∑ u : V, (s u).neighbors.card := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset, ← card_sigma univ (fun u => (s u).neighbors)]
  have hsub : (formedGraph s).edgeFinset ⊆
      (univ.sigma fun u => (s u).neighbors).image (fun p => s(p.1, p.2)) := by
    intro e he
    rcases e with ⟨u, v⟩
    rw [mem_edgeFinset, mem_edgeSet, formedGraph_adj] at he
    rw [mem_image]
    exact he.elim
      (fun hv => ⟨⟨u, v⟩, mem_sigma.mpr ⟨mem_univ u, hv⟩, rfl⟩)
      (fun hu => ⟨⟨v, u⟩, mem_sigma.mpr ⟨mem_univ v, hu⟩, Sym2.eq_swap⟩)
  exact (card_le_card hsub).trans card_image_le

/-- Under `NoDoubleEdges s`, each edge of `formedGraph s` has a unique sponsor, so
`∑ u, #(s u).neighbors = (formedGraph s).edgeSet.ncard`. -/
theorem NoDoubleEdges.sum_card_neighbors_eq {s : Profile V} (h : NoDoubleEdges s) :
    (∑ u : V, (s u).neighbors.card) = (formedGraph s).edgeSet.ncard := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset, ← card_sigma univ (fun u => (s u).neighbors)]
  refine Finset.card_bij (fun p _ => s(p.1, p.2))
    (fun p hp => mem_edgeFinset.mpr (formedGraph_adj.mpr (Or.inl (mem_sigma.mp hp).2)))
    (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq => ?_) (fun e he => ?_)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (h (mem_sigma.mp hp₁).2 (mem_sigma.mp hp₂).2)
  · rcases e with ⟨u, v⟩
    rw [mem_edgeFinset, mem_edgeSet, formedGraph_adj] at he
    exact he.elim
      (fun hv => ⟨⟨u, v⟩, mem_sigma.mpr ⟨mem_univ u, hv⟩, rfl⟩)
      (fun hu => ⟨⟨v, u⟩, mem_sigma.mpr ⟨mem_univ v, hu⟩, Sym2.eq_swap⟩)

/-- A formed graph costs no more than the underlying strategy profile when `0 ≤ α`. -/
-- Nonnegativity excludes negative edge costs, where `ENNReal.ofReal α = 0` collapses the bound.
@[nolint unusedArguments]
theorem networkECost_formedGraph_le (α : ℝ) (_hα : 0 ≤ α) (s : Profile V) :
    networkECost α (formedGraph s) ≤ socialECost α s := by
  rw [socialECost_eq_add_sum_edist, networkECost_def]
  gcongr
  exact ncard_edgeSet_formedGraph_le s

theorem NoDoubleEdges.socialECost_eq_networkECost {s : Profile V} (h : NoDoubleEdges s) (α : ℝ) :
    socialECost α s = networkECost α (formedGraph s) := by
  rw [socialECost_eq_add_sum_edist, networkECost_def, h.sum_card_neighbors_eq]

theorem NoDoubleEdges.socialCost_eq_networkCost {s : Profile V} (h : NoDoubleEdges s) (α : ℝ) :
    socialCost α s = networkCost α (formedGraph s) := by
  rw [socialCost_eq_add_sum_dist, networkCost_def, h.sum_card_neighbors_eq]

/-- Canonical single-sponsor profile forming an arbitrary simple graph `G : SimpleGraph V`,
assigning each undirected edge to its smaller endpoint under `Fintype.equivFin V`. -/
noncomputable def orientProfile [DecidableEq V] (G : SimpleGraph V) : Profile V :=
  letI := Classical.decRel G.Adj
  let e := Fintype.equivFin V
  fun u => LinkSet.ofFinset u (univ.filter fun v => G.Adj u v ∧ e u < e v)

@[simp]
theorem formedGraph_orientProfile [DecidableEq V] (G : SimpleGraph V) :
    formedGraph (orientProfile G) = G := by
  ext u v
  simp only [formedGraph_adj, orientProfile, LinkSet.mem_ofFinset, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨_, hadj, _⟩ | ⟨_, hadj, _⟩)
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hne : u ≠ v := hadj.ne
    rcases lt_trichotomy (Fintype.equivFin V u) (Fintype.equivFin V v) with hlt | heq | hgt
    · exact Or.inl ⟨hne.symm, hadj, hlt⟩
    · exact False.elim (hne ((Fintype.equivFin V).injective heq))
    · exact Or.inr ⟨hne, hadj.symm, hgt⟩

theorem noDoubleEdges_orientProfile [DecidableEq V] (G : SimpleGraph V) :
    NoDoubleEdges (orientProfile G) := by
  intro u v hv hu
  simp only [orientProfile, LinkSet.mem_ofFinset, mem_filter, mem_univ, true_and] at hv hu
  exact lt_asymm hv.2.2 hu.2.2

theorem socialECost_orientProfile [DecidableEq V] (α : ℝ) (G : SimpleGraph V) :
    socialECost α (orientProfile G) = networkECost α G := by
  rw [(noDoubleEdges_orientProfile G).socialECost_eq_networkECost, formedGraph_orientProfile]

theorem socialCost_orientProfile [DecidableEq V] (α : ℝ) (G : SimpleGraph V) :
    socialCost α (orientProfile G) = networkCost α G := by
  rw [(noDoubleEdges_orientProfile G).socialCost_eq_networkCost, formedGraph_orientProfile]

/-! ### Closed-form network costs and Lemma 19.1 (network level) -/

/-- A network `G` is **optimal** (or socially efficient) for edge cost `α` if it minimizes
`networkECost α` over all simple graphs on `V` ([TardosWexler2007], Section 19.2.2, p. 490). -/
@[expose] def IsOptimalNetwork (α : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ G' : SimpleGraph V, networkECost α G ≤ networkECost α G'

/-- A strategy profile `s` is **socially optimal** for edge cost `α` if it minimizes `socialECost α`
over all profiles. -/
@[expose] def IsSocialOptimum (α : ℝ) (s : Profile V) : Prop :=
  ∀ s' : Profile V, socialECost α s ≤ socialECost α s'

/-- A graph is edge-and-distance optimal iff its cost is at most that of every strategy profile,
when `0 ≤ α`. -/
theorem isOptimalNetwork_iff_forall_profile {α : ℝ} (hα : 0 ≤ α) {G : SimpleGraph V} :
    IsOptimalNetwork α G ↔ ∀ s' : Profile V, networkECost α G ≤ socialECost α s' := by
  classical
  refine ⟨fun h s' => (h (formedGraph s')).trans (networkECost_formedGraph_le α hα s'),
    fun h G' => ?_⟩
  simpa only [socialECost_orientProfile] using h (orientProfile G')

/-- A profile without double edges is a social optimum iff its formed graph is an optimal network,
when `0 ≤ α`. -/
theorem NoDoubleEdges.isSocialOptimum_iff_isOptimalNetwork {α : ℝ} (hα : 0 ≤ α)
    {s : Profile V} (hnd : NoDoubleEdges s) :
    IsSocialOptimum α s ↔ IsOptimalNetwork α (formedGraph s) := by
  rw [IsSocialOptimum, isOptimalNetwork_iff_forall_profile hα]
  simp only [hnd.socialECost_eq_networkECost]

private theorem sum_dist_starGraph_center (r : V) :
    (∑ v : V, (starGraph r).dist r v) = Fintype.card V - 1 := by
  classical
  rw [← sum_erase_add _ _ (mem_univ r), SimpleGraph.dist_self, add_zero]
  have h1 : ∀ v ∈ univ.erase r, (starGraph r).dist r v = 1 := fun v hv =>
    dist_eq_one_iff_adj.mpr (starGraph_adj_center_iff.mpr (mem_erase.mp hv).1.symm)
  simp only [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ r), card_univ, smul_eq_mul,
    mul_one]

private theorem sum_dist_starGraph_of_ne {r u : V} (hur : u ≠ r) :
    (∑ v : V, (starGraph r).dist u v) = 1 + 2 * (Fintype.card V - 2) := by
  classical
  have hrmem : r ∈ univ.erase u := mem_erase.mpr ⟨hur.symm, mem_univ r⟩
  rw [← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self, add_zero, ← sum_erase_add _ _ hrmem,
    dist_eq_one_iff_adj.mpr (starGraph_center_adj' hur.symm)]
  have h2 : ∀ v ∈ (univ.erase u).erase r, (starGraph r).dist u v = 2 := by
    intro v hv
    obtain ⟨hvr, hvu⟩ := mem_erase.mp hv
    exact le_antisymm (isUniversal_starGraph_self.dist_le_two u v)
      ((connected_starGraph r).one_lt_dist_of_ne_of_not_adj (mem_erase.mp hvu).1.symm
        (by simp [starGraph_adj, hur, hvr]))
  rw [sum_congr rfl h2, sum_const, card_erase_of_mem hrmem, card_erase_of_mem (mem_univ u),
    card_univ, smul_eq_mul]
  omega

private theorem sum_dist_top_vertex (u : V) :
    (∑ v : V, ((⊤ : SimpleGraph V).dist u v : ℝ)) = (Fintype.card V - 1 : ℕ) := by
  classical
  rw [← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self, Nat.cast_zero, add_zero]
  have h1 : ∀ v ∈ univ.erase u, ((⊤ : SimpleGraph V).dist u v : ℝ) = 1 := fun v hv => by
    rw [dist_top_of_ne (mem_erase.mp hv).1.symm, Nat.cast_one]
  simp only [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
    mul_one]

/-- Closed-form real social cost of `starGraph r` on `n = Fintype.card V` vertices:
`α(n - 1) + 2(n - 1)²`. -/
theorem networkCost_starGraph (α : ℝ) (r : V) :
    networkCost α (starGraph r) =
      α * (Fintype.card V - 1 : ℕ) + 2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
  classical
  have hedge : (starGraph r).edgeSet.ncard = Fintype.card V - 1 := by
    simpa only [Nat.card_eq_fintype_card] using
      Nat.eq_sub_of_add_eq (isTree_starGraph r).ncard_edgeSet_add_one
  have hsum : (∑ u : V, ∑ v : V, (starGraph r).dist u v) = 2 * (Fintype.card V - 1) ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ r), sum_dist_starGraph_center r,
      sum_congr rfl (fun u hu => sum_dist_starGraph_of_ne (mem_erase.mp hu).1),
      sum_const, card_erase_of_mem (mem_univ r), card_univ, smul_eq_mul]
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    rcases eq_or_lt_of_le hcard with h1 | h2
    · rw [← h1]; norm_num
    · zify [hcard, (by omega : 2 ≤ Fintype.card V)]
      ring
  rw [networkCost_def, hedge]
  have hcast : (∑ u : V, ∑ v : V, ((starGraph r).dist u v : ℝ)) =
      ((2 * (Fintype.card V - 1) ^ 2 : ℕ) : ℝ) := by
    rw [← hsum]
    push_cast
    rfl
  rw [hcast]
  push_cast
  ring

/-- Closed-form real social cost of the complete graph `⊤` on `n = Fintype.card V` vertices:
`α · n.choose 2 + n(n - 1)`. -/
theorem networkCost_top (α : ℝ) :
    networkCost α (⊤ : SimpleGraph V) =
      α * ((Fintype.card V).choose 2 : ℝ) +
        (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
  classical
  rw [networkCost_def, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two]
  simp only [sum_dist_top_vertex, sum_const, card_univ, nsmul_eq_mul]

/-- In any preconnected graph `G` on `n` vertices with `m` edges, non-adjacent distinct pairs have
distance at least `2`, giving `2n(n - 1) ≤ (∑_{u, v} dist_G(u, v)) + 2m`
([TardosWexler2007], Proof of Lemma 19.1, p. 490). -/
theorem two_mul_card_mul_le_sum_dist_add_two_mul_edges {G : SimpleGraph V} (hc : G.Preconnected) :
    2 * (Fintype.card V * (Fintype.card V - 1)) ≤
      (∑ u : V, ∑ v : V, G.dist u v) + 2 * G.edgeSet.ncard := by
  classical
  have hadj_sum : 2 * G.edgeSet.ncard =
      ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun u _ => by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  have hoff_sum : 2 * (Fintype.card V * (Fintype.card V - 1)) =
      ∑ u : V, ∑ v : V, if u ≠ v then 2 else 0 := by
    have inner : ∀ u : V, (∑ v : V, if u ≠ v then 2 else 0) = 2 * (Fintype.card V - 1) := by
      intro u
      rw [← sum_erase_add _ _ (mem_univ u)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      rw [sum_congr rfl fun v hv => ite_eq_left_iff.mpr fun h => (h (mem_erase.mp hv).1.symm).elim,
        sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul, mul_comm]
    simp only [inner, sum_const, card_univ, smul_eq_mul]; ring
  rw [hoff_sum, hadj_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj, dist_eq_one_iff_adj.mpr hadj]
    · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte, hadj, add_zero]
      exact (hc u v).one_lt_dist_of_ne_of_not_adj huv hadj

/-- Lower bound `(α - 2)m + 2n(n - 1) ≤ SC(G)` for every preconnected graph `G`
([TardosWexler2007], Proof of Lemma 19.1, p. 490). -/
theorem le_networkCost_of_preconnected {α : ℝ} {G : SimpleGraph V} (hc : G.Preconnected) :
    (α - 2) * (G.edgeSet.ncard : ℝ) +
      2 * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) ≤ networkCost α G := by
  rw [networkCost_def]
  cast_linarith only [two_mul_card_mul_le_sum_dist_add_two_mul_edges hc]

/-- **Optimal network for `α ≥ 2`** ([TardosWexler2007], Lemma 19.1, p. 490): for `α ≥ 2`, any star
`starGraph r` minimizes `networkECost α` over all networks. -/
theorem isOptimalNetwork_starGraph {α : ℝ} (hα : 2 ≤ α) (r : V) :
    IsOptimalNetwork α (starGraph r) := by
  have : Nonempty V := ⟨r⟩
  have hα₀ : 0 ≤ α := by linarith
  intro G'
  by_cases hc : G'.Connected
  · rw [networkECost_eq_ofReal_of_connected hα₀ (connected_starGraph r),
      networkECost_eq_ofReal_of_connected hα₀ hc,
      ENNReal.ofReal_le_ofReal_iff (networkCost_nonneg hα₀ G'), networkCost_starGraph]
    have hlow := le_networkCost_of_preconnected (α := α) hc.preconnected
    cast_nlinarith only [hα, hlow, hc.card_sub_one_le_ncard_edgeSet,
      Nat.sub_add_cancel (Fintype.card_pos (α := V))]
  · rw [networkECost_eq_top_iff.mpr hc]
    exact le_top

/-- **Optimal network for `0 ≤ α ≤ 2`** ([TardosWexler2007], Lemma 19.1, p. 490): for `0 ≤ α ≤ 2`,
the complete graph `⊤` minimizes `networkECost α` over all networks. -/
theorem isOptimalNetwork_top {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 2) :
    IsOptimalNetwork α (⊤ : SimpleGraph V) := by
  classical
  intro G'
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [networkECost_def, Set.eq_empty_of_isEmpty (⊤ : SimpleGraph V).edgeSet, Set.ncard_empty]
    simp
  · by_cases hc : G'.Connected
    · rw [networkECost_eq_ofReal_of_preconnected hα₀ preconnected_top,
        networkECost_eq_ofReal_of_connected hα₀ hc,
        ENNReal.ofReal_le_ofReal_iff (networkCost_nonneg hα₀ G'), networkCost_top]
      have hm_real : (G'.edgeSet.ncard : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
        rw [ncard_edgeSet_eq_card_edgeFinset]
        exact_mod_cast G'.card_edgeFinset_le_card_choose_two
      have hchoose := two_mul_choose_two (Fintype.card V)
      have hlow := le_networkCost_of_preconnected (α := α) hc.preconnected
      have hmul := mul_le_mul_of_nonneg_left hm_real (by linarith : 0 ≤ 2 - α)
      linarith
    · rw [networkECost_eq_top_iff.mpr hc]
      exact le_top

/-- **Social optimality of star profiles for `α ≥ 2`** ([TardosWexler2007], Lemma 19.1, p. 490). -/
theorem NoDoubleEdges.isSocialOptimum_of_formedGraph_eq_starGraph {α : ℝ} (hα : 2 ≤ α) (r : V)
    {s : Profile V} (hG : formedGraph s = starGraph r) (hnd : NoDoubleEdges s) :
    IsSocialOptimum α s := by
  rw [hnd.isSocialOptimum_iff_isOptimalNetwork (by linarith), hG]
  exact isOptimalNetwork_starGraph hα r

/-- **Social optimality of complete-graph profiles for `0 ≤ α ≤ 2`** ([TardosWexler2007],
Lemma 19.1, p. 490). -/
theorem NoDoubleEdges.isSocialOptimum_of_formedGraph_eq_top {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 2)
    {s : Profile V} (hG : formedGraph s = ⊤) (hnd : NoDoubleEdges s) :
    IsSocialOptimum α s := by
  rw [hnd.isSocialOptimum_iff_isOptimalNetwork hα₀, hG]
  exact isOptimalNetwork_top hα₀ hα

/-- Lower bound `α(n - 1) + n(n - 1) ≤ SC(G')` for every connected network `G'` when `0 ≤ α`
([TardosWexler2007], Proof of Lemma 19.4, p. 492). -/
theorem edge_add_dist_le_networkCost_of_connected {α : ℝ} (hα₀ : 0 ≤ α) {G' : SimpleGraph V}
    (hc : G'.Connected) :
    α * (Fintype.card V - 1 : ℕ) +
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) ≤ networkCost α G' := by
  classical
  have hdist : Fintype.card V * (Fintype.card V - 1) ≤ ∑ u : V, ∑ v : V, G'.dist u v := by
    have hu : ∀ u : V, Fintype.card V - 1 ≤ ∑ v : V, G'.dist u v := fun u => by
      rw [← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self, add_zero]
      calc Fintype.card V - 1
          = ∑ _v ∈ univ.erase u, 1 := by
            simp only [sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ univ.erase u, G'.dist u v :=
          sum_le_sum fun v hv => (hc u v).pos_dist_of_ne (mem_erase.mp hv).1.symm
    calc Fintype.card V * (Fintype.card V - 1)
        = ∑ _u : V, (Fintype.card V - 1) := by simp only [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ u : V, ∑ v : V, G'.dist u v := sum_le_sum fun u _ => hu u
  rw [networkCost_def]
  cast_nlinarith only [hα₀, hdist, hc.card_sub_one_le_ncard_edgeSet]

/-- Exact star-to-clique ratio `(4n² - 6n + 2) / (3n² - 3n)` at the threshold `α = 1`
([TardosWexler2007], Proof of Theorem 19.3, p. 491). -/
theorem networkCost_one_starGraph_div_top (hV : 2 ≤ Fintype.card V) (r : V) :
    networkCost 1 (starGraph r) / networkCost 1 (⊤ : SimpleGraph V) =
      (4 * (Fintype.card V : ℝ) ^ 2 - 6 * (Fintype.card V : ℝ) + 2) /
        (3 * (Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ)) := by
  have hchoose := two_mul_choose_two (Fintype.card V)
  have hn_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have htop : networkCost 1 (⊤ : SimpleGraph V) =
      3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
    rw [networkCost_top, ← hn_sub] at *; linarith
  have hden1 : 3 * (Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) ≠ 0 := by
    cast_nlinarith only [hV]
  rw [networkCost_starGraph, hn_sub, htop]
  field_simp [show (Fintype.card V : ℝ) ≠ 0 by cast_linarith only [hV],
    show (Fintype.card V : ℝ) - 1 ≠ 0 by cast_linarith only [hV], hden1]
  ring

end Costs

/-! ### Solution concepts, canonical profiles, and Nash equilibria -/

section PureNash

private theorem dist_getVert_of_shortest {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) {m : ℕ} (hm : m ≤ p.length) :
    G.dist u (p.getVert m) = m ∧ G.dist (p.getVert m) v = p.length - m := by
  have h1 : G.dist u (p.getVert m) ≤ m := by
    have h := dist_le (p.take m)
    rwa [Walk.take_length, Nat.min_eq_left hm] at h
  have h2 : G.dist (p.getVert m) v ≤ p.length - m := by
    have h := dist_le (p.drop m)
    rwa [Walk.drop_length] at h
  have htri : G.dist u v ≤ G.dist u (p.getVert m) + G.dist (p.getVert m) v := hc.dist_triangle
  omega

private theorem getVert_one_and_dist_deleteEdges_of_lt {V : Type*} {G : SimpleGraph V}
    {u w : V} (p : G.Walk u w) (hp : p.length = G.dist u w)
    {v : V} (huv : u ≠ v) (hlt : G.dist u w < (G.deleteEdges {s(u, v)}).dist u w) :
    p.getVert 1 = v ∧ (G.deleteEdges {s(u, v)}).dist v w ≤ G.dist u w - 1 := by
  have hdel_le : ∀ {a b : V} (q : G.Walk a b), s(u, v) ∉ q.edges →
      (G.deleteEdges {s(u, v)}).dist a b ≤ q.length := fun q hq => by
    simpa only [Walk.length_transfer] using dist_le (q.toDeleteEdge s(u, v) hq)
  have he_mem : s(u, v) ∈ p.edges := by
    by_contra hnot
    have := hdel_le p hnot
    omega
  have hpath := p.isPath_of_length_eq_dist hp
  cases p with
  | nil => simp only [Walk.edges_nil, List.not_mem_nil] at he_mem
  | @cons _ x _ hadj p_tail =>
    have hnot_tail : s(u, v) ∉ p_tail.edges := fun hmem =>
      ((Walk.cons_isPath_iff hadj p_tail).mp hpath).2 (p_tail.fst_mem_support_of_mem_edges hmem)
    simp only [Walk.edges_cons, List.mem_cons] at he_mem
    have hxv : x = v := by
      rcases Sym2.eq_iff.mp (he_mem.resolve_right hnot_tail) with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.symm
      · exact False.elim (huv h.symm)
    subst hxv
    have := hdel_le p_tail hnot_tail
    simp only [Walk.length_cons] at hp
    exact ⟨by simp only [Walk.getVert_cons_succ, Walk.getVert_zero], by omega⟩

private theorem sum_range_shortcut_savings (k d : ℕ) (hkd : 2 * k ≤ d) :
    (∑ j ∈ range k, (d - 1 - 2 * j)) = k * (d - k) := by
  by_cases hk : k = 0
  · simp [hk]
  rw [sum_tsub_distrib _ (fun j hj => by have := mem_range.mp hj; omega),
    sum_const, card_range, smul_eq_mul, ← mul_sum, mul_comm 2, sum_range_id_mul_two,
    ← Nat.mul_sub]
  congr 1
  omega

/-- In any finite connected graph `G`, summing all pairwise distances yields at most
`G.diam * n * (n - 1)`. -/
theorem sum_sum_dist_le_diam_mul {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) ≤
      (G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
  classical
  have : Nonempty V := hc.nonempty
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
  have hu : ∀ u : V, (∑ v : V, G.dist u v) ≤ G.diam * (Fintype.card V - 1) := fun u => by
    rw [← sum_erase_add _ _ (mem_univ u), SimpleGraph.dist_self, add_zero]
    calc (∑ v ∈ univ.erase u, G.dist u v)
        ≤ ∑ _v ∈ univ.erase u, G.diam := sum_le_sum fun v _ => dist_le_diam hediam
      _ = G.diam * (Fintype.card V - 1) := by
        simp only [sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul,
          mul_comm G.diam]
  have htot : (∑ u : V, ∑ v : V, G.dist u v) ≤
      Fintype.card V * (G.diam * (Fintype.card V - 1)) :=
    (sum_le_sum fun u _ => hu u).trans (by simp only [sum_const, card_univ, smul_eq_mul, le_refl])
  have : (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) ≤
      (Fintype.card V : ℝ) * ((G.diam : ℝ) * (Fintype.card V - 1 : ℕ)) := by exact_mod_cast htot
  linarith

/-- Deleting a non-bridge edge `s(u, v)` from a finite connected graph `G` increases `u`'s total
distance sum by at most `2 * G.diam * #W`, where `W` is the set of vertices whose distance from `u`
strictly increases ([TardosWexler2007], Proof of Lemma 19.4, p. 492). -/
theorem sum_dist_deleteEdges_le_add_two_mul_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc : G.Connected) {u v : V} (hadj : G.Adj u v) (hnot_br : ¬ G.IsBridge s(u, v)) :
    (∑ w : V, (G.deleteEdges {s(u, v)}).dist u w) ≤
      (∑ w : V, G.dist u w) +
        2 * G.diam * (open scoped Classical in
          #(univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w)) := by
  classical
  have huv : u ≠ v := hadj.ne
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
  let d := G.diam
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top hediam)
  let Gv := G.deleteEdges {s(u, v)}
  let Wv : Finset V := univ.filter fun w => G.dist u w < Gv.dist u w
  have hGv_conn : Gv.Connected := hc.preconnected.connected_deleteEdges_of_not_isBridge hnot_br
  have hu_not_W : u ∉ Wv := by simp [Wv]
  have hv_in_W : v ∈ Wv := mem_filter.mpr ⟨mem_univ v, by
    rw [dist_eq_one_iff_adj.mpr hadj]
    exact (hGv_conn u v).one_lt_dist_of_ne_of_not_adj huv (by simp [Gv, deleteEdges_adj])⟩
  obtain ⟨q_uv⟩ := hGv_conn u v
  obtain ⟨⟨⟨u', v'⟩, hadj_uv'⟩, -, hu'_not, hv'_in⟩ :=
    q_uv.exists_boundary_dart (↑Wv : Set V)ᶜ hu_not_W (not_not_intro hv_in_W)
  have hv'_in : v' ∈ Wv := not_not.mp hv'_in
  have hdu' : Gv.dist u u' ≤ d := by
    have : ¬ G.dist u u' < Gv.dist u u' := fun h => hu'_not (mem_filter.mpr ⟨mem_univ u', h⟩)
    have : G.dist u u' ≤ d := dist_le_diam hediam
    omega
  have hdv' : Gv.dist v v' ≤ d - 1 := by
    obtain ⟨p_uv', hp_uv'⟩ := hc.exists_walk_length_eq_dist u v'
    have h1 : Gv.dist v v' ≤ G.dist u v' - 1 :=
      (getVert_one_and_dist_deleteEdges_of_lt p_uv' hp_uv' huv (mem_filter.mp hv'_in).2).2
    have h2 : G.dist u v' ≤ d := dist_le_diam hediam
    omega
  have hGv_uv : Gv.dist u v ≤ 2 * d := by
    have htri1 : Gv.dist u v' ≤ Gv.dist u u' + Gv.dist u' v' := hGv_conn.dist_triangle
    have htri2 : Gv.dist u v ≤ Gv.dist u v' + Gv.dist v' v := hGv_conn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj_uv'] at htri1
    rw [dist_comm (u := v')] at htri2
    omega
  calc (∑ w : V, Gv.dist u w)
      ≤ ∑ w : V, (G.dist u w + if w ∈ Wv then 2 * d else 0) := sum_le_sum fun w _ => by
        by_cases hw : w ∈ Wv
        · simp only [hw, ↓reduceIte]
          obtain ⟨p_uw, hp_uw⟩ := hc.exists_walk_length_eq_dist u w
          have h1 : Gv.dist v w ≤ G.dist u w - 1 :=
            (getVert_one_and_dist_deleteEdges_of_lt p_uw hp_uw huv (mem_filter.mp hw).2).2
          have htri : Gv.dist u w ≤ Gv.dist u v + Gv.dist v w := hGv_conn.dist_triangle
          omega
        · simp only [hw, ↓reduceIte, add_zero]
          have : ¬ G.dist u w < Gv.dist u w := fun h => hw (mem_filter.mpr ⟨mem_univ w, h⟩)
          omega
    _ = (∑ w : V, G.dist u w) + 2 * d * #Wv := by
      rw [sum_add_distrib]
      simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
      ring
    _ = _ := by congr

/-- The critical distance-increase sets `{w | G.dist u w < (G.deleteEdges {s(u, v)}).dist u w}`
indexed by vertices `v ≠ u` are pairwise disjoint. -/
theorem pairwiseDisjoint_criticalDistSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc : G.Connected) (u : V) (S : Finset V) (hS : ∀ v ∈ S, v ≠ u) :
    (S : Set V).PairwiseDisjoint fun v => open scoped Classical in
      univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w := by
  classical
  intro v₁ hv₁ v₂ hv₂ hv12
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u w
  have h1 := (getVert_one_and_dist_deleteEdges_of_lt p hp (hS v₁ hv₁).symm (mem_filter.mp hw₁).2).1
  have h2 := (getVert_one_and_dist_deleteEdges_of_lt p hp (hS v₂ hv₂).symm (mem_filter.mp hw₂).2).1
  exact hv12 (h1.symm.trans h2)

/-- Adding an edge `(x, y)` to a connected graph `G` (giving `G ≤ G'` with `G'.Adj x y`) reduces
`x`'s total distance sum by at least `k * (d - k)`, where `d = G.dist x y` and `k = d / 2`
([TardosWexler2007], Proof of Theorem 19.5, pp. 492–493). -/
theorem sum_dist_sub_le_of_shortcut {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hc : G.Connected) (hle : G ≤ G') {x y : V} (hadj' : G'.Adj x y) :
    let d := G.dist x y
    let k := d / 2
    k * (d - k) ≤ ∑ w : V, (G.dist x w - G'.dist x w) := by
  classical
  dsimp only
  set d := G.dist x y
  set k := d / 2
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  let target : ℕ → V := fun j => p.getVert (d - j)
  have hinj_on : ∀ i ∈ range k, ∀ j ∈ range k, target i = target j → i = j := by
    intro i hi j hj h_eq
    rw [mem_range] at hi hj
    have hd₁ := (dist_getVert_of_shortest hc p hp (m := d - i) (by omega)).1
    have hd₂ := (dist_getVert_of_shortest hc p hp (m := d - j) (by omega)).1
    change G.dist x (target i) = d - i at hd₁
    change G.dist x (target j) = d - j at hd₂
    rw [h_eq] at hd₁; omega
  have hsave_j : ∀ j ∈ range k, d - 1 - 2 * j ≤ G.dist x (target j) - G'.dist x (target j) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨hdx, hdy⟩ := dist_getVert_of_shortest hc p hp (m := d - j) (by omega)
    have hG_yt : G.dist y (target j) = j := by
      calc G.dist y (target j) = G.dist (p.getVert (d - j)) y := dist_comm
        _ = p.length - (d - j) := hdy
        _ = j := by omega
    have hG'_xt : G'.dist x (target j) ≤ 1 + j := by
      have htri := (hc.mono hle).dist_triangle (u := x) (v := y) (w := target j)
      have h1 : G'.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj'
      have h2 : G'.dist y (target j) ≤ G.dist y (target j) := (hc y (target j)).dist_anti hle
      omega
    change G.dist x (target j) = d - j at hdx
    omega
  calc k * (d - k)
      = ∑ j ∈ range k, (d - 1 - 2 * j) := (sum_range_shortcut_savings k d (by omega)).symm
    _ ≤ ∑ j ∈ range k, (G.dist x (target j) - G'.dist x (target j)) := sum_le_sum hsave_j
    _ = ∑ w ∈ (range k).image target, (G.dist x w - G'.dist x w) :=
        (sum_image (f := fun w => G.dist x w - G'.dist x w) hinj_on).symm
    _ ≤ ∑ w : V, (G.dist x w - G'.dist x w) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Adding a single edge `s(x, y)` (`x ≠ y`) to a graph `G` changes the shortest-path distance
from `x` to any vertex `z` reachable from both `x` and `y` to
`min (G.dist x z) (1 + G.dist y z)`. -/
theorem dist_sup_fromEdgeSet_singleton {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hrx : G.Reachable x z) (hry : G.Reachable y z) (hxy : x ≠ y) :
    (G ⊔ fromEdgeSet {s(x, y)}).dist x z = min (G.dist x z) (1 + G.dist y z) := by
  let G' := G ⊔ fromEdgeSet {s(x, y)}
  have hle : G ≤ G' := le_sup_left
  have hadj' : G'.Adj x y := by
    simp only [G', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, true_and]
    exact Or.inr hxy
  have hrx' : G'.Reachable x z := hrx.mono hle
  refine le_antisymm (le_min (hrx.dist_anti hle) ?_) ?_
  · have htri : G'.dist x z ≤ G'.dist x y + G'.dist y z := hadj'.reachable.dist_triangle_left z
    rw [dist_eq_one_iff_adj.mpr hadj'] at htri
    exact htri.trans (Nat.add_le_add_left (hry.dist_anti hle) 1)
  · obtain ⟨q, hq_path, hq_len⟩ := hrx'.exists_path_of_dist
    have htransfer : ∀ {a b : V} (p : G'.Walk a b), s(x, y) ∉ p.edges →
        G.dist a b ≤ p.length := fun p hp => by
      have hpG : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e he => by
        have hmem := p.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | mk a b =>
          have hadj_ab : G.Adj a b ∨ (s(a, b) = s(x, y) ∧ a ≠ b) := by
            simpa only [G', mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] using hmem
          rcases hadj_ab with hG | ⟨hsym, _⟩
          · exact hG
          · exact absurd (hsym ▸ he) hp
      simpa only [Walk.length_transfer] using G.dist_le (p.transfer G hpG)
    by_cases hmem : s(x, y) ∈ q.edges
    · cases q with
      | nil => simp only [Walk.edges_nil, List.not_mem_nil] at hmem
      | @cons _ w _ hadj_xw q_tail =>
        have hnot_tail : s(x, y) ∉ q_tail.edges := fun hm =>
          ((Walk.cons_isPath_iff hadj_xw q_tail).mp hq_path).2
            (q_tail.fst_mem_support_of_mem_edges hm)
        simp only [Walk.edges_cons, List.mem_cons] at hmem
        have hwy : w = y := by
          rcases Sym2.eq_iff.mp (hmem.resolve_right hnot_tail) with ⟨_, h⟩ | ⟨_, h⟩
          · exact h.symm
          · exact absurd h.symm hxy
        subst hwy
        have htail := htransfer q_tail hnot_tail
        simp only [Walk.length_cons] at hq_len
        exact min_le_of_right_le (by change 1 + G.dist w z ≤ G'.dist x z; omega)
    · exact min_le_of_left_le (hq_len ▸ htransfer q hmem)

/-- Deleting a single edge `s(u, v)` (`u ≠ v`) from the complete graph `⊤` increases `u`'s total
distance sum by exactly `1` whenever every vertex remains reachable from `u`. -/
theorem sum_dist_deleteEdges_top_eq {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    (hr : ∀ w : V, ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Reachable u w) :
    (∑ w : V, (((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).dist u w : ℝ)) =
      (∑ w : V, ((⊤ : SimpleGraph V).dist u w : ℝ)) + 1 := by
  classical
  let G' := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
  have hv_ge : 2 ≤ G'.dist u v :=
    (hr v).one_lt_dist_of_ne_of_not_adj huv (by simp [deleteEdges_adj])
  have hv_le : G'.dist u v ≤ 2 := by
    obtain ⟨p, _⟩ := (hr v).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj_uw _ =>
      have hwv : w ≠ v := fun h =>
        (deleteEdges_adj.mp (h ▸ hadj_uw)).2 (Set.mem_singleton_iff.mpr rfl)
      have hadj_wv : G'.Adj w v := by simp [G', deleteEdges_adj, hwv, hadj_uw.ne.symm, huv.symm]
      simpa only [Walk.length_cons, Walk.length_nil] using
        dist_le (Walk.cons hadj_uw (Walk.cons hadj_wv Walk.nil))
  have hvmem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  rw [← sum_erase_add _ _ (mem_univ u), ← sum_erase_add _ _ (mem_univ u),
    SimpleGraph.dist_self, SimpleGraph.dist_self, Nat.cast_zero, add_zero, add_zero,
    ← sum_erase_add _ _ hvmem, ← sum_erase_add _ _ hvmem]
  have hrest : ∑ w ∈ (univ.erase u).erase v, (G'.dist u w : ℝ) =
      ∑ w ∈ (univ.erase u).erase v, ((⊤ : SimpleGraph V).dist u w : ℝ) :=
    sum_congr rfl fun w hw => by
      obtain ⟨hwv, hwu⟩ := mem_erase.mp hw
      have hwu := (mem_erase.mp hwu).1
      have hadj_uw : G'.Adj u w := by simp [G', deleteEdges_adj, hwu.symm, hwv, huv]
      rw [dist_eq_one_iff_adj.mpr hadj_uw, dist_top_of_ne hwu.symm]
  rw [hrest, le_antisymm hv_le hv_ge, dist_top_of_ne huv]
  norm_num
  ring

/-- If enlarging `G` to `G'` (`G ≤ G'`) reduces `x`'s total real distance sum by at most `α`, then
any subset `S` of vertices whose distance from `x` drops by at least `c` satisfies `#S * c ≤ α`. -/
theorem card_mul_le_of_dist_savings {V : Type*} [Fintype V] {α : ℝ} {G G' : SimpleGraph V}
    (hle : G ≤ G') {x : V} (hr : ∀ w : V, G.Reachable x w)
    (hbound : (∑ w : V, (G.dist x w : ℝ)) - ∑ w : V, (G'.dist x w : ℝ) ≤ α)
    {S : Finset V} {c : ℕ} (hsave : ∀ w ∈ S, c ≤ G.dist x w - G'.dist x w) :
    ((#S * c : ℕ) : ℝ) ≤ α := by
  have hsub : ∑ w ∈ S, ((G.dist x w : ℝ) - (G'.dist x w : ℝ)) ≤
      (∑ w : V, (G.dist x w : ℝ)) - ∑ w : V, (G'.dist x w : ℝ) := by
    rw [← sum_sub_distrib]
    exact sum_le_univ_sum_of_nonneg fun w =>
      sub_nonneg.mpr (Nat.cast_le.mpr ((hr w).dist_anti hle))
  have hnat : ((#S * c : ℕ) : ℝ) ≤ ∑ w ∈ S, ((G.dist x w : ℝ) - (G'.dist x w : ℝ)) := by
    have h1 : #S * c ≤ ∑ w ∈ S, (G.dist x w - G'.dist x w) := by
      simpa only [sum_const, smul_eq_mul] using sum_le_sum hsave
    simpa only [Nat.cast_sum, Nat.cast_sub ((hr _).dist_anti hle)] using
      (Nat.cast_le (α := ℝ)).mpr h1
  exact hnat.trans (hsub.trans hbound)

/-- Real-valued form of `sum_dist_sub_le_of_shortcut`: enlarging a connected graph `G` to `G'` with
`G'.Adj x y` reduces `x`'s total real distance sum by at least
`(G.dist x y / 2) * (G.dist x y - G.dist x y / 2)`. -/
theorem sum_dist_sub_ge_of_shortcut {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hc : G.Connected) (hle : G ≤ G') {x y : V} (hadj' : G'.Adj x y) :
    (((G.dist x y / 2) * (G.dist x y - G.dist x y / 2) : ℕ) : ℝ) ≤
      (∑ w : V, (G.dist x w : ℝ)) - ∑ w : V, (G'.dist x w : ℝ) := by
  have hnat := sum_dist_sub_le_of_shortcut hc hle hadj'
  have hsum_eq : (∑ w : V, (G.dist x w - G'.dist x w)) + ∑ w : V, G'.dist x w =
      ∑ w : V, G.dist x w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => Nat.sub_add_cancel ((hc x w).dist_anti hle)
  cast_linarith

/-- Arithmetic step turning the half-path shortcut bound `(d / 2) * (d - d / 2) ≤ α` (when `d ≥ 2`)
into the sharp diameter bound `d ≤ √(4α + 1)`. -/
theorem nat_le_sqrt_four_mul_add_one_of_half_mul_le {d : ℕ} {α : ℝ} (hα₀ : 0 ≤ α)
    (hsave : 2 ≤ d → (((d / 2) * (d - d / 2) : ℕ) : ℝ) ≤ α) :
    (d : ℝ) ≤ Real.sqrt (4 * α + 1) := by
  by_cases hd1 : d ≤ 1
  · calc (d : ℝ) ≤ 1 := by exact_mod_cast hd1
      _ = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (4 * α + 1) := Real.sqrt_le_sqrt (by linarith)
  · have hsave_le := hsave (by omega)
    let k := d / 2
    have hd_sq_nat : d ^ 2 ≤ 4 * (k * (d - k)) + 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · rw [show d - k = k by omega, show d = 2 * k by omega]; nlinarith
      · rw [show d - k = k + 1 by omega, show d = 2 * k + 1 by omega]; nlinarith
    have hd_sq : (d : ℝ) ^ 2 ≤ 4 * α + 1 := by cast_linarith only [hd_sq_nat, hsave_le]
    rw [← Real.sqrt_sq (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt hd_sq

/-- Elementary comparison `√(4α + 1) ≤ 2√α + 1` for `0 ≤ α`. -/
theorem sqrt_four_mul_add_one_le_two_mul_sqrt_add_one {α : ℝ} (hα₀ : 0 ≤ α) :
    Real.sqrt (4 * α + 1) ≤ 2 * Real.sqrt α + 1 := by
  calc Real.sqrt (4 * α + 1)
      ≤ Real.sqrt ((2 * Real.sqrt α + 1) ^ 2) := Real.sqrt_le_sqrt <| by
        have := Real.sq_sqrt hα₀
        have := Real.sqrt_nonneg α
        nlinarith
    _ = 2 * Real.sqrt α + 1 := Real.sqrt_sq (by positivity)

/-- **General graph-level sharp diameter bound `√(4α + 1)`**
([FabrikantLuthraManevaPapadimitriouShenker2003]; [TardosWexler2007], Theorem 19.5, p. 492):
if a preconnected graph `G` with `0 ≤ α` admits no non-adjacent pair `(u, v)` whose single-edge
addition `G ⊔ fromEdgeSet {s(u, v)}` strictly reduces both endpoints' total distance sums by more
than `α`, then `G.diam ≤ √(4α + 1)`. -/
theorem diam_le_sqrt_four_mul_add_one_of_addEdge_le {V : Type*} [Fintype V] {α : ℝ}
    (hα₀ : 0 ≤ α) {G : SimpleGraph V} (hc : G.Preconnected)
    (hadd : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (∑ w : V, (G.dist u w : ℝ)) -
          ∑ w : V, ((G ⊔ fromEdgeSet {s(u, v)}).dist u w : ℝ) ≤ α ∨
      (∑ w : V, (G.dist v w : ℝ)) -
          ∑ w : V, ((G ⊔ fromEdgeSet {s(u, v)}).dist v w : ℝ) ≤ α) :
    (G.diam : ℝ) ≤ Real.sqrt (4 * α + 1) := by
  refine nat_le_sqrt_four_mul_add_one_of_half_mul_le hα₀ fun hd2 => ?_
  have : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
  have hc' : G.Connected := ⟨hc⟩
  obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam
  have huv : u ≠ v := fun h => by rw [h, SimpleGraph.dist_self] at huv_dist; omega
  have hnadj : ¬ G.Adj u v := fun h => by have := dist_eq_one_iff_adj.mpr h; omega
  have hadj_uv : (G ⊔ fromEdgeSet {s(u, v)}).Adj u v := by
    simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, true_and]
    exact Or.inr huv
  rcases hadd huv hnadj with hu | hv
  · exact (huv_dist ▸ sum_dist_sub_ge_of_shortcut hc' le_sup_left hadj_uv).trans hu
  · have hsave := sum_dist_sub_ge_of_shortcut hc' le_sup_left hadj_uv.symm
    rw [SimpleGraph.dist_comm, huv_dist] at hsave
    exact hsave.trans hv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A strategy profile `s` is a **pure Nash equilibrium** for edge cost `α` if no player `u` can
strictly lower `playerECost α` by a unilateral deviation ([TardosWexler2007], Section 19.2.1,
p. 490). -/
@[expose] def IsPureNash (α : ℝ) (s : Profile V) : Prop :=
  ∀ (u : V) (a : LinkSet V u), playerECost α s u ≤ playerECost α (Function.update s u a) u

/-- A network `G` is **stable** for edge cost `α` if it is formed by some pure Nash equilibrium
strategy profile ([TardosWexler2007], Section 19.2.1, p. 490). -/
@[expose] def IsStableNetwork (α : ℝ) (G : SimpleGraph V) : Prop :=
  ∃ s : Profile V, formedGraph s = G ∧ IsPureNash α s

/-- Center-sponsored star profile at `r : V`: player `r` builds links to every `v ≠ r`, while all
leaf players build nothing ([TardosWexler2007], Proof of Lemma 19.2, p. 491). -/
def starCenterProfile (r : V) : Profile V :=
  fun u => if u = r then LinkSet.univ u else ∅

/-- Leaf-sponsored star profile at `r : V`: each leaf `u ≠ r` builds a single link to `r`, while
center `r` builds nothing. -/
def starLeafProfile (r : V) : Profile V :=
  fun u => if u = r then ∅ else LinkSet.ofFinset u {r}

/-- Single-sponsor strategy profile forming the complete graph `⊤ : SimpleGraph V`. -/
noncomputable def completeProfile : Profile V :=
  orientProfile (⊤ : SimpleGraph V)

@[simp]
theorem formedGraph_starCenterProfile (r : V) :
    formedGraph (starCenterProfile r) = starGraph r := by
  ext u v
  by_cases hu : u = r <;> by_cases hv : v = r <;>
    simp [formedGraph_adj, starCenterProfile, starGraph_adj, hu, hv, Ne.symm]

theorem noDoubleEdges_starCenterProfile (r : V) :
    NoDoubleEdges (starCenterProfile r) := by
  intro u v hv hu
  simp only [starCenterProfile] at hv hu
  split_ifs at hv with hur
  · subst hur
    simp only [LinkSet.ne_of_mem hv, ↓reduceIte, LinkSet.notMem_empty] at hu
  · exact LinkSet.notMem_empty v hv

omit [Fintype V] in
@[simp]
theorem formedGraph_starLeafProfile (r : V) :
    formedGraph (starLeafProfile r) = starGraph r := by
  ext u v
  by_cases hu : u = r <;> by_cases hv : v = r <;>
    simp [formedGraph_adj, starLeafProfile, starGraph_adj, hu, hv, Ne.symm]

omit [Fintype V] in
theorem noDoubleEdges_starLeafProfile (r : V) :
    NoDoubleEdges (starLeafProfile r) := by
  intro u v hv hu
  simp only [starLeafProfile] at hv hu
  split_ifs at hv with hur
  · exact LinkSet.notMem_empty v hv
  · obtain ⟨_, rfl⟩ := (LinkSet.mem_ofFinset.mp hv).imp_right mem_singleton.mp
    simp only [↓reduceIte, LinkSet.notMem_empty] at hu

@[simp]
theorem formedGraph_completeProfile :
    formedGraph (completeProfile : Profile V) = ⊤ :=
  formedGraph_orientProfile ⊤

theorem noDoubleEdges_completeProfile :
    NoDoubleEdges (completeProfile : Profile V) :=
  noDoubleEdges_orientProfile ⊤

theorem isSocialOptimum_starCenterProfile {α : ℝ} (hα : 2 ≤ α) (r : V) :
    IsSocialOptimum α (starCenterProfile r) :=
  (noDoubleEdges_starCenterProfile r).isSocialOptimum_of_formedGraph_eq_starGraph hα r
    (formedGraph_starCenterProfile r)

theorem isSocialOptimum_completeProfile {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 2) :
    IsSocialOptimum α (completeProfile : Profile V) :=
  noDoubleEdges_completeProfile.isSocialOptimum_of_formedGraph_eq_top hα₀ hα
    formedGraph_completeProfile

/-! ### Structural properties of pure Nash equilibria -/

/-- Unilaterally buying links to all other vertices makes `u` universal and hence guarantees finite
cost for player `u`, regardless of other players' strategies. -/
theorem playerECost_update_univ_ne_top (α : ℝ) (s : Profile V) (u : V) :
    playerECost α (Function.update s u (LinkSet.univ u)) u ≠ ⊤ := by
  rw [playerECost_ne_top_iff]
  intro v
  by_cases hvu : v = u
  · subst hvu; exact Reachable.rfl
  · refine Adj.reachable ?_
    rw [formedGraph_adj]
    left
    rw [Function.update_self, LinkSet.mem_univ]
    exact hvu

theorem IsPureNash.playerECost_ne_top {α : ℝ} {s : Profile V} (hs : IsPureNash α s) (u : V) :
    playerECost α s u ≠ ⊤ :=
  ne_top_of_le_ne_top (playerECost_update_univ_ne_top α s u) (hs u (LinkSet.univ u))

theorem IsPureNash.preconnected {α : ℝ} {s : Profile V} (hs : IsPureNash α s) :
    (formedGraph s).Preconnected :=
  fun u v => (playerECost_ne_top_iff.mp (hs.playerECost_ne_top u)) v

/-- Real-valued equilibrium inequality for deviations `a` that preserve reachability from `u`. -/
theorem IsPureNash.playerCost_le {α : ℝ} (hα : 0 ≤ α) {s : Profile V} (hs : IsPureNash α s)
    {u : V} {a : LinkSet V u}
    (hr : ∀ v, (formedGraph (Function.update s u a)).Reachable u v) :
    playerCost α s u ≤ playerCost α (Function.update s u a) u :=
  (playerECost_le_iff_of_forall_reachable hα (hs.preconnected u)).mp (hs u a) hr

/-- Every pure Nash equilibrium on a nonempty vertex set forms a connected network
([TardosWexler2007], Section 19.2.1, p. 490). -/
theorem IsPureNash.connected [Nonempty V] {α : ℝ} {s : Profile V} (hs : IsPureNash α s) :
    (formedGraph s).Connected :=
  ⟨hs.preconnected⟩

theorem IsPureNash.socialECost_ne_top {α : ℝ} {s : Profile V} (hs : IsPureNash α s) :
    socialECost α s ≠ ⊤ := by
  rw [socialECost_def, ne_eq, ENNReal.sum_eq_top]
  push Not
  exact fun u _ => hs.playerECost_ne_top u

omit [Fintype V] in
private theorem card_update_erase {s : Profile V} {u v : V} (hv : v ∈ s u) :
    (((Function.update s u ((s u).erase v) u).neighbors.card : ℝ)) =
      ((s u).neighbors.card : ℝ) - 1 := by
  simp only [Function.update_self, LinkSet.neighbors_erase, card_erase_of_mem hv]
  rw [Nat.cast_sub (card_pos.mpr ⟨v, hv⟩), Nat.cast_one]

omit [Fintype V] in
/-- Deleting an edge owned by `u` under `NoDoubleEdges s` removes exactly `s(u, v)` from
`formedGraph s`. -/
theorem formedGraph_update_erase_eq_deleteEdges {s : Profile V} (hnd : NoDoubleEdges s)
    {u v : V} (hv : v ∈ s u) :
    formedGraph (Function.update s u ((s u).erase v)) =
      (formedGraph s).deleteEdges {s(u, v)} := by
  have huv_not : u ∉ s v := hnd hv
  ext x y
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · subst hxu hyu
    simp
  · subst hxu
    rw [formedGraph_adj, deleteEdges_adj, formedGraph_adj, Function.update_self,
      Function.update_of_ne hyu, LinkSet.mem_erase_iff]
    by_cases hyv : y = v
    · subst hyv; simp [huv_not]
    · simp [hyv, hyu]
  · subst hyu
    rw [formedGraph_adj, deleteEdges_adj, formedGraph_adj, Function.update_of_ne hxu,
      Function.update_self, LinkSet.mem_erase_iff]
    by_cases hxv : x = v
    · subst hxv; simp [huv_not]
    · simp [hxv, hxu]
  · simp [formedGraph_adj, deleteEdges_adj, hxu, hyu]

/-- For `α > 0`, at most one endpoint pays for each undirected edge in any pure Nash equilibrium
([TardosWexler2007], Section 19.2.1, p. 490). -/
theorem IsPureNash.noDoubleEdges {α : ℝ} (hα : 0 < α) {s : Profile V} (hs : IsPureNash α s) :
    NoDoubleEdges s := by
  intro u v hv hu
  let s' := Function.update s u ((s u).erase v)
  have hG : formedGraph s' = formedGraph s := by
    ext x y
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu hyu
      simp [s']
    · subst hxu
      rw [formedGraph_adj, formedGraph_adj]
      simp only [s', Function.update_self, Function.update_of_ne hyu, LinkSet.mem_erase_iff]
      by_cases hyv : y = v
      · subst hyv; simp [hu]
      · simp [hyv]
    · subst hyu
      rw [formedGraph_adj, formedGraph_adj]
      simp only [s', Function.update_of_ne hxu, Function.update_self, LinkSet.mem_erase_iff]
      by_cases hxv : x = v
      · subst hxv; simp [hu]
      · simp [hxv]
    · simp [formedGraph_adj, s', hxu, hyu]
  have hr' : ∀ w, (formedGraph s').Reachable u w := by
    rw [hG]
    exact hs.preconnected u
  have hle := hs.playerCost_le hα.le hr'
  rw [playerCost_def, playerCost_def, card_update_erase hv, hG] at hle
  linarith

theorem IsPureNash.socialECost_eq_networkECost {α : ℝ} (hα : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) :
    socialECost α s = networkECost α (formedGraph s) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp only [socialECost_eq_add_sum_edist, networkECost_def, ENNReal.ofReal_zero, zero_mul]
  · exact (hs.noDoubleEdges hpos).socialECost_eq_networkECost α

theorem IsPureNash.socialCost_eq_networkCost {α : ℝ} (hα : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) :
    socialCost α s = networkCost α (formedGraph s) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp only [socialCost_eq_add_sum_dist, networkCost_def, zero_mul]
  · exact (hs.noDoubleEdges hpos).socialCost_eq_networkCost α

/-! ### Lemma 19.2: Star and complete-graph Nash equilibria -/

/-- At unit price, each vertex contributes its distance plus one if the deviator pays for its
edge. Within distance two this contribution cannot decrease under a connected deviation. -/
private theorem playerCost_one_le_of_dist_le_two {s : Profile V} (hnd : NoDoubleEdges s)
    (u : V) (a : LinkSet V u) (hr : ∀ v, (formedGraph (Function.update s u a)).Reachable u v)
    (h₂ : ∀ v, (formedGraph s).dist u v ≤ 2) :
    playerCost 1 s u ≤ playerCost 1 (Function.update s u a) u := by
  let s' := Function.update s u a
  have reach (v : V) : (formedGraph s').Reachable u v := hr v
  have hpoint (v : V) : (formedGraph s).dist u v + (if v ∈ s u then 1 else 0) ≤
      (formedGraph s').dist u v + (if v ∈ a then 1 else 0) := by
    rcases eq_or_ne v u with rfl | hne
    · simp [LinkSet.mem_iff, (s v).notMem_self, a.notMem_self]
    have hpos := (reach v).pos_dist_of_ne hne.symm
    -- An edge sponsored by v already costs u only one hop.
    by_cases hin : u ∈ s v
    · have hd := dist_eq_one_iff_adj.mpr (formedGraph_adj.mpr (Or.inr hin))
      simp [hnd hin, hd]; omega
    have hold : (formedGraph s).dist u v + (if v ∈ s u then 1 else 0) ≤ 2 := by
      split <;> rename_i hv
      · rw [dist_eq_one_iff_adj.mpr (formedGraph_adj.mpr (Or.inl hv))]
      · simpa using h₂ v
    refine hold.trans ?_
    split <;> rename_i ha
    · omega
    · have hnot : ¬ (formedGraph s').Adj u v := by
        simp [s', formedGraph_adj, Function.update_of_ne hne, ha, hin]
      have := (reach v).one_lt_dist_of_ne_of_not_adj hne.symm hnot
      omega
  have hsum := sum_le_sum (s := univ) (fun v _ => hpoint v)
  simp only [sum_add_distrib, LinkSet.mem_iff, sum_boole, filter_mem_eq_inter, univ_inter,
    Nat.cast_id] at hsum
  simp only [playerCost_def, Function.update_self, one_mul, add_comm _ (∑ _, _)]
  exact_mod_cast hsum

/-- **Star Nash equilibrium for `α ≥ 1`** ([TardosWexler2007], Lemma 19.2, p. 491): for `α ≥ 1`,
every single-sponsor profile forming `starGraph r` (including both center-sponsored and
leaf-sponsored stars) is a pure Nash equilibrium. -/
theorem NoDoubleEdges.isPureNash_of_formedGraph_eq_starGraph {α : ℝ} (hα : 1 ≤ α) (r : V)
    {s : Profile V} (hG : formedGraph s = starGraph r) (hnd : NoDoubleEdges s) :
    IsPureNash α s := by
  intro u a
  apply (playerECost_le_iff_of_forall_reachable (zero_le_one.trans hα)
    (hG ▸ (connected_starGraph r) u)).mpr
  intro hr
  let s' := Function.update s u a
  have hunit := playerCost_one_le_of_dist_le_two hnd u a hr
    (fun v => hG ▸ (isUniversal_starGraph_self (r := r)).dist_le_two u v)
  -- The star already pays for exactly as many edges as any connected graph needs.
  have hsum : (∑ v, (s v).neighbors.card) ≤ ∑ v, (s' v).neighbors.card := by
    rw [hnd.sum_card_neighbors_eq, hG,
      Nat.eq_sub_of_add_eq (isTree_starGraph r).ncard_edgeSet_add_one, Nat.card_eq_fintype_card]
    have hc := (formedGraph s').connected_iff_exists_forall_reachable.mpr ⟨u, hr⟩
    exact hc.card_sub_one_le_ncard_edgeSet.trans (ncard_edgeSet_formedGraph_le s')
  have hcard : ((s u).neighbors.card : ℝ) ≤ a.neighbors.card := Nat.cast_le.mpr (by
    simp_rw [s', Function.apply_update (fun v (l : LinkSet V v) => l.neighbors.card)] at hsum
    rwa [sum_update_of_mem (mem_univ u), sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ u),
      Nat.add_le_add_iff_right] at hsum)
  simp only [playerCost_def, Function.update_self, one_mul] at hunit ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr hcard)]

theorem isPureNash_starCenterProfile {α : ℝ} (hα : 1 ≤ α) (r : V) :
    IsPureNash α (starCenterProfile r) :=
  (noDoubleEdges_starCenterProfile r).isPureNash_of_formedGraph_eq_starGraph hα r
    (formedGraph_starCenterProfile r)

theorem isPureNash_starLeafProfile {α : ℝ} (hα : 1 ≤ α) (r : V) :
    IsPureNash α (starLeafProfile r) :=
  (noDoubleEdges_starLeafProfile r).isPureNash_of_formedGraph_eq_starGraph hα r
    (formedGraph_starLeafProfile r)

/-- **Any star is a stable network for `α ≥ 1`** ([TardosWexler2007], Lemma 19.2, p. 491). -/
theorem isStableNetwork_starGraph {α : ℝ} (hα : 1 ≤ α) (r : V) :
    IsStableNetwork α (starGraph r) :=
  ⟨starCenterProfile r, formedGraph_starCenterProfile r, isPureNash_starCenterProfile hα r⟩

/-- **Complete-graph Nash equilibrium for `0 ≤ α ≤ 1`** ([TardosWexler2007], Lemma 19.2, p. 491):
for `0 ≤ α ≤ 1`, every single-sponsor profile forming `⊤` is a pure Nash equilibrium. -/
theorem NoDoubleEdges.isPureNash_of_formedGraph_eq_top {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1)
    {s : Profile V} (hG : formedGraph s = ⊤) (hnd : NoDoubleEdges s) :
    IsPureNash α s := by
  intro u a
  apply (playerECost_le_iff_of_forall_reachable hα₀ (hG ▸ preconnected_top u)).mpr
  intro hr
  have hunit := playerCost_one_le_of_dist_le_two hnd u a hr (fun v => by
    rw [hG, dist_top]; split <;> decide)
  have hmin : (∑ v, ((formedGraph s).dist u v : ℝ)) ≤
      ∑ v, ((formedGraph (Function.update s u a)).dist u v : ℝ) := by
    rw [hG]
    exact sum_le_sum fun v _ => Nat.cast_le.mpr ((hr v).dist_anti le_top)
  simp only [playerCost_def, Function.update_self, one_mul] at hunit ⊢
  -- The cost at α is α times the unit-price cost plus (1 - α) times distance.
  nlinarith [mul_nonneg hα₀ (sub_nonneg.mpr hunit),
    mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr hmin)]

theorem isPureNash_completeProfile {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1) :
    IsPureNash α (completeProfile : Profile V) :=
  noDoubleEdges_completeProfile.isPureNash_of_formedGraph_eq_top hα₀ hα
    formedGraph_completeProfile

/-- **The complete graph is a stable network for `0 ≤ α ≤ 1`** ([TardosWexler2007], Lemma 19.2,
p. 491). -/
theorem isStableNetwork_top {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1) :
    IsStableNetwork α (⊤ : SimpleGraph V) :=
  ⟨completeProfile, formedGraph_completeProfile, isPureNash_completeProfile hα₀ hα⟩

/-- On `|V| ≥ 3` vertices with `0 ≤ α`, the complete graph `⊤` is stable if and only if `α ≤ 1`
(for `|V| = 2`, `⊤ = starGraph 0` is stable for all `α ≥ 0`). -/
theorem isStableNetwork_top_iff {α : ℝ} (hα₀ : 0 ≤ α) (hV : 3 ≤ Fintype.card V) :
    IsStableNetwork α (⊤ : SimpleGraph V) ↔ α ≤ 1 := by
  refine ⟨fun ⟨s, hG, hs⟩ => ?_, isStableNetwork_top hα₀⟩
  by_contra! hgt
  let e := (Fintype.equivFin V).symm
  have hadj01 : (formedGraph s).Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) := by
    rw [hG]; simp [e.injective.ne]
  obtain ⟨u, v, hv⟩ : ∃ u v : V, v ∈ s u :=
    (formedGraph_adj.mp hadj01).elim (fun h1 => ⟨_, _, h1⟩) (fun h2 => ⟨_, _, h2⟩)
  have hvu : v ≠ u := LinkSet.ne_of_mem hv
  have hG' : formedGraph (Function.update s u ((s u).erase v)) =
      (⊤ : SimpleGraph V).deleteEdges {s(u, v)} := by
    rw [formedGraph_update_erase_eq_deleteEdges (hs.noDoubleEdges (by linarith)) hv, hG]
  have hr' : ∀ z : V, ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Reachable u z := by
    have hvmem : v ∈ univ.erase u := mem_erase.mpr ⟨hvu, mem_univ v⟩
    have hcard_uv : #((univ.erase u).erase v) = Fintype.card V - 2 := by
      rw [card_erase_of_mem hvmem, card_erase_of_mem (mem_univ u), card_univ]; omega
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #((univ.erase u).erase v))
    obtain ⟨hwv, hwu⟩ := mem_erase.mp hw
    have hwu : w ≠ u := (mem_erase.mp hwu).1
    have hadj_z : ∀ z : V, z ≠ u → z ≠ v →
        ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj u z := fun z hzu hzv => by
      simp [deleteEdges_adj, hzu.symm, hzv, hvu.symm]
    have hadj_wv : ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).Adj w v := by
      simp [deleteEdges_adj, hwv, hwu]
    intro z
    exact if hzu : z = u then hzu ▸ Reachable.rfl
      else if hzv : z = v then hzv ▸ (hadj_z w hwu hwv).reachable.trans hadj_wv.reachable
      else (hadj_z z hzu hzv).reachable
  have hle := hs.playerCost_le hα₀ (hG' ▸ hr')
  rw [playerCost_def, playerCost_def, card_update_erase hv, hG', hG,
    sum_dist_deleteEdges_top_eq hvu.symm hr'] at hle
  linarith

/-! ### Theorem 19.3: Price of stability -/

/-- **Price of stability `1` for `0 ≤ α ≤ 1`** ([TardosWexler2007], Theorem 19.3, p. 491): there
exists a pure Nash equilibrium that is also socially optimal. -/
theorem exists_isPureNash_isSocialOptimum_of_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1) :
    ∃ s : Profile V, IsPureNash α s ∧ IsSocialOptimum α s :=
  ⟨completeProfile, isPureNash_completeProfile hα₀ hα,
    isSocialOptimum_completeProfile hα₀ (by linarith)⟩

/-- **Price of stability `1` for `α ≥ 2`** ([TardosWexler2007], Theorem 19.3, p. 491): there exists
a pure Nash equilibrium that is also socially optimal. -/
theorem exists_isPureNash_isSocialOptimum_of_two_le {α : ℝ} (hα : 2 ≤ α) :
    ∃ s : Profile V, IsPureNash α s ∧ IsSocialOptimum α s := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have := hE
    refine ⟨isEmptyElim, fun u => isEmptyElim u, fun _ => ?_⟩
    simp only [socialECost_def, univ_eq_empty, sum_empty, le_refl]
  · obtain ⟨r⟩ := hNE
    exact ⟨starCenterProfile r, isPureNash_starCenterProfile (by linarith) r,
      isSocialOptimum_starCenterProfile hα r⟩

/-- For `1 ≤ α ≤ 2` and `|V| ≥ 2`, `starCenterProfile r` is a pure Nash equilibrium with social
cost strictly less than `4 / 3` times any connected profile's real social cost
([TardosWexler2007], Proof of Theorem 19.3, p. 491). -/
theorem socialCost_starCenterProfile_lt_four_thirds_mul {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (hV : 2 ≤ Fintype.card V) (r : V) {s' : Profile V} (hc : (formedGraph s').Connected) :
    socialCost α (starCenterProfile r) < (4 / 3) * socialCost α s' := by
  have hα₀ : 0 ≤ α := by linarith
  have hstar_cost : socialCost α (starCenterProfile r) =
      α * (Fintype.card V - 1 : ℕ) + 2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
    rw [(noDoubleEdges_starCenterProfile r).socialCost_eq_networkCost,
      formedGraph_starCenterProfile, networkCost_starGraph]
  have hopt : networkCost α (⊤ : SimpleGraph V) ≤ socialCost α s' := by
    have hle := ((isOptimalNetwork_iff_forall_profile hα₀).mp (isOptimalNetwork_top hα₀ hα₂)) s'
    rwa [networkECost_eq_ofReal_of_preconnected hα₀ preconnected_top,
      socialECost_eq_ofReal_of_connected hα₀ hc,
      ENNReal.ofReal_le_ofReal_iff (socialCost_nonneg hα₀ s')] at hle
  have hchoose := two_mul_choose_two (Fintype.card V)
  have htop_cost : networkCost α (⊤ : SimpleGraph V) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) * (α + 2) / 2 := by
    rw [networkCost_top]; nlinarith
  have hn_eq : (Fintype.card V : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) + 1 := by
    cast_linarith only [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)]
  rw [htop_cost, hn_eq] at hopt
  rw [hstar_cost]
  cast_nlinarith only [hα₁, hα₂, hopt, show 1 ≤ Fintype.card V - 1 by omega]

/-- **Price of stability at most `4 / 3`** ([TardosWexler2007], Theorem 19.3, p. 491): for every
`0 ≤ α`, there exists a pure Nash equilibrium of social cost at most `4 / 3` times that of any
strategy profile. -/
theorem exists_isPureNash_socialECost_le_four_thirds {α : ℝ} (hα₀ : 0 ≤ α) :
    ∃ s : Profile V, IsPureNash α s ∧
      ∀ s' : Profile V, socialECost α s ≤ ENNReal.ofReal (4 / 3) * socialECost α s' := by
  have h1le43 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  by_cases h1 : α ≤ 1
  · obtain ⟨s, hne, hopt⟩ := exists_isPureNash_isSocialOptimum_of_le_one (V := V) hα₀ h1
    refine ⟨s, hne, fun s' => ?_⟩
    calc socialECost α s ≤ 1 * socialECost α s' := by simpa only [one_mul] using hopt s'
      _ ≤ ENNReal.ofReal (4 / 3) * socialECost α s' := by gcongr
  · by_cases h2 : 2 ≤ α
    · obtain ⟨s, hne, hopt⟩ := exists_isPureNash_isSocialOptimum_of_two_le (V := V) h2
      refine ⟨s, hne, fun s' => ?_⟩
      calc socialECost α s ≤ 1 * socialECost α s' := by simpa only [one_mul] using hopt s'
        _ ≤ ENNReal.ofReal (4 / 3) * socialECost α s' := by gcongr
    · push Not at h1 h2
      rcases isEmpty_or_nonempty V with hE | hNE
      · refine ⟨isEmptyElim, fun u => isEmptyElim u, fun _ => ?_⟩
        simp only [socialECost_def, univ_eq_empty, sum_empty, zero_le]
      · have : Nonempty V := hNE
        obtain ⟨r⟩ := hNE
        refine ⟨starCenterProfile r, isPureNash_starCenterProfile h1.le r, fun s' => ?_⟩
        by_cases hc : (formedGraph s').Connected
        · rw [socialECost_eq_ofReal_of_connected hα₀
              (formedGraph_starCenterProfile r ▸ connected_starGraph r),
            socialECost_eq_ofReal_of_connected hα₀ hc, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hV : 2 ≤ Fintype.card V
          · exact (socialCost_starCenterProfile_lt_four_thirds_mul h1.le h2.le hV r hc).le
          · have hcard1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
            rw [(noDoubleEdges_starCenterProfile r).socialCost_eq_networkCost,
              formedGraph_starCenterProfile, networkCost_starGraph, hcard1]
            have h0 : α * (1 - 1 : ℕ) + 2 * ((1 - 1 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
            rw [h0]
            exact mul_nonneg (by norm_num) (socialCost_nonneg hα₀ s')
        · rw [socialECost_eq_top_iff.mpr hc, ENNReal.mul_top (by simp)]
          exact le_top

/-! ### Lemma 19.4: Social cost of a diameter-`d` equilibrium -/

omit [DecidableEq V] in
private theorem sum_card_criticalDistSet_le {G : SimpleGraph V} (hc : G.Connected) (u : V)
    (NB : Finset V) (hne : ∀ v ∈ NB, v ≠ u) :
    (∑ v ∈ NB, (open scoped Classical in
      #(univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w))) ≤
      Fintype.card V - 1 := by
  classical
  rw [← card_biUnion (pairwiseDisjoint_criticalDistSet hc u NB hne)]
  refine (card_le_card (t := univ.erase u)
    (biUnion_subset.mpr fun v _ w hw => mem_erase.mpr ⟨?_, mem_univ w⟩)).trans ?_
  · rintro rfl
    simp only [mem_filter, SimpleGraph.dist_self, lt_self_iff_false, and_false] at hw
  · simp only [card_erase_of_mem (mem_univ u), card_univ, le_refl]

omit [DecidableEq V] in
/-- Critical-set disjointness summation ([TardosWexler2007], Proof of Lemma 19.4, p. 492):
for any connected graph `G`, vertex `u`, and set `NB` of vertices `v ≠ u` each satisfying
`α ≤ 2 * G.diam * #(W v)` where `W v` is the set of vertices whose distance from `u` strictly
increases upon deleting `s(u, v)`, we have `α * #NB ≤ 2 * G.diam * (|V| - 1)`. -/
theorem mul_card_le_two_mul_diam_mul_card_sub_one {α : ℝ} {G : SimpleGraph V}
    (hc : G.Connected) (u : V) (NB : Finset V) (hne : ∀ v ∈ NB, v ≠ u)
    (hbound : ∀ v ∈ NB, α ≤ (2 * G.diam : ℝ) *
      ((open scoped Classical in
        #(univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w)) : ℝ)) :
    α * (#NB : ℝ) ≤ (2 * G.diam : ℝ) * (Fintype.card V - 1 : ℕ) := by
  have hsum_W_real : (∑ v ∈ NB, ((open scoped Classical in
      #(univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w)) : ℝ)) ≤
      (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast sum_card_criticalDistSet_le hc u NB hne
  calc α * (#NB : ℝ)
      = ∑ _v ∈ NB, α := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ NB, (2 * G.diam : ℝ) * ((open scoped Classical in
        #(univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w)) : ℝ) :=
        sum_le_sum hbound
    _ = (2 * G.diam : ℝ) * ∑ v ∈ NB, ((open scoped Classical in
        #(univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w)) : ℝ) :=
        (mul_sum _ _ _).symm
    _ ≤ (2 * G.diam : ℝ) * (Fintype.card V - 1 : ℕ) :=
        mul_le_mul_of_nonneg_left hsum_W_real (by positivity)

omit [DecidableEq V] in
/-- A finite connected graph on `n` vertices has at most `n - 1` bridge edges, since every bridge
belongs to every spanning tree. -/
theorem ncard_isBridge_le_card_sub_one {G : SimpleGraph V} (hc : G.Connected) :
    { e ∈ G.edgeSet | G.IsBridge e }.ncard ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  have hsub : { e ∈ G.edgeSet | G.IsBridge e } ⊆ T.edgeSet := by
    rintro e ⟨_, hbr⟩
    induction e using Sym2.ind with
    | mk u v =>
      by_contra heT
      exact isBridge_iff.mp hbr <| (hT.connected u v).mono fun a b hab =>
        deleteEdges_adj.mpr ⟨hTG hab, fun heq => heT (Set.mem_singleton_iff.mp heq ▸ hab)⟩
  calc { e ∈ G.edgeSet | G.IsBridge e }.ncard
      ≤ T.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Fintype.card V - 1 := by
        rw [ncard_edgeSet_eq_card_edgeFinset]
        have := hT.card_edgeFinset
        omega

omit [DecidableEq V] in
/-- **Edge-cost bound under single-edge deletion stability** ([TardosWexler2007], Proof of
Lemma 19.4, p. 492): if a finite connected graph `G` of diameter `d` with edge cost `β ≥ 0`
satisfies `β ≤ Δ_u(e) + Δ_v(e)` for every non-bridge edge `e = s(u, v)`, where `Δ_x(e)` is the
increase in `x`'s total distance sum upon deleting `e`, then
`β * |E(G)| ≤ β * (n - 1) + 2 * d * n * (n - 1)`. -/
theorem mul_ncard_edgeSet_le_of_deleteEdges_le {β : ℝ} (hβ₀ : 0 ≤ β) {G : SimpleGraph V}
    (hc : G.Connected)
    (hdel : ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.IsBridge s(u, v) →
      β ≤ ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist u w : ℝ)) - ∑ w : V, (G.dist u w : ℝ)) +
          ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist v w : ℝ)) - ∑ w : V, (G.dist v w : ℝ))) :
    β * (G.edgeSet.ncard : ℝ) ≤
      β * (Fintype.card V - 1 : ℕ) +
        (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
  classical
  let Ebr := { e ∈ G.edgeFinset | G.IsBridge e }
  let Enb := { e ∈ G.edgeFinset | ¬ G.IsBridge e }
  let NB : V → Finset V := fun u => { v ∈ G.neighborFinset u | ¬ G.IsBridge s(u, v) }
  let W : V → V → Finset V := fun u v => open scoped Classical in
    univ.filter fun w => G.dist u w < (G.deleteEdges {s(u, v)}).dist u w
  have hbr : #Ebr ≤ Fintype.card V - 1 := by
    have hcoe : (Ebr : Set (Sym2 V)) = { e ∈ G.edgeSet | G.IsBridge e } := by
      ext e; simp [Ebr]
    rw [← Set.ncard_coe_finset, hcoe]
    exact ncard_isBridge_le_card_sub_one hc
  have hnb_deg : (∑ u : V, #(NB u)) = 2 * #Enb := by
    let Gnb : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ ¬ G.IsBridge s(u, v)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun v ⟨h, _⟩ => G.loopless.irrefl v h⟩ }
    have hnb_eq : ∀ u : V, NB u = Gnb.neighborFinset u := fun u => by
      ext v; simp [NB, Gnb]
    have henb_eq : Enb = Gnb.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | mk u v => simp [Enb, Gnb]
    simp only [hnb_eq, henb_eq, Gnb.card_neighborFinset_eq_degree,
      Gnb.sum_degrees_eq_twice_card_edges]
  have hW_sum : (∑ u : V, ∑ v ∈ NB u, (#(W u v) : ℝ)) ≤
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
    have hnat : (∑ u : V, ∑ v ∈ NB u, #(W u v)) ≤ Fintype.card V * (Fintype.card V - 1) :=
      (sum_le_sum fun u _ => sum_card_criticalDistSet_le hc u (NB u)
        fun v hv => ((mem_neighborFinset G u v).mp (mem_filter.mp hv).1).ne.symm).trans
        (by simp only [sum_const, card_univ, smul_eq_mul, le_refl])
    exact_mod_cast hnat
  have hswap : (∑ u : V, ∑ v ∈ NB u, (#(W v u) : ℝ)) =
      ∑ u : V, ∑ v ∈ NB u, (#(W u v) : ℝ) := by
    simp only [NB, neighborFinset_eq_filter, filter_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [adj_comm, Sym2.eq_swap]
  have hside : ∀ {a b : V}, G.Adj a b → ¬ G.IsBridge s(a, b) →
      (∑ w : V, ((G.deleteEdges {s(a, b)}).dist a w : ℝ)) ≤
        (∑ w : V, (G.dist a w : ℝ)) + (2 * G.diam : ℝ) * (#(W a b) : ℝ) := fun hadj hnb => by
    exact_mod_cast sum_dist_deleteEdges_le_add_two_mul_diam hc hadj hnb
  have hpair : ∀ u : V, ∀ v ∈ NB u,
      β ≤ (2 * G.diam : ℝ) * ((#(W u v) : ℝ) + (#(W v u) : ℝ)) := by
    intro u v hv
    obtain ⟨hadj, hnb⟩ := mem_filter.mp hv
    rw [mem_neighborFinset] at hadj
    have h2 := hside hadj.symm (by rwa [Sym2.eq_swap])
    rw [Sym2.eq_swap] at h2
    linarith [hside hadj hnb, hdel hadj hnb]
  have hnb_cost : β * (#Enb : ℝ) ≤
      (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) := by
    have hsum_le : (∑ u : V, ∑ _v ∈ NB u, β) ≤
        ∑ u : V, ∑ v ∈ NB u, (2 * G.diam : ℝ) * ((#(W u v) : ℝ) + (#(W v u) : ℝ)) :=
      sum_le_sum fun u _ => sum_le_sum fun v hv => hpair u v hv
    have hlhs : (∑ u : V, ∑ _v ∈ NB u, β) = 2 * (β * (#Enb : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum, hnb_deg, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    have hrhs : (∑ u : V, ∑ v ∈ NB u, (2 * G.diam : ℝ) * ((#(W u v) : ℝ) + (#(W v u) : ℝ))) =
        2 * ((2 * G.diam : ℝ) * ∑ u : V, ∑ v ∈ NB u, (#(W u v) : ℝ)) := by
      simp only [← mul_sum, sum_add_distrib, hswap]
      ring
    rw [hlhs, hrhs] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hW_sum (by positivity : 0 ≤ (2 * G.diam : ℝ))
    linarith
  have hsplit : G.edgeSet.ncard = #Ebr + #Enb := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    exact (card_filter_add_card_filter_not _).symm
  rw [hsplit, Nat.cast_add, mul_add]
  have hbr_real : β * (#Ebr : ℝ) ≤ β * (Fintype.card V - 1 : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hbr) hβ₀
  linarith

omit [DecidableEq V] in
/-- In a subsingleton vertex type, `networkCost α G = 0`. -/
theorem networkCost_eq_zero_of_subsingleton (α : ℝ) (G : SimpleGraph V) (hsub : Subsingleton V) :
    networkCost α G = 0 := by
  rw [networkCost_def]
  have he0 : G.edgeSet = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
    rw [Subsingleton.elim a b]
    exact G.loopless.irrefl b
  have hd0 : (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) = 0 :=
    sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
      rw [Subsingleton.elim u v, SimpleGraph.dist_self, Nat.cast_zero]
  rw [he0, Set.ncard_empty, Nat.cast_zero, mul_zero, hd0, add_zero]

omit [DecidableEq V] in
/-- **Diameter-based network-cost bound** ([TardosWexler2007], Lemma 19.4, p. 491):
if a connected graph `G` with edge cost `β ≥ 0` satisfies the edge-cost bound
`β * |E(G)| ≤ β * (n - 1) + 2 * G.diam * n * (n - 1)`, then
`networkCost β G ≤ 3 * G.diam * networkCost β G'` for every connected graph `G'`. -/
theorem networkCost_le_three_mul_diam_mul {β : ℝ} (hβ₀ : 0 ≤ β) {G G' : SimpleGraph V}
    (hc : G.Connected) (hc' : G'.Connected)
    (hedge : β * (G.edgeSet.ncard : ℝ) ≤
      β * (Fintype.card V - 1 : ℕ) +
        (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ)) :
    networkCost β G ≤ (3 * G.diam : ℝ) * networkCost β G' := by
  have : Nonempty V := hc.nonempty
  by_cases hnt : Nontrivial V
  · have hd_pos : 1 ≤ G.diam :=
      Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hc))
    have hdist_le : (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) ≤
        (G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ) :=
      sum_sum_dist_le_diam_mul hc
    have hlow_G' := edge_add_dist_le_networkCost_of_connected hβ₀ hc'
    have hβ_term : β * ((Fintype.card V - 1 : ℕ) : ℝ) ≤
        (3 * (G.diam : ℝ)) * (β * ((Fintype.card V - 1 : ℕ) : ℝ)) :=
      le_mul_of_one_le_left (by positivity) (by cast_linarith only [hd_pos])
    have hmul_low := mul_le_mul_of_nonneg_left hlow_G' (by positivity : 0 ≤ 3 * (G.diam : ℝ))
    rw [networkCost_def]
    linarith
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [networkCost_eq_zero_of_subsingleton β G hsub,
      diam_eq_zero.mpr (Or.inr hsub), Nat.cast_zero, mul_zero, zero_mul]

omit [DecidableEq V] in
/-- **General graph-level Lemma 19.4 (real-valued)** ([TardosWexler2007], Lemma 19.4, p. 491):
every connected graph `G` satisfying the non-bridge deletion-stability condition at edge cost
`β ≥ 0` has `networkCost β G ≤ 3 * G.diam * networkCost β G'` for every connected `G'`. -/
theorem networkCost_le_three_mul_diam_mul_of_deleteEdges_le {β : ℝ} (hβ₀ : 0 ≤ β)
    {G G' : SimpleGraph V} (hc : G.Connected) (hc' : G'.Connected)
    (hdel : ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.IsBridge s(u, v) →
      β ≤ ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist u w : ℝ)) - ∑ w : V, (G.dist u w : ℝ)) +
          ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist v w : ℝ)) - ∑ w : V, (G.dist v w : ℝ))) :
    networkCost β G ≤ (3 * G.diam : ℝ) * networkCost β G' :=
  networkCost_le_three_mul_diam_mul hβ₀ hc hc'
    (mul_ncard_edgeSet_le_of_deleteEdges_le hβ₀ hc hdel)

omit [DecidableEq V] in
/-- **Extended diameter-based network-cost bound** ([TardosWexler2007], Lemma 19.4, p. 491):
lifting `networkCost_le_three_mul_diam_mul` to `ℝ≥0∞` for arbitrary competing networks `G'`. -/
theorem networkECost_le_three_mul_diam_mul {β : ℝ} (hβ₀ : 0 ≤ β) {G : SimpleGraph V}
    (hc : G.Preconnected)
    (hedge : β * (G.edgeSet.ncard : ℝ) ≤
      β * (Fintype.card V - 1 : ℕ) +
        (2 * G.diam : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℕ))
    (G' : SimpleGraph V) :
    networkECost β G ≤ ((3 * G.diam : ℕ) : ℝ≥0∞) * networkECost β G' := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [networkECost_def, Set.eq_empty_of_isEmpty G.edgeSet, Set.ncard_empty]
    simp
  · have hconn : G.Connected := ⟨hc⟩
    by_cases hnt : Nontrivial V
    · by_cases hc' : G'.Connected
      · rw [networkECost_eq_ofReal_of_connected hβ₀ hconn,
          networkECost_eq_ofReal_of_connected hβ₀ hc', ← ENNReal.ofReal_natCast, Nat.cast_mul,
          Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (networkCost_le_three_mul_diam_mul hβ₀ hconn hc' hedge)
      · have hd_ne : G.diam ≠ 0 :=
          diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hconn)
        rw [networkECost_eq_top_iff.mpr hc', ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))]
        exact le_top
    · rw [networkECost_eq_ofReal_of_connected hβ₀ hconn,
        networkCost_eq_zero_of_subsingleton β G (not_nontrivial_iff_subsingleton.mp hnt),
        ENNReal.ofReal_zero]
      exact zero_le

omit [DecidableEq V] in
/-- **General graph-level Lemma 19.4 (extended)** ([TardosWexler2007], Lemma 19.4, p. 491):
every preconnected graph `G` satisfying the non-bridge deletion-stability condition at edge cost
`β ≥ 0` has `networkECost β G ≤ 3 * G.diam * networkECost β G'` for every graph `G'`. -/
theorem networkECost_le_three_mul_diam_mul_of_deleteEdges_le {β : ℝ} (hβ₀ : 0 ≤ β)
    {G : SimpleGraph V} (hc : G.Preconnected)
    (hdel : ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.IsBridge s(u, v) →
      β ≤ ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist u w : ℝ)) - ∑ w : V, (G.dist u w : ℝ)) +
          ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist v w : ℝ)) - ∑ w : V, (G.dist v w : ℝ)))
    (G' : SimpleGraph V) :
    networkECost β G ≤ ((3 * G.diam : ℕ) : ℝ≥0∞) * networkECost β G' := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [networkECost_def, Set.eq_empty_of_isEmpty G.edgeSet, Set.ncard_empty]
    simp
  · exact networkECost_le_three_mul_diam_mul hβ₀ hc
      (mul_ncard_edgeSet_le_of_deleteEdges_le hβ₀ ⟨hc⟩ hdel) G'

omit [DecidableEq V] in
/-- **General graph-level `O(√α)` Price of Anarchy**
([FabrikantLuthraManevaPapadimitriouShenker2003]; [TardosWexler2007], Theorem 19.5, p. 492):
if a preconnected graph `G` satisfies single-edge deletion stability at edge cost `β ≥ 0` and
bilateral single-edge addition stability at threshold `α ≥ 0`, then
`networkECost β G ≤ (6√α + 3) * networkECost β G'` for every network `G'`. -/
theorem networkECost_le_six_mul_sqrt_add_three_mul {α β : ℝ} (hα₀ : 0 ≤ α) (hβ₀ : 0 ≤ β)
    {G : SimpleGraph V} (hc : G.Preconnected)
    (hdel : ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.IsBridge s(u, v) →
      β ≤ ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist u w : ℝ)) - ∑ w : V, (G.dist u w : ℝ)) +
          ((∑ w : V, ((G.deleteEdges {s(u, v)}).dist v w : ℝ)) - ∑ w : V, (G.dist v w : ℝ)))
    (hadd : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      (∑ w : V, (G.dist u w : ℝ)) -
          ∑ w : V, ((G ⊔ fromEdgeSet {s(u, v)}).dist u w : ℝ) ≤ α ∨
      (∑ w : V, (G.dist v w : ℝ)) -
          ∑ w : V, ((G ⊔ fromEdgeSet {s(u, v)}).dist v w : ℝ) ≤ α)
    (G' : SimpleGraph V) :
    networkECost β G ≤ ENNReal.ofReal (6 * Real.sqrt α + 3) * networkECost β G' := by
  have hdiam : (G.diam : ℝ) ≤ 2 * Real.sqrt α + 1 :=
    (diam_le_sqrt_four_mul_add_one_of_addEdge_le hα₀ hc hadd).trans
      (sqrt_four_mul_add_one_le_two_mul_sqrt_add_one hα₀)
  have h3d : (((3 * G.diam : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal (6 * Real.sqrt α + 3) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by cast_linarith only [hdiam])
  exact (networkECost_le_three_mul_diam_mul_of_deleteEdges_le hβ₀ hc hdel G').trans (by gcongr)

/-- Every pure Nash equilibrium (`0 ≤ α`) satisfies the symmetric single-edge deletion-stability
condition at edge cost `α`: deleting any non-bridge edge `s(u, v)` increases the combined distance
sums of `u` and `v` by at least `α`. -/
theorem IsPureNash.le_deleteEdges_dist_diff {α : ℝ} (hα₀ : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) ⦃u v : V⦄ (hadj : (formedGraph s).Adj u v)
    (hnb : ¬ (formedGraph s).IsBridge s(u, v)) :
    α ≤ ((∑ w : V, (((formedGraph s).deleteEdges {s(u, v)}).dist u w : ℝ)) -
            ∑ w : V, ((formedGraph s).dist u w : ℝ)) +
        ((∑ w : V, (((formedGraph s).deleteEdges {s(u, v)}).dist v w : ℝ)) -
            ∑ w : V, ((formedGraph s).dist v w : ℝ)) := by
  have : Nonempty V := ⟨u⟩
  have hc : (formedGraph s).Connected := ⟨hs.preconnected⟩
  have hdel_conn : ((formedGraph s).deleteEdges {s(u, v)}).Connected :=
    hc.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hnn : ∀ x : V, (0 : ℝ) ≤
      (∑ w : V, (((formedGraph s).deleteEdges {s(u, v)}).dist x w : ℝ)) -
        ∑ w : V, ((formedGraph s).dist x w : ℝ) := fun x =>
    sub_nonneg.mpr <| sum_le_sum fun w _ =>
      Nat.cast_le.mpr ((hdel_conn x w).dist_anti (deleteEdges_le _))
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · linarith [hnn u, hnn v]
  · have hnd := hs.noDoubleEdges hα_pos
    have hown : ∀ {a b : V}, b ∈ s a → ¬ (formedGraph s).IsBridge s(a, b) →
        α ≤ (∑ w : V, (((formedGraph s).deleteEdges {s(a, b)}).dist a w : ℝ)) -
          ∑ w : V, ((formedGraph s).dist a w : ℝ) := by
      intro a b hb hnb'
      have hconn' := hc.preconnected.connected_deleteEdges_of_not_isBridge hnb'
      have hG' := formedGraph_update_erase_eq_deleteEdges hnd hb
      have hle := hs.playerCost_le hα₀ (hG' ▸ hconn' a)
      rw [playerCost_def, playerCost_def, card_update_erase hb, hG'] at hle
      linarith
    rcases formedGraph_adj.mp hadj with hv | hu
    · linarith [hown hv hnb, hnn v]
    · have h2 := hown hu (by rwa [Sym2.eq_swap])
      rw [Sym2.eq_swap] at h2
      linarith [hnn u]

/-- **Real-valued social-cost bound in terms of equilibrium diameter** ([TardosWexler2007],
Lemma 19.4, p. 491): if a pure Nash equilibrium `s` (`0 ≤ α`) forms a network of diameter `d`, its
social cost is at most `3d` times the social cost of any connected profile `s'`. -/
theorem IsPureNash.socialCost_le_three_mul_diam_mul {α : ℝ} (hα₀ : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) {s' : Profile V} (hc' : (formedGraph s').Connected) :
    socialCost α s ≤ (3 * (formedGraph s).diam : ℝ) * socialCost α s' := by
  have : Nonempty V := hc'.nonempty
  have hnet : networkCost α (formedGraph s') ≤ socialCost α s' := by
    have hle := networkECost_formedGraph_le α hα₀ s'
    rwa [networkECost_eq_ofReal_of_connected hα₀ hc',
      socialECost_eq_ofReal_of_connected hα₀ hc',
      ENNReal.ofReal_le_ofReal_iff (socialCost_nonneg hα₀ s')] at hle
  calc socialCost α s = networkCost α (formedGraph s) := hs.socialCost_eq_networkCost hα₀
    _ ≤ (3 * (formedGraph s).diam : ℝ) * networkCost α (formedGraph s') :=
        networkCost_le_three_mul_diam_mul_of_deleteEdges_le hα₀ hs.connected hc'
          (hs.le_deleteEdges_dist_diff hα₀)
    _ ≤ (3 * (formedGraph s).diam : ℝ) * socialCost α s' :=
        mul_le_mul_of_nonneg_left hnet (by positivity)

/-- **Extended social-cost bound in terms of equilibrium diameter** ([TardosWexler2007],
Lemma 19.4, p. 491): for every `0 ≤ α`, pure Nash equilibrium `s`, and profile `s'`,
`socialECost α s ≤ 3 * (formedGraph s).diam * socialECost α s'`. -/
theorem IsPureNash.socialECost_le_three_mul_diam_mul {α : ℝ} (hα₀ : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) (s' : Profile V) :
    socialECost α s ≤ ((3 * (formedGraph s).diam : ℕ) : ℝ≥0∞) * socialECost α s' := by
  rw [hs.socialECost_eq_networkECost hα₀]
  exact (networkECost_le_three_mul_diam_mul_of_deleteEdges_le hα₀ hs.preconnected
    (hs.le_deleteEdges_dist_diff hα₀) (formedGraph s')).trans
    (mul_le_mul_right (networkECost_formedGraph_le α hα₀ s') _)

/-! ### Theorem 19.5 and Theorem 19.6: Equilibrium diameter and Price of Anarchy -/

omit [Fintype V] in
/-- Deviation profile in which player `x` adds an undirected link to `y`. -/
def addLink (s : Profile V) (x y : V) : Profile V :=
  Function.update s x (LinkSet.ofFinset x (insert y (s x).neighbors))

omit [Fintype V] in
/-- Unilaterally adding a link from `x` to `y` adds `s(x, y)` to the formed graph. -/
theorem formedGraph_addLink (s : Profile V) (x y : V) :
    formedGraph (addLink s x y) = formedGraph s ⊔ fromEdgeSet {s(x, y)} := by
  ext a b
  simp only [formedGraph_adj, addLink, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  by_cases hax : a = x <;> by_cases hbx : b = x
  · subst hax hbx
    simp [LinkSet.notMem_self]
  · subst hax
    simp only [Function.update_self, Function.update_of_ne hbx, LinkSet.mem_ofFinset, mem_insert,
      hbx, ne_eq, not_false_eq_true, true_and, eq_comm (a := a)]
    tauto
  · subst hbx
    simp only [Function.update_of_ne hax, Function.update_self, LinkSet.mem_ofFinset, mem_insert,
      hax, ne_eq, not_false_eq_true, true_and, eq_comm (a := b)]
    tauto
  · simp only [Function.update_of_ne hax, Function.update_of_ne hbx]
    tauto

omit [Fintype V] in
/-- Adding a link can only enlarge the formed graph. -/
theorem formedGraph_le_addLink (s : Profile V) (x y : V) :
    formedGraph s ≤ formedGraph (addLink s x y) :=
  formedGraph_addLink s x y ▸ le_sup_left

omit [Fintype V] in
/-- Adding a link from `x` to a distinct vertex `y` makes `x` and `y` adjacent. -/
theorem adj_addLink {s : Profile V} {x y : V} (hxy : x ≠ y) :
    (formedGraph (addLink s x y)).Adj x y := by
  rw [formedGraph_addLink, sup_adj, fromEdgeSet_adj]
  exact Or.inr ⟨rfl, hxy⟩

/-- At any pure Nash equilibrium `s` (`0 ≤ α`), adding a single link `(x, y)` saves at most `α` in
total distance from `x` over any subset `S : Finset V` of targets. -/
theorem sum_dist_sub_addLink_le {α : ℝ} (hα₀ : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) (x y : V) (S : Finset V) :
    ∑ w ∈ S, (((formedGraph s).dist x w : ℝ) - ((formedGraph (addLink s x y)).dist x w : ℝ)) ≤
      α := by
  let s' := addLink s x y
  have hmono : formedGraph s ≤ formedGraph s' := formedGraph_le_addLink s x y
  have hreach' : ∀ w, (formedGraph s').Reachable x w :=
    fun w => (hs.preconnected x w).mono hmono
  have hsub : ∑ w ∈ S, (((formedGraph s).dist x w : ℝ) - ((formedGraph s').dist x w : ℝ)) ≤
      (∑ w : V, ((formedGraph s).dist x w : ℝ)) - ∑ w : V, ((formedGraph s').dist x w : ℝ) := by
    rw [← sum_sub_distrib]
    exact sum_le_univ_sum_of_nonneg fun w =>
      sub_nonneg.mpr (Nat.cast_le.mpr ((hs.preconnected x w).dist_anti hmono))
  have hne_cost := hs.playerCost_le hα₀ hreach'
  rw [playerCost_def, playerCost_def] at hne_cost
  have hcard : ((s' x).neighbors.card : ℝ) ≤ ((s x).neighbors.card : ℝ) + 1 := by
    simp only [s', addLink, Function.update_self, LinkSet.neighbors_ofFinset]
    exact_mod_cast (card_erase_le (a := x)).trans (card_insert_le y (s x).neighbors)
  dsimp only [s', addLink] at hsub hcard ⊢
  nlinarith

/-- **Sharp diameter bound `√(4α + 1)` at Nash equilibrium**
([FabrikantLuthraManevaPapadimitriouShenker2003]; [TardosWexler2007], Theorem 19.5,
p. 492): every pure Nash equilibrium for `0 ≤ α` has diameter at most `√(4α + 1)`. -/
theorem IsPureNash.diam_le_sqrt_four_mul_add_one {α : ℝ} (hα₀ : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) :
    ((formedGraph s).diam : ℝ) ≤ Real.sqrt (4 * α + 1) :=
  diam_le_sqrt_four_mul_add_one_of_addEdge_le hα₀ hs.preconnected fun u v _ _ =>
    Or.inl <| by
      simpa only [formedGraph_addLink, sum_sub_distrib] using
        sum_dist_sub_addLink_le hα₀ hs u v univ

/-- **Diameter bound `2√α + 1` at Nash equilibrium**
([FabrikantLuthraManevaPapadimitriouShenker2003]; [TardosWexler2007], Theorem 19.5,
p. 492). -/
theorem IsPureNash.diam_le_two_mul_sqrt_add_one {α : ℝ} (hα₀ : 0 ≤ α) {s : Profile V}
    (hs : IsPureNash α s) :
    ((formedGraph s).diam : ℝ) ≤ 2 * Real.sqrt α + 1 :=
  (hs.diam_le_sqrt_four_mul_add_one hα₀).trans (sqrt_four_mul_add_one_le_two_mul_sqrt_add_one hα₀)

/-- **`O(√α)` Price of Anarchy** ([FabrikantLuthraManevaPapadimitriouShenker2003];
[TardosWexler2007], Theorem 19.5, p. 492): for every `0 ≤ α`, pure Nash equilibrium `s`, and
profile `s'`, `socialECost α s ≤ (6√α + 3) * socialECost α s'`. -/
theorem IsPureNash.socialECost_le_six_mul_sqrt_add_three_mul {α : ℝ} (hα₀ : 0 ≤ α)
    {s : Profile V} (hs : IsPureNash α s) (s' : Profile V) :
    socialECost α s ≤ ENNReal.ofReal (6 * Real.sqrt α + 3) * socialECost α s' := by
  rw [hs.socialECost_eq_networkECost hα₀]
  exact (networkECost_le_six_mul_sqrt_add_three_mul hα₀ hα₀ hs.preconnected
    (hs.le_deleteEdges_dist_diff hα₀)
    (fun u v _ _ => Or.inl <| by
      simpa only [formedGraph_addLink, sum_sub_distrib] using
        sum_dist_sub_addLink_le hα₀ hs u v univ)
    (formedGraph s')).trans (mul_le_mul_right (networkECost_formedGraph_le α hα₀ s') _)

/-! ### Theorem 19.6: Diameter `≤ 4α / √n + 9` and `O(1 + α / √n)` Price of Anarchy -/

omit [DecidableEq V] in
/-- **General graph-level diameter bound `4α / √n + 9`**
([AlbersEiltsEvenDarMansourRoditty2006]; [TardosWexler2007], Theorem 19.6, pp. 493–494): every
preconnected graph `G` on `n = Fintype.card V` vertices with `0 ≤ α` such that no single-edge
addition `G ⊔ fromEdgeSet {s(x, y)}` (`x ≠ y`) reduces `x`'s total distance sum by more than `α`
has diameter at most `4α / √n + 9`. -/
theorem diam_le_four_mul_div_sqrt_card_add_nine_of_addEdge_le {α : ℝ} (hα₀ : 0 ≤ α)
    {G : SimpleGraph V} (hc : G.Preconnected)
    (hadd : ∀ ⦃x y : V⦄, x ≠ y →
      (∑ w : V, (G.dist x w : ℝ)) -
        ∑ w : V, ((G ⊔ fromEdgeSet {s(x, y)}).dist x w : ℝ) ≤ α) :
    (G.diam : ℝ) ≤ 4 * α / Real.sqrt (Fintype.card V) + 9 := by
  classical
  let d := G.diam
  by_cases hd9 : d ≤ 9
  · have hnn : 0 ≤ 4 * α / Real.sqrt (Fintype.card V) := by positivity
    cast_linarith only [hd9, hnn]
  · have : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
    have hconn : G.Connected := ⟨hc⟩
    obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam
    have huv : u ≠ v := fun h => by rw [h, SimpleGraph.dist_self] at huv_dist; omega
    let d' := (d - 1) / 4
    let B : Finset V := univ.filter fun w => G.dist u w ≤ d'
    have hB_pos : 1 ≤ #B := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, by simp⟩⟩
    have hB_α_nat : ((#B * (d - 2 * d' - 1) : ℕ) : ℝ) ≤ α :=
      card_mul_le_of_dist_savings le_sup_left (hc v) (hadd huv.symm) fun w hw => by
        have hduw : G.dist u w ≤ d' := (mem_filter.mp hw).2
        have htri : G.dist v u ≤ G.dist v w + G.dist u w := by
          rw [dist_comm (u := u)]; exact hconn.dist_triangle
        have hdvw : d - d' ≤ G.dist v w := by
          rw [SimpleGraph.dist_comm, huv_dist] at htri; omega
        have hdvw_vu : (G ⊔ fromEdgeSet {s(v, u)}).dist v w ≤ 1 + d' := by
          rw [dist_sup_fromEdgeSet_singleton (hc v w) (hc u w) huv.symm]
          exact (min_le_right _ _).trans (by omega)
        omega
    have hd_sub_B : ((d : ℝ) - 1) * (#B : ℝ) ≤ 2 * α := by
      cast_nlinarith only [hB_α_nat, show d - 1 ≤ 2 * (d - 2 * d' - 1) by omega,
        Nat.sub_add_cancel (by omega : 1 ≤ d)]
    let p_of : ∀ t : V, G.Walk u t := fun t => (hconn.exists_walk_length_eq_dist u t).choose
    have hp_len : ∀ t : V, (p_of t).length = G.dist u t :=
      fun t => (hconn.exists_walk_length_eq_dist u t).choose_spec
    let exitVert : V → V := fun t => (p_of t).getVert d'
    have hexit_prop : ∀ t ∈ Bᶜ,
        exitVert t ∈ B ∧ u ≠ exitVert t ∧ G.dist (exitVert t) t ≤ G.dist u t - d' := by
      intro t ht
      simp only [B, mem_compl, mem_filter, mem_univ, true_and, not_le] at ht
      obtain ⟨hdu, hdt⟩ :=
        dist_getVert_of_shortest hconn (p_of t) (hp_len t) (m := d') (by rw [hp_len t]; omega)
      refine ⟨mem_filter.mpr ⟨mem_univ _, hdu.le⟩, fun hueq => ?_, hp_len t ▸ hdt.le⟩
      change G.dist u (exitVert t) = d' at hdu
      rw [← hueq, SimpleGraph.dist_self] at hdu
      omega
    have hfiber_le : ∀ w ∈ B,
        ((d' - 1 : ℕ) : ℝ) * (#(Bᶜ.filter fun t => exitVert t = w) : ℝ) ≤ α := by
      intro w _
      let Aw := Bᶜ.filter fun t => exitVert t = w
      change ((d' - 1 : ℕ) : ℝ) * (#Aw : ℝ) ≤ α
      by_cases hAw : Aw = ∅
      · rw [hAw, card_empty, Nat.cast_zero, mul_zero]; exact hα₀
      · obtain ⟨t₀, ht₀⟩ := ne_empty_iff_nonempty.mp hAw
        obtain ⟨ht₀_compl, htw₀⟩ := mem_filter.mp ht₀
        have huw : u ≠ w := htw₀ ▸ (hexit_prop t₀ ht₀_compl).2.1
        have hAw_α : ((#Aw * (d' - 1) : ℕ) : ℝ) ≤ α :=
          card_mul_le_of_dist_savings le_sup_left (hc u) (hadd huw) fun t ht => by
            obtain ⟨ht_compl, htw⟩ := mem_filter.mp ht
            have hgt : d' < G.dist u t := by
              simpa only [B, mem_compl, mem_filter, mem_univ, true_and, not_le] using ht_compl
            have hdut_uw : (G ⊔ fromEdgeSet {s(u, w)}).dist u t ≤ 1 + (G.dist u t - d') := by
              rw [dist_sup_fromEdgeSet_singleton (hc u t) (hc w t) huw]
              exact (min_le_right _ _).trans
                (Nat.add_le_add_left (htw ▸ (hexit_prop t ht_compl).2.2) 1)
            omega
        cast_linarith only [hAw_α]
    have hcompl_ineq : ((d' - 1 : ℕ) : ℝ) * (#Bᶜ : ℝ) ≤ α * (#B : ℝ) := by
      calc ((d' - 1 : ℕ) : ℝ) * (#Bᶜ : ℝ)
          = ∑ w ∈ B, ((d' - 1 : ℕ) : ℝ) * (#(Bᶜ.filter fun t => exitVert t = w) : ℝ) := by
            rw [← mul_sum, ← Nat.cast_sum,
              ← card_eq_sum_card_fiberwise fun t ht => (hexit_prop t ht).1]
        _ ≤ ∑ _w ∈ B, α := sum_le_sum hfiber_le
        _ = α * (#B : ℝ) := by simp only [sum_const, nsmul_eq_mul]; ring
    have h4_le_d : 4 * ((d' - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      cast_linarith only [show 4 * (d' - 1) + 1 ≤ d by omega]
    have hn_le_2αB : ((d' - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤ 2 * α * (#B : ℝ) := by
      cast_nlinarith only [hα₀, hcompl_ineq, hd_sub_B, h4_le_d, card_add_card_compl B,
        show 1 ≤ d' - 1 by omega, hB_pos]
    have hsq_ineq : (Fintype.card V : ℝ) * ((d' - 1 : ℕ) : ℝ) ^ 2 ≤ α ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hn_le_2αB
        (by cast_linarith only [show 1 ≤ d by omega] : 0 ≤ (d : ℝ) - 1)
      have h2 := mul_le_mul_of_nonneg_right h4_le_d
        (by positivity : 0 ≤ ((d' - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ))
      cast_nlinarith only [hα₀, h1, h2, hd_sub_B, hB_pos]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd'1_le : ((d' - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card V) ≤ α := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((d' - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card V)),
        ← Real.sqrt_sq hα₀]
      exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith)
    have hd'1_div : ((d' - 1 : ℕ) : ℝ) ≤ α / Real.sqrt (Fintype.card V) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)).mpr hd'1_le
    change (d : ℝ) ≤ 4 * α / Real.sqrt (Fintype.card V) + 9
    rw [mul_div_assoc]
    cast_linarith only [hd'1_div, show d ≤ 4 * (d' - 1) + 8 by omega]

/-- **Diameter bound `4α / √n + 9` at Nash equilibrium**
([AlbersEiltsEvenDarMansourRoditty2006]; [TardosWexler2007], Theorem 19.6, pp. 493–494): every pure
Nash equilibrium for `0 ≤ α` on `n = Fintype.card V` players has diameter at most `4α / √n + 9`. -/
theorem IsPureNash.diam_le_four_mul_div_sqrt_card_add_nine {α : ℝ} (hα₀ : 0 ≤ α)
    {s : Profile V} (hs : IsPureNash α s) :
    ((formedGraph s).diam : ℝ) ≤ 4 * α / Real.sqrt (Fintype.card V) + 9 :=
  diam_le_four_mul_div_sqrt_card_add_nine_of_addEdge_le hα₀ hs.preconnected fun x y _ => by
    simpa only [formedGraph_addLink, sum_sub_distrib] using sum_dist_sub_addLink_le hα₀ hs x y univ

/-- **`O(1 + α / √n)` Price of Anarchy** ([AlbersEiltsEvenDarMansourRoditty2006];
[TardosWexler2007], Theorem 19.6, pp. 493–494): every pure Nash equilibrium `s` for `0 ≤ α` on
`n = Fintype.card V` players has `socialECost α s ≤ (12α / √n + 27) * socialECost α s'`. -/
theorem IsPureNash.socialECost_le_twelve_mul_div_sqrt_card_add_twenty_seven_mul {α : ℝ}
    (hα₀ : 0 ≤ α) {s : Profile V} (hs : IsPureNash α s) (s' : Profile V) :
    socialECost α s ≤
      ENNReal.ofReal (12 * α / Real.sqrt (Fintype.card V) + 27) * socialECost α s' := by
  have hB : 3 * ((formedGraph s).diam : ℝ) ≤ 12 * α / Real.sqrt (Fintype.card V) + 27 :=
    calc 3 * ((formedGraph s).diam : ℝ)
        ≤ 3 * (4 * α / Real.sqrt (Fintype.card V) + 9) :=
          mul_le_mul_of_nonneg_left (hs.diam_le_four_mul_div_sqrt_card_add_nine hα₀) (by norm_num)
      _ = 12 * α / Real.sqrt (Fintype.card V) + 27 := by ring
  have h3d : (((3 * (formedGraph s).diam : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal (12 * α / Real.sqrt (Fintype.card V) + 27) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by cast_linarith only [hB])
  exact (hs.socialECost_le_three_mul_diam_mul hα₀ s').trans (by gcongr)

end PureNash

end Cslib.GameTheory.LocalConnection
