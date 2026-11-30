/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.NetworkFormation.FairConnection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Algorithms.Lean.Euler.Circuit
import CslibFrontier.Algorithms.Lean.SteinerTree.Metric
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General network cost-sharing schemes, nonoblivious `PoA ≤ 2`, and substantial moves

Formalizes the general cost-sharing framework and results of [TardosWexler2007], Section 19.3.5
(Theorem 19.15, p. 501) and Exercises 19.10 and 19.12 (p. 514):

1. **General network cost-sharing games (Section 19.3.5, p. 501):** a `NetworkCostSharingGame`
   equips resource sets `resources : ∀ i, S i → Finset E` and fixed costs `edgeCost : E → ℝ` with
   a per-edge cost-sharing method `share e i U` (`ξ_e(i, S_e)`), classified by nonnegativity
   (`IsNonneg`), fairness (`IsFair`: non-users pay `0`), and budget-balance (`IsBudgetBalanced`:
   user shares on every used edge sum to `edgeCost e`). Under budget-balance, the social cost
   equals the total cost of all used edges (`socialCost_eq_sum_formedEdges`).
2. **Nonoblivious single-sink `PoA ≤ 2` (Theorem 19.15, p. 501):** on any finite undirected
   single-sink network with nonnegative edge costs `edgeCost : Sym2 V → ℝ` and reachable sources,
   the Prim-ordered priority scheme (`priorityShare`) is nonnegative, fair, and budget-balanced,
   always admits a pure Nash equilibrium (`exists_isPureNash_priority`), and ensures that **every**
   pure Nash equilibrium has social cost at most `2 * ∑ e ∈ F, edgeCost e` for every centralized
   Steiner edge set `F` connecting all sources to the common sink (hence `PoA ≤ 2` against all
   strategy profiles as well, `exists_nonoblivious_costSharing_poa_le_two`). The proof pairs the
   cut-MOE optimality theorem `SimpleGraph.IsMST.exists_sup_edge_of_isMOE` with Hierholzer Euler
   circuit shortcutting (`Cslib.Algorithms.Lean.Euler.isEulerCircuit_eulerCircuit`).
3. **Weighted proportional cost sharing has no exact potential (Exercise 19.10, p. 514):**
   `weightedProportionalShare` (`c_e w_i / ∑_{j ∈ S_e} w_j`) is nonnegative, fair, and
   budget-balanced for positive weights, yet fails to admit an exact potential function already on
   two players (`w = (1, 2)`) and two unit-cost parallel links
   (`not_exists_isExactPotential_weightedProportional`).
4. **Substantial best-response moves in potential games (Exercise 19.12, p. 514):**
   * **Part (a) (`substantial_steps_le_div_mul_log`, `fairConnection_substantial_steps_le`):**
     any sequence of `t` moves each decreasing a positive potential `Φ ∈ [Φ_min, Φ_max]` by at
     least an `ε / k` fraction (`Φ s' ≤ (1 - ε / k) * Φ s`) has length at most
     `(k / ε) * Real.log (Φ_max / Φ_min)`. Specialized to a `FairConnectionGame` with edge costs
     in `[c_min, c_max]` (`0 < c_min`), this gives `(k / ε) * log(H_k · |E| · c_max / c_min)`,
     polynomial in `k` and the bit-length of costs for any fixed constant `ε > 0`. (Note that
     as `ε → 0`, geometric decay at factor `1 - ε / k` yields `1 / ε` rather than the book's
     printed `log(ε⁻¹)` dependence.)
   * **Part (b) (`exists_no_substantial_move_cost_ratio_gt`):** for every `ε > 0` and arbitrarily
     large factor `R > 0`, there is a two-player `FairConnectionGame` and profile `s` with no
     `(ε / 2)`-substantial move where player `1` can unilaterally reduce its own cost by a factor
     exceeding `R`.

## Main definitions

* `Cslib.GameTheory.NetworkCostSharingGame`: general network cost-sharing game with edge costs and
  shares.
* `NetworkCostSharingGame.IsNonneg`, `NetworkCostSharingGame.IsFair`,
  `NetworkCostSharingGame.IsBudgetBalanced`: Section 19.3.5 axioms.
* `Cslib.GameTheory.priorityShare`: ordered-priority cost-sharing rule charging the full edge cost
  to its minimum-index user.
* `Cslib.GameTheory.weightedProportionalShare`: weighted proportional cost-sharing rule
  `c_e w_i / ∑_{j ∈ S_e} w_j`.
* `Cslib.GameTheory.IsSubstantialStep`: unilateral improvement decreasing a potential by at least
  a `δ` fraction.

## Main results

* `NetworkCostSharingGame.socialCost_eq_sum_formedEdges`: budget-balance makes social cost equal
  the sum of used edge costs.
* `Cslib.GameTheory.exists_nonoblivious_costSharing_poa_le_two` ([TardosWexler2007],
  Theorem 19.15, p. 501): existence of a nonnegative, fair, budget-balanced nonoblivious
  cost-sharing scheme on any undirected single-sink network with pure-NE existence and `PoA ≤ 2`
  against all strategy profiles and centralized Steiner subgraphs.
* `Cslib.GameTheory.not_exists_isExactPotential_weightedProportional` ([TardosWexler2007],
  Exercise 19.10, p. 514): weighted proportional cost sharing does not in general admit an exact
  potential function.
* `Cslib.GameTheory.substantial_steps_le_div_mul_log`,
  `Cslib.GameTheory.fairConnection_substantial_steps_le`,
  `Cslib.GameTheory.exists_no_substantial_move_cost_ratio_gt` ([TardosWexler2007],
  Exercise 19.12(a)–(b), p. 514).

## References

* [TardosWexler2007]
-/

public section

namespace Cslib.GameTheory

open Finset SimpleGraph Cslib.Algorithms.Lean.Euler

/-! ### Section 19.3.5: General cost-sharing games -/

/-- A **general network cost-sharing game** ([TardosWexler2007], Section 19.3.5, p. 501): each
player `i : ι` selects a strategy `a : S i` using resource set `resources i a : Finset E`, each
edge `e : E` has fixed cost `edgeCost e`, and `share e i U` (`ξ_e(i, U)`) specifies player `i`'s
cost share for edge `e` when the set of users of `e` is `U : Finset ι`. -/
structure NetworkCostSharingGame (ι : Type*) (S : ι → Type*) (E : Type*) where
  /-- Resources (edges) used by player `i` under strategy `a`. -/
  resources : ∀ i, S i → Finset E
  /-- Fixed construction cost `c_e` of edge `e`. -/
  edgeCost : E → ℝ
  /-- Cost-sharing method `ξ_e(i, S_e)` assigning player `i`'s share on edge `e`. -/
  share : E → ι → Finset ι → ℝ

namespace NetworkCostSharingGame

section Basic

variable {ι : Type*} {S : ι → Type*} {E : Type*} (G : NetworkCostSharingGame ι S E)

/-- Nonnegativity of cost shares (`ξ_e(i, S_e) ≥ 0`). -/
@[expose] def IsNonneg : Prop :=
  ∀ e i U, 0 ≤ G.share e i U

/-- **Fairness** ([TardosWexler2007], Section 19.3.5, p. 501): players not using edge `e` pay `0`.
-/
@[expose] def IsFair : Prop :=
  ∀ e i U, i ∉ U → G.share e i U = 0

/-- **Budget-balance** ([TardosWexler2007], Section 19.3.5, p. 501): the shares on every used edge
sum to the edge cost `c_e`. -/
@[expose] def IsBudgetBalanced : Prop :=
  ∀ e (U : Finset ι), U.Nonempty → ∑ i ∈ U, G.share e i U = G.edgeCost e

/-- Set `S_e` of players whose chosen strategies contain resource `e` at profile `s`. -/
@[expose] def users [Fintype ι] [DecidableEq E] (s : ∀ i, S i) (e : E) : Finset ι :=
  Finset.univ.filter fun j => e ∈ G.resources j (s j)

/-- Union of resources used by at least one player at profile `s`. -/
@[expose] def formedEdges [Fintype ι] [DecidableEq E] (s : ∀ i, S i) : Finset E :=
  Finset.univ.biUnion fun i => G.resources i (s i)

/-- Strategic cost-minimization game induced by `G`: player `i` pays the sum of its edge shares. -/
def toCostGame [Fintype ι] [DecidableEq E] : CostGame ι S where
  cost i s := ∑ e ∈ G.resources i (s i), G.share e i (G.users s e)

@[simp]
theorem toCostGame_cost [Fintype ι] [DecidableEq E] (i : ι) (s : ∀ j, S j) :
    G.toCostGame.cost i s = ∑ e ∈ G.resources i (s i), G.share e i (G.users s e) := by
  unfold toCostGame; rfl

/-- Under budget-balance, the social cost of a profile `s` equals the total cost of the formed
subnetwork `∑ e ∈ formedEdges s, edgeCost e`. -/
theorem socialCost_eq_sum_formedEdges [Fintype ι] [DecidableEq E]
    (hbb : G.IsBudgetBalanced) (s : ∀ i, S i) :
    G.toCostGame.socialCost s = ∑ e ∈ G.formedEdges s, G.edgeCost e := by
  classical
  set U := G.formedEdges s
  have hpad : ∀ i ∈ (Finset.univ : Finset ι),
      G.toCostGame.cost i s =
        ∑ e ∈ U, if e ∈ G.resources i (s i) then G.share e i (G.users s e) else 0 := fun i _ => by
    rw [toCostGame_cost, Finset.sum_ite_mem]
    have hsub : G.resources i (s i) ⊆ U :=
      Finset.subset_biUnion_of_mem (fun j => G.resources j (s j)) (Finset.mem_univ i)
    rw [Finset.inter_eq_right.mpr hsub]
  rw [CostGame.socialCost, Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_biUnion.mp he
  have hne : (G.users s e).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [← Finset.sum_filter]
  exact hbb e (G.users s e) hne

end Basic

end NetworkCostSharingGame

/-! ### Priority cost-sharing scheme and Theorem 19.15 (nonoblivious `PoA ≤ 2`) -/

section PriorityAndTheorem1915

/-- **Ordered-priority cost-sharing method** ([TardosWexler2007], Proof of Theorem 19.15, p. 501):
given a linear ordering `order : Fin (Fintype.card ι) ≃ ι` of players, the player in `U` with
minimum index `order.symm i` pays the full edge cost `edgeCost e`, while all other players pay `0`.
-/
noncomputable def priorityShare {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) (edgeCost : E → ℝ) (e : E) (i : ι) (U : Finset ι) : ℝ :=
  if i ∈ U ∧ ∀ j ∈ U, order.symm i ≤ order.symm j then edgeCost e else 0

theorem priorityShare_nonneg {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) {edgeCost : E → ℝ} (hc : ∀ e, 0 ≤ edgeCost e)
    (e : E) (i : ι) (U : Finset ι) :
    0 ≤ priorityShare order edgeCost e i U := by
  unfold priorityShare
  split_ifs
  · exact hc e
  · exact le_rfl

theorem priorityShare_fair {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) (edgeCost : E → ℝ) (e : E) (i : ι) (U : Finset ι)
    (hi : i ∉ U) :
    priorityShare order edgeCost e i U = 0 := by
  unfold priorityShare
  simp only [hi, false_and, ↓reduceIte]

theorem priorityShare_budgetBalanced {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (order : Fin (Fintype.card ι) ≃ ι) (edgeCost : E → ℝ) (e : E) (U : Finset ι)
    (hU : U.Nonempty) :
    ∑ i ∈ U, priorityShare order edgeCost e i U = edgeCost e := by
  obtain ⟨i₀, hi₀U, hi₀min⟩ := U.exists_min_image order.symm hU
  rw [Finset.sum_eq_single_of_mem i₀ hi₀U]
  · unfold priorityShare
    split_ifs with h
    · rfl
    · exact absurd ⟨hi₀U, hi₀min⟩ h
  · intro i hiU hne
    have hnot : ¬ ∀ j ∈ U, order.symm i ≤ order.symm j := fun hall =>
      hne (order.symm.injective (le_antisymm (hall i₀ hi₀U) (hi₀min i hiU)))
    simp only [priorityShare, hiU, true_and, hnot, ↓reduceIte]

/-- Player `order j`'s cost under `priorityShare` depends only on the strategies of earlier players
`{order r | r < j}`. -/
private theorem priorityShare_eq_ite_earlier {ι : Type*} {S : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (resources : ∀ i, S i → Finset E) (edgeCost : E → ℝ)
    (order : Fin (Fintype.card ι) ≃ ι) (s : ∀ i, S i) (j : Fin (Fintype.card ι)) (e : E)
    (he : e ∈ resources (order j) (s (order j))) :
    priorityShare order edgeCost e (order j)
      ((NetworkCostSharingGame.mk resources edgeCost (priorityShare order edgeCost)).users s e) =
      if ∃ r : Fin (Fintype.card ι), r < j ∧ e ∈ resources (order r) (s (order r))
      then 0 else edgeCost e := by
  unfold priorityShare NetworkCostSharingGame.users
  have hmem : order j ∈ Finset.univ.filter fun i => e ∈ resources i (s i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  by_cases hex : ∃ r : Fin (Fintype.card ι), r < j ∧ e ∈ resources (order r) (s (order r))
  · have ⟨r, hrlt, hre⟩ := hex
    have hnot : ¬ ∀ i ∈ Finset.univ.filter (fun i => e ∈ resources i (s i)),
        order.symm (order j) ≤ order.symm i := fun hall => by
      have hle := hall (order r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩)
      simp only [Equiv.symm_apply_apply] at hle
      exact not_le_of_gt hrlt hle
    split_ifs with h1
    · exact absurd h1.2 hnot
    · rfl
  · have hall : ∀ i ∈ Finset.univ.filter (fun i => e ∈ resources i (s i)),
        order.symm (order j) ≤ order.symm i := by
      intro i hi
      have hie : e ∈ resources i (s i) := (Finset.mem_filter.mp hi).2
      simp only [Equiv.symm_apply_apply]
      by_contra hgt
      push Not at hgt
      have hmem_r : e ∈ resources (order (order.symm i)) (s (order (order.symm i))) := by
        have htrans : ∀ k, order (order.symm i) = k → e ∈ resources k (s k) →
            e ∈ resources (order (order.symm i)) (s (order (order.symm i))) := by
          rintro _ rfl h; exact h
        exact htrans i (order.apply_symm_apply i) hie
      exact hex ⟨order.symm i, hgt, hmem_r⟩
    split_ifs with h1
    · rfl
    · exact absurd ⟨hmem, hall⟩ h1

/-- Every finite nonempty priority cost-sharing game admits a pure Nash equilibrium, constructed
sequentially in priority order `0, 1, ..., k - 1`. -/
theorem exists_isPureNash_priority {ι : Type*} {S : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (resources : ∀ i, S i → Finset E) (edgeCost : E → ℝ)
    (order : Fin (Fintype.card ι) ≃ ι) :
    ∃ s : ∀ i, S i,
      (NetworkCostSharingGame.mk resources edgeCost
        (priorityShare order edgeCost)).toCostGame.IsPureNash s := by
  let CG : NetworkCostSharingGame ι S E := ⟨resources, edgeCost, priorityShare order edgeCost⟩
  -- Build a profile sequentially so players `order r` (`r < m`) play best responses to earlier
  -- players.
  have hbuild : ∀ m : ℕ, m ≤ Fintype.card ι →
      ∃ s : ∀ i, S i, ∀ (j : Fin (Fintype.card ι)), j.val < m →
        ∀ a : S (order j),
          CG.toCostGame.cost (order j) s ≤
            CG.toCostGame.cost (order j) (Function.update s (order j) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i => Classical.arbitrary (S i), fun _ hj => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, hs⟩ := ih (by omega)
      let jm : Fin (Fintype.card ι) := ⟨m, hm⟩
      obtain ⟨a_best, ha_best⟩ :=
        Finite.exists_min fun a : S (order jm) =>
          CG.toCostGame.cost (order jm) (Function.update s (order jm) a)
      let s' := Function.update s (order jm) a_best
      have hcost_early : ∀ (j : Fin (Fintype.card ι)), j.val < m →
          ∀ (a : S (order j)),
            CG.toCostGame.cost (order j) (Function.update s' (order j) a) =
              CG.toCostGame.cost (order j) (Function.update s (order j) a) := by
        intro j hj a
        simp only [CG, NetworkCostSharingGame.toCostGame_cost, Function.update_self]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 := priorityShare_eq_ite_earlier resources edgeCost order
          (Function.update s' (order j) a) j e (by simpa only [Function.update_self] using he)
        have h2 := priorityShare_eq_ite_earlier resources edgeCost order
          (Function.update s (order j) a) j e (by simpa only [Function.update_self] using he)
        rw [h1, h2]
        have heq_ex :
            (∃ r, r < j ∧ e ∈ resources (order r) (Function.update s' (order j) a (order r))) ↔
            (∃ r, r < j ∧ e ∈ resources (order r) (Function.update s (order j) a (order r))) := by
          refine exists_congr fun r => and_congr_right fun hrj => ?_
          have hne_j : order r ≠ order j := fun h => (ne_of_lt hrj) (order.injective h)
          have hne_m : order r ≠ order jm := fun h => by
            have := congrArg Fin.val (order.injective h)
            dsimp only [jm] at this; omega
          simp only [s', Function.update_of_ne hne_j, Function.update_of_ne hne_m]
        simp only [heq_ex]
      refine ⟨s', fun j hj a => ?_⟩
      by_cases hjm : j.val < m
      · have hs'j : s' (order j) = s (order j) := by
          have hne : order j ≠ order jm := fun h => by
            have := congrArg Fin.val (order.injective h)
            dsimp only [jm] at this; omega
          simp only [s', Function.update_of_ne hne]
        calc CG.toCostGame.cost (order j) s'
            = CG.toCostGame.cost (order j) (Function.update s' (order j) (s' (order j))) := by
              rw [Function.update_eq_self]
          _ = CG.toCostGame.cost (order j) (Function.update s (order j) (s (order j))) := by
              rw [hs'j, hcost_early j hjm]
          _ = CG.toCostGame.cost (order j) s := by rw [Function.update_eq_self]
          _ ≤ CG.toCostGame.cost (order j) (Function.update s (order j) a) := hs j hjm a
          _ = CG.toCostGame.cost (order j) (Function.update s' (order j) a) :=
              (hcost_early j hjm a).symm
      · have hjeq : j = jm := Fin.ext (by dsimp only [jm]; omega)
        subst hjeq
        have hupd : Function.update s' (order jm) a = Function.update s (order jm) a :=
          Function.update_idem a_best a s
        rw [hupd]
        exact ha_best a
  obtain ⟨s, hs⟩ := hbuild (Fintype.card ι) le_rfl
  refine ⟨s, fun i a => ?_⟩
  have hgoal : ∀ (j : Fin (Fintype.card ι)) (k : ι), order j = k → ∀ b : S k,
      CG.toCostGame.cost k s ≤ CG.toCostGame.cost k (Function.update s k b) := by
    rintro j _ rfl b
    exact hs j j.isLt b
  exact hgoal (order.symm i) i (order.apply_symm_apply i) a

/-! #### Metric completion, Prim ordering, and Steiner 2-approximation over `ℝ` -/

section SingleSinkSteiner

variable {V : Type*}

/-- Total weight of a walk `p` in `G` under edge costs `edgeCost : Sym2 V → ℝ`. -/
private def walkCost {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map edgeCost).sum

private theorem walkCost_nonneg {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (p : G.Walk u v) :
    0 ≤ walkCost edgeCost p :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hc e

private theorem walkCost_append {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkCost edgeCost (p.append q) = walkCost edgeCost p + walkCost edgeCost q := by
  simp only [walkCost, Walk.edges_append, List.map_append, List.sum_append]

private theorem walkCost_reverse {G : SimpleGraph V} (edgeCost : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) :
    walkCost edgeCost p.reverse = walkCost edgeCost p := by
  simp only [walkCost, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

private theorem sum_toFinset_le_list_sum {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (l : List α) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hf a]
    · rw [Finset.sum_insert ha]
      linarith

private theorem walkCost_toPath_le [DecidableEq V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (p : G.Walk u v) :
    walkCost edgeCost p.toPath.val ≤ walkCost edgeCost p := by
  have hsub : p.toPath.val.edges.toFinset ⊆ p.edges.toFinset := fun e he =>
    List.mem_toFinset.mpr (p.edges_toPath_subset_edges (List.mem_toFinset.mp he))
  have hnodup : p.toPath.val.edges.Nodup := p.toPath.property.edges_nodup
  have heq : walkCost edgeCost p.toPath.val = ∑ e ∈ p.toPath.val.edges.toFinset, edgeCost e := by
    rw [walkCost, List.sum_toFinset _ hnodup]
  rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hc e).trans
    (sum_toFinset_le_list_sum hc p.edges)

private theorem finite_simpleGraph_path [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) :=
  have := Fintype.ofFinite V
  Finite.of_injective
    (fun p : G.Path u v => (⟨p.val.support, p.property.support_nodup⟩ : {l : List V // l.Nodup}))
    fun _ _ h => Subtype.ext (Walk.support_injective
      (congrArg (Subtype.val : {l : List V // l.Nodup} → List V) h))

/-- A minimum-cost simple path between reachable vertices `u` and `v` in `G`. -/
private noncomputable def shortestPath [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    {u v : V} (hr : G.Reachable u v) : G.Path u v :=
  haveI : Finite (G.Path u v) := finite_simpleGraph_path G u v
  haveI : Nonempty (G.Path u v) := let ⟨p, hp⟩ := hr.exists_isPath; ⟨⟨p, hp⟩⟩
  (Finite.exists_min fun p : G.Path u v => walkCost edgeCost p.val).choose

private theorem walkCost_shortestPath_le [Finite V] (G : SimpleGraph V) {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (hr : G.Reachable u v) (w : G.Walk u v) :
    walkCost edgeCost (shortestPath G edgeCost hr).val ≤ walkCost edgeCost w := by
  classical
  have : Finite (G.Path u v) := finite_simpleGraph_path G u v
  have : Nonempty (G.Path u v) := let ⟨p, hp⟩ := hr.exists_isPath; ⟨⟨p, hp⟩⟩
  have hmin := (Finite.exists_min fun p : G.Path u v => walkCost edgeCost p.val).choose_spec
  exact (hmin w.toPath).trans (walkCost_toPath_le hc w)

/-- Shortest-path metric completion distance `δ(u, v)` in `(G, edgeCost)` (`0` when unreachable). -/
private noncomputable def graphDist [Finite V] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ)
    (u v : V) : ℝ :=
  open scoped Classical in
  if hr : G.Reachable u v then walkCost edgeCost (shortestPath G edgeCost hr).val else 0

private theorem graphDist_nonneg [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u v : V) : 0 ≤ graphDist G edgeCost u v := by
  unfold graphDist
  split_ifs with hr
  · exact walkCost_nonneg hc _
  · exact le_rfl

private theorem graphDist_self [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u : V) : graphDist G edgeCost u u = 0 := by
  unfold graphDist
  rw [dite_eq_left Reachable.rfl]
  exact le_antisymm (walkCost_shortestPath_le G hc Reachable.rfl Walk.nil) (walkCost_nonneg hc _)

private theorem graphDist_symm [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) (u v : V) :
    graphDist G edgeCost u v = graphDist G edgeCost v u := by
  unfold graphDist
  by_cases hr : G.Reachable u v
  · rw [dite_eq_left hr, dite_eq_left hr.symm]
    exact le_antisymm
      ((walkCost_shortestPath_le G hc hr (shortestPath G edgeCost hr.symm).val.reverse).trans_eq
        (walkCost_reverse edgeCost _))
      ((walkCost_shortestPath_le G hc hr.symm (shortestPath G edgeCost hr).val.reverse).trans_eq
        (walkCost_reverse edgeCost _))
  · have hr' : ¬ G.Reachable v u := fun h => hr h.symm
    rw [dite_eq_right hr, dite_eq_right hr']

private theorem graphDist_triangle [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v w : V} (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    graphDist G edgeCost u w ≤ graphDist G edgeCost u v + graphDist G edgeCost v w := by
  have huw : G.Reachable u w := huv.trans hvw
  unfold graphDist
  rw [dite_eq_left huw, dite_eq_left huv, dite_eq_left hvw, ← walkCost_append]
  exact walkCost_shortestPath_le G hc huw _

private theorem graphDist_le_edgeCost [Finite V] {G : SimpleGraph V} {edgeCost : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ edgeCost e) {u v : V} (hadj : G.Adj u v) :
    graphDist G edgeCost u v ≤ edgeCost s(u, v) := by
  unfold graphDist
  rw [dite_eq_left hadj.reachable]
  have h := walkCost_shortestPath_le G hc hadj.reachable (Walk.cons hadj Walk.nil)
  simpa only [walkCost, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using h

/-- Shortcutting a list of vertices in the same connected component does not increase the sum of
consecutive `graphDist` weights. -/
private theorem sum_consecutivePairs_le_of_sublist [Finite V] {G : SimpleGraph V}
    {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e) (sink : V) {l₁ l₂ : List V}
    (hsub : l₁.Sublist l₂) (hreach : ∀ v ∈ l₂, G.Reachable v sink) :
    (l₁.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      (l₂.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
  have haux : ∀ {a : V} {m₁ m₂ : List V}, m₁.Sublist m₂ →
      G.Reachable a sink → (∀ v ∈ m₂, G.Reachable v sink) →
      ((a :: m₁).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
        ((a :: m₂).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
    intro a m₁ m₂ h
    induction h generalizing a with
    | slnil => intro _ _; exact le_rfl
    | @cons m₁ m₂ x _ ih =>
      intro ha hm
      have hx : G.Reachable x sink := hm x List.mem_cons_self
      have hm' : ∀ v ∈ m₂, G.Reachable v sink := fun v hv => hm v (List.mem_cons_of_mem x hv)
      refine (ih ha hm').trans ?_
      cases m₂ with
      | nil =>
        simp only [List.consecutivePairs_singleton, List.consecutivePairs_cons_cons, List.map_nil,
          List.map_cons, List.sum_nil, List.sum_cons, add_zero]
        exact graphDist_nonneg hc a x
      | cons y m₂' =>
        simp only [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
        have hy : G.Reachable y sink := hm' y List.mem_cons_self
        have htri := graphDist_triangle hc (ha.trans hx.symm) (hx.trans hy.symm)
        linarith
    | @cons_cons m₁ m₂ x _ ih =>
      intro ha hm
      have hx : G.Reachable x sink := hm x List.mem_cons_self
      have hm' : ∀ v ∈ m₂, G.Reachable v sink := fun v hv => hm v (List.mem_cons_of_mem x hv)
      simp only [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      linarith [ih hx hm']
  cases l₁ with
  | nil =>
    simp only [List.consecutivePairs_nil, List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun _ hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact graphDist_nonneg hc e.1 e.2
  | cons a l₁' =>
    obtain ⟨p, q, rfl, ha_p, hsub_q⟩ := List.cons_sublist_iff.mp hsub
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha_p
    have hsub_tail : l₁'.Sublist (p₂ ++ q) := hsub_q.trans (List.sublist_append_right p₂ q)
    have hcons : ((a :: l₁').consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
        ((a :: (p₂ ++ q)).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum :=
      haux hsub_tail (hreach a (by simp)) fun v hv => by
        rcases List.mem_append.mp hv with hv | hv
        · exact hreach v (by simp [hv])
        · exact hreach v (by simp [hv])
    have hsplit :
        (((p₁ ++ a :: p₂) ++ q).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum =
        ((p₁ ++ [a]).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum +
          ((a :: (p₂ ++ q)).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
      rw [List.append_assoc, List.cons_append, consecutivePairs_append_cons, List.map_append,
        List.sum_append]
    have hnn : 0 ≤ ((p₁ ++ [a]).consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum :=
      List.sum_nonneg fun _ hx => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        exact graphDist_nonneg hc e.1 e.2
    linarith

/-- Existence of a Prim-ordered bijection `order : Fin (Fintype.card ι) ≃ ι` and parent map
`parent : Fin (Fintype.card ι) → V` such that at each step `j`, `(order j, parent j)` minimizes
`graphDist (source i) v` over all unplaced players `i = order j'` (`j ≤ j'`) and all already
connected terminals `v ∈ {sink} ∪ {source (order r) | r < j}`. -/
private theorem exists_primOrder {ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V) (sink : V) :
    ∃ (order : Fin (Fintype.card ι) ≃ ι) (parent : Fin (Fintype.card ι) → V),
      ∀ j : Fin (Fintype.card ι),
        let Vj : Finset V := insert sink
          ((Finset.univ.filter fun r : Fin (Fintype.card ι) => r < j).image (source ∘ order))
        parent j ∈ Vj ∧
        ∀ j' : Fin (Fintype.card ι), j ≤ j' → ∀ v ∈ Vj,
          graphDist G edgeCost (source (order j)) (parent j) ≤
            graphDist G edgeCost (source (order j')) v := by
  classical
  -- Build a prefix embedding `f : Fin m ↪ ι` and `par : Fin m → V` by induction on `m ≤ card ι`.
  have hprefix : ∀ m : ℕ, m ≤ Fintype.card ι →
      ∃ (f : Fin m ↪ ι) (par : Fin m → V),
        ∀ j : Fin m,
          let Vj : Finset V :=
            insert sink ((Finset.univ.filter fun r : Fin m => r < j).image (source ∘ f))
          par j ∈ Vj ∧
          (∀ j' : Fin m, j ≤ j' → ∀ v ∈ Vj,
            graphDist G edgeCost (source (f j)) (par j) ≤ graphDist G edgeCost (source (f j')) v) ∧
          (∀ i : ι, (∀ r : Fin m, f r ≠ i) → ∀ v ∈ Vj,
            graphDist G edgeCost (source (f j)) (par j) ≤ graphDist G edgeCost (source i) v) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, par, hspec⟩ := ih (by omega)
      let used : Finset ι := Finset.univ.image f
      have hcard_used : used.card = m := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      let rem : Finset ι := Finset.univ \ used
      have hrem_ne : rem.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hcard_used]
        omega
      let Vm : Finset V := insert sink (Finset.univ.image (source ∘ f))
      have hVm_ne : Vm.Nonempty := ⟨sink, Finset.mem_insert_self _ _⟩
      obtain ⟨⟨i_next, v_next⟩, hmem_prod, hmin_prod⟩ :=
        (rem ×ˢ Vm).exists_min_image (fun p : ι × V => graphDist G edgeCost (source p.1) p.2)
          (hrem_ne.product hVm_ne)
      obtain ⟨hi_rem, hv_Vm⟩ := Finset.mem_product.mp hmem_prod
      have hi_fresh : ∀ r : Fin m, f r ≠ i_next := fun r hr =>
        (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      let f' : Fin (m + 1) → ι := Fin.snoc f i_next
      have hf'_inj : Function.Injective f' := by
        intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => rfl
          | cast b' =>
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hi_fresh b' hab.symm)
        | cast a' =>
          cases b using Fin.lastCases with
          | last =>
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hi_fresh a' hab)
          | cast b' =>
            simp only [f', Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (f.injective hab)
      let par' : Fin (m + 1) → V := Fin.snoc par v_next
      refine ⟨⟨f', hf'_inj⟩, par', fun j => ?_⟩
      cases j using Fin.lastCases with
      | last =>
        have hV_eq : insert sink
            ((Finset.univ.filter fun r : Fin (m + 1) => r < Fin.last m).image (source ∘ f')) =
            Vm := by
          ext x
          simp only [Vm, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.comp_apply]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨r, hr, rfl⟩
            obtain ⟨r', rfl⟩ : ∃ r' : Fin m, r'.castSucc = r := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
            exact ⟨r', by simp [f']⟩
          · rintro ⟨r, rfl⟩
            exact ⟨Fin.castSucc r, Fin.castSucc_lt_last r, by simp [f']⟩
        change par' (Fin.last m) ∈ _ ∧ _ ∧ _
        simp only [Function.Embedding.coeFn_mk]
        rw [hV_eq]
        refine ⟨by simpa [par'] using hv_Vm, fun j' hj' v hv => ?_, fun i hi v hv => ?_⟩
        · have : j' = Fin.last m := le_antisymm (Fin.le_last j') hj'
          subst this
          simpa [f', par'] using hmin_prod (i_next, v) (Finset.mem_product.mpr ⟨hi_rem, hv⟩)
        · have hi_rem' : i ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => by
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
            exact hi (Fin.castSucc r) (by simpa [f'] using hr)⟩
          simpa [f', par'] using hmin_prod (i, v) (Finset.mem_product.mpr ⟨hi_rem', hv⟩)
      | cast j₀ =>
        have hV_eq : insert sink
            ((Finset.univ.filter fun r : Fin (m + 1) => r < j₀.castSucc).image (source ∘ f')) =
            insert sink ((Finset.univ.filter fun r : Fin m => r < j₀).image (source ∘ f)) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.comp_apply]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨r, hr, rfl⟩
            obtain ⟨r', rfl⟩ : ∃ r' : Fin m, r'.castSucc = r :=
              ⟨⟨r.val, lt_trans hr j₀.isLt⟩, Fin.ext rfl⟩
            exact ⟨r', hr, by simp [f']⟩
          · rintro ⟨r, hr, rfl⟩
            exact ⟨Fin.castSucc r, hr, by simp [f']⟩
        obtain ⟨hpar_mem, hle_in, hle_out⟩ := hspec j₀
        simp only [Function.Embedding.coeFn_mk]
        rw [hV_eq]
        refine ⟨by simpa [par'] using hpar_mem, fun j' hj' v hv => ?_, fun i hi v hv => ?_⟩
        · cases j' using Fin.lastCases with
          | last =>
            simpa [f', par'] using hle_out i_next hi_fresh v hv
          | cast j'₀ =>
            simpa [f', par'] using hle_in j'₀ hj' v hv
        · have hi_out : ∀ r : Fin m, f r ≠ i := fun r hr =>
            hi (Fin.castSucc r) (by simpa [f'] using hr)
          simpa [f', par'] using hle_out i hi_out v hv
  obtain ⟨f, par, hspec⟩ := hprefix (Fintype.card ι) le_rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩
  let order : Fin (Fintype.card ι) ≃ ι := Equiv.ofBijective f hbij
  refine ⟨order, par, fun j => ?_⟩
  obtain ⟨h1, h2, _⟩ := hspec j
  exact ⟨h1, h2⟩

/-- Prim's greedy sum `∑ j, graphDist (source (order j)) (parent j)` is at most the weight of any
spanning tree on the terminal set `U = {sink} ∪ {source i}`. -/
private theorem primSum_le_mst {ι : Type*} [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e)
    (source : ι → V) (sink : V) (order : Fin (Fintype.card ι) ≃ ι)
    (parent : Fin (Fintype.card ι) → V)
    (hprim : ∀ j : Fin (Fintype.card ι),
      let Vj : Finset V := insert sink
        ((Finset.univ.filter fun r : Fin (Fintype.card ι) => r < j).image (source ∘ order))
      parent j ∈ Vj ∧
      ∀ j' : Fin (Fintype.card ι), j ≤ j' → ∀ v ∈ Vj,
        graphDist G edgeCost (source (order j)) (parent j) ≤
          graphDist G edgeCost (source (order j')) v) :
    let U : Finset V := insert sink (Finset.univ.image source)
    let wU : Sym2 ↥U → ℝ := Sym2.lift ⟨fun a b => graphDist G edgeCost a.val b.val,
      fun a b => graphDist_symm hc a.val b.val⟩
    ∀ T : SimpleGraph ↥U, IsSpanningTree (⊤ : SimpleGraph ↥U) T →
      (∑ j : Fin (Fintype.card ι), graphDist G edgeCost (source (order j)) (parent j)) ≤
        edgeWeightSum T wU := by
  classical
  intro U wU T hT
  have hwU_nonneg : ∀ e : Sym2 ↥U, 0 ≤ wU e := fun e => by
    induction e using Sym2.ind with
    | _ a b => exact graphDist_nonneg (G := G) hc a.val b.val
  have hsinkU : sink ∈ U := Finset.mem_insert_self _ _
  have hsrcU : ∀ i : ι, source i ∈ U := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have : Nonempty ↥U := ⟨⟨sink, hsinkU⟩⟩
  -- Maintain by induction on `m ≤ card ι` a fragment `H ≤ T_mst` inside an MST of `(⊤, wU)` whose
  -- edges lie inside `S_m` and whose weight sum equals `∑_{r < m} primCost r`.
  have hind : ∀ m : ℕ, m ≤ Fintype.card ι →
      let Sm : Finset ↥U := Finset.univ.filter fun u : ↥U =>
        u.val = sink ∨ ∃ r : Fin (Fintype.card ι), r.val < m ∧ source (order r) = u.val
      ∃ (H T_mst : SimpleGraph ↥U),
        IsMST (⊤ : SimpleGraph ↥U) wU T_mst ∧
        H ≤ T_mst ∧
        (∀ ⦃x y : ↥U⦄, H.Adj x y → x ∈ Sm ∧ y ∈ Sm) ∧
        edgeWeightSum H wU =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < m),
            graphDist G edgeCost (source (order r)) (parent r) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨T₀, hT₀⟩ := exists_isMST (connected_top : (⊤ : SimpleGraph ↥U).Connected) wU
      refine ⟨⊥, T₀, hT₀, bot_le, fun _ _ h => False.elim h, ?_⟩
      rw [edgeWeightSum_eq_sum_edgeFinset]
      simp
    | succ m ih =>
      intro hm
      obtain ⟨H, T_mst, hMST, hHT, hHSm, hHsum⟩ := ih (by omega)
      let jm : Fin (Fintype.card ι) := ⟨m, hm⟩
      let Sm : Finset ↥U := Finset.univ.filter fun u : ↥U =>
        u.val = sink ∨ ∃ r : Fin (Fintype.card ι), r.val < m ∧ source (order r) = u.val
      let Sm' : Finset ↥U := Finset.univ.filter fun u : ↥U =>
        u.val = sink ∨ ∃ r : Fin (Fintype.card ι), r.val < m + 1 ∧ source (order r) = u.val
      have hSm_sub : Sm ⊆ Sm' := by
        intro u hu
        simp only [Sm, Sm', Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.imp id fun ⟨r, hr, heq⟩ => ⟨r, by omega, heq⟩
      have hfilt_eq : Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < m + 1) =
          insert jm (Finset.univ.filter fun r : Fin (Fintype.card ι) => r.val < m) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
        omega
      have hjm_not : jm ∉ Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < m) := by
        simp [jm]
      have hVm_iff : ∀ u : ↥U, u ∈ Sm ↔
          u.val ∈ insert sink ((Finset.univ.filter
            fun r : Fin (Fintype.card ι) => r < jm).image (source ∘ order)) := by
        intro u
        simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Function.comp_apply, Fin.lt_def, jm]
      obtain ⟨hpar_mem, hpar_min⟩ := hprim jm
      have hparU : parent jm ∈ U := by
        rcases Finset.mem_insert.mp hpar_mem with heq | himg
        · exact heq ▸ hsinkU
        · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg
          exact hr ▸ hsrcU (order r)
      let xU : ↥U := ⟨source (order jm), hsrcU (order jm)⟩
      let pU : ↥U := ⟨parent jm, hparU⟩
      by_cases hxSm : xU ∈ Sm
      · -- Source already in `Sm`, so `graphDist (source (order jm)) (parent jm) = 0`.
        have hd0 : graphDist G edgeCost (source (order jm)) (parent jm) = 0 := by
          have hle := hpar_min jm le_rfl xU.val ((hVm_iff xU).mp hxSm)
          have hself : graphDist G edgeCost (source (order jm)) xU.val = 0 :=
            graphDist_self hc _
          linarith [graphDist_nonneg (G := G) hc (source (order jm)) (parent jm)]
        refine ⟨H, T_mst, hMST, hHT, fun a b hab =>
          ⟨hSm_sub (hHSm hab).1, hSm_sub (hHSm hab).2⟩, ?_⟩
        rw [hfilt_eq, Finset.sum_insert hjm_not, hd0, zero_add, hHsum]
      · -- `xU ∉ Sm`, so `s(pU, xU)` is a minimum-weight outgoing edge of `Sm` in `(⊤, wU)`.
        have hpSm : pU ∈ Sm := (hVm_iff pU).mpr hpar_mem
        have hpx_ne : pU ≠ xU := fun h => hxSm (h ▸ hpSm)
        have hmoe : IsMOE (⊤ : SimpleGraph ↥U) wU Sm s(pU, xU) := by
          refine ⟨isOutgoingEdge_mk.mpr ⟨hpx_ne, Or.inl ⟨hpSm, hxSm⟩⟩, fun e he => ?_⟩
          obtain ⟨_, a, haS, b, hbS, rfl⟩ := he
          -- Since `b ∈ U` and `b ∉ Sm`, `b.val = source (order j')` for some `j' ≥ jm`.
          have hb_ne_sink : b.val ≠ sink := fun h =>
            hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inl h⟩)
          have hb_src : b.val ∈ Finset.univ.image source :=
            (Finset.mem_insert.mp b.property).resolve_left hb_ne_sink
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hb_src
          let j' := order.symm i'
          have hj'_eq : source (order j') = b.val := by
            simp only [j', Equiv.apply_symm_apply, hi']
          have hjm_le : jm ≤ j' := by
            by_contra hlt
            push Not at hlt
            exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inr ⟨j', hlt, hj'_eq⟩⟩)
          have hle := hpar_min j' hjm_le a.val ((hVm_iff a).mp haS)
          simpa only [wU, Sym2.lift_mk, pU, xU, hj'_eq, graphDist_symm hc a.val b.val,
            graphDist_symm hc (parent jm)] using hle
        obtain ⟨T_mst', hMST', hH'_le⟩ := hMST.exists_sup_edge_of_isMOE hHT hHSm hmoe
        have hnotH : s(pU, xU) ∉ H.edgeSet := fun hmem =>
          hxSm (hHSm (H.mem_edgeSet.mp hmem)).2
        have hsumH' : edgeWeightSum (H ⊔ SimpleGraph.edge pU xU) wU =
            edgeWeightSum H wU + wU s(pU, xU) := by
          classical
          rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset]
          have hed : (H ⊔ SimpleGraph.edge pU xU).edgeFinset = insert s(pU, xU) H.edgeFinset := by
            ext e
            have hne_diag : ∀ z : Sym2 ↥U, z = s(pU, xU) → z ∉ Sym2.diagSet := by
              rintro _ rfl; simpa using hpx_ne
            simp only [mem_edgeFinset, edgeSet_sup, edgeSet_edge, Set.mem_union,
              Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert]
            tauto
          rw [hed, Finset.sum_insert (mem_edgeFinset.not.mpr hnotH), add_comm]
        have hH'_Sm' : ∀ ⦃a b : ↥U⦄, (H ⊔ SimpleGraph.edge pU xU).Adj a b →
            a ∈ Sm' ∧ b ∈ Sm' := by
          intro a b hab
          rcases (sup_adj _ _ _ _).mp hab with hH | hedge
          · exact ⟨hSm_sub (hHSm hH).1, hSm_sub (hHSm hH).2⟩
          · have hxSm' : xU ∈ Sm' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ xU, Or.inr ⟨jm, by simp [jm], rfl⟩⟩
            rcases ((edge_adj pU xU a b).mp hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hSm_sub hpSm, hxSm'⟩
            · exact ⟨hxSm', hSm_sub hpSm⟩
        refine ⟨H ⊔ SimpleGraph.edge pU xU, T_mst', hMST', hH'_le, hH'_Sm', ?_⟩
        rw [hsumH', hHsum, hfilt_eq, Finset.sum_insert hjm_not, add_comm]
        simp only [wU, Sym2.lift_mk, pU, xU, graphDist_symm hc (parent jm)]
  obtain ⟨H, T_mst, hMST, hHT, _, hHsum⟩ := hind (Fintype.card ι) le_rfl
  have hall_fin : Finset.univ.filter (fun r : Fin (Fintype.card ι) => r.val < Fintype.card ι) =
      Finset.univ := Finset.filter_true_of_mem fun r _ => r.isLt
  rw [hall_fin] at hHsum
  have hH_le_T : edgeWeightSum H wU ≤ edgeWeightSum T_mst wU := by
    classical
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset]
    exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHT) fun e _ _ => hwU_nonneg e
  exact hHsum.symm.trans_le (hH_le_T.trans (hMST.2 T hT))

/-- Consecutive-pair sum along a list `L` equals the `Fin (L.length - 1)` indexed sum. -/
private theorem sum_map_consecutivePairs_eq_fin_sum {α : Type*} (f : α × α → ℝ) :
    ∀ (L : List α), (L.consecutivePairs.map f).sum =
      ∑ k : Fin (L.length - 1), f (L[k.val]'(by omega), L[k.val + 1]'(by omega))
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    rw [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons,
      sum_map_consecutivePairs_eq_fin_sum f (b :: t)]
    symm
    change ∑ k : Fin (t.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    rfl

/-- A duplicate-free list `L` covering every element of a nonempty finite type `α` induces a path
spanning tree on `α` whose edge weight sum equals the sum of consecutive pair weights along `L`. -/
private theorem exists_path_spanningTree_of_nodup_cover {α : Type*} [Finite α] [Nonempty α]
    (w : Sym2 α → ℝ) (L : List α) (hnd : L.Nodup) (hcov : ∀ x : α, x ∈ L) :
    ∃ T : SimpleGraph α, IsSpanningTree (⊤ : SimpleGraph α) T ∧
      edgeWeightSum T w = (L.consecutivePairs.map fun e => w s(e.1, e.2)).sum := by
  have := Fintype.ofFinite α
  classical
  have hlen : L.length = Fintype.card α := by
    rw [← L.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp [hcov x]
  have hpos : 0 < L.length := hlen ▸ Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := ⟨L.length - 1, by omega⟩
  let eL : Fin L.length ≃ α := Equiv.ofBijective (fun i : Fin L.length => L[i])
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), by
        rw [Fintype.card_fin, hlen]⟩)
  let T : SimpleGraph α := SimpleGraph.comap eL.symm (pathGraph L.length)
  let hT_iso : pathGraph L.length ≃g T :=
    { toEquiv := eL
      map_rel_iff' := fun {i j} => by
        simp only [T, comap_adj, Equiv.symm_apply_apply] }
  have hP_tree : (pathGraph L.length).IsTree := hm ▸ isTree_pathGraph_add_one m
  have hT_tree : T.IsTree :=
    ⟨hP_tree.connected.map hT_iso.toHom hT_iso.surjective,
      fun u p hp => hP_tree.isAcyclic (p.map hT_iso.symm.toHom)
        (hp.map hT_iso.symm.injective)⟩
  refine ⟨T, ⟨le_top, hT_tree⟩, ?_⟩
  rw [edgeWeightSum_eq_sum_edgeFinset, sum_map_consecutivePairs_eq_fin_sum]
  let g : Fin (L.length - 1) → Sym2 α := fun k => s(L[k.val]'(by omega), L[k.val + 1]'(by omega))
  have hbij : Finset.sum T.edgeFinset w = ∑ k : Fin (L.length - 1), w (g k) := by
    symm
    refine Finset.sum_nbij g ?_ ?_ ?_ fun _ _ => rfl
    · intro k _
      rw [mem_edgeFinset, mem_edgeSet]
      have hadj : (pathGraph L.length).Adj ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
        rw [pathGraph_adj]; left; rfl
      simpa only [g, hT_iso, RelIso.coe_fn_mk, eL, Equiv.ofBijective_apply, Fin.getElem_fin] using
        hT_iso.map_rel_iff.mpr hadj
    · intro a _ b _ hab
      simp only [g, Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
      · have := (List.Nodup.getElem_inj_iff hnd).mp h1
        have := (List.Nodup.getElem_inj_iff hnd).mp h2
        omega
    · intro e he
      rw [Finset.mem_coe, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hrel : (pathGraph L.length).Adj (eL.symm x) (eL.symm y) := (mem_edgeSet _).mp he
        have hx : L[(eL.symm x).val]'(eL.symm x).isLt = x := by
          simpa only [eL, Equiv.ofBijective_apply, Fin.getElem_fin] using eL.apply_symm_apply x
        have hy : L[(eL.symm y).val]'(eL.symm y).isLt = y := by
          simpa only [eL, Equiv.ofBijective_apply, Fin.getElem_fin] using eL.apply_symm_apply y
        rcases pathGraph_adj.mp hrel with h | h
        · refine ⟨⟨(eL.symm x).val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          have hidx : (eL.symm x).val + 1 = (eL.symm y).val := h
          simp only [g, hx, hidx, hy]
        · refine ⟨⟨(eL.symm y).val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          have hidx : (eL.symm y).val + 1 = (eL.symm x).val := h
          simp only [g, hy, hidx, hx]
          exact Sym2.eq_swap
  exact hbij

/-- Every edge set `F` of `G` connecting all vertices in `U` to `sink` admits a spanning tree on `U`
under metric-completion costs `graphDist` weighing at most `2 * ∑ e ∈ F, edgeCost e`. -/
private theorem exists_spanningTree_le_two_mul_steiner [Finite V] {G : SimpleGraph V}
    {edgeCost : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ edgeCost e) (sink : V) {U : Finset V}
    (hsinkU : sink ∈ U) {F : Finset (Sym2 V)} (hFG : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hFconn : ∀ u ∈ U, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable u sink) :
    let wU : Sym2 ↥U → ℝ := Sym2.lift ⟨fun a b => graphDist G edgeCost a.val b.val,
      fun a b => graphDist_symm hc a.val b.val⟩
    ∃ T : SimpleGraph ↥U, IsSpanningTree (⊤ : SimpleGraph ↥U) T ∧
      edgeWeightSum T wU ≤ 2 * ∑ e ∈ F, edgeCost e := by
  have := Fintype.ofFinite V
  classical
  intro wU
  have : Nonempty ↥U := ⟨⟨sink, hsinkU⟩⟩
  let T_all : List (V × V) := F.toList.map Quot.out
  have hT_all_adj : ∀ e ∈ T_all, G.Adj e.1 e.2 := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hfG : f ∈ G.edgeSet := hFG (Finset.mem_toList.mp hf)
    have hq := Sym2.mk_fst_out_snd_out f
    exact G.mem_edgeSet.mp (hq.symm ▸ hfG)
  have hT_all_cost : (T_all.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      ∑ e ∈ F, edgeCost e := by
    rw [← Finset.sum_map_toList F edgeCost]
    simp only [T_all, List.map_map, Function.comp_def]
    refine List.sum_le_sum fun f hf => ?_
    have hfG : f ∈ G.edgeSet := hFG (Finset.mem_toList.mp hf)
    have hq := Sym2.mk_fst_out_snd_out f
    have hadj : G.Adj (Quot.out f).1 (Quot.out f).2 := G.mem_edgeSet.mp (hq.symm ▸ hfG)
    exact (graphDist_le_edgeCost hc hadj).trans_eq (congrArg edgeCost hq)
  have hreach_eqv : ∀ {a b : V},
      (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable a b →
      Relation.EqvGen (fun x y => (x, y) ∈ T_all) a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .refl _
    | @cons x y z hxy _ ih =>
      have ho : Quot.out s(x, y) ∈ T_all :=
        List.mem_map_of_mem (Finset.mem_toList.mpr ((fromEdgeSet_adj _).mp hxy).1)
      have hq := Sym2.mk_fst_out_snd_out s(x, y)
      rcases h : Quot.out s(x, y) with ⟨c, d⟩
      rw [h] at ho hq
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .trans _ _ _ (.rel _ _ ho) ih
      · exact .trans _ _ _ (.symm _ _ (.rel _ _ ho)) ih
  -- Restrict `T_all` to `sink`'s component and double it for Hierholzer's Euler circuit.
  let T' : List (V × V) :=
    T_all.filter fun e => decide (Relation.EqvGen (fun x y => (x, y) ∈ T_all) e.1 sink)
  have hT'_cost : (T'.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      (T_all.map fun e => graphDist G edgeCost e.1 e.2).sum :=
    List.Sublist.sum_le_sum (List.filter_sublist.map _) fun _ hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact graphDist_nonneg hc e.1 e.2
  have hT'_u : ∀ e ∈ T', Relation.EqvGen (fun x y => (x, y) ∈ T') e.1 sink := by
    intro e he
    have he1 := of_decide_eq_true (List.mem_filter.mp he).2
    exact Cslib.Algorithms.Lean.SteinerTree.eqvGen_filter_component he1 he1
  have hU_T' : ∀ u ∈ U, Relation.EqvGen (fun x y => (x, y) ∈ T') u sink := fun u hu =>
    Cslib.Algorithms.Lean.SteinerTree.eqvGen_filter_component
      (hreach_eqv (hFconn u hu)) (hreach_eqv (hFconn u hu))
  let H_mult : List (V × V) := T' ++ T'.map Prod.swap
  have hswap : ((T'.map Prod.swap).map undirected).Perm (T'.map undirected) := by
    rw [List.map_map]
    exact List.Perm.of_eq (List.map_congr_left fun ⟨_, _⟩ _ => Sym2.eq_swap)
  have heven : ∀ x, Even (degree H_mult x) := fun x => by
    rw [degree_append, degree_eq_of_perm hswap x]
    exact ⟨_, rfl⟩
  have hmono : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ T') a b →
      Relation.EqvGen (fun x y => (x, y) ∈ H_mult) a b :=
    fun a b h => Relation.EqvGen.mono (fun x y hxy => List.mem_append_left _ hxy) a b h
  have hHconn : ∀ e ∈ H_mult, Relation.EqvGen (fun x y => (x, y) ∈ H_mult) e.1 sink := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hmono _ _ (hT'_u e he)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact .trans _ _ _ (.symm _ _ (.rel _ _ (List.mem_append_left _ hf)))
        (hmono _ _ (hT'_u f hf))
  let ew := eulerCircuit H_mult sink
  have hew : IsEulerCircuit H_mult sink ew := isEulerCircuit_eulerCircuit heven hHconn
  have hew_reach : ∀ v ∈ ew, G.Reachable v sink := by
    intro v hv
    have hH_adj : ∀ e ∈ H_mult, G.Adj e.1 e.2 := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hT_all_adj e (List.mem_filter.mp he).1
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
        exact (hT_all_adj f (List.mem_filter.mp hf).1).symm
    have heqv_H : Relation.EqvGen (fun x y => (x, y) ∈ H_mult) v sink := by
      obtain ⟨w', hw'⟩ := List.head?_eq_some_iff.mp hew.head
      have hstep : ∀ e ∈ (sink :: w').consecutivePairs,
          Relation.EqvGen (fun a b => (a, b) ∈ H_mult) e.1 e.2 := by
        intro e he
        have he_ew : e ∈ ew.consecutivePairs := hw'.symm ▸ he
        obtain ⟨⟨c, d⟩, hcd, hce⟩ :=
          List.mem_map.mp (hew.perm.subset (List.mem_map_of_mem he_ew))
        rcases e with ⟨a, b⟩
        simp only [undirected_mk, Sym2.eq_iff] at hce
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .rel _ _ hcd
        · exact .symm _ _ (.rel _ _ hcd)
      exact .symm _ _ (eqvGen_of_mem_cons hstep v (hw' ▸ hv))
    exact Relation.EqvGen.rec
      (fun a b hab => (hH_adj (a, b) hab).reachable)
      (fun _ => Reachable.rfl)
      (fun _ _ _ ih => ih.symm)
      (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2)
      heqv_H
  have hew_cost : (ew.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum ≤
      2 * ∑ e ∈ F, edgeCost e := by
    rw [sum_map_consecutivePairs_eq (graphDist_symm hc) hew]
    have hH_sum : (H_mult.map fun e => graphDist G edgeCost e.1 e.2).sum =
        2 * (T'.map fun e => graphDist G edgeCost e.1 e.2).sum := by
      simp only [H_mult, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        Prod.fst_swap, Prod.snd_swap]
      rw [List.map_congr_left (f := fun e : V × V => graphDist G edgeCost e.2 e.1)
        fun e _ => graphDist_symm hc e.2 e.1, ← two_mul]
    linarith [hT'_cost, hT_all_cost]
  -- Shortcut `ew` to the duplicate-free sublist `L_raw` of terminals in `U`.
  let L_raw : List V := ew.dedup.filter fun x => decide (x ∈ U)
  have hL_sub : L_raw.Sublist ew := (List.filter_sublist).trans (List.dedup_sublist ew)
  have hL_nd : L_raw.Nodup := (List.nodup_dedup ew).sublist List.filter_sublist
  have hL_memU : ∀ x ∈ L_raw, x ∈ U := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hU_memL : ∀ u ∈ U, u ∈ L_raw := fun u hu =>
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (mem_of_isEulerCircuit hew (hmono _ _ (hU_T' u hu))),
      decide_eq_true hu⟩
  let L : List ↥U := L_raw.pmap (fun x hx => ⟨x, hx⟩) hL_memU
  have hL_map : L.map Subtype.val = L_raw := by
    simp only [L, List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ => rfl
  have hL_nodup : L.Nodup := List.Nodup.of_map Subtype.val (hL_map.symm ▸ hL_nd)
  have hL_cov : ∀ x : ↥U, x ∈ L := fun ⟨u, hu⟩ =>
    List.mem_pmap.mpr ⟨u, hU_memL u hu, rfl⟩
  obtain ⟨T, hT_span, hT_wt⟩ := exists_path_spanningTree_of_nodup_cover wU L hL_nodup hL_cov
  refine ⟨T, hT_span, ?_⟩
  have hL_sum_eq : (L.consecutivePairs.map fun e => wU s(e.1, e.2)).sum =
      (L_raw.consecutivePairs.map fun e => graphDist G edgeCost e.1 e.2).sum := by
    rw [← hL_map]
    have hcp : (L.map Subtype.val).consecutivePairs =
        L.consecutivePairs.map fun e => (e.1.val, e.2.val) := by
      unfold List.consecutivePairs
      rw [← List.map_tail, List.zip_map_left, List.zip_map_right, List.map_map]
      rfl
    rw [hcp, List.map_map]
    rfl
  rw [hT_wt, hL_sum_eq]
  exact (sum_consecutivePairs_le_of_sublist hc sink hL_sub hew_reach).trans hew_cost

/-- At any pure Nash equilibrium `s` of the Prim-ordered priority scheme, player `order j` pays at
most `graphDist (source (order j)) (parent j)`. -/
private theorem priority_equilibrium_player_cost_le {ι : Type*} [Finite V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V)
    (sink : V) (hc : ∀ e, 0 ≤ edgeCost e) (hreach : ∀ i, G.Reachable (source i) sink)
    (order : Fin (Fintype.card ι) ≃ ι) (parent : Fin (Fintype.card ι) → V)
    {s : ∀ i, G.Path (source i) sink}
    (hs : (NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
      (priorityShare order edgeCost)).toCostGame.IsPureNash s)
    (j : Fin (Fintype.card ι))
    (hpar_mem : parent j ∈ insert sink
      ((Finset.univ.filter fun r : Fin (Fintype.card ι) => r < j).image (source ∘ order))) :
    (NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
      (priorityShare order edgeCost)).toCostGame.cost (order j) s ≤
      graphDist G edgeCost (source (order j)) (parent j) := by
  have hfree : ∃ w_free : G.Walk (parent j) sink,
      ∀ e ∈ w_free.edges,
        ∃ r : Fin (Fintype.card ι), r < j ∧ e ∈ (s (order r)).val.edges.toFinset := by
    rcases Finset.mem_insert.mp hpar_mem with heq | himg
    · subst heq
      exact ⟨Walk.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
    · obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp himg
      have hrlt : r < j := (Finset.mem_filter.mp hr).2
      change source (order r) = parent j at hreq
      have hcopy : ∀ {u : V}, source (order r) = u →
          ∃ w_free : G.Walk u sink, ∀ e ∈ w_free.edges,
            ∃ r' : Fin (Fintype.card ι), r' < j ∧ e ∈ (s (order r')).val.edges.toFinset := by
        rintro _ rfl
        exact ⟨(s (order r)).val, fun e he => ⟨r, hrlt, List.mem_toFinset.mpr he⟩⟩
      exact hcopy hreq
  obtain ⟨w_free, hw_free⟩ := hfree
  have hr_sp : G.Reachable (source (order j)) (parent j) :=
    (hreach (order j)).trans w_free.reachable.symm
  let p_short := shortestPath G edgeCost hr_sp
  let p_dev : G.Path (source (order j)) sink := (p_short.val.append w_free).toPath
  have hdev_le := hs (order j) p_dev
  refine hdev_le.trans ?_
  rw [NetworkCostSharingGame.toCostGame_cost, Function.update_self]
  have hterm : ∀ e ∈ p_dev.val.edges.toFinset,
      priorityShare order edgeCost e (order j)
        ((NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
          (priorityShare order edgeCost)).users (Function.update s (order j) p_dev) e) ≤
        if e ∈ p_short.val.edges.toFinset then edgeCost e else 0 := by
    intro e he
    have he_app : e ∈ p_short.val.edges ∨ e ∈ w_free.edges := by
      have hm := (p_short.val.append w_free).edges_toPath_subset_edges (List.mem_toFinset.mp he)
      rwa [Walk.edges_append, List.mem_append] at hm
    rw [priorityShare_eq_ite_earlier (fun _ p => p.val.edges.toFinset) edgeCost order
      (Function.update s (order j) p_dev) j e (by simpa only [Function.update_self] using he)]
    by_cases hp : e ∈ p_short.val.edges.toFinset
    · simp only [hp, ↓reduceIte]
      split_ifs
      · exact hc e
      · exact le_rfl
    · simp only [hp, ↓reduceIte]
      have hw : e ∈ w_free.edges := he_app.resolve_left fun h => hp (List.mem_toFinset.mpr h)
      obtain ⟨r, hrlt, hre⟩ := hw_free e hw
      have hne : order r ≠ order j := fun h => (ne_of_lt hrlt) (order.injective h)
      have hex_r : ∃ r' : Fin (Fintype.card ι), r' < j ∧
          e ∈ (Function.update s (order j) p_dev (order r')).val.edges.toFinset :=
        ⟨r, hrlt, by simpa only [Function.update_of_ne hne] using hre⟩
      simp only [hex_r, ↓reduceIte, le_refl]
  calc ∑ e ∈ p_dev.val.edges.toFinset,
          priorityShare order edgeCost e (order j)
            ((NetworkCostSharingGame.mk (fun _ p => p.val.edges.toFinset) edgeCost
              (priorityShare order edgeCost)).users (Function.update s (order j) p_dev) e)
      ≤ ∑ e ∈ p_dev.val.edges.toFinset,
          if e ∈ p_short.val.edges.toFinset then edgeCost e else 0 := Finset.sum_le_sum hterm
    _ = ∑ e ∈ p_dev.val.edges.toFinset ∩ p_short.val.edges.toFinset, edgeCost e := by
          rw [Finset.sum_ite_mem]
    _ ≤ ∑ e ∈ p_short.val.edges.toFinset, edgeCost e :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun e _ _ => hc e
    _ = walkCost edgeCost p_short.val := by
          rw [walkCost, List.sum_toFinset _ p_short.property.edges_nodup]
    _ = graphDist G edgeCost (source (order j)) (parent j) := by
          unfold graphDist; rw [dite_eq_left hr_sp]

/-- **Theorem 19.15** ([TardosWexler2007], p. 501): on any finite undirected single-sink network
with nonnegative edge costs where every player's source can reach the common sink, there exists a
nonnegative, fair, budget-balanced (nonoblivious) cost-sharing scheme that admits a pure Nash
equilibrium and guarantees that **every** pure Nash equilibrium has social cost at most twice the
cost of any centralized Steiner subnetwork (and hence `PoA ≤ 2` against all strategy profiles). -/
theorem exists_nonoblivious_costSharing_poa_le_two {ι : Type*} [Finite V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (edgeCost : Sym2 V → ℝ) (source : ι → V)
    (sink : V) (hc : ∀ e, 0 ≤ edgeCost e) (hreach : ∀ i, G.Reachable (source i) sink) :
    ∃ share : Sym2 V → ι → Finset ι → ℝ,
      let CG : NetworkCostSharingGame ι (fun i => G.Path (source i) sink) (Sym2 V) :=
        ⟨fun _ p => p.val.edges.toFinset, edgeCost, share⟩
      CG.IsNonneg ∧ CG.IsFair ∧ CG.IsBudgetBalanced ∧
      (∃ s, CG.toCostGame.IsPureNash s) ∧
      (∀ s, CG.toCostGame.IsPureNash s →
        (∀ F : Finset (Sym2 V),
          (↑F : Set (Sym2 V)) ⊆ G.edgeSet →
          (∀ i, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable (source i) sink) →
          CG.toCostGame.socialCost s ≤ 2 * ∑ e ∈ F, edgeCost e) ∧
        (∀ s', CG.toCostGame.socialCost s ≤ 2 * CG.toCostGame.socialCost s')) := by
  obtain ⟨order, parent, hprim⟩ := exists_primOrder G edgeCost source sink
  refine ⟨priorityShare order edgeCost, ?_⟩
  intro CG
  have hnn : CG.IsNonneg := priorityShare_nonneg order hc
  have hfair : CG.IsFair := priorityShare_fair order edgeCost
  have hbb : CG.IsBudgetBalanced := priorityShare_budgetBalanced order edgeCost
  have : ∀ i, Finite (G.Path (source i) sink) := fun i => finite_simpleGraph_path G _ _
  have : ∀ i, Nonempty (G.Path (source i) sink) := fun i =>
    let ⟨p, hp⟩ := (hreach i).exists_isPath; ⟨⟨p, hp⟩⟩
  have hex : ∃ s, CG.toCostGame.IsPureNash s :=
    exists_isPureNash_priority CG.resources edgeCost order
  refine ⟨hnn, hfair, hbb, hex, fun s hs => ?_⟩
  have hsocial_le_prim : CG.toCostGame.socialCost s ≤
      ∑ j : Fin (Fintype.card ι), graphDist G edgeCost (source (order j)) (parent j) := by
    rw [CostGame.socialCost, ← Equiv.sum_comp order]
    exact Finset.sum_le_sum fun j _ =>
      priority_equilibrium_player_cost_le G edgeCost source sink hc hreach order parent hs j
        (hprim j).1
  have hsteiner : ∀ F : Finset (Sym2 V),
      (↑F : Set (Sym2 V)) ⊆ G.edgeSet →
      (∀ i, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable (source i) sink) →
      CG.toCostGame.socialCost s ≤ 2 * ∑ e ∈ F, edgeCost e := by
    intro F hFG hFconn
    let U : Finset V := insert sink (Finset.univ.image source)
    have hUconn : ∀ u ∈ U, (SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))).Reachable u sink := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | himg
      · exact Reachable.rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
        exact hFconn i
    obtain ⟨T, hT_span, hT_le⟩ :=
      exists_spanningTree_le_two_mul_steiner hc sink (Finset.mem_insert_self _ _) hFG hUconn
    exact hsocial_le_prim.trans
      ((primSum_le_mst G hc source sink order parent hprim T hT_span).trans hT_le)
  constructor
  · exact hsteiner
  · intro s'
    rw [CG.socialCost_eq_sum_formedEdges hbb s']
    apply hsteiner (CG.formedEdges s')
    · intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (s' i).val.edges_subset_edgeSet (List.mem_toFinset.mp hi)
    · intro i
      exact ⟨(s' i).val.transfer (SimpleGraph.fromEdgeSet (↑(CG.formedEdges s') : Set (Sym2 V)))
        fun e he => by
          rw [edgeSet_fromEdgeSet]
          exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr he⟩),
            G.not_isDiag_of_mem_edgeSet ((s' i).val.edges_subset_edgeSet he)⟩⟩

end SingleSinkSteiner

end PriorityAndTheorem1915

/-! ### Exercise 19.10: Weighted proportional cost sharing lacks an exact potential -/

section WeightedProportional

/-- **Weighted proportional cost-sharing method** ([TardosWexler2007], Exercise 19.10, p. 514):
each player `i ∈ U` pays `edgeCost e * weight i / ∑ j ∈ U, weight j`, and non-users pay `0`. -/
noncomputable def weightedProportionalShare {ι E : Type*} (weight : ι → ℝ) (edgeCost : E → ℝ)
    (e : E) (i : ι) (U : Finset ι) : ℝ :=
  open scoped Classical in
  if i ∈ U then edgeCost e * weight i / ∑ j ∈ U, weight j else 0

theorem weightedProportionalShare_nonneg {ι E : Type*} {weight : ι → ℝ} {edgeCost : E → ℝ}
    (hw : ∀ i, 0 ≤ weight i) (hc : ∀ e, 0 ≤ edgeCost e) (e : E) (i : ι) (U : Finset ι) :
    0 ≤ weightedProportionalShare weight edgeCost e i U := by
  unfold weightedProportionalShare
  split_ifs
  · exact div_nonneg (mul_nonneg (hc e) (hw i)) (Finset.sum_nonneg fun j _ => hw j)
  · exact le_rfl

theorem weightedProportionalShare_fair {ι E : Type*} (weight : ι → ℝ) (edgeCost : E → ℝ)
    (e : E) (i : ι) (U : Finset ι) (hi : i ∉ U) :
    weightedProportionalShare weight edgeCost e i U = 0 := by
  unfold weightedProportionalShare
  simp only [hi, ↓reduceIte]

theorem weightedProportionalShare_budgetBalanced {ι E : Type*} {weight : ι → ℝ}
    (hw : ∀ i, 0 < weight i) (edgeCost : E → ℝ) (e : E) (U : Finset ι) (hU : U.Nonempty) :
    ∑ i ∈ U, weightedProportionalShare weight edgeCost e i U = edgeCost e := by
  have hsum_pos : 0 < ∑ j ∈ U, weight j := Finset.sum_pos (fun j _ => hw j) hU
  have hcongr : ∑ i ∈ U, weightedProportionalShare weight edgeCost e i U =
      ∑ i ∈ U, edgeCost e * weight i / ∑ j ∈ U, weight j :=
    Finset.sum_congr rfl fun i hi => by simp only [weightedProportionalShare, hi, ↓reduceIte]
  rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hsum_pos.ne']

/-- Two-player (`w = (1, 2)`), two-parallel-unit-edge weighted proportional cost-sharing game
witnessing Exercise 19.10. -/
@[expose] noncomputable def weightedProportionalCounterexample :
    NetworkCostSharingGame (Fin 2) (fun _ => Bool) Bool where
  resources _ b := {b}
  edgeCost _ := 1
  share := weightedProportionalShare (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2) (fun _ => 1)

private theorem weightedProportionalCounterexample_cost (b₀ b₁ : Bool) :
    weightedProportionalCounterexample.toCostGame.cost 0 ![b₀, b₁] =
      (if b₀ = b₁ then (1 / 3 : ℝ) else 1) ∧
    weightedProportionalCounterexample.toCostGame.cost 1 ![b₀, b₁] =
      (if b₀ = b₁ then (2 / 3 : ℝ) else 1) := by
  have hu : ∀ b : Bool,
      weightedProportionalCounterexample.users ![b₀, b₁] b =
        Finset.univ.filter fun j : Fin 2 => b = ![b₀, b₁] j := fun b => by
    ext j; simp [NetworkCostSharingGame.users, weightedProportionalCounterexample]
  have h00 : Finset.univ.filter (fun j : Fin 2 => false = ![false, false] j) = {0, 1} := by decide
  have h11 : Finset.univ.filter (fun j : Fin 2 => true = ![true, true] j) = {0, 1} := by decide
  have h01f : Finset.univ.filter (fun j : Fin 2 => false = ![false, true] j) = {0} := by decide
  have h01t : Finset.univ.filter (fun j : Fin 2 => true = ![false, true] j) = {1} := by decide
  have h10t : Finset.univ.filter (fun j : Fin 2 => true = ![true, false] j) = {0} := by decide
  have h10f : Finset.univ.filter (fun j : Fin 2 => false = ![true, false] j) = {1} := by decide
  have hpair : (0 : Fin 2) ≠ 1 := by decide
  rw [NetworkCostSharingGame.toCostGame_cost, NetworkCostSharingGame.toCostGame_cost]
  simp only [hu]
  cases b₀ <;> cases b₁
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h00, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_pair hpair]
    norm_num
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h01f, h01t, Finset.mem_singleton]
    norm_num
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h10t, h10f, Finset.mem_singleton]
    norm_num
  · simp only [weightedProportionalCounterexample, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_singleton,
      weightedProportionalShare, h11, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_pair hpair]
    norm_num

/-- **Exercise 19.10** ([TardosWexler2007], p. 514): weighted proportional cost sharing does not
in general admit an exact potential function (the four-cycle unilateral cost sum on
`weightedProportionalCounterexample` equals `2 / 3 ≠ 0`). -/
theorem not_exists_isExactPotential_weightedProportional :
    ¬ ∃ Φ, weightedProportionalCounterexample.toCostGame.IsExactPotential Φ := by
  rintro ⟨Φ, hΦ⟩
  have h1 := hΦ ![false, false] 0 true
  have h2 := hΦ ![true, false] 1 true
  have h3 := hΦ ![true, true] 0 false
  have h4 := hΦ ![false, true] 1 false
  have hu1 : Function.update ![false, false] (0 : Fin 2) true = ![true, false] := by
    ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![true, false] (1 : Fin 2) true = ![true, true] := by
    ext i; fin_cases i <;> rfl
  have hu3 : Function.update ![true, true] (0 : Fin 2) false = ![false, true] := by
    ext i; fin_cases i <;> rfl
  have hu4 : Function.update ![false, true] (1 : Fin 2) false = ![false, false] := by
    ext i; fin_cases i <;> rfl
  rw [hu1] at h1; rw [hu2] at h2; rw [hu3] at h3; rw [hu4] at h4
  have c00 := weightedProportionalCounterexample_cost false false
  have c10 := weightedProportionalCounterexample_cost true false
  have c11 := weightedProportionalCounterexample_cost true true
  have c01 := weightedProportionalCounterexample_cost false true
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at c00 c10 c11 c01
  linarith [c00.1, c00.2, c10.1, c10.2, c11.1, c11.2, c01.1, c01.2]

end WeightedProportional

/-! ### Exercise 19.12: `(ε / k)`-substantial moves in potential games -/

section SubstantialMoves

/-- A unilateral improving move from `s` to `t` is **`δ`-substantial** for potential `Φ`
([TardosWexler2007], Exercise 19.12, p. 514) when `Φ t ≤ (1 - δ) * Φ s` (equivalently
`Φ s - Φ t ≥ δ * Φ s`). -/
@[expose] def IsSubstantialStep {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    (G : CostGame ι S) (Φ : (∀ i, S i) → ℝ) (δ : ℝ) (s t : ∀ i, S i) : Prop :=
  G.Improves t s ∧ Φ t ≤ (1 - δ) * Φ s

/-- **Exercise 19.12(a) (general potential-game bound)** ([TardosWexler2007], p. 514): any
sequence `γ` of `t` `δ`-substantial moves (`0 < δ < 1`) with `0 < Φ_min ≤ Φ (γ t)` and
`Φ (γ 0) ≤ Φ_max` satisfies `t ≤ (1 / δ) * log (Φ_max / Φ_min)`. Setting `δ = ε / k` yields
`t ≤ (k / ε) * log (Φ_max / Φ_min)`. -/
theorem substantial_steps_le_div_mul_log {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    {G : CostGame ι S} {Φ : (∀ i, S i) → ℝ} {δ Φ_min Φ_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hmin_pos : 0 < Φ_min)
    {γ : ℕ → ∀ i, S i} {t : ℕ}
    (hstep : ∀ r < t, IsSubstantialStep G Φ δ (γ r) (γ (r + 1)))
    (h0 : Φ (γ 0) ≤ Φ_max) (ht : Φ_min ≤ Φ (γ t)) :
    (t : ℝ) ≤ (1 / δ) * Real.log (Φ_max / Φ_min) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hdecay : ∀ m ≤ t, Φ (γ m) ≤ (1 - δ) ^ m * Φ (γ 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hsm := (hstep m (by omega)).2
      calc Φ (γ (m + 1))
          ≤ (1 - δ) * Φ (γ m) := hsm
        _ ≤ (1 - δ) * ((1 - δ) ^ m * Φ (γ 0)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) h1δ.le
        _ = (1 - δ) ^ (m + 1) * Φ (γ 0) := by rw [pow_succ']; ring
  have hΦ0_pos : 0 < Φ (γ 0) := by
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1δ.le t) hle
    linarith [hdecay t le_rfl]
  have hmax_pos : 0 < Φ_max := lt_of_lt_of_le hΦ0_pos h0
  have hpow_le_exp : (1 - δ) ^ t ≤ Real.exp (-(t : ℝ) * δ) :=
    calc (1 - δ) ^ t
        ≤ (Real.exp (-δ)) ^ t := pow_le_pow_left₀ h1δ.le (Real.one_sub_le_exp_neg δ) t
      _ = Real.exp ((t : ℝ) * (-δ)) := (Real.exp_natCast_mul t (-δ)).symm
      _ = Real.exp (-(t : ℝ) * δ) := by ring_nf
  have hbound : Φ_min ≤ Real.exp (-(t : ℝ) * δ) * Φ_max :=
    calc Φ_min
        ≤ Φ (γ t) := ht
      _ ≤ (1 - δ) ^ t * Φ (γ 0) := hdecay t le_rfl
      _ ≤ (1 - δ) ^ t * Φ_max := mul_le_mul_of_nonneg_left h0 (pow_nonneg h1δ.le t)
      _ ≤ Real.exp (-(t : ℝ) * δ) * Φ_max := mul_le_mul_of_nonneg_right hpow_le_exp hmax_pos.le
  have hdiv : Φ_min / Φ_max ≤ Real.exp (-(t : ℝ) * δ) := (div_le_iff₀ hmax_pos).mpr hbound
  have hlog := Real.log_le_log (div_pos hmin_pos hmax_pos) hdiv
  rw [Real.log_exp, Real.log_div hmin_pos.ne' hmax_pos.ne'] at hlog
  have hlog' : (t : ℝ) * δ ≤ Real.log (Φ_max / Φ_min) := by
    rw [Real.log_div hmax_pos.ne' hmin_pos.ne']
    linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ0]
  linarith

/-- **Exercise 19.12(a) (global connection game specialization)** ([TardosWexler2007], p. 514):
in a `k`-player `FairConnectionGame` with edge costs in `[c_min, c_max]` (`0 < c_min`), any
sequence of `t` `(ε / k)`-substantial moves (`0 < ε < k`) whose final profile uses at least one
edge has length at most `(k / ε) * log (H_k * |E| * c_max / c_min)`. -/
theorem fairConnection_substantial_steps_le {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] (G : FairConnectionGame ι V E) {c_min c_max ε : ℝ}
    (hc_min : 0 < c_min) (hc_lo : ∀ e, c_min ≤ G.edgeCost e) (hc_hi : ∀ e, G.edgeCost e ≤ c_max)
    (hε0 : 0 < ε) (hεk : ε < (Fintype.card ι : ℝ))
    {γ : ℕ → ∀ i, G.Path i} {t : ℕ}
    (hstep : ∀ r < t,
      IsSubstantialStep G.toCostGame G.potential (ε / Fintype.card ι) (γ r) (γ (r + 1)))
    (hne : (G.formedEdges (γ t)).Nonempty) :
    (t : ℝ) ≤ ((Fintype.card ι : ℝ) / ε) *
      Real.log ((harmonic (Fintype.card ι) : ℝ) * (Fintype.card E : ℝ) * c_max / c_min) := by
  have hk_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := lt_trans hε0 hεk
  have hc_nn : ∀ e, 0 ≤ G.edgeCost e := fun e => le_trans hc_min.le (hc_lo e)
  have hΦ_lo : c_min ≤ G.potential (γ t) := by
    obtain ⟨e₀, he₀⟩ := hne
    calc c_min ≤ G.edgeCost e₀ := hc_lo e₀
      _ ≤ ∑ e ∈ G.formedEdges (γ t), G.edgeCost e :=
          Finset.single_le_sum (fun e _ => hc_nn e) he₀
      _ = G.toCostGame.socialCost (γ t) := (G.socialCost_eq_sum_formedEdges (γ t)).symm
      _ ≤ G.potential (γ t) := G.socialCost_le_potential hc_nn (γ t)
  have hΦ_hi : G.potential (γ 0) ≤
      (harmonic (Fintype.card ι) : ℝ) * (Fintype.card E : ℝ) * c_max := by
    have hsc_le : G.toCostGame.socialCost (γ 0) ≤ (Fintype.card E : ℝ) * c_max := by
      rw [G.socialCost_eq_sum_formedEdges]
      calc ∑ e ∈ G.formedEdges (γ 0), G.edgeCost e
          ≤ ∑ _e ∈ G.formedEdges (γ 0), c_max := Finset.sum_le_sum fun e _ => hc_hi e
        _ = ((G.formedEdges (γ 0)).card : ℝ) * c_max := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card E : ℝ) * c_max := by
            have hcmax_nn : 0 ≤ c_max := by
              obtain ⟨e₀, _⟩ := hne
              exact le_trans hc_min.le ((hc_lo e₀).trans (hc_hi e₀))
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_univ _)) hcmax_nn
    calc G.potential (γ 0)
        ≤ (harmonic (Fintype.card ι) : ℝ) * G.toCostGame.socialCost (γ 0) :=
          G.potential_le_harmonic_mul_socialCost hc_nn (γ 0)
      _ ≤ (harmonic (Fintype.card ι) : ℝ) * ((Fintype.card E : ℝ) * c_max) :=
          mul_le_mul_of_nonneg_left hsc_le (by exact_mod_cast harmonic_nonneg _)
      _ = (harmonic (Fintype.card ι) : ℝ) * (Fintype.card E : ℝ) * c_max := by ring
  have h := substantial_steps_le_div_mul_log (div_pos hε0 hk_pos)
    ((div_lt_one hk_pos).mpr hεk) hc_min hstep hΦ_hi hΦ_lo
  rwa [one_div_div] at h

/-- Two-player fair connection game witnessing Exercise 19.12(b): player `0` has a single fixed arc
of huge cost `M`, while player `1` chooses between two private parallel arcs of costs `1` and `δ`.
-/
private def substantialTrapArcSrc : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 2

private def substantialTrapArcTgt : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 3
  | 2 => 3

private def substantialTrapGame (M δ : ℝ) : FairConnectionGame (Fin 2) (Fin 4) (Fin 3) where
  src := substantialTrapArcSrc
  tgt := substantialTrapArcTgt
  edgeCost
    | 0 => M
    | 1 => 1
    | 2 => δ
  source i := if i = 0 then 0 else 2
  sink i := if i = 0 then 1 else 3

private def trapPath0 (M δ : ℝ) : (substantialTrapGame M δ).Path 0 :=
  ⟨[0], List.isChain_singleton _, by simp [substantialTrapGame, substantialTrapArcTgt],
    fun _ h => by cases h; rfl, by simp [substantialTrapGame],
    fun _ h => by cases h; rfl⟩

private def trapPath1Expensive (M δ : ℝ) : (substantialTrapGame M δ).Path 1 :=
  ⟨[1], List.isChain_singleton _, by simp [substantialTrapGame, substantialTrapArcTgt],
    fun _ h => by cases h; rfl, by simp [substantialTrapGame],
    fun _ h => by cases h; rfl⟩

private def trapPath1Cheap (M δ : ℝ) : (substantialTrapGame M δ).Path 1 :=
  ⟨[2], List.isChain_singleton _, by simp [substantialTrapGame, substantialTrapArcTgt],
    fun _ h => by cases h; rfl, by simp [substantialTrapGame],
    fun _ h => by cases h; rfl⟩

private theorem trapPath0_unique {M δ : ℝ} (p : (substantialTrapGame M δ).Path 0) :
    p = trapPath0 M δ := by
  obtain ⟨q, hchain, _, hhd, hnil, _⟩ := p
  rcases q with _ | ⟨e, qs⟩
  · exact absurd (hnil rfl) (by simp [substantialTrapGame])
  · fin_cases e
    · rcases qs with _ | ⟨e₂, _⟩
      · rfl
      · have hc := (List.isChain_cons_cons.mp hchain).1
        fin_cases e₂ <;>
          simp [substantialTrapGame, substantialTrapArcSrc, substantialTrapArcTgt] at hc
    · exact absurd (hhd 1 rfl) (by simp [substantialTrapGame, substantialTrapArcSrc])
    · exact absurd (hhd 2 rfl) (by simp [substantialTrapGame, substantialTrapArcSrc])

private theorem trapPath1_eq_or {M δ : ℝ} (p : (substantialTrapGame M δ).Path 1) :
    p = trapPath1Expensive M δ ∨ p = trapPath1Cheap M δ := by
  obtain ⟨q, hchain, _, hhd, hnil, _⟩ := p
  rcases q with _ | ⟨e, qs⟩
  · exact absurd (hnil rfl) (by simp [substantialTrapGame])
  · fin_cases e
    · exact absurd (hhd 0 rfl) (by simp [substantialTrapGame, substantialTrapArcSrc])
    · rcases qs with _ | ⟨e₂, _⟩
      · exact Or.inl rfl
      · have hc := (List.isChain_cons_cons.mp hchain).1
        fin_cases e₂ <;>
          simp [substantialTrapGame, substantialTrapArcSrc, substantialTrapArcTgt] at hc
    · rcases qs with _ | ⟨e₂, _⟩
      · exact Or.inr rfl
      · have hc := (List.isChain_cons_cons.mp hchain).1
        fin_cases e₂ <;>
          simp [substantialTrapGame, substantialTrapArcSrc, substantialTrapArcTgt] at hc

/-- **Exercise 19.12(b)** ([TardosWexler2007], p. 514): a terminal state of `(ε / k)`-substantial
best-response dynamics need not be an approximate Nash equilibrium — for every `ε > 0` and every
factor `R > 0`, there is a 2-player fair connection game with nonnegative edge costs and a profile
`s` admitting no `(ε / 2)`-substantial move, yet player `1` can unilaterally reduce its cost by a
factor strictly exceeding `R`. -/
theorem exists_no_substantial_move_cost_ratio_gt {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ (G : FairConnectionGame (Fin 2) (Fin 4) (Fin 3)) (s : ∀ i, G.Path i) (a : G.Path 1),
      (∀ e, 0 ≤ G.edgeCost e) ∧
      (∀ t, ¬ IsSubstantialStep G.toCostGame G.potential (ε / 2) s t) ∧
      0 < G.toCostGame.cost 1 (Function.update s 1 a) ∧
      R * G.toCostGame.cost 1 (Function.update s 1 a) < G.toCostGame.cost 1 s := by
  let M : ℝ := 2 / ε + 1
  let δ : ℝ := 1 / (R + 1)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let G := substantialTrapGame M δ
  let s : ∀ i, G.Path i := fun i =>
    match i with
    | 0 => trapPath0 M δ
    | 1 => trapPath1Expensive M δ
  have hcost_prof : ∀ (b : Bool),
      let prof : ∀ i, G.Path i := fun i =>
        match i with
        | 0 => trapPath0 M δ
        | 1 => if b then trapPath1Expensive M δ else trapPath1Cheap M δ
      G.toCostGame.cost 1 prof = (if b then 1 else δ) ∧
      G.potential prof = M + (if b then 1 else δ) := by
    intro b prof
    have hload0 : G.edgeLoad prof 0 = 1 :=
      Finset.card_eq_one.mpr ⟨0, Finset.ext fun j => by
        fin_cases j <;> cases b <;>
          simp [prof, G, FairConnectionGame.pathEdges, FairConnectionGame.Path.arcs, trapPath0,
            trapPath1Expensive, trapPath1Cheap]⟩
    have hload1 : G.edgeLoad prof 1 = if b then 1 else 0 := by
      cases b
      · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
          fin_cases j <;> simp [prof, G, FairConnectionGame.pathEdges, FairConnectionGame.Path.arcs,
            trapPath0, trapPath1Cheap] at hj)
      · exact Finset.card_eq_one.mpr ⟨1, Finset.ext fun j => by
          fin_cases j <;> simp [prof, G, FairConnectionGame.pathEdges, FairConnectionGame.Path.arcs,
            trapPath0, trapPath1Expensive]⟩
    have hload2 : G.edgeLoad prof 2 = if b then 0 else 1 := by
      cases b
      · exact Finset.card_eq_one.mpr ⟨1, Finset.ext fun j => by
          fin_cases j <;> simp [prof, G, FairConnectionGame.pathEdges, FairConnectionGame.Path.arcs,
            trapPath0, trapPath1Cheap]⟩
      · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
          fin_cases j <;> simp [prof, G, FairConnectionGame.pathEdges, FairConnectionGame.Path.arcs,
            trapPath0, trapPath1Expensive] at hj)
    constructor
    · rw [FairConnectionGame.toCostGame_cost]
      cases b
      · change ∑ e ∈ ({2} : Finset (Fin 3)), G.edgeCost e / (G.edgeLoad prof e : ℝ) = δ
        rw [Finset.sum_singleton, hload2]
        simp [G, substantialTrapGame]
      · change ∑ e ∈ ({1} : Finset (Fin 3)), G.edgeCost e / (G.edgeLoad prof e : ℝ) = 1
        rw [Finset.sum_singleton, hload1]
        simp [G, substantialTrapGame]
    · rw [FairConnectionGame.potential_eq, Fin.sum_univ_three, hload0, hload1, hload2]
      cases b <;> simp [G, substantialTrapGame, harmonic_succ]
  have hs_eq : s = fun i =>
      match i with
      | 0 => trapPath0 M δ
      | 1 => if true then trapPath1Expensive M δ else trapPath1Cheap M δ := rfl
  have hupd_eq : Function.update s 1 (trapPath1Cheap M δ) = fun i =>
      match i with
      | 0 => trapPath0 M δ
      | 1 => if false then trapPath1Expensive M δ else trapPath1Cheap M δ := by
    funext i; fin_cases i <;> rfl
  have hΦ_s : G.potential s = M + 1 := by
    have h := (hcost_prof true).2
    simpa only [hs_eq, ↓reduceIte] using h
  have hc_s : G.toCostGame.cost 1 s = 1 := by
    have h := (hcost_prof true).1
    simpa only [hs_eq, ↓reduceIte] using h
  have hΦ_dev : G.potential (Function.update s 1 (trapPath1Cheap M δ)) = M + δ := by
    have h := (hcost_prof false).2
    simpa only [hupd_eq, Bool.false_eq_true, ↓reduceIte] using h
  have hc_dev : G.toCostGame.cost 1 (Function.update s 1 (trapPath1Cheap M δ)) = δ := by
    have h := (hcost_prof false).1
    simpa only [hupd_eq, Bool.false_eq_true, ↓reduceIte] using h
  refine ⟨G, s, trapPath1Cheap M δ, ?_, ?_, ?_, ?_⟩
  · intro e; fin_cases e <;> simp only [G, substantialTrapGame] <;> linarith
  · rintro t ⟨⟨i, a, rfl, himp⟩, hsub⟩
    match i with
    | 0 =>
      have ha := trapPath0_unique a
      have hsame : Function.update s 0 a = s := by
        funext j; fin_cases j
        · simp [s, ha]
        · rfl
      rw [hsame] at himp
      exact lt_irrefl _ himp
    | 1 =>
      rcases trapPath1_eq_or a with rfl | rfl
      · have hsame : Function.update s 1 (trapPath1Expensive M δ) = s := by
          funext j; fin_cases j <;> rfl
        rw [hsame] at himp
        exact lt_irrefl _ himp
      · rw [hΦ_s, hΦ_dev] at hsub
        have hεM : 1 < (ε / 2) * (M + 1) := by
          have : (ε / 2) * (2 / ε + 2) = 1 + ε := by field_simp
          dsimp only [M]; linarith
        linarith
  · rw [hc_dev]; exact hδ_pos
  · rw [hc_s, hc_dev]
    dsimp only [δ]
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith

end SubstantialMoves

end Cslib.GameTheory

