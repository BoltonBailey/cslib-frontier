/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Congestion.GeneralCostSharing
import CslibFrontier.GameTheory.UtilityGame.ElasticRouting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for general cost sharing and elastic selfish routing

Kernel-checked examples (with zero `native_decide` and zero internal unfolding) exercising
`CslibFrontier.GameTheory.Congestion.GeneralCostSharing` and
`CslibFrontier.GameTheory.UtilityGame.ElasticRouting`:

1. **Nonoblivious priority scheme on a 3-vertex single-sink triangle (Theorem 19.15):**
   instantiates `exists_nonoblivious_costSharing_poa_le_two` on `⊤ : SimpleGraph (Fin 3)` with
   two sources `0, 1` and sink `2`, checking nonnegativity, fairness, budget-balance, pure-NE
   existence, and `PoA ≤ 2`.
2. **Weighted proportional cost sharing (Exercise 19.10):**
   checks that `weightedProportionalCounterexample` is nonnegative, fair, and budget-balanced, yet
   admits no exact potential function.
3. **Substantial moves in fair connection games (Exercise 19.12(a)–(b)):**
   checks both the general geometric step bound and the failure of approximate equilibrium (ratio
   `> 100` at `ε = 1 / 10`).
4. **Elastic atomic selfish routing (Exercise 19.18(a)–(c)):**
   checks pure Nash equilibrium existence, nonnegative equilibrium utilities, Vetta validity, and
   the concrete failure of monotonicity on `nonMonotoneWitness` (`V({0}) = 1 > 0 = V({0, 1})`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.CostSharingElasticRouting

open SimpleGraph Cslib.GameTheory Cslib.GameTheory.UtilityGame

/-- **Theorem 19.15 witness on a 3-vertex complete single-sink network**: two players with sources
`0` and `1` and common sink `2` admit a fair budget-balanced scheme with pure NE existence and
`PoA ≤ 2`. -/
theorem triangle_single_sink_nonoblivious_poa :
    ∃ share : Sym2 (Fin 3) → Fin 2 → Finset (Fin 2) → ℝ,
      let CG : NetworkCostSharingGame (Fin 2)
          (fun i => (⊤ : SimpleGraph (Fin 3)).Path (if i = 0 then 0 else 1) 2) (Sym2 (Fin 3)) :=
        ⟨fun _ p => p.val.edges.toFinset, fun _ => 1, share⟩
      CG.IsNonneg ∧ CG.IsFair ∧ CG.IsBudgetBalanced ∧
      (∃ s, CG.toCostGame.IsPureNash s) ∧
      (∀ s, CG.toCostGame.IsPureNash s →
        ∀ s', CG.toCostGame.socialCost s ≤ 2 * CG.toCostGame.socialCost s') := by
  obtain ⟨share, hnn, hfair, hbb, hex, hpoa⟩ :=
    exists_nonoblivious_costSharing_poa_le_two (⊤ : SimpleGraph (Fin 3)) (fun _ => 1)
      (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 1) (2 : Fin 3)
      (fun _ => zero_le_one) (fun _ => connected_top _ _)
  exact ⟨share, hnn, hfair, hbb, hex, fun s hs => (hpoa s hs).2⟩

/-- **Exercise 19.10 witness**: `weightedProportionalCounterexample` satisfies nonnegativity,
fairness, and budget-balance, yet has no exact potential function. -/
theorem weighted_proportional_axioms_and_no_potential :
    weightedProportionalCounterexample.IsNonneg ∧
      weightedProportionalCounterexample.IsFair ∧
      weightedProportionalCounterexample.IsBudgetBalanced ∧
      ¬ ∃ Φ, weightedProportionalCounterexample.toCostGame.IsExactPotential Φ :=
  ⟨weightedProportionalShare_nonneg (fun i => by fin_cases i <;> norm_num) (fun _ => zero_le_one),
    weightedProportionalShare_fair _ _,
    weightedProportionalShare_budgetBalanced (fun i => by fin_cases i <;> norm_num) _,
    not_exists_isExactPotential_weightedProportional⟩

/-- **Exercise 19.12(a) witness**: a single `(1 / 2)`-substantial unilateral improvement from
potential `2` to `1` satisfies the geometric step bound `1 ≤ (1 / (1 / 2)) * Real.log (2 / 1)`. -/
theorem substantial_step_bound_witness :
    (1 : ℝ) ≤ (1 / (1 / 2 : ℝ)) * Real.log (2 / 1) := by
  let G : CostGame Unit (fun _ => Bool) := ⟨fun _ s => if s () then 1 else 2⟩
  let Φ : (Unit → Bool) → ℝ := fun s => if s () then 1 else 2
  let γ : ℕ → Unit → Bool := fun n _ => n ≠ 0
  have hstep : ∀ r < 1, IsSubstantialStep G Φ (1 / 2) (γ r) (γ (r + 1)) := by
    intro r hr
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    refine ⟨⟨(), true, ?_, ?_⟩, ?_⟩
    · funext u; simp [γ]
    · simp [G, γ]
    · simp [Φ, γ]; norm_num
  simpa only [Nat.cast_one] using substantial_steps_le_div_mul_log (G := G) (Φ := Φ)
    (δ := 1 / 2) (Φ_min := 1) (Φ_max := 2) (by norm_num) (by norm_num) (by norm_num)
    (γ := γ) (t := 1) hstep (by simp [Φ, γ]) (by simp [Φ, γ])

/-- **Exercise 19.12(b) witness**: at `ε = 1 / 10` and `R = 100`, there is a 2-player fair
connection game and profile with no `(1 / 20)`-substantial move where player `1` can reduce its
cost by a factor strictly exceeding `100`. -/
theorem substantial_moves_not_approx_ne_witness :
    ∃ (G : FairConnectionGame (Fin 2) (Fin 4) (Fin 3)) (s : ∀ i, G.Path i) (a : G.Path 1),
      (∀ e, 0 ≤ G.edgeCost e) ∧
      (∀ t, ¬ IsSubstantialStep G.toCostGame G.potential ((1 / 10 : ℝ) / 2) s t) ∧
      0 < G.toCostGame.cost 1 (Function.update s 1 a) ∧
      100 * G.toCostGame.cost 1 (Function.update s 1 a) < G.toCostGame.cost 1 s :=
  exists_no_substantial_move_cost_ratio_gt (by norm_num) (by norm_num)

/-- **Exercise 19.18 witness**: `nonMonotoneWitness` admits a pure Nash equilibrium with
nonnegative player utilities, is a Vetta valid utility game, and fails monotonicity. -/
theorem elastic_routing_valid_not_monotone_witness :
    (∃ s, ElasticRoutingGame.nonMonotoneWitness.toCostGame.IsPureNash s ∧
      ∀ i, 0 ≤ ElasticRoutingGame.nonMonotoneWitness.utility i s) ∧
      ElasticRoutingGame.nonMonotoneWitness.toUtilityGame.IsValid ∧
      ¬ Monotone ElasticRoutingGame.nonMonotoneWitness.toUtilityGame.socialValue := by
  obtain ⟨s, hs⟩ := ElasticRoutingGame.nonMonotoneWitness.exists_isPureNash
  exact ⟨⟨s, hs, fun i => ElasticRoutingGame.nonMonotoneWitness.utility_nonneg_of_isPureNash hs i⟩,
    ElasticRoutingGame.nonMonotoneWitness_isValid,
    ElasticRoutingGame.not_monotone_nonMonotoneWitness⟩

end CslibFrontierTests.GameTheory.CostSharingElasticRouting
