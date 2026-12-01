/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Congestion.AsymmetricScheduling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Asymmetric parallel-link scheduling games

Checked witnesses and boundary tests for
`CslibFrontier.GameTheory.Congestion.AsymmetricScheduling`:

* **Directed routing reduction (Exercise 18.3(a))**: on a concrete 2-player, 3-link asymmetric
  scheduling game where players have distinct allowed subsets (`{0, 1}` vs. `{1, 2}`), the
  reduction `toAtomicRoutingGame` produces a directed routing game using only the original link
  latencies plus `0`, preserving pure Nash equilibria and social costs exactly.
* **Tightness witnesses (Exercise 18.3(b))**:
  * `weightedChain 2` achieves exact pure-Nash social-cost ratio `3 * φ² / (2 + φ²) > 2` (and
    `exists_weighted_socialCost_gt_mul_of_lt_golden` exceeds `13 / 5 < (3 + √5) / 2`).
  * `unweightedTreeTail 1 1` has exact pure-Nash social cost `12` against optimal `20 / 3` (ratio
    `9 / 5`), and `exists_unweighted_socialCost_gt_mul_of_lt_five_halves` exceeds `12 / 5 < 5 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.AsymmetricScheduling

open Cslib.GameTheory AsymmetricSchedulingGame

/-- Concrete 2-player, 3-link asymmetric scheduling game: player `0` (weight `1`) chooses from
`{0, 1}`, player `1` (weight `2`) chooses from `{1, 2}`, and link `e` has latency `x` (for `e < 2`)
or `4` (for `e = 2`). -/
def twoPlayerAsym : AsymmetricSchedulingGame (Fin 2) (Fin 3) where
  allowed i := if i = 0 then {0, 1} else {1, 2}
  weight i := if i = 0 then 1 else 2
  latency e x := if e = 2 then 4 else x

theorem twoPlayerAsym_hasAffine : twoPlayerAsym.HasAffineLatencies :=
  ⟨fun e => if e = 2 then 0 else 1, fun e => if e = 2 then 4 else 0,
    fun e => by fin_cases e <;> norm_num,
    fun e => by fin_cases e <;> norm_num,
    fun e x => by fin_cases e <;> simp [toWeightedCongestionGame, twoPlayerAsym]⟩

/-- The Exercise 18.3(a) directed routing reduction preserves affine latencies, pure Nash
equilibria, and social costs on `twoPlayerAsym`, using only original latencies and `0`. -/
example :
    let s : ∀ i, twoPlayerAsym.Strategy i :=
      fun i => if hi : i = 0 then ⟨0, by simp [twoPlayerAsym, hi]⟩
        else ⟨1, by simp [twoPlayerAsym, hi]⟩
    twoPlayerAsym.toAtomicRoutingGame.toWeightedCongestionGame.HasAffineLatencies ∧
      (∀ a, (∃ e, twoPlayerAsym.toAtomicRoutingGame.latency a = twoPlayerAsym.latency e) ∨
        twoPlayerAsym.toAtomicRoutingGame.latency a = fun _ => 0) ∧
      twoPlayerAsym.toAtomicRoutingGame.toCostGame.IsPureNash
        (fun j => twoPlayerAsym.reductionPath (s j)) ∧
      twoPlayerAsym.toAtomicRoutingGame.toCostGame.socialCost
        (fun j => twoPlayerAsym.reductionPath (s j)) = 5 := by
  intro s
  have hs_ne : twoPlayerAsym.toCostGame.IsPureNash s := by
    intro i a
    rcases a with ⟨e, he⟩
    fin_cases i <;> fin_cases e
    · have hEq : (⟨0, he⟩ : twoPlayerAsym.Strategy 0) = s 0 := Subtype.ext (by simp [s])
      change twoPlayerAsym.toCostGame.cost 0 s ≤
        twoPlayerAsym.toCostGame.cost 0 (Function.update s 0 ⟨0, he⟩)
      rw [hEq, Function.update_eq_self]
    · change twoPlayerAsym.toCostGame.cost 0 s ≤
        twoPlayerAsym.toCostGame.cost 0 (Function.update s 0 ⟨1, he⟩)
      rw [toCostGame_cost, toCostGame_cost, Function.update_self, load_eq_sum, load_eq_sum]
      norm_num [s, twoPlayerAsym, Finset.sum_filter, Fin.sum_univ_two, Function.update_apply]
    · simp [twoPlayerAsym] at he
    · simp [twoPlayerAsym] at he
    · have hEq : (⟨1, he⟩ : twoPlayerAsym.Strategy 1) = s 1 := Subtype.ext (by simp [s])
      change twoPlayerAsym.toCostGame.cost 1 s ≤
        twoPlayerAsym.toCostGame.cost 1 (Function.update s 1 ⟨1, he⟩)
      rw [hEq, Function.update_eq_self]
    · change twoPlayerAsym.toCostGame.cost 1 s ≤
        twoPlayerAsym.toCostGame.cost 1 (Function.update s 1 ⟨2, he⟩)
      rw [toCostGame_cost, toCostGame_cost, Function.update_self, load_eq_sum, load_eq_sum]
      norm_num [s, twoPlayerAsym, Finset.sum_filter, Fin.sum_univ_two, Function.update_apply]
  have hsc : twoPlayerAsym.toCostGame.socialCost s = 5 := by
    simp only [CostGame.socialCost, Fin.sum_univ_two, toCostGame_cost, load_eq_sum]
    norm_num [s, twoPlayerAsym, Finset.sum_filter, Fin.sum_univ_two]
  refine ⟨twoPlayerAsym_hasAffine.toAtomicRoutingGame,
    twoPlayerAsym.toAtomicRoutingGame_latency_mem,
    (twoPlayerAsym.toAtomicRoutingGame_isPureNash_iff s).2 hs_ne,
    (twoPlayerAsym.toAtomicRoutingGame_socialCost_eq s).trans hsc⟩

/-- Concrete check of `unweightedTreeTail 1 1`: pure Nash cost `12` vs. benchmark `20 / 3`. -/
example :
    (unweightedTreeTail 1 1).toCostGame.IsPureNash (treeTailNE 1 1) ∧
      (unweightedTreeTail 1 1).toCostGame.socialCost (treeTailNE 1 1) = 12 ∧
      (unweightedTreeTail 1 1).toCostGame.socialCost (treeTailOpt 1 1) = 20 / 3 := by
  refine ⟨isPureNash_treeTailNE 1 le_rfl, ?_, ?_⟩
  · rw [socialCost_treeTailNE 1 le_rfl]; norm_num
  · rw [socialCost_treeTailOpt 1 le_rfl]; norm_num

/-- Unweighted asymmetric affine scheduling exceeds `12 / 5` (approaching `5 / 2`). -/
example :
    ∃ (k L : ℕ) (s s' : ∀ p, (unweightedTreeTail k L).Strategy p),
      (unweightedTreeTail k L).HasAffineLatencies ∧
      (∀ p, (unweightedTreeTail k L).weight p = 1) ∧
      (unweightedTreeTail k L).toCostGame.IsPureNash s ∧
      0 < (unweightedTreeTail k L).toCostGame.socialCost s' ∧
      12 / 5 * (unweightedTreeTail k L).toCostGame.socialCost s' <
        (unweightedTreeTail k L).toCostGame.socialCost s :=
  exists_unweighted_socialCost_gt_mul_of_lt_five_halves (by norm_num)

/-- Weighted asymmetric affine scheduling exceeds `13 / 5` (approaching `(3 + √5) / 2`). -/
example :
    ∃ (L : ℕ) (s s' : ∀ i, (weightedChain L).Strategy i),
      (weightedChain L).HasAffineLatencies ∧
      (∀ i, 0 < (weightedChain L).weight i) ∧
      (weightedChain L).toCostGame.IsPureNash s ∧
      0 < (weightedChain L).toCostGame.socialCost s' ∧
      13 / 5 * (weightedChain L).toCostGame.socialCost s' <
        (weightedChain L).toCostGame.socialCost s := by
  refine exists_weighted_socialCost_gt_mul_of_lt_golden ?_
  have hsqrt : (11 / 5 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end CslibFrontierTests.GameTheory.AsymmetricScheduling
