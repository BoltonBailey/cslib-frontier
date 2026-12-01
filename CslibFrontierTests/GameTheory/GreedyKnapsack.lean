/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.GreedyKnapsack
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the greedy 1/2-approximate DSIC knapsack auction

Concrete checked witnesses exercising `CslibFrontier.GameTheory.SingleParameter.GreedyKnapsack`:

* **Step-3 switch witness (`step3_switch_witness`):** two bidders with capacity `W = 1`, bidder `0`
  having `(b₀, w₀) = (1, 1/4)` (bang-per-buck `4`) and bidder `1` having `(b₁, w₁) = (3, 1)`
  (bang-per-buck `3`). Step 2 selects only `{0}` (surplus `1`), while Step 3 switches to `{1}`
  (surplus `3`), achieving optimal welfare `3`; checks DSIC, IR, normalization, feasibility, and
  `two_mul_welfare_ge`.
* **Small-item `(1 - α)`-approximation witness (`small_items_witness`):** three equal-size bidders
  `w = ![1/3, 1/3, 1/3]` with `W = 1` and `α = 1/3`, instantiating
  `one_sub_mul_welfare_le_prefixValue`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.GreedyKnapsack

open Cslib.GameTheory.SingleParameter Cslib.GameTheory.SingleParameter.GreedyKnapsack

/-! ### 1. Step-3 switch witness (small high-density bidder vs large valuable bidder) -/

private noncomputable def weights2 : Fin 2 → ℝ := ![1 / 4, 1]
private def bids2 : Fin 2 → ℝ := ![1, 3]

private theorem weights2_pos : ∀ i : Fin 2, 0 < weights2 i := fun i => by
  fin_cases i <;> norm_num [weights2]

private theorem weights2_fit : ∀ i : Fin 2, weights2 i ≤ 1 := fun i => by
  fin_cases i <;> norm_num [weights2]

/-- On `w = ![1/4, 1]`, `b = ![1, 3]`, `W = 1`: bidder `0` has higher bang-per-buck (`4 > 3`) so
`prefixWinners = {0}` (surplus `1`), while `singleWinners = {1}` (surplus `3`). Step 3 selects
bidder `1`, achieving optimal surplus `3`, and `mechanism weights2 1` is DSIC, IR, and
normalized. -/
theorem step3_switch_witness :
    (mechanism weights2 1).IsDSIC ∧
    (mechanism weights2 1).IsIR ∧
    (mechanism weights2 1).IsNormalized ∧
    allocation weights2 1 bids2 ∈ knapsackFeasible weights2 1 ∧
    allocation weights2 1 bids2 0 = 0 ∧
    allocation weights2 1 bids2 1 = 1 ∧
    ∀ y ∈ knapsackFeasible weights2 1,
      ∑ i : Fin 2, bids2 i * y i ≤ 2 * ∑ i : Fin 2, bids2 i * allocation weights2 1 bids2 i := by
  have hdsic := mechanism_isDSIC weights2_pos 1
  have hir := mechanism_isIR weights2 1
  have hnorm := mechanism_isNormalized weights2 1
  have hfeas := allocation_mem_knapsackFeasible (fun i => (weights2_pos i).le) zero_le_one bids2
  have hdb01 : MultiUnit.Beats (fun i => bids2 i / weights2 i) 0 1 :=
    Or.inl (by norm_num [weights2, bids2])
  have hndb10 : ¬ MultiUnit.Beats (fun i => bids2 i / weights2 i) 1 0 := by
    rintro (h | ⟨h, _⟩) <;> norm_num [weights2, bids2] at h
  have hdp0 : densityPrefix weights2 bids2 0 = {0} := by
    ext j; match j with
    | 0 => simp [densityPrefix]
    | 1 => simp [densityPrefix, hndb10]
  have hdp1 : densityPrefix weights2 bids2 1 = Finset.univ := by
    ext j; match j with
    | 0 => simp [densityPrefix, hdb01]
    | 1 => simp [densityPrefix]
  have hpre : prefixWinners weights2 1 bids2 = {0} := by
    ext j; match j with
    | 0 =>
      simp only [prefixWinners, Finset.mem_filter, Finset.mem_univ, true_and, hdp0,
        Finset.sum_singleton, Finset.mem_singleton, iff_true]
      norm_num [weights2]
    | 1 =>
      simp only [prefixWinners, Finset.mem_filter, Finset.mem_univ, true_and, hdp1,
        Fin.sum_univ_two, Finset.mem_singleton]
      constructor
      · intro h; norm_num [weights2] at h
      · intro h; exact absurd h (by decide)
  have hsing : singleWinners weights2 1 bids2 = {1} := by
    ext j; match j with
    | 0 =>
      simp only [singleWinners, Finset.mem_filter, Finset.mem_univ, true_and, IsBestSingle,
        Finset.mem_singleton]
      constructor
      · intro h
        have h01 := h.2 1 (by norm_num [weights2]) (by decide)
        rcases h01 with hlt | ⟨heq, _⟩
        · norm_num [bids2] at hlt
        · norm_num [bids2] at heq
      · intro h; exact absurd h (by decide)
    | 1 =>
      simp only [singleWinners, Finset.mem_filter, Finset.mem_univ, true_and, IsBestSingle,
        Finset.mem_singleton, iff_true]
      refine ⟨by norm_num [weights2], fun k _ hk1 => ?_⟩
      match k with
      | 0 => exact Or.inl (by norm_num [bids2])
      | 1 => exact absurd rfl hk1
  have hgw : greedyWinners weights2 1 bids2 = {1} := by
    simp only [greedyWinners, hpre, hsing, Finset.sum_singleton]
    have hlt : ¬ bids2 1 ≤ bids2 0 := by norm_num [bids2]
    exact ite_eq_right hlt
  have ha0 : allocation weights2 1 bids2 0 = 0 := by simp [allocation, hgw]
  have ha1 : allocation weights2 1 bids2 1 = 1 := by simp [allocation, hgw]
  refine ⟨hdsic, hir, hnorm, hfeas, ha0, ha1, fun y hy => ?_⟩
  exact two_mul_welfare_ge weights2_pos weights2_fit
    (fun i => by fin_cases i <;> norm_num [bids2]) hy

/-! ### 2. Small-item `(1 - α)`-approximation check -/

private noncomputable def weights3 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
private def bids3 : Fin 3 → ℝ := ![4, 3, 2]

/-- With `W = 1`, `α = 1/3`, and `w = ![1/3, 1/3, 1/3]`, step 2 alone (`prefixWinners`) achieves
at least `2/3` of optimal welfare on every knapsack-feasible allocation. -/
theorem small_items_witness :
    ∀ y ∈ knapsackFeasible weights3 1,
      (1 - (1 / 3 : ℝ)) * ∑ i : Fin 3, bids3 i * y i ≤
        ∑ j ∈ prefixWinners weights3 1 bids3, bids3 j := fun y hy =>
  one_sub_mul_welfare_le_prefixValue
    (fun i => by fin_cases i <;> norm_num [weights3])
    zero_lt_one (by norm_num)
    (fun i => by fin_cases i <;> norm_num [weights3])
    (fun i => by fin_cases i <;> norm_num [bids3])
    hy

end CslibFrontierTests.GameTheory.GreedyKnapsack
