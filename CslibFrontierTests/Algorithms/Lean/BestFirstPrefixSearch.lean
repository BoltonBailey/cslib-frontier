/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.BestFirstPrefixSearch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Best-First Monotone Prefix-Cost Search

Ordinary-import (`module`, no `import all`) client checks for
`CslibFrontier.Algorithms.Lean.BestFirstPrefixSearch`:

* a tied-cost instance on `Fin 3` at `depth = 3` where branches `0` and `1` tie for the optimal
  final cost `5` and branch `2` also has initial cost `5`, strictly separating the `< d*` lower
  bound (`7`) from the `≤ d*` upper bound (`8`) in `bestFirstSearch_pruning_sandwich`;
* a unique-optimum instance on `Fin 2` at `depth = 3` where the sandwich collapses to exact
  visited-node and expansion counts;
* the boundary case `depth = 1`, where `res.expansions = 0` and no branch is expanded.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.BestFirstPrefixSearch

open scoped BigOperators
open Cslib.Algorithms.Lean.BestFirstPrefixSearch

private theorem filter_cast_lt {n : ℕ} (f : ℕ → Fin n → ℕ) (d k : ℕ) :
    ∑ j : Fin n, ((Finset.Ico 1 d).filter (fun i ↦ (f i j : ℝ) < (k : ℝ))).card =
    ∑ j : Fin n, ((Finset.Ico 1 d).filter (fun i ↦ f i j < k)).card := by
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Nat.cast_lt]

private theorem filter_cast_le {n : ℕ} (f : ℕ → Fin n → ℕ) (d k : ℕ) :
    ∑ j : Fin n, ((Finset.Ico 1 d).filter (fun i ↦ (f i j : ℝ) ≤ (k : ℝ))).card =
    ∑ j : Fin n, ((Finset.Ico 1 d).filter (fun i ↦ f i j ≤ k)).card := by
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Nat.cast_le]

/-! ### Tied-cost instance (`Fin 3`, `depth = 3`) -/

/-- Integer prefix-cost table on `Fin 3`:
- branch `0`: `1, 2, 5`
- branch `1`: `1, 3, 5`
- branch `2`: `5, 6, 7`
Branches `0` and `1` tie at depth `3` with optimal cost `5`, while branch `2` ties at depth `1`. -/
private def tiedCostNat : ℕ → Fin 3 → ℕ
  | 0, _ => 0
  | 1, j => ![1, 1, 5] j
  | 2, j => ![2, 3, 6] j
  | _ + 3, j => ![5, 5, 7] j

private def tiedCost (i : ℕ) (j : Fin 3) : ℝ := tiedCostNat i j

private theorem tiedCost_mono :
    ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → tiedCost l₁ j ≤ tiedCost l₂ j := by
  intro j _ l₁ l₂ hle
  apply Nat.cast_le.mpr
  fin_cases j <;>
    (match l₁, l₂ with
    | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3
    | 1, 1 | 1, 2 | 1, _ + 3
    | 2, 2 | 2, _ + 3
    | _ + 3, _ + 3 => simp [tiedCostNat]
    | 1, 0 | 2, 0 | 2, 1 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => omega)

private theorem tiedCost_winner_spec :
    let res := bestFirstSearch (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty 3 tiedCost
    (res.winner = 0 ∨ res.winner = 1) ∧ tiedCost 3 res.winner = 5 := by
  have ⟨_, hmin⟩ :=
    bestFirstSearch_optimality (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
      (by omega : 1 ≤ 3) tiedCost tiedCost_mono
  set res := bestFirstSearch (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty 3 tiedCost
  have hle0 : tiedCost 3 res.winner ≤ 5 := by
    simpa [tiedCost, tiedCostNat] using hmin (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 3)))
  match h : res.winner with
  | 0 => simp [h, tiedCost, tiedCostNat]
  | 1 => simp [h, tiedCost, tiedCostNat]
  | 2 =>
    rw [h] at hle0
    norm_num [tiedCost, tiedCostNat] at hle0

/-- On the tied-cost instance, `bestFirstSearch` returns one of the two optimal branches `0` or
`1` with cost `5`. -/
example :
    let res := bestFirstSearch (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty 3 tiedCost
    (res.winner = 0 ∨ res.winner = 1) ∧ tiedCost 3 res.winner = 5 :=
  tiedCost_winner_spec

/-- On the tied-cost instance, the pruning sandwich yields `7 ≤ visited ≤ 8` (strictly separating
the `< d*` and `≤ d*` counts due to the depth-`1` tie on branch `2`) and `4 ≤ expansions ≤ 5`. -/
example :
    let res := bestFirstSearch (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty 3 tiedCost
    7 ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)), res.finalLen j ∧
    ∑ j ∈ (Finset.univ : Finset (Fin 3)), res.finalLen j ≤ 8 ∧
    4 ≤ res.expansions ∧ res.expansions ≤ 5 := by
  have hdStar :
      tiedCost 3
          (bestFirstSearch (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty 3 tiedCost).winner =
        (5 : ℕ) := by
    simpa using tiedCost_winner_spec.2
  have ⟨hlow, hhigh⟩ :=
    bestFirstSearch_pruning_sandwich (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
      (by omega : 1 ≤ 3) tiedCost tiedCost_mono
  have hsum :=
    bestFirstSearch_visited_eq (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
      (by omega : 1 ≤ 3) tiedCost tiedCost_mono
  have hlt_count :
      ∑ j : Fin 3, ((Finset.Ico 1 3).filter (fun i ↦ tiedCost i j < (5 : ℕ))).card = 4 := by
    rw [show tiedCost = fun i j ↦ (tiedCostNat i j : ℝ) from rfl, filter_cast_lt]
    decide
  have hle_count :
      ∑ j : Fin 3, ((Finset.Ico 1 3).filter (fun i ↦ tiedCost i j ≤ (5 : ℕ))).card = 5 := by
    rw [show tiedCost = fun i j ↦ (tiedCostNat i j : ℝ) from rfl, filter_cast_le]
    decide
  dsimp only at hlow hhigh hsum ⊢
  rw [hdStar, hlt_count] at hlow
  rw [hdStar, hle_count] at hhigh
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hcard] at hlow hhigh hsum
  omega

/-! ### Unique-optimum instance (`Fin 2`, `depth = 3`) and `depth = 1` boundary -/

/-- Integer prefix-cost table on `Fin 2` with no ties at the optimal depth-`3` cost `3`:
- branch `0`: `1, 2, 3`
- branch `1`: `2, 4, 5` -/
private def uniqueCostNat : ℕ → Fin 2 → ℕ
  | 0, _ => 0
  | 1, j => ![1, 2] j
  | 2, j => ![2, 4] j
  | _ + 3, j => ![3, 5] j

private def uniqueCost (i : ℕ) (j : Fin 2) : ℝ := uniqueCostNat i j

private theorem uniqueCost_mono :
    ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → uniqueCost l₁ j ≤ uniqueCost l₂ j := by
  intro j _ l₁ l₂ hle
  apply Nat.cast_le.mpr
  fin_cases j <;>
    (match l₁, l₂ with
    | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3
    | 1, 1 | 1, 2 | 1, _ + 3
    | 2, 2 | 2, _ + 3
    | _ + 3, _ + 3 => simp [uniqueCostNat]
    | 1, 0 | 2, 0 | 2, 1 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => omega)

/-- Without ties at `d* = 3`, the winner is uniquely `0`, the pruning sandwich pins the visited
node count to `5`, and the expansion count is `3`. -/
example :
    let res := bestFirstSearch (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty 3 uniqueCost
    res.winner = 0 ∧
    ∑ j ∈ (Finset.univ : Finset (Fin 2)), res.finalLen j = 5 ∧
    res.expansions = 3 := by
  have ⟨_, hmin⟩ :=
    bestFirstSearch_optimality (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (by omega : 1 ≤ 3) uniqueCost uniqueCost_mono
  have ⟨hlow, hhigh⟩ :=
    bestFirstSearch_pruning_sandwich (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (by omega : 1 ≤ 3) uniqueCost uniqueCost_mono
  have hsum :=
    bestFirstSearch_visited_eq (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (by omega : 1 ≤ 3) uniqueCost uniqueCost_mono
  have hwin :
      (bestFirstSearch (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty 3 uniqueCost).winner =
        0 := by
    let res := bestFirstSearch (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty 3 uniqueCost
    have hle0 : uniqueCost 3 res.winner ≤ 3 := by
      simpa [res, uniqueCost, uniqueCostNat] using
        hmin (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 2)))
    match h : res.winner with
    | 0 => rfl
    | 1 =>
      rw [h] at hle0
      norm_num [uniqueCost, uniqueCostNat] at hle0
  have hdStar :
      uniqueCost 3
          (bestFirstSearch (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty 3
            uniqueCost).winner =
        (3 : ℕ) := by
    rw [hwin]; norm_num [uniqueCost, uniqueCostNat]
  have hlt_count :
      ∑ j : Fin 2, ((Finset.Ico 1 3).filter (fun i ↦ uniqueCost i j < (3 : ℕ))).card = 3 := by
    rw [show uniqueCost = fun i j ↦ (uniqueCostNat i j : ℝ) from rfl, filter_cast_lt]
    decide
  have hle_count :
      ∑ j : Fin 2, ((Finset.Ico 1 3).filter (fun i ↦ uniqueCost i j ≤ (3 : ℕ))).card = 3 := by
    rw [show uniqueCost = fun i j ↦ (uniqueCostNat i j : ℝ) from rfl, filter_cast_le]
    decide
  dsimp only at hlow hhigh hsum ⊢
  rw [hdStar, hlt_count] at hlow
  rw [hdStar, hle_count] at hhigh
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  rw [hcard] at hlow hhigh hsum
  exact ⟨hwin, by omega, by omega⟩

/-- At the boundary `depth = 1`, `bestFirstSearch_expansion_bounds` forces `0` expansions and
visited-node count equal to `Ξ.card`. -/
example :
    let res := bestFirstSearch (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty 1 tiedCost
    res.expansions = 0 ∧
    ∑ j ∈ (Finset.univ : Finset (Fin 3)), res.finalLen j = 3 := by
  have ⟨_, hexp_le, hvis_ge, hvis_le⟩ :=
    bestFirstSearch_expansion_bounds (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
      (le_refl 1) tiedCost tiedCost_mono
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hcard] at hexp_le hvis_ge hvis_le
  omega

end CslibFrontierTests.Algorithms.Lean.BestFirstPrefixSearch
