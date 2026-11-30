/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Congestion.AtomicSplittable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Atomic splittable selfish routing

Checked witnesses and boundary cases for
`CslibFrontier.GameTheory.Congestion.AtomicSplittable`:

* **Single-player Pigou optimality**: a single atomic splittable player on Pigou's linear network
  internalizes its own congestion and routes `(1 / 2, 1 / 2)` (optimal cost `3 / 4`), in contrast
  to the nonatomic Wardrop equilibrium `(1, 0)` (cost `1`), while splitting that single player into
  two half-demand players increases equilibrium cost to `7 / 9` (`(2 / 3, 1 / 3)`).
* **Multicommodity player-splitting paradox (Exercise 18.9)**: on `splittingParadoxGame`, splitting
  player `0` preserves optimal cost `5 / 2` while strictly decreasing the unique equilibrium cost
  from `64 / 25` (`PoA = 128 / 125`) to `124 / 49` (`PoA = 248 / 245`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.AtomicSplittable

open Cslib.GameTheory AtomicSplittableGame

/-- Single-player atomic splittable Pigou network (`c_0(x) = x`, `c_1(x) = 1`, rate `1`). -/
def singlePlayerPigou : AtomicSplittableGame Unit Unit (Fin 2) (Fin 2) where
  commodity _ := ()
  resources p := {p}
  playerCommodity _ := ()
  rate _ := 1
  latency e x := if e = 0 then x else 1

/-- In `singlePlayerPigou`, the even split `(1 / 2, 1 / 2)` is both socially optimal and an atomic
splittable equilibrium (cost `3 / 4`), whereas routing all traffic on link `0` is not an
equilibrium. -/
example :
    let f : Unit → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
    let g : Unit → Fin 2 → ℝ := fun _ => ![1, 0]
    singlePlayerPigou.IsEquilibrium f ∧
      singlePlayerPigou.IsOptimal f ∧
      singlePlayerPigou.cost f = 3 / 4 ∧
      ¬ singlePlayerPigou.IsEquilibrium g := by
  intro f g
  have hcost (h : Unit → Fin 2 → ℝ) :
      singlePlayerPigou.cost h = h () 0 * h () 0 + h () 1 := by
    rw [singlePlayerPigou.cost_eq_sum_edgeFlow, Fin.sum_univ_two]
    simp [edgeFlow, playerEdgeFlow, singlePlayerPigou, Finset.sum_filter]
  have hf_opt : singlePlayerPigou.IsOptimal f := by
    refine ⟨fun _ => ⟨fun p => by fin_cases p <;> norm_num [f],
        fun p hp => (hp rfl).elim,
        by simp [singlePlayerPigou, f, Fin.sum_univ_two]; norm_num⟩,
      fun h hh => ?_⟩
    rw [hcost f, hcost h]
    have hsum : h () 0 + h () 1 = 1 := by
      simpa [singlePlayerPigou, Fin.sum_univ_two] using (hh ()).sum_eq
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (h () 0 - 1 / 2)]
  have hg_not_opt : ¬ singlePlayerPigou.IsOptimal g := by
    intro hopt
    have hle := hopt.2 f hf_opt.1
    rw [hcost g, hcost f] at hle
    norm_num [f, g] at hle
  refine ⟨(singlePlayerPigou.isEquilibrium_iff_isOptimal_of_unique f).2 hf_opt, hf_opt,
    by rw [hcost f]; norm_num [f],
    fun h => hg_not_opt ((singlePlayerPigou.isEquilibrium_iff_isOptimal_of_unique g).1 h)⟩

/-- Checked witness of Exercise 18.9: splitting player `0` in `splittingParadoxGame` keeps optimal
cost `5 / 2` unchanged and lowers the price of anarchy from `128 / 125` to `248 / 245`. -/
example :
    splittingParadoxGame.cost splittingParadoxOpt = 5 / 2 ∧
      (splittingParadoxGame.splitPlayer 0).cost (splitFlow 0 splittingParadoxOpt) = 5 / 2 ∧
      splittingParadoxGame.cost splittingParadoxEq /
          splittingParadoxGame.cost splittingParadoxOpt = 128 / 125 ∧
      (splittingParadoxGame.splitPlayer 0).cost splittingParadoxSplitEq /
          (splittingParadoxGame.splitPlayer 0).cost (splitFlow 0 splittingParadoxOpt) = 248 / 245 ∧
      (splittingParadoxGame.splitPlayer 0).cost splittingParadoxSplitEq <
        splittingParadoxGame.cost splittingParadoxEq := by
  obtain ⟨_, _, hopt1, hopt2, _, _, hall⟩ := splitting_strictly_decreases_equilibrium_cost
  obtain ⟨h2, h1, hlt⟩ := hall splittingParadoxEq splittingParadoxSplitEq
    splittingParadoxEq_isEquilibrium.1 splittingParadoxSplitEq_isEquilibrium.1
  rw [hopt1, hopt2, h1, h2]
  norm_num

end CslibFrontierTests.GameTheory.AtomicSplittable
