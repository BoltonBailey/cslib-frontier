/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Strategic.IrrationalNash
import Mathlib.Tactic.NormNum

/-!
# Client tests for `CslibFrontier.GameTheory.Strategic.IrrationalNash`

Exercises the public surface of `IrrationalNash.lean`, including both the irrational three-player
witness (no rational Nash equilibrium, non-extreme correlated equilibrium) and a positive rational
boundary witness where a pure Nash equilibrium is an extreme point of `correlatedPolytope`.
-/

public section

namespace CslibFrontierTests.GameTheory.IrrationalNash

open Cslib.GameTheory

theorem test_existsUnique : ∃! p, irrationalThreePlayerGame.IsMixedNash p :=
  existsUnique_isMixedNash_irrationalThreePlayerGame

theorem test_no_pure : ¬ ∃ s, irrationalThreePlayerGame.IsPureNash s :=
  not_exists_isPureNash_irrationalThreePlayerGame

theorem test_irrational_prob : Irrational (irrationalThreePlayerEq 0 true) :=
  irrational_of_isMixedNash_irrationalThreePlayerGame
    (isMixedNash_irrationalThreePlayerGame_iff.2 rfl) 0 true

theorem test_not_extreme_point :
    productWeight irrationalThreePlayerEq ∈ irrationalThreePlayerGame.correlatedPolytope ∧
      productWeight irrationalThreePlayerEq ∉
        irrationalThreePlayerGame.correlatedPolytope.extremePoints ℝ :=
  not_mem_extremePoints_correlatedPolytope_irrationalThreePlayerGame
    (isMixedNash_irrationalThreePlayerGame_iff.2 rfl)

-- Boundary witness: a rational-cost game whose unique correlated equilibrium is a rational extreme
-- point (a strict pure Nash equilibrium), verifying non-vacuity of `correlatedPolytope`.
def strictDominantGame : CostGame (Fin 2) (fun _ => Bool) where
  cost i s := if s i then 0 else 1

theorem strictDominantGame_isPureNash : strictDominantGame.IsPureNash (fun _ => true) := by
  intro i a
  cases a <;> simp [strictDominantGame]

theorem strictDominantGame_mem_extremePoints :
    productWeight (fun _ : Fin 2 => Pi.single true (1 : ℝ)) ∈
      strictDominantGame.correlatedPolytope.extremePoints ℝ := by
  have hpure : strictDominantGame.IsPureNash (fun _ => true) := by
    intro i a
    cases a <;> simp [strictDominantGame]
  have hmem : productWeight (fun _ : Fin 2 => Pi.single true (1 : ℝ)) ∈
      strictDominantGame.correlatedPolytope :=
    ((CostGame.isMixedNash_single_iff strictDominantGame _).2
      hpure).productWeight_mem_correlatedPolytope
  refine mem_extremePoints_iff_left.2 ⟨hmem, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
  have huniq (w : (Fin 2 → Bool) → ℝ) (hw : w ∈ strictDominantGame.correlatedPolytope) :
      w = productWeight (fun _ : Fin 2 => Pi.single true (1 : ℝ)) := by
    have hzero (s : Fin 2 → Bool) (hs : s ≠ fun _ => true) : w s = 0 := by
      have hne : ∃ i : Fin 2, s i = false := by
        by_contra hall
        push Not at hall
        exact hs (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
      obtain ⟨i, hi⟩ := hne
      have hce := hw.2 i (fun _ => true)
      have hle : ∑ t : Fin 2 → Bool, w t * strictDominantGame.cost i t ≤ 0 := by
        simpa [strictDominantGame] using hce
      have hnn : ∀ t : Fin 2 → Bool, 0 ≤ w t * strictDominantGame.cost i t := fun t => by
        dsimp only [strictDominantGame]
        split_ifs
        · simp
        · exact mul_nonneg (hw.1.nonneg t) zero_le_one
      have hzero_sum : ∑ t : Fin 2 → Bool, w t * strictDominantGame.cost i t = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun t _ => hnn t)
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hnn t).1 hzero_sum s
        (Finset.mem_univ s)
      simpa [strictDominantGame, hi] using hs0
    funext s
    rw [productWeight_single]
    by_cases hs : s = fun _ => true
    · subst hs
      have hsum := hw.1.sum_eq_one
      rw [Finset.sum_eq_single (fun _ => true) (fun t _ ht => hzero t ht) (by simp)] at hsum
      simpa using hsum
    · simp [hs, hzero s hs]
  exact huniq w₁ hw₁

end CslibFrontierTests.GameTheory.IrrationalNash
