/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Query.Select.LowerBound
meta import CslibFrontier.Algorithms.Lean.Query.Select.Defs
meta import CslibFrontier.Algorithms.Lean.Query.Select.SecondMin.Tournament
meta import Mathlib.Data.Fin.VecNotation

/-!
# Comparison lower bounds for general-rank selection

Checks concrete values of the adversary and Fussenegger–Gabow lower bounds, bridges to
`Cslib.Query.select`, `findMin`, `findSecondMin`, and `medianFive`, and negative witnesses showing
that outsider and self comparisons cannot circumvent the bounds.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.SelectLowerBounds

open Cslib Cslib.Query

private def leOracle : {ι : Type} → LEQuery ℕ ι → ι :=
  LEQuery.oracleOf fun a b => decide (a ≤ b)

private def advBound (n k : ℕ) : ℕ :=
  n - 1 + min k (n - 1 - k)

private def fgBound (n k : ℕ) : ℕ :=
  max (k + Nat.clog 2 (n.choose (k + 1))) (n - 1 - k + Nat.clog 2 (n.choose k))

-- Concrete values of the adversary bound: `n - 1` at the extremes and `⌊3(n - 1)/2⌋` at the median.
example : advBound 5 0 = 4 := rfl
example : advBound 5 4 = 4 := rfl
example : advBound 1 0 = 0 := rfl
example : advBound 3 1 = 3 := rfl
example : advBound 5 2 = 6 := rfl
example : advBound 7 3 = 9 := rfl
example : advBound 9 4 = 12 := rfl
example : advBound 101 50 = 150 := rfl

-- Concrete values of the Fussenegger–Gabow bound: recovers `n - 1` for min, Kislitsyn's
-- `n + ⌈log₂ n⌉ - 2` for second-min, and `6` for the median of five.
example : fgBound 5 0 = 4 := by decide
example : fgBound 5 1 = 6 := by decide
example : fgBound 8 1 = 9 := by decide
example : fgBound 3 1 = 3 := by decide
example : fgBound 5 2 = 6 := by decide

-- Concrete evaluations and comparison counts of `medianFive` and `select`.
#guard (medianFive ![40, 10, 50, 20, 30]).eval leOracle == 30
#guard (medianFive ![40, 10, 50, 20, 30]).countQueries leOracle == 6
#guard (select 2 [40, 10, 50, 20, 30]).eval leOracle == some 30

-- Bridges to `Cslib.Query.select` yield concrete `LowerBound` instances over `ℕ`.
example : LowerBound (fun xs : List ℕ => select ((xs.length - 1) / 2) xs) List.length
    (fun n => n - 1 + (n - 1) / 2) :=
  (select_isRankSelectAlg (fun n => (n - 1) / 2)).lowerBound_median_adversary_infinite

example : LowerBound (fun xs : List ℕ => select 2 xs) List.length
    (fun n => if 2 < n then
      max (2 + Nat.clog 2 (n.choose 3)) (n - 1 - 2 + Nat.clog 2 (n.choose 2)) else 0) :=
  (select_isRankSelectAlg (fun _ => 2)).lowerBound_fusseneggerGabow_infinite

-- Bridges from `findMin` and `findSecondMin` recover the general-rank bounds.
example : IsRankSelectAlg (fun _ => 0) (findMin (α := ℕ)) :=
  findMin_isMinAlg.toIsRankSelectAlg

example : IsRankSelectAlg (fun _ => 1) (findSecondMin (α := ℕ)) :=
  findSecondMin_isSecondMinAlg.toIsRankSelectAlg

-- Universal `n - 1` bound holds against every linear order, including the standard `ℕ` order.
example : 4 ≤ (some <$> medianFive ![0, 1, 2, 3, 4]).countQueries leOracle := by
  have h := (medianFive_selectsRankOn ![0, 1, 2, 3, 4]).length_sub_one_le_countQueries
    (by decide) (· ≤ ·) leOracle (fun _ _ => rfl)
  simpa using h

-- Optimality of `medianFive`: every valid 5-element median program needs at least 6 comparisons.
example {p : FreeM (LEQuery ℕ) (Option ℕ)} (hp : SelectsRankOn [0, 1, 2, 3, 4] 2 p) :
    ∃ f : ℕ → ℕ → Bool, IsLinearOrder ℕ (fun a b => f a b = true) ∧
      6 ≤ p.countQueries (LEQuery.oracleOf f) := by
  have hx : Function.Injective (![0, 1, 2, 3, 4] : Fin 5 → ℕ) := by decide
  obtain ⟨f, hf, hle⟩ := hp.exists_medianFive_countQueries_le hx leOracle
  rw [medianFive_countQueries] at hle
  exact ⟨f, hf, hle⟩

-- Negative witness on 3 elements: two queries (including outsider and self comparisons) cannot
-- determine the median of `[0, 1, 2]`.
private def twoQueries : FreeM (LEQuery ℕ) (Option ℕ) := do
  let _ ← LEQuery.ask 99 0
  let _ ← LEQuery.ask 99 99
  return some 1

example : ¬ SelectsRankOn [0, 1, 2] 1 twoQueries := by
  intro hp
  obtain ⟨f, -, hc⟩ := hp.exists_adversary_le_countQueries (by decide) (by decide)
  change 3 ≤ twoQueries.countQueries _ at hc
  simp [twoQueries, LEQuery.ask] at hc

-- Negative witness on 5 elements: five queries (including outsider and self comparisons) cannot
-- determine the median of `[0, 1, 2, 3, 4]`.
private def fiveQueries : FreeM (LEQuery ℕ) (Option ℕ) := do
  let _ ← LEQuery.ask 0 1
  let _ ← LEQuery.ask 2 3
  let _ ← LEQuery.ask 99 4
  let _ ← LEQuery.ask 99 99
  let _ ← LEQuery.ask 1 3
  return some 2

example : ¬ SelectsRankOn [0, 1, 2, 3, 4] 2 fiveQueries := by
  intro hp
  have hx : Function.Injective (![0, 1, 2, 3, 4] : Fin 5 → ℕ) := by decide
  obtain ⟨f, -, hc⟩ := hp.exists_medianFive_countQueries_le hx leOracle
  rw [medianFive_countQueries] at hc
  simp [fiveQueries, LEQuery.ask] at hc

-- Flipping a rank-`k` selector gives a valid rank-`(n - 1 - k)` selector.
example : SelectsRankOn [0, 1, 2, 3, 4] 2 (flipQueries (some <$> medianFive ![0, 1, 2, 3, 4])) :=
  (medianFive_selectsRankOn ![0, 1, 2, 3, 4]).flip (by decide)

end CslibFrontierTests.SelectLowerBounds
