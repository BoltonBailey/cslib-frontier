/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Ranks
import CslibFrontier.Foundations.Data.Finset.OrderGlue

/-!
# Sentinels and pivot cuts for rank refinement

Virtually adjoining zero and a value above every key turns the first and
last intervals into ordinary half-open pivot intervals.

## Main results

* `pivot_monotone` and `pivot_bracket` bracket a query between two consecutive
  cuts at indices determined by its strict rank.
* `intervalCount_consecutive_pivots` bounds the number of pivots in any such
  half-open interval by one.
-/

public section

namespace Cslib.Algorithms.Cole

open Finset (orderedRank orderedRank_le_card)
open ForMathlib.Finset (card_filter_lt_orderEmbOfFin)

/-- The cut at zero, at an ordinary pivot, or at the upper sentinel. -/
@[expose] def pivot (pivots : Finset ℕ) (ceiling i : ℕ) : ℕ :=
  if i = 0 then 0
  else if h : i - 1 < pivots.card then pivots.orderEmbOfFin rfl ⟨i - 1, h⟩
  else ceiling

theorem pivot_zero (pivots : Finset ℕ) (ceiling : ℕ) :
    pivot pivots ceiling 0 = 0 := by simp [pivot]

theorem pivot_end (pivots : Finset ℕ) (ceiling : ℕ) :
    pivot pivots ceiling (pivots.card + 1) = ceiling := by simp [pivot]

theorem pivot_entry (pivots : Finset ℕ) (ceiling : ℕ) {i : ℕ}
    (positive : 0 < i) (within : i ≤ pivots.card) :
    pivot pivots ceiling i = pivots.orderEmbOfFin rfl ⟨i - 1, by omega⟩ := by
  simp only [pivot, ite_eq_right positive.ne', dite_eq_left (show i - 1 < pivots.card by omega)]

theorem pivot_monotone {pivots : Finset ℕ} {ceiling : ℕ}
    (keyBound : ∀ x ∈ pivots, x ≤ ceiling) : Monotone (pivot pivots ceiling) := by
  intro i j le
  by_cases zero : i = 0
  · rw [zero, pivot_zero]
    exact Nat.zero_le _
  have pos : 0 < i := Nat.pos_of_ne_zero zero
  by_cases last : pivots.card < j
  · have hj : pivot pivots ceiling j = ceiling := by
      simp only [pivot, ite_eq_right (show j ≠ 0 by omega),
        dite_eq_right (show ¬ j - 1 < pivots.card by omega)]
    rw [hj]
    by_cases inside : i ≤ pivots.card
    · rw [pivot_entry _ _ pos inside]
      exact keyBound _ (Finset.orderEmbOfFin_mem _ _ _)
    · simp only [pivot, ite_eq_right zero, dite_eq_right (show ¬ i - 1 < pivots.card by omega),
        le_rfl]
  · have inside : j ≤ pivots.card := Nat.le_of_not_gt last
    rw [pivot_entry _ _ pos (le.trans inside), pivot_entry _ _ (pos.trans_le le) inside]
    exact (pivots.orderEmbOfFin rfl).monotone (Nat.sub_le_sub_right le _)

theorem rank_zero (entries : Finset ℕ) : orderedRank entries 0 = 0 := by simp [orderedRank]

theorem rank_at_ceiling {entries : Finset ℕ} {ceiling : ℕ}
    (keyBound : ∀ x ∈ entries, x < ceiling) : orderedRank entries ceiling = entries.card := by
  simp [orderedRank, Finset.filter_eq_self.mpr keyBound]

private theorem rank_pivot {pivots : Finset ℕ} {ceiling : ℕ}
    (keyBound : ∀ x ∈ pivots, x < ceiling) (i : ℕ) :
    orderedRank pivots (pivot pivots ceiling i) = min (i - 1) pivots.card := by
  by_cases zero : i = 0
  · subst i
    simp [pivot_zero, rank_zero]
  by_cases inside : i ≤ pivots.card
  · rw [pivot_entry _ _ (Nat.pos_of_ne_zero zero) inside, orderedRank,
      card_filter_lt_orderEmbOfFin]
    exact (min_eq_left (by omega)).symm
  · have last : pivot pivots ceiling i = ceiling := by
      simp only [pivot, ite_eq_right zero, dite_eq_right (show ¬ i - 1 < pivots.card by omega)]
    rw [last, rank_at_ceiling keyBound, min_eq_right (by omega)]

/-- A consecutive pair of cuts spans at most one member of the pivot array. -/
theorem intervalCount_consecutive_pivots {pivots : Finset ℕ} {ceiling : ℕ}
    (keyBound : ∀ x ∈ pivots, x < ceiling) (i : ℕ) :
    intervalCount pivots (pivot pivots ceiling i) (pivot pivots ceiling (i + 1)) ≤ 1 := by
  simp only [intervalCount, rank_pivot keyBound]
  omega

/-- The source slot in the interval tells which two pivot values bracket its key. -/
theorem key_in_pivot_interval {keys pivots : Finset ℕ} {ceiling i : ℕ}
    {x : ℕ} (member : x ∈ keys)
    (lo : orderedRank keys (pivot pivots ceiling i) ≤ orderedRank keys x)
    (hi : orderedRank keys x < orderedRank keys (pivot pivots ceiling (i + 1))) :
    pivot pivots ceiling i ≤ x ∧ x < pivot pivots ceiling (i + 1) := by
  exact ⟨le_of_not_gt (fun lt => lo.not_gt ((rank_lt_iff member).mpr lt)),
    (rank_lt_iff member).mp hi⟩

/-- The strict rank of a query locates the two neighboring virtual or real pivots. -/
theorem pivot_bracket (pivots : Finset ℕ) {x ceiling : ℕ} (below : x ≤ ceiling) :
    pivot pivots ceiling (orderedRank pivots x) ≤ x ∧
      x ≤ pivot pivots ceiling (orderedRank pivots x + 1) := by
  let r := orderedRank pivots x
  change pivot pivots ceiling r ≤ x ∧ x ≤ pivot pivots ceiling (r + 1)
  have size : r ≤ pivots.card := orderedRank_le_card _ _
  constructor
  · by_cases zero : r = 0
    · rw [zero, pivot_zero]
      exact Nat.zero_le _
    · rw [pivot_entry _ _ (Nat.pos_of_ne_zero zero) size]
      exact ((entry_lt_iff pivots x _).mpr (show r - 1 < r by omega)).le
  · rcases eq_or_lt_of_le size with last | inside
    · rw [last, pivot_end]
      exact below
    · rw [pivot_entry _ _ (Nat.succ_pos _) inside]
      apply Nat.le_of_not_gt
      intro lt
      have before := (entry_lt_iff pivots x _).mp lt
      change r + 1 - 1 < r at before
      omega

end Cslib.Algorithms.Cole
