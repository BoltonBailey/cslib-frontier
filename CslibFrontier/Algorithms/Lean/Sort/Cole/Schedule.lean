/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Notation

/-!
# Static stages of Cole's CREW merge tree

Time zero contains the singleton leaf arrays. At height h, a node's array
becomes complete at stage 3h. It supplies stride-four samples until that
stage, then a stride-two sample in the following stage and its full array
in the stage after that. Completed children can then be retired.

Subtree sizes, sample lengths, and reusable array offsets depend only on
the height, stage, and padded input size.

## Main results

`upCount_succ_height` relates each parent length to its two child sample lengths.
`upCount_full` gives `2 ^ h` keys by stage `3 * h`, logarithmic in the size
of the subtree. `upCount_le_bank` bounds the length at stage `s` by `2 ^ (s / 3)`.
-/

public section

namespace Cslib.Algorithms.Cole

/-- Number of items in a height-h node's array at the start of a stage. -/
@[expose] def upCount (height stage : ℕ) : ℕ :=
  if 3 * height ≤ stage then 2 ^ height
  else if 2 * height < stage then 2 ^ (stage - 2 * height)
  else 0

/-- A completed array sends its stride-four, stride-two, and full samples
in three successive stages. -/
@[expose] def stride (height stage : ℕ) : ℕ :=
  if 3 * height + 2 ≤ stage then 1 else if 3 * height + 1 ≤ stage then 2 else 4

theorem stride_pos (height stage : ℕ) : 0 < stride height stage := by
  unfold stride
  split
  · decide
  · split <;> decide

theorem stride_le_four (height stage : ℕ) : stride height stage ≤ 4 := by
  unfold stride
  split
  · decide
  · split <;> decide

/-- Number of selected entries sent to the parent. -/
@[expose] def sampleCount (height stage : ℕ) : ℕ := upCount height stage / stride height stage

theorem upCount_full {height stage : ℕ} (complete : 3 * height ≤ stage) :
    upCount height stage = 2 ^ height := by
  simp only [upCount, ite_eq_left complete]

private theorem upCount_growing {h s : ℕ} (starts : 2 * h < s) (finishes : s ≤ 3 * h) :
    upCount h s = 2 ^ (s - 2 * h) := by
  by_cases hs : 3 * h ≤ s
  · have exactExponent : s - 2 * h = h := by omega
    rw [upCount_full hs, exactExponent]
  · simp only [upCount, ite_eq_right hs, ite_eq_left starts]

private theorem upCount_at_most_two {h s : ℕ} (early : s ≤ 2 * h + 1) :
    upCount h s ≤ 2 := by
  unfold upCount
  split
  · next full =>
    have height : h ≤ 1 := by omega
    exact Nat.pow_le_pow_right (by decide) height
  · split
    · next starts =>
      have exponent : s - 2 * h = 1 := by omega
      rw [exponent]
    · exact Nat.zero_le _

/-- A parent receives both samples from its children, including the last
transition where those samples become the complete child arrays. -/
theorem upCount_succ_height (h s : ℕ) : upCount (h + 1) (s + 1) = 2 * sampleCount h s := by
  by_cases last : 3 * h + 2 ≤ s
  · have child := upCount_full (show 3 * h ≤ s by omega)
    have parent := upCount_full (show 3 * (h + 1) ≤ s + 1 by omega)
    rw [parent, sampleCount, child, stride, ite_eq_left last, Nat.div_one, Nat.pow_succ,
      Nat.mul_comm]
  by_cases middle : 3 * h + 1 ≤ s
  · have s_eq : s = 3 * h + 1 := by omega
    rw [s_eq, sampleCount, upCount_full (show 3 * h ≤ 3 * h + 1 by omega)]
    have finalStride : stride h (3 * h + 1) = 2 := by
      simp only [stride, ite_eq_right (show ¬ 3 * h + 2 ≤ 3 * h + 1 by omega), le_rfl,
        ite_true]
    rw [finalStride]
    cases h with
    | zero => rfl
    | succ h =>
      have growth : 2 * (h + 1 + 1) < 3 * (h + 1) + 1 + 1 := by omega
      have ready : 3 * (h + 1) + 1 + 1 ≤ 3 * (h + 1 + 1) := by omega
      rw [upCount_growing growth ready]
      have exponent : 3 * (h + 1) + 1 + 1 - 2 * (h + 1 + 1) = h + 1 := by omega
      have div : 2 ^ (h + 1) / 2 = 2 ^ h := by
        change 2 ^ (h + 1) / 2 ^ 1 = 2 ^ h
        rw [Nat.pow_div (Nat.succ_pos h) (by decide)]
        rfl
      rw [exponent, div, Nat.pow_succ, Nat.mul_comm]
  · have before : s ≤ 3 * h := by omega
    have sampling : stride h s = 4 := by simp only [stride, ite_eq_right last, ite_eq_right middle]
    rw [sampleCount, sampling]
    by_cases starts : 2 * h + 1 < s
    · have up := upCount_growing (show 2 * h < s by omega) before
      have next := upCount_growing (show 2 * (h + 1) < s + 1 by omega)
        (show s + 1 ≤ 3 * (h + 1) by omega)
      rw [up, next]
      change 2 ^ (s + 1 - 2 * (h + 1)) = 2 * (2 ^ (s - 2 * h) / 2 ^ 2)
      rw [Nat.pow_div (show 2 ≤ s - 2 * h by omega) (by decide)]
      have exponent : s + 1 - 2 * (h + 1) = (s - 2 * h - 2) + 1 := by omega
      rw [exponent, Nat.pow_succ, Nat.mul_comm]
    · have early := upCount_at_most_two (le_of_not_gt starts)
      have unstarted : upCount (h + 1) (s + 1) = 0 := by
        simp only [upCount, ite_eq_right (show ¬ 3 * (h + 1) ≤ s + 1 by omega),
          ite_eq_right (show ¬ 2 * (h + 1) < s + 1 by omega)]
      rw [unstarted, Nat.div_eq_of_lt (early.trans_lt (by decide)), Nat.mul_zero]

/-- The active heights at stage s are the part of the tree at or above s/3.
A bank giving each such node 2^(s/3) slots can hold its entire array. -/
theorem upCount_le_bank (h s : ℕ) :
    upCount h s ≤ 2 ^ (s / 3) := by
  unfold upCount
  split
  · next full =>
    have depth : h ≤ s / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    exact Nat.pow_le_pow_right (by decide) depth
  · split
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.zero_le _

end Cslib.Algorithms.Cole
