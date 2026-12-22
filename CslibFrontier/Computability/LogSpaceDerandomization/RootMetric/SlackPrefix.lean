/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.EstimatorSchedule
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackNoise
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.FourthMoment
import Mathlib.Tactic.Positivity

/-!
# The prefix of a schedule of walked differences

A line is a sequence of tables, one per budget, that starts with the zero table. The prefix of a
family of lines through slack `d` contains, for each line, the differences of consecutive budgets up
to the last budget of the line. A difference of slack `z` is averaged by a walk of `l * z` steps.

The mean of a prefix is the sum of the means of the lines at their last budgets. The noise of a
prefix decreases geometrically in `d`.

## Main definitions

* `Cslib.LogSpaceEstimation.slackPrefix`: the prefix of a family of lines.

## Main results

* `Cslib.LogSpaceEstimation.rowSliceMean_slackPrefix`: the mean of a prefix.
* `Cslib.LogSpaceEstimation.rowNormPow_slackPrefix_sub_mean_le`: the noise of a prefix.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  (7.11)–(7.15) (preprint, not peer reviewed).
-/

public section

open Finset Cslib.RowCompression
open scoped BigOperators

namespace Cslib.LogSpaceEstimation

variable {Ω V E I : Type*} [Fintype Ω] [Fintype V] [Fintype E] {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

/-- The prefix through slack `d` of the lines `S`. Line `i` has scale `h i` and the table `Z i m` at
budget `m`. -/
@[expose] noncomputable def slackPrefix (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E)
    (l M c : ℕ) (S : Finset I) (h : I → ℤ) (Z : I → ℕ → Ω → V → V → ℝ) (d : ℕ) (σ : Ω) (x y : V) :
    ℝ :=
  ∑ i ∈ S, ∑ m ∈ range (lastBudget M d c (h i)),
    conditionalWalk X Y G (fun _ _ => l * (M - (m + 1)))
      (fun σ x y => Z i (m + 1) σ x y - Z i m σ x y) σ x y

variable (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E) (l M c : ℕ) (S : Finset I)
  (h : I → ℤ) (Z : I → ℕ → Ω → V → V → ℝ) (d : ℕ)

omit [Fintype V] in
/-- A prefix vanishes when either endpoint is outside its retention mask. -/
theorem slackPrefix_zero_off (σ : Ω) (x y : V) (hoff : ¬X σ x ∨ ¬Y σ y) :
    slackPrefix G l M c S h Z d σ x y = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => hoff.elim
    (conditionalWalk_eq_zero_of_not_source X Y G _ _ σ x y)
    (conditionalWalk_zero_off X Y G _ _ σ x y)

omit [Fintype V] in
/-- With positive slack, a prefix uses only the scales of its lines and their child tables below
its budget. -/
theorem slackPrefix_congr_below (h' : I → ℤ) (Z' : I → ℕ → Ω → V → V → ℝ) (hd : 0 < d)
    (hh : ∀ i ∈ S, h i = h' i) (hZ : ∀ i ∈ S, ∀ m < M, Z i m = Z' i m) (σ : Ω) (x y : V) :
    slackPrefix G l M c S h Z d σ x y = slackPrefix G l M c S h' Z' d σ x y := by
  unfold slackPrefix
  refine sum_congr rfl fun i hi => ?_
  rw [← hh i hi]
  refine sum_congr rfl fun j hj => ?_
  have hlast := Nat.succ_le_of_lt (mem_range.mp hj)
  have hslack := ((le_lastBudget_iff (Nat.succ_pos j)).mp hlast).1
  rw [hZ i hi (j + 1) (by omega), hZ i hi j (by omega)]

omit [Fintype V] in
/-- **The mean of a prefix** is the sum of the means of the lines at their last budgets. -/
theorem rowSliceMean_slackPrefix [Nonempty E] (hZ : ∀ i ∈ S, ∀ σ x y, Z i 0 σ x y = 0) (x y : V) :
    rowSliceMean X Y (slackPrefix G l M c S h Z d) x y =
      ∑ i ∈ S, rowSliceMean X Y (Z i (lastBudget M d c (h i))) x y := by
  calc rowSliceMean X Y (slackPrefix G l M c S h Z d) x y
      = ∑ i ∈ S, ∑ m ∈ range (lastBudget M d c (h i)),
          rowSliceMean X Y (conditionalWalk X Y G (fun _ _ => l * (M - (m + 1)))
            (fun σ x y => Z i (m + 1) σ x y - Z i m σ x y)) x y := by
        simp only [rowSliceMean, slackPrefix, expect_sum_comm]
    _ = ∑ i ∈ S, (rowSliceMean X Y (Z i (lastBudget M d c (h i))) x y -
          rowSliceMean X Y (Z i 0) x y) := by
        simp only [rowSliceMean_conditionalWalk]
        exact sum_congr rfl fun i _ => sum_rowSliceMean_differences X Y (Z i) M d c (h i) x y
    _ = _ := sum_congr rfl fun i hi => by
        simp [rowSliceMean, hZ i hi]

/-- **The noise of a prefix.** At most `R * z` lines reach slack `z`, the differences of slack `z`
are at most `δ * B ^ z` in norm, and `l` steps of the walk contract by `(B * 256)⁻¹ ^ 4`. -/
theorem rowNormPow_slackPrefix_sub_mean_le [Nonempty E] {N u lam B δ : ℝ} {R : ℕ}
    (hNu : 0 ≤ N * u) (hgap : ∀ x y, (G x y).spectralExpansion ≤ lam) (hlam : 0 ≤ lam)
    (hB : 0 < B) (hl : lam ^ (2 * l) ≤ ((B * 256)⁻¹) ^ 4) (hδ : 0 ≤ δ)
    (hR : ∀ z, #{i ∈ S | scaleCutoff c (h i) ≤ z} ≤ R * z)
    (hZ : ∀ i ∈ S, ∀ m < lastBudget M d c (h i), rowNormPow 4 N u X Y
      (fun σ x y => Z i (m + 1) σ x y - Z i m σ x y) ≤ (δ * B ^ (M - (m + 1))) ^ 4) :
    rowNormPow 4 N u X Y (fun σ x y => slackPrefix G l M c S h Z d σ x y -
        rowSliceMean X Y (slackPrefix G l M c S h Z d) x y) ≤
      (R * (3 * δ) * (1 / 64) ^ d) ^ 4 := by
  classical
  let D (i : I) (m : ℕ) (σ : Ω) (x y : V) : ℝ := Z i (m + 1) σ x y - Z i m σ x y
  let T : Finset (Σ _ : I, ℕ) := S.sigma fun i => range (lastBudget M d c (h i))
  have hT {q : Σ _ : I, ℕ} (hq : q ∈ T) : q.1 ∈ S ∧ q.2 < lastBudget M d c (h q.1) := by
    simpa [T] using hq
  have hbudget {q : Σ _ : I, ℕ} (hq : q ∈ T) : q.2 + 1 + d ≤ M ∧
      q.2 + 1 + scaleCutoff c (h q.1) ≤ M :=
    (le_lastBudget_iff q.2.succ_pos).1 (hT hq).2
  have hmean : (fun σ x y => slackPrefix G l M c S h Z d σ x y -
      rowSliceMean X Y (slackPrefix G l M c S h Z d) x y) = fun σ x y =>
      ∑ q ∈ T, (conditionalWalk X Y G (fun _ _ => l * (M - (q.2 + 1))) (D q.1 q.2) σ x y -
        rowSliceMean X Y (D q.1 q.2) x y) := by
    funext σ x y
    rw [sum_sub_distrib, sum_sigma, sum_sigma]
    congr 1
    simp only [rowSliceMean, slackPrefix, expect_sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun m _ =>
      rowSliceMean_conditionalWalk X Y G (fun _ _ => l * (M - (m + 1))) (D i m) x y
  rw [hmean]
  refine rowNormPow_slack_sum_le (by decide) hNu T (fun q => M - (q.2 + 1)) (fun z => ?_)
    (fun q hq => by have := hbudget hq; omega) _ (by positivity) fun q hq => ?_
  · refine le_trans ?_ (hR z)
    refine card_le_card_of_injOn (fun q => q.1) (fun q hq => ?_) fun q hq q' hq' he => ?_
    · obtain ⟨hq, hz⟩ := mem_filter.1 hq
      have := hbudget hq
      exact mem_coe.2 (mem_filter.2 ⟨(hT hq).1, by dsimp only at hz ⊢; omega⟩)
    · obtain ⟨hq, hz⟩ := mem_filter.1 (mem_coe.1 hq)
      obtain ⟨hq', hz'⟩ := mem_filter.1 (mem_coe.1 hq')
      have := hbudget hq
      have := hbudget hq'
      obtain ⟨i, m⟩ := q
      obtain ⟨i', m'⟩ := q'
      obtain rfl : i = i' := he
      obtain rfl : m = m' := by dsimp only at *; omega
      rfl
  · exact rowNormPow_walk_noise_le hNu G hgap hB hlam hl (M - (q.2 + 1)) (D q.1 q.2)
      (hZ q.1 (hT hq).1 q.2 (hT hq).2)

end Cslib.LogSpaceEstimation
