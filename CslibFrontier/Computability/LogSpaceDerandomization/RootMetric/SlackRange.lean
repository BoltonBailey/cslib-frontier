/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackPrefix
import Mathlib.Tactic.Positivity

/-!
# The range of the increments of a prefix

The lines that a prefix reads between the slacks `2 * d` and `d` have scales below `d`, and each is
read at most `d` times. So the increment is bounded by a power of two of exponent `O(d)`.

## Main results

* `Cslib.LogSpaceEstimation.abs_conditionalWalk_le`: walks keep bounds.
* `Cslib.LogSpaceEstimation.sum_slack_eq`: an increment of a line as a sum over its differences.
* `Cslib.LogSpaceEstimation.abs_slackPrefix_sub_le`: the bound of an increment.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.LogSpaceEstimation

variable {Ω V E I : Type*} [Fintype Ω] [Fintype V] [Fintype E] {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

omit [Fintype V] in
/-- Walks keep bounds. -/
theorem abs_conditionalWalk_le (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E)
    (t : V → V → ℕ) {F : Ω → V → V → ℝ} {C : ℝ} {x y : V}
    (hF : ∀ σ, |F σ x y| ≤ C) (σ : Ω) : |conditionalWalk X Y G t F σ x y| ≤ C := by
  rw [conditionalWalk]
  split_ifs with h
  · exact RotationMap.abs_walk_pow_le _ (fun τ : RetainedPairSlice X Y x y => hF τ.val) _ _
  · simpa using (abs_nonneg _).trans (hF σ)

/-! ### The differences between two slacks -/

section Window

variable (l M : ℕ) (h : I → ℤ) (d : ℕ)

/-- The budget of the difference `r` of the line `i`, counted from the last one. -/
@[expose] def slackBudget (i : I) (r : ℕ) : ℕ := lastBudget M d 2 (h i) - 1 - r

/-- The number of differences of the line `i` between the slacks `2 * d` and `d`. -/
@[expose] def slackCount (i : I) : ℕ := lastBudget M d 2 (h i) - lastBudget M (2 * d) 2 (h i)

/-- The number of steps of the walk of a difference. -/
@[expose] def slackSteps (i : I) (r : ℕ) : ℕ := 2 * (l * (M - (slackBudget M h d i r + 1)))

/-- A line has at most `d` differences between the slacks `2 * d` and `d`. -/
theorem slackCount_le (i : I) : slackCount M h d i ≤ d := by
  unfold slackCount lastBudget
  omega

/-- The increment of a line as a sum over its differences. -/
theorem sum_slack_eq {g : ℕ → ℝ} (i : I) :
    ∑ m ∈ range (lastBudget M d 2 (h i)), g m - ∑ m ∈ range (lastBudget M (2 * d) 2 (h i)), g m =
      ∑ r : Fin d, if r.val < slackCount M h d i then g (slackBudget M h d i r.val) else 0 := by
  have hle : lastBudget M (2 * d) 2 (h i) ≤ lastBudget M d 2 (h i) :=
    lastBudget_antitone M 2 (h i) (by omega)
  rw [← sum_range_add_sum_Ico _ hle, add_sub_cancel_left,
    Fin.sum_univ_eq_sum_range (fun r => if r < slackCount M h d i then
      g (slackBudget M h d i r) else 0), ← sum_filter]
  symm
  refine sum_bij (fun r _ => slackBudget M h d i r) (fun r hr => ?_) (fun r hr r' hr' he => ?_)
    (fun m hm => ?_) fun _ _ => rfl
  · obtain ⟨-, hr⟩ := mem_filter.1 hr
    rw [mem_Ico]
    unfold slackCount at hr
    unfold slackBudget
    omega
  · obtain ⟨-, hr⟩ := mem_filter.1 hr
    obtain ⟨-, hr'⟩ := mem_filter.1 hr'
    unfold slackCount at hr hr'
    unfold slackBudget at he
    omega
  · rw [mem_Ico] at hm
    have hc := slackCount_le M h d i
    refine ⟨lastBudget M d 2 (h i) - 1 - m, mem_filter.2 ⟨mem_range.2 ?_, ?_⟩, ?_⟩
    · unfold slackCount at hc
      omega
    · unfold slackCount
      omega
    · unfold slackBudget
      omega

/-- The newer table of an included difference leaves the group's slack. -/
theorem slackBudget_succ_add_slack_le {M d r : ℕ} {h : I → ℤ} {i : I}
    (hr : r < slackCount M h d i) : slackBudget M h d i r + 1 + d ≤ M := by
  have hpos : 0 < lastBudget M d 2 (h i) := by
    unfold slackCount at hr
    omega
  have hb : slackBudget M h d i r + 1 ≤ lastBudget M d 2 (h i) := by
    unfold slackBudget
    omega
  exact ((le_lastBudget_iff (Nat.succ_pos _)).mp hb).1

/-- The walks of the differences of a group have at most `4 * l * d` steps. -/
theorem slackSteps_le {l M d r : ℕ} {h : I → ℤ} {i : I}
    (hr : r < slackCount M h d i) : slackSteps l M h d i r ≤ 4 * l * d := by
  have hb : M - (slackBudget M h d i r + 1) ≤ 2 * d := by
    unfold slackCount lastBudget at hr
    unfold slackBudget lastBudget
    omega
  calc slackSteps l M h d i r ≤ 2 * (l * (2 * d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = 4 * l * d := by ring

end Window

variable (G : ∀ x y, RotationMap (RetainedPairSlice X Y x y) E) (l M : ℕ) (S : Finset I)
  (h : I → ℤ) (Z : I → ℕ → Ω → V → V → ℝ)

omit [Fintype V] in
/-- **The range of an increment** between the slacks `2 * d` and `d`, if at most `R` lines have the
same scale and the differences of the line `i` are at most `B * 2 ^ |h i|`. -/
theorem abs_slackPrefix_sub_le {R d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ z, #{i ∈ S | h i = z} ≤ R) {x y : V}
    (hZ : ∀ i ∈ S, ∀ m σ, |Z i (m + 1) σ x y - Z i m σ x y| ≤ B * 2 ^ (h i).natAbs) (σ : Ω) :
    |slackPrefix G l M 2 S h Z d σ x y - slackPrefix G l M 2 S h Z (2 * d) σ x y| ≤
      2 * d * R * (d * (B * 2 ^ d)) := by
  classical
  let D (i : I) (m : ℕ) : ℝ := conditionalWalk X Y G (fun _ _ => l * (M - (m + 1)))
    (fun σ x y => Z i (m + 1) σ x y - Z i m σ x y) σ x y
  have hD (i : I) (hi : i ∈ S) (m : ℕ) : |D i m| ≤ B * 2 ^ (h i).natAbs :=
    abs_conditionalWalk_le G _ (fun σ => hZ i hi m σ) σ
  -- the lines that are read have small scales
  have hline (i : I) (hi : i ∈ S) :
      |∑ m ∈ range (lastBudget M d 2 (h i)), D i m -
        ∑ m ∈ range (lastBudget M (2 * d) 2 (h i)), D i m| ≤
      if (h i).natAbs < d then d * (B * 2 ^ d) else 0 := by
    have hle : lastBudget M (2 * d) 2 (h i) ≤ lastBudget M d 2 (h i) :=
      lastBudget_antitone M 2 (h i) (by omega)
    rw [← sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
    split_ifs with hz
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 2 ^ d) fun m _ =>
        (hD i hi m).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hz.le) hB)).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.card_Ico]
      exact_mod_cast slackCount_le M h d i
    · have : lastBudget M (2 * d) 2 (h i) = lastBudget M d 2 (h i) := by
        unfold lastBudget scaleCutoff; omega
      simp [this]
  have hcard : #{i ∈ S | (h i).natAbs < d} ≤ 2 * d * R := by
    have hsub : {i ∈ S | (h i).natAbs < d} ⊆
        (Ioo (-(d : ℤ)) d).biUnion fun z => {i ∈ S | h i = z} := by
      intro i hi
      obtain ⟨hi, hz⟩ := mem_filter.1 hi
      exact mem_biUnion.2 ⟨h i, mem_Ioo.2 (by omega), mem_filter.2 ⟨hi, rfl⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ R fun z _ => hR z).trans ?_
    rw [smul_eq_mul, Int.card_Ioo]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsum : slackPrefix G l M 2 S h Z d σ x y - slackPrefix G l M 2 S h Z (2 * d) σ x y =
      ∑ i ∈ S, (∑ m ∈ range (lastBudget M d 2 (h i)), D i m -
        ∑ m ∈ range (lastBudget M (2 * d) 2 (h i)), D i m) := by
    rw [sum_sub_distrib]
    rfl
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => hline i hi).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hcard

omit [Fintype V] in
/-- A prefix whose slack is at least the budget is empty. -/
theorem slackPrefix_eq_zero {c d : ℕ} (hd : M ≤ d) (σ : Ω) (x y : V) :
    slackPrefix G l M c S h Z d σ x y = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have : lastBudget M d c (h i) = 0 := by unfold lastBudget; omega
  rw [this, range_zero, sum_empty]

end Cslib.LogSpaceEstimation
