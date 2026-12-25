/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.Boosting.Margin
import CslibFrontier.MachineLearning.OnlineLearning.Bandits.BlockReduction
import CslibFrontier.MachineLearning.OnlineLearning.Bandits.EXP3
import CslibFrontier.MachineLearning.OnlineLearning.Bandits.UCB1
import CslibFrontier.MachineLearning.OnlineLearning.Calibration
import CslibFrontier.MachineLearning.OnlineLearning.FPL
import CslibFrontier.MachineLearning.Rademacher.ConvexHull
import CslibFrontier.MachineLearning.Rademacher.Linear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Online learning, multi-armed bandits, Blackwell calibration, and boosting margin tests

Consolidated non-vacuity and positive/negative boundary tests for oblivious/stochastic bandits,
FPL, Blackwell approachability/calibration, and boosting margins.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.Bandits

namespace CslibFrontierTests.Bandits

open Finset MeasureTheory Real
open Cslib.MachineLearning.OnlineLearning.Bandits
open scoped BigOperators ENNReal

/-! ### `K = 2` oblivious bandit (`Bool`) and `EXP3` checks -/

/-- Non-vacuous 2-armed oblivious bandit: arm `false` pays `0` on even rounds and `1 / 2` on odd
rounds; arm `true` pays `1` on even rounds and `0` on odd rounds. -/
noncomputable def twoArmOblivious : ObliviousBandit Bool where
  loss t b := if b then (if t % 2 = 0 then 1 else 0) else (if t % 2 = 0 then 0 else 1 / 2)
  mem_unitInterval t b := by
    cases b <;> split_ifs <;> norm_num

/-- On an empty history, loss-based `EXP3` plays the uniform distribution `(1 / 2, 1 / 2)` on
`Bool`. -/
example (η : ℝ) (b : Bool) : exp3Prob η ([] : List (BanditStep Bool)) b = 1 / 2 := by
  simp [Fintype.card_bool]

/-- Partial-information boundary check: after observing `[⟨true, 1⟩]` at learning rate `η = 1 / 2`,
the unpulled arm `false` retains weight `1` while the pulled arm `true` (which had initial selection
probability `1 / 2`, hence importance-weighted loss `2`) has updated weight `exp (-1)`. -/
example :
    exp3Weight (1 / 2) ([⟨true, 1⟩] : List (BanditStep Bool)) false = 1 ∧
      exp3Weight (1 / 2) ([⟨true, 1⟩] : List (BanditStep Bool)) true = exp (-1) := by
  constructor
  · rw [show ([⟨true, 1⟩] : List (BanditStep Bool)) = [] ++ [⟨true, 1⟩] from rfl,
      exp3Weight_append_singleton, Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor_apply]
    norm_num [importanceWeightedEst_apply]
  · rw [show ([⟨true, 1⟩] : List (BanditStep Bool)) = [] ++ [⟨true, 1⟩] from rfl,
      exp3Weight_append_singleton, Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor_apply]
    norm_num [importanceWeightedEst_apply, Fintype.card_bool]

/-- Importance-weighted estimator unbiasedness on a non-uniform 2-arm distribution
`(1 / 3, 2 / 3)`. -/
example (v : Bool → ℝ) (i : Bool) :
    (∑ a : Bool, (if a then (1 / 3 : ℝ) else 2 / 3) *
      importanceWeightedEst (fun b : Bool => if b then (1 / 3 : ℝ) else 2 / 3) ⟨a, v a⟩ i) =
      v i :=
  sum_importanceWeightedEst v (by cases i <;> norm_num)

/-- Pseudo-regret equals expected hindsight regret on `twoArmOblivious` for any policy and
horizon. -/
example (pol : RandomizedPolicy Bool) (T : ℕ) :
    twoArmOblivious.pseudoRegret pol T =
      ∑ traj : Fin T → Bool, (trajectoryPMF pol twoArmOblivious.loss T traj).toReal *
        ((∑ t : Fin T, twoArmOblivious.loss t (traj t)) - twoArmOblivious.bestCumLoss T) :=
  twoArmOblivious.pseudoRegret_eq_expectedRegret pol T

/-- Concrete `K = 2`, `T = 2` horizon check for loss-based `EXP3`: pseudo-regret is at most
`√(8 ln 2)`. -/
example :
    twoArmOblivious.pseudoRegret (exp3Policy (exp3Rate 2 2)) 2 ≤ √(8 * log 2) := by
  have h := exp3_pseudoRegret_le_sqrt twoArmOblivious 2
  simpa [Fintype.card_bool, show (2 : ℝ) * 2 * 2 = 8 by norm_num] using h

/-- Concrete `K = 2`, `T = 4` horizon check for loss-based `EXP3`: pseudo-regret is at most
`4 √(ln 2)`. -/
example :
    twoArmOblivious.pseudoRegret (exp3Policy (exp3Rate 2 4)) 4 ≤ 4 * √(log 2) := by
  have h := exp3_pseudoRegret_le_sqrt twoArmOblivious 4
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  rw [hcard] at h
  refine h.trans_eq ?_
  calc √((2 : ℝ) * (4 : ℕ) * (2 : ℕ) * log (2 : ℕ))
      = √((4 : ℝ) ^ 2 * log 2) := by norm_num
    _ = 4 * √(log 2) := by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]

/-- Concrete `K = 2`, `T = 4` horizon check for reward-based `γ`-mixed `Exp3`
([AuerCesaBianchiFreundSchapire2002, Corollary 3.2]). -/
example :
    obliviousRewardRegret (exp3GammaPolicy (exp3GammaRate 2 4))
      (fun t b => 1 - twoArmOblivious.loss t b) 4 ≤
      2 * √(8 * (exp 1 - 1) * log 2) := by
  have hg : ∀ s < 4, ∀ a : Bool, 1 - twoArmOblivious.loss s a ∈ Set.Icc (0 : ℝ) 1 := by
    intro s _ a
    have h01 := twoArmOblivious.mem_unitInterval s a
    exact ⟨by linarith [h01.2], by linarith [h01.1]⟩
  have h := exp3Gamma_rewardRegret_le_sqrt (ι := Bool) 4 hg
  simpa only [Fintype.card_bool, Nat.cast_ofNat,
    show (exp 1 - 1) * 4 * 2 * log 2 = 8 * (exp 1 - 1) * log 2 by ring] using h

/-! ### `K = 2` stochastic bandit (`Bool`) and `UCB1` checks -/

/-- Fair `{0, 1}` Bernoulli coin law on `ℝ`: `(1 / 2) • δ_0 + (1 / 2) • δ_1`. -/
noncomputable def bernoulliHalfLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

local instance : IsProbabilityMeasure bernoulliHalfLaw where
  measure_univ := by
    simp only [bernoulliHalfLaw, one_div, FunLike.coe_add, smul_apply, Pi.add_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Non-vacuous 2-armed stochastic bandit: arm `false` is a genuinely non-deterministic fair
`{0, 1}` Bernoulli coin (`mean = 1 / 2`), and arm `true` is `δ_1` (`mean = 1`), giving
`bestMean = 1`, `gap false = 1 / 2 > 0`, and `gap true = 0`. -/
noncomputable def twoArmStochastic : StochasticBandit Bool where
  law b := if b then Measure.dirac (1 : ℝ) else bernoulliHalfLaw
  isProb b := by cases b <;> infer_instance
  mem_unitInterval b := by
    have h0 : ∀ᵐ x ∂Measure.dirac (0 : ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr (by norm_num)
    have h1 : ∀ᵐ x ∂Measure.dirac (1 : ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr (by norm_num)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, bernoulliHalfLaw, ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure h0 _, Measure.ae_smul_measure h1 _⟩
    · simpa only [↓reduceIte] using h1

theorem twoArmStochastic_mean_false : twoArmStochastic.mean false = 1 / 2 := by
  rw [StochasticBandit.mean_def]
  change ∫ x : ℝ, x ∂bernoulliHalfLaw = 1 / 2
  rw [bernoulliHalfLaw]
  have hint0 : Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (f := id) (by simp)).smul_measure (by norm_num)
  have hint1 : Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := id) (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

theorem twoArmStochastic_mean_true : twoArmStochastic.mean true = 1 := by
  rw [StochasticBandit.mean_def]
  change ∫ x : ℝ, x ∂Measure.dirac (1 : ℝ) = 1
  simp [integral_dirac]

theorem twoArmStochastic_bestMean : twoArmStochastic.bestMean = 1 := by
  apply le_antisymm
  · exact (twoArmStochastic.bestMean_mem_Icc).2
  · have h := twoArmStochastic.mean_le_bestMean true
    linarith [twoArmStochastic_mean_true]

theorem twoArmStochastic_gap_false : twoArmStochastic.gap false = 1 / 2 := by
  rw [twoArmStochastic.gap_def, twoArmStochastic_bestMean, twoArmStochastic_mean_false]
  norm_num

theorem twoArmStochastic_gap_true : twoArmStochastic.gap true = 0 := by
  rw [twoArmStochastic.gap_def, twoArmStochastic_bestMean, twoArmStochastic_mean_true]
  norm_num

/-- `UCB1` initialization and tie-breaking boundary witnesses on `Bool` (`false < true`):
1. Empty history `[]`: pulls `false` (least unpulled arm).
2. After `[⟨false, 1 / 2⟩]`: pulls `true` (only remaining unpulled arm).
3. Tie-breaking boundary `[⟨false, 1 / 2⟩, ⟨true, 1 / 2⟩]`: both arms have `pullCount = 1` and
   equal `ucb1Index`, so deterministic tie-breaking chooses `false`.
4. Strict empirical-mean separation `[⟨false, 0⟩, ⟨true, 1⟩]`: both arms have equal confidence
   bonus `√(2 ln 2)`, so `UCB1` chooses `true`. -/
example :
    ucb1Policy.choose ([] : List (BanditStep Bool)) = false ∧
      ucb1Policy.choose ([⟨false, 1 / 2⟩] : List (BanditStep Bool)) = true ∧
      ucb1Policy.choose ([⟨false, 1 / 2⟩, ⟨true, 1 / 2⟩] : List (BanditStep Bool)) = false ∧
      ucb1Policy.choose ([⟨false, 0⟩, ⟨true, 1⟩] : List (BanditStep Bool)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem : false ∈ unpulledArms ([] : List (BanditStep Bool)) := by simp
    rw [ucb1Policy_choose_of_nonempty ⟨false, hmem⟩]
    exact le_antisymm (min'_le _ false hmem) (Bool.false_le _)
  · have hmem_t : true ∈ unpulledArms ([⟨false, 1 / 2⟩] : List (BanditStep Bool)) := by simp
    have hnot_f : false ∉ unpulledArms ([⟨false, 1 / 2⟩] : List (BanditStep Bool)) := by simp
    rw [ucb1Policy_choose_of_nonempty ⟨true, hmem_t⟩]
    have hmin := min'_mem (unpulledArms ([⟨false, 1 / 2⟩] : List (BanditStep Bool))) ⟨true, hmem_t⟩
    cases h : (unpulledArms ([⟨false, 1 / 2⟩] : List (BanditStep Bool))).min' ⟨true, hmem_t⟩
    · rw [h] at hmin
      exact False.elim (hnot_f hmin)
    · rfl
  · let hist : List (BanditStep Bool) := [⟨false, 1 / 2⟩, ⟨true, 1 / 2⟩]
    have hun : ¬ (unpulledArms hist).Nonempty := by
      rintro ⟨b, hb⟩
      rw [mem_unpulledArms] at hb
      cases b <;> simp [hist] at hb
    have heq_idx : ucb1Index hist true = ucb1Index hist false := by
      simp [hist, ucb1Index_def, empiricalMean_def]
    refine le_antisymm (ucb1Policy_choose_le_of_unpulled_empty hun fun j => ?_) (Bool.false_le _)
    cases j <;> simp [heq_idx]
  · let hist : List (BanditStep Bool) := [⟨false, 0⟩, ⟨true, 1⟩]
    have hun : ¬ (unpulledArms hist).Nonempty := by
      rintro ⟨b, hb⟩
      rw [mem_unpulledArms] at hb
      cases b <;> simp [hist] at hb
    have hlt_idx : ucb1Index hist false < ucb1Index hist true := by
      simp [hist, ucb1Index_def, empiricalMean_def]
    have hmax := ucb1Index_le_choose_of_unpulled_empty hun true
    cases hch : ucb1Policy.choose hist
    · rw [hch] at hmax
      linarith
    · rfl

/-- Concrete `K = 2`, `T = 10` pull-count bound for suboptimal arm `false` (`Δ = 1 / 2`):
`𝔼[N_false(10)] ≤ 32 ln 10 + 2`. -/
example :
    twoArmStochastic.expectedPulls ucb1Policy 10 false ≤ 32 * log 10 + 2 := by
  have hgap : 0 < twoArmStochastic.gap false := by
    rw [twoArmStochastic_gap_false]
    norm_num
  have h := ucb1_expectedPulls_le_add_two twoArmStochastic (T := 10) (by omega) hgap
  rw [twoArmStochastic_gap_false] at h
  norm_num at h
  linarith

/-- Concrete `K = 2`, `T = 10` instance-dependent regret bound
([AuerCesaBianchiFischer2002, Theorem 1]):
`twoArmStochastic.stochasticRegret ucb1Policy 10 ≤ 16 ln 10 + (1 + π² / 3) / 2`. -/
example :
    twoArmStochastic.stochasticRegret ucb1Policy 10 ≤
      16 * log 10 + (1 + π ^ 2 / 3) / 2 := by
  have h := ucb1_stochasticRegret_le twoArmStochastic (T := 10) (by omega)
  have hfilter : (univ.filter fun b : Bool => 0 < twoArmStochastic.gap b) = {false} := by
    ext b
    cases b <;> simp [twoArmStochastic_gap_false, twoArmStochastic_gap_true]
  rw [hfilter, sum_singleton, Fintype.sum_bool, twoArmStochastic_gap_false,
    twoArmStochastic_gap_true] at h
  norm_num at h
  linarith

/-- Concrete `K = 2`, `T = 2` and `T = 10` minimax regret bounds
(`ucb1_stochasticRegret_le_sqrt`). -/
example :
    twoArmStochastic.stochasticRegret ucb1Policy 2 ≤ 2 * √(12 * log 2) ∧
      twoArmStochastic.stochasticRegret ucb1Policy 10 ≤ 2 * √(60 * log 10) := by
  constructor
  · have h := ucb1_stochasticRegret_le_sqrt twoArmStochastic (T := 2) le_rfl
    simpa [Fintype.card_bool, show (3 : ℝ) * 2 * 2 = 12 by norm_num] using h
  · have h := ucb1_stochasticRegret_le_sqrt twoArmStochastic (T := 10) (by omega)
    simpa [Fintype.card_bool, show (3 : ℝ) * 2 * 10 = 60 by norm_num] using h

/-! ### Boundary checks: `T = 0`, `K = 1` (`Unit`), and `γ = 1` -/

/-- `T = 0` boundary check for both loss-based `EXP3` and reward-based `Exp3`. -/
example :
    twoArmOblivious.pseudoRegret (exp3Policy (exp3Rate 2 0)) 0 ≤ 0 ∧
      obliviousRewardRegret (exp3GammaPolicy (exp3GammaRate 2 0))
        (fun t b => 1 - twoArmOblivious.loss t b) 0 ≤ 0 := by
  constructor
  · simpa [Fintype.card_bool] using exp3_pseudoRegret_le_sqrt twoArmOblivious 0
  · have hg : ∀ s < 0, ∀ a : Bool, 1 - twoArmOblivious.loss s a ∈ Set.Icc (0 : ℝ) 1 :=
      fun s hs => absurd hs (Nat.not_lt_zero s)
    simpa [Fintype.card_bool] using exp3Gamma_rewardRegret_le_sqrt (ι := Bool) 0 hg

/-- `γ = 1` pure-exploration boundary check for reward-based `Exp3`
(`exp3Gamma_rewardRegret_le`). -/
example :
    let g : ℕ → Bool → ℝ := fun t b => 1 - twoArmOblivious.loss t b
    obliviousRewardRegret (exp3GammaPolicy 1) g 4 ≤
      (exp 1 - 1) * bestCumReward g 4 + 2 * log 2 := by
  intro g
  have hg : ∀ s < 4, ∀ a : Bool, g s a ∈ Set.Icc (0 : ℝ) 1 := fun s _ a => by
    have h01 := twoArmOblivious.mem_unitInterval s a
    exact ⟨by linarith [h01.2], by linarith [h01.1]⟩
  simpa [Fintype.card_bool] using
    exp3Gamma_rewardRegret_le (ι := Bool) (γ := 1) zero_lt_one le_rfl 4 hg

/-- `K = 1` (`Unit`) boundary check for loss-based `EXP3` and reward-based `Exp3`:
single-arm regret is bounded by `0`. -/
example (T : ℕ) :
    let E : ObliviousBandit Unit := ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num⟩
    E.pseudoRegret (exp3Policy (exp3Rate 1 T)) T ≤ 0 ∧
      obliviousRewardRegret (exp3GammaPolicy (exp3GammaRate 1 T))
        (fun _ (_ : Unit) => (1 / 2 : ℝ)) T ≤ 0 := by
  intro E
  constructor
  · simpa using exp3_pseudoRegret_le_sqrt E T
  · simpa using exp3Gamma_rewardRegret_le_sqrt (ι := Unit) (g := fun _ _ => 1 / 2) T
      fun _ _ _ => by norm_num

/-- `K = 1` (`Unit`) boundary check for `UCB1` on a deterministic single-arm stochastic bandit
(for any horizon `T : ℕ`, including `T = 0`). -/
example (T : ℕ) :
    let B : StochasticBandit Unit :=
      ⟨fun _ => Measure.dirac (1 / 2 : ℝ), fun _ => inferInstance,
        fun _ => (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr
          (by norm_num)⟩
    B.stochasticRegret ucb1Policy T = 0 := by
  intro B
  rw [B.stochasticRegret_eq_pseudoRegret ucb1Policy T, B.pseudoRegret_def,
    Fintype.sum_unique]
  obtain ⟨a, _, ha⟩ := B.exists_optimal_arm
  have h0 : B.gap () = 0 := by simpa [Subsingleton.elim a ()] using ha
  simp [h0]

/-- `T = 0` boundary check for `StochasticBandit.stochasticRegret` on `twoArmStochastic`. -/
example : twoArmStochastic.stochasticRegret ucb1Policy 0 = 0 := by
  rw [twoArmStochastic.stochasticRegret_eq_pseudoRegret ucb1Policy 0,
    twoArmStochastic.pseudoRegret_def]
  simp [StochasticBandit.expectedPulls_def]

/-! ### Measurability guard regression witnesses (Vitali rejection and measurable threshold) -/

/-- Additive subgroup `ℚ ⊆ ℝ` used to build a non-measurable Vitali set in `[0, 1/2]`. -/
private noncomputable def ratSubgroup : AddSubgroup ℝ :=
  (Rat.castHom ℝ).range.toAddSubgroup

private theorem mem_ratSubgroup_iff {x : ℝ} : x ∈ ratSubgroup ↔ ∃ q : ℚ, (q : ℝ) = x :=
  Iff.rfl

private theorem exists_rep_in_half (c : ℝ ⧸ ratSubgroup) :
    ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ (x : ℝ ⧸ ratSubgroup) = c := by
  refine Quotient.inductionOn c fun y => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - 1 / 2 < y by linarith)
  refine ⟨y - q, ⟨by linarith, by linarith⟩, ?_⟩
  rw [QuotientAddGroup.eq, mem_ratSubgroup_iff]
  exact ⟨q, by ring⟩

/-- Vitali subset `V ⊆ [0, 1/2]` picking one `ℚ`-coset representative per coset. -/
private noncomputable def vitaliSet : Set ℝ :=
  Set.range fun c : ℝ ⧸ ratSubgroup => (exists_rep_in_half c).choose

private theorem vitaliTranslate_disjoint :
    Pairwise (Function.onFun Disjoint fun q : Set.Icc (-1 : ℚ) 1 =>
      (fun x : ℝ => x + (q.val : ℝ)) '' vitaliSet) := by
  intro q₁ q₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨_, ⟨c₁, rfl⟩, hy₁⟩ ⟨_, ⟨c₂, rfl⟩, hy₂⟩
  have heq : (exists_rep_in_half c₁).choose + (q₁.val : ℝ) =
      (exists_rep_in_half c₂).choose + (q₂.val : ℝ) := hy₁.trans hy₂.symm
  have hdiff : -(exists_rep_in_half c₁).choose + (exists_rep_in_half c₂).choose ∈ ratSubgroup := by
    rw [mem_ratSubgroup_iff]
    exact ⟨q₁.val - q₂.val, by push_cast; linarith⟩
  have hc : c₁ = c₂ := by
    rw [← (exists_rep_in_half c₁).choose_spec.2, ← (exists_rep_in_half c₂).choose_spec.2,
      QuotientAddGroup.eq]
    exact hdiff
  subst hc
  exact hne (Subtype.ext (Rat.cast_injective (by linarith : (q₁.val : ℝ) = (q₂.val : ℝ))))

private theorem vitaliTranslate_cover :
    Set.Icc (0 : ℝ) (1 / 2) ⊆
      ⋃ q : Set.Icc (-1 : ℚ) 1, (fun x : ℝ => x + (q.val : ℝ)) '' vitaliSet := by
  intro y hy
  let c : ℝ ⧸ ratSubgroup := (y : ℝ ⧸ ratSubgroup)
  have hx := (exists_rep_in_half c).choose_spec.1
  have hrel : -(exists_rep_in_half c).choose + y ∈ ratSubgroup := by
    rw [← QuotientAddGroup.eq, (exists_rep_in_half c).choose_spec.2]
  obtain ⟨q, hq⟩ := mem_ratSubgroup_iff.mp hrel
  have hq_mem : q ∈ Set.Icc (-1 : ℚ) 1 :=
    ⟨by exact_mod_cast (by linarith [hy.1, hy.2, hx.1, hx.2] : (-1 : ℝ) ≤ (q : ℝ)),
     by exact_mod_cast (by linarith [hy.1, hy.2, hx.1, hx.2] : (q : ℝ) ≤ 1)⟩
  exact Set.mem_iUnion.mpr ⟨⟨q, hq_mem⟩, (exists_rep_in_half c).choose, ⟨c, rfl⟩, by linarith⟩

private theorem infinite_rat_Icc : Infinite (Set.Icc (-1 : ℚ) 1) := by
  let emb : ℕ → Set.Icc (-1 : ℚ) 1 := fun n =>
    ⟨(1 : ℚ) / ((n : ℚ) + 2),
      ⟨by have : (0 : ℚ) ≤ 1 / ((n : ℚ) + 2) := by positivity
          linarith,
       by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℚ) n]⟩⟩
  refine Infinite.of_injective emb fun a b hab => ?_
  have hval : (1 : ℚ) / ((a : ℚ) + 2) = 1 / ((b : ℚ) + 2) := congrArg Subtype.val hab
  have := (div_eq_div_iff (by positivity : (a : ℚ) + 2 ≠ 0)
    (by positivity : (b : ℚ) + 2 ≠ 0)).mp hval
  exact_mod_cast (by linarith : (a : ℚ) = (b : ℚ))

private theorem vitaliSet_not_measurableSet : ¬ MeasurableSet vitaliSet := by
  intro hmeas
  let S : Set ℚ := Set.Icc (-1 : ℚ) 1
  let T : S → Set ℝ := fun q => (fun x => x + (q.val : ℝ)) '' vitaliSet
  have hT_pre : ∀ q : S, T q = (fun x => x + -(q.val : ℝ)) ⁻¹' vitaliSet := fun q => by
    ext y
    simp only [T, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ => by simpa [← hxy] using hx,
      fun hy => ⟨y + -(q.val : ℝ), hy, by ring⟩⟩
  have hT_meas : ∀ q : S, MeasurableSet (T q) := fun q =>
    hT_pre q ▸ (measurable_id.add_const (-(q.val : ℝ))) hmeas
  have hunion : volume (⋃ q : S, T q) = ∑' _ : S, volume vitaliSet := by
    rw [measure_iUnion vitaliTranslate_disjoint hT_meas]
    refine tsum_congr fun q => ?_
    change volume (T q) = volume vitaliSet
    rw [hT_pre q]
    exact measure_preimage_add_right volume (-(q.val : ℝ)) vitaliSet
  have hbound : (⋃ q : S, T q) ⊆ Set.Icc (-1 : ℝ) (3 / 2) := Set.iUnion_subset fun q => by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hx := (exists_rep_in_half c).choose_spec.1
    have hq1 : (-1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
    have hq2 : (q.val : ℝ) ≤ 1 := by exact_mod_cast q.property.2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases eq_or_ne (volume vitaliSet) 0 with h0 | hpos
  · have hle : volume (Set.Icc (0 : ℝ) (1 / 2)) ≤ 0 :=
      (measure_mono vitaliTranslate_cover).trans (by rw [hunion, h0]; simp)
    rw [Real.volume_Icc] at hle
    norm_num at hle
  · have : Infinite S := infinite_rat_Icc
    have hfin : (⊤ : ℝ≥0∞) ≤ volume (Set.Icc (-1 : ℝ) (3 / 2)) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm.trans_le
        (hunion ▸ measure_mono hbound)
    rw [Real.volume_Icc] at hfin
    exact ENNReal.ofReal_ne_top (top_unique hfin)

open scoped Classical in
/-- Negative regression witness: the non-measurable Vitali policy fails
`DeterministicPolicy.IsMeasurable` and therefore cannot be promoted to a `MeasurablePolicy` or
passed to `expectedPulls`, `expectedReward`, `stochasticRegret`, or `pseudoRegret`. -/
example :
    let vitaliPolicy : DeterministicPolicy (Fin 3) :=
      { choose := fun
          | [] => 0
          | [s] => if s.value ∈ vitaliSet then 1 else 2
          | _ => 1 }
    ¬ vitaliPolicy.IsMeasurable ∧
      ¬ ∃ pol : MeasurablePolicy (Fin 3), pol.toDeterministicPolicy = vitaliPolicy := by
  intro vitaliPolicy
  have hnot : ¬ vitaliPolicy.IsMeasurable := by
    intro hmeas
    rw [DeterministicPolicy.isMeasurable_def] at hmeas
    have hfib := hmeas 1 (fun _ => 0) 1
    have hpre : (fun x : ℝ => (fun _ : Fin 1 => x)) ⁻¹'
        {vals : Fin 1 → ℝ |
          vitaliPolicy.choose (List.ofFn fun r : Fin 1 => ⟨(0 : Fin 3), vals r⟩) = 1} =
        vitaliSet := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero, vitaliPolicy]
      by_cases hx : x ∈ vitaliSet <;> simp [hx]
    exact vitaliSet_not_measurableSet (hpre ▸ (Measurable.of_eval fun _ => measurable_id) hfib)
  exact ⟨hnot, fun ⟨pol, hpol⟩ => hnot (hpol ▸ pol.isMeasurable)⟩

/-- 3-arm `[0, 1]`-reward stochastic bandit `(Uniform[0, 1], δ_0, δ_{1/4})` (`μ* = 1/2`). -/
private noncomputable def bandit3 : StochasticBandit (Fin 3) where
  law := ![volume.restrict (Set.Icc (0 : ℝ) 1), Measure.dirac 0, Measure.dirac (1 / 4)]
  isProb i := by
    fin_cases i
    · exact ⟨by simp [Real.volume_Icc]⟩
    · change IsProbabilityMeasure (Measure.dirac (0 : ℝ)); infer_instance
    · change IsProbabilityMeasure (Measure.dirac (1 / 4 : ℝ)); infer_instance
  mem_unitInterval i := by
    fin_cases i
    · exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx
    · simp
    · exact (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr (by norm_num)

private noncomputable def thresholdDetPolicy : DeterministicPolicy (Fin 3) where
  choose
    | [] => 0
    | [s] => if s.value ≤ 1 / 2 then 1 else 2
    | _ => 1

private theorem thresholdDetPolicy_isMeasurable : thresholdDetPolicy.IsMeasurable := by
  rw [DeterministicPolicy.isMeasurable_def]
  intro t arms i
  cases t with
  | zero =>
    simpa only [List.ofFn_zero, thresholdDetPolicy] using MeasurableSet.const ((0 : Fin 3) = i)
  | succ t =>
    cases t with
    | zero =>
      change MeasurableSet
        {vals : Fin 1 → ℝ | (if vals 0 ≤ 1 / 2 then (1 : Fin 3) else 2) = i}
      have hle : MeasurableSet {vals : Fin 1 → ℝ | vals 0 ≤ 1 / 2} :=
        measurableSet_le (measurable_pi_apply 0) measurable_const
      fin_cases i
      · exact (show {vals : Fin 1 → ℝ | (if vals 0 ≤ 1 / 2 then (1 : Fin 3) else 2) = 0} = ∅ by
          ext vals; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          split_ifs <;> decide) ▸ MeasurableSet.empty
      · exact (show {vals : Fin 1 → ℝ | (if vals 0 ≤ 1 / 2 then (1 : Fin 3) else 2) = 1} =
          {vals | vals 0 ≤ 1 / 2} by
          ext vals; simp only [Set.mem_ofPred_eq]
          by_cases h : vals 0 ≤ 1 / 2
          · rw [ite_eq_left h]; exact iff_of_true rfl h
          · rw [ite_eq_right h]; exact iff_of_false (by decide) h) ▸ hle
      · exact (show {vals : Fin 1 → ℝ | (if vals 0 ≤ 1 / 2 then (1 : Fin 3) else 2) = 2} =
          {vals | vals 0 ≤ 1 / 2}ᶜ by
          ext vals; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          by_cases h : vals 0 ≤ 1 / 2
          · rw [ite_eq_left h]; exact iff_of_false (by decide) (not_not.mpr h)
          · rw [ite_eq_right h]; exact iff_of_true rfl h) ▸ hle.compl
    | succ _ =>
      simpa only [List.ofFn_succ, thresholdDetPolicy] using MeasurableSet.const ((1 : Fin 3) = i)

/-- Measurable threshold counterpart of `vitaliPolicy`: pulls Arm `0` at round `0`, Arm `1` iff
`x₀ ≤ 1/2` else Arm `2` at round `1`, and Arm `1` at rounds `≥ 2`. -/
private noncomputable def thresholdPolicy : MeasurablePolicy (Fin 3) :=
  ⟨thresholdDetPolicy, thresholdDetPolicy_isMeasurable⟩

private theorem thresholdPolicy_pullCounts_4 (X : Fin 3 × Fin 4 → ℝ) :
    pullCount (runStochastic thresholdPolicy.toDeterministicPolicy X 4) 0 = 1 ∧
    pullCount (runStochastic thresholdPolicy.toDeterministicPolicy X 4) 1 =
      (if X (0, 0) ≤ 1 / 2 then 3 else 2) ∧
    pullCount (runStochastic thresholdPolicy.toDeterministicPolicy X 4) 2 =
      (if X (0, 0) ≤ 1 / 2 then 0 else 1) := by
  have h1 : runStochastic thresholdPolicy.toDeterministicPolicy X 1 = [⟨0, X (0, 0)⟩] := by
    rw [runStochastic_succ, runStochastic_zero]
    simp [thresholdPolicy, thresholdDetPolicy]
  by_cases h : X (0, 0) ≤ 1 / 2
  · have hch : thresholdPolicy.toDeterministicPolicy.choose [⟨0, X (0, 0)⟩] = 1 :=
      ite_eq_left h
    have h2 : runStochastic thresholdPolicy.toDeterministicPolicy X 2 =
        [⟨0, X (0, 0)⟩, ⟨1, X (1, 0)⟩] := by
      rw [runStochastic_succ, h1]
      dsimp only
      rw [hch]
      simp
    have h3 : runStochastic thresholdPolicy.toDeterministicPolicy X 3 =
        [⟨0, X (0, 0)⟩, ⟨1, X (1, 0)⟩, ⟨1, X (1, 1)⟩] := by
      rw [runStochastic_succ, h2]
      simp [thresholdPolicy, thresholdDetPolicy]
    rw [runStochastic_succ, h3, ite_eq_left h, ite_eq_left h]
    simp [thresholdPolicy, thresholdDetPolicy]
  · have hch : thresholdPolicy.toDeterministicPolicy.choose [⟨0, X (0, 0)⟩] = 2 :=
      ite_eq_right h
    have h2 : runStochastic thresholdPolicy.toDeterministicPolicy X 2 =
        [⟨0, X (0, 0)⟩, ⟨2, X (2, 0)⟩] := by
      rw [runStochastic_succ, h1]
      dsimp only
      rw [hch]
      simp
    have h3 : runStochastic thresholdPolicy.toDeterministicPolicy X 3 =
        [⟨0, X (0, 0)⟩, ⟨2, X (2, 0)⟩, ⟨1, X (1, 0)⟩] := by
      rw [runStochastic_succ, h2]
      simp [thresholdPolicy, thresholdDetPolicy]
    rw [runStochastic_succ, h3, ite_eq_right h, ite_eq_right h]
    simp [thresholdPolicy, thresholdDetPolicy]

private theorem bandit3_means :
    bandit3.mean 0 = 1 / 2 ∧ bandit3.mean 1 = 0 ∧ bandit3.mean 2 = 1 / 4 ∧
      bandit3.bestMean = 1 / 2 := by
  have hm0 : bandit3.mean 0 = 1 / 2 := by
    rw [StochasticBandit.mean_def]
    change ∫ x in Set.Icc (0 : ℝ) 1, x = 1 / 2
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have hm1 : bandit3.mean 1 = 0 := by
    rw [StochasticBandit.mean_def]; change ∫ x, x ∂Measure.dirac (0 : ℝ) = 0; simp
  have hm2 : bandit3.mean 2 = 1 / 4 := by
    rw [StochasticBandit.mean_def]; change ∫ x, x ∂Measure.dirac (1 / 4 : ℝ) = 1 / 4; simp
  have hbest : bandit3.bestMean = 1 / 2 := by
    obtain ⟨iStar, hiStar, _⟩ := bandit3.exists_optimal_arm
    refine le_antisymm ?_ (hm0 ▸ bandit3.mean_le_bestMean 0)
    rw [← hiStar]
    fin_cases iStar
    · exact le_of_eq hm0
    · change bandit3.mean 1 ≤ 1 / 2; rw [hm1]; norm_num
    · change bandit3.mean 2 ≤ 1 / 2; rw [hm2]; norm_num
  exact ⟨hm0, hm1, hm2, hbest⟩

/-- Positive regression witness: on `bandit3` at `T = 4`, `thresholdPolicy` has integrable pull
counts and total reward, `∑ expectedPulls = 4`, `expectedReward = 5/8`, and exact Wald identity
`stochasticRegret = pseudoRegret = 11/8`. -/
example :
    (∀ i, Integrable
      (fun X => (pullCount (runStochastic thresholdPolicy.toDeterministicPolicy X 4) i : ℝ))
      (bandit3.sampleMeasure 4)) ∧
    Integrable
      (fun X =>
        ((runStochastic thresholdPolicy.toDeterministicPolicy X 4).map BanditStep.value).sum)
      (bandit3.sampleMeasure 4) ∧
    bandit3.expectedPulls thresholdPolicy 4 0 = 1 ∧
    bandit3.expectedPulls thresholdPolicy 4 1 = 5 / 2 ∧
    bandit3.expectedPulls thresholdPolicy 4 2 = 1 / 2 ∧
    (∑ i : Fin 3, bandit3.expectedPulls thresholdPolicy 4 i) = 4 ∧
    bandit3.expectedReward thresholdPolicy 4 = 5 / 8 ∧
    bandit3.stochasticRegret thresholdPolicy 4 = 11 / 8 ∧
    bandit3.pseudoRegret thresholdPolicy 4 = 11 / 8 := by
  obtain ⟨hm0, hm1, hm2, hbest⟩ := bandit3_means
  have hp0 : bandit3.expectedPulls thresholdPolicy 4 0 = 1 := by
    rw [StochasticBandit.expectedPulls_def]
    simp only [(thresholdPolicy_pullCounts_4 _).1, Nat.cast_one, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  have hp2 : bandit3.expectedPulls thresholdPolicy 4 2 = 1 / 2 := by
    rw [StochasticBandit.expectedPulls_def]
    let g : ℝ → ℝ := (Set.Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ))
    have hfun : (fun X : Fin 3 × Fin 4 → ℝ =>
          (pullCount (runStochastic thresholdPolicy.toDeterministicPolicy X 4) 2 : ℝ)) =
        fun X => g (X (0, 0)) := funext fun X => by
      rw [(thresholdPolicy_pullCounts_4 X).2.2]
      dsimp only [g]
      by_cases h : X (0, 0) ≤ 1 / 2
      · rw [ite_eq_left h, Nat.cast_zero, Set.indicator_of_notMem (Set.notMem_Ioi.mpr h)]
      · rw [ite_eq_right h, Nat.cast_one, Set.indicator_of_mem (Set.mem_Ioi.mpr (not_le.mp h))]
    have hmap : Measure.map (fun X : Fin 3 × Fin 4 → ℝ => X (0, 0)) (bandit3.sampleMeasure 4) =
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [StochasticBandit.sampleMeasure_def]
      exact (measurePreserving_eval (fun p : Fin 3 × Fin 4 => bandit3.law p.1) (0, 0)).map_eq
    have hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
    rw [hfun, ← integral_map (measurable_pi_apply (0, 0)).aemeasurable (hmap.symm ▸ hg), hmap]
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply measurableSet_Ioi,
      show Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩,
      Real.volume_Ioc]
    norm_num
  have hsum : ∑ i : Fin 3, bandit3.expectedPulls thresholdPolicy 4 i = 4 := by
    simpa using bandit3.sum_expectedPulls_eq thresholdPolicy 4
  have hp1 : bandit3.expectedPulls thresholdPolicy 4 1 = 5 / 2 := by
    rw [Fin.sum_univ_three, hp0, hp2] at hsum; linarith
  have hrew : bandit3.expectedReward thresholdPolicy 4 = 5 / 8 := by
    rw [bandit3.expectedReward_eq_sum_mean thresholdPolicy 4, Fin.sum_univ_three,
      hm0, hm1, hm2, hp0, hp1, hp2]
    norm_num
  have hps : bandit3.pseudoRegret thresholdPolicy 4 = 11 / 8 := by
    rw [bandit3.pseudoRegret_def, Fin.sum_univ_three]
    simp only [StochasticBandit.gap_def, hbest, hm0, hm1, hm2, hp0, hp1, hp2]
    norm_num
  have hst : bandit3.stochasticRegret thresholdPolicy 4 = 11 / 8 := by
    rw [bandit3.stochasticRegret_eq_pseudoRegret thresholdPolicy 4, hps]
  exact ⟨fun i => bandit3.integrable_pullCount thresholdPolicy 4 i,
    bandit3.integrable_reward thresholdPolicy 4, hp0, hp1, hp2, hsum, hrew, hst, hps⟩

/-! ### Deterministic embedding, mixing, loss/reward duality, and unified block reduction -/

/-- `DeterministicPolicy.toRandomized` executes `ucb1Policy` deterministically on
`twoArmOblivious`: round `0` pulls `false` (loss `0`) and round `1` pulls `true` (loss `0`), giving
exact total loss `0`, whereas the constant-`true` deterministic policy pays `1 + 0 = 1`. -/
example :
    expectedTotal (ucb1Policy (ι := Bool)).toRandomized twoArmOblivious.loss 2 = 0 ∧
      expectedTotal (⟨fun _ => true⟩ : DeterministicPolicy Bool).toRandomized
        twoArmOblivious.loss 2 = 1 := by
  constructor
  · rw [expectedTotal_toRandomized, Fin.sum_univ_two]
    have h0 : ucb1Policy.runOblivious twoArmOblivious.loss 2 0 = false := by
      change ucb1Policy.runOblivious twoArmOblivious.loss (1 + 1) (0 : Fin 1).castSucc = false
      rw [DeterministicPolicy.runOblivious_castSucc]
      change ucb1Policy.runOblivious twoArmOblivious.loss (0 + 1) (Fin.last 0) = false
      rw [DeterministicPolicy.runOblivious_last, historyOfArms_zero]
      have hmem : false ∈ unpulledArms ([] : List (BanditStep Bool)) := by simp
      rw [ucb1Policy_choose_of_nonempty ⟨false, hmem⟩]
      exact le_antisymm (min'_le _ false hmem) (Bool.false_le _)
    have h0_1 : ucb1Policy.runOblivious twoArmOblivious.loss 1 0 = false := by
      have h := DeterministicPolicy.runOblivious_castSucc ucb1Policy.toDeterministicPolicy
        twoArmOblivious.loss (0 : Fin 1)
      exact h.symm.trans h0
    have h1 : ucb1Policy.runOblivious twoArmOblivious.loss 2 1 = true := by
      change ucb1Policy.runOblivious twoArmOblivious.loss (1 + 1) (Fin.last 1) = true
      rw [DeterministicPolicy.runOblivious_last]
      have hhist : historyOfArms twoArmOblivious.loss
          (ucb1Policy.runOblivious twoArmOblivious.loss 1) = [⟨false, 0⟩] := by
        rw [historyOfArms_def, List.ofFn_succ, h0_1]
        simp [twoArmOblivious]
      rw [hhist]
      have hmem_t : true ∈ unpulledArms ([⟨false, 0⟩] : List (BanditStep Bool)) := by simp
      have hnot_f : false ∉ unpulledArms ([⟨false, 0⟩] : List (BanditStep Bool)) := by simp
      rw [ucb1Policy_choose_of_nonempty ⟨true, hmem_t⟩]
      have hmin := min'_mem (unpulledArms ([⟨false, 0⟩] : List (BanditStep Bool))) ⟨true, hmem_t⟩
      cases h : (unpulledArms ([⟨false, 0⟩] : List (BanditStep Bool))).min' ⟨true, hmem_t⟩
      · rw [h] at hmin
        exact False.elim (hnot_f hmin)
      · rfl
    rw [h0, h1]
    simp [twoArmOblivious]
  · rw [expectedTotal_toRandomized, Fin.sum_univ_two]
    have ht0 : (⟨fun _ => true⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss 2 0 = true := by
      change (⟨fun _ => true⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss (1 + 1) (0 : Fin 1).castSucc = true
      rw [DeterministicPolicy.runOblivious_castSucc]
      change (⟨fun _ => true⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss (0 + 1) (Fin.last 0) = true
      rw [DeterministicPolicy.runOblivious_last]
    have ht1 : (⟨fun _ => true⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss 2 1 = true := by
      change (⟨fun _ => true⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss (1 + 1) (Fin.last 1) = true
      rw [DeterministicPolicy.runOblivious_last]
    rw [ht0, ht1]
    simp [twoArmOblivious]

/-- Behavioral mixing (`RandomizedPolicy.mix`) of the two constant deterministic policies on
`twoArmOblivious` over `T = 2` rounds achieves expected loss `(1 / 2) * (1 / 2) + (1 / 2) * 1 =
3 / 4`. -/
example :
    expectedTotal
      (RandomizedPolicy.mix (Cslib.Probability.PMF.uniformOfFintype Bool)
        fun b : Bool => (⟨fun _ => b⟩ : DeterministicPolicy Bool).toRandomized)
      twoArmOblivious.loss 2 = 3 / 4 := by
  rw [expectedTotal_mix, Fintype.sum_bool]
  have hconst (b : Bool) (t : Fin 2) :
      (⟨fun _ => b⟩ : DeterministicPolicy Bool).runOblivious twoArmOblivious.loss 2 t = b := by
    fin_cases t
    · change (⟨fun _ => b⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss (1 + 1) (0 : Fin 1).castSucc = b
      rw [DeterministicPolicy.runOblivious_castSucc]
      change (⟨fun _ => b⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss (0 + 1) (Fin.last 0) = b
      rw [DeterministicPolicy.runOblivious_last]
    · change (⟨fun _ => b⟩ : DeterministicPolicy Bool).runOblivious
        twoArmOblivious.loss (1 + 1) (Fin.last 1) = b
      rw [DeterministicPolicy.runOblivious_last]
  simp only [expectedTotal_toRandomized, hconst, Fin.sum_univ_two,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num [twoArmOblivious]

/-- Loss-vs-reward conversion on `ObliviousBandit`: `ofReward` / `toReward` round-trip, and
adapting reward-based `exp3GammaPolicy` via `.flipFeedback` bounds `twoArmOblivious.pseudoRegret`
directly. -/
example :
    ObliviousBandit.ofReward twoArmOblivious.toReward twoArmOblivious.toReward_mem_unitInterval =
        twoArmOblivious ∧
      twoArmOblivious.pseudoRegret (exp3GammaPolicy (exp3GammaRate 2 4)).flipFeedback 4 ≤
        2 * √(8 * (exp 1 - 1) * log 2) := by
  refine ⟨twoArmOblivious.ofReward_toReward, ?_⟩
  rw [twoArmOblivious.pseudoRegret_flipFeedback_eq_obliviousRewardRegret]
  have h := exp3Gamma_rewardRegret_le_sqrt (ι := Bool) 4
    (fun s _ a => twoArmOblivious.toReward_mem_unitInterval s a)
  simpa only [Fintype.card_bool, Nat.cast_ofNat,
    show (exp 1 - 1) * 4 * 2 * log 2 = 8 * (exp 1 - 1) * log 2 by ring] using h

/-- Loss-law conversion on `StochasticBandit`: building a reward bandit via
`StochasticBandit.ofLossLaw` from a `Bernoulli(1/2)` loss on `false` and `δ_0` loss on `true`
yields exact loss-gap `gap false = 1 / 2`, `gap true = 0`, and feeds directly into `UCB1`. -/
example :
    let lossLaw : Bool → Measure ℝ := fun b => if b then Measure.dirac (0 : ℝ) else bernoulliHalfLaw
    have hprob : ∀ b, IsProbabilityMeasure (lossLaw b) := fun b => by cases b <;> infer_instance
    have hmem : ∀ b, ∀ᵐ x ∂(lossLaw b), x ∈ Set.Icc (0 : ℝ) 1 := fun b => by
      have h0 : ∀ᵐ x ∂Measure.dirac (0 : ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
        (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr (by norm_num)
      have h1 : ∀ᵐ x ∂Measure.dirac (1 : ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
        (ae_dirac_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc).mpr (by norm_num)
      cases b
      · simp only [lossLaw, Bool.false_eq_true, ↓reduceIte, bernoulliHalfLaw, ae_add_measure_iff]
        exact ⟨Measure.ae_smul_measure h0 _, Measure.ae_smul_measure h1 _⟩
      · simpa only [lossLaw, ↓reduceIte] using h0
    let B := StochasticBandit.ofLossLaw lossLaw hprob hmem
    B.gap false = 1 / 2 ∧ B.gap true = 0 ∧
      B.pseudoRegret ucb1Policy 10 ≤ 16 * log 10 + (1 + π ^ 2 / 3) / 2 := by
  intro lossLaw hprob hmem B
  have hmean_f : ∫ x : ℝ, x ∂(lossLaw false) = 1 / 2 := by
    change ∫ x : ℝ, x ∂bernoulliHalfLaw = 1 / 2
    rw [bernoulliHalfLaw]
    have hint0 : Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (a := (0 : ℝ)) (f := id) (by simp)).smul_measure (by norm_num)
    have hint1 : Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (a := (1 : ℝ)) (f := id) (by simp)).smul_measure (by norm_num)
    rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hmean_t : ∫ x : ℝ, x ∂(lossLaw true) = 0 := by
    change ∫ x : ℝ, x ∂Measure.dirac (0 : ℝ) = 0
    simp [integral_dirac]
  have hinf : (univ.inf' univ_nonempty fun b : Bool => ∫ x : ℝ, x ∂(lossLaw b)) = 0 := by
    apply le_antisymm
    · exact (inf'_le (fun b : Bool => ∫ x : ℝ, x ∂(lossLaw b)) (mem_univ true)).trans_eq hmean_t
    · rw [Finset.le_inf'_iff]
      intro b _
      cases b <;> linarith [hmean_f, hmean_t]
  have hgap_f : B.gap false = 1 / 2 := by
    rw [StochasticBandit.ofLossLaw_gap, hmean_f, hinf]
    norm_num
  have hgap_t : B.gap true = 0 := by
    rw [StochasticBandit.ofLossLaw_gap, hmean_t, hinf]
    norm_num
  refine ⟨hgap_f, hgap_t, ?_⟩
  rw [← B.stochasticRegret_eq_pseudoRegret ucb1Policy 10]
  have h := ucb1_stochasticRegret_le B (T := 10) (by omega)
  have hfilter : (univ.filter fun b : Bool => 0 < B.gap b) = {false} := by
    ext b
    cases b <;> simp [hgap_f, hgap_t]
  rw [hfilter, sum_singleton, Fintype.sum_bool, hgap_f, hgap_t] at h
  norm_num at h
  linarith

/-- Unified `Bandits` Theorem 4.17 (`mabMWPolicy_pseudoRegret_le`): on `twoArmOblivious` at
`T = 16`, the standalone `RandomizedPolicy` `mabMWPolicy` achieves pseudo-regret at most
`56 * log 2`, and on `Unit` at `T = 5` achieves pseudo-regret at most `0`. -/
example (E1 : ObliviousBandit Unit) :
    twoArmOblivious.pseudoRegret (mabMWPolicy (ι := Bool) (T := 16) (by decide)) 16 ≤
        56 * log 2 ∧
      E1.pseudoRegret (mabMWPolicy (ι := Unit) (T := 5) (by decide)) 5 ≤ 0 := by
  constructor
  · have h := mabMWPolicy_pseudoRegret_le twoArmOblivious (T := 16) (by decide)
    have hpow16 : (16 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 8 := by
      have h16 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
      rw [h16, ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
      norm_num
    refine h.trans_eq ?_
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    calc 7 * (16 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) * log 2
        = 7 * ((16 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * log 2 := by ring
      _ = 56 * log 2 := by rw [hpow16]; ring
  · simpa [Fintype.card_unit] using mabMWPolicy_pseudoRegret_le E1 (T := 5) (by decide)

end CslibFrontierTests.Bandits

end CslibFrontierTests.Merged.Bandits

namespace CslibFrontierTests.Merged.BanditFPL

namespace CslibFrontierTests.BanditFPL

open Finset Real
open Cslib.MachineLearning.OnlineLearning.Experts
open Cslib.MachineLearning.OnlineLearning.FPL
open scoped BigOperators

/-! ### Shared test loss sequences -/

/-- Alternating two-expert binary losses `(1, 0), (0, 1), (1, 0), (0, 1), …`. -/
private def altLoss (t : ℕ) (i : Fin 2) : ℝ :=
  if t % 2 = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)

private lemma altLoss_mem_Icc (t : ℕ) (i : Fin 2) : altLoss t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold altLoss
  split_ifs <;> norm_num

private lemma isOnlineAlgorithm_pw_half {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsOnlineAlgorithm (prob (mwFactor (1 / 2)) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
  isOnlineAlgorithm_prob fun x hx => by
    rw [mwFactor_apply]
    linarith [hx.2]

/-! ### Partial-information (bandit) block-exploration reduction (`Bandits/BlockReduction.lean`) -/

/-- Canonical injection `0 ↦ 0, 1 ↦ 1` of `Fin 2` into `Fin 3`. -/
private def emb23 : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

/-- Uniform injection schedule for `Fin 2` inside blocks of length `m = 3`. -/
private noncomputable def sched23 : ExplorationSchedule (Fin 2) 3 (Fin 2 ↪ Fin 3) :=
  uniformInjExplorationSchedule (by omega : 0 < 3) (by decide : Fintype.card (Fin 2) ≤ 3)

/-- Concrete block average over `m = 3`: block `0` of `altLoss` has `(1, 0), (0, 1), (1, 0)`,
giving `(2 / 3, 1 / 3)`. -/
example : blockAvgLoss 3 altLoss 0 0 = 2 / 3 ∧ blockAvgLoss 3 altLoss 0 1 = 1 / 3 := by
  simp only [blockAvgLoss_apply, Fin.sum_univ_three]
  norm_num [altLoss]

/-- Under `ω = ![emb23, emb23]`, in block `0` round `0` explores arm `0`, round `1` explores arm
`1`, and round `2` (`r = 2`) exploits with `H`. -/
example (H : (ℕ → Fin 2 → ℝ) → ℕ → Fin 2 → ℝ) :
    let ω : Fin 2 → (Fin 2 ↪ Fin 3) := ![emb23, emb23]
    mabPlay (by omega : 0 < 3) sched23 H ω altLoss 0 0 = 1 ∧
      mabPlay (by omega : 0 < 3) sched23 H ω altLoss 1 1 = 1 ∧
      mabPlay (by omega : 0 < 3) sched23 H ω altLoss 2 0 =
        H (exploredLoss sched23 ω altLoss) 0 0 := by
  intro ω
  refine ⟨?_, ?_, ?_⟩
  · have h := mabPlay_apply_explore (by omega : 0 < 3) sched23 H ω altLoss 0 0 0
    have h0 : (sched23.time (ω 0) 0).val = 0 := by
      simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
      decide
    simpa only [Fin.val_zero, zero_mul, zero_add, h0, ↓reduceIte] using h
  · have h := mabPlay_apply_explore (by omega : 0 < 3) sched23 H ω altLoss 0 1 1
    have h1 : (sched23.time (ω 0) 1).val = 1 := by
      simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
      decide
    simpa only [Fin.val_zero, zero_mul, zero_add, h1, ↓reduceIte] using h
  · have h := mabPlay_apply_exploit (by omega : 0 < 3) sched23 H ω altLoss 0
      (r := (2 : Fin 3)) (fun i => by
        simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
        fin_cases i <;> decide) 0
    simpa only [Fin.val_zero, Fin.val_two, zero_mul, zero_add] using h

/-- **Bandit-feedback invariance (`mabPlay_bandit_congr`)**: under `ω = ![emb23, emb23]`, in block
`0` only `(t = 0, i = 0)` and `(t = 1, i = 1)` are observed. Replacing every other entry of
`altLoss` (the unplayed arms `(0, 1)` and `(1, 0)`, both arms at exploitation round `2`, and all
rounds `t ≥ 3`) with `42` leaves `mabPlay` at round `5` (`τ = 1, r = 2`) completely unchanged. -/
example :
    let ω : Fin 2 → (Fin 2 ↪ Fin 3) := ![emb23, emb23]
    let ℓ_unobs : ℕ → Fin 2 → ℝ := fun t i =>
      if (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i = 1) then altLoss t i else 42
    mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω altLoss 5 =
      mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω ℓ_unobs 5 := by
  intro ω ℓ_unobs
  refine mabPlay_bandit_congr (by omega : 0 < 3) sched23 isOnlineAlgorithm_pw_half ω
    (fun σ _ i => altLoss_mem_Icc _ i) fun σ hσ i => ?_
  fin_cases σ
  · fin_cases i
    · have h0 : (sched23.time (ω 0) 0).val = 0 := by
        simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
        decide
      change altLoss (0 * 3 + (sched23.time (ω 0) 0).val) 0 =
        ℓ_unobs (0 * 3 + (sched23.time (ω 0) 0).val) 0
      rw [h0]
      rfl
    · have h1 : (sched23.time (ω 0) 1).val = 1 := by
        simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
        decide
      change altLoss (0 * 3 + (sched23.time (ω 0) 1).val) 1 =
        ℓ_unobs (0 * 3 + (sched23.time (ω 0) 1).val) 1
      rw [h1]
      rfl
  · change 1 < 5 / 3 at hσ
    omega

/-- **Observed-arm sensitivity witness**: flipping *only* the observed arm's loss at `(0, 0)`
from `altLoss 0 0 = 1` to `0` changes `mabPlay` in block `1` (round `5`) from `(1 / 2, 1 / 2)` to
`(2 / 3, 1 / 3)`, proving `mabPlay_bandit_congr`'s hypothesis cannot omit observed exploration
entries. -/
example :
    let ω : Fin 2 → (Fin 2 ↪ Fin 3) := ![emb23, emb23]
    let ℓ_obsFlip : ℕ → Fin 2 → ℝ := fun t i =>
      if t = 0 ∧ i = 0 then 0 else altLoss t i
    mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω altLoss 5 0 = 1 / 2 ∧
      mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω ℓ_obsFlip 5 0 = 2 / 3 ∧
      mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω altLoss 5 ≠
        mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω ℓ_obsFlip 5 := by
  intro ω ℓ_obsFlip
  have hnoexp : ∀ i : Fin 2, sched23.time (ω 1) i ≠ (2 : Fin 3) := fun i => by
    simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
    fin_cases i <;> decide
  have hexpl_alt : mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω altLoss 5 0 =
      prob (mwFactor (1 / 2)) (exploredLoss sched23 ω altLoss) 1 0 := by
    simpa only [Fin.isValue, Fin.val_one, Fin.val_two, one_mul, Nat.reduceAdd] using
      mabPlay_apply_exploit (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω altLoss 1
        hnoexp 0
  have hexpl_flip : mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω ℓ_obsFlip 5 0 =
      prob (mwFactor (1 / 2)) (exploredLoss sched23 ω ℓ_obsFlip) 1 0 := by
    simpa only [Fin.isValue, Fin.val_one, Fin.val_two, one_mul, Nat.reduceAdd] using
      mabPlay_apply_exploit (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω ℓ_obsFlip 1
        hnoexp 0
  have ht0 : (sched23.time (ω ⟨0, by omega⟩) 0).val = 0 := by
    simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
    decide
  have ht1 : (sched23.time (ω ⟨0, by omega⟩) 1).val = 1 := by
    simp only [sched23, uniformInjExplorationSchedule_time, emb23, ω]
    decide
  have hc_alt0 : exploredLoss sched23 ω altLoss 0 0 = 1 := by
    rw [exploredLoss_of_lt sched23 ω altLoss (by omega : 0 < 2) 0, zero_mul, zero_add, ht0]
    norm_num [altLoss]
  have hc_alt1 : exploredLoss sched23 ω altLoss 0 1 = 1 := by
    rw [exploredLoss_of_lt sched23 ω altLoss (by omega : 0 < 2) 1, zero_mul, zero_add, ht1]
    norm_num [altLoss]
  have hc_flip0 : exploredLoss sched23 ω ℓ_obsFlip 0 0 = 0 := by
    rw [exploredLoss_of_lt sched23 ω ℓ_obsFlip (by omega : 0 < 2) 0, zero_mul, zero_add, ht0]
    simp only [ℓ_obsFlip, and_self, ↓reduceIte]
  have hc_flip1 : exploredLoss sched23 ω ℓ_obsFlip 0 1 = 1 := by
    rw [exploredLoss_of_lt sched23 ω ℓ_obsFlip (by omega : 0 < 2) 1, zero_mul, zero_add, ht1]
    norm_num [ℓ_obsFlip, altLoss]
  have hval_alt : mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω altLoss 5 0 =
      1 / 2 := by
    rw [hexpl_alt, prob, potential, Fin.sum_univ_two, weight_succ, weight_succ, weight_zero,
      weight_zero, hc_alt0, hc_alt1]
    norm_num [mwFactor_apply]
  have hval_flip : mabPlay (by omega : 0 < 3) sched23 (prob (mwFactor (1 / 2))) ω ℓ_obsFlip 5 0 =
      2 / 3 := by
    rw [hexpl_flip, prob, potential, Fin.sum_univ_two, weight_succ, weight_succ, weight_zero,
      weight_zero, hc_flip0, hc_flip1]
    norm_num [mwFactor_apply]
  refine ⟨hval_alt, hval_flip, fun heq => ?_⟩
  have hcongr := congrFun heq 0
  rw [hval_alt, hval_flip] at hcongr
  norm_num at hcongr

/-- Generic block reduction `mabPlay_expected_loss_le` on a non-divisible horizon
`T = 7 = 2 * 3 + 1` with capped Polynomial Weights (`mw_regret_le_sqrt_of_mem_Icc`). -/
example :
    have : Nonempty (Fin 2 ↪ Fin 3) := ⟨emb23⟩
    (𝔼 ω : Fin 2 → (Fin 2 ↪ Fin 3),
        ∑ t ∈ range 7, ∑ j,
          mabPlay (by omega : 0 < 3) sched23
            (prob (mwFactor (min √(log (Fintype.card (Fin 2)) / (2 : ℕ)) (1 / 2))))
            ω altLoss t j * altLoss t j) ≤
      minCumLoss altLoss 7 + 2 * 2 + 1 + 3 * (2 * √(2 * log 2)) := by
  have : Nonempty (Fin 2 ↪ Fin 3) := ⟨emb23⟩
  have halg : IsOnlineAlgorithm
      (prob (mwFactor (min √(log (Fintype.card (Fin 2)) / (2 : ℕ)) (1 / 2))) :
        (ℕ → Fin 2 → ℝ) → ℕ → Fin 2 → ℝ) :=
    isOnlineAlgorithm_prob fun x hx => by
      rw [mwFactor_apply]
      have hnn : 0 ≤ min √(log (Fintype.card (Fin 2)) / (2 : ℕ)) (1 / 2) :=
        le_min (sqrt_nonneg _) (by norm_num)
      have hle : min √(log (Fintype.card (Fin 2)) / (2 : ℕ)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      nlinarith [hx.2]
  have h := mabPlay_expected_loss_le (ι := Fin 2) (m := 3) (K := 2) (T := 7)
    (by omega) (by omega) sched23 halg (ℓ := altLoss) (fun t _ i => altLoss_mem_Icc t i)
    (R := 2 * √((2 : ℕ) * log (Fintype.card (Fin 2))))
    (fun c hc k => mw_regret_le_sqrt_of_mem_Icc hc k)
  simpa only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceMul, Nat.reduceSub, Nat.cast_one] using h

/-- Concrete Theorem 4.17 (`mabMW_expected_loss_le`) on `Fin 2` at `T = 16`: since
`16^{2/3} * 2^{1/3} = (16^2 * 2)^{1/3} = 8`, expected regret is at most `56 * log 2`. -/
example :
    let N := Fintype.card (Fin 2)
    let K := mabBlockCount N 16
    let m := mabBlockLen N 16
    let sched := uniformInjExplorationSchedule (ι := Fin 2)
      (mabBlockLen_pos Fintype.card_pos (by decide : N ≤ 16))
      (le_mabBlockLen Fintype.card_pos (by decide : N ≤ 16))
    let H := prob (mwFactor (min √(log N / K) (1 / 2)))
    (𝔼 ω : Fin K → (Fin 2 ↪ Fin m),
        ∑ t ∈ range 16, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos (by decide : N ≤ 16))
          sched H ω altLoss t j * altLoss t j) ≤
      minCumLoss altLoss 16 + 56 * log 2 := by
  have h := mabMW_expected_loss_le (ι := Fin 2) (T := 16) (by decide)
    (ℓ := altLoss) (fun t _ i => altLoss_mem_Icc t i)
  have hpow16 : (16 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 8 := by
    have h16 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
    rw [h16, ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
    norm_num
  dsimp only at h ⊢
  refine h.trans_eq ?_
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  calc minCumLoss altLoss 16 +
        7 * (16 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) * log 2
      = minCumLoss altLoss 16 +
          7 * ((16 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) * log 2 := by ring
    _ = minCumLoss altLoss 16 + 56 * log 2 := by rw [hpow16]; ring

/-- Single-arm degenerate boundary `N = 1` (`Unit`, `T = 5`) for `mabMW_expected_loss_le`: since
`log 1 = 0`, Theorem 4.17 gives exact zero regret `𝔼[L_MAB^5] ≤ minCumLoss ℓ 5`. -/
example (ℓ : ℕ → Unit → ℝ) (hℓ : ∀ t < 5, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let N := Fintype.card Unit
    let K := mabBlockCount N 5
    let m := mabBlockLen N 5
    let sched := uniformInjExplorationSchedule (ι := Unit)
      (mabBlockLen_pos Fintype.card_pos (by decide : N ≤ 5))
      (le_mabBlockLen Fintype.card_pos (by decide : N ≤ 5))
    let H := prob (mwFactor (min √(log N / K) (1 / 2)))
    (𝔼 ω : Fin K → (Unit ↪ Fin m),
        ∑ t ∈ range 5, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos (by decide : N ≤ 5))
          sched H ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ 5 := by
  have h := mabMW_expected_loss_le (ι := Unit) (T := 5) (by decide) hℓ
  simpa only [Fintype.card_unit, Nat.cast_one, log_one, mul_zero, add_zero] using h

/-! ### Follow the Perturbed Leader (`FPL.lean`) -/

/-- Lexicographic tie-breaking and strict preference of `fplLeader`, plus positive scale invariance
(`fplLeader_smul_pos`). -/
example :
    fplLeader (fun a : Fin 2 => Pi.single a (1 : ℝ)) ![3, 3] = 0 ∧
      fplLeader (fun a : Fin 2 => Pi.single a (1 : ℝ)) ![4, 3] = 1 ∧
      fplLeader (fun a : Fin 2 => Pi.single a (1 : ℝ)) ((5 : ℝ) • ![4, 3]) = 1 := by
  have htie : fplLeader (fun a : Fin 2 => Pi.single a (1 : ℝ)) ![3, 3] = 0 := by
    rw [fplLeader_eq_iff]
    refine ⟨fun b => ?_, fun b hb => absurd hb (Fin.not_lt_zero b)⟩
    fin_cases b <;> norm_num [single_dotProduct]
  have hstrict : fplLeader (fun a : Fin 2 => Pi.single a (1 : ℝ)) ![4, 3] = 1 := by
    rw [fplLeader_eq_iff]
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · fin_cases b <;> norm_num [single_dotProduct]
    · fin_cases b
      · norm_num [single_dotProduct]
      · exact absurd hb (lt_irrefl _)
  exact ⟨htie, hstrict, (fplLeader_smul_pos _ (by norm_num : (0 : ℝ) < 5) _).trans hstrict⟩

/-- Combinatorial online linear optimization example: choosing a 2-element subset `Fin 3 \ {a}`
(`twoEdgeVec a i = if i = a then 0 else 1`) against `[0, 1]^3` edge costs over `T = 6` rounds
(`D = 1`, `R = 1`, `A = 3`, so `2 * √(1 * 1 * 3 * 6) = 2 * √18`). -/
private def twoEdgeVec (a i : Fin 3) : ℝ :=
  if i = a then 0 else 1

example (ℓ : ℕ → Fin 3 → ℝ) (hℓ : ∀ t < 6, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (a_star : Fin 3) :
    let ε := √((1 : ℝ) / (1 * 3 * (6 : ℕ)))
    ∑ t ∈ range 6, ∑ a : Fin 3, fplProb twoEdgeVec ε ℓ t a * (twoEdgeVec a ⬝ᵥ ℓ t) ≤
      ∑ t ∈ range 6, (twoEdgeVec a_star ⬝ᵥ ℓ t) + 2 * √(18 : ℝ) := by
  have hdot : ∀ (c : Fin 3 → ℝ) (a : Fin 3), twoEdgeVec a ⬝ᵥ c = (∑ i, c i) - c a := fun c a => by
    have h1 : ∑ i : Fin 3, c i = c a + twoEdgeVec a ⬝ᵥ c := by
      have ha : c a = ∑ i : Fin 3, if i = a then c i else 0 := by
        simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [ha, dotProduct, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold twoEdgeVec; split_ifs <;> ring
    linarith
  have hspan_box : ∀ {u : Fin 3 → ℝ}, (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a b : Fin 3, twoEdgeVec a ⬝ᵥ u - twoEdgeVec b ⬝ᵥ u ≤ 1 := by
    intro u hu a b
    rw [hdot u a, hdot u b]
    linarith [(hu a).1, (hu b).2]
  have h := fpl_regret_le_sqrt twoEdgeVec (D := 1) (R := 1) (A := 3)
    zero_lt_one zero_lt_one (by norm_num) (ℓ := ℓ) (T := 6) (by omega)
    (fun a b u hu => hspan_box (fun i => ⟨hu.1 i, hu.2 i⟩) a b)
    (fun t ht a b => hspan_box (hℓ t ht) a b)
    (fun t ht => by
      calc ∑ i : Fin 3, |ℓ t i| ≤ ∑ _i : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => by
            rw [abs_of_nonneg (hℓ t ht i).1]; exact (hℓ t ht i).2
        _ = 3 := by norm_num)
    a_star
  simpa only [Nat.cast_ofNat, show (1 : ℝ) * (1 * 3 * 6) = 18 by norm_num] using h

/-- Tuned FPL experts regret `fpl_experts_regret_le_sqrt` on `Fin 2`, `T = 8`: at most `8`. -/
example : ∑ t ∈ range 8, ∑ a : Fin 2,
      fplExpertsProb √(1 / (2 * 8)) altLoss t a * altLoss t a ≤
    ∑ t ∈ range 8, altLoss t 0 + 8 := by
  have h := fpl_experts_regret_le_sqrt (ι := Fin 2) (ℓ := altLoss) (T := 8) (by omega)
    (fun t _ i => altLoss_mem_Icc t i) 0
  have hsqrt : (2 : ℝ) * √(2 * 8) = 8 := by
    rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  simpa only [Fintype.card_fin, Nat.cast_ofNat, hsqrt] using h

/-- Causality of `fplExpertsProb` (`isOnlineAlgorithm_fplExpertsProb`): future loss modifications
leave round-`t` distributions invariant (`fplProb_congr` via `fplExpertsProb_def`), and
`fplExpertsProb` satisfies Theorem 4.1's dynamic-regret lower bound (`exists_dynamic_regret_ge`). -/
example :
    (fplExpertsProb (ι := Fin 2) 1 altLoss 3 =
      fplExpertsProb (ι := Fin 2) 1 (fun s i => if s < 3 then altLoss s i else 99) 3) ∧
    ∃ (ℓ : ℕ → Fin 3 → ℝ) (g : ℕ → Fin 3),
      (∀ t < 6, ∀ i, ℓ t i = 0 ∨ ℓ t i = 1) ∧
      (∑ t ∈ range 6, ℓ t (g t) = 0) ∧
      (4 : ℝ) ≤ ∑ t ∈ range 6, ∑ i, fplExpertsProb 1 ℓ t i * ℓ t i := by
  refine ⟨?_, ?_⟩
  · rw [fplExpertsProb_def, fplExpertsProb_def]
    exact fplProb_congr _ 1 fun s hs => by
      funext i
      simp only [hs, ↓reduceIte]
  · obtain ⟨ℓ, g, h01, hg, hlb⟩ :=
      exists_dynamic_regret_ge (ι := Fin 3) (isOnlineAlgorithm_fplExpertsProb 1) 6
    refine ⟨ℓ, g, h01, hg, ?_⟩
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hlb
    linarith

end CslibFrontierTests.BanditFPL

end CslibFrontierTests.Merged.BanditFPL

namespace CslibFrontierTests.Merged.BlackwellCalibration

/-!
# Checked tests for Blackwell approachability and calibrated forecasting

Ordinary-import client checks (no private imports) exercising both modules with non-vacuous positive
witnesses and negative / non-approachability counterexamples:

1. **Finite-horizon Blackwell approachability (`Blackwell`)**:
   * A concrete 2×2 matching-pennies payoff game targeting `{0}` that *satisfies*
     `SatisfiesResponseCondition` (hence `SatisfiesHalfspaceCondition` and a finite-horizon
     pointwise-in-`T` `L²`/`L¹`/Markov `O(1 / √T)` adaptive randomized strategy against
     deterministic adaptive adversaries via `exists_approachStrategy_of_response`).
   * A concrete 2×2 shifted game whose payoffs are always `≥ 1` along column `true`, so it *fails*
     `SatisfiesResponseCondition` and `SatisfiesHalfspaceCondition` and triggers the converse
     `exists_nonapproachable_dist_ge` (separating every sequence of strategies away from
     `Set.Iic 0` uniformly across `T ≥ 1`).
2. **Calibrated forecasting (`Calibration`)**:
   * Deterministic impossibility instances (`const 0` fails calibration with `detCalError ≥ 1 / 2`).
   * Explicit 3-point grid `K = 2` (`{0, 1 / 2, 1}`) checking `calPayoff_response` and concrete
     2-point `fosterVohraDist` support/weights when `w = (1, -1, -2)` (splits `(1/2, 1/2, 0)` on
     `{0, 1/2}`).
   * Finite-sample expectation & Markov probability bounds (`fosterVohra_expected_calError_le`,
     `fosterVohra_prob_calError_ge_le`) and `(ε, δ)` calibration witness at `ε = 1 / 4`,
     `δ = 1 / 10`.
-/

namespace CslibFrontierTests.BlackwellCalibration

open Finset Real Set Cslib Cslib.MachineLearning.OnlineLearning.Blackwell
open scoped RealInnerProductSpace

/-! ### Blackwell approachability: positive and negative witnesses -/

/-- Matching-pennies payoff `m : Bool → Bool → ℝ` (`+1` on diagonal, `-1` off-diagonal). -/
private def mpPayoff (i j : Bool) : ℝ := if i = j then 1 else -1

/-- `{0} ⊆ ℝ` satisfies `SatisfiesResponseCondition` for matching pennies (uniform `p = (1/2, 1/2)`
yields expected payoff `0` against every mixed column strategy `q`). -/
private theorem mpPayoff_response : SatisfiesResponseCondition mpPayoff ({0} : Set ℝ) := by
  intro q _ _
  refine ⟨fun _ => (1 / 2 : ℝ), fun _ => by norm_num, by simp, ?_⟩
  simp [bilinearPayoff, mpPayoff]
  ring

example : SatisfiesResponseCondition mpPayoff ({0} : Set ℝ) := mpPayoff_response

/-- Positive witness: matching pennies against `{0}` satisfies `SatisfiesHalfspaceCondition` and
yields a stationary `FeedbackRule` via `exists_approachStrategy_of_response` satisfying the
pointwise-in-`T` finite-horizon `L²`, `L¹`, and Markov tail bounds against every deterministic
adaptive adversary (in particular `Pr[dist(x̄_16, {0}) ≥ 1] ≤ 1 / 4` at `T = 16`, `ε = 1`). -/
example :
    SatisfiesHalfspaceCondition mpPayoff ({0} : Set ℝ) ∧
    ∃ rule : FeedbackRule Bool ℝ,
      ∀ (adv : List Bool → Bool) (T : ℕ), 0 < T →
        expectHistory (rule.toStrategy mpPayoff adv) T []
            (fun h => distToSet ({0} : Set ℝ) ((T : ℝ)⁻¹ • sumPayoff mpPayoff adv h) ^ 2) ≤
          (2 * 1) ^ 2 / (T : ℝ) ∧
        expectHistory (rule.toStrategy mpPayoff adv) T []
            (fun h => distToSet ({0} : Set ℝ) ((T : ℝ)⁻¹ • sumPayoff mpPayoff adv h)) ≤
          2 * 1 / Real.sqrt T ∧
        expectHistory (rule.toStrategy mpPayoff adv) 16 []
            (fun h => if (1 : ℝ) ≤ distToSet ({0} : Set ℝ) ((16 : ℝ)⁻¹ • sumPayoff mpPayoff adv h)
              then (1 : ℝ) else 0) ≤
          1 / 4 := by
  have hcomplete : IsComplete ({0} : Set ℝ) := isClosed_singleton.isComplete
  have hcvx : Convex ℝ ({0} : Set ℝ) := convex_singleton 0
  have hR : ∀ i j : Bool, ‖mpPayoff i j - 0‖ ≤ 1 := fun i j => by
    cases i <;> cases j <;> norm_num [mpPayoff]
  obtain ⟨rule, _, hbd⟩ := exists_approachStrategy_of_response hcomplete hcvx
    (Set.mem_singleton 0) mpPayoff zero_le_one hR mpPayoff_response
  refine ⟨halfspace_of_response mpPayoff_response, rule, fun adv T hT => ?_⟩
  exact ⟨(hbd adv T hT).1, (hbd adv T hT).2.1,
    ((hbd adv 16 (by decide)).2.2 1 one_pos).trans_eq (by norm_num)⟩

/-- Negative witness: a payoff matrix with column `true` strictly positive (`≥ 1`) cannot
approach `Set.Iic 0` (`(-∞, 0]`). -/
private def unapproachablePayoff (i j : Bool) : ℝ := if j then 1 else if i then 0 else -1

private theorem unapproachablePayoff_not_response :
    ¬ SatisfiesResponseCondition unapproachablePayoff (Set.Iic (0 : ℝ)) := by
  intro hresp
  obtain ⟨p, _, hp1, hmem⟩ := hresp (fun j => if j then 1 else 0)
    (fun j => by cases j <;> norm_num) (by simp)
  have hval : bilinearPayoff unapproachablePayoff p (fun j => if j then 1 else 0) = 1 := by
    simp only [bilinearPayoff, Fintype.sum_bool, ↓reduceIte, mul_one, unapproachablePayoff,
      smul_eq_mul]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero]
    simpa [Fintype.sum_bool] using hp1
  rw [hval] at hmem
  exact absurd hmem (by norm_num)

example :
    ¬ SatisfiesResponseCondition unapproachablePayoff (Set.Iic (0 : ℝ)) ∧
    ¬ SatisfiesHalfspaceCondition unapproachablePayoff (Set.Iic (0 : ℝ)) :=
  ⟨unapproachablePayoff_not_response,
    (satisfiesResponseCondition_iff_halfspace ⟨0, le_rfl⟩ isClosed_Iic.isComplete
      (convex_Iic 0)).not.mp unapproachablePayoff_not_response⟩

/-- Applying the open-loop necessity converse (`exists_nonapproachable_dist_ge`) to the game above
gives a stationary adversary `q` and positive gap `δ > 0` holding uniformly for all horizons
`T ≥ 1`. -/
example :
    ∃ (q : Bool → ℝ) (δ : ℝ),
      (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ 0 < δ ∧
      ∀ (T : ℕ), 0 < T →
        ∀ (p : ℕ → Bool → ℝ), (∀ t < T, (∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1) →
          δ ≤ distToSet (Set.Iic (0 : ℝ))
            (vecAvg (fun t => bilinearPayoff unapproachablePayoff (p t) q) T) :=
  exists_nonapproachable_dist_ge ⟨0, le_rfl⟩ isClosed_Iic.isComplete (convex_Iic 0)
    unapproachablePayoff_not_response

/-- Adaptive `FeedbackRule` non-approachability check on `unapproachablePayoff` via
`exists_adaptive_nonapproachable_expect_dist_ge`: a single stationary mixed adversary `q ∈ Δ(Bool)`
and gap `δ > 0` force `δ ≤ 𝔼[distToSet (Iic 0) (T⁻¹ • sumJointPayoff)]` across all horizons
`T ≥ 1` and every adaptive `rule : FeedbackRule Bool ℝ`. -/
example :
    ∃ (q : Bool → ℝ) (δ : ℝ),
      (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ 0 < δ ∧
      ∀ (T : ℕ), 0 < T →
        ∀ (rule : FeedbackRule Bool ℝ),
          δ ≤ expectJointHistory (rule.toJointStrategy unapproachablePayoff) q T []
            (fun h => distToSet (Set.Iic (0 : ℝ))
              ((T : ℝ)⁻¹ • sumJointPayoff unapproachablePayoff h)) := by
  obtain ⟨q, δ, hq0, hq1, hδ, hadapt⟩ :=
    exists_adaptive_nonapproachable_expect_dist_ge ⟨0, le_rfl⟩ isClosed_Iic.isComplete
      (convex_Iic 0) unapproachablePayoff_not_response
  exact ⟨q, δ, hq0, hq1, hδ, fun T hT rule => hadapt T hT (rule.toJointStrategy _)⟩

/-! ### Calibrated forecasting (`Calibration`) -/

/-- Negative witness: constant deterministic forecaster `0` suffers calibration error `≥ 1 / 2`. -/
example {T : ℕ} (hT : 0 < T) :
    (1 / 2 : ℝ) ≤ detCalError (fun _ => 0) (fun _ => true) T := by
  have h := deterministic_calError_ge_half (fun _ => (0 : ℝ)) hT
  simpa [show (0 : ℝ) < 1 / 2 by norm_num] using h

/-- Grid `K = 2` (`{0, 1 / 2, 1}`) satisfies Blackwell's response condition for
`l1Ball 3 (1 / 4)`. -/
example : SatisfiesResponseCondition (calPayoff 2) (l1Ball 3 (1 / (2 * (2 : ℝ)))) :=
  calPayoff_response (by decide)

/-- Non-vacuous check of `fosterVohraDist` at `K = 2`, dual vector `w = (1, -1, -2)`:
weights sum to `1` and are nonnegative. -/
example :
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, -2]
    ∑ k : Fin 3, fosterVohraDist 2 w k = 1 ∧
      ∀ k : Fin 3, 0 ≤ fosterVohraDist 2 w k :=
  ⟨sum_fosterVohraDist 2 _, fosterVohraDist_nonneg 2 _⟩

/-- Concrete expected calibration error on grid `K = 2` after `T = 100` rounds against any adaptive
adversary: `𝔼[calError] ≤ 1 / 4 + 2 * √(3 / 100)`. -/
example (adv : List (Fin 3) → Bool) :
    expectHistory ((fosterVohraRule 2).toStrategy (calPayoff 2) adv) 100 []
        (empiricalCalError 2 adv) ≤
      1 / (2 * (2 : ℝ)) + 2 * Real.sqrt (3 / 100) := by
  have h := fosterVohra_expected_calError_le (K := 2) (by decide) adv (T := 100) (by decide)
  simpa using h

/-- Concrete `(ε, δ)`-calibration check at `ε = 1 / 4`, `δ = 1 / 10`. -/
example :
    ∃ (K T₀ : ℕ), 0 < K ∧ 0 < T₀ ∧
      ∀ (T : ℕ), T₀ ≤ T → ∀ (adv : List (Fin (K + 1)) → Bool),
        expectHistory ((fosterVohraRule K).toStrategy (calPayoff K) adv) T []
            (empiricalCalError K adv) ≤ 1 / 4 ∧
        expectHistory ((fosterVohraRule K).toStrategy (calPayoff K) adv) T []
            (fun h => if (1 / 4 : ℝ) ≤ empiricalCalError K adv h then (1 : ℝ) else 0) ≤ 1 / 10 :=
  exists_calibrated_forecaster (by norm_num) (by norm_num)

end CslibFrontierTests.BlackwellCalibration

end CslibFrontierTests.Merged.BlackwellCalibration

namespace CslibFrontierTests.Merged.BoostingMargin

namespace CslibFrontierTests.BoostingMargin

open Finset Real
open Cslib.BitString Cslib.MachineLearning Cslib.MachineLearning.Boosting
open Cslib.MachineLearning.PACLearning

/-- The three-point labeled sample `0 ↦ true, 1 ↦ false, 2 ↦ true` on `Fin 3`. -/
def sample : Fin 3 → Fin 3 × Bool := ![(0, true), (1, false), (2, true)]

/-- The constant stump `true`, which errs only on point `1`. -/
def constTrue : Fin 3 → Bool := fun _ => true

/-- The stump `x < 1`, which errs only on point `2`. -/
def below1 : Fin 3 → Bool := fun x => decide (x.val < 1)

/-- The stump `1 < x`, which errs only on point `0`. -/
def above1 : Fin 3 → Bool := fun x => decide (1 < x.val)

/-- The base concept class consisting of the three decision stumps. -/
def stumps : ConceptClass (Fin 3) Bool := {constTrue, below1, above1}

/-- The weighted errors of the three stumps on `sample`. -/
theorem weightedError_constTrue (D : Fin 3 → ℝ) : weightedError sample D constTrue = D 1 := by
  rw [weightedError, sum_filter, Fin.sum_univ_three]
  simp [sample, constTrue]

theorem weightedError_below1 (D : Fin 3 → ℝ) : weightedError sample D below1 = D 2 := by
  rw [weightedError, sum_filter, Fin.sum_univ_three]
  simp [sample, below1]

theorem weightedError_above1 (D : Fin 3 → ℝ) : weightedError sample D above1 = D 0 := by
  rw [weightedError, sum_filter, Fin.sum_univ_three]
  simp [sample, above1]

/-- None of the three stumps is consistent with the sample. -/
theorem no_stump_consistent :
    constTrue (sample 1).1 ≠ (sample 1).2 ∧
    below1 (sample 2).1 ≠ (sample 2).2 ∧
    above1 (sample 0).1 ≠ (sample 0).2 := by
  decide

/-- Weak learner returning a stump erring only on the point of least weight. -/
noncomputable def stumpLearner (D : Fin 3 → ℝ) : Fin 3 → Bool :=
  if D 1 ≤ D 0 ∧ D 1 ≤ D 2 then constTrue else if D 2 ≤ D 0 then below1 else above1

/-- Every hypothesis returned by `stumpLearner` belongs to `stumps`. -/
theorem stumpLearner_mem (D : Fin 3 → ℝ) : stumpLearner D ∈ stumps := by
  unfold stumpLearner stumps
  split_ifs <;> simp

/-- `stumpLearner` is a weak learner with edge `1 / 6`. -/
theorem isWeakLearner_stumpLearner : IsWeakLearner sample stumpLearner (1 / 6) := by
  refine ⟨by decide, fun D _ hD => ?_⟩
  rw [Fin.sum_univ_three] at hD
  unfold stumpLearner
  split_ifs with h1 h2
  · rw [weightedError_constTrue]; linarith [h1.1, h1.2]
  · rw [weightedError_below1]
    have h2' : D 2 ≤ D 1 := by
      by_contra h
      push Not at h
      exact h1 ⟨by linarith, by linarith⟩
    linarith
  · rw [weightedError_above1]
    have h0' : D 0 ≤ D 1 := by
      by_contra h
      push Not at h
      exact h1 ⟨by linarith, by linarith⟩
    linarith

/-- Because `stumps` has cardinality `3 < 2 ^ 2`, every set it shatters has size at most `1`. -/
theorem stumps_shattered_card_le_one :
    ∀ W : Finset (Fin 3), SetShatters stumps ↑W → W.card ≤ 1 := by
  classical
  intro W hW
  by_contra hgt
  have h2 : 2 ≤ W.card := by omega
  let S : Finset (Fin 3 → Bool) := {constTrue, below1, above1}
  have hcard : S.card ≤ 3 :=
    card_insert_le _ _ |>.trans (Nat.succ_le_succ (card_insert_le _ _ |>.trans (by simp)))
  let restrict : (Fin 3 → Bool) → Finset (Fin 3) := fun c => W.filter fun x => c x = true
  have hpow : W.powerset ⊆ S.image restrict := by
    intro T hT
    have hTW : (T : Set (Fin 3)) ⊆ (W : Set (Fin 3)) := Finset.mem_powerset.mp hT
    obtain ⟨c, hc, hce⟩ := hW ↑T hTW
    refine mem_image.mpr ⟨c, ?_, ?_⟩
    · simp only [stumps, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      simpa [S] using hc
    · ext x
      simp only [restrict, mem_filter]
      have hx := Set.ext_iff.mp hce x
      simpa [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_comm] using hx
  have hle : 2 ^ W.card ≤ S.card := by
    calc 2 ^ W.card = W.powerset.card := (card_powerset W).symm
      _ ≤ (S.image restrict).card := card_le_card hpow
      _ ≤ S.card := card_image_le
  have h4 : 4 ≤ 2 ^ W.card := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W.card := Nat.pow_le_pow_right (by norm_num) h2
  omega

/-- A genuine midpoint convex combination of `constTrue` and `below1` lies in
`convexHull ℝ (signClass stumps)` yet is strictly outside `signClass stumps` (it takes value `0`
at `2`, while every function in `signClass stumps` is `±1`-valued). -/
noncomputable def midpointScore : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (fun x => signVal (constTrue x)) +
    (1 / 2 : ℝ) • (fun x => signVal (below1 x))

theorem midpointScore_mem_convexHull : midpointScore ∈ convexHull ℝ (signClass stumps) := by
  refine (convex_convexHull ℝ (signClass stumps))
    (subset_convexHull ℝ _ (mem_signClass.2 ⟨constTrue, by simp [stumps], rfl⟩))
    (subset_convexHull ℝ _ (mem_signClass.2 ⟨below1, by simp [stumps], rfl⟩))
    (by norm_num) (by norm_num) (by norm_num)

theorem midpointScore_not_mem_signClass : midpointScore ∉ signClass stumps := by
  intro h
  obtain ⟨c, -, hc⟩ := mem_signClass.1 h
  have h2 := congrFun hc 2
  have hm : midpointScore 2 = 0 := by
    simp [midpointScore, constTrue, below1, signVal]
  rw [hm] at h2
  have habs := abs_signVal (c 2)
  rw [h2, abs_zero] at habs
  norm_num at habs

theorem midpointScore_bounded (x : Fin 3) : |midpointScore x| ≤ 1 :=
  abs_le_of_mem_convexHull (fun _ hf => abs_le_one_of_mem_signClass hf)
    midpointScore_mem_convexHull x

/-- Empirical Rademacher complexity is invariant under taking `convexHull ℝ (signClass stumps)`. -/
theorem empirical_rademacher_convexHull_stumps :
    empiricalRademacherComplexity (convexHull ℝ (signClass stumps)) (fun i => (sample i).1) =
      empiricalRademacherComplexity (signClass stumps) (fun i => (sample i).1) :=
  empiricalRademacherComplexity_convexHull (fun _ hf => abs_le_one_of_mem_signClass hf) _

/-- Empty-class boundary check for `empiricalRademacherComplexity_convexHull`. -/
theorem empirical_rademacher_convexHull_empty :
    empiricalRademacherComplexity (convexHull ℝ (∅ : Set (Fin 3 → ℝ))) (fun i => (sample i).1) =
      0 := by
  rw [empiricalRademacherComplexity_convexHull (B := 0) (fun _ h => absurd h (Set.notMem_empty _)),
    empiricalRademacherComplexity_empty]

/-- Strict monotonicity check for `marginLoss` in `ρ` at `u = 1/4`. -/
theorem marginLoss_strict_step : marginLoss (1 / 2) (1 / 4) < marginLoss 1 (1 / 4) := by
  rw [marginLoss_of_mem_Icc (by norm_num) ⟨by norm_num, by norm_num⟩,
    marginLoss_of_mem_Icc one_pos ⟨by norm_num, by norm_num⟩]
  norm_num

/-- `normalizedScore` belongs to `convexHull ℝ (signClass stumps)` for every `T > 0`. -/
theorem stump_normalizedScore_mem_convexHull {T : ℕ} (hT : 0 < T) :
    normalizedScore sample stumpLearner T ∈ convexHull ℝ (signClass stumps) :=
  normalizedScore_mem_convexHull hT
    (fun t _ => by rw [rounds_hyp]; exact stumpLearner_mem _)
    (fun t _ => by
      have h := isWeakLearner_stumpLearner.rounds_error_le t
      linarith)

/-- Non-vacuous check of `marginFactor_lt_one` at `γ = 1/6, ρ = 1/6`. -/
theorem stump_marginFactor_lt_one :
    (1 - 2 * (1 / 6 : ℝ)) ^ (1 - (1 / 6 : ℝ)) *
      (1 + 2 * (1 / 6 : ℝ)) ^ (1 + (1 / 6 : ℝ)) < 1 :=
  marginFactor_lt_one (by norm_num) (by norm_num) (by norm_num) (le_refl _)

/-- Elementary check `exp (-(5 / 4)) < 1 / 3` via the degree-2 Taylor lower bound for `exp`. -/
private theorem exp_neg_five_fourths_lt_one_third : exp (-(5 / 4 : ℝ)) < 1 / 3 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 4 by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, zero_add] at hsum
  have hgt : (3 : ℝ) < exp (5 / 4) := by norm_num at hsum; linarith
  rw [exp_neg, one_div]
  exact inv_lt_inv₀ (exp_pos _) (by norm_num) |>.mpr hgt

/-- After `45` rounds of AdaBoost on `sample` with `stumpLearner` (edge `1 / 6`), **every**
training point achieves signed margin strictly greater than `1 / 12` (stronger than zero training
error). -/
theorem stump_all_margins_gt_one_twelfth (i : Fin 3) :
    (1 / 12 : ℝ) < signVal (sample i).2 * normalizedScore sample stumpLearner 45 (sample i).1 := by
  have hbound := marginCount_normalizedScore_le_exp sample (by decide) stumpLearner (T := 45)
    (by norm_num) (γ := 1 / 6) (ρ := 1 / 12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fun t _ => isWeakLearner_stumpLearner.rounds_error_le t
  have hexp : exp (-(2 * (1 / 6 : ℝ) * (1 / 6 - 1 / 12) * (45 : ℕ))) = exp (-(5 / 4 : ℝ)) := by
    push_cast
    congr 1
    norm_num
  rw [hexp] at hbound
  have hlt : ((univ.filter fun j : Fin 3 =>
      signVal (sample j).2 * normalizedScore sample stumpLearner 45 (sample j).1 ≤
        (1 / 12 : ℝ)).card : ℝ) / 3 < 1 / 3 :=
    hbound.trans_lt exp_neg_five_fourths_lt_one_third
  have hcard : (univ.filter fun j : Fin 3 =>
      signVal (sample j).2 * normalizedScore sample stumpLearner 45 (sample j).1 ≤
        (1 / 12 : ℝ)).card = 0 := by
    have hlt' : ((univ.filter fun j : Fin 3 =>
        signVal (sample j).2 * normalizedScore sample stumpLearner 45 (sample j).1 ≤
          (1 / 12 : ℝ)).card : ℝ) < 1 := by linarith
    exact Nat.lt_one_iff.mp (by exact_mod_cast hlt')
  rw [card_eq_zero, filter_eq_empty_iff] at hcard
  exact lt_of_not_ge (hcard (mem_univ i))

/-- Elementary bound `log x < n` whenever `0 < x < 2 ^ n` (using `2 ≤ exp 1`). -/
private theorem log_lt_of_lt_two_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x < (2 : ℝ) ^ n) :
    Real.log x < n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlt : x < Real.exp n :=
    h.trans_le ((pow_le_pow_left₀ zero_le_two h2 n).trans_eq
      (by rw [← Real.exp_natCast_mul, mul_one]))
  exact (Real.log_lt_iff_lt_exp hx).mpr hlt

/-- Non-vacuous instantiation of `adaBoost_uniform_margin_bound_vc` on `stumps` (`d = 1`,
`m = 10000`, `δ = 1 / 10`). -/
theorem stumps_adaBoost_uniform_bound (D : PMF (Fin 3 × Bool)) :
    ((Cslib.Probability.PMF.pi fun _ : Fin 10000 => D).toOuterMeasure
      {S | ∃ (A : (Fin 10000 → ℝ) → Fin 3 → Bool) (T : ℕ), 0 < T ∧
        (∀ t < T, (rounds S A t).hyp ∈ stumps) ∧
        (∀ t < T, (rounds S A t).error S < 1 / 2) ∧
        ∃ ρ ∈ Set.Ioc (0 : ℝ) 1,
          empiricalMarginLoss ρ (normalizedScore S A T) S +
            4 / ρ *
              √(2 * ((1 : ℕ) * Real.log (Real.exp 1 * (10000 : ℕ) / (1 : ℕ))) / (10000 : ℕ)) +
            √(Real.log (Real.logb 2 (2 / ρ)) / (10000 : ℕ)) +
            √(Real.log (2 / (1 / 10 : ℝ)) / (2 * (10000 : ℕ))) <
          (D.toOuterMeasure {p | adaBoost S A T p.1 ≠ p.2}).toReal}).toReal ≤ (1 / 10 : ℝ) :=
  adaBoost_uniform_margin_bound_vc D (m := 10000) (d := 1) (by norm_num)
    stumps_shattered_card_le_one (by norm_num) (by norm_num)

/-- Non-vacuity guard for `stumps_adaBoost_uniform_bound`: at `ρ = 1 ∈ (0, 1]`, the total
complexity penalty is strictly less than `1` (so the bad-event inequality is non-vacuous). -/
theorem stumps_adaBoost_uniform_bound_penalty_lt_one :
    (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      4 / (1 : ℝ) *
          √(2 * ((1 : ℕ) * Real.log (Real.exp 1 * (10000 : ℕ) / (1 : ℕ))) / (10000 : ℕ)) +
        √(Real.log (Real.logb 2 (2 / (1 : ℝ))) / (10000 : ℕ)) +
        √(Real.log (2 / (1 / 10 : ℝ)) / (2 * (10000 : ℕ))) < 1 := by
  refine ⟨⟨zero_lt_one, le_rfl⟩, ?_⟩
  have hlog1 : Real.log (Real.exp 1 * (10000 : ℕ) / (1 : ℕ)) < 15 := by
    rw [Nat.cast_one, div_one, Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    have hlt := log_lt_of_lt_two_pow (x := ((10000 : ℕ) : ℝ)) (n := 14) (by norm_num) (by norm_num)
    norm_num at hlt ⊢
    linarith
  have h1 : √(2 * ((1 : ℕ) * Real.log (Real.exp 1 * (10000 : ℕ) / (1 : ℕ))) / (10000 : ℕ)) <
      1 / 10 :=
    (Real.sqrt_lt' (by norm_num)).2 (by push_cast; linarith)
  have h2 : √(Real.log (Real.logb 2 (2 / (1 : ℝ))) / (10000 : ℕ)) = 0 := by
    rw [div_one, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.log_one, zero_div,
      Real.sqrt_zero]
  have hlog3 : Real.log (2 / (1 / 10 : ℝ)) < 5 := by
    have hlt := log_lt_of_lt_two_pow (x := 2 / (1 / 10 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    norm_num at hlt ⊢
    exact hlt
  have h3 : √(Real.log (2 / (1 / 10 : ℝ)) / (2 * (10000 : ℕ))) < 1 / 10 :=
    (Real.sqrt_lt' (by norm_num)).2 (by push_cast; linarith)
  linarith

/-- Non-vacuous instantiation of the end-to-end `adaBoost_generalization_bound_of_edge` on `stumps`
(`d = 1`, `m = 100000`, `δ = 1 / 10`). -/
theorem stumps_adaBoost_edge_bound (D : PMF (Fin 3 × Bool)) :
    ((Cslib.Probability.PMF.pi fun _ : Fin 100000 => D).toOuterMeasure
      {S | ∃ (A : (Fin 100000 → ℝ) → Fin 3 → Bool) (T : ℕ) (γ ρ : ℝ),
        0 < T ∧ 0 < γ ∧ γ < 1 / 2 ∧ 0 < ρ ∧ ρ ≤ γ ∧
        (∀ t < T, (rounds S A t).hyp ∈ stumps) ∧
        (∀ t < T, (rounds S A t).error S ≤ 1 / 2 - γ) ∧
          exp (-(2 * γ * (γ - ρ) * T)) +
            4 / ρ *
              √(2 * ((1 : ℕ) * Real.log (Real.exp 1 * (100000 : ℕ) / (1 : ℕ))) / (100000 : ℕ)) +
            √(Real.log (Real.logb 2 (2 / ρ)) / (100000 : ℕ)) +
            √(Real.log (2 / (1 / 10 : ℝ)) / (2 * (100000 : ℕ))) <
          (D.toOuterMeasure {p | adaBoost S A T p.1 ≠ p.2}).toReal}).toReal ≤ (1 / 10 : ℝ) :=
  adaBoost_generalization_bound_of_edge D (m := 100000) (d := 1) (by norm_num)
    stumps_shattered_card_le_one (by norm_num) (by norm_num)

/-- Non-vacuity guard for `stumps_adaBoost_edge_bound`: at valid parameters
`T = 100`, `γ = 1 / 4`, `ρ = 1 / 8`, the total complexity penalty is strictly less than `1`. -/
theorem stumps_adaBoost_edge_bound_penalty_lt_one :
    0 < (100 : ℕ) ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / 4 ∧
      exp (-(2 * (1 / 4 : ℝ) * (1 / 4 - 1 / 8) * (100 : ℕ))) +
        4 / (1 / 8 : ℝ) *
          √(2 * ((1 : ℕ) * Real.log (Real.exp 1 * (100000 : ℕ) / (1 : ℕ))) / (100000 : ℕ)) +
        √(Real.log (Real.logb 2 (2 / (1 / 8 : ℝ))) / (100000 : ℕ)) +
        √(Real.log (2 / (1 / 10 : ℝ)) / (2 * (100000 : ℕ))) < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h0 : exp (-(2 * (1 / 4 : ℝ) * (1 / 4 - 1 / 8) * (100 : ℕ))) < 1 / 7 := by
    have hexp : (7 : ℝ) < exp (2 * (1 / 4 : ℝ) * (1 / 4 - 1 / 8) * (100 : ℕ)) := by
      have h := Real.add_one_le_exp (2 * (1 / 4 : ℝ) * (1 / 4 - 1 / 8) * (100 : ℕ))
      push_cast at h ⊢
      linarith
    rw [Real.exp_neg, show (1 / 7 : ℝ) = 7⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp
  have hlog1 : Real.log (Real.exp 1 * (100000 : ℕ) / (1 : ℕ)) < 18 := by
    rw [Nat.cast_one, div_one, Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    have hlt := log_lt_of_lt_two_pow (x := ((100000 : ℕ) : ℝ)) (n := 17) (by norm_num) (by norm_num)
    norm_num at hlt ⊢
    linarith
  have h1 : √(2 * ((1 : ℕ) * Real.log (Real.exp 1 * (100000 : ℕ) / (1 : ℕ))) / (100000 : ℕ)) <
      7 / 320 :=
    (Real.sqrt_lt' (by norm_num)).2 (by push_cast; linarith)
  have hlogb : Real.logb 2 (2 / (1 / 8 : ℝ)) = 4 := by
    rw [show (2 : ℝ) / (1 / 8) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have h2 : √(Real.log (Real.logb 2 (2 / (1 / 8 : ℝ))) / (100000 : ℕ)) < 1 / 100 := by
    rw [hlogb]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by push_cast; linarith)
  have h3 : √(Real.log (2 / (1 / 10 : ℝ)) / (2 * (100000 : ℕ))) < 1 / 50 := by
    have hlog20 : Real.log (2 / (1 / 10 : ℝ)) ≤ 19 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / (1 / 10))]
    exact (Real.sqrt_lt' (by norm_num)).2 (by push_cast; linarith)
  linarith

/-- Early-stopping boundary check: against a consistent weak learner (`ε₀ = 0`), `normalizedScore`
stops at round `0` and attains signed margin `+1` on every sample point. -/
theorem consistent_learner_margin_eq_one (i : Fin 3) :
    signVal (sample i).2 *
      normalizedScore sample (fun _ x => decide (x ≠ 1)) 5 (sample i).1 = 1 := by
  have hzero : (rounds sample (fun _ x => decide (x ≠ 1)) 0).error sample = 0 := by
    have hcons : ∀ j : Fin 3, decide ((sample j).1 ≠ 1) = (sample j).2 := by decide
    rw [Round.error_def, rounds_hyp, weightedError]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact absurd (hcons j) (Finset.mem_filter.mp hj).2
  have hex : ∃ t < 5, (rounds sample (fun _ x => decide (x ≠ 1)) t).error sample = 0 :=
    ⟨0, by norm_num, hzero⟩
  rw [normalizedScore_of_exists_error_zero sample _ hex]
  dsimp only
  have heq := hyp_eq_of_error_eq_zero sample (fun _ x => decide (x ≠ 1)) (Nat.find_spec hex).2 i
  rw [heq, signVal_mul_self]

/-- Interoperability client: uniform-in-`ρ` margin bound for `ℓ₂`-bounded `linearPredictors`. -/
theorem linear_uniform_margin_client (D : PMF (Fin 3 × Bool))
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hφ : ∀ x, ‖φ x‖ ≤ R) :
    ((Cslib.Probability.PMF.pi fun _ : Fin 4 => D).toOuterMeasure
      {S | ∃ h ∈ linearPredictors φ 1, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1,
        empiricalMarginLoss ρ h S +
          4 / ρ * rademacherComplexity (D.map Prod.fst) (linearPredictors φ 1) 4 +
          √(Real.log (Real.logb 2 (2 * 1 / ρ)) / 4) +
          √(Real.log (2 / (1 / 10 : ℝ)) / (2 * 4)) <
        (D.toOuterMeasure {p | signVal p.2 * h p.1 ≤ 0}).toReal}).toReal ≤ (1 / 10 : ℝ) :=
  uniform_rademacherComplexity_margin_bound D (m := 4) (by norm_num)
    (fun _ hh z => abs_le_of_mem_linearPredictors hφ hh z) zero_lt_one (by norm_num)

end CslibFrontierTests.BoostingMargin

end CslibFrontierTests.Merged.BoostingMargin
