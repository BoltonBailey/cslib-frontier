/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.ImportanceWeighted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBennett
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reward-based `γ`-mixed `Exp3` for adversarial multi-armed bandits

This module formalizes the reward-based `γ`-mixed **Exp3** algorithm of Auer, Cesa-Bianchi, Freund,
and Schapire ([AuerCesaBianchiFreundSchapire2002, §3, Theorem 3.1 and Corollary 3.2], locators not
re-verified against primary PDF) as a genuine partial-information `RandomizedPolicy` taking only
`List (BanditStep ι)` as input.

For an exploration parameter `γ ∈ (0, 1]`, `exp3GammaPolicy γ` plays the mixed distribution
`(1 - γ) * w_i / W + γ / K` and updates weights multiplicatively by
`w_i ↦ w_i * exp ((γ / K) * ĝ_i)` where `ĝ_i` is the importance-weighted reward estimator
(`importanceWeightedEst`). Pathwise telescoping of `log W_t` using `exp x ≤ 1 + x + (e - 2) x²`
(`Real.exp_sub_one_sub_le_mul_sq` at `b = 1`) yields expected weak regret at most
`(e - 1) γ G_max + K ln K / γ` (`exp3Gamma_rewardRegret_le`), and tuning
`γ = min 1 √(K ln K / ((e - 1) T))` (`exp3GammaRate`) gives `2 √((e - 1) T K ln K)`
(`exp3Gamma_rewardRegret_le_sqrt`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaWeight`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaProb`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaPolicy`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaRate`: reward-based `γ`-mixed `Exp3` and
  its tuned exploration parameter `min 1 √(K ln K / ((e - 1) T))`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Gamma_rewardRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Gamma_rewardRegret_le_sqrt`: finite-time
  `(e - 1) γ G_max + K ln K / γ` and `2 √((e - 1) T K ln K)` expected regret bounds of reward-based
  `Exp3` ([AuerCesaBianchiFreundSchapire2002, Theorem 3.1 and Corollary 3.2], locators not
  re-verified against primary PDF).

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset Real
open scoped BigOperators

section RewardEXP3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mixing distribution `(1 - γ) * (w_i / ∑_k w_k) + γ / K` of reward-based `Exp3`, clamped to
`[0, 1]` outside `γ ∈ [0, 1]` so `exp3GammaPolicy` is total without precondition proofs. -/
private noncomputable def exp3GammaMix (γ : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  let γ' := max 0 (min 1 γ)
  (1 - γ') * (w i / ∑ k, w k) + γ' / Fintype.card ι

/-- One-round multiplicative weight update `w_i * exp ((γ / K) * ĝ_i)` of reward-based `Exp3`
([AuerCesaBianchiFreundSchapire2002, §3], locator not re-verified against primary PDF). -/
private noncomputable def exp3GammaStep (γ : ℝ) (w : ι → ℝ) (step : BanditStep ι) (i : ι) : ℝ :=
  let γ' := max 0 (min 1 γ)
  w i * exp ((γ' / Fintype.card ι) * importanceWeightedEst (exp3GammaMix γ w) step i)

/-- Cumulative weights of reward-based `Exp3` after observing `hist`. -/
noncomputable def exp3GammaWeight (γ : ℝ) (hist : List (BanditStep ι)) : ι → ℝ :=
  hist.foldl (exp3GammaStep γ) (fun _ => 1)

/-- Arm-selection probability distribution of reward-based `Exp3` after observing `hist`. -/
noncomputable def exp3GammaProb (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  exp3GammaMix γ (exp3GammaWeight γ hist) i

@[simp]
theorem exp3GammaWeight_nil (γ : ℝ) (i : ι) :
    exp3GammaWeight γ ([] : List (BanditStep ι)) i = 1 := by
  simp [exp3GammaWeight]

/-- One-step multiplicative recursion for `exp3GammaWeight` when `γ ∈ [0, 1]`. -/
theorem exp3GammaWeight_append_singleton {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hist : List (BanditStep ι)) (step : BanditStep ι) (i : ι) :
    exp3GammaWeight γ (hist ++ [step]) i =
      exp3GammaWeight γ hist i *
        exp ((γ / Fintype.card ι) * importanceWeightedEst (exp3GammaProb γ hist) step i) := by
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1, max_eq_right hγ0]
  simp [exp3GammaWeight, exp3GammaStep, exp3GammaProb, hclamp]

theorem exp3GammaWeight_pos (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 < exp3GammaWeight γ hist i := by
  induction hist using List.reverseRecOn with
  | nil => simp
  | append_singleton hist step ih =>
    simp only [exp3GammaWeight, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact mul_pos ih (exp_pos _)

private theorem sum_exp3GammaWeight_pos [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) :
    0 < ∑ k, exp3GammaWeight γ hist k :=
  sum_pos (fun k _ => exp3GammaWeight_pos γ hist k) univ_nonempty

private theorem exp3GammaWeight_div_nonneg [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι))
    (i : ι) : 0 ≤ exp3GammaWeight γ hist i / ∑ k, exp3GammaWeight γ hist k :=
  div_nonneg (exp3GammaWeight_pos γ hist i).le (sum_exp3GammaWeight_pos γ hist).le

theorem exp3GammaProb_nonneg [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 ≤ exp3GammaProb γ hist i := by
  unfold exp3GammaProb exp3GammaMix
  set γ' := max 0 (min 1 γ)
  have hγ0 : 0 ≤ γ' := le_max_left _ _
  have hγ1 : γ' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) (exp3GammaWeight_div_nonneg γ hist i))
    (div_nonneg hγ0 (Nat.cast_nonneg _))

theorem exp3GammaProb_pos_of_pos [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ)
    (hist : List (BanditStep ι)) (i : ι) :
    0 < exp3GammaProb γ hist i := by
  unfold exp3GammaProb exp3GammaMix
  set γ' := max 0 (min 1 γ)
  have hγ' : 0 < γ' := lt_max_of_lt_right (lt_min zero_lt_one hγ0)
  have hγ1 : γ' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hγ1) (exp3GammaWeight_div_nonneg γ hist i)) (div_pos hγ' hK)

theorem exp3GammaProb_ge_div_card [Nonempty ι] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hist : List (BanditStep ι)) (i : ι) :
    γ / Fintype.card ι ≤ exp3GammaProb γ hist i := by
  unfold exp3GammaProb exp3GammaMix
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1, max_eq_right hγ0]
  rw [hclamp]
  linarith [mul_nonneg (sub_nonneg.mpr hγ1) (exp3GammaWeight_div_nonneg γ hist i)]

@[simp]
theorem exp3GammaProb_nil [Nonempty ι] (γ : ℝ) (i : ι) :
    exp3GammaProb γ ([] : List (BanditStep ι)) i = 1 / Fintype.card ι := by
  unfold exp3GammaProb exp3GammaMix
  have hK : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [exp3GammaWeight_nil, sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp
  ring

theorem sum_exp3GammaProb [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) :
    ∑ i, exp3GammaProb γ hist i = 1 := by
  unfold exp3GammaProb exp3GammaMix
  have hK : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW : (∑ k, exp3GammaWeight γ hist k) ≠ 0 := (sum_exp3GammaWeight_pos γ hist).ne'
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, div_self hW, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- Reward-based `γ`-mixed `Exp3` as a partial-information `RandomizedPolicy`
([AuerCesaBianchiFreundSchapire2002, §3], locator not re-verified against primary PDF). -/
noncomputable def exp3GammaPolicy [Nonempty ι] (γ : ℝ) : RandomizedPolicy ι where
  play hist := Cslib.Probability.PMF.ofRealWeights
    ⟨exp3GammaProb_nonneg γ hist, sum_exp3GammaProb γ hist⟩

@[simp]
theorem toReal_exp3GammaPolicy_play [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    ((exp3GammaPolicy γ).play hist i).toReal = exp3GammaProb γ hist i :=
  Cslib.Probability.PMF.ofRealWeights_toReal _ i

private theorem expected_sum_gammaEst_eq [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ)
    (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    (∑ traj : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T traj).toReal *
      ∑ t : Fin T, importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) =
      ∑ t ∈ range T, g t i :=
  expected_sum_importanceWeightedEst_eq (exp3GammaPolicy γ) (exp3GammaProb γ)
    (toReal_exp3GammaPolicy_play γ) (fun hist a => (exp3GammaProb_pos_of_pos hγ0 hist a).ne') g T i

private theorem expected_sum_sq_div_gammaProb_eq [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ)
    (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ traj : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T traj).toReal *
      ∑ t : Fin T,
        g t (traj t) ^ 2 / exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t)) =
      ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 :=
  expected_sum_sq_div_probFn_eq (exp3GammaPolicy γ) (exp3GammaProb γ)
    (toReal_exp3GammaPolicy_play γ) (fun hist a => (exp3GammaProb_pos_of_pos hγ0 hist a).ne') g T

/-- Exact log-weight identity for `exp3GammaWeight` along any trajectory prefix when `γ ∈ [0, 1]`:
`log w_s(i) = (γ / K) * ∑_{r < s} ĝ_r(i)`. -/
private theorem log_exp3GammaWeight_prefix {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (g : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (s : ℕ) (hs : s ≤ T) (i : ι) :
    log (exp3GammaWeight γ (prefixHistory g traj s hs) i) =
      (γ / Fintype.card ι) * ∑ r : Fin s,
        importanceWeightedEst
          (exp3GammaProb γ (prefixHistory g traj r.val (r.isLt.le.trans hs)))
          ⟨traj ⟨r.val, r.isLt.trans_le hs⟩, g r.val (traj ⟨r.val, r.isLt.trans_le hs⟩)⟩ i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prefixHistory_succ g traj hs, exp3GammaWeight_append_singleton hγ0 hγ1,
      log_mul (exp3GammaWeight_pos γ _ i).ne' (exp_pos _).ne', log_exp,
      ih (Nat.le_of_succ_le hs), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- One-step log-potential increment bound for reward-based `Exp3` when `γ ∈ (0, 1)` and
`step.value ∈ [0, 1]`. -/
private theorem exp3Gamma_log_sum_weight_step_le [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hist : List (BanditStep ι)) {step : BanditStep ι} (hv : step.value ∈ Set.Icc (0 : ℝ) 1) :
    log (∑ j, exp3GammaWeight γ (hist ++ [step]) j) - log (∑ j, exp3GammaWeight γ hist j) ≤
      ((γ / Fintype.card ι) / (1 - γ)) * step.value +
        ((exp 1 - 2) * (γ / Fintype.card ι) ^ 2 / (1 - γ)) *
          (step.value ^ 2 / exp3GammaProb γ hist step.arm) := by
  set K : ℝ := (Fintype.card ι : ℝ)
  set W := ∑ k, exp3GammaWeight γ hist k
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hW : 0 < W := sum_exp3GammaWeight_pos γ hist
  have hW1 : 0 < ∑ j, exp3GammaWeight γ (hist ++ [step]) j := sum_exp3GammaWeight_pos γ _
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1.le, max_eq_right hγ0.le]
  have hp_ne : exp3GammaProb γ hist step.arm ≠ 0 := (exp3GammaProb_pos_of_pos hγ0 hist _).ne'
  have hterm (j : ι) :
      exp3GammaWeight γ (hist ++ [step]) j / W ≤
        exp3GammaWeight γ hist j / W +
          (exp3GammaProb γ hist j / (1 - γ)) *
            ((γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j +
              (exp 1 - 2) *
                ((γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j) ^ 2) := by
    rw [exp3GammaWeight_append_singleton hγ0.le hγ1.le, mul_div_right_comm]
    set x := (γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j
    have hx0 : 0 ≤ x := mul_nonneg (div_nonneg hγ0.le hK.le)
      (importanceWeightedEst_nonneg (exp3GammaProb_nonneg γ hist _) hv.1 j)
    have hx1 : x ≤ 1 := by
      dsimp only [x]
      rw [importanceWeightedEst_apply]
      split_ifs
      · have hp_ge := exp3GammaProb_ge_div_card hγ0.le hγ1.le hist step.arm
        exact (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hv.2 (div_pos hγ0 hK) hp_ge)
          (div_nonneg hγ0.le hK.le)).trans_eq (by field_simp)
      · simp
    have hw_le_p : exp3GammaWeight γ hist j / W ≤ exp3GammaProb γ hist j / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      unfold exp3GammaProb exp3GammaMix
      rw [hclamp, mul_comm (exp3GammaWeight γ hist j / W) (1 - γ)]
      linarith [div_nonneg hγ0.le hK.le]
    have hquad : 0 ≤ x + (exp 1 - 2) * x ^ 2 :=
      add_nonneg hx0 (mul_nonneg (by linarith [add_one_le_exp (1 : ℝ)]) (sq_nonneg x))
    nlinarith [Real.exp_sub_one_sub_le_mul_sq zero_lt_one hx1,
      mul_le_mul_of_nonneg_right hw_le_p hquad,
      div_nonneg (exp3GammaWeight_pos γ hist j).le hW.le]
  have hratio : (∑ j, exp3GammaWeight γ (hist ++ [step]) j) / W ≤
      1 + ((γ / K) / (1 - γ)) * step.value +
        ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
          (step.value ^ 2 / exp3GammaProb γ hist step.arm) := by
    rw [sum_div]
    refine (sum_le_sum fun j _ => hterm j).trans_eq ?_
    rw [sum_add_distrib, ← sum_div, div_self hW.ne',
      ← sum_mul_sq_importanceWeightedEst (p := exp3GammaProb γ hist) (step := step) hp_ne,
      ← sum_mul_importanceWeightedEst (p := exp3GammaProb γ hist) (step := step) hp_ne]
    sum_ring
  rw [← log_div hW1.ne' hW.ne']
  linarith [log_le_sub_one_of_pos (div_pos hW1 hW)]

/-- Pathwise log-potential inequality for `exp3GammaWeight` when `0 < γ < 1` and `g ∈ [0, 1]`. -/
private theorem exp3Gamma_pathwise_bound [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {g : ℕ → ι → ℝ} {T : ℕ} (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1)
    (traj : Fin T → ι) (i : ι) :
    (1 - γ) * (∑ t : Fin T,
      importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) -
      (1 - γ) * Fintype.card ι * log (Fintype.card ι) / γ ≤
      (∑ t : Fin T, g t (traj t)) +
        (exp 1 - 2) * (γ / Fintype.card ι) *
          ∑ t : Fin T,
            g t (traj t) ^ 2 / exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t) := by
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let pot (s : ℕ) : ℝ :=
    if hs : s ≤ T then log (∑ j, exp3GammaWeight γ (prefixHistory g traj s hs) j) else 0
  have htel : log (∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j) - log K =
      ∑ t : Fin T, (log (∑ j, exp3GammaWeight γ (prefixHistory g traj (t.val + 1) t.isLt) j) -
        log (∑ j, exp3GammaWeight γ (prefixHistory g traj t.val t.isLt.le) j)) := by
    rw [show log (∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j) = pot T by simp [pot],
      show log K = pot 0 by simp [pot, K], ← sum_range_sub pot T, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => by simp [pot, t.isLt, t.isLt.le]
  have hlow : (γ / K) * (∑ t : Fin T,
      importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) ≤
      log (∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j) := by
    rw [← log_exp3GammaWeight_prefix hγ0.le hγ1.le g traj T le_rfl i]
    exact log_le_log (exp3GammaWeight_pos γ _ i)
      (single_le_sum (fun j _ => (exp3GammaWeight_pos γ _ j).le) (mem_univ i))
  have hcomb : (γ / K) * (∑ t : Fin T,
      importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) - log K ≤
      ((γ / K) / (1 - γ)) * (∑ t : Fin T, g t (traj t)) +
        ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
          ∑ t : Fin T,
            g t (traj t) ^ 2 / exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t) :=
    calc _ ≤ log (∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j) - log K :=
          sub_le_sub_right hlow _
      _ = _ := htel
      _ ≤ ∑ t : Fin T, (((γ / K) / (1 - γ)) * g t (traj t) +
            ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
              (g t (traj t) ^ 2 /
                exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t))) :=
          sum_le_sum fun t _ => by
            rw [prefixHistory_succ g traj t.isLt]
            exact exp3Gamma_log_sum_weight_step_le hγ0 hγ1 _ (hg t t.isLt (traj t))
      _ = _ := by simp only [sum_add_distrib, ← mul_sum]
  convert mul_le_mul_of_nonneg_left hcomb (div_pos (mul_pos hK h1γ) hγ0).le using 1 <;> field_simp

/-- **Expected weak regret of `Exp3`** ([AuerCesaBianchiFreundSchapire2002, Theorem 3.1], locator
not re-verified against primary PDF): for `γ ∈ (0, 1]` and `[0, 1]` rewards `g`,
`G_max - 𝔼[G_Exp3] ≤ (e - 1) γ G_max + K ln K / γ`. -/
theorem exp3Gamma_rewardRegret_le [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {g : ℕ → ι → ℝ} (T : ℕ) (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) :
    obliviousRewardRegret (exp3GammaPolicy γ) g T ≤
      (exp 1 - 1) * γ * bestCumReward g T +
        Fintype.card ι * log (Fintype.card ι) / γ := by
  set K : ℝ := (Fintype.card ι : ℝ) with hKdef
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hGmax_nonneg : 0 ≤ bestCumReward g T := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (sum_nonneg fun t ht => (hg t (mem_range.mp ht) i₀).1).trans (le_bestCumReward g T i₀)
  have hlogK : 0 ≤ log K :=
    log_nonneg (by rw [hKdef]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  rcases eq_or_lt_of_le hγ1 with rfl | hγlt
  · rw [obliviousRewardRegret_def]
    have hexp_ge : (5 : ℝ) / 2 ≤ exp 1 := by linarith [quadratic_le_exp_of_nonneg zero_le_one]
    have hE0 := expectedTotal_nonneg (exp3GammaPolicy 1) fun t ht a => (hg t ht a).1
    have hKL0 : 0 ≤ K * log K / 1 := by positivity
    nlinarith
  · obtain ⟨iStar, _, hiStar⟩ :=
      exists_mem_eq_sup' univ_nonempty (fun i : ι => ∑ t ∈ range T, g t i)
    rw [← bestCumReward_def] at hiStar
    rw [obliviousRewardRegret_def]
    have havg : (1 - γ) * bestCumReward g T - (1 - γ) * K * log K / γ ≤
        expectedTotal (exp3GammaPolicy γ) g T +
          (exp 1 - 2) * (γ / K) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 := by
      rw [expectedTotal_def, hiStar]
      have hsum := sum_le_sum fun traj (_ : traj ∈ (univ : Finset (Fin T → ι))) =>
        mul_le_mul_of_nonneg_left (exp3Gamma_pathwise_bound hγ0 hγlt hg traj iStar)
          (@ENNReal.toReal_nonneg (trajectoryPMF (exp3GammaPolicy γ) g T traj))
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul] at hsum
      have hest : (∑ x : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T x).toReal *
          ((1 - γ) * ∑ t : Fin T,
            importanceWeightedEst (exp3GammaProb γ (prefixHistory g x t.val t.isLt.le))
              ⟨x t, g t (x t)⟩ iStar)) = (1 - γ) * ∑ t ∈ range T, g t iStar := by
        rw [← expected_sum_gammaEst_eq hγ0 g T iStar, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      have hvar : (∑ x : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T x).toReal *
          ((exp 1 - 2) * (γ / K) * ∑ t : Fin T,
            g t (x t) ^ 2 / exp3GammaProb γ (prefixHistory g x t.val t.isLt.le) (x t))) =
          (exp 1 - 2) * (γ / K) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 := by
        rw [← expected_sum_sq_div_gammaProb_eq hγ0 g T, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rwa [hest, hvar] at hsum
    have hsq_le_Gmax : ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 ≤ K * bestCumReward g T := by
      calc ∑ t ∈ range T, ∑ a : ι, g t a ^ 2
          ≤ ∑ t ∈ range T, ∑ a : ι, g t a := sum_le_sum fun t ht => sum_le_sum fun a _ => by
            have h01 := hg t (mem_range.mp ht) a; nlinarith [h01.1, h01.2]
        _ = ∑ a : ι, ∑ t ∈ range T, g t a := sum_comm
        _ ≤ ∑ _a : ι, bestCumReward g T := sum_le_sum fun a _ => le_bestCumReward g T a
        _ = K * bestCumReward g T := by simp [K]
    have he2 : 0 ≤ exp 1 - 2 := by linarith [add_one_le_exp (1 : ℝ)]
    have hvar_bound : (exp 1 - 2) * (γ / K) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 ≤
        (exp 1 - 2) * γ * bestCumReward g T :=
      (mul_le_mul_of_nonneg_left hsq_le_Gmax (by positivity)).trans_eq (by field_simp)
    have hKL_le : (1 - γ) * K * log K / γ ≤ K * log K / γ :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg hγ0.le hK.le) hlogK]) hγ0.le
    nlinarith

/-- Horizon-tuned exploration parameter `min 1 √(K ln K / ((e - 1) T))` of
[AuerCesaBianchiFreundSchapire2002, Corollary 3.2] (`1` in the trivial cases `K ≤ 1` or `T = 0`). -/
noncomputable def exp3GammaRate (K T : ℕ) : ℝ :=
  if K ≤ 1 ∨ T = 0 then 1 else min 1 √(K * log K / ((exp 1 - 1) * T))

theorem exp3GammaRate_of_two_le {K T : ℕ} (hK : 2 ≤ K) (hT : 0 < T) :
    exp3GammaRate K T = min 1 √(K * log K / ((exp 1 - 1) * T)) := by
  have hnot : ¬ (K ≤ 1 ∨ T = 0) := by omega
  simp [exp3GammaRate, hnot]

/-- **Tuned expected weak regret of `Exp3`** ([AuerCesaBianchiFreundSchapire2002, Corollary 3.2],
locator not re-verified against primary PDF): for `[0, 1]` rewards `g` and any horizon `T : ℕ`,
`Exp3` with `γ = exp3GammaRate K T` satisfies
`obliviousRewardRegret ≤ 2 √((e - 1) T K ln K)`. -/
theorem exp3Gamma_rewardRegret_le_sqrt [Nonempty ι] {g : ℕ → ι → ℝ} (T : ℕ)
    (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) :
    obliviousRewardRegret (exp3GammaPolicy (exp3GammaRate (Fintype.card ι) T)) g T ≤
      2 * √((exp 1 - 1) * T * Fintype.card ι * log (Fintype.card ι)) := by
  set K := Fintype.card ι with hKdef
  have he1 : 1 < exp 1 - 1 := by linarith [quadratic_le_exp_of_nonneg zero_le_one]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [obliviousRewardRegret_zero]
  by_cases hK : K ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hK
    refine le_trans ?_ (mul_nonneg zero_le_two (sqrt_nonneg _))
    rw [obliviousRewardRegret_def, bestCumReward_def, sub_nonpos, Finset.sup'_le_iff]
    exact fun i _ => (expectedTotal_eq_sum_of_subsingleton _ g T i).ge
  · have hK2 : 2 ≤ K := by omega
    have hKL : 0 < (K : ℝ) * log K := mul_pos (by positivity) (log_pos (by exact_mod_cast hK2))
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hGmax_le_T : bestCumReward g T ≤ T := by
      rw [bestCumReward_def, Finset.sup'_le_iff]
      exact fun i _ => (sum_le_sum fun t ht => (hg t (mem_range.mp ht) i).2).trans_eq (by simp)
    rw [exp3GammaRate_of_two_le hK2 hT]
    set γ₀ := √((K : ℝ) * log K / ((exp 1 - 1) * T))
    have hγ₀_pos : 0 < γ₀ := sqrt_pos.mpr (div_pos hKL (by positivity))
    by_cases hle1 : γ₀ ≤ 1
    · rw [min_eq_right hle1]
      refine (exp3Gamma_rewardRegret_le hγ₀_pos hle1 T hg).trans ?_
      rw [← hKdef]
      have hGterm : (exp 1 - 1) * γ₀ * bestCumReward g T ≤ (exp 1 - 1) * T * γ₀ := by
        nlinarith [hGmax_le_T, mul_pos (by linarith : 0 < exp 1 - 1) hγ₀_pos]
      have hbal := Real.sqrt_div_mul_add_div_sqrt_div hKL
        (by positivity : (0 : ℝ) < (exp 1 - 1) * T)
      rw [show (exp 1 - 1) * T * (K * log K) = (exp 1 - 1) * T * K * log K by ring] at hbal
      linarith
    · push Not at hle1
      rw [min_eq_left hle1.le]
      have hsq : 1 < (K : ℝ) * log K / ((exp 1 - 1) * T) := by
        have h1 : 1 < γ₀ ^ 2 := by nlinarith
        rwa [sq_sqrt (div_nonneg hKL.le (by positivity))] at h1
      have heT_lt : (exp 1 - 1) * T < K * log K := by
        simpa using (lt_div_iff₀ (show (0 : ℝ) < (exp 1 - 1) * T by positivity)).mp hsq
      have hreg_le_T : obliviousRewardRegret (exp3GammaPolicy 1) g T ≤ T := by
        linarith [obliviousRewardRegret_def (exp3GammaPolicy 1) g T,
          expectedTotal_nonneg (exp3GammaPolicy 1) fun t ht a => (hg t ht a).1]
      refine hreg_le_T.trans (le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h1 : (T : ℝ) ^ 2 ≤ ((exp 1 - 1) * T) ^ 2 :=
        pow_le_pow_left₀ hTr.le (le_mul_of_one_le_left hTr.le he1.le) 2
      have h2 : ((exp 1 - 1) * T) ^ 2 ≤ (exp 1 - 1) * T * K * log K := by
        nlinarith [mul_pos (by linarith : 0 < exp 1 - 1) hTr]
      nlinarith [show (0 : ℝ) ≤ (exp 1 - 1) * T * K * log K by positivity]

end RewardEXP3

end Cslib.MachineLearning.OnlineLearning.Bandits
