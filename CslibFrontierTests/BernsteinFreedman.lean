/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Probability.BernsteinPi
public import CslibFrontier.Probability.Freedman
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBennett
import CslibFrontier.MachineLearning.OnlineLearning.HighProbabilityOnlineToBatch
import CslibFrontier.Probability.PMF.Coin

/-!
# Checked tests for Bennett, Bernstein, and Freedman concentration inequalities

Exercises `CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBennett`,
`CslibFrontier.Probability.BennettStep`, `CslibFrontier.Probability.Freedman`,
`CslibFrontier.Foundations.Probability.BernsteinPi`, and
`CslibFrontier.MachineLearning.OnlineLearning.HighProbabilityOnlineToBatch` on concrete instances
and subtle model boundaries:

1. **Scalar Bennett–Bernstein checks**: `sq_div_two_mul_le_klFun_one_add` at `u = 3` and
   one-sided `exp_sub_one_sub_le_mul_sq` at `u = -5 ≤ 2` (`|u| > b`).
2. **Stateful adaptive-variance martingale witness** (`adaptive_freedman_maximal_checked`):
   a 2-step zero-mean martingale whose step-1 conditional variance is `0` on the quiet branch
   (`h 0 = false`) and `36` on the volatile branch (`h 0 = true`), with worst-case step bound
   `b = 6`. Verifies that quiet trajectories carry total probability `1 / 2` with predictable
   variation `seqPredVar = 1`, and that Freedman's maximal bound gives `≤ exp (-9 / 14)` on
   `{∃ k ≤ 2, 3 ≤ X_k ∧ seqPredVar ≤ 1}`.
3. **Infinite outcome type & degenerate boundaries** (`freedman_infinite_and_boundaries_checked`):
   exercises `seqProcess_exists_prefix_ge_and_var_le` on `PMF ℕ` (no `Fintype` or
   `MeasurableSpace`) across `ε = 0`, `b = 0`, and `v = 0`.
4. **Stateful positive-variance Bernstein online-to-batch witnesses**: instantiates
   `measureReal_average_trueRisk_gt_le_bernstein` and `measureReal_trueRisk_average_gt_le_bernstein`
   on a biased Bernoulli distribution over `Bool` with genuinely history-dependent causal iterates
   and positive variance (`s2 > 0`), proving explicit non-emptiness and strictly positive measure
   of the tail bad events alongside the Bernstein upper bounds.
-/

public section

namespace CslibFrontierTests.BernsteinFreedman

open MeasureTheory ProbabilityTheory InformationTheory Cslib.Probability Cslib.Probability.PMF
open Cslib.MachineLearning Cslib.MachineLearning.OnlineLearning
open scoped BigOperators ENNReal unitInterval

/-! ### 1. Scalar Bennett and one-sided exponential checks -/

theorem bennett_scalar_checked :
    (9 / 4 : ℝ) ≤ klFun 4 ∧
      Real.exp (-5 : ℝ) - 1 - (-5) ≤ ((-5 : ℝ) ^ 2 / 2 ^ 2) * (Real.exp 2 - 1 - 2) := by
  refine ⟨?_, Real.exp_sub_one_sub_le_mul_sq (by norm_num) (by norm_num)⟩
  have h := sq_div_two_mul_le_klFun_one_add (u := 3) (by norm_num)
  norm_num at h ⊢
  exact h

/-! ### 2. Stateful adaptive-variance martingale on `seqProcess` -/

/-- Unbiased `Bool` coin transition kernel at every step. -/
noncomputable def fairCoinStep : ∀ t : ℕ, (Fin t → Bool) → PMF Bool :=
  fun _ _ => coin ⟨1 / 2, by norm_num⟩

/-- Zero-mean adaptive martingale:
* `k = 0`: `0`
* `k = 1`: `+1` on `true`, `-1` on `false` (conditional variance `1`)
* `k ≥ 2`: if `h 0 = false` ("quiet regime"), stays at `-1` (increment `0`, conditional variance
  `0`); if `h 0 = true` ("volatile regime"), steps by `±6` (conditional variance `36`). -/
def adaptiveMartingale : ∀ k : ℕ, (Fin k → Bool) → ℝ
  | 0, _ => 0
  | 1, h => if h 0 then 1 else -1
  | k + 2, h =>
    adaptiveMartingale (k + 1) (Fin.init h) +
      if h 0 then (if h (Fin.last (k + 1)) then 6 else -6) else 0

/-- Predictable conditional variance of `adaptiveMartingale` (`1` at step `0`, then `0` on the
quiet `false` branch and `36` on the volatile `true` branch). -/
def adaptivePredVar : ∀ k : ℕ, (Fin k → Bool) → ℝ
  | 0, _ => 1
  | _ + 1, h => if h 0 then 36 else 0

theorem adaptive_freedman_maximal_checked :
    seqPredVar adaptivePredVar 2 ![false, false] = 1 ∧
      (seqProcess fairCoinStep 2 ![false, false]).toReal +
        (seqProcess fairCoinStep 2 ![false, true]).toReal = 1 / 2 ∧
      ((seqProcess fairCoinStep 2).toOuterMeasure
        {h : Fin 2 → Bool | ∃ (k : ℕ) (hk : k ≤ 2),
          3 ≤ adaptiveMartingale k (Fin.take k hk h) ∧
            seqPredVar adaptivePredVar k (Fin.take k hk h) ≤ 1}).toReal ≤
        Real.exp (-9 / 14) := by
  have hpv : seqPredVar adaptivePredVar 2 ![false, false] = 1 := by
    simp [seqPredVar, Fin.sum_univ_two, adaptivePredVar, Fin.take_apply]
  have hmass : (seqProcess fairCoinStep 2 ![false, false]).toReal +
      (seqProcess fairCoinStep 2 ![false, true]).toReal = 1 / 2 := by
    simp only [seqProcess_apply, Fin.prod_univ_two, fairCoinStep, Matrix.cons_val_zero,
      Matrix.cons_val_one, ENNReal.toReal_mul, coin_apply_toReal, Bool.false_eq_true, ↓reduceIte]
    norm_num
  refine ⟨hpv, hmass, ?_⟩
  have hfreedman := seqProcess_bernstein_maximal_ge_le fairCoinStep adaptiveMartingale
    adaptivePredVar (b := 6) (v := 1) (ε := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 2
    (fun k hk h _ => by
      interval_cases k
      · rw [tsum_fintype, Fintype.sum_bool]
        simp only [fairCoinStep, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true,
          adaptiveMartingale, Fin.snoc_zero]
        norm_num
      · rw [tsum_fintype, Fintype.sum_bool]
        have hinit (b : Bool) :
            Fin.init (Fin.snoc (α := fun _ => Bool) h b) = h := by simp
        have h0 (b : Bool) : (Fin.snoc (α := fun _ => Bool) h b) 0 = h 0 := by simp
        have hlast (b : Bool) : (Fin.snoc (α := fun _ => Bool) h b) (Fin.last 1) = b := rfl
        simp only [fairCoinStep, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true,
          adaptiveMartingale, hinit, h0, hlast]
        cases h 0 <;> norm_num)
    (fun k hk h _ x _ => by
      interval_cases k
      · simp only [adaptiveMartingale, Fin.snoc_zero]
        cases x <;> norm_num
      · have hinit : Fin.init (Fin.snoc (α := fun _ => Bool) h x) = h := by simp
        have h0 : (Fin.snoc (α := fun _ => Bool) h x) 0 = h 0 := by simp
        have hlast : (Fin.snoc (α := fun _ => Bool) h x) (Fin.last 1) = x := rfl
        simp only [adaptiveMartingale, hinit, h0, hlast]
        cases h 0 <;> cases x <;> norm_num)
    (fun k hk h _ => by
      interval_cases k
      · rw [tsum_fintype, Fintype.sum_bool]
        simp only [fairCoinStep, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true,
          adaptiveMartingale, adaptivePredVar, Fin.snoc_zero]
        norm_num
      · rw [tsum_fintype, Fintype.sum_bool]
        have hinit (b : Bool) :
            Fin.init (Fin.snoc (α := fun _ => Bool) h b) = h := by simp
        have h0 (b : Bool) : (Fin.snoc (α := fun _ => Bool) h b) 0 = h 0 := by simp
        have hlast (b : Bool) : (Fin.snoc (α := fun _ => Bool) h b) (Fin.last 1) = b := rfl
        simp only [fairCoinStep, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true,
          adaptiveMartingale, adaptivePredVar, hinit, h0, hlast]
        cases h 0 <;> norm_num)
  have h0_eq : adaptiveMartingale 0 Fin.elim0 + 3 = 3 := by simp [adaptiveMartingale]
  have hexp_eq : Real.exp (-(3 : ℝ) ^ 2 / (2 * (1 + 6 * 3 / 3))) = Real.exp (-9 / 14) := by
    congr 1; norm_num
  simpa only [h0_eq, hexp_eq] using hfreedman

/-! ### 3. Infinite outcome type (`ℕ`) and `ε = 0, b = 0, v = 0` boundaries -/

theorem freedman_infinite_and_boundaries_checked :
    let stepNat : ∀ t : ℕ, (Fin t → ℕ) → PMF ℕ := fun _ _ => PMF.pure 0
    let X : ∀ k : ℕ, (Fin k → ℕ) → ℝ := fun _ _ => 0
    let V : ∀ k : ℕ, (Fin k → ℕ) → ℝ := fun _ _ => 0
    ((seqProcess stepNat 3).toOuterMeasure
      {h : Fin 3 → ℕ | ∃ (k : ℕ) (hk : k ≤ 3),
        X 0 Fin.elim0 + 0 ≤ X k (Fin.take k hk h) ∧ seqPredVar V k (Fin.take k hk h) ≤ 1}).toReal ≤
        1 ∧
    ((seqProcess stepNat 3).toOuterMeasure
      {h : Fin 3 → ℕ | ∃ (k : ℕ) (hk : k ≤ 3),
        X 0 Fin.elim0 + 1 ≤ X k (Fin.take k hk h) ∧ seqPredVar V k (Fin.take k hk h) ≤ 1}).toReal ≤
        Real.exp (-1 / 2) ∧
    ((seqProcess stepNat 3).toOuterMeasure
      {h : Fin 3 → ℕ | ∃ (k : ℕ) (hk : k ≤ 3),
        X 0 Fin.elim0 + 3 ≤ X k (Fin.take k hk h) ∧ seqPredVar V k (Fin.take k hk h) ≤ 0}).toReal ≤
        Real.exp (-9 / 4) := by
  intro stepNat X V
  have hd1 (k : ℕ) (_ : k < 3) (h : Fin k → ℕ) (_ : h ∈ (seqProcess stepNat k).support) :
      Summable fun x : ℕ => (stepNat k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) := by
    simp [X]
  have hd2 (k : ℕ) (_ : k < 3) (h : Fin k → ℕ) (_ : h ∈ (seqProcess stepNat k).support) :
      Summable fun x : ℕ =>
        (stepNat k h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 := by
    simp [X]
  refine ⟨?_, ?_, ?_⟩
  · simpa using seqProcess_exists_prefix_ge_and_var_le stepNat X V
      (b := 1) (v := 1) (ε := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 hd1 hd2
      (fun _ _ _ _ => by simp [X]) (fun _ _ _ _ _ _ => by simp [X])
      (fun _ _ _ _ => by simp [X, V])
  · have h := seqProcess_exists_prefix_ge_and_var_le stepNat X V
      (b := 0) (v := 1) (ε := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 hd1 hd2
      (fun _ _ _ _ => by simp [X]) (fun _ _ _ _ _ _ => by simp [X])
      (fun _ _ _ _ => by simp [X, V])
    refine h.trans_eq (congrArg Real.exp ?_)
    norm_num
  · have h := seqProcess_exists_prefix_ge_and_var_le stepNat X V
      (b := 2) (v := 0) (ε := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 hd1 hd2
      (fun _ _ _ _ => by simp [X]) (fun _ _ _ _ _ _ => by simp [X])
      (fun _ _ _ _ => by simp [X, V])
    refine h.trans_eq (congrArg Real.exp ?_)
    norm_num

/-! ### 4. Stateful positive-variance Bernstein online-to-batch witnesses -/

/-- Biased Bernoulli probability measure on `Bool` placing mass `1 / 4` on `true` and `3 / 4` on
`false`. -/
private noncomputable def biasedBoolMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false

private instance : IsProbabilityMeasure biasedBoolMeasure where
  measure_univ := by
    simp only [biasedBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private theorem integral_biasedBoolMeasure (f : Bool → ℝ) :
    ∫ z, f z ∂biasedBoolMeasure = (1 / 4 : ℝ) * f true + (3 / 4 : ℝ) * f false := by
  have hi1 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (3 / 4) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [biasedBoolMeasure, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

private theorem log_one_div_exp_neg_one : Real.log (1 / Real.exp (-1)) = 1 := by
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

private theorem pow_le_pi_biasedBoolMeasure_of_const_true_mem {T : ℕ}
    {E : Set (Fin T → Bool)} (hmem : (fun _ : Fin T => true) ∈ E) :
    (1 / 4 : ℝ) ^ T ≤ (Measure.pi fun _ : Fin T => biasedBoolMeasure).real E := by
  have hsingle : biasedBoolMeasure {true} = ENNReal.ofReal (1 / 4) := by
    simp [biasedBoolMeasure]
  have hpi : (Measure.pi fun _ : Fin T => biasedBoolMeasure).real {fun _ : Fin T => true} =
      (1 / 4 : ℝ) ^ T := by
    rw [Measure.real_def, Measure.pi_singleton]
    simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [← hpi]
  exact measureReal_mono (Set.singleton_subset_iff.mpr hmem)

-- Stateful causal iterate witness for `measureReal_average_trueRisk_gt_le_bernstein` on
-- `biasedBoolMeasure` with `0`-`1` disagreement loss, `s2 = 3 / 16 > 0`, `T = 4`, and
-- `δ = exp (-1)`: history-dependent iterates, distinct true risks (`1 / 4` vs. `3 / 4`),
-- non-empty tail event of measure `≥ 1 / 256`, and Bernstein upper bound `≤ exp (-1)`.
example :
    let ℓ : Bool → Bool → ℝ := fun b z => if b = z then 0 else 1
    let w : Fin 4 → (Fin 4 → Bool) → Bool :=
      fun t S => if 0 < t.val then S ⟨t.val - 1, by omega⟩ else true
    let badEvent : Set (Fin 4 → Bool) :=
      {S | (4 : ℝ)⁻¹ * ∑ t : Fin 4, ℓ (w t S) (S t) +
          Real.sqrt (2 * (3 / 16 : ℝ) * Real.log (1 / Real.exp (-1)) / 4) +
          2 * (1 - 0) * Real.log (1 / Real.exp (-1)) / (3 * 4) <
        (4 : ℝ)⁻¹ * ∑ t : Fin 4, trueRisk ℓ biasedBoolMeasure (w t S)}
    w 1 ![false, true, true, true] ≠ w 1 ![true, true, true, true] ∧
      trueRisk ℓ biasedBoolMeasure false = 1 / 4 ∧
      trueRisk ℓ biasedBoolMeasure true = 3 / 4 ∧
      (fun _ : Fin 4 => true) ∈ badEvent ∧
      (1 / 256 : ℝ) ≤ (Measure.pi fun _ : Fin 4 => biasedBoolMeasure).real badEvent ∧
      (Measure.pi fun _ : Fin 4 => biasedBoolMeasure).real badEvent ≤ Real.exp (-1) := by
  intro ℓ w badEvent
  have hrisk_false : trueRisk ℓ biasedBoolMeasure false = 1 / 4 := by
    rw [trueRisk_def, integral_biasedBoolMeasure]
    norm_num [ℓ]
  have hrisk_true : trueRisk ℓ biasedBoolMeasure true = 3 / 4 := by
    rw [trueRisk_def, integral_biasedBoolMeasure]
    norm_num [ℓ]
  have hmem : (fun _ : Fin 4 => true) ∈ badEvent := by
    have hw_true : ∀ t : Fin 4, w t (fun _ => true) = true := fun t => by
      dsimp only [w]
      split_ifs <;> rfl
    have hsqrt_lt : Real.sqrt (2 * (3 / 16 : ℝ) * 1 / 4) < 1 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    change _ < _
    simp only [hw_true, hrisk_true, log_one_div_exp_neg_one, ℓ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hpos : (1 / 256 : ℝ) ≤ (Measure.pi fun _ : Fin 4 => biasedBoolMeasure).real badEvent :=
    (by norm_num : (1 / 256 : ℝ) = (1 / 4) ^ 4).trans_le
      (pow_le_pi_biasedBoolMeasure_of_const_true_mem hmem)
  have hupper : (Measure.pi fun _ : Fin 4 => biasedBoolMeasure).real badEvent ≤ Real.exp (-1) := by
    simpa only [badEvent, Nat.cast_ofNat] using
      measureReal_average_trueRisk_gt_le_bernstein (D := biasedBoolMeasure) (T := 4) (by norm_num)
        (ℓ := ℓ) (measurable_of_countable _) (w := w) (fun _ => measurable_of_countable _)
        (fun t s hts S z => by
          dsimp only [w]
          split_ifs with ht
          · refine Function.update_of_ne ?_ z S
            intro hEq
            have hval : t.val - 1 = s.val := congrArg Fin.val hEq
            have hle : t.val ≤ s.val := hts
            omega
          · rfl)
        (a := 0) (b := 1)
        (fun _ _ _ => by
          dsimp only [ℓ]
          split_ifs <;> constructor <;> norm_num)
        (s2 := 3 / 16)
        (fun t S => by
          rw [integral_biasedBoolMeasure]
          cases w t S
          · rw [hrisk_false]
            norm_num [ℓ]
          · rw [hrisk_true]
            norm_num [ℓ])
        (δ := Real.exp (-1)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by norm_num))
  exact ⟨by decide, hrisk_false, hrisk_true, hmem, hpos, hupper⟩

-- Stateful convex-loss witness for `measureReal_trueRisk_average_gt_le_bernstein` on
-- `biasedBoolMeasure` with linear loss `ℓ v z = if z then 1 - v else v`, comparator `u = 0`,
-- switch-on-first-`false` causal iterates (uniform worst-case regret `R = 1`), `c = 1`,
-- `s2 = 3 / 4 > 0`, `T = 16`, and `δ = exp (-1)`.
example :
    let ℓ : ℝ → Bool → ℝ := fun v z => if z then 1 - v else v
    let w : Fin 16 → (Fin 16 → Bool) → ℝ :=
      fun t S => if ∀ i : Fin 16, i < t → S i = true then 1 else 0
    let badEvent : Set (Fin 16 → Bool) :=
      {S | trueRisk ℓ biasedBoolMeasure 0 + 1 / 16 +
          Real.sqrt (2 * (3 / 4 : ℝ) * Real.log (1 / Real.exp (-1)) / 16) +
          4 * 1 * Real.log (1 / Real.exp (-1)) / (3 * 16) <
        trueRisk ℓ biasedBoolMeasure ((16 : ℝ)⁻¹ • ∑ t : Fin 16, w t S)}
    w 1 (Function.update (fun _ => true) 0 false) ≠ w 1 (fun _ => true) ∧
      (fun _ : Fin 16 => true) ∈ badEvent ∧
      (1 / 4 : ℝ) ^ 16 ≤ (Measure.pi fun _ : Fin 16 => biasedBoolMeasure).real badEvent ∧
      (Measure.pi fun _ : Fin 16 => biasedBoolMeasure).real badEvent ≤ Real.exp (-1) := by
  intro ℓ w badEvent
  have hmem : (fun _ : Fin 16 => true) ∈ badEvent := by
    have hsqrt_lt : Real.sqrt (2 * (3 / 4 : ℝ) * 1 / 16) < 1 / 3 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    change _ < _
    rw [show (16 : ℝ)⁻¹ • ∑ t : Fin 16, w t (fun _ => true) = 1 by simp [w],
      trueRisk_def, trueRisk_def, integral_biasedBoolMeasure, integral_biasedBoolMeasure,
      log_one_div_exp_neg_one]
    norm_num [ℓ] at hsqrt_lt ⊢
    linarith
  have hregret (S : Fin 16 → Bool) : ∑ t : Fin 16, (ℓ (w t S) (S t) - ℓ 0 (S t)) ≤ 1 := by
    by_cases hall : ∀ t : Fin 16, S t = true
    · simp only [w, ℓ, hall, ↓reduceIte]
      norm_num
    · have hne : (Finset.univ.filter fun t : Fin 16 => S t = false).Nonempty :=
        let ⟨t, ht⟩ := not_forall.mp hall
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr ht⟩⟩
      let t₀ := (Finset.univ.filter fun t : Fin 16 => S t = false).min' hne
      have ht₀ : S t₀ = false := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      refine (Finset.sum_le_sum fun t _ => ?_).trans
        (by simp : (∑ t : Fin 16, if t = t₀ then (1 : ℝ) else 0) ≤ 1)
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · have hSt : S t = true := Bool.eq_true_of_not_eq_false fun h =>
          not_le_of_gt hlt (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        simp only [hSt, ne_of_lt hlt, ℓ, w, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [ht₀, ℓ, w, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
      · have hnot : ¬ ∀ i : Fin 16, i < t → S i = true :=
          fun h => Bool.false_ne_true (ht₀ ▸ h t₀ hgt)
        simp only [w, hnot, ne_of_gt hgt, ↓reduceIte, sub_self, le_rfl]
  refine ⟨by simp [w], hmem, pow_le_pi_biasedBoolMeasure_of_const_true_mem hmem, ?_⟩
  simpa only [badEvent, Nat.cast_ofNat] using
    measureReal_trueRisk_average_gt_le_bernstein (D := biasedBoolMeasure) (T := 16) (by norm_num)
      (K := Set.Icc (0 : ℝ) 1) (ℓ := ℓ)
      (Measurable.ite (measurable_snd (measurableSet_singleton true))
        (measurable_const.sub measurable_fst) measurable_fst)
      (fun z => ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => by
        cases z <;> simp only [ℓ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul] <;> nlinarith⟩)
      (u := 0) (Integrable.of_finite) (c := 1) (s2 := 3 / 4)
      (fun v hv z => by
        cases z <;> simp only [ℓ, Bool.false_eq_true, ↓reduceIte, sub_zero, abs_le] <;>
          constructor <;> linarith [hv.1, hv.2])
      (w := w)
      (fun t S => by
        dsimp only [w]
        split_ifs <;> norm_num)
      (fun _ => measurable_of_countable _)
      (fun t s hts S z => by
        refine if_congr (forall_congr' fun i => imp_congr_right fun hi => ?_) rfl rfl
        rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hi hts))])
      (fun t S => by
        simp only [integral_biasedBoolMeasure, w]
        split_ifs <;> norm_num [ℓ])
      (R := 1) hregret (δ := Real.exp (-1)) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by norm_num))

end CslibFrontierTests.BernsteinFreedman
