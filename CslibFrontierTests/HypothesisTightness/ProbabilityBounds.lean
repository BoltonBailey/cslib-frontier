/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Probability.FDivergence
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Probability.BernsteinUniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hypothesis-Tightness Counterexamples: Probability Bounds

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship probability theorems in:

* `CslibFrontier.Probability.BernsteinUniform`
  (`Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`)
* `CslibFrontier.Probability.FDivergence` (`Cslib.Probability.PMF.stdFDiv_mono_gen`)

strictly breaks the conclusion while keeping every remaining hypothesis intact.

## Mapping from flagship theorems to counterexamples

* `Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`:
  * Drop `hmean : ∀ i, 𝔼 g, f i g ≤ 0`: `bernstein_drop_mean_nonpos` (constant `1` on `Fin 1`).
  * Drop `hupper : ∀ i g, f i g ≤ b`: `bernstein_drop_upper_bound` (zero-mean spike on `Fin 5`
    with `b = 0`, `s2 = 4`, `ε = 4`).
  * Drop `hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i`: `bernstein_drop_var_bound` (Rademacher `±1` on `Bool`
    with `s2 = 0`, `b = 1`, `ε = 1`).
  * Drop `hε : 0 ≤ ε`: `bernstein_drop_eps_nonneg` (`f = 0`, `b = 0`, `s2 = 1`, `ε = -1`).
* `Cslib.Probability.PMF.stdFDiv_mono_gen`:
  * Drop `hf : IsStdFDivGen f`: `stdFDiv_mono_gen_drop_isStdFDivGen_left`
    (`f t = if t = 1 then -1 else 0`, `g = 0`, `c = 1`, disjoint point masses on `Bool`).
  * Drop `hfg : ∀ t, 0 < t → f t ≤ c * g t`: `stdFDiv_mono_gen_drop_pointwise`
    (`f = 2 * chiSquareGen`, `g = chiSquareGen`, `c = 1`, full-support `Bool` distributions
    `(1/4, 3/4)` vs `(1/2, 1/2)`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset Real Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### Bernstein's inequality for uniform tuples (`BernsteinUniform.lean`) -/

/-- Necessity of `hmean : ∀ i, 𝔼 g, f i g ≤ 0` in
`Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`: for constant `f _ _ = 1`,
`b = 1`, `s2 _ = 1`, and `ε = 1` on `Fin 1 → Fin 1`, all other hypotheses hold while
`1 > exp (-3 / 8) * 1`. -/
theorem bernstein_drop_mean_nonpos :
    ∃ (f : Fin 1 → Fin 1 → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ 0 ≤ ε ∧ (∀ i g, f i g ≤ b) ∧
      (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧ ¬ (∀ i, 𝔼 g, f i g ≤ 0) ∧
      ¬ ((#{θ : Fin 1 → Fin 1 | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Fin 1)) := by
  let f : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let s2 : Fin 1 → ℝ := fun _ => 1
  have hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i := fun _ => by
    simp only [f, s2, Finset.expect_const, Finset.univ_nonempty, one_pow, le_refl]
  have hfail : ¬ ((#{θ : Fin 1 → Fin 1 | (1 : ℝ) ≤ ∑ i, f i (θ i)} : ℝ) ≤
      exp (-(1 : ℝ) ^ 2 / (2 * ((∑ i, s2 i) + 1 * 1 / 3))) * Fintype.card (Fin 1 → Fin 1)) := by
    have hcard : #{θ : Fin 1 → Fin 1 | (1 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
      have hfilt : (Finset.univ.filter fun θ : Fin 1 → Fin 1 => (1 : ℝ) ≤ ∑ i, f i (θ i)) =
          Finset.univ := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.sum_univ_one, le_refl]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]
    rw [hcard, Fintype.card_fun, Fintype.card_fin]
    simp only [s2, Fin.sum_univ_one, Nat.cast_one, one_pow, mul_one]
    have hexp : exp (-1 / (2 * (1 + 1 * 1 / 3))) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨f, 1, 1, s2, zero_le_one, fun _ => zero_le_one, zero_le_one, fun _ _ => le_rfl, hvar,
    fun hmean => hfail (card_filter_sum_ge_le_bernstein f zero_le_one
      (fun _ => zero_le_one) zero_le_one hmean (fun _ _ => le_rfl) hvar), hfail⟩

/-- Necessity of `hupper : ∀ i g, f i g ≤ b` in
`Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`: on `Fin 1 → Fin 5`, the
zero-mean skewed variable taking `4` at `0` and `-1` elsewhere has variance `4` (`s2 = 4`, `b = 0`,
`ε = 4`), giving tail count `1 > exp (-2) * 5`. -/
theorem bernstein_drop_upper_bound :
    ∃ (f : Fin 1 → Fin 5 → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ 0 ≤ ε ∧ (∀ i, 𝔼 g, f i g ≤ 0) ∧
      (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧ ¬ (∀ i g, f i g ≤ b) ∧
      ¬ ((#{θ : Fin 1 → Fin 5 | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Fin 5)) := by
  let f : Fin 1 → Fin 5 → ℝ := fun _ g => if g = 0 then 4 else -1
  let s2 : Fin 1 → ℝ := fun _ => 4
  have hmean : ∀ i, 𝔼 g, f i g ≤ 0 := fun _ => by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five, f]
    norm_num
  have hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i := fun _ => by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five, f, s2]
    norm_num
  have hfail : ¬ ((#{θ : Fin 1 → Fin 5 | (4 : ℝ) ≤ ∑ i, f i (θ i)} : ℝ) ≤
      exp (-(4 : ℝ) ^ 2 / (2 * ((∑ i, s2 i) + 0 * 4 / 3))) * Fintype.card (Fin 1 → Fin 5)) := by
    have hcard : #{θ : Fin 1 → Fin 5 | (4 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
      have hfilt : (Finset.univ.filter fun θ : Fin 1 → Fin 5 => (4 : ℝ) ≤ ∑ i, f i (θ i)) =
          {fun _ => 0} := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one, f]
        constructor
        · intro h
          by_cases h0 : θ 0 = 0
          · funext i
            fin_cases i
            exact h0
          · simp only [h0, ↓reduceIte] at h
            linarith
        · rintro rfl
          simp only [↓reduceIte, le_refl]
      rw [hfilt, Finset.card_singleton]
    rw [hcard, Fintype.card_fun]
    simp only [s2, Fin.sum_univ_one, Fintype.card_fin, pow_one, Nat.cast_one, Nat.cast_ofNat]
    have he : (5 / 2 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (5 : ℝ) < exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hlt : exp (-4 ^ 2 / (2 * (4 + 0 * 4 / 3))) * 5 < 1 := by
      rw [show (-4 ^ 2 / (2 * (4 + 0 * 4 / 3)) : ℝ) = -2 by norm_num, Real.exp_neg,
        inv_mul_lt_iff₀ (Real.exp_pos 2), mul_one]
      exact he2
    linarith
  exact ⟨f, 0, 4, s2, le_rfl, fun _ => by norm_num [s2], by norm_num, hmean, hvar,
    fun hu => hfail (card_filter_sum_ge_le_bernstein f le_rfl
      (fun _ => by norm_num [s2]) (by norm_num) hmean hu hvar), hfail⟩

/-- Necessity of `hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i` in
`Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`: for a Rademacher `±1`
coordinate on `Fin 1 → Bool` with `b = 1`, `s2 = 0`, and `ε = 1`, all other hypotheses hold while
`1 > exp (-3 / 2) * 2`. -/
theorem bernstein_drop_var_bound :
    ∃ (f : Fin 1 → Bool → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ 0 ≤ ε ∧ (∀ i, 𝔼 g, f i g ≤ 0) ∧
      (∀ i g, f i g ≤ b) ∧ ¬ (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧
      ¬ ((#{θ : Fin 1 → Bool | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Bool)) := by
  let f : Fin 1 → Bool → ℝ := fun _ g => if g then 1 else -1
  let s2 : Fin 1 → ℝ := fun _ => 0
  have hmean : ∀ i, 𝔼 g, f i g ≤ 0 := fun _ => by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, f]
    norm_num
  have hupper : ∀ i g, f i g ≤ 1 := fun _ g => by cases g <;> norm_num [f]
  have hfail : ¬ ((#{θ : Fin 1 → Bool | (1 : ℝ) ≤ ∑ i, f i (θ i)} : ℝ) ≤
      exp (-(1 : ℝ) ^ 2 / (2 * ((∑ i, s2 i) + 1 * 1 / 3))) * Fintype.card (Fin 1 → Bool)) := by
    have hcard : #{θ : Fin 1 → Bool | (1 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
      have hfilt : (Finset.univ.filter fun θ : Fin 1 → Bool => (1 : ℝ) ≤ ∑ i, f i (θ i)) =
          {fun _ => true} := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one, f]
        constructor
        · intro h
          cases h0 : θ 0
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
            linarith
          · funext i
            fin_cases i
            exact h0
        · rintro rfl
          simp only [↓reduceIte, le_refl]
      rw [hfilt, Finset.card_singleton]
    rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [s2, Fin.sum_univ_one, Nat.cast_one, pow_one, Nat.cast_ofNat]
    have he : (2 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : (4 : ℝ) < exp 3 := by
      rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hlt : exp (-1 ^ 2 / (2 * (0 + 1 * 1 / 3))) * 2 < 1 := by
      rw [show (-1 ^ 2 / (2 * (0 + 1 * 1 / 3)) : ℝ) = -(3 / 2) by norm_num, Real.exp_neg,
        inv_mul_lt_iff₀ (Real.exp_pos (3 / 2)), mul_one]
      have hsq : exp (3 / 2) * exp (3 / 2) = exp 3 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos (3 / 2)]
    linarith
  exact ⟨f, 1, 1, s2, zero_le_one, fun _ => le_rfl, zero_le_one, hmean, hupper,
    fun hv => hfail (card_filter_sum_ge_le_bernstein f zero_le_one
      (fun _ => le_rfl) zero_le_one hmean hupper hv), hfail⟩

/-- Necessity of `hε : 0 ≤ ε` in
`Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`: for `f = 0`, `b = 0`,
`s2 = 1`, and `ε = -1` on `Fin 1 → Fin 1`, all other hypotheses hold while
`1 > exp (-1 / 2) * 1`. -/
theorem bernstein_drop_eps_nonneg :
    ∃ (f : Fin 1 → Fin 1 → ℝ) (b ε : ℝ) (s2 : Fin 1 → ℝ),
      0 ≤ b ∧ (∀ i, 0 ≤ s2 i) ∧ (∀ i, 𝔼 g, f i g ≤ 0) ∧ (∀ i g, f i g ≤ b) ∧
      (∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) ∧ ¬ (0 ≤ ε) ∧
      ¬ ((#{θ : Fin 1 → Fin 1 | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
          exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (Fin 1 → Fin 1)) := by
  let f : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let s2 : Fin 1 → ℝ := fun _ => 1
  have hmean : ∀ i, 𝔼 g, f i g ≤ 0 := fun _ => by
    simp only [f, Finset.expect_const, Finset.univ_nonempty, le_refl]
  have hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i := fun _ => by
    simp only [f, s2, Finset.expect_const, Finset.univ_nonempty, sq, mul_zero, zero_le_one]
  have hfail : ¬ ((#{θ : Fin 1 → Fin 1 | (-1 : ℝ) ≤ ∑ i, f i (θ i)} : ℝ) ≤
      exp (-(-1 : ℝ) ^ 2 / (2 * ((∑ i, s2 i) + 0 * (-1) / 3))) * Fintype.card (Fin 1 → Fin 1)) := by
    have hcard : #{θ : Fin 1 → Fin 1 | (-1 : ℝ) ≤ ∑ i, f i (θ i)} = 1 := by
      have hfilt : (Finset.univ.filter fun θ : Fin 1 → Fin 1 => (-1 : ℝ) ≤ ∑ i, f i (θ i)) =
          Finset.univ := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.sum_univ_one]
        norm_num
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]
    rw [hcard, Fintype.card_fun, Fintype.card_fin]
    simp only [s2, Fin.sum_univ_one, Nat.cast_one, one_pow, mul_one]
    have hexp : exp (-(-1) ^ 2 / (2 * (1 + 0 * -1 / 3))) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨f, 0, -1, s2, le_rfl, fun _ => zero_le_one, hmean, fun _ _ => le_rfl, hvar,
    fun hε => hfail (card_filter_sum_ge_le_bernstein f le_rfl
      (fun _ => zero_le_one) hε hmean (fun _ _ => le_rfl) hvar), hfail⟩

/-! ### Standard Csiszár `f`-divergence monotonicity (`FDivergence.lean`) -/

open Cslib.Probability.PMF

/-- Necessity of `hf : IsStdFDivGen f` in `stdFDiv_mono_gen`: taking
`f t = if t = 1 then -1 else 0`, `g = 0`, and `c = 1`, we have `IsStdFDivGen g`, `0 ≤ c`, and
`∀ t > 0, f t ≤ c * g t`, yet on disjoint point masses `PMF.pure true` and `PMF.pure false` we get
`stdFDiv f p q = ⊤ > 0`. -/
theorem stdFDiv_mono_gen_drop_isStdFDivGen_left :
    ∃ (f g : ℝ → ℝ) (c : ℝ) (p q : _root_.PMF Bool),
      IsStdFDivGen g ∧ 0 ≤ c ∧ (∀ t, 0 < t → f t ≤ c * g t) ∧ ¬ IsStdFDivGen f ∧
      ¬ (stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q) := by
  let f : ℝ → ℝ := fun t => if t = 1 then -1 else 0
  let g : ℝ → ℝ := fun _ => 0
  let p : _root_.PMF Bool := _root_.PMF.pure true
  let q : _root_.PMF Bool := _root_.PMF.pure false
  have hg : IsStdFDivGen g := ⟨convexOn_const 0 (convex_Ioi 0), rfl⟩
  have hf_rec : fDivRecSlope f = ⊤ := by
    rw [fDivRecSlope]
    match hS : (⨆ t : Set.Ioi (1 : ℝ), (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal)) with
    | ⊤ => rfl
    | ⊥ =>
      have hle := le_iSup (fun t : Set.Ioi (1 : ℝ) => (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal))
        ⟨2, one_lt_two⟩
      rw [hS] at hle
      exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
    | (r : ℝ) =>
      let M : ℝ := max r 0 + 1
      have hM_pos : 0 < M := by positivity
      have ht1 : (1 : ℝ) < 1 + 1 / M := by linarith [one_div_pos.mpr hM_pos]
      have hne : (1 + 1 / M : ℝ) ≠ 1 := ht1.ne'
      have hle := le_iSup (fun t : Set.Ioi (1 : ℝ) => (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal))
        ⟨1 + 1 / M, ht1⟩
      rw [hS] at hle
      have hval : (f (1 + 1 / M) - f 1) / ((1 + 1 / M) - 1) = M := by
        simp only [f, hne, ↓reduceIte, add_sub_cancel_left]
        field_simp [hM_pos.ne']
        norm_num
      rw [hval] at hle
      have hrM : M ≤ r := EReal.coe_le_coe_iff.mp hle
      linarith [le_max_left r 0]
  have hg_div : stdFDiv g p q = 0 := by
    rw [stdFDiv_eq_sum]
    have h0 : fDivZeroLim g = 0 :=
      fDivZeroLim_eq_of_tendsto hg.convexOn (EReal.tendsto_coe.mpr tendsto_const_nhds)
    have hr : fDivRecSlope g = 0 :=
      fDivRecSlope_eq_of_tendsto hg.convexOn
        (by simpa only [g, zero_div, EReal.coe_zero] using
          (EReal.tendsto_coe.mpr (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
            Filter.atTop (nhds 0))))
    simp only [Fintype.sum_bool, p, q, _root_.PMF.pure_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, stdFDivTerm_zero_right _ one_ne_zero,
      stdFDivTerm_zero_left _ one_ne_zero, hr, h0, mul_zero, add_zero]
  have hf_div : stdFDiv f p q = ⊤ := by
    rw [stdFDiv_eq_sum, Fintype.sum_bool]
    simp only [p, q, _root_.PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      stdFDivTerm_zero_right _ one_ne_zero, stdFDivTerm_zero_left _ one_ne_zero, hf_rec]
    rw [EReal.coe_ennreal_one, one_mul, one_mul, EReal.top_add_of_ne_bot (fDivZeroLim_ne_bot f)]
  have hle_pt : ∀ t, 0 < t → f t ≤ 1 * g t := fun t _ => by
    by_cases h : t = 1 <;> simp only [f, g, h, ↓reduceIte, mul_zero] <;> norm_num
  have hfail : ¬ (stdFDiv f p q ≤ (1 : EReal) * stdFDiv g p q) := by
    rw [hf_div, hg_div, mul_zero]
    exact not_le.mpr (EReal.coe_lt_top 0)
  exact ⟨f, g, 1, p, q, hg, zero_le_one, hle_pt,
    fun hf => hfail (stdFDiv_mono_gen hf hg zero_le_one hle_pt p q), hfail⟩

/-- Necessity of `hfg : ∀ t, 0 < t → f t ≤ c * g t` in `stdFDiv_mono_gen`: taking
`f = 2 * chiSquareGen`, `g = chiSquareGen`, and `c = 1`, both are standard generators and `0 ≤ c`,
yet on full-support `Bool` distributions `(1/4, 3/4)` vs `(1/2, 1/2)` we get
`stdFDiv f p q = 1/2 > 1/4 = 1 * stdFDiv g p q`. -/
theorem stdFDiv_mono_gen_drop_pointwise :
    ∃ (f g : ℝ → ℝ) (c : ℝ) (p q : _root_.PMF Bool),
      IsStdFDivGen f ∧ IsStdFDivGen g ∧ 0 ≤ c ∧ ¬ (∀ t, 0 < t → f t ≤ c * g t) ∧
      ¬ (stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q) := by
  let f : ℝ → ℝ := fun t => 2 * chiSquareGen t
  let g : ℝ → ℝ := chiSquareGen
  have hg : IsStdFDivGen g :=
    ⟨isFDivGen_chiSquareGen.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0),
      by simp only [g, chiSquareGen, sub_self, sq, mul_zero]⟩
  have hf : IsStdFDivGen f :=
    ⟨hg.convexOn.smul (by norm_num : (0 : ℝ) ≤ 2),
      by simp only [f, chiSquareGen, sub_self, sq, mul_zero]⟩
  have hp_sum : HasSum (fun b : Bool => if b then (1 : ℝ≥0∞) / 4 else 3 / 4) 1 := by
    have h := hasSum_fintype (fun b : Bool => if b then (1 : ℝ≥0∞) / 4 else 3 / 4)
    have h1 : (∑ b : Bool, if b then (1 : ℝ≥0∞) / 4 else 3 / 4) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.add_div]
      rw [show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    rwa [h1] at h
  have hq_sum : HasSum (fun _ : Bool => (1 : ℝ≥0∞) / 2) 1 := by
    have h := hasSum_fintype (fun _ : Bool => (1 : ℝ≥0∞) / 2)
    have h1 : (∑ _ : Bool, (1 : ℝ≥0∞) / 2) = 1 := by
      rw [Fintype.sum_bool, ENNReal.add_halves]
    rwa [h1] at h
  let p : _root_.PMF Bool := ⟨_, hp_sum⟩
  let q : _root_.PMF Bool := ⟨_, hq_sum⟩
  have hp_ne : ∀ b : Bool, p b ≠ 0 := fun b => by
    cases b
    · exact show (3 : ℝ≥0∞) / 4 ≠ 0 by norm_num
    · exact show (1 : ℝ≥0∞) / 4 ≠ 0 by norm_num
  have hq_ne : ∀ b : Bool, q b ≠ 0 := fun _ => show (1 : ℝ≥0∞) / 2 ≠ 0 by norm_num
  have hpt_r : (p true).toReal = 1 / 4 := by
    change ((1 : ℝ≥0∞) / 4).toReal = 1 / 4
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hpf_r : (p false).toReal = 3 / 4 := by
    change ((3 : ℝ≥0∞) / 4).toReal = 3 / 4
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have hq_r : ∀ b : Bool, (q b).toReal = 1 / 2 := fun _ => by
    change ((1 : ℝ≥0∞) / 2).toReal = 1 / 2
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have heval : ∀ h : ℝ → ℝ,
      stdFDiv h p q = (((1 / 2) * h (1 / 2) + (1 / 2) * h (3 / 2) : ℝ) : EReal) := fun h => by
    rw [stdFDiv_eq_sum, Fintype.sum_bool, stdFDivTerm_of_ne_zero h (hp_ne true) (hq_ne true),
      stdFDivTerm_of_ne_zero h (hp_ne false) (hq_ne false),
      ← EReal.coe_ennreal_toReal (q.apply_ne_top true),
      ← EReal.coe_ennreal_toReal (q.apply_ne_top false), hpt_r, hpf_r, hq_r true, hq_r false,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    norm_num
  have hfail : ¬ (stdFDiv f p q ≤ (1 : EReal) * stdFDiv g p q) := by
    rw [heval f, heval g, one_mul, EReal.coe_le_coe_iff]
    simp only [f, g, chiSquareGen]
    norm_num
  exact ⟨f, g, 1, p, q, hf, hg, zero_le_one,
    fun hfg => hfail (stdFDiv_mono_gen hf hg zero_le_one hfg p q), hfail⟩

end CslibFrontierTests.HypothesisTightness
