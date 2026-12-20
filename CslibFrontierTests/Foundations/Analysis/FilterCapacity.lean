/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.ExtremalLength.FilterCapacity
import CslibFrontier.Foundations.Analysis.ExtremalLength.BaseBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Filter specification and two-slit condenser capacity tests

Consolidated concrete tests for two-slit condenser capacity bounds, the
annulus pole branch, and filter specification degree lower bounds.
-/

set_option linter.privateModule false

/-! ## Tests for the reduction of a filter specification to two-slit capacities -/
namespace Section_FilterCapacity
open Polynomial Complex Cslib.ForMathlib.Polynomial Cslib.ForMathlib.Complex

/-- The squared gain of `1 / (s + 1)` is `1 / (1 + ω ^ 2)`. -/
private theorem gainSq_one_X_add_one (ω : ℝ) : gainSq (C 1) (X + 1) ω = 1 / (1 + ω ^ 2) := by
  simp [gainSq, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `1 / (s + 1)` has no pole on the imaginary axis. -/
private theorem aeval_X_add_one_ne_zero (ω : ℝ) :
    aeval ((ω : ℂ) * I) (X + 1 : ℝ[X]) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The first-order low-pass `1 / (s + 1)` meets the gain specification with passband `[0, 1 / 2]`,
stopband `[3, ∞)`, ratios `5 / 4` and `10`, and reference level `1`. -/
private theorem meetsGainSpec_one_X_add_one :
    MeetsGainSpec (C 1) (X + 1) (1 / 2) 3 (5 / 4) 10 1 where
  pass ω hω := by
    refine ⟨aeval_X_add_one_ne_zero ω, ?_, ?_⟩ <;> rw [gainSq_one_X_add_one]
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hω.1, hω.2]
    · rw [div_le_one (by positivity)]
      nlinarith
  stop ω hω := by
    refine ⟨aeval_X_add_one_ne_zero ω, ?_⟩
    rw [gainSq_one_X_add_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ ω := hω
    nlinarith

/-- The reduction applied to `1 / (s + 1)`: its two-slit rings compare with `d = 1`. -/
example : twoSlitCap ((1 / 2 / 3) ^ 2) ≤ (1 : ℕ) * twoSlitCap ((5 / 4 - 1) / (10 - 1)) :=
  twoSlitCap_le_mul_of_meetsGainSpec meetsGainSpec_one_X_add_one one_pos (by norm_num)
    (by norm_num) (by norm_num) (by compute_degree!)

/-- Direct `twoSlitCap_le_mul_of_eval_div` application on `(2 * X) / 2` over `[0, 1/4]` without a
separate denominator-nonzero hypothesis. -/
example : twoSlitCap (1 / 4 : ℝ) ≤ (1 : ℕ) * twoSlitCap (1 / 2 : ℝ) := by
  refine twoSlitCap_le_mul_of_eval_div (N := C 2 * X) (D := C 2)
    (by compute_degree!) (by compute_degree!) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [eval_mul, eval_X, eval_C]
    exact ⟨by norm_num, by constructor <;> linarith [hx.1, hx.2]⟩
  · intro x hx _
    simp only [eval_mul, eval_X, eval_C]
    linarith
  · intro x _ hD
    simp only [eval_C] at hD
    norm_num at hD

/-- A denominator root on the stopband excludes the specification. -/
example {P : ℝ[X]} {wp L M c : ℝ} : ¬ MeetsGainSpec P (X ^ 2 + 1) wp 1 L M c := by
  intro h
  exact (h.stop 1 (by simp)).1 (by simp)

/-- No real-rational filter of degree at most `2` has squared gain within a factor `101 / 100` of
its reference level on `[0, 4]` and `101` times below it on `[5, ∞)`. -/
example {P Q : ℝ[X]} {c : ℝ} (h : MeetsGainSpec P Q 4 5 (101 / 100) 101 c) (hc : 0 < c) :
    2 < max P.natDegree Q.natDegree := by
  have h' : MeetsGainSpec P Q ((4 : ℚ) : ℝ) ((5 : ℚ) : ℝ) (101 / 100) 101 c := by
    norm_num
    exact h
  exact lt_max_natDegree_of_filterCertOk (e2 := 1 / 100) (a2 := 101)
    (cert := ⟨[4 / 5], [], 1 / 39000, 10 ^ 20, 10, 5, 21 / 2, 3141593 / 1000000⟩)
    (by decide +kernel) h' hc (by norm_num) (by norm_num) (by norm_num)
end Section_FilterCapacity

/-! ## Tests for the base bounds on the capacity of a two-slit ring -/
namespace Section_CondenserCapacity
open Complex Set Real Cslib.ForMathlib.Complex

/-- The two bounds sandwich the capacity of the two-slit ring at `κ = 4 / 5`. -/
example :
    ENNReal.ofReal (17 / 20) ≤
        condenserCap (((↑) : ℝ → ℂ) '' Icc 0 (16 / 25)) (((↑) : ℝ → ℂ) '' Ici 1) ∧
      condenserCap (((↑) : ℝ → ℂ) '' Icc 0 (16 / 25)) (((↑) : ℝ → ℂ) '' Ici 1) ≤
        ENNReal.ofReal (23 / 5) := by
  have hlog2 := Real.log_two_gt_d9
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_gt_three
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  constructor
  · refine le_trans ?_ (ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit (s := 16 / 25)
      (by norm_num) (by norm_num))
    refine ENNReal.ofReal_le_ofReal ?_
    have h : Real.log 4 ≤ Real.log ((1 + 16 / 25) / (1 - 16 / 25)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [hlog4] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · have h := condenserCap_twoSlit_le (t := 1 / 4) (by norm_num) (by norm_num)
    rw [show (4 : ℝ) * (1 / 4) / (1 + 1 / 4) ^ 2 = 16 / 25 by norm_num,
      show (1 : ℝ) / (1 / 4) = 4 by norm_num, hlog4] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The pole branch of the annulus bound at `t = 1 / 4`: the outer-plate point `8 / 5 ≥ 1` is a
pole of `m_t`, where the denominator `(5 / 4) z - 2` vanishes and the numerator is `-3 / 2 ≠ 0`.
So the outer-plate hypothesis of the pull-back lemma holds there through its pole alternative,
and the no-common-zero hypothesis is not vacuous at this point. -/
example :
    (mobiusDen (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) = 0 ∧
      (mobiusNum (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) = -3 / 2 ∧
      (mobiusNum (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) ≠ 0 := by
  have h0 : (mobiusDen (1 / 4)).eval ((8 / 5 : ℝ) : ℂ) = 0 := by norm_num
  exact ⟨h0, by norm_num, eval_mobiusNum_ne_zero (by norm_num) h0⟩
end Section_CondenserCapacity
