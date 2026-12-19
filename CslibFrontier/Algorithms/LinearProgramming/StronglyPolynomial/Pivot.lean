/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Calibration
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Elimination
public import CslibFrontier.Init
public import Mathlib.Data.List.FinRange
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Rational Pivot Calibration and Adaptive Minor-Query Trees

This module formalizes the executable rational pivot-frame construction of
[OpenAI2026StronglyPolynomialLP] (Section 2–3):

1. **Dyadic exponential rounding** (`expTruncation`, `fractionalPowerApprox`, `reducedPowerApprox`,
   `roundedPowerNumerator`, `roundedPower`): computable `ℚ`-valued approximation to `2^θ` (`θ ≤ 0`)
   with error at most `(1 / 2)^B`, exact pivot `roundedPower 0 B = 1`, common denominator
   `2^(B + 1)`, and polynomial intermediate bit-size (`expTruncation_bitSize`,
   `roundedPower_dyadic_size`).
2. **Row rounding** (`pivotRound`, `pivotRound_error`): sign-oriented dyadic rounding of a priced
   minor row matching `sign(raw p) * normalizedMinorRow` within `(1 / 2)^B`.
3. **Adaptive restartable minor-query trees** (`MinorQuery`, `MinorQuery.Run`,
   `MinorQuery.Bounded`): query trees whose runs may either complete or be interrupted by a
   compression restart, with strict syntactic query-count bounds (`Run.call_bound`) and
   assignment invariance (`Run.eval_of_extends`).
4. **Adaptive triangular pivot construction** (`pivotStep`, `pivotPrefix`, `PivotSystemSpec`,
   `roundedPivotMatrix`): constructs an `a × n` rational triangular pivot frame in at most `a * n`
   minor queries (`pivotPrefix_run_bound`), certifying `IsPivotFrame` and `(1 / 2)^B`
   approximation to the exact normalized minor rows (`PivotSystemSpec.isPivotFrame`,
   `PivotSystemSpec.rounded_approximates_extension`).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.expTruncation`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundedPower`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotRound`:
  rational dyadic exponential approximation and priced-row rounding.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.MinorQuery`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.MinorQuery.Run`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.MinorQuery.Bounded`:
  restartable rational minor-query trees.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PivotKey`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PivotRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotStep`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotPrefix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PivotSystemSpec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundedPivotMatrix`:
  adaptive pivot selection and rational triangular frame output.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundedPower_error`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.expTruncation_bitSize`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotRound_error`:
  accuracy and polynomial bit-size of rational dyadic rounding.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotPrefix_run_bound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotPrefix_eval`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pivotPrefix_run_correct`:
  at most `a * n` minor queries and soundness under any assignment extending the transcript.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PivotSystemSpec.isPivotFrame`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PivotSystemSpec.raw_mem_realRowSpan`:
  the rounded pivot matrix is an `IsPivotFrame` approximating exact row-space minor rows
  (`rounded_approximates_extension`).

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 2–3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Geometry.{Exponential,PivotRounding}` and
  `OAI.Optimization.LinearProgramming.Geometry.{PivotQueries,Pivot,PivotBasis}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix Submodule SignType
open scoped BigOperators Matrix

section DyadicExponential

/-- Truncated exponential Taylor series `∑_{i < n} x^i / i!`. -/
@[expose] def expTruncation {K : Type*} [Field K] (x : K) (n : ℕ) : K :=
  ∑ i ∈ range n, x ^ i / i.factorial

private theorem cast_expTruncation (x : ℚ) (n : ℕ) :
    ((expTruncation x n : ℚ) : ℝ) = expTruncation (x : ℝ) n := by
  simp [expTruncation]

private theorem expTruncation_error {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    |expTruncation x (k + 6) - Real.exp x| ≤ 4 * (1 / 2 : ℝ) ^ (k + 6) := by
  let n := k + 6
  have hn : 0 < n := by dsimp [n]; omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (0 : ℝ) < n := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hl : (2 : ℝ) ^ (k + 5) ≤ n.factorial := by
    have h := @Nat.factorial_mul_pow_le_factorial 1 (k + 5)
    norm_num at h
    change (2 : ℝ) ^ (k + 5) ≤ ((k + 6).factorial : ℝ)
    exact_mod_cast (show 2 ^ (k + 5) ≤ (k + 6).factorial by
      simpa [show 1 + (k + 5) = k + 6 by omega] using h)
  have hrat : ((n.succ : ℕ) : ℝ) / (n.factorial * n) ≤ 2 / n.factorial := by
    rw [div_le_div_iff₀ (mul_pos hf hnz) hf, Nat.cast_succ]
    nlinarith [mul_nonneg hf.le (sub_nonneg.mpr hnr)]
  have hp : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  rw [abs_sub_comm, expTruncation]
  calc
    _ ≤ |x| ^ n * (n.succ / (n.factorial * n)) := Real.exp_bound hx hn
    _ ≤ 1 * (n.succ / (n.factorial * n) : ℝ) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ 2 / (2 : ℝ) ^ (k + 5) := by
      rw [one_mul]
      exact hrat.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl)
    _ = 4 * (1 / 2 : ℝ) ^ (k + 6) := by rw [pow_succ, _root_.one_div_pow]; ring

/-- Rational approximation to `2^z` on `[0, 1]` using `B + 6` terms of `logTruncation` and
`expTruncation`. -/
@[expose] def fractionalPowerApprox (z : ℚ) (B : ℕ) : ℚ :=
  expTruncation (z * logTruncation (2 : ℚ) (B + 6)) (B + 6)

/-- Error bound `8 * (1 / 2) ^ (B + 6)` for `fractionalPowerApprox z B` on `[0, 1]`. -/
theorem fractionalPowerApprox_error {z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1) (B : ℕ) :
    |((fractionalPowerApprox z B : ℚ) : ℝ) - (2 : ℝ) ^ (z : ℝ)| ≤
      8 * (1 / 2 : ℝ) ^ (B + 6) := by
  let L := logTruncation (2 : ℝ) (B + 6)
  let e := (1 / 2 : ℝ) ^ (B + 6)
  have hzR : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hzR' : (z : ℝ) ≤ 1 := by exact_mod_cast hz'
  have hEL : |Real.log 2 - L| ≤ e := abs_log_sub_logTruncation (by norm_num) le_rfl _
  have he : e ≤ 1 / 64 := by
    dsimp only [e]
    rw [pow_add]
    norm_num
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := B)]
  have hL₀ : 0 ≤ L := by
    have h := two_thirds_le_logTruncation_two (M := B + 6) (by omega)
    dsimp only [L]
    linarith
  have hL₁ : L ≤ 1 := by
    have h := (abs_le.mp hEL).1
    linarith [Real.log_two_lt_d9]
  let x := (z : ℝ) * L
  let y := Real.log 2 * (z : ℝ)
  have hx : |x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hzR hL₀)]
    exact (mul_le_mul hzR' hL₁ hL₀ zero_le_one).trans_eq (one_mul _)
  have hxy : |x - y| ≤ e := by
    have h : x - y = (z : ℝ) * (L - Real.log 2) := by dsimp [x, y]; ring
    rw [h, abs_mul, abs_of_nonneg hzR, abs_sub_comm L]
    exact (mul_le_mul_of_nonneg_right hzR' (abs_nonneg _)).trans ((one_mul _).le.trans hEL)
  have hy : Real.exp y = (2 : ℝ) ^ (z : ℝ) :=
    (Real.rpow_def_of_pos (by norm_num) _).symm
  have hy' : Real.exp y ≤ 2 := by
    rw [hy]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hzR'
  have habs : |Real.exp x - Real.exp y| ≤ 4 * e := by
    have h := Real.abs_exp_sub_one_le (hxy.trans (by linarith : e ≤ 1))
    rw [show Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one], abs_mul,
      abs_of_pos (Real.exp_pos y)]
    calc
      _ ≤ 2 * (2 * |x - y|) := mul_le_mul hy' h (abs_nonneg _) (by norm_num)
      _ ≤ 4 * e := by linarith
  have hTaylor := expTruncation_error hx B
  change |((expTruncation (z * logTruncation 2 (B + 6)) (B + 6) : ℚ) : ℝ) -
    (2 : ℝ) ^ (z : ℝ)| ≤ _
  rw [cast_expTruncation, Rat.cast_mul, cast_logTruncation, Rat.cast_ofNat, ← hy]
  change |expTruncation x (B + 6) - Real.exp y| ≤ 8 * e
  exact (abs_sub_le _ (Real.exp x) _).trans (by linarith)

/-- Rational approximation to `2^θ` splitting `θ = ⌊θ⌋ + fract θ`. -/
@[expose] def reducedPowerApprox (θ : ℚ) (B : ℕ) : ℚ :=
  (2 : ℚ) ^ ⌊θ⌋ * fractionalPowerApprox (Int.fract θ) B

private lemma reducedPowerApprox_error {θ : ℚ} (hθ : θ ≤ 0) (B : ℕ) :
    |((reducedPowerApprox θ B : ℚ) : ℝ) - (2 : ℝ) ^ (θ : ℝ)| ≤
      8 * (1 / 2 : ℝ) ^ (B + 6) := by
  have h := fractionalPowerApprox_error (Int.fract_nonneg θ) (Int.fract_lt_one θ).le B
  have hsplit : (θ : ℝ) = (⌊θ⌋ : ℝ) + ((Int.fract θ : ℚ) : ℝ) := by
    exact_mod_cast (Int.floor_add_fract θ).symm
  have hpow : 0 ≤ (2 : ℝ) ^ ⌊θ⌋ := by positivity
  have hpow' : (2 : ℝ) ^ ⌊θ⌋ ≤ 1 := by
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    exact_mod_cast Int.floor_nonpos hθ
  rw [reducedPowerApprox, Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat,
    hsplit, Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_intCast,
    ← mul_sub, abs_mul, abs_of_nonneg hpow]
  exact (mul_le_mul_of_nonneg_right hpow' (abs_nonneg _)).trans ((one_mul _).le.trans h)

/-- Clamp a rational to `[0, 1]`. -/
@[expose] def capUnit (x : ℚ) : ℚ := max 0 (min x 1)

private lemma capUnit_error (x : ℚ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |((capUnit x : ℚ) : ℝ) - y| ≤ |(x : ℝ) - y| := by
  rcases le_or_gt x 0 with hx | hx
  · have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    simp only [capUnit, min_eq_left (hx.trans zero_le_one), max_eq_left hx, Rat.cast_zero,
      zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx'.trans hy))]
    linarith
  · rcases le_or_gt x 1 with h | h
    · simp [capUnit, min_eq_left h, max_eq_right hx.le]
    · have h' : (1 : ℝ) < x := by exact_mod_cast h
      simp only [capUnit, min_eq_right h.le, max_eq_right zero_le_one, Rat.cast_one,
        abs_of_nonneg (sub_nonneg.mpr hy'), abs_of_nonneg (sub_nonneg.mpr (hy'.trans h'.le))]
      linarith

/-- Dyadic numerator (for denominator `2 ^ (B + 1)`) approximating `2 ^ θ` with exact pivot
`θ = 0 ↦ 2 ^ (B + 1)` and underflow cutoff `θ < -B ↦ 0`. -/
@[expose] def roundedPowerNumerator (θ : ℚ) (B : ℕ) : ℕ :=
  if θ = 0 then 2 ^ (B + 1)
  else if θ < -(B : ℚ) then 0
  else ⌊(2 ^ (B + 1) : ℚ) * capUnit (reducedPowerApprox θ B)⌋₊

/-- Dyadic rational approximation to `2^θ` on `(-∞, 0]` with common denominator `2^(B + 1)`. -/
@[expose] def roundedPower (θ : ℚ) (B : ℕ) : ℚ :=
  (roundedPowerNumerator θ B : ℚ) / 2 ^ (B + 1)

/-- `roundedPowerNumerator θ B ≤ 2 ^ (B + 1)`. -/
theorem roundedPowerNumerator_le (θ : ℚ) (B : ℕ) :
    roundedPowerNumerator θ B ≤ 2 ^ (B + 1) := by
  unfold roundedPowerNumerator
  split_ifs with h₀ hsmall
  · rfl
  · exact Nat.zero_le _
  · apply Nat.floor_le_of_le
    push_cast
    have h : capUnit (reducedPowerApprox θ B) ≤ 1 :=
      max_le zero_le_one (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)

@[simp, scoped grind =]
theorem roundedPower_zero (B : ℕ) : roundedPower 0 B = 1 := by
  simp [roundedPower, roundedPowerNumerator]

/-- `roundedPower θ B` lies in `[0, 1]`. -/
theorem roundedPower_bounds (θ : ℚ) (B : ℕ) : 0 ≤ roundedPower θ B ∧ roundedPower θ B ≤ 1 := by
  refine ⟨by unfold roundedPower; positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast roundedPowerNumerator_le θ B

/-- `roundedPower θ B` approximates `2 ^ θ` to within `(1 / 2) ^ B` for every `θ ≤ 0`. -/
theorem roundedPower_error {θ : ℚ} (hθ : θ ≤ 0) (B : ℕ) :
    |((roundedPower θ B : ℚ) : ℝ) - (2 : ℝ) ^ (θ : ℝ)| ≤ (1 / 2 : ℝ) ^ B := by
  by_cases hz : θ = 0
  · subst θ
    simp only [roundedPower_zero, Rat.cast_one, Rat.cast_zero, Real.rpow_zero, sub_self, abs_zero]
    positivity
  have hθR : (θ : ℝ) ≤ 0 := by exact_mod_cast hθ
  have hy : 0 ≤ (2 : ℝ) ^ (θ : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_cases hsmall : θ < -(B : ℚ)
  · rw [roundedPower, roundedPowerNumerator, ite_eq_right hz, ite_eq_left hsmall]
    simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hy]
    have h' : (θ : ℝ) ≤ -(B : ℝ) := by exact_mod_cast hsmall.le
    calc
      _ ≤ (2 : ℝ) ^ (-(B : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h'
      _ = (1 / 2 : ℝ) ^ B := by
        rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast, _root_.one_div_pow,
          one_div]
  · let x := capUnit (reducedPowerApprox θ B)
    let D : ℚ := 2 ^ (B + 1)
    have hx : 0 ≤ x := le_max_left _ _
    have hD : 0 < D := by dsimp [D]; positivity
    have hN : roundedPowerNumerator θ B = ⌊D * x⌋₊ := by
      simp [roundedPowerNumerator, hz, hsmall, D, x]
    have hgrid : |roundedPower θ B - x| ≤ 1 / D := by
      rw [roundedPower, hN]
      change |(⌊D * x⌋₊ : ℚ) / D - x| ≤ 1 / D
      have hlo := Nat.floor_le (mul_nonneg hD.le hx)
      have hhi := Nat.lt_floor_add_one (D * x)
      rw [abs_of_nonpos (sub_nonpos.mpr
        ((div_le_iff₀ hD).2 (hlo.trans_eq (mul_comm _ _)))), neg_sub]
      apply (le_div_iff₀ hD).2
      rw [sub_mul, div_mul_cancel₀ _ hD.ne']
      linarith [mul_comm D x]
    have hgridR : |((roundedPower θ B : ℚ) : ℝ) - (x : ℝ)| ≤ (1 / 2 : ℝ) ^ (B + 1) := by
      rw [_root_.one_div_pow]
      dsimp only [D] at hgrid
      have hh := Rat.cast_le (K := ℝ) |>.mpr hgrid
      push_cast at hh
      exact hh
    have happ := (capUnit_error (reducedPowerApprox θ B) hy
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hθR)).trans
      (reducedPowerApprox_error hθ B)
    change |(x : ℝ) - 2 ^ (θ : ℝ)| ≤ _ at happ
    refine (abs_sub_le _ (x : ℝ) _).trans ((add_le_add hgridR happ).trans ?_)
    rw [pow_succ, pow_add]
    norm_num
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B]

/-- Common denominator for all partial exponential Taylor sums up to order `M`. -/
theorem expTruncation_den_dvd (x : ℚ) {m M : ℕ} (hm : m ≤ M) :
    (expTruncation x m).den ∣ x.den ^ M * M.factorial := by
  apply Cslib.ForMathlib.Rat.sum_den_dvd
  intro i hi
  have hiM : i ≤ M := (Finset.mem_range.mp hi).le.trans hm
  have hiPos := Nat.factorial_pos i
  have hiDen : (((i.factorial : ℕ) : ℚ)⁻¹).den = i.factorial := by
    simp [Rat.den_inv, hiPos.ne']
  rw [div_eq_mul_inv]
  have h := Rat.mul_den_dvd (x ^ i) ((i.factorial : ℚ)⁻¹)
  rw [Rat.den_pow, hiDen] at h
  exact h.trans (Nat.mul_dvd_mul (pow_dvd_pow _ hiM) (Nat.factorial_dvd_factorial hiM))

/-- Polynomial bit-length bound for every partial sum of `expTruncation x` on `[0, 1]`. -/
theorem expTruncation_bitSize {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) {m M : ℕ} (hm : m ≤ M) :
    let L := M * (x.den.size + M) + M + 1
    (expTruncation x m).den.size ≤ L ∧ (expTruncation x m).num.natAbs.size ≤ L := by
  let D := x.den ^ M * M.factorial
  let E := M * (x.den.size + M)
  have hd : 0 < D := Nat.mul_pos (pow_pos x.den_pos _) (Nat.factorial_pos _)
  have hden := Nat.le_of_dvd hd (expTruncation_den_dvd x hm)
  have hpow : D ≤ 2 ^ E := by
    calc
      D ≤ (2 ^ x.den.size) ^ M * (2 ^ M) ^ M :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
          ((Nat.factorial_le_pow M).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = _ := by simp [E, ← pow_mul, ← pow_add]; ring
  have hsum : expTruncation x m ≤ (M : ℚ) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        have hf : (1 : ℚ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos _
        exact (div_le_one (by positivity)).2 ((pow_le_one₀ hx hx').trans hf)
      _ = (m : ℚ) := by simp
      _ ≤ M := by exact_mod_cast hm
  have hs₀ : 0 ≤ expTruncation x m := Finset.sum_nonneg fun i _ =>
    div_nonneg (pow_nonneg hx i) (by positivity)
  have hnum := (Cslib.ForMathlib.Rat.numerator_le_mul_den hs₀ hsum).trans
    (Nat.mul_le_mul_left M hden)
  have hnum' : M * D ≤ 2 ^ (E + M) := by
    rw [pow_add, Nat.mul_comm]; exact Nat.mul_le_mul hpow Nat.lt_two_pow_self.le
  change (expTruncation x m).den.size ≤ E + M + 1 ∧
    (expTruncation x m).num.natAbs.size ≤ E + M + 1
  constructor
  · exact (Nat.size_le_size (hden.trans hpow)).trans (by rw [Nat.size_pow]; omega)
  · simpa only [Nat.size_pow] using Nat.size_le_size (hnum.trans hnum')

/-- Both numerator and denominator of `roundedPower θ B` have bit-length at most `B + 2`. -/
theorem roundedPower_dyadic_size (θ : ℚ) (B : ℕ) :
    (roundedPowerNumerator θ B).size ≤ B + 2 ∧ (2 ^ (B + 1)).size = B + 2 := by
  constructor
  · simpa only [Nat.size_pow] using Nat.size_le_size (roundedPowerNumerator_le θ B)
  · rw [Nat.size_pow]

end DyadicExponential

section PivotRounding

/-- Sign-oriented dyadic rounding of a priced minor row normalized at pivot `p`. -/
@[expose] def pivotRound {n : ℕ} (raw f price : Fin n → ℚ) (p : Fin n) (B : ℕ) (j : Fin n) : ℚ :=
  (sign (raw p) : ℚ) * (sign (raw j) : ℚ) *
    roundedPower ((f j - price j) - (f p - price p)) B

@[simp, scoped grind =]
theorem pivotRound_zero {n : ℕ} (raw f price : Fin n → ℚ) (p : Fin n) (B : ℕ)
    (j : Fin n) (h : raw j = 0) : pivotRound raw f price p B j = 0 := by
  simp [pivotRound, h]

/-- At a nonzero pivot `p`, `pivotRound` equals `1`. -/
theorem pivotRound_pivot {n : ℕ} (raw f price : Fin n → ℚ) (p : Fin n) (B : ℕ)
    (hp : raw p ≠ 0) : pivotRound raw f price p B p = 1 := by
  rcases lt_or_gt_of_ne hp with h | h <;> simp [pivotRound, sign_neg, sign_pos, h]

/-- Every entry of `pivotRound` lies in `[-1, 1]`. -/
theorem abs_pivotRound_le_one {n : ℕ} (raw f price : Fin n → ℚ) (p : Fin n) (B : ℕ)
    (j : Fin n) : |pivotRound raw f price p B j| ≤ 1 := by
  have hs (a : SignType) : |(a : ℚ)| ≤ 1 := by cases a <;> norm_num
  have h := roundedPower_bounds ((f j - price j) - (f p - price p)) B
  rw [pivotRound, abs_mul, abs_mul, abs_of_nonneg h.1]
  calc
    _ ≤ (1 : ℚ) * 1 * 1 := by gcongr <;> first | exact h.1 | exact h.2 | apply hs
    _ = 1 := by norm_num

private theorem rat_cast_sign (q : ℚ) : ((sign q : ℚ) : ℝ) = (sign (q : ℝ) : ℝ) := by
  rcases lt_trichotomy q 0 with h | rfl | h
  · have hh : (q : ℝ) < 0 := by exact_mod_cast h
    simp [sign_neg h, sign_neg hh]
  · simp
  · have hh : 0 < (q : ℝ) := by exact_mod_cast h
    simp [sign_pos h, sign_pos hh]

/-- A maximizing nonzero coordinate realizes the `ℓ_∞` norm of `pricedMinorRow`. -/
theorem norm_pricedMinorRow_of_max {n : ℕ} (raw f price : Fin n → ℝ) (p : Fin n)
    (hp : raw p ≠ 0) (hm : ∀ j, raw j ≠ 0 → f j - price j ≤ f p - price p) :
    ‖pricedMinorRow raw f price‖ = 2 ^ (f p - price p) := by
  have mag (j : Fin n) (hj : raw j ≠ 0) :
      ‖pricedMinorRow raw f price j‖ = (2 : ℝ) ^ (f j - price j) := by
    rcases lt_or_gt_of_ne hj with h | h <;>
      simp [pricedMinorRow, sign_neg, sign_pos, h, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by norm_num) _)).2
    intro j
    by_cases hj : raw j = 0
    · simp [pricedMinorRow, hj, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [mag j hj]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hm j hj)
  · rw [← mag p hp]
    exact norm_le_pi_norm _ p

/-- `pivotRound` approximates the exact sign-oriented `normalizedMinorRow` to error
`(1 / 2) ^ B`. -/
theorem pivotRound_error {n : ℕ} (raw f price : Fin n → ℚ) (p : Fin n) (B : ℕ)
    (hp : raw p ≠ 0) (hm : ∀ j, raw j ≠ 0 → f j - price j ≤ f p - price p) (j : Fin n) :
    |(pivotRound raw f price p B j : ℝ) - (sign ((raw p : ℚ) : ℝ) : ℝ) *
      normalizedMinorRow (fun u => (raw u : ℝ)) (fun u => (f u : ℝ))
        (fun u => (price u : ℝ)) j| ≤ (1 / 2 : ℝ) ^ B := by
  have hn := norm_pricedMinorRow_of_max (fun u => (raw u : ℝ)) (fun u => (f u : ℝ))
    (fun u => (price u : ℝ)) p (by exact_mod_cast hp) (by
      intro u hu
      exact_mod_cast hm u (by exact_mod_cast hu))
  by_cases hj : raw j = 0
  · simp [pivotRound, normalizedMinorRow, pricedMinorRow, hj]
  · let θ := (f j - price j) - (f p - price p)
    have hθ := roundedPower_error (show θ ≤ 0 from sub_nonpos.mpr (hm j hj)) B
    have hs (v : SignType) : |(v : ℝ)| ≤ 1 := by cases v <;> norm_num
    have he : (2 : ℝ) ^ (θ : ℝ) =
        (2 : ℝ) ^ ((f j : ℝ) - (price j : ℝ)) / (2 : ℝ) ^ ((f p : ℝ) - (price p : ℝ)) := by
      simp [θ, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    rw [pivotRound, Rat.cast_mul, Rat.cast_mul, rat_cast_sign, rat_cast_sign, normalizedMinorRow,
      hn, pricedMinorRow]
    change |(sign ((raw p : ℚ) : ℝ) : ℝ) * (sign ((raw j : ℚ) : ℝ) : ℝ) *
      (roundedPower θ B : ℝ) - _| ≤ _
    have hx : (2 : ℝ) ^ ((f p : ℝ) - (price p : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc
      _ = |(sign ((raw p : ℚ) : ℝ) : ℝ)| * |(sign ((raw j : ℚ) : ℝ) : ℝ)| *
          |(roundedPower θ B : ℝ) - (2 : ℝ) ^ (θ : ℝ)| := by
        rw [← abs_mul, ← abs_mul, he, div_eq_mul_inv]
        congr 1; ring
      _ ≤ 1 * 1 * ((1 / 2 : ℝ) ^ B) := by gcongr <;> apply hs
      _ = _ := by ring

end PivotRounding

section AdaptivePivotConstruction

/-- Finite rational minor-query tree whose execution may either finish or be interrupted by a
compression restart. -/
inductive MinorQuery (κ α : Type*) where
  /-- Complete computation with value `x`. -/
  | done (x : α)
  /-- Query the compressed logarithm of minor key `key` and branch on the rational reply. -/
  | query (key : κ) (next : ℚ → MinorQuery κ α)

namespace MinorQuery

variable {κ α β : Type*}

/-- Monadic bind sequencing two minor-query computations. -/
@[expose] def bind (p : MinorQuery κ α) (k : α → MinorQuery κ β) : MinorQuery κ β :=
  match p with
  | .done x => k x
  | .query key next => .query key (fun y => (next y).bind k)

/-- Evaluate a minor-query tree against a total assignment `assign : κ → ℚ`. -/
@[expose] def eval (assign : κ → ℚ) : MinorQuery κ α → α
  | .done x => x
  | .query key next => eval assign (next (assign key))

@[simp, scoped grind =]
theorem eval_bind (p : MinorQuery κ α) (k : α → MinorQuery κ β) (f : κ → ℚ) :
    eval f (p.bind k) = eval f (k (eval f p)) := by
  induction p with
  | done => rfl
  | query a next ih => exact ih (f a)

/-- Operational semantics of a restartable minor-query run producing either a restart key
(`inl key`) or a completed answer (`inr v`) alongside the recorded `(key, value)` transcript. -/
inductive Run : MinorQuery κ α → List (κ × ℚ) → Sum κ α → Prop where
  /-- Terminated immediately with answer `v`. -/
  | done (v : α) : Run (.done v) [] (.inr v)
  /-- Interrupted at `key` by a compression restart. -/
  | restart (key : κ) (next : ℚ → MinorQuery κ α) : Run (.query key next) [] (.inl key)
  /-- Answered `key` with `v` and continued according to `tail`. -/
  | answer (key : κ) (next : ℚ → MinorQuery κ α) (v : ℚ) {log out}
      (tail : Run (next v) log out) : Run (.query key next) ((key, v) :: log) out

/-- Any global assignment agreeing with the recorded transcript reproduces the same output. -/
theorem Run.eval_of_extends {p : MinorQuery κ α} {log x} (h : Run p log (.inr x)) (f : κ → ℚ)
    (hlog : ∀ entry ∈ log, f entry.1 = entry.2) : eval f p = x := by
  generalize hout : (Sum.inr x : Sum κ α) = out at h
  induction h with
  | done => cases hout; rfl
  | restart => cases hout
  | answer key next v tail ih =>
    have he : f key = v := hlog (key, v) (List.mem_cons_self ..)
    simpa only [eval, he] using ih (fun e he' => hlog e (List.mem_cons_of_mem _ he')) hout

/-- Uniform syntactic depth bound over all possible rational replies. -/
@[expose] def Bounded : MinorQuery κ α → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ next, n + 1 => ∀ v, Bounded (next v) n

private theorem bounded_succ (p : MinorQuery κ α) {n : ℕ} (h : p.Bounded n) :
    p.Bounded (n + 1) := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [Bounded]
  | succ n ih => cases p with
    | done => exact True.intro
    | query _ next => exact fun v => ih _ (h v)

/-- Monotonicity of `Bounded` in the depth budget. -/
theorem bounded_mono {p : MinorQuery κ α} {n m : ℕ} (h : p.Bounded n) (hn : n ≤ m) :
    p.Bounded m := by
  induction hn with
  | refl => exact h
  | step _ ih => exact bounded_succ p ih

/-- Sequential composition adds depth budgets. -/
theorem bounded_bind (p : MinorQuery κ α) (k : α → MinorQuery κ β) {n m : ℕ}
    (hp : p.Bounded n) (hk : ∀ a, (k a).Bounded m) : (p.bind k).Bounded (n + m) := by
  induction n generalizing p with
  | zero => cases p with
    | done a => simpa [bind] using hk a
    | query => exact False.elim hp
  | succ n ih => cases p with
    | done a => exact bounded_mono (hk a) (by omega)
    | query _ next =>
      rw [Nat.succ_add]
      exact fun v => ih _ (hp v)

/-- Restart charge (`1` if interrupted, `0` if completed). -/
@[expose] def restartCost : Sum κ α → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Every run (completed or restarted) issues at most `n` total minor queries. -/
theorem Run.call_bound {p : MinorQuery κ α} {log out} (h : Run p log out) {n}
    (hb : p.Bounded n) : log.length + restartCost out ≤ n := by
  induction h generalizing n with
  | done => simp [restartCost]
  | restart => cases n with
    | zero => exact False.elim hb
    | succ => simp [restartCost]
  | answer _ _ v _ ih => cases n with
    | zero => exact False.elim hb
    | succ n => have hh := ih (hb v); simp only [List.length_cons]; omega

/-- Sequentially query keys for the columns in `J`, updating `values` with each reply. -/
@[expose] def readColumns {n : ℕ} (key : Fin n → κ) (J : List (Fin n)) (values : Fin n → ℚ) :
    MinorQuery κ (Fin n → ℚ) :=
  match J with
  | [] => .done values
  | j :: tail => .query (key j) fun q => readColumns key tail (Function.update values j q)

/-- `readColumns` makes at most `J.length` queries. -/
theorem readColumns_bounded {n : ℕ} (key : Fin n → κ) (J : List (Fin n)) (values : Fin n → ℚ) :
    (readColumns key J values).Bounded J.length := by
  induction J generalizing values with
  | nil => exact True.intro
  | cons j tail ih => exact fun v => ih (Function.update values j v)

/-- Evaluating `readColumns` fills in `f (key i)` on `J` and leaves other entries unchanged. -/
theorem readColumns_eval {n : ℕ} (key : Fin n → κ) (J : List (Fin n)) (values : Fin n → ℚ)
    (f : κ → ℚ) (i : Fin n) :
    eval f (readColumns key J values) i = if i ∈ J then f (key i) else values i := by
  induction J generalizing values with
  | nil => simp [eval, readColumns]
  | cons j tail ih =>
    change eval f (readColumns key tail (Function.update values j (f (key j)))) i = _
    rw [ih]
    by_cases hij : i = j <;> by_cases ht : i ∈ tail <;> simp [hij, ht, Function.update]

end MinorQuery

variable {a m n k : ℕ}

/-- Key identifying a prefix minor by its row-prefix height and unordered column set. -/
abbrev PivotKey (n : ℕ) := ℕ × Finset (Fin n)

/-- Canonical minor key for bordering `J` by column `j`. -/
@[expose] def pivotKey (J : Fin k → Fin n) (j : Fin n) : PivotKey n :=
  (k + 1, insert j (Finset.univ.image J))

/-- Computable signed bordered minor evaluated via `Elimination.determinant`. -/
@[expose] def borderedMinor (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n)
    (j : Fin n) : ℚ :=
  Elimination.determinant (D.submatrix id (Fin.lastCases j J))

@[simp, scoped grind =]
theorem borderedMinor_eq (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n) (j : Fin n) :
    borderedMinor D J j = circuitMinor D J j :=
  Elimination.determinant_eq _

/-- Data retained from one adaptive pivot stage: chosen pivot, exact minor vector, and queried
logarithms. -/
structure PivotRow (n : ℕ) where
  /-- Maximizing pivot column selected at this stage. -/
  pivot : Fin n
  /-- Exact rational signed minor row. -/
  raw : Fin n → ℚ
  /-- Queried compressed minor logarithms. -/
  logs : Fin n → ℚ

/-- Dyadic-rounded row produced from a `PivotRow` at precision `B`. -/
@[expose] def PivotRow.rounded (r : PivotRow n) (price : Fin n → ℚ) (B : ℕ) : Fin n → ℚ :=
  pivotRound r.raw r.logs price r.pivot B

/-- Ordered list of columns with nonzero raw minor value. -/
@[expose] def candidateList (raw : Fin n → ℚ) : List (Fin n) :=
  (List.finRange n).filter fun j => raw j ≠ 0

@[simp]
theorem mem_candidateList (raw : Fin n → ℚ) (j : Fin n) :
    j ∈ candidateList raw ↔ raw j ≠ 0 := by simp [candidateList]

/-- Single adaptive pivot stage: evaluate bordered minor signs, query compressed logs on nonzero
columns, and select a column maximizing `log - price`. -/
def pivotStep (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n)
    (price : Fin n → ℚ) : MinorQuery (PivotKey n) (Option (PivotRow n)) :=
  let table := Vector.ofFn (borderedMinor D J)
  let raw := table.get
  let candidates := candidateList raw
  (MinorQuery.readColumns (pivotKey J) candidates 0).bind fun f =>
    .done ((candidates.argmax (fun j => f j - price j)).map (fun j => ⟨j, raw, f⟩))

/-- Specification satisfied by the output of `pivotStep` under assignment `f`. -/
structure PivotStepSpec (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n)
    (price : Fin n → ℚ) (f : PivotKey n → ℚ) (r : PivotRow n) : Prop where
  /-- `r.raw` matches the exact bordered minor vector `circuitMinor D J`. -/
  minors (j) : r.raw j = circuitMinor D J j
  /-- Every nonzero entry's stored log matches `f (pivotKey J j)`. -/
  replies (j) : r.raw j ≠ 0 → r.logs j = f (pivotKey J j)
  /-- The chosen pivot column has nonzero minor. -/
  nonzero : r.raw r.pivot ≠ 0
  /-- The chosen pivot maximizes `logs j - price j` among all nonzero columns. -/
  maximizing (j) : r.raw j ≠ 0 → r.logs j - price j ≤ r.logs r.pivot - price r.pivot

/-- Each pivot stage issues at most `n` minor queries. -/
theorem pivotStep_bounded (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n)
    (price : Fin n → ℚ) : (pivotStep D J price).Bounded n := by
  unfold pivotStep
  let raw := (Vector.ofFn (borderedMinor D J)).get
  apply MinorQuery.bounded_mono (n := (candidateList raw).length + 0)
  · apply MinorQuery.bounded_bind
    · exact MinorQuery.readColumns_bounded ..
    · intro _; exact True.intro
  · simpa [candidateList] using
      List.length_filter_le (fun j : Fin n => decide (raw j ≠ 0)) (List.finRange n)

/-- Soundness of `pivotStep` whenever `D` has independent rows and the prior `k × k` prefix minor
is nonsingular. -/
theorem pivotStep_eval (D : Matrix (Fin (k + 1)) (Fin n) ℚ) (J : Fin k → Fin n)
    (price : Fin n → ℚ) (f : PivotKey n → ℚ) (hD : LinearIndependent ℚ D.row)
    (hJ : (D.submatrix Fin.castSucc J).det ≠ 0) :
    ∃ r, MinorQuery.eval f (pivotStep D J price) = some r ∧ PivotStepSpec D J price f r := by
  let raw := (Vector.ofFn (borderedMinor D J)).get
  have hraw (j : Fin n) : raw j = circuitMinor D J j :=
    (Vector.getElem_ofFn (f := borderedMinor D J) j.isLt).trans (borderedMinor_eq D J j)
  let cols := candidateList raw
  let l := MinorQuery.eval f (MinorQuery.readColumns (pivotKey J) cols 0)
  obtain ⟨j, _, hj⟩ := exists_nonsingular_column_extension D J hD hJ
  have hin : j ∈ cols := (mem_candidateList raw _).mpr (by rwa [hraw])
  obtain ⟨p, hp⟩ : ∃ p, cols.argmax (fun i => l i - price i) = some p := by
    cases h : cols.argmax (fun i => l i - price i) with
    | some p => exact ⟨p, rfl⟩
    | none => exact False.elim (List.ne_nil_of_mem hin (List.argmax_eq_none.mp h))
  have hm := List.argmax_eq_some_iff.mp hp
  refine ⟨⟨p, raw, l⟩, ?_, ⟨hraw, ?_, (mem_candidateList _ _).mp hm.1, ?_⟩⟩
  · unfold pivotStep
    rw [MinorQuery.eval_bind]
    change Option.map _ (cols.argmax (fun i => l i - price i)) = _
    rw [hp]; rfl
  · intro u hu
    exact (MinorQuery.readColumns_eval (pivotKey J) cols 0 f u).trans
      (ite_eq_left ((mem_candidateList _ _).mpr hu))
  · intro u hu
    exact hm.2.1 u ((mem_candidateList _ _).mpr hu)

/-- Iteratively construct the first `a ≤ m` adaptive pivot rows for `D` at prices `price`. -/
def pivotPrefix (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ) :
    (a : ℕ) → a ≤ m → MinorQuery (PivotKey n) (Option (Fin a → PivotRow n))
  | 0, _ => .done (some Fin.elim0)
  | a + 1, ha => (pivotPrefix D price a (by omega)).bind fun
    | none => .done none
    | some rows =>
      (pivotStep (D.submatrix (Fin.castLE ha) id) (fun j => (rows j).pivot) price).bind
        fun r => .done (r.map (fun row => Fin.lastCases row rows))

/-- Depth bound `a * n` on minor queries issued by `pivotPrefix`. -/
theorem pivotPrefix_bounded (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ) (a) (ha : a ≤ m) :
    (pivotPrefix D price a ha).Bounded (a * n) := by
  induction a with
  | zero => exact True.intro
  | succ a ih =>
    rw [pivotPrefix, Nat.succ_mul]
    apply MinorQuery.bounded_bind _ _ (ih (by omega))
    rintro (_ | rows)
    · exact True.intro
    · exact MinorQuery.bounded_mono (MinorQuery.bounded_bind _ _ (pivotStep_bounded ..)
        (m := 0) (fun _ => True.intro)) (by omega)

/-- Every run of `pivotPrefix` (completed or restarted) makes at most `a * n` minor queries. -/
theorem pivotPrefix_run_bound (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ) (a) (ha : a ≤ m)
    {log out} (run : MinorQuery.Run (pivotPrefix D price a ha) log out) :
    log.length + MinorQuery.restartCost out ≤ a * n :=
  run.call_bound (pivotPrefix_bounded ..)

/-- Prefix of pivots selected strictly before stage `s`. -/
@[expose] def earlierPivots {a : ℕ} (rows : Fin a → PivotRow n) (s : Fin a) (j : Fin s.val) :
    Fin n :=
  (rows ⟨j.val, j.isLt.trans s.isLt⟩).pivot

private theorem earlierPivots_last {a : ℕ} (rows : Fin a → PivotRow n) (r : PivotRow n) :
    earlierPivots (Fin.lastCases r rows) (Fin.last a) = fun j => (rows j).pivot := by
  funext j
  change (Fin.lastCases (motive := fun _ => PivotRow n) r rows j.castSucc).pivot = _
  simp

private theorem earlierPivots_castSucc {a : ℕ} (rows : Fin a → PivotRow n) (r : PivotRow n)
    (s : Fin a) : earlierPivots (Fin.lastCases r rows) s.castSucc = earlierPivots rows s := by
  funext j
  change (Fin.lastCases (motive := fun _ => PivotRow n) r rows
    (Fin.castSucc ⟨j.val, j.isLt.trans s.isLt⟩)).pivot = _
  rw [Fin.lastCases_castSucc]
  rfl

/-- Full invariant certified for an adaptive `a`-stage pivot system `rows`. -/
structure PivotSystemSpec (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ)
    (f : PivotKey n → ℚ) {a : ℕ} (ha : a ≤ m) (rows : Fin a → PivotRow n) : Prop where
  /-- The `a × a` selected-pivot submatrix is nonsingular. -/
  nonsingular : (D.submatrix (Fin.castLE ha) (fun j => (rows j).pivot)).det ≠ 0
  /-- Every stage `s` satisfies `PivotStepSpec` relative to its earlier pivots. -/
  stage (s : Fin a) : PivotStepSpec (D.submatrix (Fin.castLE (Nat.le_trans s.isLt ha)) id)
    (earlierPivots rows s) price f (rows s)

/-- `pivotPrefix` always succeeds and satisfies `PivotSystemSpec` whenever `D` has independent
rows. -/
theorem pivotPrefix_eval (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ) (f : PivotKey n → ℚ)
    (a) (ha : a ≤ m) (hD : LinearIndependent ℚ D.row) :
    ∃ rows, MinorQuery.eval f (pivotPrefix D price a ha) = some rows ∧
      PivotSystemSpec D price f ha rows := by
  induction a with
  | zero =>
    refine ⟨Fin.elim0, rfl, ⟨?_, fun s => Fin.elim0 s⟩⟩
    simp
  | succ a ih =>
    have ha' : a ≤ m := by omega
    obtain ⟨rows, hrows, hOld⟩ := ih ha'
    let A := D.submatrix (Fin.castLE ha) id
    let J := fun j => (rows j).pivot
    have hA : LinearIndependent ℚ A.row := hD.comp (Fin.castLE ha) (Fin.castLE_injective ha)
    have hJ : (A.submatrix Fin.castSucc J).det ≠ 0 := hOld.nonsingular
    obtain ⟨r, hr, h⟩ := pivotStep_eval A J price f hA hJ
    refine ⟨Fin.lastCases r rows, ?_, ?_⟩
    · simp only [pivotPrefix, MinorQuery.eval_bind, hrows]
      change Option.map _ (MinorQuery.eval f (pivotStep A J price)) = _
      rw [hr]; rfl
    · constructor
      · have hcols : (fun j => (Fin.lastCases (motive := fun _ => PivotRow n) r rows j).pivot) =
            Fin.lastCases r.pivot J := by
          funext j; refine Fin.lastCases ?_ (fun q => ?_) j <;> simp [J]
        rw [hcols]
        have hn := h.nonzero
        rw [h.minors] at hn
        exact hn
      · intro s
        refine Fin.lastCases ?_ (fun j => ?_) s
        · rw [earlierPivots_last, Fin.lastCases_last]
          exact h
        · rw [earlierPivots_castSucc, Fin.lastCases_castSucc]
          exact hOld.stage j

/-- Transcript soundness: any completed run of `pivotPrefix` produces valid pivot rows for every
assignment `f` extending the recorded replies. -/
theorem pivotPrefix_run_correct (D : Matrix (Fin m) (Fin n) ℚ) (price : Fin n → ℚ)
    (a) (ha : a ≤ m) (hD : LinearIndependent ℚ D.row) {log out}
    (run : MinorQuery.Run (pivotPrefix D price a ha) log (.inr out))
    (f : PivotKey n → ℚ) (hext : ∀ e ∈ log, f e.1 = e.2) :
    ∃ rows, out = some rows ∧ PivotSystemSpec D price f ha rows := by
  obtain ⟨rows, hr, hrows⟩ := pivotPrefix_eval D price f a ha hD
  exact ⟨rows, (run.eval_of_extends f hext).symm.trans hr, hrows⟩

/-- Rational rounded pivot matrix passed to `rowGramProjector` by the geometric label oracle. -/
@[expose] def roundedPivotMatrix (rows : Fin a → PivotRow n) (price : Fin n → ℚ) (B : ℕ) :
    Matrix (Fin a) (Fin n) ℚ :=
  fun s => (rows s).rounded price B

/-- Exact real normalized minor rows oriented by the selected pivots under assignment `f`. -/
@[expose] noncomputable def exactPivotFrameRow (rows : Fin a → PivotRow n) (price : Fin n → ℚ)
    (f : PivotKey n → ℚ) (s : Fin a) (j : Fin n) : ℝ :=
  (sign (((rows s).raw (rows s).pivot : ℚ) : ℝ) : ℝ) *
    normalizedMinorRow (fun u => ((rows s).raw u : ℝ))
      (fun u => (f (pivotKey (earlierPivots rows s) u) : ℝ))
      (fun u => (price u : ℝ)) j

/-- `normalizedMinorRow` depends on the logarithm table only at nonzero entries of `raw`. -/
theorem normalizedMinorRow_congr_logs {ι : Type*} [Fintype ι] (raw t l g : ι → ℝ)
    (h : ∀ i, raw i ≠ 0 → l i = g i) :
    normalizedMinorRow raw l t = normalizedMinorRow raw g t := by
  have he : pricedMinorRow raw l t = pricedMinorRow raw g t := by
    funext j
    by_cases hj : raw j = 0
    · simp [pricedMinorRow, hj]
    · simp [pricedMinorRow, h j hj]
  funext j
  simp only [normalizedMinorRow, he]

namespace PivotSystemSpec

variable {D : Matrix (Fin m) (Fin n) ℚ} {price : Fin n → ℚ} {f : PivotKey n → ℚ}
    {ha : a ≤ m} {rows : Fin a → PivotRow n}

/-- Later pivot rows vanish on all earlier pivot columns. -/
theorem earlier_zero (cert : PivotSystemSpec D price f ha rows) (r s : Fin a) (hrs : r < s) :
    (rows s).raw (rows r).pivot = 0 := by
  rw [(cert.stage s).minors]
  let j : Fin s.val := ⟨r.val, hrs⟩
  exact circuitMinor_of_mem_columns _ (earlierPivots rows s) j

/-- The dyadic-rounded rows satisfy the three triangular pivot invariants over `ℚ`. -/
theorem rounded_triangular (cert : PivotSystemSpec D price f ha rows) (B : ℕ) :
    (∀ s, (rows s).rounded price B (rows s).pivot = 1) ∧
    (∀ r s, r < s → (rows s).rounded price B (rows r).pivot = 0) ∧
    (∀ s j, |(rows s).rounded price B j| ≤ 1) :=
  ⟨fun s => pivotRound_pivot _ _ _ _ _ (cert.stage s).nonzero,
   fun r s h => pivotRound_zero _ _ _ _ _ _ (cert.earlier_zero r s h),
   fun s j => abs_pivotRound_le_one (rows s).raw _ _ _ _ j⟩

/-- The real embedding of `roundedPivotMatrix` satisfies `IsPivotFrame`. -/
theorem isPivotFrame (cert : PivotSystemSpec D price f ha rows) (B : ℕ) :
    IsPivotFrame ((roundedPivotMatrix rows price B).map (Rat.castHom ℝ))
      (fun s => (rows s).pivot) := by
  obtain ⟨hd, hz, hb⟩ := cert.rounded_triangular B
  constructor
  · intro s
    change ((rows s).rounded price B (rows s).pivot : ℝ) = 1
    exact_mod_cast hd s
  · intro r s hrs
    change ((rows s).rounded price B (rows r).pivot : ℝ) = 0
    exact_mod_cast hz r s hrs
  · intro s j
    change |((rows s).rounded price B j : ℝ)| ≤ 1
    exact_mod_cast hb s j

/-- Each entry of `roundedPivotMatrix` approximates `exactPivotFrameRow` within `(1 / 2) ^ B`. -/
theorem rounded_approximates_extension (cert : PivotSystemSpec D price f ha rows)
    (B : ℕ) (s : Fin a) (j : Fin n) :
    |(roundedPivotMatrix rows price B s j : ℝ) - exactPivotFrameRow rows price f s j| ≤
      (1 / 2 : ℝ) ^ B := by
  have hg := normalizedMinorRow_congr_logs (fun u => ((rows s).raw u : ℝ))
    (fun u => (price u : ℝ)) (fun u => ((rows s).logs u : ℝ))
    (fun u => (f (pivotKey (earlierPivots rows s) u) : ℝ)) (by
      intro u hu
      exact_mod_cast (cert.stage s).replies u (by exact_mod_cast hu))
  simpa only [roundedPivotMatrix, exactPivotFrameRow, PivotRow.rounded, hg] using
    pivotRound_error _ _ _ _ _ (cert.stage s).nonzero (cert.stage s).maximizing j

/-- Every raw minor row lies in the real row space of `D`. -/
theorem raw_mem_realRowSpan (cert : PivotSystemSpec D price f ha rows) (s : Fin a) :
    (fun j => ((rows s).raw j : ℝ)) ∈ span ℝ (Set.range (D.map (Rat.castHom ℝ)).row) := by
  let idx := Fin.castLE (Nat.le_trans s.isLt ha)
  let J := earlierPivots rows s
  have he : (fun j => ((rows s).raw j : ℝ)) =
      circuitMinor ((D.map (Rat.castHom ℝ)).submatrix idx id) J := by
    funext j
    rw [(cert.stage s).minors]
    change (Rat.castHom ℝ) (((D.submatrix idx id).submatrix id (Fin.lastCases j J)).det) = _
    rw [RingHom.map_det]
    rfl
  rw [he]
  exact circuitMinor_rowPrefix_mem_rowSpan _ _ _

end PivotSystemSpec

end AdaptivePivotConstruction

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
