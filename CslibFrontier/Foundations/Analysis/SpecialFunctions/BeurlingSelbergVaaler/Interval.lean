/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Sawtooth
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Beurling–Selberg–Vaaler Interval Majorants, Minorants, and Erdős–Turán Bounds

Constructs the Beurling–Selberg–Vaaler degree-`≤ N` majorant and minorant for periodic interval
indicators `[α, β]` and `(α, β)` with `0 ≤ β - α ≤ 1` ([Vaaler1985], Theorem 19), and deduces
Vaaler's weighted Erdős–Turán inequality (Theorem 20), the classical simplified Erdős–Turán bound
(p. 214), and Corollary 21.

## Main definitions

* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.periodicIntervalIndicator`,
  `intervalMajorant`, and `intervalMinorant`: periodic indicator of `s + ℤ` and degree-`≤ N`
  majorant/minorant trigonometric polynomials for `[α, β]`.

## Main results

* `periodicIntervalIndicator_Icc_le_intervalMajorant`,
  `intervalMinorant_le_periodicIntervalIndicator_Ioo`, `intervalMajorant_constTerm`, and
  `intervalMinorant_constTerm`: sandwich bounds with mean values `(β - α) ∓ (N + 1)⁻¹`.
* `abs_sum_interval_discrepancy_le`, `erdos_turan_le`, and
  `card_le_six_mul_sum_fourierChar_of_dist_ge`: weighted and classical Erdős–Turán bounds and
  exponential-sum lower bound ([Vaaler1985], Theorem 20 & Corollary 21).

## References

* [J. D. Vaaler, *Some extremal functions in Fourier analysis*][Vaaler1985]
-/

public section

namespace Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

open scoped BigOperators
open Finset Real

/-! ### Beurling–Selberg–Vaaler interval-indicator majorant and minorant -/

/-- The `1`-periodic indicator function of a subset `s ⊆ ℝ`: equals `1` if `x - k ∈ s` for some
`k : ℤ`, and `0` otherwise. -/
noncomputable def periodicIntervalIndicator (s : Set ℝ) (x : ℝ) : ℝ :=
  @ite _ (∃ k : ℤ, x - (k : ℝ) ∈ s) (Classical.propDecidable _) 1 0

/-- Unfolding equation for `periodicIntervalIndicator`. -/
theorem periodicIntervalIndicator_eq (s : Set ℝ) (x : ℝ) :
    periodicIntervalIndicator s x =
      @ite _ (∃ k : ℤ, x - (k : ℝ) ∈ s) (Classical.propDecidable _) 1 0 := by
  rfl

/-- The Beurling–Selberg–Vaaler degree-`≤ N` majorant of `periodicIntervalIndicator (Set.Icc α β)`:
`x ↦ (β - α) + S_N(x - β) + S_N(α - x)`, with mean value `(β - α) + 1 / (N + 1)`. -/
noncomputable def intervalMajorant (N : ℕ) (α β : ℝ) : RealTrigPoly N :=
  (RealTrigPoly.const N (β - α)).add
    (((sawtoothMajorant N).shift β).add ((sawtoothMajorant N).negArg.shift α))

/-- The Beurling–Selberg–Vaaler degree-`≤ N` minorant of `periodicIntervalIndicator (Set.Ioo α β)`:
`x ↦ (β - α) - S_N(β - x) - S_N(x - α)`, with mean value `(β - α) - 1 / (N + 1)`. -/
noncomputable def intervalMinorant (N : ℕ) (α β : ℝ) : RealTrigPoly N :=
  (RealTrigPoly.const N (β - α)).sub
    (((sawtoothMajorant N).negArg.shift β).add ((sawtoothMajorant N).shift α))

/-- Evaluation of `intervalMajorant N α β`. -/
theorem intervalMajorant_eval (N : ℕ) (α β x : ℝ) :
    (intervalMajorant N α β).eval x =
      (β - α) + (sawtoothMajorant N).eval (x - β) + (sawtoothMajorant N).eval (α - x) := by
  simp only [intervalMajorant, RealTrigPoly.eval_add, RealTrigPoly.eval_const,
    RealTrigPoly.eval_shift, RealTrigPoly.eval_negArg, neg_sub, add_assoc]

/-- Evaluation of `intervalMinorant N α β`. -/
theorem intervalMinorant_eval (N : ℕ) (α β x : ℝ) :
    (intervalMinorant N α β).eval x =
      (β - α) - (sawtoothMajorant N).eval (β - x) - (sawtoothMajorant N).eval (x - α) := by
  simp only [intervalMinorant, RealTrigPoly.eval_sub, RealTrigPoly.eval_add,
    RealTrigPoly.eval_const, RealTrigPoly.eval_shift, RealTrigPoly.eval_negArg, neg_sub]
  ring

/-- The constant term (unit-interval integral) of `intervalMajorant N α β` is
`(β - α) + 1 / (N + 1)`. -/
theorem intervalMajorant_constTerm (N : ℕ) (α β : ℝ) :
    (intervalMajorant N α β).constTerm = (β - α) + 1 / ((N : ℝ) + 1) := by
  simp only [intervalMajorant, RealTrigPoly.add, RealTrigPoly.const, RealTrigPoly.shift,
    RealTrigPoly.negArg, sawtoothMajorant_constTerm]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hM]
  ring

/-- The constant term (unit-interval integral) of `intervalMinorant N α β` is
`(β - α) - 1 / (N + 1)`. -/
theorem intervalMinorant_constTerm (N : ℕ) (α β : ℝ) :
    (intervalMinorant N α β).constTerm = (β - α) - 1 / ((N : ℝ) + 1) := by
  simp only [intervalMinorant, RealTrigPoly.sub, RealTrigPoly.add, RealTrigPoly.const,
    RealTrigPoly.shift, RealTrigPoly.negArg, sawtoothMajorant_constTerm]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hM]
  ring

private noncomputable def sawtoothUpper (x : ℝ) : ℝ :=
  if Int.fract x = 0 then 1 / 2 else Int.fract x - 1 / 2

private theorem sawtoothUpper_eq_of_sub_int {a b : ℝ} (k : ℤ) (h : a - b = k) :
    sawtoothUpper a = sawtoothUpper b := by
  rw [show a = b + k by linarith, sawtoothUpper, sawtoothUpper, Int.fract_add_intCast]

private theorem sawtoothUpper_le_sawtoothMajorant (N : ℕ) (y : ℝ) :
    sawtoothUpper y ≤ (sawtoothMajorant N).eval y := by
  by_cases hf : Int.fract y = 0
  · have hy : y = 0 + (⌊y⌋ : ℤ) := by rw [Int.fract] at hf; linarith
    have hper : (sawtoothMajorant N).eval y = 1 / 2 := by
      conv_lhs => rw [hy]
      simpa [mul_one, sawtoothMajorant_eval_zero] using (sawtoothMajorant N).periodic.int_mul ⌊y⌋ 0
    simp [sawtoothUpper, hf, hper]
  · have h := (abs_le.mp (abs_vaalerSawtoothPoly_sub_sawtooth_le N y)).1
    rw [sawtoothMajorant_eval]
    simp only [sawtoothUpper, sawtooth_eq, hf, ↓reduceIte] at h ⊢
    linarith

private theorem sawtoothUpper_of_Ioo {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    sawtoothUpper u = if u ≤ 0 then u + 1 / 2 else u - 1 / 2 := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hf : Int.fract u = u + 1 := by
      rw [← Int.fract_add_one u, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    simp only [sawtoothUpper, hf, hlt.le, show u + 1 ≠ 0 by linarith, ↓reduceIte]
    ring
  · simp [sawtoothUpper]
  · simp [sawtoothUpper, Int.fract_eq_self.mpr ⟨hgt.le, h2⟩, not_le.mpr hgt, ne_of_gt hgt]

private theorem sawtoothUpper_interval_bounds {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (if t ≤ δ then (1 : ℝ) else 0) ≤ δ + sawtoothUpper (t - δ) + sawtoothUpper (-t) ∧
    δ - sawtoothUpper (δ - t) - sawtoothUpper t ≤ (if 0 < t ∧ t < δ then (1 : ℝ) else 0) := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδlt
  on_goal 1 =>
    rw [sawtoothUpper_eq_of_sub_int (-1) (by push_cast; ring : t - 1 - t = _),
      sawtoothUpper_eq_of_sub_int 1 (by push_cast; ring : 1 - t - (-t) = _),
      sawtoothUpper_of_Ioo (by linarith) ht1, sawtoothUpper_of_Ioo (by linarith) (by linarith)]
  on_goal 2 =>
    rw [sawtoothUpper_of_Ioo (by linarith) ht1, sawtoothUpper_of_Ioo (by linarith) (by linarith),
      sawtoothUpper_of_Ioo (by linarith) (by linarith),
      sawtoothUpper_of_Ioo (by linarith) (by linarith)]
  all_goals
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp only [lt_irrefl, false_and]
      split_ifs <;> constructor <;> linarith
    · simp only [htpos, true_and]
      split_ifs <;> constructor <;> linarith

/-- For `α ≤ β ≤ α + 1`, `intervalMajorant N α β` majorizes the periodic indicator of `[α, β]`
everywhere on `ℝ` (including the endpoints `α` and `β`). -/
theorem periodicIntervalIndicator_Icc_le_intervalMajorant (N : ℕ) {α β : ℝ}
    (hαβ : α ≤ β) (hlen : β - α ≤ 1) (x : ℝ) :
    periodicIntervalIndicator (Set.Icc α β) x ≤ (intervalMajorant N α β).eval x := by
  set t := Int.fract (x - α)
  have hiff : (∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc α β) ↔ t ≤ β - α := by
    refine ⟨fun ⟨k, hk1, hk2⟩ => ?_, fun hle => ⟨⌊x - α⌋, by
      have := Int.fract_nonneg (x - α)
      simp only [t, Int.fract] at *
      exact ⟨by linarith, by linarith⟩⟩⟩
    have hle : (k : ℝ) ≤ (⌊x - α⌋ : ℝ) := Int.cast_le.mpr (Int.le_floor.mpr (by linarith))
    simp only [t, Int.fract]
    linarith
  have hbd := (sawtoothUpper_interval_bounds (by linarith) hlen
    (Int.fract_nonneg (x - α)) (Int.fract_lt_one (x - α))).1
  rw [sawtoothUpper_eq_of_sub_int (-⌊x - α⌋) (by simp only [t, Int.fract]; push_cast; ring :
        t - (β - α) - (x - β) = _),
    sawtoothUpper_eq_of_sub_int ⌊x - α⌋ (by simp only [t, Int.fract]; ring :
        -t - (α - x) = _)] at hbd
  rw [intervalMajorant_eval, show periodicIntervalIndicator (Set.Icc α β) x =
    if t ≤ β - α then 1 else 0 by
      simp only [periodicIntervalIndicator]
      split_ifs <;> tauto]
  linarith [sawtoothUpper_le_sawtoothMajorant N (x - β),
    sawtoothUpper_le_sawtoothMajorant N (α - x)]

/-- For `α ≤ β ≤ α + 1`, `intervalMinorant N α β` minorizes the periodic indicator of `(α, β)`
everywhere on `ℝ` (including the endpoints `α` and `β`). -/
theorem intervalMinorant_le_periodicIntervalIndicator_Ioo (N : ℕ) {α β : ℝ}
    (hαβ : α ≤ β) (hlen : β - α ≤ 1) (x : ℝ) :
    (intervalMinorant N α β).eval x ≤ periodicIntervalIndicator (Set.Ioo α β) x := by
  set t := Int.fract (x - α)
  have hiff : (∃ k : ℤ, x - (k : ℝ) ∈ Set.Ioo α β) ↔ 0 < t ∧ t < β - α := by
    refine ⟨fun ⟨k, hk1, hk2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨⌊x - α⌋, by
      simp only [t, Int.fract] at *
      exact ⟨by linarith, by linarith⟩⟩⟩
    have hlo : k ≤ ⌊x - α⌋ := Int.le_floor.mpr (by linarith)
    have hhi : ⌊x - α⌋ < k + 1 := Int.floor_lt.mpr (by rw [Int.cast_add, Int.cast_one]; linarith)
    have hl : (⌊x - α⌋ : ℝ) = k := by exact_mod_cast (by omega : ⌊x - α⌋ = k)
    simp only [t, Int.fract]
    exact ⟨by linarith, by linarith⟩
  have hbd := (sawtoothUpper_interval_bounds (by linarith) hlen
    (Int.fract_nonneg (x - α)) (Int.fract_lt_one (x - α))).2
  rw [sawtoothUpper_eq_of_sub_int ⌊x - α⌋ (by simp only [t, Int.fract]; ring :
        (β - α) - t - (β - x) = _),
    sawtoothUpper_eq_of_sub_int (-⌊x - α⌋) (by simp only [t, Int.fract]; push_cast; ring :
        t - (x - α) = _)] at hbd
  rw [intervalMinorant_eval, show periodicIntervalIndicator (Set.Ioo α β) x =
    if 0 < t ∧ t < β - α then 1 else 0 by
      simp only [periodicIntervalIndicator]
      split_ifs <;> tauto]
  linarith [sawtoothUpper_le_sawtoothMajorant N (β - x),
    sawtoothUpper_le_sawtoothMajorant N (x - α)]

/-! ### Erdős–Turán inequality and Corollary 21 -/

private theorem sum_fin_eq_Icc {β : Type*} [AddCommMonoid β] (N : ℕ) (f : ℕ → β) :
    ∑ k : Fin N, f (k.val + 1) = ∑ r ∈ Icc 1 N, f r := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), show Icc 1 N = Ico 1 (N + 1) from rfl,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => congrArg f (Nat.add_comm k 1)

private theorem sum_fejerKernel_shift_le {ι : Type*} (N : ℕ) (γ : ℝ) (s : Finset ι) (ξ : ι → ℝ) :
    ∑ m ∈ s, periodicFejerKernel N (ξ m - γ) ≤
      (s.card : ℝ) + 2 * ∑ n ∈ Icc 1 N, (1 - (n : ℝ) / ((N : ℝ) + 1)) *
        ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
  simp only [periodicFejerKernel_eq_sum_cos, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← mul_sum]
  rw [add_le_add_iff_left, sum_comm, ← sum_fin_eq_Icc, mul_sum, mul_sum]
  refine sum_le_sum fun k _ => ?_
  set ω : ℝ := k.val + 1
  have hc_nn : 0 ≤ 2 * (1 - ω / ((N : ℝ) + 1)) := by
    rw [mul_nonneg_iff_of_pos_left two_pos, sub_nonneg, div_le_one (by positivity)]
    simp only [ω]
    exact_mod_cast (by omega : k.val + 1 ≤ N + 1)
  have hre : ∑ m ∈ s, Real.cos (2 * π * ω * (ξ m - γ)) =
      ((∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)) * (Real.fourierChar (-(ω * γ)) : ℂ)).re := by
    rw [sum_mul, Complex.re_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, Real.fourierChar_apply,
      Complex.exp_ofReal_mul_I_re]
    exact congrArg Real.cos (by ring)
  rw [show ((k.val + 1 : ℕ) : ℝ) = ω by simp [ω], ← mul_sum, ← mul_assoc, ← mul_assoc, hre]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  simpa [norm_mul] using
    Complex.re_le_norm ((∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)) * Real.fourierChar (-(ω * γ)))

private theorem abs_sum_vaaler_shift_sub_le {ι : Type*} (N : ℕ) (α β : ℝ)
    (s : Finset ι) (ξ : ι → ℝ) :
    |∑ m ∈ s, ((vaalerSawtoothPoly N).eval (ξ m - β) -
        (vaalerSawtoothPoly N).eval (ξ m - α))| ≤
      2 * ∑ n ∈ Icc 1 N, (|Real.sin (π * (n : ℝ) * (β - α))| / (π * (n : ℝ))) *
        vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) *
        ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
  simp only [vaalerSawtoothPoly_eval, neg_sub_neg, ← sum_sub_distrib, ← mul_sub]
  rw [sum_comm, ← sum_fin_eq_Icc, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  set ω : ℝ := k.val + 1
  have hc_nn : 0 ≤ vaalerJHat (ω / ((N : ℝ) + 1)) / (π * ω) :=
    div_nonneg (vaalerJHat_nonneg _) (by positivity)
  rw [show ((k.val + 1 : ℕ) : ℝ) = ω by simp [ω], ← mul_sum, abs_mul, abs_of_nonneg hc_nn]
  have him : ∑ m ∈ s, (Real.sin (2 * π * ω * (ξ m - α)) - Real.sin (2 * π * ω * (ξ m - β))) =
      ((∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)) *
        ((Real.fourierChar (-(ω * α)) : ℂ) - (Real.fourierChar (-(ω * β)) : ℂ))).im := by
    rw [sum_mul, Complex.im_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sub (Real.fourierChar (ω * ξ m) : ℂ), ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Complex.sub_im,
      Real.fourierChar_apply, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im]
    congr 1 <;> exact congrArg Real.sin (by ring)
  have hchord : ‖(Real.fourierChar (-(ω * α)) : ℂ) - (Real.fourierChar (-(ω * β)) : ℂ)‖ =
      2 * |Real.sin (π * ω * (β - α))| := by
    have hfac : (Real.fourierChar (-(ω * α)) : ℂ) - (Real.fourierChar (-(ω * β)) : ℂ) =
        (Real.fourierChar (-(ω * β)) : ℂ) * ((Real.fourierChar (ω * (β - α)) : ℂ) - 1) := by
      rw [mul_sub, mul_one, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 3
      ring
    rw [hfac, norm_mul, Circle.norm_coe, one_mul, Real.fourierChar_apply,
      mul_comm (↑(2 * π * (ω * (β - α))) : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
      show 2 * π * (ω * (β - α)) / 2 = π * ω * (β - α) by ring]
  rw [him]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hc_nn).trans_eq ?_
  rw [norm_mul, hchord]
  ring

/-- Vaaler's weighted Erdős–Turán discrepancy inequality ([Vaaler1985], Theorem 20, eq. (8.3),
p. 213). Stated uniformly for any function `f : ℝ → ℝ` sandwiched between the open and closed
`1`-periodic indicators of `(α, β)` and `[α, β]`—covering in particular the normalized indicator
`(periodicIntervalIndicator (Set.Ioo α β) + periodicIntervalIndicator (Set.Icc α β)) / 2` from
[Vaaler1985], eq. (8.1), as well as open, half-open, and closed intervals—and for all `N : ℕ` and
`α ≤ β ≤ α + 1`. -/
theorem abs_sum_interval_discrepancy_le {ι : Type*} (N : ℕ) {α β : ℝ}
    (hαβ : α ≤ β) (hlen : β - α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x, periodicIntervalIndicator (Set.Ioo α β) x ≤ f x ∧
      f x ≤ periodicIntervalIndicator (Set.Icc α β) x)
    (s : Finset ι) (ξ : ι → ℝ) :
    |∑ m ∈ s, (f (ξ m) - (β - α))| ≤
      ((N : ℝ) + 1)⁻¹ * ((s.card : ℝ) +
        2 * ∑ n ∈ Icc 1 N, (1 - (n : ℝ) / ((N : ℝ) + 1)) *
          ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖) +
      2 * ∑ n ∈ Icc 1 N, (|Real.sin (π * (n : ℝ) * (β - α))| / (π * (n : ℝ))) *
        vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) *
        ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
  have h1 := sum_le_sum fun m (_ : m ∈ s) => show f (ξ m) - (β - α) ≤
      ((vaalerSawtoothPoly N).eval (ξ m - β) - (vaalerSawtoothPoly N).eval (ξ m - α)) +
      (1 / (2 * (N : ℝ) + 2)) *
        (periodicFejerKernel N (ξ m - β) + periodicFejerKernel N (ξ m - α)) by
    have h := (hf (ξ m)).2.trans (periodicIntervalIndicator_Icc_le_intervalMajorant N hαβ hlen _)
    rw [intervalMajorant_eval, sawtoothMajorant_eval, sawtoothMajorant_eval,
      show α - ξ m = -(ξ m - α) by ring, vaalerSawtoothPoly_neg, periodicFejerKernel_neg] at h
    linarith
  have h2 := sum_le_sum fun m (_ : m ∈ s) => show
      ((vaalerSawtoothPoly N).eval (ξ m - β) - (vaalerSawtoothPoly N).eval (ξ m - α)) -
      (1 / (2 * (N : ℝ) + 2)) *
        (periodicFejerKernel N (ξ m - β) + periodicFejerKernel N (ξ m - α)) ≤
      f (ξ m) - (β - α) by
    have h := (intervalMinorant_le_periodicIntervalIndicator_Ioo N hαβ hlen _).trans (hf (ξ m)).1
    rw [intervalMinorant_eval, sawtoothMajorant_eval, sawtoothMajorant_eval,
      show β - ξ m = -(ξ m - β) by ring, vaalerSawtoothPoly_neg, periodicFejerKernel_neg] at h
    linarith
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at h1
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib] at h2
  have hk_bd := mul_le_mul_of_nonneg_left
    (add_le_add (sum_fejerKernel_shift_le N β s ξ) (sum_fejerKernel_shift_le N α s ξ))
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ) + 2))
  rw [show ∀ B : ℝ, (1 / (2 * (N : ℝ) + 2)) * (B + B) = ((N : ℝ) + 1)⁻¹ * B from fun B => by
    have hM : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hM]
    ring] at hk_bd
  have hv_bd := abs_le.mp (abs_sum_vaaler_shift_sub_le N α β s ξ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Simplified Erdős–Turán inequality ([Vaaler1985], §8, p. 214, after eq. (8.4)), obtained from
`abs_sum_interval_discrepancy_le` by bounding `1 - n / (N + 1) ≤ 1`, `vaalerJHat ≤ 1`, and
`|sin| ≤ 1`. -/
theorem erdos_turan_le {ι : Type*} (N : ℕ) {α β : ℝ}
    (hαβ : α ≤ β) (hlen : β - α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x, periodicIntervalIndicator (Set.Ioo α β) x ≤ f x ∧
      f x ≤ periodicIntervalIndicator (Set.Icc α β) x)
    (s : Finset ι) (ξ : ι → ℝ) :
    |∑ m ∈ s, (f (ξ m) - (β - α))| ≤
      (s.card : ℝ) / ((N : ℝ) + 1) +
      2 * ∑ n ∈ Icc 1 N, (1 / (π * (n : ℝ)) + 1 / ((N : ℝ) + 1)) *
        ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
  refine (abs_sum_interval_discrepancy_le N hαβ hlen hf s ξ).trans ?_
  rw [mul_add, ← div_eq_inv_mul, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc, mul_comm ((N : ℝ) + 1)⁻¹ 2, mul_assoc, ← mul_add, mul_sum, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) two_pos.le
  have h1 : 1 - (n : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) / ((N : ℝ) + 1) by positivity]
  have h2 : |Real.sin (π * (n : ℝ) * (β - α))| / (π * (n : ℝ)) *
      vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) ≤ (π * (n : ℝ))⁻¹ :=
    (mul_le_of_le_one_right (by positivity) (vaalerJHat_le_one _)).trans
      (by rw [← one_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
  have hM : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
  rw [← mul_assoc, ← add_mul, one_div (π * (n : ℝ)), one_div ((N : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- Exponential-sum lower bound for sequences avoiding a neighborhood of `0` modulo `1`
([Vaaler1985], Corollary 21, eq. (8.5), p. 214): if `X ≥ 2` and every `ξ m` (`m ∈ s`) satisfies
`X⁻¹ ≤ dist (ξ m : UnitAddCircle) 0`, then
`s.card ≤ 6 * ∑ n ∈ Icc 1 ⌊X⌋₊, ‖∑ m ∈ s, Real.fourierChar (n * ξ m)‖`. -/
theorem card_le_six_mul_sum_fourierChar_of_dist_ge {ι : Type*} {X : ℝ} (hX : 2 ≤ X)
    (s : Finset ι) (ξ : ι → ℝ) (hdist : ∀ m ∈ s, X⁻¹ ≤ dist (ξ m : UnitAddCircle) 0) :
    (s.card : ℝ) ≤
      6 * ∑ n ∈ Icc 1 ⌊X⌋₊, ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
  have hXpos : 0 < X := by linarith
  have hXinv : 0 < X⁻¹ := inv_pos.mpr hXpos
  set N : ℕ := ⌊X⌋₊
  have hlen : X⁻¹ - (-X⁻¹) ≤ 1 := by
    linarith [show X⁻¹ ≤ 1 / 2 by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hX]
  have hzero (m : ι) (hm : m ∈ s) :
      periodicIntervalIndicator (Set.Ioo (-X⁻¹) X⁻¹) (ξ m) = 0 := by
    simp only [periodicIntervalIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨k, hk1, hk2⟩
    have hnorm : X⁻¹ ≤ ‖(ξ m : UnitAddCircle)‖ :=
      dist_zero_right (ξ m : UnitAddCircle) ▸ hdist m hm
    have hd := QuotientAddGroup.le_norm_iff.mp hnorm (ξ m - k) (by
      rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, ← zsmul_one k, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, neg_zero, add_zero])
    linarith [abs_lt.mpr ⟨hk1, hk2⟩, Real.norm_eq_abs (ξ m - k) ▸ hd]
  have hbd := abs_sum_interval_discrepancy_le N (α := -X⁻¹) (β := X⁻¹) (by linarith) hlen
    (fun x => ⟨le_rfl, by
      simp only [periodicIntervalIndicator]
      split_ifs with h1 h2
      · rfl
      · exact (h2 (h1.imp fun _ hk => ⟨hk.1.le, hk.2.le⟩)).elim
      · norm_num
      · rfl⟩) s ξ
  have hlhs : |∑ m ∈ s, (periodicIntervalIndicator (Set.Ioo (-X⁻¹) X⁻¹) (ξ m) - (X⁻¹ - -X⁻¹))| =
      2 * (s.card : ℝ) * X⁻¹ := by
    rw [sum_congr rfl fun m hm => by rw [hzero m hm], sum_const, nsmul_eq_mul,
      show (s.card : ℝ) * (0 - (X⁻¹ - -X⁻¹)) = -(2 * (s.card : ℝ) * X⁻¹) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hNinv : ((N : ℝ) + 1)⁻¹ ≤ X⁻¹ := inv_anti₀ hXpos (Nat.lt_floor_add_one X).le
  refine le_of_mul_le_mul_right ?_ hXinv
  have hrhs : 2 * (s.card : ℝ) * X⁻¹ ≤ (s.card : ℝ) * X⁻¹ + 6 * X⁻¹ *
        ∑ n ∈ Icc 1 N, ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
    refine (hlhs ▸ hbd).trans ?_
    rw [mul_add, ← mul_assoc, mul_comm ((N : ℝ) + 1)⁻¹ 2, mul_assoc, add_assoc]
    refine add_le_add (by nlinarith [show (0 : ℝ) ≤ s.card from Nat.cast_nonneg _]) ?_
    rw [← mul_add, mul_sum, ← sum_add_distrib, show (6 : ℝ) * X⁻¹ = 2 * (3 * X⁻¹) by ring,
      mul_assoc, mul_sum (a := 3 * X⁻¹)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) two_pos.le
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hsin : |Real.sin (π * (n : ℝ) * (X⁻¹ - -X⁻¹))| / (π * (n : ℝ)) ≤ 2 * X⁻¹ := by
      rw [div_le_iff₀ (by positivity : 0 < π * (n : ℝ))]
      have habs : |Real.sin (π * (n : ℝ) * (X⁻¹ - -X⁻¹))| ≤ π * (n : ℝ) * (X⁻¹ - -X⁻¹) :=
        Real.abs_sin_le_abs.trans_eq
          (abs_of_nonneg (mul_nonneg (by positivity) (by linarith)))
      linarith
    have h2 := (mul_le_of_le_one_right (by positivity)
      (vaalerJHat_le_one ((n : ℝ) / ((N : ℝ) + 1)))).trans hsin
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) / ((N : ℝ) + 1) by positivity,
        show (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ by positivity]) (norm_nonneg _)
  linarith

/-! ### Checked boundary and concrete witnesses -/

-- Non-vacuity and integral gap `1 / (N + 1)` at `N = 1`, `α = 1 / 4`, `β = 3 / 4`.
private example :
    (∫ x in (0 : ℝ)..1, (intervalMajorant 1 (1 / 4) (3 / 4)).eval x = 1) ∧
    (∫ x in (0 : ℝ)..1, (intervalMinorant 1 (1 / 4) (3 / 4)).eval x = 0) ∧
    (intervalMinorant 1 (1 / 4) (3 / 4)).eval (1 / 4) ≤ 0 ∧
    1 ≤ (intervalMajorant 1 (1 / 4) (3 / 4)).eval (1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (intervalMajorant 1 (1 / 4) (3 / 4)).intervalIntegral_eval 0
    norm_num [intervalMajorant_constTerm] at h ⊢
    exact h
  · have h := (intervalMinorant 1 (1 / 4) (3 / 4)).intervalIntegral_eval 0
    norm_num [intervalMinorant_constTerm] at h ⊢
    exact h
  · refine (intervalMinorant_le_periodicIntervalIndicator_Ioo 1 (α := 1 / 4) (β := 3 / 4)
      (by norm_num) (by norm_num) (1 / 4)).trans_eq ?_
    simp only [periodicIntervalIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨k, hk1, hk2⟩
    have : (k : ℤ) < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    omega
  · refine Eq.trans_le (Eq.symm ?_) (periodicIntervalIndicator_Icc_le_intervalMajorant 1
      (α := 1 / 4) (β := 3 / 4) (by norm_num) (by norm_num) (1 / 4))
    simp only [periodicIntervalIndicator, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact ⟨0, by norm_num, by norm_num⟩

-- Boundary case `β - α = 1` at `N = 0`.
private example :
    (intervalMinorant 0 0 1).eval 0 = 0 ∧ (intervalMajorant 0 0 1).eval 0 = 2 := by
  have h1 : (sawtoothMajorant 0).eval 1 = 1 / 2 := by
    simpa [sawtoothMajorant_eval_zero] using (sawtoothMajorant 0).periodic 0
  have hm1 : (sawtoothMajorant 0).eval (-1) = 1 / 2 := by
    simpa [sawtoothMajorant_eval_zero] using ((sawtoothMajorant 0).periodic (-1)).symm
  simp [intervalMinorant_eval, intervalMajorant_eval, sawtoothMajorant_eval_zero, h1, hm1]
  norm_num

-- Concrete non-trivial witness at `X = 2`, `ξ 0 = 1 / 2` for Corollary 21.
private example :
    ((({0} : Finset (Fin 1)).card : ℝ) ≤
      6 * ∑ n ∈ Icc 1 ⌊(2 : ℝ)⌋₊,
        ‖∑ _m ∈ ({0} : Finset (Fin 1)), (Real.fourierChar ((n : ℝ) * (1 / 2 : ℝ)) : ℂ)‖) :=
  card_le_six_mul_sum_fourierChar_of_dist_ge (le_refl 2) {0} (fun _ => 1 / 2) fun _ _ => by
    rw [dist_zero_right, QuotientAddGroup.le_norm_iff]
    intro y hy
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hy)
    simp only [zsmul_eq_mul, mul_one] at hk
    rw [Real.norm_eq_abs]
    rcases le_or_gt k 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [abs_of_nonpos (by linarith)]
      linarith

end Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler
