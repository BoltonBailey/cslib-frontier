/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BeurlingSelbergVaaler.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Vaaler's Extremal Trigonometric Polynomials for the Sawtooth Function

Formalizes the `1`-periodic sawtooth function `sawtooth`, Vaaler's polynomial `vaalerSawtoothPoly`,
and his extremal majorant `sawtoothMajorant`, proving the pointwise error bound, `L¹` extremality,
and uniqueness characterization of [Vaaler1985], Theorem 18 (pp. 210–211).

## Main definitions

* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.sawtooth`: normalized `1`-periodic sawtooth
  ([Vaaler1985], eq. (6.6), p. 206).
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.vaalerSawtoothPoly` and `sawtoothMajorant`:
  Vaaler's degree-`≤ N` polynomial `ψ * j_N` and extremal majorant `ψ * j_N + (2 N + 2)⁻¹ k_N`.

## Main results

* `vaalerSawtoothPoly_eval_complex`: complex exponential representation of `vaalerSawtoothPoly`.
* `abs_vaalerSawtoothPoly_sub_sawtooth_le`: pointwise error bound ([Vaaler1985], eq. (7.14)).
* `le_intervalIntegral_of_sawtooth_le` and `sawtooth_majorant_eq_iff`: `L¹` extremality and
  pointwise uniqueness of `sawtoothMajorant N` ([Vaaler1985], eq. (7.16)).

## References

* [J. D. Vaaler, *Some extremal functions in Fourier analysis*][Vaaler1985]
-/

public section

namespace Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

open scoped BigOperators
open Finset Real

/-! ### Private root-of-unity grid sums and Fejér grid properties -/

private theorem fourierChar_nat_mul (r : ℕ) (t : ℝ) :
    (Real.fourierChar ((r : ℝ) * t) : ℂ) = (Real.fourierChar t : ℂ) ^ r := by
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

private theorem fourierChar_grid_pow (N n : ℕ) :
    (Real.fourierChar ((n : ℝ) / ((N : ℝ) + 1)) : ℂ) ^ (N + 1) = 1 := by
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [← fourierChar_nat_mul,
    show ((N + 1 : ℕ) : ℝ) * ((n : ℝ) / ((N : ℝ) + 1)) = (n : ℕ) by
      push_cast
      field_simp [hM],
    Real.fourierChar_apply, Complex.exp_ofReal_mul_I,
    show 2 * π * (n : ℝ) = 0 + (n : ℕ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  simp

private theorem sin_grid_angle_ne_zero {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    Real.sin (π * (n : ℝ) / ((N : ℝ) + 1)) ≠ 0 := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hM]
  nlinarith [Real.pi_pos, (by exact_mod_cast hnN : (n : ℝ) ≤ N)]

private theorem sum_grid_fourierChar_zero {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ r ∈ Icc 1 N, (Real.fourierChar ((r : ℝ) * ((n : ℝ) / ((N : ℝ) + 1))) : ℂ) = -1 := by
  set w : ℂ := (Real.fourierChar ((n : ℝ) / ((N : ℝ) + 1)) : ℂ)
  have hw1 : w ≠ 1 := fun h => by
    have hre := congrArg Complex.re h
    simp only [w, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    rw [show 2 * π * ((n : ℝ) / ((N : ℝ) + 1)) = 2 * (π * (n : ℝ) / ((N : ℝ) + 1)) by ring,
      Real.cos_two_mul'] at hre
    exact sin_grid_angle_ne_zero hn1 hnN
      (by nlinarith [Real.sin_sq_add_cos_sq (π * (n : ℝ) / ((N : ℝ) + 1))])
  have hgeom : ∑ r ∈ range (N + 1), w ^ r = 0 :=
    mul_right_cancel₀ (sub_ne_zero.mpr hw1)
      (by rw [geom_sum_mul, fourierChar_grid_pow N n, sub_self, zero_mul])
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos N), pow_zero,
    show Ico 1 (N + 1) = Icc 1 N from rfl] at hgeom
  simp only [fourierChar_nat_mul]
  exact eq_neg_of_add_eq_zero_right hgeom

private theorem sum_grid_mul_fourierChar {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ r ∈ Icc 1 N, (r : ℂ) * (Real.fourierChar ((r : ℝ) * ((n : ℝ) / ((N : ℝ) + 1))) : ℂ) =
      ((((N : ℝ) + 1) * (-1 / 2) : ℝ) : ℂ) +
        ((((N : ℝ) + 1) * (-Real.cot (π * (n : ℝ) / ((N : ℝ) + 1)) / 2) : ℝ) : ℂ) * Complex.I := by
  set α : ℝ := π * (n : ℝ) / ((N : ℝ) + 1)
  set w : ℂ := (Real.fourierChar ((n : ℝ) / ((N : ℝ) + 1)) : ℂ)
  have hsin : Real.sin α ≠ 0 := sin_grid_angle_ne_zero hn1 hnN
  have htele (K : ℕ) : (∑ r ∈ Icc 1 K, (r : ℂ) * w ^ r) * (1 - w) =
      (∑ r ∈ Icc 1 K, w ^ r) - (K : ℂ) * w ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        add_mul, ih]
      push_cast
      ring
  set c : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-(Real.cos α / Real.sin α) / 2 : ℝ) : ℂ) * Complex.I
  have hinv : (1 - w) * c = -1 := by
    have harg : 2 * π * ((n : ℝ) / ((N : ℝ) + 1)) = 2 * α := by
      simp only [α]
      ring
    apply Complex.ext <;>
      simp only [c, w, Real.fourierChar_apply, harg, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_two_mul', Real.sin_two_mul]
    · field_simp [hsin]
      linear_combination -Real.sin α * Real.sin_sq_add_cos_sq α
    · field_simp [hsin]
      linear_combination Real.cos α * Real.sin_sq_add_cos_sq α
  have hmul := htele N
  rw [show ∑ r ∈ Icc 1 N, w ^ r = -1 by
      simpa only [fourierChar_nat_mul] using sum_grid_fourierChar_zero hn1 hnN,
    fourierChar_grid_pow N n, mul_one] at hmul
  have hres : ∑ r ∈ Icc 1 N, (r : ℂ) * w ^ r = -((-1 - (N : ℂ)) * c) := by
    linear_combination -c * hmul + (∑ r ∈ Icc 1 N, (r : ℂ) * w ^ r) * hinv
  simp only [fourierChar_nat_mul]
  rw [show (∑ r ∈ Icc 1 N, (r : ℂ) * w ^ r) = -((-1 - (N : ℂ)) * c) from hres,
    Real.cot_eq_cos_div_sin]
  dsimp only [c]
  push_cast
  ring

private theorem sum_grid_centered (N : ℕ) :
    ∑ r ∈ Icc 1 N, ((r : ℝ) / ((N : ℝ) + 1) - 1 / 2) = 0 := by
  have hid : (∑ r ∈ Icc 1 N, (r : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) + 1) := by
    rw [show Icc 1 N = Ico 1 (N + 1) from rfl, ← add_zero (∑ r ∈ Ico 1 (N + 1), (r : ℝ)),
      ← Nat.cast_zero, add_comm, ← sum_range_eq_add_Ico _ (Nat.succ_pos N), ← Nat.cast_sum]
    exact_mod_cast (by simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two (N + 1))
  rw [sum_sub_distrib, ← sum_div, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hM]
  linarith

private theorem sum_grid_cos_sin {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (∑ r ∈ Icc 1 N, Real.cos (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) = -1) ∧
    (∑ r ∈ Icc 1 N, Real.sin (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) = 0) ∧
    (∑ r ∈ Icc 1 N, (r : ℝ) * Real.cos (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) =
      -((N : ℝ) + 1) / 2) ∧
    (∑ r ∈ Icc 1 N, (r : ℝ) * Real.sin (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) =
      -((N : ℝ) + 1) * Real.cot (π * (n : ℝ) / ((N : ℝ) + 1)) / 2) := by
  have harg (r : ℕ) : 2 * π * ((r : ℝ) * ((n : ℝ) / ((N : ℝ) + 1))) =
      2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1)) := by ring
  have h0 := sum_grid_fourierChar_zero hn1 hnN
  have h1 := sum_grid_mul_fourierChar hn1 hnN
  refine ⟨by simpa only [Complex.re_sum, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, harg,
        Complex.neg_re, Complex.one_re] using congrArg Complex.re h0,
    by simpa only [Complex.im_sum, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_im, harg,
        Complex.neg_im, Complex.one_im, neg_zero] using congrArg Complex.im h0,
    ?_, ?_⟩
  · have hr := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, harg, mul_zero, zero_mul, mul_one,
      sub_zero, add_zero] at hr
    linarith
  · have hi := congrArg Complex.im h1
    simp only [Complex.im_sum, Complex.mul_im, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.fourierChar_apply, Complex.exp_ofReal_mul_I_im, harg, mul_zero, zero_mul, mul_one,
      add_zero, zero_add] at hi
    linarith

private theorem sum_grid_eval {N : ℕ} (p : RealTrigPoly N) :
    p.eval 0 + ∑ r ∈ Icc 1 N, p.eval ((r : ℝ) / ((N : ℝ) + 1)) = ((N : ℝ) + 1) * p.constTerm := by
  simp only [RealTrigPoly.eval_eq, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
    add_zero, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have htail : ∑ k : Fin N, p.cosCoeff k +
      (∑ r ∈ Icc 1 N, ∑ k : Fin N, p.cosCoeff k *
          Real.cos (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) +
        ∑ r ∈ Icc 1 N, ∑ k : Fin N, p.sinCoeff k *
          Real.sin (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / ((N : ℝ) + 1)))) = 0 := by
    rw [sum_comm, sum_comm (s := Icc 1 N), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun k _ => ?_
    have hcs := sum_grid_cos_sin (N := N) (n := k.val + 1) (by omega) k.isLt
    simp only [Nat.cast_add, Nat.cast_one] at hcs
    rw [← mul_sum, ← mul_sum, hcs.1, hcs.2.1]
    ring
  linarith

private theorem differentiable_periodicFejerKernel (N : ℕ) :
    Differentiable ℝ (periodicFejerKernel N) := by
  have hfk : periodicFejerKernel N = (fejerPoly N).eval := funext fun z => (eval_fejerPoly N z).symm
  exact hfk ▸ (fejerPoly N).differentiable

private theorem periodicFejerKernel_grid_eq_zero {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    periodicFejerKernel N ((r : ℝ) / ((N : ℝ) + 1)) = 0 := by
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  have h := periodicFejerKernel_mul_sq_sin N ((r : ℝ) / ((N : ℝ) + 1))
  rw [show π * ((N : ℝ) + 1) * ((r : ℝ) / ((N : ℝ) + 1)) = (r : ℕ) * π by field_simp [hM],
    Real.sin_nat_mul_pi, zero_pow two_ne_zero, zero_div, ← mul_div_assoc] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (sin_grid_angle_ne_zero hr1 hrN))

private theorem periodicFejerKernel_grid_sub {N r s : ℕ} (hr : r ≤ N) (hs : s ≤ N) :
    periodicFejerKernel N (((s : ℝ) - (r : ℝ)) / ((N : ℝ) + 1)) =
      if r = s then (N : ℝ) + 1 else 0 := by
  split_ifs with h
  · simp [h, periodicFejerKernel_zero]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [← Nat.cast_sub hlt.le]
      exact periodicFejerKernel_grid_eq_zero (by omega) (by omega)
    · rw [show ((s : ℝ) - (r : ℝ)) / ((N : ℝ) + 1) = -(((r - s : ℕ) : ℝ) / ((N : ℝ) + 1)) by
        rw [Nat.cast_sub hgt.le]; ring, periodicFejerKernel_neg]
      exact periodicFejerKernel_grid_eq_zero (by omega) (by omega)

private theorem deriv_periodicFejerKernel_grid_sub {N r s : ℕ} (hr : r ≤ N) (hs : s ≤ N) :
    deriv (periodicFejerKernel N) (((s : ℝ) - (r : ℝ)) / ((N : ℝ) + 1)) = 0 := by
  rcases eq_or_ne r s with rfl | hne
  · have h1 := (differentiable_periodicFejerKernel N (-0)).hasDerivAt.comp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ))
    simp only [neg_zero, Function.comp_def, mul_neg_one] at h1
    rw [show (fun t => periodicFejerKernel N (-t)) = periodicFejerKernel N from
      funext (periodicFejerKernel_neg N)] at h1
    rw [sub_self, zero_div]
    linarith [h1.unique (differentiable_periodicFejerKernel N 0).hasDerivAt]
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [periodicFejerKernel_grid_sub hr hs, ite_eq_right_iff.mpr fun h => absurd h hne]
    exact periodicFejerKernel_nonneg N y

/-! ### Normalized sawtooth function and Vaaler's polynomial -/

/-- The normalized `1`-periodic sawtooth function ([Vaaler1985], eq. (6.6), p. 206):
`sawtooth x = x - ⌊x⌋ - 1/2` for `x ∉ ℤ`, and `sawtooth x = 0` for `x ∈ ℤ`. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
  if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

/-- Unfolding equation for `sawtooth`. -/
theorem sawtooth_eq (x : ℝ) :
    sawtooth x = if Int.fract x = 0 then 0 else Int.fract x - 1 / 2 := by
  rfl

/-- `sawtooth` is `1`-periodic. -/
theorem sawtooth_periodic : Function.Periodic sawtooth 1 := fun x => by
  simp only [sawtooth, Int.fract_add_one]

/-- `sawtooth` is odd. -/
theorem sawtooth_neg (x : ℝ) : sawtooth (-x) = -sawtooth x := by
  unfold sawtooth
  by_cases h : Int.fract x = 0
  · have hx : x = (⌊x⌋ : ℝ) := by rw [Int.fract] at h; linarith
    have hn : Int.fract (-x) = 0 := by rw [hx, ← Int.cast_neg, Int.fract_intCast]
    simp [h, hn]
  · rw [Int.fract_neg h]
    simp only [h, show 1 - Int.fract x ≠ 0 by linarith [Int.fract_lt_one x], ↓reduceIte]
    ring

private theorem sawtooth_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sawtooth x = x - 1 / 2 := by
  simp [sawtooth, Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩, ne_of_gt hx0]

private theorem intervalIntegrable_sawtooth_Icc :
    IntervalIntegrable sawtooth MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2) := by
  have h1 : IntervalIntegrable sawtooth MeasureTheory.volume (-1 / 2 : ℝ) 0 := by
    refine ((by fun_prop : Continuous fun x : ℝ => x + 1 / 2).intervalIntegrable _ _).congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      (by simp [MeasureTheory.ae_iff] :
        ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.uIoc (-1 / 2 : ℝ) 0), x ≠ 0)] with x hx hx0
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hx
    rw [← sawtooth_periodic x, sawtooth_of_Ioo (by linarith [hx.1])
      (by linarith [lt_of_le_of_ne hx.2 hx0])]
    ring
  refine h1.trans <|
    ((by fun_prop : Continuous fun x : ℝ => x - 1 / 2).intervalIntegrable _ _).congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  exact (sawtooth_of_Ioo hx.1 (by linarith [hx.2])).symm

/-- The integral of `sawtooth` over any unit interval `[a, a + 1]` is `0`. -/
theorem intervalIntegral_sawtooth (a : ℝ) : ∫ x in a..(a + 1), sawtooth x = 0 := by
  have h01 : ∫ x in (0 : ℝ)..1, sawtooth x = 0 := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 → sawtooth x = x - 1 / 2 := by
      filter_upwards [show ∀ᵐ x ∂MeasureTheory.volume, x ≠ (1 : ℝ) by
        simp [MeasureTheory.ae_iff]] with x hx1 hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact sawtooth_of_Ioo hx.1 (lt_of_le_of_ne hx.2 hx1)
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t * t / 2 - t / 2)
        (fun x _ => ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub
          ((hasDerivAt_id' x).div_const 2)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun x : ℝ => x - 1 / 2).intervalIntegrable _ _)]
    norm_num
  exact (sawtooth_periodic.intervalIntegral_add_eq a 0).trans (by rwa [zero_add])

/-- Vaaler's degree-`≤ N` real trigonometric polynomial `ψ * j_N` ([Vaaler1985], Theorem 18,
p. 210): `- ∑_{n=1}^N (Ĵ(n / (N + 1)) / (π n)) * sin (2 π n x)`. -/
noncomputable def vaalerSawtoothPoly (N : ℕ) : RealTrigPoly N where
  constTerm := 0
  cosCoeff := 0
  sinCoeff k := -(vaalerJHat ((k.val + 1 : ℝ) / ((N : ℝ) + 1)) / (π * (k.val + 1 : ℝ)))

/-- Vaaler's extremal degree-`≤ N` majorant `ψ * j_N + (2 N + 2)⁻¹ k_N` of `sawtooth`
([Vaaler1985], Theorem 18, p. 210). -/
noncomputable def sawtoothMajorant (N : ℕ) : RealTrigPoly N :=
  (vaalerSawtoothPoly N).add ((fejerPoly N).smul (1 / (2 * (N : ℝ) + 2)))

/-- Unfolding equation for `(vaalerSawtoothPoly N).eval`. -/
theorem vaalerSawtoothPoly_eval (N : ℕ) (x : ℝ) :
    (vaalerSawtoothPoly N).eval x =
      -∑ k : Fin N, (vaalerJHat ((k.val + 1 : ℝ) / ((N : ℝ) + 1)) /
        (π * (k.val + 1 : ℝ))) * Real.sin (2 * π * (k.val + 1 : ℝ) * x) := by
  simp only [vaalerSawtoothPoly, RealTrigPoly.eval_eq, Pi.zero_apply, zero_mul, zero_add, neg_mul,
    sum_neg_distrib]

/-- `vaalerSawtoothPoly N` is odd. -/
theorem vaalerSawtoothPoly_neg (N : ℕ) (x : ℝ) :
    (vaalerSawtoothPoly N).eval (-x) = -(vaalerSawtoothPoly N).eval x := by
  simp [vaalerSawtoothPoly_eval, mul_neg, Real.sin_neg]

private theorem sum_Icc_neg_erase_zero (N : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ (Icc (-(N : ℤ)) N).erase 0, f n =
      ∑ k : Fin N, (f ((k.val : ℤ) + 1) + f (-((k.val : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : (Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)).erase 0 =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) ((Icc (-(N : ℤ)) N).erase 0)) := by
      ext n
      simp only [mem_erase, mem_Icc, mem_insert]
      omega
    rw [hset, sum_insert (by simp; omega), sum_insert (by simp), ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

/-- Complex exponential form of `vaalerSawtoothPoly`, matching the displayed formula in
[Vaaler1985], Theorem 18, p. 210:
`∑_{n=-N, n≠0}^N (-2 π i n)⁻¹ Ĵ(n / (N + 1)) e(n x)`. -/
theorem vaalerSawtoothPoly_eval_complex (N : ℕ) (x : ℝ) :
    ((vaalerSawtoothPoly N).eval x : ℂ) =
      ∑ n ∈ (Icc (-(N : ℤ)) N).erase 0,
        (-2 * (π : ℂ) * Complex.I * (n : ℂ))⁻¹ *
          (vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) : ℂ) *
          (Real.fourierChar ((n : ℝ) * x) : ℂ) := by
  rw [sum_Icc_neg_erase_zero, vaalerSawtoothPoly_eval, Complex.ofReal_neg, Complex.ofReal_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  set m : ℝ := (k.val : ℝ) + 1
  have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcast : (((k.val : ℤ) + 1 : ℤ) : ℝ) = m := by simp only [m]; push_cast; rfl
  have hcastC : (((k.val : ℤ) + 1 : ℤ) : ℂ) = (m : ℂ) := by simp only [m]; push_cast; rfl
  simp only [Int.cast_neg, hcast, hcastC, neg_div, vaalerJHat_neg, neg_mul,
    Real.fourierChar_apply, Complex.exp_ofReal_mul_I]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_div, ← mul_assoc]
  field_simp [hm, hpi, Complex.I_ne_zero]
  ring

/-- Evaluation of `sawtoothMajorant N`. -/
theorem sawtoothMajorant_eval (N : ℕ) (x : ℝ) :
    (sawtoothMajorant N).eval x =
      (vaalerSawtoothPoly N).eval x + (1 / (2 * (N : ℝ) + 2)) * periodicFejerKernel N x := by
  simp only [sawtoothMajorant, RealTrigPoly.eval_add, RealTrigPoly.eval_smul, eval_fejerPoly]

/-- The constant term (unit-interval integral) of `sawtoothMajorant N` is `1 / (2 N + 2)`. -/
theorem sawtoothMajorant_constTerm (N : ℕ) :
    (sawtoothMajorant N).constTerm = 1 / (2 * (N : ℝ) + 2) := by
  simp [sawtoothMajorant, RealTrigPoly.add, RealTrigPoly.smul, vaalerSawtoothPoly, fejerPoly]

/-- At `x = 0`, `(sawtoothMajorant N).eval 0 = 1 / 2`. -/
theorem sawtoothMajorant_eval_zero (N : ℕ) : (sawtoothMajorant N).eval 0 = 1 / 2 := by
  rw [sawtoothMajorant_eval, vaalerSawtoothPoly_eval, periodicFejerKernel_zero]
  simp only [mul_zero, Real.sin_zero, sum_const_zero, neg_zero, zero_add]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hM]

/-! #### Hermite interpolation and pointwise majorization of `sawtooth` -/

private theorem lagrange_fejer_sum (N : ℕ) (x : ℝ) :
    ∑ r ∈ Icc 1 N, ((r : ℝ) / ((N : ℝ) + 1) - 1 / 2) *
        (periodicFejerKernel N (x - (r : ℝ) / ((N : ℝ) + 1)) / ((N : ℝ) + 1)) =
      -∑ k : Fin N, (1 - (k.val + 1 : ℝ) / ((N : ℝ) + 1)) *
        Real.cot (π * (k.val + 1 : ℝ) / ((N : ℝ) + 1)) / ((N : ℝ) + 1) *
        Real.sin (2 * π * (k.val + 1 : ℝ) * x) := by
  set M : ℝ := (N : ℝ) + 1
  have hM : M ≠ 0 := by positivity
  have hrow (r : ℕ) : ((r : ℝ) / M - 1 / 2) * (periodicFejerKernel N (x - (r : ℝ) / M) / M) =
      ((r : ℝ) / M - 1 / 2) / M + ∑ k : Fin N, 2 * (1 - (k.val + 1 : ℝ) / M) / M *
        (Real.cos (2 * π * (k.val + 1 : ℝ) * x) *
            ((r : ℝ) * Real.cos (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / M)) / M -
              Real.cos (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / M)) / 2) +
          Real.sin (2 * π * (k.val + 1 : ℝ) * x) *
            ((r : ℝ) * Real.sin (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / M)) / M -
              Real.sin (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / M)) / 2)) := by
    rw [periodicFejerKernel_eq_sum_cos, ← mul_div_assoc, mul_add, add_div, mul_one, mul_sum,
      mul_sum, sum_div]
    refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
    rw [mul_sub (2 * π * (k.val + 1 : ℝ)), Real.cos_sub]
    simp only [M]
    ring
  rw [sum_congr rfl fun r _ => hrow r, sum_add_distrib, ← sum_div, sum_grid_centered N, zero_div,
    zero_add, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hcs := sum_grid_cos_sin (N := N) (n := k.val + 1) (by omega) k.isLt
  simp only [Nat.cast_add, Nat.cast_one] at hcs
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
    ← sum_div, ← sum_div, ← sum_div, ← sum_div, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2]
  field_simp [hM]
  ring

private theorem vaalerSawtoothPoly_hermite (N : ℕ) (x : ℝ) :
    (vaalerSawtoothPoly N).eval x =
      ∑ r ∈ Icc 1 N, ((r : ℝ) / ((N : ℝ) + 1) - 1 / 2) *
          (periodicFejerKernel N (x - (r : ℝ) / ((N : ℝ) + 1)) / ((N : ℝ) + 1)) -
        (1 / (π * ((N : ℝ) + 1))) * ∑ k : Fin N, Real.sin (2 * π * (k.val + 1 : ℝ) * x) := by
  rw [lagrange_fejer_sum, vaalerSawtoothPoly_eval, mul_sum, sub_eq_add_neg, ← neg_add,
    ← sum_add_distrib]
  refine congrArg Neg.neg (sum_congr rfl fun k _ => ?_)
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k.val + 1 : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (k.val + 1 : ℝ) / ((N : ℝ) + 1) := div_pos hk_pos hM
  have ht_lt : (k.val + 1 : ℝ) / ((N : ℝ) + 1) < 1 :=
    (div_lt_one hM).mpr (by exact_mod_cast (by omega : k.val + 1 < N + 1))
  simp only [vaalerJHat_eq, ne_of_gt ht_pos, ↓reduceIte, abs_of_pos ht_pos, ht_lt,
    ← mul_div_assoc π]
  field_simp [Real.pi_ne_zero, ne_of_gt hk_pos, ne_of_gt hM]

private theorem sawtoothMajorant_grid_val {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    (sawtoothMajorant N).eval ((s : ℝ) / ((N : ℝ) + 1)) = (s : ℝ) / ((N : ℝ) + 1) - 1 / 2 := by
  set M : ℝ := (N : ℝ) + 1
  have hM : M ≠ 0 := by positivity
  have hsin_sum : ∑ k : Fin N, Real.sin (2 * π * (k.val + 1 : ℝ) * ((s : ℝ) / M)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.sin (2 * π * (k + 1 : ℝ) * ((s : ℝ) / M))),
      ← (sum_grid_cos_sin hs1 hsN).2.1, show Icc 1 N = Ico 1 (N + 1) from rfl,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun k _ => congrArg Real.sin (by push_cast; ring)
  rw [sawtoothMajorant_eval, periodicFejerKernel_grid_eq_zero hs1 hsN, mul_zero, add_zero,
    vaalerSawtoothPoly_hermite, hsin_sum, mul_zero, sub_zero, sum_eq_single s]
  · rw [← sub_div, sub_self, zero_div, periodicFejerKernel_zero, div_self hM, mul_one]
  · intro r hr hrs
    rw [← sub_div, periodicFejerKernel_grid_sub (mem_Icc.mp hr).2 hsN,
      ite_eq_right_iff.mpr (fun h => absurd h hrs), zero_div, mul_zero]
  · exact fun hnot => absurd (mem_Icc.mpr ⟨hs1, hsN⟩) hnot

private theorem sawtoothMajorant_grid_deriv {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    deriv (sawtoothMajorant N).eval ((s : ℝ) / ((N : ℝ) + 1)) = 1 := by
  set M : ℝ := (N : ℝ) + 1
  have hM : M ≠ 0 := by positivity
  set xs : ℝ := (s : ℝ) / M
  have hdk := differentiable_periodicFejerKernel N
  have hdlag : HasDerivAt (fun x => ∑ r ∈ Icc 1 N, ((r : ℝ) / M - 1 / 2) *
      (periodicFejerKernel N (x - (r : ℝ) / M) / M)) 0 xs := by
    rw [show (0 : ℝ) = ∑ _r ∈ Icc 1 N, (0 : ℝ) by simp]
    refine HasDerivAt.fun_sum fun r hr => ?_
    have hdz : deriv (periodicFejerKernel N) (xs - (r : ℝ) / M) = 0 := by
      simpa only [xs, sub_div] using deriv_periodicFejerKernel_grid_sub (mem_Icc.mp hr).2 hsN
    simpa only [Function.comp_def, id_eq, hdz, mul_one, zero_div, mul_zero] using
      (((hdk (xs - (r : ℝ) / M)).hasDerivAt.comp xs
        ((hasDerivAt_id xs).sub_const _)).div_const M).const_mul ((r : ℝ) / M - 1 / 2)
  let Spoly : RealTrigPoly N := ⟨0, 0, fun _ => 1⟩
  have hdsin : HasDerivAt (fun x => ∑ k : Fin N, Real.sin (2 * π * (k.val + 1 : ℝ) * x))
      (-(π * M)) xs := by
    have hcos : Spoly.derivPoly.eval xs = -(π * M) := by
      have h := congrArg (2 * π * ·) (sum_grid_cos_sin hs1 hsN).2.2.1
      rw [show Icc 1 N = Ico 1 (N + 1) from rfl, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        mul_sum] at h
      simp only [Spoly, RealTrigPoly.derivPoly, RealTrigPoly.eval_eq, Pi.zero_apply, mul_zero,
        zero_mul, zero_add, add_zero, mul_one, neg_zero]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => 2 * π * (k + 1 : ℝ) * Real.cos (2 * π * (k + 1 : ℝ) * xs))]
      refine (sum_congr rfl fun k _ => ?_).trans (by linarith)
      simp only [xs, Nat.cast_add, Nat.cast_one]
      rw [show 2 * π * (k + 1 : ℝ) * ((s : ℝ) / M) =
        2 * π * (s : ℝ) * ((1 + k : ℝ) / ((N : ℝ) + 1)) by ring]
      ring
    exact (hcos ▸ Spoly.hasDerivAt_eval xs).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [Spoly, RealTrigPoly.eval_eq])
  have hdk_xs : HasDerivAt (periodicFejerKernel N) 0 xs := by
    have h0 := deriv_periodicFejerKernel_grid_sub (Nat.zero_le N) hsN
    rw [Nat.cast_zero, sub_zero] at h0
    exact h0 ▸ (hdk xs).hasDerivAt
  have htot := ((hdlag.fun_sub (hdsin.const_mul (1 / (π * M)))).fun_add
    (hdk_xs.const_mul (1 / (2 * (N : ℝ) + 2)))).congr_of_eventuallyEq
    (f₁ := (sawtoothMajorant N).eval)
    (Filter.Eventually.of_forall fun x => by
      rw [sawtoothMajorant_eval, vaalerSawtoothPoly_hermite])
  rw [htot.deriv]
  field_simp [Real.pi_ne_zero, hM]
  ring

private theorem sawtoothMajorant_deriv_zero_nonpos (N : ℕ) :
    deriv (sawtoothMajorant N).eval 0 ≤ 0 := by
  rw [(sawtoothMajorant N).deriv_eval]
  simp only [RealTrigPoly.derivPoly, sawtoothMajorant, RealTrigPoly.add, RealTrigPoly.smul,
    vaalerSawtoothPoly, fejerPoly, RealTrigPoly.eval_eq, Pi.add_apply, Pi.zero_apply,
    mul_zero, add_zero, zero_add, Real.cos_zero, Real.sin_zero, mul_one, mul_neg,
    sum_neg_distrib, neg_nonpos]
  refine sum_nonneg fun k _ => ?_
  have : 0 ≤ vaalerJHat ((k.val + 1 : ℝ) / ((N : ℝ) + 1)) := vaalerJHat_nonneg _
  positivity

private theorem exists_subinterval {K : ℕ} (p : Fin (K + 2) → ℝ) {x : ℝ}
    (hx0 : p 0 ≤ x) (hx1 : x ≤ p (Fin.last (K + 1))) :
    ∃ j : Fin (K + 1), p j.castSucc ≤ x ∧ x ≤ p j.succ := by
  induction K with
  | zero => exact ⟨0, hx0, hx1⟩
  | succ k ih =>
    by_cases h : x ≤ p (Fin.last (k + 1)).castSucc
    · obtain ⟨j, hj1, hj2⟩ := ih (fun i => p i.castSucc) hx0 h
      exact ⟨j.castSucc, hj1, hj2⟩
    · exact ⟨Fin.last (k + 1), le_of_not_ge h, hx1⟩

private noncomputable def interlacedGrid (N : ℕ) (ξ : Fin N → ℝ) : Fin (2 * N + 2) → ℝ := fun i =>
  if h0 : i.val = 0 then 0
  else if h1 : i.val % 2 = 1 then ((i.val / 2 + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
  else ξ ⟨i.val / 2 - 1, by have := i.isLt; omega⟩

private theorem strictMono_interlacedGrid {N : ℕ} {ξ : Fin N → ℝ}
    (hξ : ∀ k : Fin N, ξ k ∈ Set.Ioo ((k.val + 1 : ℝ) / ((N : ℝ) + 1))
      ((k.val + 2 : ℝ) / ((N : ℝ) + 1))) : StrictMono (interlacedGrid N ξ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ => ?_
  change interlacedGrid N ξ ⟨i, by omega⟩ < interlacedGrid N ξ ⟨i + 1, by omega⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [interlacedGrid, ↓reduceDIte, show 0 + 1 ≠ 0 by omega, show (0 + 1) % 2 = 1 by omega]
    positivity
  · by_cases hodd : i % 2 = 1
    · simp only [interlacedGrid, hi0, ↓reduceDIte, hodd, show i + 1 ≠ 0 by omega,
        show (i + 1) % 2 ≠ 1 by omega]
      simpa only [show i / 2 + 1 = (i + 1) / 2 - 1 + 1 by omega, Nat.cast_add, Nat.cast_one] using
        (hξ ⟨(i + 1) / 2 - 1, by omega⟩).1
    · simp only [interlacedGrid, hi0, ↓reduceDIte, hodd, show i + 1 ≠ 0 by omega,
        show (i + 1) % 2 = 1 by omega]
      simpa only [show (i + 1) / 2 + 1 = i / 2 - 1 + 2 by omega, Nat.cast_add, Nat.cast_ofNat] using
        (hξ ⟨i / 2 - 1, by omega⟩).2

private theorem sawtoothMajorant_ge_linear (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - 1 / 2 ≤ (sawtoothMajorant N).eval x := by
  let g : ℝ → ℝ := fun t => (sawtoothMajorant N).eval t - (t - 1 / 2)
  suffices 0 ≤ g x from sub_nonneg.mp this
  set M : ℝ := (N : ℝ) + 1
  have hM : (0 : ℝ) < M := by positivity
  let fp : RealTrigPoly N := (sawtoothMajorant N).derivPoly.sub (RealTrigPoly.const N 1)
  have hfp (t : ℝ) : fp.eval t = deriv (sawtoothMajorant N).eval t - 1 := by
    simp [fp, RealTrigPoly.deriv_eval]
  have hgd (t : ℝ) : HasDerivAt g (fp.eval t) t := by
    simpa [fp] using
      ((sawtoothMajorant N).hasDerivAt_eval t).fun_sub ((hasDerivAt_id t).sub_const _)
  have hdiff : Differentiable ℝ g := fun t => (hgd t).differentiableAt
  have hg_grid (r : ℕ) (hr1 : 1 ≤ r) (hrM : r ≤ N + 1) : g ((r : ℝ) / M) = 0 := by
    rcases eq_or_lt_of_le hrM with rfl | hlt
    · have h1 : (sawtoothMajorant N).eval 1 = 1 / 2 := by
        simpa [sawtoothMajorant_eval_zero] using (sawtoothMajorant N).periodic 0
      norm_num [g, M, div_self (ne_of_gt hM), h1]
    · exact sub_eq_zero.mpr (sawtoothMajorant_grid_val hr1 (by omega))
  have hrolle (k : Fin N) : ∃ ξ ∈ Set.Ioo ((k.val + 1 : ℝ) / M) ((k.val + 2 : ℝ) / M),
      fp.eval ξ = 0 := by
    obtain ⟨ξ, hξ, hd0⟩ := exists_deriv_eq_zero
      (div_lt_div_of_pos_right (by linarith : (k.val + 1 : ℝ) < k.val + 2) hM)
      hdiff.continuous.continuousOn
      (Eq.trans (b := 0) (by simpa using hg_grid (k.val + 1) (by omega) (by omega))
        (by simpa using (hg_grid (k.val + 2) (by omega) (by omega)).symm))
    exact ⟨ξ, hξ, by rwa [(hgd ξ).deriv] at hd0⟩
  choose ξ hξ_mem hξ_zero using hrolle
  let p := interlacedGrid N ξ
  have hp0 : p 0 = 0 := by simp [p, interlacedGrid]
  have hp1 : p (Fin.last (2 * N + 1)) = 1 := by
    simpa [p, interlacedGrid, show 2 * N + 1 ≠ 0 by omega, show (2 * N + 1) % 2 = 1 by omega,
      show (2 * N + 1) / 2 = N by omega] using div_self (ne_of_gt hM)
  have hsign := fp.alternating_of_full_zeros (strictMono_interlacedGrid hξ_mem) hp0 hp1
    (by linarith [hfp 0, sawtoothMajorant_deriv_zero_nonpos N])
    (fun i => by
      simp only [interlacedGrid, Fin.val_succ, Fin.val_castSucc, show i.val + 1 ≠ 0 by omega,
        ↓reduceDIte]
      split_ifs with hodd
      · rw [hfp, sawtoothMajorant_grid_deriv (by omega) (show (i.val + 1) / 2 + 1 ≤ N by omega),
          sub_self]
      · exact hξ_zero _)
  obtain ⟨j, hj1, hj2⟩ := exists_subinterval p (hp0 ▸ hx0) (hp1 ▸ hx1)
  have hodd_g (i : Fin (2 * N + 2)) (ho : i.val % 2 = 1) : g (p i) = 0 := by
    simpa [p, interlacedGrid, show i.val ≠ 0 by omega, ho] using
      hg_grid (i.val / 2 + 1) (by omega) (by omega)
  have hmono : MonotoneOn (fun t => (-1 : ℝ) ^ (j.val + 1) * g t)
      (Set.Icc (p j.castSucc) (p j.succ)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hdiff.continuous.const_mul _).continuousOn
      (hdiff.const_mul _).differentiableOn fun t ht => by
        rw [((hgd t).const_mul _).deriv]
        exact (hsign j t (by rwa [interior_Icc] at ht)).le
  by_cases hev : j.val % 2 = 0
  · simpa [hodd_g j.succ (by simp [Fin.val_succ]; omega), pow_succ,
      Even.neg_one_pow (show Even j.val from ⟨j.val / 2, by omega⟩)] using
      hmono ⟨hj1, hj2⟩ ⟨hj1.trans hj2, le_rfl⟩ hj2
  · simpa [hodd_g j.castSucc (by simp [Fin.val_castSucc]; omega),
      Even.neg_one_pow (show Even (j.val + 1) from ⟨(j.val + 1) / 2, by omega⟩)] using
      hmono ⟨le_rfl, hj1.trans hj2⟩ ⟨hj1, hj2⟩ hj1

/-! ### Main theorems for the sawtooth polynomial and extremal majorant -/

/-- Vaaler's pointwise error bound ([Vaaler1985], Theorem 18, eq. (7.14), p. 210):
for every `N : ℕ` and `x : ℝ`,
`|(vaalerSawtoothPoly N).eval x - sawtooth x| ≤ (1 / (2 N + 2)) * periodicFejerKernel N x`. -/
theorem abs_vaalerSawtoothPoly_sub_sawtooth_le (N : ℕ) (x : ℝ) :
    |(vaalerSawtoothPoly N).eval x - sawtooth x| ≤
      (1 / (2 * (N : ℝ) + 2)) * periodicFejerKernel N x := by
  have hup (y : ℝ) : sawtooth y ≤ (sawtoothMajorant N).eval y := by
    have hper {f : ℝ → ℝ} (hf : Function.Periodic f 1) : f y = f (Int.fract y) := by
      conv_lhs => rw [← Int.fract_add_floor y]
      simpa [mul_one] using hf.int_mul ⌊y⌋ (Int.fract y)
    rw [hper sawtooth_periodic, hper (sawtoothMajorant N).periodic]
    by_cases hf : Int.fract y = 0
    · simp [sawtooth, hf, sawtoothMajorant_eval_zero]
    · simp only [sawtooth, Int.fract_fract, hf, ↓reduceIte]
      exact sawtoothMajorant_ge_linear N (Int.fract_nonneg y) (Int.fract_lt_one y).le
  rw [abs_le]
  have h1 := hup x
  have h2 := hup (-x)
  rw [sawtoothMajorant_eval] at h1 h2
  rw [sawtooth_neg, periodicFejerKernel_neg, vaalerSawtoothPoly_neg] at h2
  exact ⟨by linarith, by linarith⟩

private theorem intervalIntegral_sub_sawtooth {N : ℕ} (p : RealTrigPoly N) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), (p.eval x - sawtooth x) = p.constTerm := by
  rw [intervalIntegral.integral_sub (p.differentiable.continuous.intervalIntegrable _ _)
      intervalIntegrable_sawtooth_Icc,
    show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, p.intervalIntegral_eval, intervalIntegral_sawtooth,
    sub_zero]

private theorem half_le_eval_zero_of_sawtooth_le {N : ℕ} (p : RealTrigPoly N)
    (hp : ∀ x : ℝ, sawtooth x ≤ p.eval x) : 1 / 2 ≤ p.eval 0 := by
  let u : ℕ → ℝ := fun k => -((1 : ℝ) / ((k : ℝ) + 2))
  have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun k => by simp; ring_nf
  have hp_t : Filter.Tendsto (fun k => p.eval (u k)) Filter.atTop (nhds (p.eval 0)) :=
    (p.differentiable.continuous.tendsto 0).comp (by simpa [u] using h0.neg)
  have hs_t : Filter.Tendsto (fun k => sawtooth (u k)) Filter.atTop (nhds (1 / 2)) := by
    have heq (k : ℕ) : sawtooth (u k) = 1 / 2 - 1 / ((k : ℝ) + 2) := by
      rw [show u k = -(1 / ((k : ℝ) + 2)) from rfl, sawtooth_neg,
        sawtooth_of_Ioo (by positivity) (by rw [div_lt_one (by positivity)]; linarith)]
      ring
    simpa [heq] using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto hs_t hp_t (Filter.Eventually.of_forall fun k => hp (u k))

private theorem grid_le_of_sawtooth_le {N r : ℕ} (p : RealTrigPoly N)
    (hp : ∀ x : ℝ, sawtooth x ≤ p.eval x) (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (r : ℝ) / ((N : ℝ) + 1) - 1 / 2 ≤ p.eval ((r : ℝ) / ((N : ℝ) + 1)) := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [← sawtooth_of_Ioo (by positivity)
    (by rw [div_lt_one hM]; exact_mod_cast (by omega : r < N + 1))]
  exact hp _

/-- Extremality of `sawtoothMajorant N` ([Vaaler1985], Theorem 18, eq. (7.16), p. 210):
every degree-`≤ N` real trigonometric polynomial majorizing `sawtooth` everywhere satisfies
`1 / (2 N + 2) ≤ ∫ x in (-1 / 2)..(1 / 2), (p.eval x - sawtooth x)`. -/
theorem le_intervalIntegral_of_sawtooth_le {N : ℕ} (p : RealTrigPoly N)
    (hp : ∀ x : ℝ, sawtooth x ≤ p.eval x) :
    1 / (2 * (N : ℝ) + 2) ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), (p.eval x - sawtooth x) := by
  rw [intervalIntegral_sub_sawtooth]
  have hsum : (1 / 2 : ℝ) ≤ p.eval 0 + ∑ r ∈ Icc 1 N, p.eval ((r : ℝ) / ((N : ℝ) + 1)) := by
    linarith [sum_grid_centered N, half_le_eval_zero_of_sawtooth_le p hp,
      sum_le_sum fun r hr => grid_le_of_sawtooth_le p hp (mem_Icc.mp hr).1 (mem_Icc.mp hr).2]
  rw [sum_grid_eval] at hsum
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 2)]
  linarith

private theorem deriv_eq_one_of_majorant_eq {N r : ℕ} (p : RealTrigPoly N)
    (hp : ∀ x : ℝ, sawtooth x ≤ p.eval x) (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hpr : p.eval ((r : ℝ) / ((N : ℝ) + 1)) = (r : ℝ) / ((N : ℝ) + 1) - 1 / 2) :
    deriv p.eval ((r : ℝ) / ((N : ℝ) + 1)) = 1 := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set xr := (r : ℝ) / ((N : ℝ) + 1)
  have hmin : IsLocalMin (fun t => p.eval t - (t - 1 / 2)) xr := by
    have hlt : xr < 1 := by rw [div_lt_one hM]; exact_mod_cast (by omega : r < N + 1)
    change ∀ᶠ t in nhds xr, p.eval xr - (xr - 1 / 2) ≤ p.eval t - (t - 1 / 2)
    filter_upwards [Ioo_mem_nhds (by positivity : 0 < xr) hlt] with t ht
    rw [hpr, sub_self]
    linarith [hp t, sawtooth_of_Ioo ht.1 ht.2]
  have hd : deriv (fun t => p.eval t - (t - 1 / 2)) xr = deriv p.eval xr - 1 :=
    ((p.differentiable xr).hasDerivAt.fun_sub ((hasDerivAt_id xr).sub_const (1 / 2))).deriv
  linarith [hmin.deriv_eq_zero]

/-- Equality characterization in [Vaaler1985], Theorem 18, eq. (7.16), pp. 210–211: a degree-`≤ N`
real trigonometric polynomial majorizing `sawtooth` attains `L¹` gap `1 / (2 N + 2)` if and only if
it agrees pointwise with `sawtoothMajorant N`. (Note that the displayed equality on p. 210 of
[Vaaler1985] has the misprint `(2N + 1)⁻¹` for `(2N + 2)⁻¹`.) -/
theorem sawtooth_majorant_eq_iff {N : ℕ} (p : RealTrigPoly N)
    (hp : ∀ x : ℝ, sawtooth x ≤ p.eval x) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), (p.eval x - sawtooth x) = 1 / (2 * (N : ℝ) + 2) ↔
      ∀ x : ℝ, p.eval x = (sawtoothMajorant N).eval x := by
  refine ⟨fun heq x => ?_, fun heq => by
    rw [intervalIntegral.integral_congr fun x _ => by rw [heq x], intervalIntegral_sub_sawtooth,
      sawtoothMajorant_constTerm]⟩
  rw [intervalIntegral_sub_sawtooth] at heq
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have htot : p.eval 0 + ∑ r ∈ Icc 1 N, p.eval ((r : ℝ) / ((N : ℝ) + 1)) = 1 / 2 := by
    rw [sum_grid_eval, heq]
    field_simp [ne_of_gt hM]
  have hr_le (r : ℕ) (hr : r ∈ Icc 1 N) :
      (r : ℝ) / ((N : ℝ) + 1) - 1 / 2 ≤ p.eval ((r : ℝ) / ((N : ℝ) + 1)) :=
    grid_le_of_sawtooth_le p hp (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
  have hp0 : p.eval 0 = 1 / 2 := by
    linarith [sum_grid_centered N, half_le_eval_zero_of_sawtooth_le p hp, sum_le_sum hr_le]
  have hpr : ∀ r ∈ Icc 1 N, p.eval ((r : ℝ) / ((N : ℝ) + 1)) = (r : ℝ) / ((N : ℝ) + 1) - 1 / 2 :=
    fun r hr => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun s hs =>
      sub_nonneg.mpr (hr_le s hs)).mp (by rw [sum_sub_distrib, sum_grid_centered N]; linarith) r hr)
  let q : RealTrigPoly N := p.sub (sawtoothMajorant N)
  have hq_deriv (r : ℕ) (hr : r ∈ Icc 1 N) : deriv q.eval ((r : ℝ) / ((N : ℝ) + 1)) = 0 := by
    obtain ⟨hr1, hrN⟩ := mem_Icc.mp hr
    rw [show q.eval = fun t => p.eval t - (sawtoothMajorant N).eval t from funext (p.eval_sub _),
      deriv_fun_sub (p.differentiable _) ((sawtoothMajorant N).differentiable _),
      deriv_eq_one_of_majorant_eq p hp hr1 hrN (hpr r hr),
      sawtoothMajorant_grid_deriv hr1 hrN, sub_self]
  by_contra hne
  have hbd := q.sum_root_weights_le ⟨x, by simpa [q, sub_ne_zero] using hne⟩
    ((range (N + 1)).image fun r : ℕ => (r : ℝ) / ((N : ℝ) + 1))
    (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
      exact ⟨by positivity, by rw [div_lt_one hM]; exact_mod_cast mem_range.mp hr⟩)
    (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
      simp only [q, RealTrigPoly.eval_sub]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [hp0, sawtoothMajorant_eval_zero]
      · rw [hpr r (mem_Icc.mpr ⟨by omega, hrN⟩),
          sawtoothMajorant_grid_val (by omega) hrN, sub_self])
  rw [sum_image (f := fun t => if deriv q.eval t = 0 then (2 : ℕ) else 1)
      (fun _ _ _ _ hab => Nat.cast_injective ((div_left_inj₀ (ne_of_gt hM)).mp hab)),
    sum_range_eq_add_Ico _ (Nat.succ_pos N), show Ico 1 (N + 1) = Icc 1 N from rfl,
    sum_congr rfl fun r hr => ite_eq_left_iff.mpr fun h => absurd (hq_deriv r hr) h] at hbd
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hbd
  split_ifs at hbd <;> omega

-- Sharpness of `sawtooth_majorant_eq_iff` at `N = 0` and a non-majorant refutation.
private example :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((sawtoothMajorant 0).eval x - sawtooth x) = 1 / 2) ∧
    ∃ x : ℝ, (RealTrigPoly.const 0 (1 / 4)).eval x < sawtooth x := by
  refine ⟨?_, 7 / 8, ?_⟩
  · have hmaj (x : ℝ) : sawtooth x ≤ (sawtoothMajorant 0).eval x := by
      have h := (abs_le.mp (abs_vaalerSawtoothPoly_sub_sawtooth_le 0 x)).1
      rw [sawtoothMajorant_eval]
      linarith
    rw [(sawtooth_majorant_eq_iff (sawtoothMajorant 0) hmaj).mpr fun _ => rfl]
    norm_num
  · rw [RealTrigPoly.eval_const, sawtooth_of_Ioo (by norm_num) (by norm_num)]
    norm_num

end Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler
