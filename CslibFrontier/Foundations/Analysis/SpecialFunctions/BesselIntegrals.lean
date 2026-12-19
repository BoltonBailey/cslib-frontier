/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Real Bessel Functions, Differential Equation, and Poisson Integral

This module develops the real-valued Bessel function of the first kind `besselJReal ν x`,
bridging Mathlib's `Complex.besselJ` to `ℝ`, proving its differential and three-term recurrences,
Bessel's second-order differential equation, and Poisson's integral representation.

## Main definitions

* `Cslib.ForMathlib.Bessel.besselJReal`: `besselJReal ν x = (Complex.besselJ ν x).re`.

## Main results

* `Cslib.ForMathlib.Bessel.ofReal_besselJReal`,
  `Cslib.ForMathlib.Bessel.ofReal_besselJReal_int`: `Complex.besselJ ν x` is real for `0 ≤ x`
  (and for all `x : ℝ` when `ν : ℤ`).
* `Cslib.ForMathlib.Bessel.besselJReal_eq_tsum`: explicit real power-series representation.
* `Cslib.ForMathlib.Bessel.hasDerivAt_besselJReal`,
  `Cslib.ForMathlib.Bessel.hasDerivAt_besselJReal_int`,
  `Cslib.ForMathlib.Bessel.deriv_besselJReal_zero`: derivative formulas in terms of
  `ν - 1` and `ν + 1`, and `J_0'(x) = -J_1(x)`.
* `Cslib.ForMathlib.Bessel.two_mul_self_mul_besselJReal`,
  `Cslib.ForMathlib.Bessel.mul_deriv_besselJReal_eq_add_one`,
  `Cslib.ForMathlib.Bessel.mul_deriv_besselJReal_eq_sub_one`: three-term and differential
  recurrences.
* `Cslib.ForMathlib.Bessel.hasDerivAt_rpow_mul_besselJReal`,
  `Cslib.ForMathlib.Bessel.hasDerivAt_rpow_neg_mul_besselJReal`: the weighted derivative
  identities `(x^ν J_ν)' = x^ν J_{ν-1}` and `(x^{-ν} J_ν)' = -x^{-ν} J_{ν+1}` for `0 < x`.
* `Cslib.ForMathlib.Bessel.besselODE`, `Cslib.ForMathlib.Bessel.besselODE_int`: Bessel's
  differential equation `x^2 J_ν''(x) + x J_ν'(x) + (x^2 - ν^2) J_ν(x) = 0`.
* `Cslib.ForMathlib.Bessel.integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun`,
  `Cslib.ForMathlib.Bessel.besselJReal_poisson_integral`: Poisson's integral representation for
  `ν > -1 / 2` (hypergeometric form for all `a : ℝ`, and in terms of `besselJReal` for `a > 0`).

## References

* [N. Sonin, *Recherches sur les fonctions cylindriques et le développement des fonctions
  continues en séries*][Sonin1880]: §I No. 1 eqs. (2)–(3) (p. 2) and §II No. 9 eq. (40) (p. 11)
  are Sonin's defining recurrence relations postulated for an arbitrary sequence `S_n` of cylinder
  functions (transferred to `J^n` via §I eq. (15), and No. 3 eq. (17) (p. 4), at §II No. 9 for
  integer `n` (p. 11), and at §II No. 27 for arbitrary `n` (p. 27)), proved here for Mathlib's
  `J_ν` (`besselJReal`); §II No. 26 (pp. 26–27) for Poisson's integral representation; and §V
  eq. (85) (p. 66) for Bessel's differential equation.
-/

public section

namespace Cslib.ForMathlib.Bessel

open Complex MeasureTheory Set Filter Topology
open scoped Real Nat

/-- The real-valued Bessel function of the first kind `J_ν(x) = Re(Complex.besselJ ν x)`.
For `x < 0` and non-integer `ν`, this takes the real part of the complex principal branch. -/
@[expose] noncomputable def besselJReal (ν x : ℝ) : ℝ :=
  (Complex.besselJ ν x).re

/-! ### Reality, series representation, and basic identities -/

private lemma regularizedHGFunCoeff_zero_singleton_ofReal (u : ℝ) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(u : ℂ)} n =
      (((n ! * Real.Gamma (u + n))⁻¹ : ℝ) : ℂ) := by
  simp [Complex.regularizedHGFunCoeff, ← Complex.Gamma_ofReal]

private lemma regularizedHGFun_zero_singleton_eq (u x : ℝ) :
    Complex.regularizedHGFun 0 {(u : ℂ)} (x : ℂ) =
      ((∑' n : ℕ, x ^ n / (n ! * Real.Gamma (u + n)) : ℝ) : ℂ) := by
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq,
    Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, regularizedHGFunCoeff_zero_singleton_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, mul_comm, div_eq_mul_inv]

private lemma regularizedHGFun_zero_singleton_im_zero (u x : ℝ) :
    (Complex.regularizedHGFun 0 {(u : ℂ)} (x : ℂ)).im = 0 := by
  rw [regularizedHGFun_zero_singleton_eq, Complex.ofReal_im]

private lemma regularizedHGFun_zero_singleton_re_eq_tsum (u x : ℝ) :
    (Complex.regularizedHGFun 0 {(u : ℂ)} (x : ℂ)).re =
      ∑' n : ℕ, x ^ n / (n ! * Real.Gamma (u + n)) := by
  rw [regularizedHGFun_zero_singleton_eq, Complex.ofReal_re]

private lemma regularizedHGFun_neg_half_sq_im_zero (ν x : ℝ) :
    (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).im = 0 := by
  have harg : -((x : ℂ) / 2) ^ 2 = (((-((x / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
  have hparam : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, hparam]
  exact regularizedHGFun_zero_singleton_im_zero (ν + 1) (-((x / 2) ^ 2))

private lemma regularizedHGFun_neg_half_sq_re_eq_tsum (ν a : ℝ) :
    (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re =
      ∑' n : ℕ, (-1) ^ n * ((a / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  have harg : -((a : ℂ) / 2) ^ 2 = (((-((a / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
  have hparam : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, hparam, regularizedHGFun_zero_singleton_re_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [show (-((a / 2) ^ 2)) ^ n = (-1) ^ n * ((a / 2) ^ 2) ^ n from neg_pow _ _]

/-- Summability of the real power series underlying `besselJReal ν x`. -/
lemma summable_besselJReal_series (ν x : ℝ) :
    Summable fun n : ℕ => (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  have hsum := Complex.summable_pow_mul_regularizedHGFunCoeff_zero
    (b := {((ν + 1 : ℝ) : ℂ)}) (-((x : ℂ) / 2) ^ 2)
  have hre := Complex.reCLM.summable hsum
  refine hre.congr fun n => ?_
  have hneg : (-((x : ℂ) / 2) ^ 2) = (((-((x / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
  rw [Complex.reCLM_apply, hneg, regularizedHGFunCoeff_zero_singleton_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, neg_pow]
  ring

/-- For `0 ≤ x`, `Complex.besselJ ν x` is real and equals `(besselJReal ν x : ℂ)`. -/
theorem ofReal_besselJReal {ν x : ℝ} (hx : 0 ≤ x) :
    (besselJReal ν x : ℂ) = Complex.besselJ ν x := by
  rw [besselJReal, Complex.besselJ_def]
  have h1 : (((x : ℂ) / 2) ^ (ν : ℂ)).im = 0 := by
    rw [show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Complex.ofReal_im]
  have h2 := regularizedHGFun_neg_half_sq_im_zero ν x
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, Complex.mul_im]
    rw [h1, h2]
    ring

/-- For integer order `n : ℤ`, `Complex.besselJ n x` is real for every `x : ℝ`. -/
theorem ofReal_besselJReal_int (n : ℤ) (x : ℝ) :
    (besselJReal n x : ℂ) = Complex.besselJ n x := by
  rw [besselJReal, Complex.besselJ_def]
  have h1 : (((x : ℂ) / 2) ^ ((n : ℤ) : ℂ)).im = 0 := by
    rw [Complex.cpow_intCast, show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_zpow, Complex.ofReal_im]
  have h2 : (Complex.regularizedHGFun 0 {((n : ℤ) : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).im = 0 := by
    simpa using regularizedHGFun_neg_half_sq_im_zero n x
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, Complex.mul_im]
    rw [h1, h2]
    ring

/-- Representation of `besselJReal ν x` via `Complex.regularizedHGFun` for `0 ≤ x`. -/
theorem besselJReal_eq_re_regularizedHGFun {ν x : ℝ} (hx : 0 ≤ x) :
    besselJReal ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re := by
  rw [besselJReal, Complex.besselJ]
  have h1 : ((x : ℂ) / 2) ^ (ν : ℂ) = (((x / 2) ^ ν : ℝ) : ℂ) := by
    rw [show (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  rw [h1, Complex.re_ofReal_mul]

/-- Power-series representation of `besselJReal ν x` for `0 ≤ x`. -/
theorem besselJReal_eq_tsum {ν x : ℝ} (hx : 0 ≤ x) :
    besselJReal ν x =
      (x / 2) ^ ν *
        ∑' n : ℕ, (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n)) := by
  rw [besselJReal_eq_re_regularizedHGFun hx, regularizedHGFun_neg_half_sq_re_eq_tsum]

/-- Value of `besselJReal ν` at `0`: `1` when `ν = 0` and `0` otherwise. For `ν < 0` with
`ν ∉ ℤ`, the value `0` reflects Mathlib's `0 ^ ν = 0` convention. -/
@[simp]
theorem besselJReal_zero (ν : ℝ) : besselJReal ν 0 = if ν = 0 then 1 else 0 := by
  rw [besselJReal, Complex.ofReal_zero, Complex.besselJ_zero]
  split_ifs with h1 <;> simp_all

/-- Symmetry `J_{-n}(x) = (-1)^n J_n(x)` for integer order `n : ℤ`. -/
theorem besselJReal_neg_int (n : ℤ) (x : ℝ) :
    besselJReal (-n) x = (-1) ^ n * besselJReal n x := by
  rw [← Complex.ofReal_inj]
  push_cast
  rw [show (-n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; rfl, ofReal_besselJReal_int,
    ofReal_besselJReal_int, Int.cast_neg, Complex.besselJ_neg_int]

/-- Parity `J_n(-x) = (-1)^n J_n(x)` for integer order `n : ℤ`. -/
theorem besselJReal_int_neg (n : ℤ) (x : ℝ) :
    besselJReal n (-x) = (-1) ^ n * besselJReal n x := by
  rw [← Complex.ofReal_inj]
  push_cast
  rw [ofReal_besselJReal_int, ofReal_besselJReal_int, Complex.ofReal_neg,
    Complex.besselJ_int_neg]

/-! ### Continuity, derivatives, recurrences, and Bessel's ODE -/

/-- For `0 < x`, `besselJReal ν` is differentiable with derivative
`(J_{ν - 1}(x) - J_{ν + 1}(x)) / 2`. -/
theorem hasDerivAt_besselJReal {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJReal ν) ((besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2) x := by
  have hxsp : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have hdiff : DifferentiableAt ℂ (Complex.besselJ ν) x :=
    (Complex.analyticAt_besselJ ν hxsp).differentiableAt
  have hderiv_eq : deriv (Complex.besselJ ν) x =
      (Complex.besselJ (ν - 1) x - Complex.besselJ (ν + 1) x) / 2 := by
    rw [← Complex.two_mul_deriv_besselJ ν hxsp]
    ring
  have hderiv : HasDerivAt (Complex.besselJ ν)
      ((Complex.besselJ (ν - 1) x - Complex.besselJ (ν + 1) x) / 2) x :=
    hderiv_eq ▸ hdiff.hasDerivAt
  have hre : ((Complex.besselJ ((ν : ℂ) - 1) x -
      Complex.besselJ ((ν : ℂ) + 1) x) / 2).re =
      (besselJReal (ν - 1) x - besselJReal (ν + 1) x) / 2 := by
    simp [besselJReal]
  exact hre ▸ hderiv.real_of_complex

/-- For integer `n : ℤ`, `besselJReal n` is differentiable on all of `ℝ` with derivative
`(J_{n - 1}(x) - J_{n + 1}(x)) / 2`. -/
theorem hasDerivAt_besselJReal_int (n : ℤ) (x : ℝ) :
    HasDerivAt (besselJReal n) ((besselJReal (n - 1) x - besselJReal (n + 1) x) / 2) x := by
  have hdiff : DifferentiableAt ℂ (Complex.besselJ n) x :=
    (Complex.analyticAt_besselJ_int n x).differentiableAt
  have hderiv_eq : deriv (Complex.besselJ n) x =
      (Complex.besselJ ((n : ℂ) - 1) x - Complex.besselJ ((n : ℂ) + 1) x) / 2 := by
    rw [← Complex.two_mul_deriv_besselJ_int n x]
    ring
  have hderiv := hderiv_eq ▸ hdiff.hasDerivAt
  have hre : ((Complex.besselJ ((n : ℂ) - 1) x - Complex.besselJ ((n : ℂ) + 1) x) / 2).re =
      (besselJReal (n - 1) x - besselJReal (n + 1) x) / 2 := by
    simp [besselJReal]
  exact hre ▸ hderiv.real_of_complex

/-- `besselJReal ν` is differentiable at every `x > 0`. -/
lemma differentiableAt_besselJReal {ν x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (besselJReal ν) x :=
  (hasDerivAt_besselJReal hx).differentiableAt

/-- For integer `n : ℤ`, `besselJReal n` is differentiable everywhere on `ℝ`. -/
lemma differentiable_besselJReal_int (n : ℤ) : Differentiable ℝ (besselJReal n) :=
  fun x => (hasDerivAt_besselJReal_int n x).differentiableAt

/-- For integer `n : ℤ`, `besselJReal n` is continuous everywhere on `ℝ`. -/
lemma continuous_besselJReal_int (n : ℤ) : Continuous (besselJReal n) :=
  (differentiable_besselJReal_int n).continuous

private lemma continuousWithinAt_besselJReal_zero {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousWithinAt (besselJReal ν) (Ici 0) 0 := by
  have hF : ContinuousAt (fun x : ℝ =>
      (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re) 0 := by
    have hc : Continuous fun x : ℝ =>
        Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2) :=
      (Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn.comp_continuous
        (by fun_prop) fun _ => mem_univ _)
    exact (Complex.continuous_re.comp hc).continuousAt
  have hrpow : ContinuousWithinAt (fun x : ℝ => (x / 2) ^ ν) (Ici 0) 0 :=
    ((Real.continuous_rpow_const hν).comp (continuous_id.div_const 2)).continuousWithinAt
  have hmul : ContinuousWithinAt (fun x : ℝ => (x / 2) ^ ν *
      (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re) (Ici 0) 0 :=
    hrpow.mul hF.continuousWithinAt
  refine hmul.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun x hx => ?_) ?_
  · exact besselJReal_eq_re_regularizedHGFun hx
  · exact besselJReal_eq_re_regularizedHGFun le_rfl

/-- For `0 ≤ ν`, `besselJReal ν` is continuous on `[0, ∞)`. -/
theorem continuousOn_besselJReal_Ici {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (besselJReal ν) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact continuousWithinAt_besselJReal_zero hν
  · exact (differentiableAt_besselJReal hxpos).continuousAt.continuousWithinAt

/-- Three-term recurrence `2 ν J_ν(x) = x J_{ν-1}(x) + x J_{ν+1}(x)` for all `ν x : ℝ`. -/
theorem two_mul_self_mul_besselJReal (ν x : ℝ) :
    2 * ν * besselJReal ν x = x * besselJReal (ν - 1) x + x * besselJReal (ν + 1) x := by
  have h := congrArg Complex.re (Complex.two_mul_self_mul_besselJ (ν : ℂ) (x : ℂ))
  simpa [besselJReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h

/-- `x J_ν'(x) = ν J_ν(x) - x J_{ν+1}(x)` for `0 < x`. -/
theorem mul_deriv_besselJReal_eq_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselJReal ν) x = ν * besselJReal ν x - x * besselJReal (ν + 1) x := by
  rw [(hasDerivAt_besselJReal hx).deriv]
  have hrec := two_mul_self_mul_besselJReal ν x
  linarith

/-- `x J_ν'(x) = x J_{ν-1}(x) - ν J_ν(x)` for `0 < x`. -/
theorem mul_deriv_besselJReal_eq_sub_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselJReal ν) x = x * besselJReal (ν - 1) x - ν * besselJReal ν x := by
  rw [(hasDerivAt_besselJReal hx).deriv]
  have hrec := two_mul_self_mul_besselJReal ν x
  linarith

/-- `x J_n'(x) = n J_n(x) - x J_{n+1}(x)` for integer `n : ℤ` and all `x : ℝ`. -/
theorem mul_deriv_besselJReal_eq_add_one_int (n : ℤ) (x : ℝ) :
    x * deriv (besselJReal n) x = (n : ℝ) * besselJReal n x - x * besselJReal (n + 1) x := by
  rw [(hasDerivAt_besselJReal_int n x).deriv]
  have hrec := two_mul_self_mul_besselJReal n x
  linarith

/-- `x J_n'(x) = x J_{n-1}(x) - n J_n(x)` for integer `n : ℤ` and all `x : ℝ`. -/
theorem mul_deriv_besselJReal_eq_sub_one_int (n : ℤ) (x : ℝ) :
    x * deriv (besselJReal n) x = x * besselJReal (n - 1) x - (n : ℝ) * besselJReal n x := by
  rw [(hasDerivAt_besselJReal_int n x).deriv]
  have hrec := two_mul_self_mul_besselJReal n x
  linarith

/-- Derivative of `x ↦ x ^ ν * J_ν(x)` for `0 < x` is `x ^ ν * J_{ν - 1}(x)`. -/
theorem hasDerivAt_rpow_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ ν * besselJReal ν t) (x ^ ν * besselJReal (ν - 1) x) x := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul
    (hasDerivAt_besselJReal hx)).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']
  linear_combination two_mul_self_mul_besselJReal ν x

/-- Derivative of `x ↦ x ^ (-ν) * J_ν(x)` for `0 < x` is `-x ^ (-ν) * J_{ν + 1}(x)`. -/
theorem hasDerivAt_rpow_neg_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ (-ν) * besselJReal ν t) (-x ^ (-ν) * besselJReal (ν + 1) x) x := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul
    (hasDerivAt_besselJReal hx)).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']
  linear_combination -two_mul_self_mul_besselJReal ν x

/-- Second derivative of `besselJReal ν` at `x > 0`. -/
theorem hasDerivAt_deriv_besselJReal {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselJReal ν))
      ((deriv (besselJReal (ν - 1)) x - deriv (besselJReal (ν + 1)) x) / 2) x :=
  ((((hasDerivAt_besselJReal (ν := ν - 1) hx).differentiableAt.hasDerivAt).sub
    (hasDerivAt_besselJReal (ν := ν + 1) hx).differentiableAt.hasDerivAt).div_const 2
    |>.congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ ht => (hasDerivAt_besselJReal ht).deriv))

/-- Second derivative of `besselJReal n` for integer `n : ℤ` everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_besselJReal_int (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv (besselJReal n))
      ((deriv (besselJReal (n - 1)) x - deriv (besselJReal (n + 1)) x) / 2) x := by
  have h1 := hasDerivAt_besselJReal_int (n - 1) x
  have h2 := hasDerivAt_besselJReal_int (n + 1) x
  push_cast at h1 h2
  exact ((h1.differentiableAt.hasDerivAt.sub h2.differentiableAt.hasDerivAt).div_const 2
    |>.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hasDerivAt_besselJReal_int n t).deriv))

/-- `deriv (besselJReal ν)` is continuous on `(0, ∞)`. -/
lemma continuousOn_deriv_besselJReal_Ioi (ν : ℝ) :
    ContinuousOn (deriv (besselJReal ν)) (Ioi 0) :=
  fun _ hx => (hasDerivAt_deriv_besselJReal hx).continuousAt.continuousWithinAt

private lemma besselODE_of_hasDerivAt (ν x : ℝ)
    (h1 : HasDerivAt (besselJReal ν) (deriv (besselJReal ν) x) x)
    (h2 : HasDerivAt (besselJReal (ν + 1)) (deriv (besselJReal (ν + 1)) x) x)
    (hd2 : HasDerivAt (deriv (besselJReal ν)) (deriv (deriv (besselJReal ν)) x) x)
    (heq_ev : ∀ᶠ t in 𝓝 x,
      t * deriv (besselJReal ν) t = ν * besselJReal ν t - t * besselJReal (ν + 1) t)
    (hrec2 : x * deriv (besselJReal (ν + 1)) x =
      x * besselJReal ν x - (ν + 1) * besselJReal (ν + 1) x) :
    x ^ 2 * deriv (deriv (besselJReal ν)) x + x * deriv (besselJReal ν) x +
      (x ^ 2 - ν ^ 2) * besselJReal ν x = 0 := by
  have hlhs : HasDerivAt (fun t => t * deriv (besselJReal ν) t)
      (1 * deriv (besselJReal ν) x + x * deriv (deriv (besselJReal ν)) x) x :=
    (hasDerivAt_id x).mul hd2
  have hrhs : HasDerivAt (fun t => ν * besselJReal ν t - t * besselJReal (ν + 1) t)
      (ν * deriv (besselJReal ν) x -
        (1 * besselJReal (ν + 1) x + x * deriv (besselJReal (ν + 1)) x)) x :=
    (h1.const_mul ν).sub ((hasDerivAt_id x).mul h2)
  have heq := (hrhs.congr_of_eventuallyEq heq_ev).unique hlhs
  have hrec1 := heq_ev.self_of_nhds
  linear_combination -x * heq + ν * hrec1 - x * hrec2

/-- **Bessel's differential equation** for `besselJReal ν` on `(0, ∞)`:
`x^2 J_ν''(x) + x J_ν'(x) + (x^2 - ν^2) J_ν(x) = 0`. -/
theorem besselODE (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselJReal ν)) x + x * deriv (besselJReal ν) x +
      (x ^ 2 - ν ^ 2) * besselJReal ν x = 0 := by
  have hrec2 := mul_deriv_besselJReal_eq_sub_one (ν + 1) hx
  rw [add_sub_cancel_right] at hrec2
  exact besselODE_of_hasDerivAt ν x
    (hasDerivAt_besselJReal hx).differentiableAt.hasDerivAt
    (hasDerivAt_besselJReal hx).differentiableAt.hasDerivAt
    (hasDerivAt_deriv_besselJReal hx).differentiableAt.hasDerivAt
    ((eventually_gt_nhds hx).mono fun _ ht => mul_deriv_besselJReal_eq_add_one ν ht) hrec2

/-- **Bessel's differential equation** for integer order `n : ℤ` on all of `ℝ`. -/
theorem besselODE_int (n : ℤ) (x : ℝ) :
    x ^ 2 * deriv (deriv (besselJReal n)) x + x * deriv (besselJReal n) x +
      (x ^ 2 - (n : ℝ) ^ 2) * besselJReal n x = 0 := by
  have h2' := hasDerivAt_besselJReal_int (n + 1) x
  have hrec2 := mul_deriv_besselJReal_eq_sub_one_int (n + 1) x
  push_cast at h2' hrec2
  rw [add_sub_cancel_right] at hrec2
  exact besselODE_of_hasDerivAt (n : ℝ) x
    (hasDerivAt_besselJReal_int n x).differentiableAt.hasDerivAt
    h2'.differentiableAt.hasDerivAt
    (hasDerivAt_deriv_besselJReal_int n x).differentiableAt.hasDerivAt
    (Eventually.of_forall fun t => mul_deriv_besselJReal_eq_add_one_int n t) hrec2

/-- `J_0'(x) = -J_1(x)` for all `x : ℝ`. -/
theorem deriv_besselJReal_zero (x : ℝ) : deriv (besselJReal 0) x = -besselJReal 1 x := by
  have h := (hasDerivAt_besselJReal_int 0 x).deriv
  have hneg := besselJReal_neg_int 1 x
  simp only [Int.cast_zero, zero_sub, zero_add, Int.cast_one, zpow_one,
    neg_mul, one_mul] at h hneg ⊢
  rw [h, hneg]
  ring

/-! ### Poisson integral representation -/

private lemma real_betaIntegral_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ (u - 1) * (1 - x) ^ (v - 1) =
        Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hint := (Complex.betaIntegral_convergent (u := u) (v := v) (by simpa) (by simpa)).1.mono_set
    Ioo_subset_Ioc_self
  have heq : EqOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ ((u : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((v : ℂ) - 1))) (fun x => x ^ (u - 1) * (1 - x) ^ (v - 1)) (Ioo 0 1) := by
    intro x hx
    simp only [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint) heq measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo heq, Complex.reCLM.integral_comp_comm hint,
    Complex.reCLM_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← Complex.betaIntegral,
    Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma gamma_add_half_eq_factorial (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = ((2 * n)! : ℝ) / (4 ^ n * n !) * Real.sqrt Real.pi := by
  have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 = n + 1 by ring, Real.Gamma_nat_eq_factorial,
    show 2 * ((n : ℝ) + 1 / 2) = (2 * n : ℕ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
    show 1 - ((2 * n : ℕ) + 1 : ℝ) = -((2 * n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    at hdup
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h4 hn), mul_comm ((4 : ℝ) ^ n), ← mul_assoc, hdup]
  field_simp [h4]

private lemma integral_Ioo_one_sub_sq_mul_pow_two_mul {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) (Ioo (0 : ℝ) 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) =
        Real.Gamma (n + 1 / 2) * Real.Gamma (ν + 1 / 2) / Real.Gamma (ν + 1 + n) / 2 := by
  let g : ℝ → ℝ := fun u => u ^ ((n : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1)
  obtain ⟨hg_int, hg_val⟩ := real_betaIntegral_Ioo (u := (n : ℝ) + 1 / 2) (v := ν + 1 / 2)
    (by positivity) (by linarith)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * t) (Ioo 0 1) t :=
    fun t _ => ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioo (0 : ℝ) 1) := fun _ ha _ hb hab => by
    nlinarith [ha.1, hb.1]
  have him : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    refine subset_antisymm (fun _ ⟨t, ht, h⟩ => h ▸ ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩)
      fun u hu => ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1,
        (Real.sqrt_lt' one_pos).mpr (by simpa using hu.2)⟩, Real.sq_sqrt hu.1.le⟩
  have hkey : EqOn (fun t : ℝ => |2 * t| • g (t ^ 2))
      (fun t => 2 * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n))) (Ioo 0 1) := fun t ht => by
    simp only [g, smul_eq_mul, abs_of_pos (by linarith [ht.1] : 0 < 2 * t),
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) + 1 / 2 - 1) = (2 * n : ℕ) - 1 by push_cast; ring,
      Real.rpow_sub ht.1, Real.rpow_one, Real.rpow_natCast]
    field_simp [ht.1.ne']
  rw [← him] at hg_int
  have hint2 := ((integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hderiv hinj g).mp hg_int).congr_fun hkey measurableSet_Ioo
  refine ⟨IntegrableOn.congr_fun (hint2.const_mul (1 / 2)) (fun _ _ => by ring)
    measurableSet_Ioo, ?_⟩
  have hJac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [him, hg_val, show (n : ℝ) + 1 / 2 + (ν + 1 / 2) = ν + 1 + n by ring,
    setIntegral_congr_fun measurableSet_Ioo hkey, integral_const_mul] at hJac
  linarith

private lemma integral_Ioc_one_sub_sq_mul_pow_two_mul {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)) (Ioc (-1) 1) ∧
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n) =
        ((2 * n)! : ℝ) / (4 ^ n * n !) * Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) /
          Real.Gamma (ν + 1 + n) := by
  let h : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n)
  have heven : ∀ t, h (-t) = h t := fun t => by simp [h, pow_mul]
  obtain ⟨hp, hvp⟩ := integral_Ioo_one_sub_sq_mul_pow_two_mul hν n
  have hi1 : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hp
  have hi0 : IntervalIntegrable h volume (-1) 0 := by
    simpa [heven] using (IntervalIntegrable.comp_sub_left hi1 0).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hi0.trans hi1), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
  have hvn : ∫ t in (-1 : ℝ)..0, h t = ∫ t in (0 : ℝ)..1, h t := by
    simpa [heven] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) h).symm
  rw [hvn, intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    hvp, gamma_add_half_eq_factorial]
  ring

/-- **Poisson integral representation** for `besselJReal` valid for all `a : ℝ` (including `0`)
in hypergeometric form, for `-1 / 2 < ν`. -/
theorem integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun
    {ν : ℝ} (hν : -1 / 2 < ν) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (a * t) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) *
        (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re := by
  let F : ℕ → ℝ → ℝ := fun n t =>
    ((-1) ^ n * a ^ (2 * n) / (2 * n)!) * ((1 - t ^ 2) ^ (ν - 1 / 2) * t ^ (2 * n))
  have hF_int : ∀ n, IntegrableOn (F n) (Ioc (-1) 1) := fun n =>
    (integral_Ioc_one_sub_sq_mul_pow_two_mul hν n).1.const_mul _
  have h0_int : IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) := by
    simpa using (integral_Ioc_one_sub_sq_mul_pow_two_mul hν 0).1
  have hnorm : Summable fun n => ∫ t in Ioc (-1 : ℝ) 1, ‖F n t‖ := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((Real.hasSum_cosh a).summable.mul_right (∫ t in Ioc (-1 : ℝ) 1, (1 - t ^ 2) ^ (ν - 1 / 2)))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hF_int n).norm (h0_int.const_mul _) measurableSet_Ioc fun t ht => ?_
    have hnn : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have ht1 : t ^ (2 * n) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg t) (by nlinarith [ht.1, ht.2])
    have ha2 : 0 ≤ a ^ (2 * n) := (even_two_mul n).pow_nonneg a
    simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg ha2, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * n)!),
      Real.norm_of_nonneg hnn, Real.norm_of_nonneg ((even_two_mul n).pow_nonneg t)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hnn ht1) (by positivity)
  have hsum_F : ∀ t, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (a * t) = ∑' n, F n t := fun t => by
    rw [← (Real.hasSum_cos (a * t)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [F, mul_pow]
    ring
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [hsum_F]
  rw [← integral_tsum_of_summable_integral_norm hF_int hnorm,
    regularizedHGFun_neg_half_sq_re_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h4 : a ^ (2 * n) = (4 : ℝ) ^ n * ((a / 2) ^ 2) ^ n := by
    rw [← mul_pow, pow_mul]
    ring
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num),
    (integral_Ioc_one_sub_sq_mul_pow_two_mul hν n).2, h4]
  have hfac : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  field_simp [hfac]

/-- **Poisson integral representation** [Sonin1880, §II, No. 26, p. 27]: for `-1 / 2 < ν` and
`0 < a`,
`∫ t in (-1)..1, (1 - t^2)^(ν - 1/2) * cos (a * t) = √π * Γ(ν + 1/2) * (2 / a)^ν * J_ν(a)`. -/
theorem besselJReal_poisson_integral {ν a : ℝ} (hν : -1 / 2 < ν) (ha : 0 < a) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (a * t) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * (2 / a) ^ ν * besselJReal ν a := by
  rw [integral_rpow_one_sub_sq_mul_cos_eq_re_regularizedHGFun hν a,
    besselJReal_eq_re_regularizedHGFun ha.le]
  have hinv : (2 / a) ^ ν * (a / 2) ^ ν = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], Real.one_rpow]
  calc
    Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) *
        (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re
      = Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * ((2 / a) ^ ν * (a / 2) ^ ν) *
          (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re := by
        rw [hinv, mul_one]
    _ = Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * (2 / a) ^ ν * ((a / 2) ^ ν *
          (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((a : ℂ) / 2) ^ 2)).re) := by ring

end Cslib.ForMathlib.Bessel
