/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel
public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Beurling–Selberg–Vaaler Extremal Trigonometric Polynomials

This module formalizes the periodic Beurling–Selberg–Vaaler extremal trigonometric polynomials of
degree at most `N` (period `1`) and their sharp interval-indicator and Erdős–Turán consequences,
following [Vaaler1985] (checked firsthand against the published 1985 BAMS PDF; see
`manual/sources.md` for verified locators). Because independent non-author registration in
`CslibFrontierResults/` is not yet recorded, these theorems are presented as unregistered
supporting foundations rather than registered results-inventory entries.

## Main definitions

* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.RealTrigPoly`: real-valued `1`-periodic
  trigonometric polynomials `a₀ + ∑_{n=1}^N (aₙ cos (2 π n x) + bₙ sin (2 π n x))` of degree at
  most `N`, with evaluation `RealTrigPoly.eval`.
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.vaalerJHat`: Vaaler's kernel weight `Ĵ(t)`
  ([Vaaler1985], eq. (2.28), p. 192).
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.periodicFejerKernel`: the periodic Fejér kernel
  `k_N(x) = (N + 1) * Polynomial.fejerKernel (N + 1) (2 * π * x)` ([Vaaler1985], eq. (6.5),
  p. 206), reusing `CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel`.
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.sawtooth`: the normalized `1`-periodic sawtooth
  `ψ(x) = x - ⌊x⌋ - 1/2` for `x ∉ ℤ` and `ψ(x) = 0` for `x ∈ ℤ` ([Vaaler1985], eq. (6.6), p. 206).
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.vaalerSawtoothPoly` and
  `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.sawtoothMajorant`: Vaaler's degree-`≤ N`
  trigonometric polynomial `ψ * j_N` and extremal majorant `ψ * j_N + (2 N + 2)⁻¹ k_N`
  ([Vaaler1985], Theorem 18, p. 210).
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.periodicIntervalIndicator`,
  `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.intervalMajorant`, and
  `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.intervalMinorant`: the periodic indicator of
  `s + ℤ` and the Beurling–Selberg–Vaaler degree-`≤ N` majorant and minorant for `[α, β]`.

## Main results

* `vaalerJHat_pos_of_abs_lt_one`, `vaalerJHat_nonneg`, `vaalerJHat_le_one`: positivity on
  `(-1, 1)` and global `[0, 1]` bounds for `vaalerJHat`.
* `periodicFejerKernel_mul_sq_sin`: `k_N(x) * sin (π x) ^ 2 = sin (π (N + 1) x) ^ 2 / (N + 1)`.
* `abs_vaalerSawtoothPoly_sub_sawtooth_le`: pointwise error bound
  `|(vaalerSawtoothPoly N).eval x - sawtooth x| ≤ (2 N + 2)⁻¹ * k_N(x)` for all `N : ℕ` and `x : ℝ`
  ([Vaaler1985], Theorem 18, eq. (7.14), p. 210), proved via elementary Hermite interpolation at
  `r / (N + 1)` and Rolle-theorem root counting on `S_N' - 1`.
* `le_intervalIntegral_of_sawtooth_le` and `sawtooth_majorant_eq_iff`: every degree-`≤ N` real
  trigonometric polynomial `p` majorizing `sawtooth` satisfies
  `∫ x in (-1/2)..(1/2), (p.eval x - sawtooth x) ≥ (2 N + 2)⁻¹`, with equality iff `p` agrees
  pointwise with `sawtoothMajorant N` ([Vaaler1985], Theorem 18, eq. (7.16), pp. 210–211, noting
  the printed typo `(2N + 1)⁻¹` for `(2N + 2)⁻¹` in the equality display on p. 210). Equations
  (7.13) (`sgn (ψ * j_N) = sgn ψ`) and (7.15) (`|ψ * j_N| ≤ |ψ|`) are not formalized here.
* `periodicIntervalIndicator_Icc_le_intervalMajorant`,
  `intervalMinorant_le_periodicIntervalIndicator_Ioo`, `intervalMajorant_constTerm`, and
  `intervalMinorant_constTerm`: for `α ≤ β ≤ α + 1`, `intervalMinorant` and `intervalMajorant`
  sandwich the open and closed periodic indicators with mean values `(β - α) ∓ (N + 1)⁻¹` (the
  general bounded-variation case of [Vaaler1985], Theorem 19, pp. 211–212, is not formalized here).
* `abs_sum_interval_discrepancy_le`, `erdos_turan_le`, and
  `card_le_six_mul_sum_fourierChar_of_dist_ge`: Vaaler's weighted Erdős–Turán discrepancy bound
  ([Vaaler1985], Theorem 20, eq. (8.3), p. 213), the simplified bound with coefficients
  `1 / (π n) + 1 / (N + 1)` (p. 214), and the exponential-sum lower bound for sequences avoiding
  `(-X⁻¹, X⁻¹)` modulo `1` (Corollary 21, eq. (8.5), p. 214).

## References

* [J. D. Vaaler, *Some extremal functions in Fourier analysis*][Vaaler1985]
-/

public section

namespace Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

open scoped BigOperators
open Finset Real

/-! ### Private reindexing, periodicity, and character helpers -/

private theorem sum_fin_eq_Icc {β : Type*} [AddCommMonoid β] (N : ℕ) (f : ℕ → β) :
    ∑ k : Fin N, f (k.val + 1) = ∑ r ∈ Icc 1 N, f r := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), show Icc 1 N = Ico 1 (N + 1) from rfl,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => congrArg f (Nat.add_comm k 1)

private theorem periodic_one_add_int {f : ℝ → ℝ} (hf : Function.Periodic f 1) (k : ℤ) (x : ℝ) :
    f (x + (k : ℝ)) = f x := by
  simpa [mul_one] using hf.int_mul k x

private theorem deriv_neg_of_even {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x)
    (hd : Differentiable ℝ f) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have h1 : HasDerivAt (fun t => f (-t)) (-deriv f (-x)) x := by
    simpa [Function.comp_def] using (hd (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt f (deriv f x) x := (hd x).hasDerivAt
  rw [show (fun t => f (-t)) = f from funext he] at h1
  linarith [h1.unique h2]

private theorem fourierChar_eq_cos_sin (θ : ℝ) :
    (Real.fourierChar θ : ℂ) = Real.cos (2 * π * θ) + Real.sin (2 * π * θ) * Complex.I := by
  rw [Real.fourierChar_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem fourierChar_re (θ : ℝ) : (Real.fourierChar θ : ℂ).re = Real.cos (2 * π * θ) := by
  rw [fourierChar_eq_cos_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

private theorem fourierChar_im (θ : ℝ) : (Real.fourierChar θ : ℂ).im = Real.sin (2 * π * θ) := by
  rw [fourierChar_eq_cos_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private theorem fourierChar_pow_nat (m : ℕ) (x : ℝ) :
    (Real.fourierChar x : ℂ) ^ m = (Real.fourierChar ((m : ℝ) * x) : ℂ) := by
  simp only [Real.fourierChar_apply, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem fourierChar_grid_pow (N n : ℕ) :
    (Real.fourierChar ((n : ℝ) / ((N : ℝ) + 1)) : ℂ) ^ (N + 1) = 1 := by
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [fourierChar_pow_nat, show ((N + 1 : ℕ) : ℝ) * ((n : ℝ) / ((N : ℝ) + 1)) = (n : ℕ) by
    push_cast; field_simp [hM], fourierChar_eq_cos_sin,
    show 2 * π * (n : ℝ) = 0 + (n : ℕ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  simp

private theorem norm_fourierChar_sub_eq (u v : ℝ) :
    ‖(Real.fourierChar u : ℂ) - (Real.fourierChar v : ℂ)‖ = 2 * |Real.sin (π * (u - v))| := by
  have hsplit : (Real.fourierChar u : ℂ) - (Real.fourierChar v : ℂ) =
      (Real.fourierChar ((u + v) / 2) : ℂ) *
        ((Real.fourierChar ((u - v) / 2) : ℂ) - (Real.fourierChar (-((u - v) / 2)) : ℂ)) := by
    simp only [Real.fourierChar_apply, mul_sub, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [hsplit, norm_mul, Circle.norm_coe, one_mul, fourierChar_eq_cos_sin, fourierChar_eq_cos_sin,
    show 2 * π * ((u - v) / 2) = π * (u - v) by ring,
    show 2 * π * -((u - v) / 2) = -(π * (u - v)) by ring,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    show ((Real.cos (π * (u - v)) : ℂ) + (Real.sin (π * (u - v)) : ℂ) * Complex.I) -
      ((Real.cos (π * (u - v)) : ℂ) + -(Real.sin (π * (u - v)) : ℂ) * Complex.I) =
      (((2 : ℝ) * Real.sin (π * (u - v)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]

private theorem two_le_rootMultiplicity_of_deriv {P : Polynomial ℂ} (hP : P ≠ 0) {z : ℂ}
    (hz : P.IsRoot z) (hdz : P.derivative.IsRoot z) : 2 ≤ P.rootMultiplicity z := by
  have hpos : 0 < P.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hP).mpr hz
  by_contra hlt
  have h1 : P.rootMultiplicity z = 1 := by omega
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd P z
  rw [h1, pow_one] at hq
  have hdq := congrArg (fun R => (Polynomial.derivative R).eval z) hq
  simp only [Polynomial.IsRoot.eq_zero hdz, Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
    add_zero] at hdq
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot z from hdq.symm)
  have h2 := (Polynomial.le_rootMultiplicity_iff hP).mpr ⟨r, by rw [hq, hr, sq, mul_assoc]⟩
  omega

/-- A real-valued `1`-periodic trigonometric polynomial of degree at most `N`:
`a₀ + ∑ k : Fin N, (cosCoeff k * cos (2 π (k + 1) x) + sinCoeff k * sin (2 π (k + 1) x))`.
Indexing the non-constant harmonics by `Fin N` keeps frequencies strictly within `1, …, N` with no
out-of-range junk coefficients. -/
structure RealTrigPoly (N : ℕ) where
  /-- The constant (`0`-th Fourier) coefficient, equal to the integral over any unit interval. -/
  constTerm : ℝ
  /-- Coefficient of `cos (2 π (k + 1) x)`. -/
  cosCoeff : Fin N → ℝ
  /-- Coefficient of `sin (2 π (k + 1) x)`. -/
  sinCoeff : Fin N → ℝ

namespace RealTrigPoly

/-- Evaluate a real trigonometric polynomial of degree at most `N` at `x : ℝ`. -/
noncomputable def eval {N : ℕ} (p : RealTrigPoly N) (x : ℝ) : ℝ :=
  p.constTerm + ∑ k : Fin N,
    (p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
      p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * x))

/-- Unfolding equation for `RealTrigPoly.eval`. -/
theorem eval_eq {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    p.eval x = p.constTerm + ∑ k : Fin N,
      (p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
        p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * x)) := by
  rfl

/-- Every `RealTrigPoly N` is `1`-periodic. -/
theorem periodic {N : ℕ} (p : RealTrigPoly N) : Function.Periodic p.eval 1 := fun x => by
  simp only [eval]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have hc : 2 * π * (k.val + 1 : ℝ) * (x + 1) =
      2 * π * (k.val + 1 : ℝ) * x + ((k.val + 1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  rw [hc, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private noncomputable def derivPoly {N : ℕ} (p : RealTrigPoly N) : RealTrigPoly N where
  constTerm := 0
  cosCoeff k := 2 * π * (k.val + 1 : ℝ) * p.sinCoeff k
  sinCoeff k := -(2 * π * (k.val + 1 : ℝ) * p.cosCoeff k)

private theorem hasDerivAt_eval {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    HasDerivAt p.eval (p.derivPoly.eval x) x := by
  have hterm : ∀ k ∈ (univ : Finset (Fin N)), HasDerivAt
      (fun t => p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * t) +
        p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * t))
      (2 * π * (k.val + 1 : ℝ) * p.sinCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
        -(2 * π * (k.val + 1 : ℝ) * p.cosCoeff k) *
          Real.sin (2 * π * (k.val + 1 : ℝ) * x)) x := fun k _ => by
    have ha : HasDerivAt (fun t => 2 * π * (k.val + 1 : ℝ) * t) (2 * π * (k.val + 1 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π * (k.val + 1 : ℝ))
    convert (ha.cos.const_mul (p.cosCoeff k)).add (ha.sin.const_mul (p.sinCoeff k)) using 1
    ring
  have hadd : HasDerivAt p.eval
      (0 + ∑ k : Fin N,
        (2 * π * (k.val + 1 : ℝ) * p.sinCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
          -(2 * π * (k.val + 1 : ℝ) * p.cosCoeff k) *
            Real.sin (2 * π * (k.val + 1 : ℝ) * x))) x :=
    (hasDerivAt_const x p.constTerm).fun_add (HasDerivAt.fun_sum hterm)
  simpa only [derivPoly, eval, zero_add] using hadd

/-- Every `RealTrigPoly N` is everywhere differentiable on `ℝ`. -/
theorem differentiable {N : ℕ} (p : RealTrigPoly N) : Differentiable ℝ p.eval :=
  fun x => (p.hasDerivAt_eval x).differentiableAt

private theorem deriv_eval {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    deriv p.eval x = p.derivPoly.eval x :=
  (p.hasDerivAt_eval x).deriv

/-- The integral of a `RealTrigPoly N` over any unit interval `[a, a + 1]` equals `p.constTerm`. -/
theorem intervalIntegral_eval {N : ℕ} (p : RealTrigPoly N) (a : ℝ) :
    ∫ x in a..(a + 1), p.eval x = p.constTerm := by
  have h01 : ∫ x in (0 : ℝ)..1, p.eval x = p.constTerm := by
    simp only [eval]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_finsetSum]
    · suffices ∀ k : Fin N, ∫ x in (0 : ℝ)..1,
          (p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
            p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * x)) = 0 by
        simp only [this, sum_const_zero, add_zero]
      intro k
      let ω : ℝ := 2 * π * (k.val + 1 : ℝ)
      have hω : ω ≠ 0 := by positivity
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
          (fun t => p.cosCoeff k * (Real.sin (ω * t) / ω) -
            p.sinCoeff k * (Real.cos (ω * t) / ω))
          (p.cosCoeff k * Real.cos (ω * x) + p.sinCoeff k * Real.sin (ω * x)) x := fun x _ => by
        have ha : HasDerivAt (fun t => ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
        convert ((ha.sin.div_const ω).const_mul (p.cosCoeff k)).fun_sub
          ((ha.cos.div_const ω).const_mul (p.sinCoeff k)) using 1
        field_simp [hω]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      have hω1 : ω * 1 = 0 + ((k.val + 1 : ℕ) : ℝ) * (2 * π) := by simp only [ω]; push_cast; ring
      rw [hω1, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, mul_zero, Real.sin_zero,
        Real.cos_zero]
      ring
    · exact fun _ _ => (by fun_prop : Continuous _).intervalIntegrable 0 1
  exact (p.periodic.intervalIntegral_add_eq a 0).trans (by rwa [zero_add])

private noncomputable def const (N : ℕ) (c : ℝ) : RealTrigPoly N := ⟨c, 0, 0⟩

private noncomputable def add {N : ℕ} (p q : RealTrigPoly N) : RealTrigPoly N :=
  ⟨p.constTerm + q.constTerm, p.cosCoeff + q.cosCoeff, p.sinCoeff + q.sinCoeff⟩

private noncomputable def sub {N : ℕ} (p q : RealTrigPoly N) : RealTrigPoly N :=
  ⟨p.constTerm - q.constTerm, p.cosCoeff - q.cosCoeff, p.sinCoeff - q.sinCoeff⟩

private noncomputable def smul {N : ℕ} (c : ℝ) (p : RealTrigPoly N) : RealTrigPoly N :=
  ⟨c * p.constTerm, fun k => c * p.cosCoeff k, fun k => c * p.sinCoeff k⟩

private noncomputable def negArg {N : ℕ} (p : RealTrigPoly N) : RealTrigPoly N :=
  ⟨p.constTerm, p.cosCoeff, fun k => -p.sinCoeff k⟩

private noncomputable def shift {N : ℕ} (p : RealTrigPoly N) (γ : ℝ) : RealTrigPoly N where
  constTerm := p.constTerm
  cosCoeff k := p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * γ) -
    p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * γ)
  sinCoeff k := p.cosCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * γ) +
    p.sinCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * γ)

private theorem eval_const (N : ℕ) (c x : ℝ) : (const N c).eval x = c := by
  simp only [const, eval, Pi.zero_apply, zero_mul, add_zero, sum_const_zero]

private theorem eval_add {N : ℕ} (p q : RealTrigPoly N) (x : ℝ) :
    (p.add q).eval x = p.eval x + q.eval x := by
  simp only [add, eval, Pi.add_apply, add_mul, sum_add_distrib]; ring

private theorem eval_sub {N : ℕ} (p q : RealTrigPoly N) (x : ℝ) :
    (p.sub q).eval x = p.eval x - q.eval x := by
  simp only [sub, eval, Pi.sub_apply, sub_mul, sum_sub_distrib, sum_add_distrib]; ring

private theorem eval_smul {N : ℕ} (c : ℝ) (p : RealTrigPoly N) (x : ℝ) :
    (p.smul c).eval x = c * p.eval x := by
  simp only [smul, eval, mul_add, mul_sum, mul_assoc]

private theorem eval_negArg {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    p.negArg.eval x = p.eval (-x) := by
  simp only [negArg, eval, mul_neg, Real.cos_neg, Real.sin_neg, neg_mul]

private theorem eval_shift {N : ℕ} (p : RealTrigPoly N) (γ x : ℝ) :
    (p.shift γ).eval x = p.eval (x - γ) := by
  simp only [shift, eval]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sub, Real.cos_sub, Real.sin_sub]; ring

private noncomputable def toComplexPoly {N : ℕ} (p : RealTrigPoly N) : Polynomial ℂ :=
  Polynomial.C (p.constTerm : ℂ) * Polynomial.X ^ N +
    ∑ k : Fin N,
      (Polynomial.C (((p.cosCoeff k : ℂ) - (p.sinCoeff k : ℂ) * Complex.I) / 2) *
          Polynomial.X ^ (N + (k.val + 1)) +
        Polynomial.C (((p.cosCoeff k : ℂ) + (p.sinCoeff k : ℂ) * Complex.I) / 2) *
          Polynomial.X ^ (N - (k.val + 1)))

private theorem natDegree_toComplexPoly_le {N : ℕ} (p : RealTrigPoly N) :
    p.toComplexPoly.natDegree ≤ 2 * N := by
  unfold toComplexPoly
  nat_degree

private theorem eval_toComplexPoly_fourierChar {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    p.toComplexPoly.eval (Real.fourierChar x : ℂ) =
      (Real.fourierChar x : ℂ) ^ N * (p.eval x : ℂ) := by
  set z : ℂ := (Real.fourierChar x : ℂ)
  simp only [toComplexPoly, eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_add, Complex.ofReal_sum, mul_add,
    mul_sum]
  refine congrArg₂ (· + ·) (mul_comm _ _) ?_
  rw [show Polynomial.eval z (∑ k : Fin N, _) = ∑ k : Fin N, Polynomial.eval z _ from
    map_sum (Polynomial.evalRingHom z) _ _]
  refine sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  set m : ℕ := k.val + 1
  have hneg : z ^ (N - m) = z ^ N * (Real.fourierChar (-((m : ℝ) * x)) : ℂ) := by
    have hzinv : (Real.fourierChar ((m : ℝ) * x) : ℂ) * Real.fourierChar (-((m : ℝ) * x)) = 1 := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
        Circle.coe_one]
    apply mul_right_cancel₀ (pow_ne_zero m (Circle.coe_ne_zero _))
    rw [← pow_add, Nat.sub_add_cancel k.isLt, mul_assoc, mul_comm (Real.fourierChar _ : ℂ),
      fourierChar_pow_nat m x, hzinv, mul_one]
  rw [pow_add, fourierChar_pow_nat m x, hneg, fourierChar_eq_cos_sin, fourierChar_eq_cos_sin,
    show 2 * π * -((m : ℝ) * x) = -(2 * π * ((m : ℝ) * x)) by ring,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    show 2 * π * ((m : ℝ) * x) = (2 * π * (k.val : ℝ) + 2 * π) * x by
      simp only [m]; push_cast; ring,
    mul_one]
  simp only [Complex.ofReal_mul]
  linear_combination -(z ^ N * (p.sinCoeff k : ℂ) *
    (Real.sin ((2 * π * (k.val : ℝ) + 2 * π) * x) : ℂ)) * Complex.I_sq

private theorem injOn_fourierChar_Ico :
    Set.InjOn (fun x : ℝ => (Real.fourierChar x : ℂ)) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  dsimp only at hxy
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int] at hxy
  obtain ⟨k, hk⟩ := hxy
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have hxyk : x - y = (k : ℝ) := mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (by linarith)
  have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hx.1, hy.2] : (-1 : ℝ) < k)
  have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hx.2, hy.1] : (k : ℝ) < 1)
  have hk0 : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
  linarith

private theorem isRoot_deriv_toComplexPoly {N : ℕ} (p : RealTrigPoly N) {t : ℝ}
    (ht : p.eval t = 0) (hdt : deriv p.eval t = 0) :
    p.toComplexPoly.derivative.IsRoot (Real.fourierChar t : ℂ) := by
  let e : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
  have he_d : HasDerivAt e (e t * ((2 * π : ℂ) * Complex.I)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    simpa only [e, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (h1.ofReal_comp.mul_const Complex.I).cexp
  have hp_d : HasDerivAt (fun x => (p.eval x : ℂ)) 0 t := by
    have h := (p.hasDerivAt_eval t).ofReal_comp
    rwa [← p.deriv_eval t, hdt, Complex.ofReal_zero] at h
  have hrhs : HasDerivAt (fun x => e x ^ N * (p.eval x : ℂ)) 0 t := by
    convert (he_d.pow N).mul hp_d using 1
    simp [ht]
  have hlhs : HasDerivAt (fun x => e x ^ N * (p.eval x : ℂ))
      (p.toComplexPoly.derivative.eval (e t) * (e t * ((2 * π : ℂ) * Complex.I))) t :=
    ((p.toComplexPoly.hasDerivAt (e t)).comp t he_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (eval_toComplexPoly_fourierChar p x).symm)
  have hfac : e t * ((2 * π : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _)
    (mul_ne_zero (by exact_mod_cast (by positivity : (2 : ℝ) * π ≠ 0)) Complex.I_ne_zero)
  exact (mul_eq_zero.mp (hlhs.unique hrhs)).resolve_right hfac

private theorem sum_root_weights_le {N : ℕ} (p : RealTrigPoly N)
    (hne : ∃ x₀ : ℝ, p.eval x₀ ≠ 0) (S : Finset ℝ) (hS_sub : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 1)
    (hS_zero : ∀ t ∈ S, p.eval t = 0) :
    ∑ t ∈ S, (if deriv p.eval t = 0 then (2 : ℕ) else 1) ≤ 2 * N := by
  let P := p.toComplexPoly
  let e : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
  have hP0 : P ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hne
    intro h0
    have h := eval_toComplexPoly_fourierChar p x₀
    rw [show p.toComplexPoly = P from rfl, h0, Polynomial.eval_zero] at h
    exact mul_ne_zero (pow_ne_zero N (Circle.coe_ne_zero _)) (Complex.ofReal_ne_zero.mpr hx₀) h.symm
  have hmult : ∀ t ∈ S, (if deriv p.eval t = 0 then 2 else 1) ≤ P.roots.count (e t) := by
    intro t ht
    rw [Polynomial.count_roots]
    have hrt : P.IsRoot (e t) := by
      simp [Polynomial.IsRoot, P, e, eval_toComplexPoly_fourierChar, hS_zero t ht]
    split_ifs with hdt
    · exact two_le_rootMultiplicity_of_deriv hP0 hrt
        (isRoot_deriv_toComplexPoly p (hS_zero t ht) hdt)
    · exact (Polynomial.rootMultiplicity_pos hP0).mpr hrt
  have hinj : Set.InjOn e ↑S := fun x hx y hy =>
    injOn_fourierChar_Ico (hS_sub x hx) (hS_sub y hy)
  calc ∑ t ∈ S, (if deriv p.eval t = 0 then 2 else 1)
      ≤ ∑ t ∈ S, P.roots.count (e t) := sum_le_sum hmult
    _ = ∑ z ∈ S.image e, P.roots.count z :=
        (sum_image (f := fun z => P.roots.count z) hinj).symm
    _ ≤ ∑ z ∈ S.image e ∪ P.roots.toFinset, P.roots.count z :=
        sum_le_sum_of_subset subset_union_left
    _ = ∑ z ∈ P.roots.toFinset, P.roots.count z := (sum_subset subset_union_right fun z _ hz =>
        Multiset.count_eq_zero.mpr (by simpa using hz)).symm
    _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * N := natDegree_toComplexPoly_le p

end RealTrigPoly

/-! ### Vaaler's kernel weight `Ĵ` and discrete root-of-unity sums -/

/-- Vaaler's function `Ĵ(t)` ([Vaaler1985], Theorem 6, eq. (2.28), p. 192):
`Ĵ(0) = 1`, `Ĵ(t) = π t (1 - |t|) cot (π t) + |t|` for `0 < |t| < 1`, and `Ĵ(t) = 0` for
`1 ≤ |t|`. -/
noncomputable def vaalerJHat (t : ℝ) : ℝ :=
  if t = 0 then 1
  else if |t| < 1 then π * t * (1 - |t|) * Real.cot (π * t) + |t|
  else 0

/-- Unfolding equation for `vaalerJHat`. -/
theorem vaalerJHat_eq (t : ℝ) :
    vaalerJHat t =
      if t = 0 then 1
      else if |t| < 1 then π * t * (1 - |t|) * Real.cot (π * t) + |t|
      else 0 := by
  rfl

/-- `vaalerJHat` is even. -/
theorem vaalerJHat_neg (t : ℝ) : vaalerJHat (-t) = vaalerJHat t := by
  simp only [vaalerJHat, neg_eq_zero, abs_neg, Real.cot_eq_cos_div_sin, mul_neg, Real.cos_neg,
    Real.sin_neg]
  split_ifs <;> ring

private theorem mul_cos_lt_sin {u : ℝ} (hu0 : 0 < u) (hupi : u < π) :
    u * Real.cos u < Real.sin u := by
  have hmono : StrictMonoOn (fun t => Real.sin t - t * Real.cos t) (Set.Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) fun t ht => ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
      have hsub : HasDerivAt (fun s => Real.sin s - s * Real.cos s)
          (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
        (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))
      exact hsub.congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  have hlt := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hupi.le⟩ hu0
  simp only [Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

/-- `vaalerJHat t` is strictly positive on `(-1, 1)`. -/
theorem vaalerJHat_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < vaalerJHat t := by
  wlog ht0 : 0 ≤ t generalizing t
  · rw [← vaalerJHat_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [vaalerJHat]
  have ht1 : t < 1 := by rwa [abs_of_pos hpos] at ht
  have hsin : 0 < Real.sin (π * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
  have hkey := mul_cos_lt_sin (u := π * (1 - t)) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  rw [show π * (1 - t) = π - π * t by ring, Real.cos_pi_sub, Real.sin_pi_sub] at hkey
  simp only [vaalerJHat, ne_of_gt hpos, ↓reduceIte, abs_of_pos hpos, ht1, Real.cot_eq_cos_div_sin,
    ← mul_div_assoc]
  rw [div_add' _ _ _ (ne_of_gt hsin)]
  exact div_pos (by nlinarith) hsin

/-- `vaalerJHat t` is everywhere nonnegative. -/
theorem vaalerJHat_nonneg (t : ℝ) : 0 ≤ vaalerJHat t := by
  by_cases ht : |t| < 1
  · exact (vaalerJHat_pos_of_abs_lt_one ht).le
  · simp only [vaalerJHat, ht, ↓reduceIte]
    split_ifs <;> norm_num

/-- `vaalerJHat t ≤ 1` for all `t : ℝ`. -/
theorem vaalerJHat_le_one (t : ℝ) : vaalerJHat t ≤ 1 := by
  wlog ht0 : 0 ≤ t generalizing t
  · rw [← vaalerJHat_neg]
    exact this (-t) (by linarith)
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [vaalerJHat]
  by_cases ht1 : t < 1
  · have hsin : 0 < Real.sin (π * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
    have hkey := mul_cos_lt_sin (u := π * t) (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
    simp only [vaalerJHat, ne_of_gt hpos, ↓reduceIte, abs_of_pos hpos, ht1, Real.cot_eq_cos_div_sin,
      ← mul_div_assoc]
    rw [← sub_nonneg, show 1 - (π * t * (1 - t) * Real.cos (π * t) / Real.sin (π * t) + t) =
      (1 - t) * (Real.sin (π * t) - π * t * Real.cos (π * t)) / Real.sin (π * t) by
        field_simp [ne_of_gt hsin]; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hsin.le
  · simp [vaalerJHat, ne_of_gt hpos, abs_of_pos hpos, ht1]

private theorem sin_grid_angle_ne_zero {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    Real.sin (π * (n : ℝ) / ((N : ℝ) + 1)) ≠ 0 := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hM]
  nlinarith [Real.pi_pos, (by exact_mod_cast hnN : (n : ℝ) ≤ N)]

private theorem sum_grid_fourierChar_zero {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ r ∈ Icc 1 N, (Real.fourierChar ((r : ℝ) * ((n : ℝ) / ((N : ℝ) + 1))) : ℂ) = -1 := by
  set t : ℝ := (n : ℝ) / ((N : ℝ) + 1)
  set w : ℂ := (Real.fourierChar t : ℂ)
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ht1 : t < 1 := by rw [div_lt_one hM]; exact_mod_cast (by omega : n < N + 1)
  have hw1 : w ≠ 1 := fun h => by
    have := RealTrigPoly.injOn_fourierChar_Ico ⟨by positivity, ht1⟩ ⟨le_rfl, zero_lt_one⟩
      (by simpa [w] using h)
    linarith [show 0 < t by positivity]
  have hwM : w ^ (N + 1) = 1 := fourierChar_grid_pow N n
  have hgeom : ∑ r ∈ range (N + 1), w ^ r = 0 :=
    mul_right_cancel₀ (sub_ne_zero.mpr hw1) (by rw [geom_sum_mul, hwM, sub_self, zero_mul])
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos N), pow_zero,
    show Ico 1 (N + 1) = Icc 1 N from rfl] at hgeom
  simp only [← fourierChar_pow_nat]
  exact eq_neg_of_add_eq_zero_right hgeom

private theorem sum_grid_mul_fourierChar {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ r ∈ Icc 1 N, (r : ℂ) * (Real.fourierChar ((r : ℝ) * ((n : ℝ) / ((N : ℝ) + 1))) : ℂ) =
      ((((N : ℝ) + 1) * (-1 / 2) : ℝ) : ℂ) +
        ((((N : ℝ) + 1) * (-Real.cot (π * (n : ℝ) / ((N : ℝ) + 1)) / 2) : ℝ) : ℂ) * Complex.I := by
  set α : ℝ := π * (n : ℝ) / ((N : ℝ) + 1)
  let w : ℂ := (Real.fourierChar ((n : ℝ) / ((N : ℝ) + 1)) : ℂ)
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsin : Real.sin α ≠ 0 := sin_grid_angle_ne_zero hn1 hnN
  have htele : ∀ K : ℕ, (∑ r ∈ Icc 1 K, (r : ℂ) * w ^ r) * (1 - w) =
      (∑ r ∈ Icc 1 K, w ^ r) - (K : ℂ) * w ^ (K + 1) := fun K => by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        add_mul, ih]
      push_cast; ring
  have hwM : w ^ (N + 1) = 1 := fourierChar_grid_pow N n
  have hsum : ∑ r ∈ Icc 1 N, w ^ r = -1 := by
    simpa only [← fourierChar_pow_nat] using sum_grid_fourierChar_zero hn1 hnN
  have hw_eq : 1 - w = ((2 * Real.sin α ^ 2 : ℝ) : ℂ) -
      ((2 * Real.sin α * Real.cos α : ℝ) : ℂ) * Complex.I := by
    have hc : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq α]
    have hs : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
    dsimp only [w]
    rw [fourierChar_eq_cos_sin, show 2 * π * ((n : ℝ) / ((N : ℝ) + 1)) = 2 * α by
        simp only [α]; ring, hs,
      show (1 : ℂ) - (↑(Real.cos (2 * α)) + ↑(2 * Real.sin α * Real.cos α) * Complex.I) =
        ↑(1 - Real.cos (2 * α)) - ↑(2 * Real.sin α * Real.cos α) * Complex.I by
        push_cast; ring, hc]
  have hinv : (1 - w) * ((-1 / 2 : ℂ) + (-(Real.cos α / Real.sin α) / 2 : ℂ) * Complex.I) = -1 := by
    rw [hw_eq]
    have hs : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have hpyth : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq α
    set s : ℂ := (Real.sin α : ℂ)
    set c : ℂ := (Real.cos α : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, s, c] at hpyth ⊢
    field_simp [hs]
    linear_combination -hpyth + (Real.cos α : ℂ) ^ 2 * Complex.I_sq
  have hmul := htele N
  rw [hsum, hwM, mul_one] at hmul
  have hres := congrArg (· * ((-1 / 2 : ℂ) + (-(Real.cos α / Real.sin α) / 2 : ℂ) * Complex.I)) hmul
  rw [mul_assoc, hinv, mul_neg_one, neg_eq_iff_eq_neg] at hres
  simp only [← fourierChar_pow_nat]
  rw [hres, Real.cot_eq_cos_div_sin]
  push_cast; ring

private theorem sum_grid_centered (N : ℕ) :
    ∑ r ∈ Icc 1 N, ((r : ℝ) / ((N : ℝ) + 1) - 1 / 2) = 0 := by
  rw [sum_sub_distrib, ← sum_div, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have h2 : ∀ n : ℕ, 2 * ∑ r ∈ Icc 1 n, (r : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih]
      push_cast
      ring
  have hsum : ∑ r ∈ Icc 1 N, (r : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by linarith [h2 N]
  rw [hsum]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hM]
  ring

private theorem sum_grid_cos_sin {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (∑ r ∈ Icc 1 N, Real.cos (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) = -1) ∧
    (∑ r ∈ Icc 1 N, Real.sin (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) = 0) ∧
    (∑ r ∈ Icc 1 N, (r : ℝ) * Real.cos (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) =
      -((N : ℝ) + 1) / 2) ∧
    (∑ r ∈ Icc 1 N, (r : ℝ) * Real.sin (2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1))) =
      -((N : ℝ) + 1) * Real.cot (π * (n : ℝ) / ((N : ℝ) + 1)) / 2) := by
  have harg : ∀ r : ℕ, 2 * π * ((r : ℝ) * ((n : ℝ) / ((N : ℝ) + 1))) =
      2 * π * (n : ℝ) * ((r : ℝ) / ((N : ℝ) + 1)) := fun _ => by ring
  have h0 := sum_grid_fourierChar_zero hn1 hnN
  have h1 := sum_grid_mul_fourierChar hn1 hnN
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [fourierChar_re, harg] using congrArg Complex.re h0
  · simpa [fourierChar_im, harg] using congrArg Complex.im h0
  · have hr := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      fourierChar_re, harg, mul_zero, zero_mul, mul_one, sub_zero, add_zero] at hr
    linarith
  · have hi := congrArg Complex.im h1
    simp only [Complex.im_sum, Complex.mul_im, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      fourierChar_im, harg, mul_zero, zero_mul, mul_one, add_zero, zero_add] at hi
    linarith

private theorem sum_grid_eval {N : ℕ} (p : RealTrigPoly N) :
    p.eval 0 + ∑ r ∈ Icc 1 N, p.eval ((r : ℝ) / ((N : ℝ) + 1)) = ((N : ℝ) + 1) * p.constTerm := by
  simp only [RealTrigPoly.eval, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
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

/-! ### Periodic Fejér kernel -/

/-- The `1`-periodic Fejér kernel of degree at most `N` ([Vaaler1985], eq. (6.5), p. 206), expressed
via `Polynomial.fejerKernel`. -/
noncomputable def periodicFejerKernel (N : ℕ) (x : ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) * Polynomial.fejerKernel (N + 1) (2 * π * x)

/-- Definition of `periodicFejerKernel` in terms of `Polynomial.fejerKernel`. -/
theorem periodicFejerKernel_eq (N : ℕ) (x : ℝ) :
    periodicFejerKernel N x = ((N + 1 : ℕ) : ℝ) * Polynomial.fejerKernel (N + 1) (2 * π * x) := by
  rfl

/-- `periodicFejerKernel N x` is everywhere nonnegative. -/
theorem periodicFejerKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ periodicFejerKernel N x :=
  mul_nonneg (by positivity) (Polynomial.fejerKernel_nonneg (Nat.succ_pos N) _)

/-- At `x = 0`, `periodicFejerKernel N 0 = N + 1`. -/
theorem periodicFejerKernel_zero (N : ℕ) : periodicFejerKernel N 0 = (N : ℝ) + 1 := by
  rw [periodicFejerKernel, mul_zero, Polynomial.fejerKernel_zero (Nat.succ_pos N), mul_one]
  push_cast; rfl

private theorem periodicFejerKernel_neg (N : ℕ) (x : ℝ) :
    periodicFejerKernel N (-x) = periodicFejerKernel N x := by
  simp [periodicFejerKernel, mul_neg, Polynomial.fejerKernel_neg]

private noncomputable def fejerPoly (N : ℕ) : RealTrigPoly N where
  constTerm := 1
  cosCoeff k := 2 * (1 - (k.val + 1 : ℝ) / ((N : ℝ) + 1))
  sinCoeff := 0

private theorem eval_fejerPoly (N : ℕ) (x : ℝ) :
    (fejerPoly N).eval x = periodicFejerKernel N x := by
  rw [periodicFejerKernel, Polynomial.mul_fejerKernel_eq (Nat.succ_pos N)]
  simp only [fejerPoly, RealTrigPoly.eval, Pi.zero_apply, zero_mul, add_zero]
  congr 1
  rw [mul_sum, show Ico 1 (N + 1) = Icc 1 N from rfl, ← sum_fin_eq_Icc]
  refine sum_congr rfl fun k _ => ?_
  push_cast; ring_nf

private theorem differentiable_periodicFejerKernel (N : ℕ) :
    Differentiable ℝ (periodicFejerKernel N) := by
  have hfk : periodicFejerKernel N = (fejerPoly N).eval := funext fun z => (eval_fejerPoly N z).symm
  exact hfk ▸ (fejerPoly N).differentiable

private theorem norm_sq_geom_sum_fourierChar (N : ℕ) (x : ℝ) :
    ‖∑ j ∈ range (N + 1), (Real.fourierChar ((j : ℝ) * x) : ℂ)‖ ^ 2 =
      ((N : ℝ) + 1) * periodicFejerKernel N x := by
  have hexp : ∀ n : ℕ, ((n : ℝ) + 1) * periodicFejerKernel n x =
      ((n : ℝ) + 1) + 2 * ∑ m ∈ Icc 1 n, (((n : ℝ) + 1) - m) * Real.cos (2 * π * m * x) := by
    intro n
    rw [← eval_fejerPoly]
    simp only [fejerPoly, RealTrigPoly.eval, Pi.zero_apply, zero_mul, add_zero, mul_add, mul_one,
      mul_sum]
    congr 1
    rw [← sum_fin_eq_Icc]
    refine sum_congr rfl fun k _ => ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hn]
  rw [hexp]
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, norm_add_sq_real, ih, Circle.norm_coe, one_pow,
      sum_Icc_succ_top (Nat.succ_pos k), Complex.inner, map_sum,
      mul_sum (a := (Real.fourierChar (((k + 1 : ℕ) : ℝ) * x) : ℂ)), Complex.re_sum]
    have hre : ∑ j ∈ range (k + 1),
        ((Real.fourierChar (((k + 1 : ℕ) : ℝ) * x) : ℂ) *
          starRingEnd ℂ (Real.fourierChar ((j : ℝ) * x) : ℂ)).re =
        ∑ m ∈ Icc 1 (k + 1), Real.cos (2 * π * (m : ℝ) * x) := by
      refine sum_nbij (fun j => k + 1 - j)
        (fun j hj => by have := mem_range.mp (mem_coe.mp hj); simp only [mem_Icc]; omega)
        (fun a ha b hb h => by
          dsimp only at h
          have := mem_range.mp (mem_coe.mp ha); have := mem_range.mp (mem_coe.mp hb); omega)
        (fun m hm => by
          obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_coe.mp hm)
          exact ⟨k + 1 - m, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩)
        fun j hj => ?_
      have hj' := mem_range.mp (mem_coe.mp hj)
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
        ← AddChar.map_add_eq_mul, fourierChar_re]
      exact congrArg Real.cos (by rw [Nat.cast_sub hj'.le]; push_cast; ring)
    rw [hre]
    push_cast
    rw [sum_Icc_succ_top (Nat.succ_pos k), mul_add, mul_sum, mul_add]
    have hcombine : ∑ i ∈ Icc 1 k, 2 * ((k + 1 - (i : ℝ)) * Real.cos (2 * π * (i : ℝ) * x)) +
        ∑ i ∈ Icc 1 k, 2 * Real.cos (2 * π * (i : ℝ) * x) =
        2 * ∑ i ∈ Icc 1 k, ((k : ℝ) + 1 + 1 - (i : ℝ)) * Real.cos (2 * π * (i : ℝ) * x) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [show Nat.succ 0 = 1 from rfl, mul_sum (s := Icc 1 k) (a := (2 : ℝ))]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- Closed-form identity for the periodic Fejér kernel ([Vaaler1985], eq. (6.5), p. 206):
`k_N(x) * sin (π x) ^ 2 = sin (π (N + 1) x) ^ 2 / (N + 1)`. -/
theorem periodicFejerKernel_mul_sq_sin (N : ℕ) (x : ℝ) :
    periodicFejerKernel N x * Real.sin (π * x) ^ 2 =
      Real.sin (π * ((N : ℝ) + 1) * x) ^ 2 / ((N : ℝ) + 1) := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let w : ℂ := (Real.fourierChar x : ℂ)
  have hgeom := congrArg (fun z : ℂ => ‖z‖ ^ 2) (geom_sum_mul w (N + 1))
  dsimp only [w] at hgeom
  simp only [norm_mul, mul_pow, fourierChar_pow_nat, norm_sq_geom_sum_fourierChar] at hgeom
  have hw1 : ‖(Real.fourierChar x : ℂ) - 1‖ = 2 * |Real.sin (π * x)| := by
    simpa using norm_fourierChar_sub_eq x 0
  have hwM : ‖(Real.fourierChar (((N + 1 : ℕ) : ℝ) * x) : ℂ) - 1‖ =
      2 * |Real.sin (π * ((N : ℝ) + 1) * x)| := by
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using
      norm_fourierChar_sub_eq (((N + 1 : ℕ) : ℝ) * x) 0
  rw [hw1, hwM] at hgeom
  simp only [mul_pow, sq_abs] at hgeom
  rw [eq_div_iff (ne_of_gt hM)]
  nlinarith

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

private theorem deriv_periodicFejerKernel_grid {N r : ℕ} (hr : r ≤ N) :
    deriv (periodicFejerKernel N) ((r : ℝ) / ((N : ℝ) + 1)) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have h0 := deriv_neg_of_even (periodicFejerKernel_neg N)
      (differentiable_periodicFejerKernel N) 0
    simp only [neg_zero, Nat.cast_zero, zero_div] at h0 ⊢
    linarith
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [periodicFejerKernel_grid_eq_zero (by omega) hr]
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
    have hlt := Int.fract_lt_one x
    have h1 : 1 - Int.fract x ≠ 0 := by linarith
    simp only [h, h1, ↓reduceIte]
    ring

private theorem fract_add_one_of_neg {u : ℝ} (hu1 : -1 < u) (hu0 : u < 0) :
    Int.fract u = u + 1 := by
  rw [← Int.fract_add_one u, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private theorem sawtooth_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sawtooth x = x - 1 / 2 := by
  simp [sawtooth, Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩, ne_of_gt hx0]

private theorem intervalIntegrable_sawtooth_Icc :
    IntervalIntegrable sawtooth MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2) := by
  have h1 : IntervalIntegrable sawtooth MeasureTheory.volume (-1 / 2 : ℝ) 0 := by
    refine ((by fun_prop : Continuous fun x : ℝ => x + 1 / 2).intervalIntegrable _ _).congr_ae ?_
    have hne : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.uIoc (-1 / 2 : ℝ) 0), x ≠ 0 := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc, hne] with x hx hx0
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hx
    have hfr := fract_add_one_of_neg (by linarith [hx.1]) (lt_of_le_of_ne hx.2 hx0)
    simp [sawtooth, hfr, show x + 1 ≠ 0 by linarith [hx.1]]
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
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t / 2) (x - 1 / 2) x := fun x _ => by
      have hsub : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t / 2)
          ((2 : ℕ) * x ^ (2 - 1) / 2 - 1 / 2) x :=
        ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_id x).div_const 2)
      exact hsub.congr_deriv (by simp)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    norm_num
  have hper := sawtooth_periodic.intervalIntegral_add_eq a 0
  rw [zero_add] at hper
  exact hper.trans h01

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
  simp only [vaalerSawtoothPoly, RealTrigPoly.eval, Pi.zero_apply, zero_mul, zero_add, neg_mul,
    sum_neg_distrib]

/-- Complex exponential form of `vaalerSawtoothPoly`, matching the displayed formula in
[Vaaler1985], Theorem 18, p. 210:
`∑_{n=-N, n≠0}^N (-2 π i n)⁻¹ Ĵ(n / (N + 1)) e(n x)`. -/
theorem vaalerSawtoothPoly_eval_complex (N : ℕ) (x : ℝ) :
    ((vaalerSawtoothPoly N).eval x : ℂ) =
      ∑ n ∈ (Icc (-(N : ℤ)) N).erase 0,
        (-2 * (π : ℂ) * Complex.I * (n : ℂ))⁻¹ *
          (vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) : ℂ) *
          (Real.fourierChar ((n : ℝ) * x) : ℂ) := by
  have hsplit : (Icc (-(N : ℤ)) N).erase 0 = (Icc 1 (N : ℤ)) ∪ (Icc 1 (N : ℤ)).image Neg.neg := by
    ext n
    simp only [mem_erase, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hn0, _, _⟩
      rcases lt_or_gt_of_ne hn0 with _ | _
      · exact Or.inr ⟨-n, by omega, neg_neg n⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · rintro (⟨_, _⟩ | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega
  have hdisj : Disjoint (Icc 1 (N : ℤ)) ((Icc 1 (N : ℤ)).image Neg.neg) :=
    disjoint_left.mpr fun _ h1 h2 => by
      simp only [mem_Icc, mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h2
      omega
  rw [hsplit, sum_union hdisj, sum_image (fun _ _ _ _ h => neg_inj.mp h), ← sum_add_distrib,
    vaalerSawtoothPoly_eval, Complex.ofReal_neg, Complex.ofReal_sum, ← sum_neg_distrib]
  refine sum_nbij (fun k : Fin N => ((k.val : ℤ) + 1)) (fun k _ => by have := k.isLt; simp)
    (fun a _ b _ h => Fin.ext (by
      have h' : (a.val : ℤ) + 1 = (b.val : ℤ) + 1 := h
      omega))
    (fun m hm => by
      obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_coe.mp hm)
      refine ⟨⟨(m - 1).toNat, by omega⟩, by simp, ?_⟩
      dsimp only
      omega) fun k _ => ?_
  set m : ℝ := (k.val : ℝ) + 1
  have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcast : (((k.val : ℤ) + 1 : ℤ) : ℝ) = m := by
    simp only [m]
    push_cast
    rfl
  have hcastC : (((k.val : ℤ) + 1 : ℤ) : ℂ) = (m : ℂ) := by
    simp only [m]
    push_cast
    rfl
  simp only [Int.cast_neg, hcast, hcastC, neg_div, vaalerJHat_neg, neg_mul, fourierChar_eq_cos_sin,
    mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    ← mul_assoc]
  field_simp [hm, hpi, Complex.I_ne_zero]
  ring

private theorem vaalerSawtoothPoly_neg (N : ℕ) (x : ℝ) :
    (vaalerSawtoothPoly N).eval (-x) = -(vaalerSawtoothPoly N).eval x := by
  simp [vaalerSawtoothPoly_eval, mul_neg, Real.sin_neg]

/-- Evaluation of `sawtoothMajorant N`. -/
theorem sawtoothMajorant_eval (N : ℕ) (x : ℝ) :
    (sawtoothMajorant N).eval x =
      (vaalerSawtoothPoly N).eval x + (1 / (2 * (N : ℝ) + 2)) * periodicFejerKernel N x := by
  simp only [sawtoothMajorant, RealTrigPoly.eval_add, RealTrigPoly.eval_smul, eval_fejerPoly]

/-- The constant term (unit-interval integral) of `sawtoothMajorant N` is `1 / (2 N + 2)`. -/
theorem sawtoothMajorant_constTerm (N : ℕ) :
    (sawtoothMajorant N).constTerm = 1 / (2 * (N : ℝ) + 2) := by
  simp [sawtoothMajorant, RealTrigPoly.add, RealTrigPoly.smul, vaalerSawtoothPoly, fejerPoly]

private theorem sawtoothMajorant_eval_zero (N : ℕ) : (sawtoothMajorant N).eval 0 = 1 / 2 := by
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
  have hexp : ∀ r : ℕ, ((r : ℝ) / M - 1 / 2) * (periodicFejerKernel N (x - (r : ℝ) / M) / M) =
      (1 / M) * (((r : ℝ) / M - 1 / 2) * 1 +
        ∑ k : Fin N, 2 * (1 - (k.val + 1 : ℝ) / M) *
          (Real.cos (2 * π * (k.val + 1 : ℝ) * x) *
              (((r : ℝ) / M - 1 / 2) * Real.cos (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / M))) +
            Real.sin (2 * π * (k.val + 1 : ℝ) * x) *
              (((r : ℝ) / M - 1 / 2) * Real.sin (2 * π * (k.val + 1 : ℝ) * ((r : ℝ) / M))))) := by
    intro r
    rw [← eval_fejerPoly]
    simp only [fejerPoly, RealTrigPoly.eval, Pi.zero_apply, zero_mul, add_zero]
    rw [← mul_div_assoc, mul_add, add_div, mul_sum, sum_div, mul_add, mul_sum, mul_one]
    congr 1
    · ring
    · refine sum_congr rfl fun k _ => ?_
      rw [mul_sub (2 * π * (k.val + 1 : ℝ)), Real.cos_sub]
      simp only [M]
      ring
  rw [sum_congr rfl fun r _ => hexp r, ← mul_sum, sum_add_distrib,
    show ∑ r ∈ Icc 1 N, ((r : ℝ) / M - 1 / 2) * 1 = 0 by
      simpa only [mul_one] using sum_grid_centered N,
    zero_add, sum_comm, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hcs := sum_grid_cos_sin (N := N) (n := k.val + 1) (by omega) k.isLt
  simp only [Nat.cast_add, Nat.cast_one] at hcs
  simp only [← mul_sum]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hlin : ∀ f : ℕ → ℝ, ∑ r ∈ Icc 1 N, ((r : ℝ) / M - 1 / 2) * f r =
      (1 / M) * ∑ r ∈ Icc 1 N, (r : ℝ) * f r - (1 / 2) * ∑ r ∈ Icc 1 N, f r := fun f => by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hlin, hlin, hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2]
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
  simp only [vaalerJHat, ne_of_gt ht_pos, ↓reduceIte, abs_of_pos ht_pos, ht_lt, ← mul_div_assoc π]
  field_simp [Real.pi_ne_zero, ne_of_gt hk_pos, ne_of_gt hM]

private theorem sawtoothMajorant_grid_val {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    (sawtoothMajorant N).eval ((s : ℝ) / ((N : ℝ) + 1)) = (s : ℝ) / ((N : ℝ) + 1) - 1 / 2 := by
  set M : ℝ := (N : ℝ) + 1
  have hM : M ≠ 0 := by positivity
  have hsin_sum : ∑ k : Fin N, Real.sin (2 * π * (k.val + 1 : ℝ) * ((s : ℝ) / M)) = 0 := by
    rw [← (sum_grid_cos_sin hs1 hsN).2.1, ← sum_fin_eq_Icc]
    exact sum_congr rfl fun k _ => congrArg Real.sin (by push_cast; ring)
  rw [sawtoothMajorant_eval, periodicFejerKernel_grid_eq_zero hs1 hsN, mul_zero, add_zero,
    vaalerSawtoothPoly_hermite, hsin_sum, mul_zero, sub_zero, sum_eq_single s]
  · rw [← sub_div, sub_self, zero_div, periodicFejerKernel_zero, div_self hM, mul_one]
  · intro r hr hrs
    rw [← sub_div, periodicFejerKernel_grid_sub (mem_Icc.mp hr).2 hsN, ite_eq_right_iff.mpr
      (fun h => absurd h hrs), zero_div, mul_zero]
  · intro hnot; exact absurd (mem_Icc.mpr ⟨hs1, hsN⟩) hnot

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
    have hcomp := (((hdk (xs - (r : ℝ) / M)).hasDerivAt.comp xs
      ((hasDerivAt_id xs).sub_const _)).div_const M).const_mul ((r : ℝ) / M - 1 / 2)
    have hrN : r ≤ N := (mem_Icc.mp hr).2
    have hdz : deriv (periodicFejerKernel N) (xs - (r : ℝ) / M) = 0 := by
      rcases le_or_gt r s with hle | hgt
      · rw [show xs - (r : ℝ) / M = ((s - r : ℕ) : ℝ) / M by
          simp only [xs, Nat.cast_sub hle]
          ring]
        exact deriv_periodicFejerKernel_grid (by omega)
      · rw [show xs - (r : ℝ) / M = -(((r - s : ℕ) : ℝ) / M) by
            simp only [xs, Nat.cast_sub hgt.le]
            ring,
          deriv_neg_of_even (periodicFejerKernel_neg N) hdk,
          deriv_periodicFejerKernel_grid (by omega), neg_zero]
    simpa only [Function.comp_def, id_eq, hdz, mul_one, zero_div, mul_zero] using hcomp
  have hcos_sum : ∑ k : Fin N, 2 * π * (k.val + 1 : ℝ) *
      Real.cos (2 * π * (k.val + 1 : ℝ) * xs) = -(π * M) := by
    have h := congrArg (2 * π * ·) (sum_grid_cos_sin hs1 hsN).2.2.1
    rw [← sum_fin_eq_Icc, mul_sum] at h
    refine (sum_congr rfl fun k _ => ?_).trans (by linarith)
    simp only [xs, Nat.cast_add, Nat.cast_one]
    rw [show 2 * π * (k.val + 1 : ℝ) * ((s : ℝ) / M) =
      2 * π * (s : ℝ) * ((k.val + 1 : ℝ) / ((N : ℝ) + 1)) by ring]
    ring
  have hdsin : HasDerivAt (fun x => ∑ k : Fin N, Real.sin (2 * π * (k.val + 1 : ℝ) * x))
      (-(π * M)) xs := by
    rw [← hcos_sum]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have ha : HasDerivAt (fun x => 2 * π * (k.val + 1 : ℝ) * x) (2 * π * (k.val + 1 : ℝ)) xs := by
      simpa using (hasDerivAt_id xs).const_mul (2 * π * (k.val + 1 : ℝ))
    exact ha.sin.congr_deriv (mul_comm _ _)
  have htot : HasDerivAt (sawtoothMajorant N).eval
      (0 - 1 / (π * M) * -(π * M) + 1 / (2 * (N : ℝ) + 2) * 0) xs :=
    ((hdlag.fun_sub (hdsin.const_mul (1 / (π * M)))).fun_add
      ((deriv_periodicFejerKernel_grid hsN ▸ (hdk xs).hasDerivAt).const_mul
        (1 / (2 * (N : ℝ) + 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by
        rw [sawtoothMajorant_eval, vaalerSawtoothPoly_hermite])
  rw [htot.deriv]
  field_simp [Real.pi_ne_zero, hM]
  ring

private theorem sawtoothMajorant_deriv_zero_nonpos (N : ℕ) :
    deriv (sawtoothMajorant N).eval 0 ≤ 0 := by
  have hv' : deriv (vaalerSawtoothPoly N).eval 0 =
      -2 * ∑ k : Fin N, vaalerJHat ((k.val + 1 : ℝ) / ((N : ℝ) + 1)) := by
    rw [(vaalerSawtoothPoly N).deriv_eval]
    simp only [RealTrigPoly.derivPoly, vaalerSawtoothPoly, RealTrigPoly.eval, Pi.zero_apply,
      mul_zero, zero_add, add_zero, Real.cos_zero, mul_one, mul_neg, neg_mul, Real.sin_zero,
      neg_zero, sum_neg_distrib]
    rw [mul_sum]
    refine congrArg Neg.neg (sum_congr rfl fun k _ => ?_)
    have : π * (k.val + 1 : ℝ) ≠ 0 := by positivity
    field_simp [this]
  have hd_fej : HasDerivAt (periodicFejerKernel N) 0 0 := by
    have h0 : deriv (periodicFejerKernel N) 0 = 0 := by
      simpa using deriv_periodicFejerKernel_grid (N := N) (r := 0) (Nat.zero_le N)
    simpa only [h0] using (differentiable_periodicFejerKernel N 0).hasDerivAt
  have htot := (((vaalerSawtoothPoly N).differentiable 0).hasDerivAt.add
    (hd_fej.const_mul (1 / (2 * (N : ℝ) + 2)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (sawtoothMajorant_eval N))
  rw [htot.deriv, hv', mul_zero, add_zero]
  linarith [sum_nonneg fun k (_ : k ∈ (univ : Finset (Fin N))) =>
    vaalerJHat_nonneg ((k.val + 1 : ℝ) / ((N : ℝ) + 1))]

private theorem sign_flip_across_simple_zero {h : ℝ → ℝ} {l a u : ℝ}
    (hd : Differentiable ℝ h) (hla : l < a) (hau : a < u) (ha : h a = 0) (hda : deriv h a ≠ 0)
    (hleft : ∀ x ∈ Set.Ioo l a, h x < 0) (hright_ne : ∀ x ∈ Set.Ioo a u, h x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a u) : 0 < h x := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd a).hasDerivAt).congr (slope_def_field h a)
  have hd_nonneg : 0 ≤ deriv h a := ge_of_tendsto
    (hslope.mono_left (nhdsWithin_mono a fun _ ht => ne_of_lt ht))
    (by
      filter_upwards [Ioo_mem_nhdsLT hla] with t ht
      rw [ha, sub_zero]
      exact div_nonneg_of_nonpos (hleft t ht).le (by linarith [ht.2]))
  have hd_pos : 0 < deriv h a := lt_of_le_of_ne hd_nonneg (Ne.symm hda)
  have hev := (hslope.mono_left
    (nhdsWithin_mono (s := Set.Ioi a) a fun _ ht => ne_of_gt ht)).eventually (lt_mem_nhds hd_pos)
  obtain ⟨y, hy_mem, hy_q⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hau) hev).exists
  have hy_pos : 0 < h y := by
    rw [ha, sub_zero] at hy_q
    exact (div_pos_iff_of_pos_right (by linarith [hy_mem.1])).mp hy_q
  by_contra hx_le
  have hx_neg : h x < 0 := lt_of_le_of_ne (not_lt.mp hx_le) (hright_ne x hx)
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; linarith) with hxy | hyx
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hxy.le hd.continuous.continuousOn ⟨hx_neg, hy_pos⟩
    exact hright_ne z ⟨hx.1.trans hz.1, hz.2.trans hy_mem.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo' hyx.le hd.continuous.continuousOn ⟨hx_neg, hy_pos⟩
    exact hright_ne z ⟨hy_mem.1.trans hz.1, hz.2.trans hx.2⟩ hz0

private theorem alternating_of_full_zeros {N : ℕ} {fp : RealTrigPoly N}
    {p : Fin (2 * N + 2) → ℝ} (hp : StrictMono p) (hp0 : p 0 = 0)
    (hp1 : p ⟨2 * N + 1, by omega⟩ = 1) (hf0 : fp.eval 0 < 0)
    (hzero : ∀ i : Fin (2 * N), fp.eval (p ⟨i.val + 1, by omega⟩) = 0) :
    ∀ j : Fin (2 * N + 1), ∀ t ∈ Set.Ioo (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩),
      0 < (-1 : ℝ) ^ (j.val + 1) * fp.eval t := by
  let S : Finset ℝ := univ.image fun i : Fin (2 * N) => p ⟨i.val + 1, by omega⟩
  have hS_card : S.card = 2 * N := by
    rw [card_image_of_injective _ fun a b h =>
      Fin.ext (by have := congrArg Fin.val (hp.injective h); dsimp at this; omega), card_fin]
  have hS_sub : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 1 := fun t ht => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact ⟨hp0 ▸ (hp (Fin.mk_lt_mk.mpr (Nat.succ_pos _))).le,
      hp1 ▸ hp (Fin.mk_lt_mk.mpr (by omega))⟩
  have hS_zero : ∀ t ∈ S, fp.eval t = 0 := fun t ht => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact hzero i
  have hne_pt : ∃ x₀, fp.eval x₀ ≠ 0 := ⟨0, ne_of_lt hf0⟩
  have hones : ∀ T : Finset ℝ, T.card ≤ ∑ t ∈ T, (if deriv fp.eval t = 0 then (2 : ℕ) else 1) :=
    fun T => by
      simpa using sum_le_sum (s := T) fun t _ => (by split_ifs <;> omega :
        1 ≤ if deriv fp.eval t = 0 then (2 : ℕ) else 1)
  have hsimple : ∀ i : Fin (2 * N), deriv fp.eval (p ⟨i.val + 1, by omega⟩) ≠ 0 := fun i hdi => by
    have hmem : p ⟨i.val + 1, by omega⟩ ∈ S := mem_image_of_mem _ (mem_univ i)
    have hbd := fp.sum_root_weights_le hne_pt S hS_sub hS_zero
    rw [← add_sum_erase _ _ hmem] at hbd
    simp only [hdi, ↓reduceIte] at hbd
    have hge := hones (S.erase (p ⟨i.val + 1, by omega⟩))
    rw [card_erase_of_mem hmem, hS_card] at hge
    omega
  have honly : ∀ j (hj : j ≤ 2 * N) t,
      t ∈ Set.Ioo (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩) → fp.eval t ≠ 0 := fun j hj t ht hft => by
    have htS : t ∉ S := fun h => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      have h1 : j < i.val + 1 := hp.lt_iff_lt.mp ht.1
      have h2 : i.val + 1 < j + 1 := hp.lt_iff_lt.mp ht.2
      omega
    have htI : t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(hp0 ▸ hp.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))).trans ht.1.le,
        ht.2.trans_le (hp1 ▸ hp.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
    have hbd := fp.sum_root_weights_le hne_pt (insert t S)
      (fun u hu => (mem_insert.mp hu).elim (· ▸ htI) (hS_sub u))
      (fun u hu => (mem_insert.mp hu).elim (· ▸ hft) (hS_zero u))
    have hge := hones (insert t S)
    rw [card_insert_of_notMem htS, hS_card] at hge
    omega
  suffices ∀ j (hj : j ≤ 2 * N), ∀ t ∈ Set.Ioo (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩),
      0 < (-1 : ℝ) ^ (j + 1) * fp.eval t from fun j => this j.val (by omega)
  intro j
  induction j with
  | zero =>
    intro _ t ht
    simp only [zero_add, pow_one, neg_mul, one_mul, Left.neg_pos_iff]
    by_contra hge
    have hpos : 0 < fp.eval t := lt_of_le_of_ne (not_lt.mp hge) (honly 0 (Nat.zero_le _) t ht).symm
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo ht.1.le fp.differentiable.continuous.continuousOn
      ⟨hp0.symm ▸ hf0, hpos⟩
    exact honly 0 (Nat.zero_le _) z ⟨hz.1, hz.2.trans ht.2⟩ hz0
  | succ j ih =>
    intro hj t ht
    let s : ℝ := (-1 : ℝ) ^ j
    have hs_ne : s ≠ 0 := pow_ne_zero j (by norm_num)
    rw [show (-1 : ℝ) ^ (j + 1 + 1) = s by simp only [s]; ring]
    refine sign_flip_across_simple_zero (h := fun u => s * fp.eval u)
      (l := p ⟨j, by omega⟩) (a := p ⟨j + 1, by omega⟩) (u := p ⟨j + 1 + 1, by omega⟩)
      (fp.differentiable.const_mul s) (hp (Fin.mk_lt_mk.mpr (by omega)))
      (hp (Fin.mk_lt_mk.mpr (by omega))) (by simp [hzero ⟨j, by omega⟩])
      (by
        rw [((fp.differentiable _).hasDerivAt.const_mul s).deriv]
        exact mul_ne_zero hs_ne (hsimple ⟨j, by omega⟩))
      (fun u hu => by
        have := ih (by omega) u hu
        rw [pow_succ, mul_neg_one] at this
        linarith)
      (fun u hu => mul_ne_zero hs_ne (honly (j + 1) hj u hu)) ht

private theorem exists_subinterval {K : ℕ} (p : Fin (K + 2) → ℝ) {x : ℝ}
    (hx0 : p 0 ≤ x) (hx1 : x ≤ p ⟨K + 1, by omega⟩) :
    ∃ j : Fin (K + 1), p ⟨j.val, by omega⟩ ≤ x ∧ x ≤ p ⟨j.val + 1, by omega⟩ := by
  induction K with
  | zero => exact ⟨0, hx0, hx1⟩
  | succ k ih =>
    by_cases h : x ≤ p ⟨k + 1, by omega⟩
    · obtain ⟨j, hj1, hj2⟩ := ih (fun i => p ⟨i.val, by omega⟩) hx0 h
      exact ⟨⟨j.val, by omega⟩, hj1, hj2⟩
    · exact ⟨⟨k + 1, by omega⟩, le_of_not_ge h, hx1⟩

private noncomputable def interlacedGrid (N : ℕ) (ξ : Fin N → ℝ) : Fin (2 * N + 2) → ℝ := fun i =>
  if h0 : i.val = 0 then 0
  else if h1 : i.val = 2 * N + 1 then 1
  else if h2 : i.val % 2 = 1 then (((i.val - 1) / 2 + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
  else ξ ⟨(i.val - 2) / 2, by have := i.isLt; omega⟩

private theorem strictMono_interlacedGrid {N : ℕ} (hN : N ≠ 0) {ξ : Fin N → ℝ}
    (hξ : ∀ k : Fin N, ξ k ∈ Set.Ioo ((k.val + 1 : ℝ) / ((N : ℝ) + 1))
      ((k.val + 2 : ℝ) / ((N : ℝ) + 1))) : StrictMono (interlacedGrid N ξ) := by
  set M : ℝ := (N : ℝ) + 1
  have hM : (0 : ℝ) < M := by positivity
  refine Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ => ?_
  change interlacedGrid N ξ ⟨i, by omega⟩ < interlacedGrid N ξ ⟨i + 1, by omega⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [interlacedGrid, ↓reduceDIte, show 0 + 1 ≠ 0 by omega,
      show 0 + 1 ≠ 2 * N + 1 by omega, show (0 + 1) % 2 = 1 by omega]
    positivity
  · by_cases him : i = 2 * N
    · subst him
      simp only [interlacedGrid, show 2 * N ≠ 0 by omega, ↓reduceDIte,
        show 2 * N ≠ 2 * N + 1 by omega, show (2 * N) % 2 ≠ 1 by omega,
        show 2 * N + 1 ≠ 0 by omega]
      have h := (hξ ⟨(2 * N - 2) / 2, by omega⟩).2
      have heq : ((((2 * N - 2) / 2 : ℕ) : ℝ) + 2) / M = 1 := by
        rw [show (2 * N - 2) / 2 = N - 1 by omega, Nat.cast_sub (by omega : 1 ≤ N)]
        push_cast; simp only [M]; field_simp [ne_of_gt hM]; ring
      linarith
    · by_cases hodd : i % 2 = 1
      · simp only [interlacedGrid, hi0, ↓reduceDIte, show i ≠ 2 * N + 1 by omega, hodd,
          show i + 1 ≠ 0 by omega, show i + 1 ≠ 2 * N + 1 by omega, show (i + 1) % 2 ≠ 1 by omega]
        have h := (hξ ⟨(i + 1 - 2) / 2, by omega⟩).1
        rw [show (i - 1) / 2 = (i + 1 - 2) / 2 by omega]; push_cast; exact h
      · simp only [interlacedGrid, hi0, ↓reduceDIte, show i ≠ 2 * N + 1 by omega, hodd,
          show i + 1 ≠ 0 by omega, show i + 1 ≠ 2 * N + 1 by omega, show (i + 1) % 2 = 1 by omega]
        have h := (hξ ⟨(i - 2) / 2, by omega⟩).2
        rw [show (i + 1 - 1) / 2 + 1 = (i - 2) / 2 + 2 by omega]; push_cast; exact h

private theorem sawtoothMajorant_ge_linear (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - 1 / 2 ≤ (sawtoothMajorant N).eval x := by
  let g : ℝ → ℝ := fun t => (sawtoothMajorant N).eval t - (t - 1 / 2)
  suffices 0 ≤ g x from sub_nonneg.mp this
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [g, RealTrigPoly.eval, univ_eq_empty, sum_empty, add_zero, sawtoothMajorant_constTerm]
    linarith
  set M : ℝ := (N : ℝ) + 1
  have hM : (0 : ℝ) < M := by positivity
  let fp : RealTrigPoly N := (sawtoothMajorant N).derivPoly.sub (RealTrigPoly.const N 1)
  have hgd : ∀ t, HasDerivAt g (fp.eval t) t := fun t => by
    simpa [fp, RealTrigPoly.eval_sub, RealTrigPoly.eval_const] using
      ((sawtoothMajorant N).hasDerivAt_eval t).fun_sub ((hasDerivAt_id t).sub_const (1 / 2))
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (hgd t).continuousAt
  have hdiv1 : ((N + 1 : ℕ) : ℝ) / M = 1 := by
    simp only [M, Nat.cast_add, Nat.cast_one, div_self (ne_of_gt hM)]
  have hg1 : g 1 = 0 := by
    have h1 : (sawtoothMajorant N).eval 1 = 1 / 2 := by
      simpa [sawtoothMajorant_eval_zero] using (sawtoothMajorant N).periodic 0
    simp only [g, h1]
    ring
  have hg_grid : ∀ r : ℕ, 1 ≤ r → r ≤ N + 1 → g ((r : ℝ) / M) = 0 := fun r hr1 hrM => by
    rcases eq_or_lt_of_le hrM with rfl | hlt
    · rwa [hdiv1]
    · dsimp only [g, M]
      rw [sawtoothMajorant_grid_val hr1 (by omega), sub_self]
  have hrolle : ∀ k : Fin N, ∃ ξ ∈ Set.Ioo ((k.val + 1 : ℝ) / M) ((k.val + 2 : ℝ) / M),
      fp.eval ξ = 0 := fun k => by
    have h1 := hg_grid (k.val + 1) (by omega) (by omega)
    have h2 := hg_grid (k.val + 2) (by omega) (by omega)
    push_cast at h1 h2
    obtain ⟨ξ, hξ, hd0⟩ := exists_deriv_eq_zero
      (div_lt_div_of_pos_right (show (k.val + 1 : ℝ) < k.val + 2 by linarith) hM)
      hcont.continuousOn (by linarith)
    exact ⟨ξ, hξ, by rwa [(hgd ξ).deriv] at hd0⟩
  choose ξ hξ_mem hξ_zero using hrolle
  let p := interlacedGrid N ξ
  have hp_mono : StrictMono p := strictMono_interlacedGrid hN0 hξ_mem
  have hp0 : p 0 = 0 := by simp [p, interlacedGrid]
  have hp1 : p ⟨2 * N + 1, by omega⟩ = 1 := by simp [p, interlacedGrid]
  have hfp0 : fp.eval 0 < 0 := by
    simp only [fp, RealTrigPoly.eval_sub, RealTrigPoly.eval_const, ← RealTrigPoly.deriv_eval]
    linarith [sawtoothMajorant_deriv_zero_nonpos N]
  have hp_zero : ∀ i : Fin (2 * N), fp.eval (p ⟨i.val + 1, by omega⟩) = 0 := fun i => by
    simp only [p, interlacedGrid, show i.val + 1 ≠ 0 by omega, ↓reduceDIte,
      show i.val + 1 ≠ 2 * N + 1 by omega]
    split_ifs with hodd
    · simp only [fp, RealTrigPoly.eval_sub, RealTrigPoly.eval_const, ← RealTrigPoly.deriv_eval,
        sawtoothMajorant_grid_deriv (by omega) (show (i.val + 1 - 1) / 2 + 1 ≤ N by omega),
        sub_self]
    · exact hξ_zero _
  have hsign := alternating_of_full_zeros hp_mono hp0 hp1 hfp0 hp_zero
  obtain ⟨j, hj1, hj2⟩ := exists_subinterval p (hp0 ▸ hx0) (hp1 ▸ hx1)
  have hle_end : p ⟨j.val, by omega⟩ ≤ p ⟨j.val + 1, by omega⟩ := hj1.trans hj2
  have hdiff : Differentiable ℝ g := fun t => (hgd t).differentiableAt
  have hodd_g : ∀ i : ℕ, (hi : i < 2 * N + 2) → i % 2 = 1 → g (p ⟨i, hi⟩) = 0 := fun i hi ho => by
    by_cases hlast : i = 2 * N + 1
    · simpa [p, interlacedGrid, hlast] using hg1
    · simpa [p, interlacedGrid, show i ≠ 0 by omega, hlast, ho] using
        hg_grid ((i - 1) / 2 + 1) (by omega) (by omega)
  by_cases hev : j.val % 2 = 0
  · refine (hodd_g (j.val + 1) (by omega) (by omega)).symm.trans_le
      (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn
        (fun t ht => ?_) ⟨hj1, hj2⟩ ⟨hle_end, le_rfl⟩ hj2)
    rw [interior_Icc] at ht
    have hs := hsign j t ht
    rw [← (hgd t).deriv, pow_succ, Even.neg_one_pow ⟨j.val / 2, by omega⟩] at hs
    linarith
  · refine (hodd_g j.val (by omega) (by omega)).symm.trans_le
      (monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn
        (fun t ht => ?_) ⟨le_rfl, hle_end⟩ ⟨hj1, hj2⟩ hj1)
    rw [interior_Icc] at ht
    have hs := hsign j t ht
    rw [← (hgd t).deriv, Even.neg_one_pow ⟨(j.val + 1) / 2, by omega⟩] at hs
    linarith

private noncomputable def sawtoothUpper (x : ℝ) : ℝ :=
  if Int.fract x = 0 then 1 / 2 else Int.fract x - 1 / 2

private theorem sawtoothUpper_periodic : Function.Periodic sawtoothUpper 1 := fun x => by
  simp only [sawtoothUpper, Int.fract_add_one]

private theorem sawtoothUpper_le_sawtoothMajorant (N : ℕ) (y : ℝ) :
    sawtoothUpper y ≤ (sawtoothMajorant N).eval y := by
  have hy : y = Int.fract y + (⌊y⌋ : ℤ) := by rw [Int.fract]; ring
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [periodic_one_add_int sawtoothUpper_periodic,
    periodic_one_add_int (sawtoothMajorant N).periodic]
  by_cases hf : Int.fract y = 0
  · simp [sawtoothUpper, hf, sawtoothMajorant_eval_zero]
  · simp only [sawtoothUpper, Int.fract_fract, hf, ↓reduceIte]
    exact sawtoothMajorant_ge_linear N (Int.fract_nonneg y) (Int.fract_lt_one y).le

/-! ### Main theorems for the sawtooth polynomial and extremal majorant -/

/-- Vaaler's pointwise error bound ([Vaaler1985], Theorem 18, eq. (7.14), p. 210):
for every `N : ℕ` and `x : ℝ`,
`|(vaalerSawtoothPoly N).eval x - sawtooth x| ≤ (1 / (2 N + 2)) * periodicFejerKernel N x`. -/
theorem abs_vaalerSawtoothPoly_sub_sawtooth_le (N : ℕ) (x : ℝ) :
    |(vaalerSawtoothPoly N).eval x - sawtooth x| ≤
      (1 / (2 * (N : ℝ) + 2)) * periodicFejerKernel N x := by
  have hup : ∀ y : ℝ, sawtooth y ≤ (sawtoothMajorant N).eval y := fun y =>
    (by simp only [sawtooth, sawtoothUpper]; split_ifs <;> linarith :
      sawtooth y ≤ sawtoothUpper y).trans (sawtoothUpper_le_sawtoothMajorant N y)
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
  have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      |>.comp (Filter.tendsto_add_atTop_nat 1)
    exact h.congr fun k => by simp; ring_nf
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by simpa [u] using h0.neg
  have hp_t : Filter.Tendsto (fun k => p.eval (u k)) Filter.atTop (nhds (p.eval 0)) :=
    (p.differentiable.continuous.tendsto 0).comp hu
  have hs_t : Filter.Tendsto (fun k => sawtooth (u k)) Filter.atTop (nhds (1 / 2)) := by
    have heq : ∀ k : ℕ, sawtooth (u k) = 1 / 2 - 1 / ((k : ℝ) + 2) := fun k => by
      rw [show u k = -(1 / ((k : ℝ) + 2)) from rfl, sawtooth_neg,
        sawtooth_of_Ioo (by positivity) (by rw [div_lt_one (by positivity)]; linarith)]
      ring
    simp only [heq]
    simpa using tendsto_const_nhds.sub h0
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
    have hlt : xr < 1 := by
      rw [div_lt_one hM]; exact_mod_cast (by omega : r < N + 1)
    change ∀ᶠ t in nhds xr, p.eval xr - (xr - 1 / 2) ≤ p.eval t - (t - 1 / 2)
    filter_upwards [Ioo_mem_nhds (by positivity : 0 < xr) hlt] with t ht
    rw [hpr, sub_self]
    linarith [hp t, sawtooth_of_Ioo ht.1 ht.2]
  have hd : deriv (fun t => p.eval t - (t - 1 / 2)) xr = deriv p.eval xr - 1 := by
    have hlin : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 xr := (hasDerivAt_id xr).sub_const (1 / 2)
    exact ((p.differentiable xr).hasDerivAt.fun_sub hlin).deriv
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
  have htot := sum_grid_eval p
  rw [heq, show ((N : ℝ) + 1) * (1 / (2 * (N : ℝ) + 2)) = 1 / 2 by
    field_simp [ne_of_gt hM]] at htot
  have hr_le : ∀ r ∈ Icc 1 N,
      (r : ℝ) / ((N : ℝ) + 1) - 1 / 2 ≤ p.eval ((r : ℝ) / ((N : ℝ) + 1)) := fun r hr =>
    grid_le_of_sawtooth_le p hp (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
  have hp0 : p.eval 0 = 1 / 2 := by
    linarith [sum_grid_centered N, half_le_eval_zero_of_sawtooth_le p hp, sum_le_sum hr_le]
  have hsum_eq : ∑ r ∈ Icc 1 N, (p.eval ((r : ℝ) / ((N : ℝ) + 1)) -
      ((r : ℝ) / ((N : ℝ) + 1) - 1 / 2)) = 0 := by
    rw [sum_sub_distrib, sum_grid_centered N]
    linarith
  have hpr : ∀ r ∈ Icc 1 N, p.eval ((r : ℝ) / ((N : ℝ) + 1)) = (r : ℝ) / ((N : ℝ) + 1) - 1 / 2 :=
    fun r hr => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun s hs =>
      sub_nonneg.mpr (hr_le s hs)).mp hsum_eq r hr)
  let q : RealTrigPoly N := p.sub (sawtoothMajorant N)
  have hq_inj : Function.Injective fun r : ℕ => (r : ℝ) / ((N : ℝ) + 1) := fun a b hab =>
    Nat.cast_injective ((div_left_inj₀ (ne_of_gt hM)).mp hab)
  let S : Finset ℝ := (range (N + 1)).image (fun r : ℕ => (r : ℝ) / ((N : ℝ) + 1))
  have hq_deriv : ∀ r ∈ Icc 1 N, deriv q.eval ((r : ℝ) / ((N : ℝ) + 1)) = 0 := fun r hr => by
    obtain ⟨hr1, hrN⟩ := mem_Icc.mp hr
    have hdq := ((p.differentiable ((r : ℝ) / ((N : ℝ) + 1))).hasDerivAt.fun_sub
      ((sawtoothMajorant N).differentiable _).hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => p.eval_sub (sawtoothMajorant N) t)
    rw [hdq.deriv, deriv_eq_one_of_majorant_eq p hp hr1 hrN (hpr r hr),
      sawtoothMajorant_grid_deriv hr1 hrN, sub_self]
  by_contra hne
  have hbd := q.sum_root_weights_le
    ⟨x, by simpa [q, RealTrigPoly.eval_sub, sub_ne_zero] using hne⟩ S
    (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
      exact ⟨by positivity, by rw [div_lt_one hM]; exact_mod_cast mem_range.mp hr⟩)
    (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
      simp only [q, RealTrigPoly.eval_sub]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [hp0, sawtoothMajorant_eval_zero]
      · rw [hpr r (mem_Icc.mpr ⟨by omega, hrN⟩), sawtoothMajorant_grid_val (by omega) hrN,
          sub_self])
  dsimp only [S] at hbd
  rw [sum_image (f := fun t => if deriv q.eval t = 0 then (2 : ℕ) else 1)
      (fun _ _ _ _ hab => hq_inj hab),
    sum_range_eq_add_Ico _ (Nat.succ_pos N), show Ico 1 (N + 1) = Icc 1 N from rfl,
    sum_congr rfl fun r hr => ite_eq_left_iff.mpr (fun h => absurd (hq_deriv r hr) h)] at hbd
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hbd
  split_ifs at hbd <;> omega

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
  field_simp [hM]; ring

/-- The constant term (unit-interval integral) of `intervalMinorant N α β` is
`(β - α) - 1 / (N + 1)`. -/
theorem intervalMinorant_constTerm (N : ℕ) (α β : ℝ) :
    (intervalMinorant N α β).constTerm = (β - α) - 1 / ((N : ℝ) + 1) := by
  simp only [intervalMinorant, RealTrigPoly.sub, RealTrigPoly.add, RealTrigPoly.const,
    RealTrigPoly.shift, RealTrigPoly.negArg, sawtoothMajorant_constTerm]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hM]; ring

private theorem sawtoothUpper_interval_bounds {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (if t ≤ δ then (1 : ℝ) else 0) ≤ δ + sawtoothUpper (t - δ) + sawtoothUpper (-t) ∧
    δ - sawtoothUpper (δ - t) - sawtoothUpper t ≤ (if 0 < t ∧ t < δ then (1 : ℝ) else 0) := by
  have hst : sawtoothUpper t = if t = 0 then 1 / 2 else t - 1 / 2 := by
    simp [sawtoothUpper, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
  have hsnt : sawtoothUpper (-t) = if t = 0 then 1 / 2 else 1 / 2 - t := by
    unfold sawtoothUpper
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · simp
    · have hft : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht1⟩
      rw [Int.fract_neg (by rw [hft]; exact ne_of_gt htp), hft]
      simp only [ne_of_gt htp, show 1 - t ≠ 0 by linarith, ↓reduceIte]
      ring
  rw [hst, hsnt]
  rcases lt_trichotomy t δ with hlt | rfl | hgt
  · rcases eq_or_lt_of_le ht0 with rfl | htpos
    · rcases eq_or_lt_of_le hδ1 with rfl | hδlt
      · norm_num [sawtoothUpper]
      · have hf1 := fract_add_one_of_neg (u := 0 - δ) (by linarith) (by linarith)
        have hf2 : Int.fract (δ - 0) = δ := by simpa using Int.fract_eq_self.mpr ⟨hlt.le, hδlt⟩
        simp only [hlt.le, lt_self_iff_false, false_and, ↓reduceIte, sawtoothUpper, hf1, hf2]
        split_ifs <;> constructor <;> linarith
    · have hf1 := fract_add_one_of_neg (u := t - δ) (by linarith) (by linarith)
      have hf2 : Int.fract (δ - t) = δ - t := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      simp only [hlt.le, hlt, htpos, and_self, ne_of_gt htpos, ↓reduceIte, sawtoothUpper, hf1, hf2]
      split_ifs <;> constructor <;> linarith
  · simp only [le_rfl, sub_self, lt_self_iff_false, and_false, ↓reduceIte, sawtoothUpper,
      Int.fract_zero]
    split_ifs <;> constructor <;> linarith
  · have hf1 : Int.fract (t - δ) = t - δ := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hf2 := fract_add_one_of_neg (u := δ - t) (by linarith) (by linarith)
    simp only [not_le.mpr hgt, not_lt.mpr hgt.le, and_false, show t ≠ 0 by linarith, ↓reduceIte,
      sawtoothUpper, hf1, hf2]
    split_ifs <;> constructor <;> linarith

private theorem floor_sub_bounds_of_shift {x α β : ℝ} {k : ℤ}
    (hlen : β - α ≤ 1) (hk1 : α ≤ x - (k : ℝ)) :
    0 ≤ ⌊x - α⌋ - k ∧ (x - (k : ℝ) < β → ⌊x - α⌋ - k = 0) := by
  have htk : x - α - (k : ℝ) = Int.fract (x - α) + ((⌊x - α⌋ - k : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  have hlo : (0 : ℤ) ≤ ⌊x - α⌋ - k := by
    by_contra h
    have : ((⌊x - α⌋ - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊x - α⌋ - k ≤ -1)
    linarith [Int.fract_lt_one (x - α)]
  refine ⟨hlo, fun hlt => ?_⟩
  by_contra hne
  have : (1 : ℝ) ≤ ((⌊x - α⌋ - k : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x - α⌋ - k)
  linarith [Int.fract_nonneg (x - α)]

/-- For `α ≤ β ≤ α + 1`, `intervalMajorant N α β` majorizes the periodic indicator of `[α, β]`
everywhere on `ℝ` (including the endpoints `α` and `β`). -/
theorem periodicIntervalIndicator_Icc_le_intervalMajorant (N : ℕ) {α β : ℝ}
    (hαβ : α ≤ β) (hlen : β - α ≤ 1) (x : ℝ) :
    periodicIntervalIndicator (Set.Icc α β) x ≤ (intervalMajorant N α β).eval x := by
  set t := Int.fract (x - α)
  have hiff : (∃ k : ℤ, x - (k : ℝ) ∈ Set.Icc α β) ↔ t ≤ β - α := by
    refine ⟨?_, fun hle => ⟨⌊x - α⌋, by
      have := Int.fract_nonneg (x - α)
      simp only [t, Int.fract] at *
      exact ⟨by linarith, by linarith⟩⟩⟩
    rintro ⟨k, hk1, hk2⟩
    rcases eq_or_lt_of_le hk2 with hkeq | hklt
    · have : (0 : ℝ) ≤ ((⌊x - α⌋ - k : ℤ) : ℝ) := by
        exact_mod_cast (floor_sub_bounds_of_shift hlen hk1).1
      simp only [t, Int.fract, Int.cast_sub] at *
      linarith
    · have : (⌊x - α⌋ : ℝ) = k := by
        exact_mod_cast sub_eq_zero.mp ((floor_sub_bounds_of_shift hlen hk1).2 hklt)
      simp only [t, Int.fract]
      linarith
  have h1 : sawtoothUpper (t - (β - α)) = sawtoothUpper (x - β) := by
    rw [show x - β = (t - (β - α)) + (⌊x - α⌋ : ℤ) by simp only [t, Int.fract]; ring,
      periodic_one_add_int sawtoothUpper_periodic]
  have h2 : sawtoothUpper (-t) = sawtoothUpper (α - x) := by
    rw [show α - x = -t + ((-⌊x - α⌋ : ℤ) : ℝ) by simp only [t, Int.fract]; push_cast; ring,
      periodic_one_add_int sawtoothUpper_periodic]
  have hbd := (sawtoothUpper_interval_bounds (by linarith) hlen
    (Int.fract_nonneg (x - α)) (Int.fract_lt_one (x - α))).1
  rw [h1, h2] at hbd
  rw [intervalMajorant_eval, show periodicIntervalIndicator (Set.Icc α β) x =
    if t ≤ β - α then 1 else 0 by simp only [periodicIntervalIndicator]; split_ifs <;> tauto]
  linarith [sawtoothUpper_le_sawtoothMajorant N (x - β),
    sawtoothUpper_le_sawtoothMajorant N (α - x)]

/-- For `α ≤ β ≤ α + 1`, `intervalMinorant N α β` minorizes the periodic indicator of `(α, β)`
everywhere on `ℝ` (including the endpoints `α` and `β`). -/
theorem intervalMinorant_le_periodicIntervalIndicator_Ioo (N : ℕ) {α β : ℝ}
    (hαβ : α ≤ β) (hlen : β - α ≤ 1) (x : ℝ) :
    (intervalMinorant N α β).eval x ≤ periodicIntervalIndicator (Set.Ioo α β) x := by
  set t := Int.fract (x - α)
  have hiff : (∃ k : ℤ, x - (k : ℝ) ∈ Set.Ioo α β) ↔ 0 < t ∧ t < β - α := by
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⌊x - α⌋, by
      simp only [t, Int.fract] at *
      exact ⟨by linarith, by linarith⟩⟩⟩
    rintro ⟨k, hk1, hk2⟩
    have hl : (⌊x - α⌋ : ℝ) = k := by
      exact_mod_cast sub_eq_zero.mp ((floor_sub_bounds_of_shift hlen hk1.le).2 hk2)
    simp only [t, Int.fract]
    exact ⟨by linarith, by linarith⟩
  have h1 : sawtoothUpper ((β - α) - t) = sawtoothUpper (β - x) := by
    rw [show β - x = ((β - α) - t) + ((-⌊x - α⌋ : ℤ) : ℝ) by
      simp only [t, Int.fract]; push_cast; ring, periodic_one_add_int sawtoothUpper_periodic]
  have h2 : sawtoothUpper t = sawtoothUpper (x - α) := by
    rw [show x - α = t + (⌊x - α⌋ : ℤ) by simp only [t, Int.fract]; ring,
      periodic_one_add_int sawtoothUpper_periodic]
  have hbd := (sawtoothUpper_interval_bounds (by linarith) hlen
    (Int.fract_nonneg (x - α)) (Int.fract_lt_one (x - α))).2
  rw [h1, h2] at hbd
  rw [intervalMinorant_eval, show periodicIntervalIndicator (Set.Ioo α β) x =
    if 0 < t ∧ t < β - α then 1 else 0 by
      simp only [periodicIntervalIndicator]
      split_ifs <;> tauto]
  linarith [sawtoothUpper_le_sawtoothMajorant N (β - x),
    sawtoothUpper_le_sawtoothMajorant N (x - α)]

/-! ### Erdős–Turán inequality and Corollary 21 -/

private theorem sum_fejerKernel_shift_le {ι : Type*} (N : ℕ) (γ : ℝ) (s : Finset ι) (ξ : ι → ℝ) :
    ∑ m ∈ s, periodicFejerKernel N (ξ m - γ) ≤
      (s.card : ℝ) + 2 * ∑ n ∈ Icc 1 N, (1 - (n : ℝ) / ((N : ℝ) + 1)) *
        ‖∑ m ∈ s, (Real.fourierChar ((n : ℝ) * ξ m) : ℂ)‖ := by
  simp only [← eval_fejerPoly, fejerPoly, RealTrigPoly.eval, Pi.zero_apply, zero_mul, add_zero,
    sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [add_le_add_iff_left, sum_comm, ← sum_fin_eq_Icc, mul_sum]
  refine sum_le_sum fun k _ => ?_
  set ω : ℝ := k.val + 1
  rw [← mul_sum, ← mul_assoc]
  have hc_nn : 0 ≤ 2 * (1 - ω / ((N : ℝ) + 1)) := by
    have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_nonneg_iff_of_pos_left two_pos, sub_nonneg, div_le_one hM]
    simp only [ω]; exact_mod_cast (by omega : k.val + 1 ≤ N + 1)
  have hre : ∑ m ∈ s, Real.cos (2 * π * ω * (ξ m - γ)) =
      ((∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)) * (Real.fourierChar (-(ω * γ)) : ℂ)).re := by
    rw [sum_mul, Complex.re_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, fourierChar_re]
    exact congrArg Real.cos (by ring)
  rw [show ((k.val + 1 : ℕ) : ℝ) = ω by simp [ω]]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  rw [hre]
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
  have hcast : ((k.val + 1 : ℕ) : ℝ) = ω := by simp [ω]
  have hc_nn : 0 ≤ vaalerJHat (ω / ((N : ℝ) + 1)) / (π * ω) :=
    div_nonneg (vaalerJHat_nonneg _) (by positivity)
  rw [hcast, ← mul_sum, abs_mul, abs_of_nonneg hc_nn]
  have him : ∑ m ∈ s, (Real.sin (2 * π * ω * (ξ m - α)) - Real.sin (2 * π * ω * (ξ m - β))) =
      ((∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)) *
        ((Real.fourierChar (-(ω * α)) : ℂ) - (Real.fourierChar (-(ω * β)) : ℂ))).im := by
    rw [sum_mul, Complex.im_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sub (Real.fourierChar (ω * ξ m) : ℂ), ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Complex.sub_im, fourierChar_im,
      fourierChar_im]
    congr 1 <;> exact congrArg Real.sin (by ring)
  have hbd : |∑ m ∈ s, (Real.sin (2 * π * ω * (ξ m - α)) - Real.sin (2 * π * ω * (ξ m - β)))| ≤
      2 * |Real.sin (π * ω * (β - α))| * ‖∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)‖ := by
    rw [him]
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [norm_mul, norm_fourierChar_sub_eq, show π * (-(ω * α) - -(ω * β)) = π * ω * (β - α) by ring]
    ring
  linarith [mul_le_mul_of_nonneg_left hbd hc_nn,
    show vaalerJHat (ω / ((N : ℝ) + 1)) / (π * ω) *
      (2 * |Real.sin (π * ω * (β - α))| * ‖∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)‖) =
      2 * (|Real.sin (π * ω * (β - α))| / (π * ω) * vaalerJHat (ω / ((N : ℝ) + 1)) *
        ‖∑ m ∈ s, (Real.fourierChar (ω * ξ m) : ℂ)‖) by ring]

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
  have hfac : ∀ B : ℝ, (1 / (2 * (N : ℝ) + 2)) * (B + B) = ((N : ℝ) + 1)⁻¹ * B := fun B => by
    have hM : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hM]; ring
  rw [hfac] at hk_bd
  have hv_bd := abs_le.mp (abs_sum_vaaler_shift_sub_le N α β s ξ)
  rw [abs_le]
  constructor <;> linarith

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
    have : (0 : ℝ) ≤ (n : ℝ) / ((N : ℝ) + 1) := by positivity
    linarith
  have h2 : |Real.sin (π * (n : ℝ) * (β - α))| / (π * (n : ℝ)) *
      vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) ≤ 1 / (π * (n : ℝ)) :=
    (mul_le_of_le_one_right (by positivity) (vaalerJHat_le_one _)).trans
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
  have hM : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
  rw [← mul_assoc, ← add_mul, one_div (π * (n : ℝ)), one_div ((N : ℝ) + 1)]
  rw [one_div] at h2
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
    have : X⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hX
    linarith
  have hzero : ∀ m ∈ s, periodicIntervalIndicator (Set.Ioo (-X⁻¹) X⁻¹) (ξ m) = 0 := fun m hm => by
    simp only [periodicIntervalIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨k, hk1, hk2⟩
    have hd := hdist m hm
    rw [dist_zero_right, QuotientAddGroup.le_norm_iff] at hd
    have hmem : ((ξ m - (k : ℝ) : ℝ) : UnitAddCircle) = (ξ m : UnitAddCircle) := by
      rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, ← zsmul_one k, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, neg_zero, add_zero]
    have habs : X⁻¹ ≤ |ξ m - (k : ℝ)| := by simpa [Real.norm_eq_abs] using hd (ξ m - k) hmem
    linarith [abs_lt.mpr ⟨hk1, hk2⟩]
  have hbd := abs_sum_interval_discrepancy_le N (α := -X⁻¹) (β := X⁻¹) (by linarith) hlen
    (fun x => ⟨le_rfl, by
      simp only [periodicIntervalIndicator]
      split_ifs with h1 h2
      · rfl
      · exact absurd (let ⟨k, hk⟩ := h1; ⟨k, hk.1.le, hk.2.le⟩) h2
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
    have h1 : ((N : ℝ) + 1)⁻¹ * (1 - (n : ℝ) / ((N : ℝ) + 1)) ≤ X⁻¹ := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) / ((N : ℝ) + 1) by positivity,
        show (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ by positivity]
    have hsin : |Real.sin (π * (n : ℝ) * (X⁻¹ - -X⁻¹))| / (π * (n : ℝ)) ≤ 2 * X⁻¹ := by
      rw [div_le_iff₀ (by positivity : 0 < π * (n : ℝ))]
      have habs : |Real.sin (π * (n : ℝ) * (X⁻¹ - -X⁻¹))| ≤ |π * (n : ℝ) * (X⁻¹ - -X⁻¹)| :=
        Real.abs_sin_le_abs
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith) :
        0 ≤ π * (n : ℝ) * (X⁻¹ - -X⁻¹))] at habs
      linarith
    have h2 : |Real.sin (π * (n : ℝ) * (X⁻¹ - -X⁻¹))| / (π * (n : ℝ)) *
        vaalerJHat ((n : ℝ) / ((N : ℝ) + 1)) ≤ 2 * X⁻¹ :=
      (mul_le_of_le_one_right (by positivity) (vaalerJHat_le_one _)).trans hsin
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

/-! ### Checked boundary and concrete witnesses -/

-- Concrete values of `vaalerJHat` at interior, boundary, and exterior points.
private example : vaalerJHat 0 = 1 ∧ vaalerJHat (1 / 2) = 1 / 2 ∧ vaalerJHat 1 = 0 := by
  refine ⟨by simp [vaalerJHat], ?_, by simp [vaalerJHat]⟩
  have harg : π * (1 / 2 : ℝ) = π / 2 := by ring
  norm_num [vaalerJHat, Real.cot_eq_cos_div_sin, harg]

-- Non-vacuity and integral gap `1 / (N + 1)` at `N = 1`, `α = 1 / 4`, `β = 3 / 4`.
private example :
    (∫ x in (0 : ℝ)..1, (intervalMajorant 1 (1 / 4) (3 / 4)).eval x = 1) ∧
    (∫ x in (0 : ℝ)..1, (intervalMinorant 1 (1 / 4) (3 / 4)).eval x = 0) ∧
    (intervalMinorant 1 (1 / 4) (3 / 4)).eval (1 / 4) ≤ 0 ∧
    1 ≤ (intervalMajorant 1 (1 / 4) (3 / 4)).eval (1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (intervalMajorant 1 (1 / 4) (3 / 4)).intervalIntegral_eval 0
    rw [zero_add, intervalMajorant_constTerm] at h; norm_num [h]
  · have h := (intervalMinorant 1 (1 / 4) (3 / 4)).intervalIntegral_eval 0
    rw [zero_add, intervalMinorant_constTerm] at h; norm_num [h]
  · have h := intervalMinorant_le_periodicIntervalIndicator_Ioo 1 (α := 1 / 4) (β := 3 / 4)
      (by norm_num) (by norm_num) (1 / 4)
    have h0 : periodicIntervalIndicator (Set.Ioo (1 / 4 : ℝ) (3 / 4)) (1 / 4) = 0 := by
      simp only [periodicIntervalIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨k, hk1, hk2⟩
      have h1 : (k : ℤ) < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
      have h2 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      omega
    linarith
  · have h := periodicIntervalIndicator_Icc_le_intervalMajorant 1 (α := 1 / 4) (β := 3 / 4)
      (by norm_num) (by norm_num) (1 / 4)
    have h1 : periodicIntervalIndicator (Set.Icc (1 / 4 : ℝ) (3 / 4)) (1 / 4) = 1 := by
      simp only [periodicIntervalIndicator, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
      exact ⟨0, by norm_num, by norm_num⟩
    linarith

-- Boundary case `β - α = 1` at `N = 0`.
private example :
    (intervalMinorant 0 0 1).eval 0 = 0 ∧ (intervalMajorant 0 0 1).eval 0 = 2 := by
  have h1 : (sawtoothMajorant 0).eval 1 = 1 / 2 := by
    simpa [sawtoothMajorant_eval_zero] using (sawtoothMajorant 0).periodic 0
  have hm1 : (sawtoothMajorant 0).eval (-1) = 1 / 2 := by
    have := (sawtoothMajorant 0).periodic (-1)
    rw [neg_add_cancel, sawtoothMajorant_eval_zero] at this; exact this.symm
  simp [intervalMinorant_eval, intervalMajorant_eval, sawtoothMajorant_eval_zero, h1, hm1]
  norm_num

-- Sharpness of `sawtooth_majorant_eq_iff` at `N = 0` and a non-majorant refutation.
private example :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((sawtoothMajorant 0).eval x - sawtooth x) = 1 / 2) ∧
    ∃ x : ℝ, (RealTrigPoly.const 0 (1 / 4)).eval x < sawtooth x := by
  refine ⟨?_, 7 / 8, ?_⟩
  · have hmaj : ∀ x : ℝ, sawtooth x ≤ (sawtoothMajorant 0).eval x := fun x => by
      have h := (abs_le.mp (abs_vaalerSawtoothPoly_sub_sawtooth_le 0 x)).1
      rw [sawtoothMajorant_eval]; linarith
    have heq := (sawtooth_majorant_eq_iff (sawtoothMajorant 0) hmaj).mpr fun _ => rfl
    rw [heq]; norm_num
  · rw [RealTrigPoly.eval_const, sawtooth_of_Ioo (by norm_num) (by norm_num)]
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
    have hyk : y = 1 / 2 - (k : ℝ) := by simp only [zsmul_eq_mul, mul_one] at hk; linarith
    rw [hyk, Real.norm_eq_abs]
    rcases le_or_gt (0 : ℤ) k with h | h
    · rcases eq_or_lt_of_le h with rfl | hkpos
      · simp
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        rw [abs_of_nonpos (by linarith)]; linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [abs_of_nonneg (by linarith)]; linarith

end Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler
