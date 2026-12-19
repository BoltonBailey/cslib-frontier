/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cauchy Polar Coefficient Integral Formula

This module isolates Cauchy's polar coefficient integral formula on `[-π, π]`
(`[FlajoletSedgewick2009, Section VIII.3 Eq. (22), p. 554; Section VIII.5.1 Eq. (51), p. 565]`) so
that downstream modules importing `CslibFrontier.Foundations.Combinatorics.Analytic.SaddlePoint`
do not transitively inherit `MeasureTheory.Integral.IntervalIntegral.Basic` in their public
interface.

## Main results

* `Cslib.Combinatorics.Analytic.coeff_eq_polar_integral`: polar Cauchy integral formula
  `p.coeff n = (2π)⁻¹ r⁻ⁿ ∫_{-π}^{π} f(r e^{iθ}) e^{-inθ} dθ`.

## References

* `[FlajoletSedgewick2009]`: Section VIII.3, Eq. (22) (p. 554); Section VIII.5.1, Eq. (51)
  (p. 565).
-/

public section

open Complex Metric
open scoped NNReal Real

namespace Cslib.Combinatorics.Analytic

/-- **Cauchy polar coefficient integral formula** (`[FlajoletSedgewick2009, Section VIII.3 Eq. (22),
p. 554; Section VIII.5.1 Eq. (51), p. 565]`): for `f` differentiable on `Metric.ball 0 r` and
continuous on `Metric.closedBall 0 r` (`0 < r`) with formal power series `p` at `0`,
`p.coeff n = (2π)⁻¹ r⁻ⁿ ∫_{-π}^{π} f(r e^{iθ}) e^{-inθ} dθ`. -/
theorem coeff_eq_polar_integral {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    p.coeff n =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ)⁻¹ ^ n *
        ∫ θ in (-Real.pi)..Real.pi,
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hp_eq : p = cauchyPowerSeries f 0 R :=
    hp.eq_formalMultilinearSeries
      (hf.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < R from hr)).hasFPowerSeriesAt
  have hcoeff : p.coeff n = (2 * Real.pi * I : ℂ)⁻¹ *
      ∮ z in C(0, r), (1 / (z - 0)) ^ n * (z - 0)⁻¹ * f z := by
    have hR_val : (R : ℝ) = r := rfl
    change p n (fun _ => 1) = _
    rw [hp_eq, cauchyPowerSeries_apply f 0 R n 1, hR_val]
    simp [smul_eq_mul, mul_assoc]
  rw [hcoeff, circleIntegral]
  have hsimp : ∀ θ : ℝ,
      deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ - 0)) ^ n * (circleMap 0 r θ - 0)⁻¹ *
        f (circleMap 0 r θ)) =
      I * (r : ℂ)⁻¹ ^ n *
        (f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I)) := by
    intro θ
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hpow : (Complex.exp ((θ : ℂ) * I))⁻¹ ^ n = Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
      congr 1
      ring
    simp only [circleMap, zero_add, sub_zero, deriv_circleMap, smul_eq_mul, one_div,
      mul_inv, mul_pow, hpow]
    field_simp [hrC, hexp]
  simp_rw [hsimp, intervalIntegral.integral_const_mul]
  have hper : Function.Periodic
      (fun θ : ℝ => f ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * I)) (2 * Real.pi) := fun θ => by
    dsimp only
    have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : Complex.exp (-(n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
        Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
      have h3 : Complex.exp (-(n : ℂ) * (2 * Real.pi * I)) = 1 := by
        rw [show -(n : ℂ) * (2 * Real.pi * I) = -((n : ℂ) * (2 * Real.pi * I)) by ring,
          Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
      rw [show -(n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I =
            -(n : ℂ) * (θ : ℂ) * I + -(n : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, h3, mul_one]
    rw [h1, h2]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift, ← mul_assoc]
  congr 1
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [Complex.I_ne_zero, h2pi]

end Cslib.Combinatorics.Analytic
