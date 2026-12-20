/-
Copyright (c) 2026 Robby Sneiderman, PrimeNumberTheoremAnd, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Foundations.Analysis.LaplaceTransform.DirichletSincKernel

/-!
# Bilateral Laplace and Mellin-Variable Vertical-Line Inversion

This module defines the vector-valued bilateral Laplace transform (`laplaceTransformBilateral`) and
its symmetric truncated Mellin-variable `x ^ s` inversion integral (`laplaceInvCpowTrunc`), proves
local interval integrability of the reflected Dini difference quotient at a differentiability point
(`intervalIntegrable_local_quotient_of_differentiableAt`), and provides the unregistered `L¹` and
Dini-type Mellin-variable vertical-line inversion step
`laplaceInvCpowTrunc_tendsto_of_integrable_local_quotient` after `[Mellin1910]` and `[Perron1908]`.

Internally, `laplaceTransformBilateral` along a vertical line reduces via the Fourier transform of
the exponentially weighted function `y ↦ exp (-σ * y) • f y` to the Dirichlet sinc-kernel truncated
Fourier inversion theorem `fourierInvTrunc_tendsto_of_integrable_local_quotient` in
`CslibFrontier.Foundations.Analysis.LaplaceTransform.DirichletSincKernel`. The inversion theorem
replaces `[Mellin1910]`'s strip and sector holomorphy and decay hypotheses (§7 eqs. (42)–(43);
§8 Satz I'–II', pp. 321–323 (PDF pp. 18–20), eqs. (62)–(63) on p. 323 (PDF p. 20)) with
weighted `L¹` integrability and local interval-integrability of the weighted Dini difference
quotient on `(-R, R)` (`0 < R`), using the symmetric principal-value vertical-line cutoff on
`(-T)..T` as in `[Perron1908]`, §5, eq. (35). This theorem is intermediate infrastructure and is
not registered as a formalization of Mellin's analytic-strip theorem or Perron's Dirichlet-series
formula.

Adapted from `LaplaceInversion.lean` in `AlexKontorovich/PrimeNumberTheoremAnd`
(commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).

## Main definitions

* `Cslib.ForMathlib.LaplaceTransform.laplaceTransformBilateral`: vector-valued bilateral Laplace
  transform `∫ x, exp (-s * x) • f x` at a general `s : ℂ`.
* `Cslib.ForMathlib.LaplaceTransform.laplaceInvCpowTrunc`: vector-valued symmetric truncated
  Mellin-variable inversion integral `(2π)⁻¹ • ∫ t in (-T)..T, x ^ (σ + t * I) • F (σ + t * I)`.

## Main results

* `Cslib.ForMathlib.LaplaceTransform.intervalIntegrable_local_quotient_of_differentiableAt`:
  local interval integrability of `u ↦ u⁻¹ • (f (x₀ - u) - f x₀)` on `(-R, R)` (`0 ≤ R`) when `f`
  is continuous on `[x₀ - R, x₀ + R]` and differentiable at `x₀`.
* `Cslib.ForMathlib.LaplaceTransform.laplaceInvCpowTrunc_tendsto_of_integrable_local_quotient`:
  unconditional `L¹` and Dini-type Mellin-variable inversion step
  (`laplaceInvCpowTrunc σ (laplaceTransformBilateral f) x T → f (log x)`) for `0 < x` under
  weighted `L¹` integrability and local quotient integrability of `y ↦ exp (-σ * y) • f y` around
  `log x` on `(-R, R)`.

## References

* [Mellin1910], §7 eqs. (42)–(43), p. 317 (GDZ PDF p. 14), and §8 Satz I'–II', pp. 321–323
  (GDZ PDF pp. 18–20), with eqs. (62)–(63) on p. 323 (GDZ PDF p. 20), for the Mellin transform
  and vertical-line inversion formula under the exponential substitutions `u = e^{-y}` and
  `t = x⁻¹ = e^{-log x}`.
* [Perron1908], §5, eq. (35), p. 122 (GDZ PDF p. 29), for the symmetric principal-value
  vertical-line truncation convention `lim_{h → ∞} ∫_{a-ih}^{a+ih}`.
-/

public section

namespace Cslib.ForMathlib.LaplaceTransform

open Real Complex MeasureTheory Filter
open Cslib.ForMathlib.Analysis
open scoped FourierTransform Topology

noncomputable section

/-- Local interval integrability of `u ↦ u⁻¹ • (f (x₀ - u) - f x₀)` on `(-R, R)` (`0 ≤ R`) when
`f` is continuous on `[x₀ - R, x₀ + R]` and differentiable at `x₀`. -/
theorem intervalIntegrable_local_quotient_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x₀ R : ℝ} (hR : 0 ≤ R)
    (hf_cont : ContinuousOn f (Set.Icc (x₀ - R) (x₀ + R)))
    (hf_diff : DifferentiableAt ℝ f x₀) :
    IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x₀ - u) - f x₀)) volume (-R) R := by
  rcases hR.eq_or_lt with rfl | hR
  · simp
  let g : ℝ → E := fun y => f (x₀ - y)
  have hg_cont : ContinuousOn g (Set.Icc (-R) R) :=
    hf_cont.comp (continuousOn_const.sub continuousOn_id) fun y hy =>
      ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hsub : DifferentiableAt ℝ (fun y : ℝ => x₀ - y) 0 :=
      (differentiableAt_const x₀).fun_sub differentiableAt_id
    exact (by simpa using hf_diff : DifferentiableAt ℝ f (x₀ - 0)).comp 0 hsub
  have hdslope : ContinuousOn (dslope g 0) (Set.Icc (-R) R) :=
    (continuousOn_dslope (Icc_mem_nhds (neg_lt_zero.mpr hR) hR)).mpr ⟨hg_cont, hg_diff⟩
  refine (hdslope.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu
  rw [dslope_of_ne g hu, slope_def_module, sub_zero]
  simp [g]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The vector-valued bilateral Laplace transform of `f` evaluated at `s : ℂ`,
`∫ x : ℝ, Complex.exp (-s * (x : ℂ)) • f x`. -/
@[expose] def laplaceTransformBilateral (f : ℝ → E) (s : ℂ) : E :=
  ∫ x : ℝ, Complex.exp (-s * (x : ℂ)) • f x

/-- Symmetric truncated inverse bilateral Laplace integral along the vertical line
`re s = sigma`. -/
private def laplaceInvLineTrunc (sigma : ℝ) (F : ℂ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, Complex.exp (((sigma : ℂ) + (t : ℂ) * I) * (x : ℂ)) •
      F ((sigma : ℂ) + (t : ℂ) * I)

/-- Symmetric truncated inverse bilateral Laplace integral in the Mellin-variable `x ^ s` form,
`(2π)⁻¹ • ∫ t in (-T)..T, x ^ (sigma + t * I) • F (sigma + t * I)`. -/
@[expose] def laplaceInvCpowTrunc (sigma : ℝ) (F : ℂ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, ((x : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I)) •
      F ((sigma : ℂ) + (t : ℂ) * I)

/-- The bilateral Laplace transform at `s` is the Fourier transform of the exponentially weighted
function `x ↦ exp (-(re s) * x) • f x` at frequency `im s / (2π)`. -/
private theorem laplaceTransformBilateral_eq_fourier (f : ℝ → E) (s : ℂ) :
    laplaceTransformBilateral f s =
      𝓕 (fun x : ℝ => Complex.exp (-(s.re : ℂ) * (x : ℂ)) • f x) (s.im / (2 * π)) := by
  calc
    laplaceTransformBilateral f s
        = ∫ x : ℝ, Complex.exp (-(s.im : ℂ) * (x : ℂ) * I) •
            (Complex.exp (-(s.re : ℂ) * (x : ℂ)) • f x) := by
          unfold laplaceTransformBilateral
          congr with x
          conv_lhs => rw [← re_add_im s]
          rw [neg_add, add_mul, Complex.exp_add, mul_comm, ← smul_eq_mul, smul_assoc]
          norm_cast
          push_cast
          ring_nf
    _ = 𝓕 (fun x : ℝ => Complex.exp (-(s.re : ℂ) * (x : ℂ)) • f x) (s.im / (2 * π)) := by
          rw [Real.fourier_eq']
          congr with x
          congr 1
          have h2pi : (2 * (π : ℝ) : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
          rw [Real.inner_apply]
          push_cast
          field_simp [h2pi]

/-- Exact finite-height bridge: the truncated vertical-line inversion integral of
`laplaceTransformBilateral f` equals `exp (sigma * x) • fourierInvTrunc (𝓕 g) x T` for
`g y = exp (-sigma * y) • f y`. -/
private theorem laplaceInvLineTrunc_bilateral_eq_fourierInvTrunc
    (sigma : ℝ) (f : ℝ → E) (x T : ℝ) :
    laplaceInvLineTrunc sigma (laplaceTransformBilateral f) x T =
      Complex.exp ((sigma : ℂ) * (x : ℂ)) •
        fourierInvTrunc
          (𝓕 (fun y : ℝ => Complex.exp (-(sigma : ℂ) * (y : ℂ)) • f y)) x T := by
  let g : ℝ → E := fun y => Complex.exp (-(sigma : ℂ) * (y : ℂ)) • f y
  unfold laplaceInvLineTrunc fourierInvTrunc
  simp_rw [laplaceTransformBilateral_eq_fourier]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have hsplit :
      (∫ t in (-T)..T, Complex.exp (((sigma : ℂ) + (t : ℂ) * I) * (x : ℂ)) • 𝓕 g (t / (2 * π))) =
        Complex.exp ((sigma : ℂ) * (x : ℂ)) •
          ∫ t in (-T)..T, Complex.exp (((t * x : ℝ) : ℂ) * I) • 𝓕 g (t / (2 * π)) := by
    rw [← intervalIntegral.integral_smul]
    congr with t
    rw [← smul_assoc, smul_eq_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
  rw [hsplit, SMulCommClass.smul_comm (M := ℝ) (N := ℂ) (α := E)]

/-- Intermediate `L¹` and Dini-type bilateral Laplace vertical-line inversion step after
`[Mellin1910]` and `[Perron1908]` (not the cited analytic-strip or Dirichlet-series endpoints):
under global integrability `hg` of the weighted function `y ↦ exp (-sigma * y) • f y` and local
interval-integrability `hq` of its Dini quotient `u ↦ u⁻¹ • (g (x - u) - g x)` on `(-R, R)`
(`0 < R`), `laplaceInvLineTrunc sigma (laplaceTransformBilateral f) x T → f x` as `T → ∞`. -/
private theorem laplaceInvLineTrunc_tendsto_of_integrable_local_quotient
    [CompleteSpace E] (sigma : ℝ) (f : ℝ → E) {x R : ℝ} (hR : 0 < R)
    (hg : Integrable (fun y : ℝ => Complex.exp (-(sigma : ℂ) * (y : ℂ)) • f y))
    (hq : IntervalIntegrable
      (fun u : ℝ => u⁻¹ •
        (Complex.exp (-(sigma : ℂ) * ((x - u : ℝ) : ℂ)) • f (x - u) -
          Complex.exp (-(sigma : ℂ) * (x : ℂ)) • f x))
      volume (-R) R) :
    Tendsto (fun T : ℝ => laplaceInvLineTrunc sigma (laplaceTransformBilateral f) x T)
      atTop (𝓝 (f x)) := by
  let g : ℝ → E := fun y => Complex.exp (-(sigma : ℂ) * (y : ℂ)) • f y
  have hscaled := (fourierInvTrunc_tendsto_of_integrable_local_quotient hg hR hq).const_smul
    (Complex.exp ((sigma : ℂ) * (x : ℂ)))
  have htarget : Complex.exp ((sigma : ℂ) * (x : ℂ)) • g x = f x := by
    simp [g, ← smul_assoc, ← Complex.exp_add]
  rw [htarget] at hscaled
  exact hscaled.congr fun T =>
    (laplaceInvLineTrunc_bilateral_eq_fourierInvTrunc sigma f x T).symm

/-- For `0 < x`, the Mellin-variable `x ^ s` truncation `laplaceInvCpowTrunc` is the vertical-line
truncation `laplaceInvLineTrunc` evaluated at `Real.log x`. -/
private theorem laplaceInvCpowTrunc_eq_laplaceInvLineTrunc
    (sigma : ℝ) (F : ℂ → E) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    laplaceInvCpowTrunc sigma F x T = laplaceInvLineTrunc sigma F (Real.log x) T := by
  unfold laplaceInvCpowTrunc laplaceInvLineTrunc
  refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le,
    mul_comm]

/-- Intermediate `L¹` and Dini-type Mellin-variable vertical-line inversion step after
`[Mellin1910]` (§7 eqs. (42)–(43), p. 317 (PDF p. 14); §8 Satz I'–II', pp. 321–323
(PDF pp. 18–20), eqs. (62)–(63) on p. 323 (PDF p. 20)) and `[Perron1908]` (§5, eq. (35),
symmetric truncation), not the cited analytic-strip or Dirichlet-series endpoints: for `0 < x`,
`0 < R`, global integrability `hg` of the weighted function `y ↦ exp (-sigma * y) • f y`, and
local interval-integrability `hq` of its weighted Dini quotient around `Real.log x` on `(-R, R)`,
`laplaceInvCpowTrunc sigma (laplaceTransformBilateral f) x T → f (Real.log x)` as `T → ∞`. -/
theorem laplaceInvCpowTrunc_tendsto_of_integrable_local_quotient
    [CompleteSpace E] (sigma : ℝ) (f : ℝ → E) {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hg : Integrable (fun y : ℝ => Complex.exp (-(sigma : ℂ) * (y : ℂ)) • f y))
    (hq : IntervalIntegrable
      (fun u : ℝ => u⁻¹ •
        (Complex.exp (-(sigma : ℂ) * ((Real.log x - u : ℝ) : ℂ)) • f (Real.log x - u) -
          Complex.exp (-(sigma : ℂ) * (Real.log x : ℂ)) • f (Real.log x)))
      volume (-R) R) :
    Tendsto (fun T : ℝ => laplaceInvCpowTrunc sigma (laplaceTransformBilateral f) x T)
      atTop (𝓝 (f (Real.log x))) :=
  (laplaceInvLineTrunc_tendsto_of_integrable_local_quotient sigma f hR hg hq).congr fun T =>
    (laplaceInvCpowTrunc_eq_laplaceInvLineTrunc sigma (laplaceTransformBilateral f) hx T).symm

end

-- Non-vacuity check at `sigma = 1`, `x = Real.exp 1`, `f y = exp y * 1_{[0, 2]}(y)`.
private example :
    let f : ℝ → ℂ := fun y => Complex.exp (y : ℂ) * (Set.Icc (0 : ℝ) 2).indicator (fun _ => 1) y
    Tendsto
      (fun T : ℝ => laplaceInvCpowTrunc 1 (laplaceTransformBilateral f) (Real.exp 1) T)
      atTop (𝓝 (f (Real.log (Real.exp 1)))) := by
  intro f
  have hwt : ∀ y : ℝ, Complex.exp (-(1 : ℂ) * (y : ℂ)) • f y =
      (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℂ)) y := fun y => by
    simp [f, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have hg : Integrable (fun y : ℝ => Complex.exp (-((1 : ℝ) : ℂ) * (y : ℂ)) • f y) := by
    have hIcc : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc (0 : ℝ) 2) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    simpa only [Complex.ofReal_one, hwt] using hIcc.integrable_indicator measurableSet_Icc
  have hq : IntervalIntegrable
      (fun u : ℝ => u⁻¹ •
        (Complex.exp (-((1 : ℝ) : ℂ) * ((Real.log (Real.exp 1) - u : ℝ) : ℂ)) •
            f (Real.log (Real.exp 1) - u) -
          Complex.exp (-((1 : ℝ) : ℂ) * (Real.log (Real.exp 1) : ℂ)) •
            f (Real.log (Real.exp 1))))
      volume (-(1 / 2 : ℝ)) (1 / 2) := by
    refine intervalIntegrable_const (c := (0 : ℂ)).congr_ae (ae_restrict_of_forall_mem
      measurableSet_uIoc fun u hu => ?_)
    have hu' : -(1 / 2 : ℝ) < u ∧ u ≤ 1 / 2 := by
      simpa [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] using hu
    dsimp only
    rw [Complex.ofReal_one, hwt, hwt, Real.log_exp,
      Set.indicator_of_mem (⟨by linarith, by linarith⟩ : 1 - u ∈ Set.Icc (0 : ℝ) 2),
      Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2), sub_self, smul_zero]
  exact laplaceInvCpowTrunc_tendsto_of_integrable_local_quotient
    1 f (Real.exp_pos 1) (by norm_num) hg hq

end

end Cslib.ForMathlib.LaplaceTransform
