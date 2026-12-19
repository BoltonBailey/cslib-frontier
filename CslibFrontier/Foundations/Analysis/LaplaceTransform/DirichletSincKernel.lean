/-
Copyright (c) 2026 Robby Sneiderman, PrimeNumberTheoremAnd, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Truncated Fourier Inversion and the Dirichlet Sinc Kernel

This module provides the symmetric truncated inverse Fourier transform (`fourierInvTrunc`) and
unregistered `L¹` and Dini-type principal-value Fourier inversion steps after `[Perron1908]`
(which uses the symmetric vertical-line truncation convention in §5, eq. (35)). For an integrable
function `f` satisfying a local quotient integrability (Dini-type) condition on `(-R, R)` around
`x` (`0 < R`), the module establishes the exact finite-height Dirichlet sinc-kernel identity for
all `T : ℝ` and the unconditional convergence `fourierInvTrunc (𝓕 f) x T → f x` as `T → ∞` (via
private internal lemmas for the Dirichlet sinc-kernel localization, an explicit Gaussian
test-function evaluation of the Dirichlet-kernel mass, and the sine-form Riemann–Lebesgue lemma),
without requiring `𝓕 f ∈ L¹`. These
declarations are library infrastructure and are not registered as formalizations of Perron's
Dirichlet-series theorem.

Adapted from `LaplaceInversion.lean` in `AlexKontorovich/PrimeNumberTheoremAnd`
(commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).

## Main definitions

* `Cslib.ForMathlib.Analysis.fourierInvTrunc`: symmetric truncated inverse Fourier integral
  `(1 / (2 * π)) • ∫ t in (-T)..T, exp (t * x * I) • F (t / (2 * π))`.

## Main results

* `Cslib.ForMathlib.Analysis.fourierInvTrunc_fourier_eq_sinc_kernel`: exact finite-height identity
  between `fourierInvTrunc (𝓕 f) x T` (`f ∈ L¹`, any `T : ℝ`) and the Dirichlet sinc-kernel
  convolution.
* `Cslib.ForMathlib.Analysis.fourierInvTrunc_tendsto_of_integrable_local_quotient`: unconditional
  principal-value Fourier inversion `fourierInvTrunc (𝓕 f) x T → f x` under `f ∈ L¹` and local
  integrability of `u ↦ u⁻¹ • (f (x - u) - f x)` on `(-R, R)` (`0 < R`).

## References

* [Perron1908], §5, eq. (35), p. 122 (GDZ PDF p. 29), for the symmetric principal-value
  vertical-line truncation convention `lim_{h → ∞} ∫_{a-ih}^{a+ih}`.
-/

public section

namespace Cslib.ForMathlib.Analysis

open Real Complex MeasureTheory Filter FourierTransform
open scoped FourierTransform Topology

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The symmetric truncated inverse Fourier integral at height `T`,
`(2π)⁻¹ • ∫ t in (-T)..T, exp (t * x * I) • F (t / (2π))`. -/
@[expose] def fourierInvTrunc (F : ℝ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, Complex.exp (((t * x : ℝ) : ℂ) * I) • F (t / (2 * π))

private theorem integrable_truncated_fourier_kernel_prod
    {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    Integrable
      (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I) • f z.2)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
  have hprod := (MeasureTheory.integrable_const (1 : ℂ) :
      Integrable (fun _ : ℝ => (1 : ℂ))
        (volume.restrict (Set.Ioc (min (-T) T) (max (-T) T)))).smul_prod hf
  rw [Set.uIoc]
  refine hprod.mono ?_ (Eventually.of_forall fun z => ?_)
  · exact ((by fun_prop : Continuous
        (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I))).aestronglyMeasurable).smul
      hf.aestronglyMeasurable.comp_snd
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp

private theorem integral_exp_mul_I_scaled_sinc (a T : ℝ) :
    ∫ t in (-T)..T, Complex.exp (((t * a : ℝ) : ℂ) * I) =
      (2 * T * Real.sinc (T * a) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.sinc_zero]
    ring
  have h := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Complex.exp ((t : ℂ) * I)) ha (a := -T) (b := T)
  simp only [neg_mul] at h
  rw [h, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  field_simp

/-- Exact finite-height identity: for `f ∈ L¹` and any `T : ℝ`, the truncated inverse Fourier
integral of `𝓕 f` equals the Dirichlet sinc-kernel convolution
`(2π)⁻¹ • ∫ y, (2 * T * sinc (T * (x - y))) • f y`. -/
theorem fourierInvTrunc_fourier_eq_sinc_kernel
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    fourierInvTrunc (𝓕 f) x T =
      (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y := by
  have hswap_inner : ∀ t : ℝ,
      Complex.exp (((t * x : ℝ) : ℂ) * I) • 𝓕 f (t / (2 * π)) =
        ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := fun t => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_smul]
    congr with y
    rw [← smul_assoc, smul_eq_mul, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  calc
    fourierInvTrunc (𝓕 f) x T
        = (1 / (2 * π) : ℝ) •
            ∫ t in (-T)..T, ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
          unfold fourierInvTrunc
          exact congrArg _ (intervalIntegral.integral_congr fun t _ => hswap_inner t)
    _ = (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, ∫ t in (-T)..T, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y :=
        congrArg _ (MeasureTheory.intervalIntegral_integral_swap
          (f := fun t y => Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y)
          (integrable_truncated_fourier_kernel_prod hf x T))
    _ = (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y := by
        congr 1
        congr with y
        rw [intervalIntegral.integral_smul_const, integral_exp_mul_I_scaled_sinc]

private theorem ae_ne_zero_real : ∀ᵐ u : ℝ, u ≠ 0 := by
  simp [ae_iff, measure_singleton]

private theorem sin_div_kernel_eq (T : ℝ) {u : ℝ} (hu : u ≠ 0) :
    Real.sin (T * u) / (π * u) = (T / π) * Real.sinc (T * u) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [Real.sinc_of_ne_zero (mul_ne_zero hT hu)]
  field_simp

private theorem normalized_sinc_kernel_eq_sin_div_ae (f : ℝ → E) (x T : ℝ) :
    (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y =
      ∫ u : ℝ, (Real.sin (T * u) / (π * u)) • f (x - u) := by
  have hsub := integral_sub_left_eq_self
    (fun u : ℝ => (2 * T * Real.sinc (T * u) : ℂ) • f (x - u)) volume x
  simp only [sub_sub_cancel] at hsub
  rw [hsub, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with u hu
  rw [sin_div_kernel_eq T hu, show (2 * T * Real.sinc (T * u) : ℂ) =
      ((2 * T * Real.sinc (T * u) : ℝ) : ℂ) by simp, Complex.coe_smul, ← smul_assoc]
  congr 1
  ring

private theorem integrable_exp_mul_I_smul {f : ℝ → E} (hf : Integrable f) (c : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (((c * v : ℝ) : ℂ) * I) • f v) :=
  hf.mono
    ((by fun_prop : Continuous
      (fun v : ℝ => Complex.exp (((c * v : ℝ) : ℂ) * I))).aestronglyMeasurable.smul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun v => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])

private theorem tendsto_integral_exp_mul_I_smul_atTop
    (f : ℝ → E) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ => ∫ v : ℝ, Complex.exp (((c * T * v : ℝ) : ℂ) * I) • f v)
      atTop (𝓝 0) := by
  have hcocomp : Tendsto (fun T : ℝ => -(c * T) / (2 * π)) atTop (Filter.cocompact ℝ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
    refine ((tendsto_const_mul_atTop_of_pos
        (div_pos (abs_pos.mpr hc) (by positivity : 0 < 2 * π))).2 tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [id_eq, Real.dist_eq, sub_zero, abs_div, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * π : ℝ)), abs_of_nonneg hT]
    ring
  refine ((Real.zero_at_infty_fourier f).comp hcocomp).congr fun T => ?_
  dsimp only [Function.comp_def]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun v =>
    congrArg (· • f v) (congrArg Complex.exp ?_))
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem tendsto_integral_sin_mul_smul_atTop {f : ℝ → E} (hf : Integrable f) :
    Tendsto (fun T : ℝ => ∫ v : ℝ, Real.sin (T * v) • f v) atTop (𝓝 0) := by
  have h := ((tendsto_integral_exp_mul_I_smul_atTop f (c := -1) (by norm_num)).sub
    (tendsto_integral_exp_mul_I_smul_atTop f (c := 1) one_ne_zero)).const_smul ((2 : ℂ)⁻¹ * I)
  rw [sub_zero, smul_zero] at h
  refine h.congr fun T => ?_
  rw [← integral_sub (integrable_exp_mul_I_smul hf (-1 * T)) (integrable_exp_mul_I_smul hf (1 * T)),
    ← integral_smul]
  congr with v
  rw [← sub_smul, ← smul_assoc, smul_eq_mul, ← Complex.coe_smul, Complex.ofReal_sin, Complex.sin]
  congr 1
  push_cast
  ring_nf

private theorem tendsto_intervalIntegral_sin_div_kernel_error
    {f : ℝ → E} {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x - u) - f x)) volume (-R) R) :
    Tendsto
      (fun T : ℝ => ∫ u in (-R)..R, (Real.sin (T * u) / (π * u)) • (f (x - u) - f x))
      atTop (𝓝 0) := by
  have hqIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hq
  have hlim := (tendsto_integral_sin_mul_smul_atTop
    (hqIoc.integrable_indicator measurableSet_Ioc)).const_smul (π⁻¹ : ℝ)
  rw [smul_zero] at hlim
  refine hlim.congr fun T => ?_
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    ← integral_smul]
  congr with u
  by_cases hu : u ∈ Set.Ioc (-R) R
  · simp only [Set.indicator_of_mem hu, ← smul_assoc, smul_eq_mul]
    congr 1
    ring
  · simp [Set.indicator_of_notMem hu]

private theorem tendsto_integral_sin_div_kernel_sub_intervalIntegral
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun T : ℝ =>
        (∫ u : ℝ, (Real.sin (T * u) / (π * u)) • f (x - u)) -
          ∫ u in (-R)..R, (Real.sin (T * u) / (π * u)) • f (x - u))
      atTop (𝓝 0) := by
  have hfx : Integrable (fun u : ℝ => f (x - u)) := hf.comp_sub_left x
  have hRu : ∀ u ∈ (Set.Ioc (-R) R)ᶜ, R ≤ |u| := fun u hu => by
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    exact hu.elim (fun h => (by linarith : R ≤ -u).trans (neg_le_abs u))
      fun h => h.le.trans (le_abs_self u)
  have hqTail : Integrable ((Set.Ioc (-R) R)ᶜ.indicator fun u : ℝ => (π * u)⁻¹ • f (x - u)) :=
    IntegrableOn.integrable_indicator
      (hfx.integrableOn.bdd_smul (𝕜 := ℝ) (π * R)⁻¹
        (by fun_prop : Measurable fun u : ℝ => (π * u)⁻¹).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc.compl fun u hu => by
          rw [norm_inv, norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hRu u hu) Real.pi_pos.le)))
      measurableSet_Ioc.compl
  refine (tendsto_integral_sin_mul_smul_atTop hqTail).congr fun T => ?_
  have hk : Integrable fun u : ℝ => (Real.sin (T * u) / (π * u)) • f (x - u) :=
    (hfx.bdd_smul (|T| / π)
      (by fun_prop : Continuous fun u => (T / π) * Real.sinc (T * u)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _))).congr
      (ae_ne_zero_real.mono fun u hu => congrArg (· • f (x - u)) (sin_div_kernel_eq T hu).symm)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hk,
    add_sub_cancel_left, ← integral_indicator measurableSet_Ioc.compl]
  congr with u
  by_cases hu : u ∈ (Set.Ioc (-R) R)ᶜ
  · simp only [Set.indicator_of_mem hu, ← smul_assoc, smul_eq_mul, div_eq_mul_inv]
  · simp [Set.indicator_of_notMem hu]

private theorem tendsto_fourierInvTrunc_sub_kernel_smul
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x - u) - f x)) volume (-R) R) :
    Tendsto
      (fun T : ℝ =>
        fourierInvTrunc (𝓕 f) x T - (∫ u in (-R)..R, Real.sin (T * u) / (π * u)) • f x)
      atTop (𝓝 0) := by
  have hsum := (tendsto_intervalIntegral_sin_div_kernel_error hR hq).add
    (tendsto_integral_sin_div_kernel_sub_intervalIntegral hf x hR)
  rw [add_zero] at hsum
  refine hsum.congr fun T => ?_
  have hK : IntervalIntegrable (fun u : ℝ => Real.sin (T * u) / (π * u)) volume (-R) R :=
    ((by fun_prop : Continuous fun u => (T / π) * Real.sinc (T * u)).intervalIntegrable _
      _).congr_ae (ae_restrict_of_ae (ae_ne_zero_real.mono fun u hu =>
        (sin_div_kernel_eq T hu).symm))
  have herrT : IntervalIntegrable
      (fun u : ℝ => (Real.sin (T * u) / (π * u)) • (f (x - u) - f x)) volume (-R) R :=
    (hq.continuousOn_smul
      (by fun_prop : Continuous fun u : ℝ => Real.sin (T * u) / π).continuousOn).congr
      fun u _ => by
        rw [← smul_assoc, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  have hsub :
      (∫ u in (-R)..R, (Real.sin (T * u) / (π * u)) • (f (x - u) - f x)) =
        (∫ u in (-R)..R, (Real.sin (T * u) / (π * u)) • f (x - u)) -
          (∫ u in (-R)..R, Real.sin (T * u) / (π * u)) • f x := by
    rw [← intervalIntegral.integral_smul_const, eq_sub_iff_add_eq,
      ← intervalIntegral.integral_add herrT ⟨hK.1.smul_const (f x), hK.2.smul_const (f x)⟩]
    simp [← smul_add]
  rw [hsub, fourierInvTrunc_fourier_eq_sinc_kernel hf x T, normalized_sinc_kernel_eq_sin_div_ae]
  abel

private theorem tendsto_intervalIntegral_sin_div_kernel_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T : ℝ => ∫ u in (-R)..R, Real.sin (T * u) / (π * u)) atTop (𝓝 (1 : ℝ)) := by
  let g : ℝ → ℂ := fun y => Complex.exp (-(π : ℂ) * (y : ℂ) ^ 2)
  have hg : Integrable g := by
    simpa [g] using integrable_cexp_neg_mul_sq (by simpa using Real.pi_pos : 0 < (π : ℂ).re)
  have hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (g (0 - u) - g 0)) volume (-R) R := by
    refine ((by fun_prop : Continuous fun u : ℝ => π * |u|).intervalIntegrable (-R) R).mono_fun
      (by fun_prop) (Eventually.of_forall fun u => ?_)
    have h1 : 1 - Real.exp (-π * u ^ 2) ≤ π * u ^ 2 := by
      linarith [Real.add_one_le_exp (-π * u ^ 2)]
    have h2 : Real.exp (-π * u ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg u])
    have hg0 : g (0 - u) - g 0 = ((Real.exp (-π * u ^ 2) - 1 : ℝ) : ℂ) := by
      simp [g, Complex.ofReal_exp]
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_inv, hg0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 h2), neg_sub, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · calc |u|⁻¹ * (1 - Real.exp (-π * u ^ 2)) ≤ |u|⁻¹ * (π * u ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (abs_nonneg _))
        _ = π * |u| := by rw [← sq_abs u]; field_simp [abs_ne_zero.2 hu]
  have hG : Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 g) 0 T) atTop (𝓝 (1 : ℂ)) := by
    have hF : 𝓕 g = g := by simpa [g] using fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    have hlim : Tendsto (fun T : ℝ => ∫ u in (-(T / (2 * π)))..(T / (2 * π)), g u)
        atTop (𝓝 (∫ u : ℝ, g u)) :=
      intervalIntegral_tendsto_integral hg
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity)))
        (tendsto_id.atTop_div_const (by positivity))
    rw [show ∫ u : ℝ, g u = (1 : ℂ) by
      simpa [g] using integral_gaussian_complex (b := (π : ℂ)) (by simpa using Real.pi_pos)] at hlim
    refine hlim.congr fun T => ?_
    simp only [fourierInvTrunc, hF, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, one_div, intervalIntegral.inv_smul_integral_comp_div, neg_div]
  have hC := hG.sub (tendsto_fourierInvTrunc_sub_kernel_smul hg hR hq)
  rw [sub_zero] at hC
  refine ((Complex.continuous_re.tendsto (1 : ℂ)).comp hC).congr fun T => ?_
  simp [g]

/-- Unconditional `L¹` and Dini-type principal-value Fourier inversion step (using the symmetric
truncation convention of `[Perron1908]`, §5, eq. (35); not a cited endpoint of `[Perron1908]`):
for `f ∈ L¹` with `u ↦ u⁻¹ • (f (x - u) - f x)` interval-integrable on `(-R, R)` (`0 < R`),
`fourierInvTrunc (𝓕 f) x T → f x` as `T → ∞`. -/
theorem fourierInvTrunc_tendsto_of_integrable_local_quotient
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x - u) - f x)) volume (-R) R) :
    Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 f) x T) atTop (𝓝 (f x)) := by
  have hlim := (tendsto_fourierInvTrunc_sub_kernel_smul hf hR hq).add
    ((tendsto_intervalIntegral_sin_div_kernel_atTop hR).smul_const (f x))
  rw [zero_add, one_smul] at hlim
  simpa [sub_add_cancel] using hlim

end

-- Non-vacuity check for `fourierInvTrunc_tendsto_of_integrable_local_quotient` on `(1 + y ^ 2)⁻¹`.
private example :
    Tendsto
      (fun T : ℝ => fourierInvTrunc (𝓕 fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) 0 T)
      atTop (𝓝 (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have hfR : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := by
    simpa [add_comm] using integrable_inv_one_add_sq
  have hf : Integrable (fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hfR
  have hcont : Continuous fun u : ℝ => ((-u / (1 + u ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_neg.div (by fun_prop) fun u => by positivity)
  have hq : IntervalIntegrable
      (fun u : ℝ => u⁻¹ • ((((1 + (0 - u) ^ 2)⁻¹ : ℝ) : ℂ) - (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)))
      volume (-1 : ℝ) 1 := by
    refine (hcont.intervalIntegrable (-1) 1).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_ne_zero_real] with u hu
    rw [Complex.real_smul]
    push_cast
    field_simp [hu, show (1 + u ^ 2 : ℂ) ≠ 0 by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    ring
  exact fourierInvTrunc_tendsto_of_integrable_local_quotient hf zero_lt_one hq

end

end Cslib.ForMathlib.Analysis
