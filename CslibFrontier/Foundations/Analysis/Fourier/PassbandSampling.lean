/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DigitalTuner
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CslibFrontier.Foundations.Analysis.Fourier.ContinuousEntropicUncertainty
import CslibFrontier.Foundations.Analysis.Fourier.InverseIntegral
import CslibFrontier.Foundations.Analysis.Fourier.RaisedCosinePulse
import CslibFrontier.Foundations.Analysis.Fourier.SamplingTheorem

/-!
# The sampling theorem for passband signals

A real signal whose frequencies all lie within `W / 2` of a carrier frequency `f₀` can be rebuilt
from `W` complex numbers per second, however high the carrier is. They are the samples of its
baseband representation, a complex signal with bandwidth `W / 2`. A receiver obtains it by lowering
every frequency by `f₀` and removing the frequencies outside the band with a low-pass filter.

The real signal is `𝓕⁻ X` for a square-integrable spectrum `X`, and the sampling period is any `T`
with `W ≤ 1 / T`. The baseband representation is defined from the positive frequencies of `X`. The
negative ones are their mirror image, because the signal is real, so nothing is lost.

## Main definitions

* `Cslib.SamplingTheorem.baseband`: the baseband representation of a real signal. Its
  spectrum is given by `Cslib.SamplingTheorem.baseband_eq_fourierInv`.

## Main results

* `Cslib.SamplingTheorem.baseband_eq_convolution`: the baseband representation as the output of an
  ideal low-pass filter, after every frequency is lowered by `f₀`.
* `Cslib.SamplingTheorem.hasSum_baseband_mul_sinc`: the signal at any time from the samples of its
  baseband representation.
* `Cslib.SamplingTheorem.tendsto_integral_sub_sum_baseband_sq`: the energy of the error of finitely
  many terms tends to zero.
* `Cslib.SamplingTheorem.hasSum_baseband_mul_conj` and
  `Cslib.SamplingTheorem.hasSum_norm_baseband_sq`: inner products and energy from the samples.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Theorem 9.3.1 (p. 172): the sampling theorem for passband signals, with `T = 1 / W`;
  §7.7.3 (p. 138): the baseband representation of a signal of finite energy, by the formula (7.29)
  of Definition 7.6.1 (p. 119) for integrable signals; Proposition 7.7.8 (p. 139): its spectrum;
  Theorem 7.7.12 (vi) (p. 141): the low-pass filter.

The book defines passband signals of finite energy by filtering (Definition 7.2.1, p. 106). By
Proposition 7.7.2 (p. 135) this is the same class of signals, which is not proved here. The book
assumes `0 < W / 2 < f₀`; this is not needed here, except that a cutoff frequency for
`baseband_eq_convolution` exists only if `W / 2 ≤ f₀`. The book writes series from `-∞` to `∞`; the
sums here do not depend on the order of the terms. The book assumes a real signal
in Theorem 7.7.12 (vi); `baseband_eq_convolution` does not.
-/

public section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped FourierTransform ComplexConjugate Real Convolution Topology

namespace Cslib.SamplingTheorem

open ForMathlib.Analysis.Fourier DiscreteTime

variable {X Y : ℝ → ℂ} {T W f₀ : ℝ}

/-- The baseband representation, for the carrier frequency `f₀`, of the real signal with spectrum
`X`: the part of the signal at positive frequencies, with every frequency lowered by `f₀`. It is `0`
if `X` is not integrable over the positive frequencies. -/
@[expose] noncomputable def baseband (f₀ : ℝ) (X : ℝ → ℂ) : ℝ → ℂ :=
  shiftDown f₀ (𝓕⁻ ((Ioi 0).indicator X))

/-- The spectrum of the baseband representation: the positive half of `X`, moved down by `f₀`. -/
theorem baseband_eq_fourierInv (f₀ : ℝ) (X : ℝ → ℂ) :
    baseband f₀ X = 𝓕⁻ fun f => (Ioi 0).indicator X (f + f₀) :=
  shiftDown_fourierInv f₀ _

private theorem fourierInv_conj_neg (X : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ (fun f => conj (X (-f))) t = conj (𝓕⁻ X t) := by
  rw [fourierInv_apply, fourierInv_apply, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  simp only [map_mul, neg_neg, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_mul]

/-- The spectrum of a real signal is conjugate symmetric. -/
private theorem conj_neg_ae_eq (hX₁ : Integrable X) (hX : MemLp X 2)
    (real : ∀ t, (𝓕⁻ X t).im = 0) : ∀ᵐ f, conj (X (-f)) = X f := by
  have h₁ : Integrable fun f => conj (X (-f)) :=
    (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).mpr hX₁.comp_neg
  have h₂ : MemLp (fun f => conj (X (-f))) 2 :=
    (hX.comp_measurePreserving (Measure.measurePreserving_neg volume)).star
  have zero (t : ℝ) : 𝓕⁻ (fun f => conj (X (-f)) - X f) t = 0 := by
    rw [fourierInv_apply]
    simp only [mul_sub]
    rw [integral_sub (integrable_fourierChar_mul h₁ (by fun_prop))
      (integrable_fourierChar_mul hX₁ (by fun_prop)), ← fourierInv_apply, ← fourierInv_apply,
      fourierInv_conj_neg, Complex.conj_eq_iff_im.mpr (real t), sub_self]
  have h := integral_fourierInv_mul_conj (h₁.sub hX₁) (h₂.sub hX) (h₁.sub hX₁) (h₂.sub hX)
  have e : (fun f => conj (X (-f))) - X = fun f => conj (X (-f)) - X f := rfl
  simp only [e, zero, zero_mul, integral_zero, Complex.mul_conj'] at h
  have h : ∫ f, ‖conj (X (-f)) - X f‖ ^ 2 = 0 := by exact_mod_cast h.symm
  have h := (integral_eq_zero_iff_of_nonneg (fun f => by positivity)
    ((h₂.sub hX).integrable_norm_pow two_ne_zero)).mp h
  filter_upwards [h] with f hf
  simpa [sub_eq_zero] using hf

/-- A real signal has the spectrum of its positive frequencies and the mirror image of it. -/
private theorem ae_eq_add (hX₁ : Integrable X) (hX : MemLp X 2) (real : ∀ t, (𝓕⁻ X t).im = 0) :
    ∀ᵐ f, X f = (Ioi 0).indicator X f + conj ((Ioi 0).indicator X (-f)) := by
  have ne : ∀ᵐ f : ℝ, f ≠ 0 := by simp [ae_iff]
  filter_upwards [conj_neg_ae_eq hX₁ hX real, ne] with f h hf
  rcases hf.lt_or_gt with hf | hf
  · simp [indicator, hf, h, hf.not_gt]
  · simp [indicator, hf, hf.not_gt]

/-- A real signal is recovered from its baseband representation. -/
private theorem fourierInv_eq_two_mul_re (hX₁ : Integrable X) (hX : MemLp X 2)
    (real : ∀ t, (𝓕⁻ X t).im = 0) (f₀ t : ℝ) :
    𝓕⁻ X t = (2 * (𝐞 (f₀ * t) * baseband f₀ X t).re : ℝ) := by
  have hP : Integrable ((Ioi 0).indicator X) := hX₁.indicator measurableSet_Ioi
  have hP' : Integrable fun f => conj ((Ioi 0).indicator X (-f)) :=
    (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).mpr hP.comp_neg
  rw [baseband, shiftDown, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, Circle.coe_one, one_mul, ← Complex.add_conj, ← fourierInv_conj_neg]
  simp only [fourierInv_apply]
  rw [← integral_add (integrable_fourierChar_mul hP (by fun_prop))
    (integrable_fourierChar_mul hP' (by fun_prop))]
  refine integral_congr_ae ((ae_eq_add hX₁ hX real).mono fun f h => ?_)
  beta_reduce
  rw [← mul_add, ← h]

/-- The convolution of two signals has the product of their spectra. -/
private theorem convolution_fourierInv_of_memLp (hX₁ : Integrable X) (hX : MemLp X 2)
    (hY₁ : Integrable Y) (hY : MemLp Y 2) (t : ℝ) :
    (𝓕⁻ X ⋆[mul ℂ ℂ] 𝓕⁻ Y) t = 𝓕⁻ (fun f => X f * Y f) t := by
  have hr : Integrable (Nyquist.matchedFilter Y t) :=
    integrable_fourierChar_mul (g := fun f => -(t * f))
      ((LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).mpr hY₁) (by fun_prop)
  have h := integral_fourierInv_mul_conj hX₁ hX hr (Nyquist.memLp_matchedFilter hY t)
  simp only [Nyquist.conj_fourierInv_matchedFilter] at h
  rw [convolution_def, fourierInv_apply]
  refine h.trans (integral_congr_ae (ae_of_all _ fun f => ?_))
  simp only [Nyquist.matchedFilter, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_conj,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
  ring_nf

/-- The inner product of two real signals from their baseband representations. -/
private theorem integral_mul_conj_eq_two_mul_re (hX₁ : Integrable X) (hX : MemLp X 2)
    (realX : ∀ t, (𝓕⁻ X t).im = 0) (hY₁ : Integrable Y) (hY : MemLp Y 2)
    (realY : ∀ t, (𝓕⁻ Y t).im = 0) (f₀ : ℝ) :
    ∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t) =
      (2 * (∫ t, baseband f₀ X t * conj (baseband f₀ Y t)).re : ℝ) := by
  set P := (Ioi 0).indicator X with hP
  set Q := (Ioi 0).indicator Y with hQ
  have hP₂ : MemLp P 2 := hX.indicator measurableSet_Ioi.nullMeasurableSet
  have hQ₂ : MemLp Q 2 := hY.indicator measurableSet_Ioi.nullMeasurableSet
  have shift := measurePreserving_add_right volume f₀
  have int : Integrable fun f => P f * conj (Q f) := hP₂.integrable_mul hQ₂.star
  rw [baseband_eq_fourierInv, baseband_eq_fourierInv, integral_fourierInv_mul_conj hX₁ hX hY₁ hY,
    integral_fourierInv_mul_conj ((hX₁.indicator measurableSet_Ioi).comp_add_right f₀)
      (hP₂.comp_measurePreserving shift) ((hY₁.indicator measurableSet_Ioi).comp_add_right f₀)
      (hQ₂.comp_measurePreserving shift),
    integral_add_right_eq_self (fun f => P f * conj (Q f)) f₀, ← Complex.add_conj, ← integral_conj,
    ← integral_neg_eq_self (fun f => conj (P f * conj (Q f)))]
  have int' : Integrable fun f => conj (P (-f) * conj (Q (-f))) :=
    (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).mpr int.comp_neg
  rw [← integral_add int int']
  refine integral_congr_ae ?_
  have ne : ∀ᵐ f : ℝ, f ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_eq_add hX₁ hX realX, ae_eq_add hY₁ hY realY, ne] with f h h' hf
  rw [h, h']
  rcases hf.lt_or_gt with hf | hf <;> simp [hP, hQ, indicator, hf, hf.not_gt]

/-- The baseband representation has bandwidth `W / 2`. -/
private theorem baseband_band (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) :
    ∀ᵐ f, W / 2 < |f| → (Ioi 0).indicator X (f + f₀) = 0 := by
  filter_upwards [(measurePreserving_add_right volume f₀).quasiMeasurePreserving.ae band]
    with f h hf
  by_cases pos : f + f₀ ∈ Ioi 0
  · rw [indicator_of_mem pos]
    exact h (by rwa [abs_of_pos (mem_Ioi.mp pos), add_sub_cancel_right])
  · exact indicator_of_notMem pos _

private theorem memLp_baseband (hX : MemLp X 2) (f₀ : ℝ) :
    MemLp (fun f => (Ioi 0).indicator X (f + f₀)) 2 :=
  (hX.indicator measurableSet_Ioi.nullMeasurableSet).comp_measurePreserving
    (measurePreserving_add_right volume f₀)

/-- A spectrum in the passband is integrable. -/
private theorem integrable_of_passband (hX : MemLp X 2)
    (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) : Integrable X := by
  refine integrable_of_band (W := |f₀| + W / 2) hX (band.mono fun f h hf => h ?_)
  have := le_abs_self (|f| - f₀)
  have := le_abs_self f₀
  linarith

private theorem half_band (hW : W ≤ 1 / T) : W / 2 ≤ 1 / (2 * T) := by
  have : 1 / T = 1 / (2 * T) + 1 / (2 * T) := by ring
  linarith

/-- For `W ≤ 0` there is no passband. -/
private theorem ae_eq_zero (hW : W ≤ 0) (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) :
    X =ᵐ[volume] 0 := by
  have ne : ∀ᵐ f : ℝ, f ≠ f₀ ∧ f ≠ -f₀ := by
    simp only [Filter.eventually_and]
    constructor <;> simp [ae_iff]
  filter_upwards [band, ne] with f h hf
  refine h ((by linarith : W / 2 ≤ 0).trans_lt (abs_pos.mpr fun e => ?_))
  rcases abs_choice f with a | a
  · exact hf.1 (by linarith)
  · exact hf.2 (by linarith)

/-- For `T ≤ 0` the condition on the rate leaves only the zero signal. -/
private theorem fourierInv_eq_zero_of_nonpos (hT : T ≤ 0) (hW : W ≤ 1 / T)
    (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) : 𝓕⁻ X = 0 ∧ baseband f₀ X = 0 := by
  have h := ae_eq_zero (hW.trans (one_div_nonpos.mpr hT)) band
  have zero {Z : ℝ → ℂ} (hZ : Z =ᵐ[volume] 0) : 𝓕⁻ Z = 0 := by
    ext t
    simp [Real.fourierInv_congr_ae hZ, fourierInv_apply]
  refine ⟨zero h, ?_⟩
  have : (Ioi 0).indicator X =ᵐ[volume] 0 := h.mono fun f hf => by simp [indicator, hf]
  ext t
  simp [baseband, shiftDown, zero this]

/-- **The sampling theorem for passband signals.** A real signal with all its frequencies within
`W / 2` of `f₀` is rebuilt at every time from the samples of its baseband representation, taken at
any rate of at least `W`. -/
theorem hasSum_baseband_mul_sinc (hX : MemLp X 2) (real : ∀ t, (𝓕⁻ X t).im = 0)
    (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) (hW : W ≤ 1 / T) (t : ℝ) :
    HasSum (fun n : ℤ => 2 * (𝐞 (f₀ * t) * baseband f₀ X (n * T)).re * Real.sinc (π * (t / T - n)))
      (𝓕⁻ X t).re := by
  rcases le_or_gt T 0 with hT | hT
  · simp [fourierInv_eq_zero_of_nonpos hT hW band, hasSum_zero]
  have h := hasSum_sample_mul_sinc hT (memLp_baseband hX f₀)
    ((baseband_band band).mono fun f h hf => h ((half_band hW).trans_lt hf)) t
  rw [← baseband_eq_fourierInv] at h
  rw [fourierInv_eq_two_mul_re (integrable_of_passband hX band) hX real f₀ t, Complex.ofReal_re]
  refine ((Complex.hasSum_re (h.mul_left (𝐞 (f₀ * t) : ℂ))).mul_left 2).congr_fun fun n => ?_
  rw [← mul_assoc (𝐞 _ : ℂ), Complex.re_mul_ofReal, mul_assoc]

/-- A shifted sinc pulse has finite energy, as a square root raised cosine pulse without
roll-off. -/
private theorem memLp_sinc (hT : 0 < T) (n : ℤ) :
    MemLp (fun t => (Real.sinc (π * (t / T - n)) : ℂ)) 2 := by
  have h₂ := Nyquist.memLp_sqrt_raisedCosine 0 T
  have h₁ := integrable_of_band (W := 1 / (2 * T)) h₂ (ae_of_all _ fun f hf => by
    rw [Nyquist.raisedCosine, sub_zero, add_zero, ite_eq_right (not_le.mpr hf),
      ite_eq_right (not_le.mpr hf), Real.sqrt_zero, Complex.ofReal_zero])
  have h := ((Lp.memLp _).ae_eq (fourierInv_toLp_ae_eq_fourierIntegralInv h₁ h₂)).const_mul (√T : ℂ)
  refine (h.comp_measurePreserving (measurePreserving_sub_right volume (n * T))).ae_eq
    (ae_of_all _ fun t => ?_)
  have hr : (√T : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have e : π * (t - n * T) / T = π * (t / T - n) := by field_simp
  simp [Nyquist.fourierInv_sqrt_raisedCosine hT le_rfl zero_le_one, e, hr]

/-- **The sampling theorem for passband signals, in energy.** The energy of the error of the series
in `hasSum_baseband_mul_sinc` tends to zero as more samples are included, in any order. -/
theorem tendsto_integral_sub_sum_baseband_sq (hX : MemLp X 2)
    (real : ∀ t, (𝓕⁻ X t).im = 0) (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0)
    (hW : W ≤ 1 / T) :
    Tendsto (fun s : Finset ℤ => ∫ t, ((𝓕⁻ X t).re - 2 * (𝐞 (f₀ * t) *
      ∑ n ∈ s, baseband f₀ X (n * T) * Real.sinc (π * (t / T - n))).re) ^ 2) atTop (𝓝 0) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [fourierInv_eq_zero_of_nonpos hT hW band]
  have hX₁ := integrable_of_passband hX band
  have hB := memLp_baseband hX f₀
  have bandB : ∀ᵐ f, 1 / (2 * T) < |f| → (Ioi 0).indicator X (f + f₀) = 0 :=
    (baseband_band band).mono fun f h hf => h ((half_band hW).trans_lt hf)
  have lim := (tendsto_integral_norm_sub_sum_sq hT hB bandB).const_mul 4
  rw [mul_zero, ← baseband_eq_fourierInv] at lim
  refine squeeze_zero (fun s => integral_nonneg fun t => sq_nonneg _) (fun s => ?_) lim
  have fin : MemLp (baseband f₀ X) 2 := by
    rw [baseband_eq_fourierInv]
    exact (Lp.memLp _).ae_eq
      (fourierInv_toLp_ae_eq_fourierIntegralInv (integrable_of_band hB bandB) hB)
  have int := (fin.sub (memLp_finsetSum s fun n _ =>
    (memLp_sinc hT n).const_mul (baseband f₀ X (n * T)))).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) (int.const_mul 4)
    (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [fourierInv_eq_two_mul_re hX₁ hX real f₀ t, Complex.ofReal_re, ← mul_sub, ← Complex.sub_re,
    ← mul_sub, mul_pow]
  have := Complex.abs_re_le_norm ((𝐞 (f₀ * t) : ℂ) * (baseband f₀ X t -
    ∑ n ∈ s, baseband f₀ X (n * T) * Real.sinc (π * (t / T - n))))
  rw [norm_mul, Circle.norm_coe, one_mul] at this
  have := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  nlinarith only [this]

/-- **Inner products from complex samples.** The inner product of two real passband signals is
`2 T` times the real part of the inner product of the samples of their baseband representations. -/
theorem hasSum_baseband_mul_conj (hX : MemLp X 2) (realX : ∀ t, (𝓕⁻ X t).im = 0)
    (bandX : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) (hY : MemLp Y 2)
    (realY : ∀ t, (𝓕⁻ Y t).im = 0) (bandY : ∀ᵐ f, W / 2 < |(|f| - f₀)| → Y f = 0)
    (hW : W ≤ 1 / T) :
    HasSum (fun n : ℤ => 2 * T * (baseband f₀ X (n * T) * conj (baseband f₀ Y (n * T))).re)
      (∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t)).re := by
  rcases le_or_gt T 0 with hT | hT
  · simp [fourierInv_eq_zero_of_nonpos hT hW bandX, hasSum_zero]
  have h := hasSum_sample_mul_conj hT (memLp_baseband hX f₀) (memLp_baseband hY f₀)
    ((baseband_band bandX).mono fun f h hf => h ((half_band hW).trans_lt hf))
    ((baseband_band bandY).mono fun f h hf => h ((half_band hW).trans_lt hf))
  rw [← baseband_eq_fourierInv, ← baseband_eq_fourierInv] at h
  rw [integral_mul_conj_eq_two_mul_re (integrable_of_passband hX bandX) hX realX
    (integrable_of_passband hY bandY) hY realY f₀, Complex.ofReal_re]
  refine ((Complex.hasSum_re h).mul_left 2).congr_fun fun n => ?_
  rw [Complex.re_ofReal_mul, mul_assoc]

/-- **Energy from complex samples.** The energy of a real passband signal is `2 T` times the energy
of the samples of its baseband representation. -/
theorem hasSum_norm_baseband_sq (hX : MemLp X 2) (real : ∀ t, (𝓕⁻ X t).im = 0)
    (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) (hW : W ≤ 1 / T) :
    HasSum (fun n : ℤ => 2 * T * ‖baseband f₀ X (n * T)‖ ^ 2) (∫ t, ‖𝓕⁻ X t‖ ^ 2) := by
  have h := hasSum_baseband_mul_conj hX real band hX real band hW
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

/-- **Mixing and filtering.** The baseband representation is obtained by lowering every frequency
of the signal by `f₀` and applying an ideal low-pass filter. The cutoff frequency `B` must keep the
band around `0` and remove the one around `-2 f₀`. -/
theorem baseband_eq_convolution {B : ℝ} (hX : MemLp X 2)
    (band : ∀ᵐ f, W / 2 < |(|f| - f₀)| → X f = 0) (hB : W / 2 ≤ B) (hB' : B ≤ 2 * f₀ - W / 2) :
    baseband f₀ X =
      shiftDown f₀ (𝓕⁻ X) ⋆[mul ℂ ℂ] 𝓕⁻ ((Icc (-B) B).indicator fun _ => (1 : ℂ)) := by
  have hX' : MemLp (fun f => X (f + f₀)) 2 :=
    hX.comp_measurePreserving (measurePreserving_add_right volume f₀)
  have hI : MemLp ((Icc (-B) B).indicator fun _ => (1 : ℂ)) 2 :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (.inr measure_Icc_lt_top.ne)
  rw [shiftDown_fourierInv, baseband_eq_fourierInv]
  ext t
  rw [convolution_fourierInv_of_memLp ((integrable_of_passband hX band).comp_add_right f₀) hX'
    ((integrable_indicator_iff measurableSet_Icc).mpr (by simp)) hI, fourierInv_apply,
    fourierInv_apply]
  refine integral_congr_ae ?_
  have ne : ∀ᵐ f : ℝ, f ≠ B ∧ f ≠ -B ∧ f ≠ -f₀ := by
    simp only [Filter.eventually_and]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ae_iff]
  filter_upwards [(measurePreserving_add_right volume f₀).quasiMeasurePreserving.ae band, ne]
    with f h hf
  congr 1
  by_cases hb : W / 2 < |(|f + f₀| - f₀)|
  · simp [indicator, h hb]
  rw [not_lt, abs_le] at hb
  rcases lt_or_gt_of_ne (fun e => hf.2.2 (by linarith) : f + f₀ ≠ 0) with neg | pos
  · rw [abs_of_neg neg] at hb
    have out : f ∉ Icc (-B) B := fun m => hf.2.1 (le_antisymm (by linarith) m.1)
    rw [indicator_of_notMem out, indicator_of_notMem (notMem_Ioi.mpr neg.le), mul_zero]
  · rw [abs_of_pos pos] at hb
    have mem : f ∈ Icc (-B) B := ⟨by linarith, by linarith⟩
    rw [indicator_of_mem mem, indicator_of_mem (mem_Ioi.mpr pos), mul_one]

end Cslib.SamplingTheorem
