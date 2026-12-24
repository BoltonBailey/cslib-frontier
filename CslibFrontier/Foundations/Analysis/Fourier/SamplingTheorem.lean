/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CslibFrontier.Foundations.Analysis.Fourier.ContinuousEntropicUncertainty

/-!
# The sampling theorem

A signal of finite energy with no frequencies above half the sampling rate can be rebuilt from its
samples. This file proves the theorem in three forms: the samples determine the signal at every
time, they determine its energy and its inner products, and the energy of the error after finitely
many terms of the series is the sampling period times the energy of the samples left out.

The signal is the inverse Fourier transform `𝓕⁻ X` of a square-integrable spectrum `X`, and `T` is
the sampling period. The spectrum vanishes at almost every frequency above `1 / (2 T)`, so it is
integrable and the inverse transform is an ordinary integral. Taking the `L²` Fourier transform of a
signal as `X` applies the results to the continuous representative of that signal.

## Main results

* `Cslib.SamplingTheorem.hasSum_sample_mul_sinc`: the signal at time `t` is the sum of the samples
  `x (n T)` times `sinc (π (t / T - n))`.
* `Cslib.SamplingTheorem.hasSum_sample_mul_conj`: the inner product of two signals is `T` times the
  inner product of their samples.
* `Cslib.SamplingTheorem.hasSum_norm_sample_sq`: the energy of a signal is `T` times the energy of
  its samples.
* `Cslib.SamplingTheorem.integral_norm_sub_sum_sq`: the energy of the error of a finite part of the
  series.
* `Cslib.SamplingTheorem.tendsto_integral_norm_sub_sum_sq`: the series converges to the signal in
  energy.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Section 8.4: bandlimited signals of finite energy (8.18) to (8.20) (p. 152), the `L²` sampling
  theorem 8.4.3 and Note 8.4.4 (p. 155), and the pointwise sampling theorem 8.4.5 (pp. 155-156) for
  signals of finite energy, the case of Exercise 8.12 (p. 164).

The book defines bandlimited signals of finite energy by filtering (Definition 6.4.1), and proves
that this is equivalent to (8.18) to (8.20) (Proposition 6.4.5, p. 84); that equivalence is not
proved here. The book writes `sinc ξ` for `sin (π ξ) / (π ξ)`, which is `Real.sinc (π ξ)`, and sums
from `-L` to `L`. The sums here do not depend on the order of the terms. The book's pointwise
theorem assumes only that the spectrum is integrable; here it is square integrable as well. The
formula for the energy of the error is not in the book.
-/

public section

open MeasureTheory Set Filter
open scoped FourierTransform ComplexConjugate Topology Real

namespace Cslib.SamplingTheorem

variable {X Y : ℝ → ℂ} {T : ℝ}

private theorem fourierInv_apply (X : ℝ → ℂ) (t : ℝ) : 𝓕⁻ X t = ∫ f, 𝐞 (f * t) * X f := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  simp [Circle.smul_def, mul_comm]

/-- A square-integrable spectrum that vanishes outside a band is integrable. -/
private theorem integrable_of_band {W : ℝ} (hX : MemLp X 2) (band : ∀ᵐ f, W < |f| → X f = 0) :
    Integrable X := by
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc (-W) W)
    ((hX.restrict _).integrable one_le_two) (band.mono fun f h hf => h ?_)
  rwa [mem_Icc, ← abs_le, not_le] at hf

/-- An integral over the band is an integral over the line. -/
private theorem setIntegral_band {G : ℝ → ℂ} {W : ℝ} (band : ∀ᵐ f, W < |f| → G f = 0) :
    ∫ f in Ioc (-W) W, G f = ∫ f, G f := by
  rw [← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (band.mono fun f h hf => h ?_)
  rwa [mem_Icc, ← abs_le, not_le] at hf

section Circle

variable [hP : Fact (0 < T⁻¹)]

/-- One period of the spectrum, on the circle of length `1 / T`. -/
private theorem memLp_period (hX : MemLp X 2) (T : ℝ) [Fact (0 < T⁻¹)] :
    MemLp (AddCircle.liftIoc T⁻¹ (-(1 / (2 * T))) X) 2 AddCircle.haarAddCircle :=
  (hX.restrict _).memLp_liftIoc.haarAddCircle

private theorem band_end : -(1 / (2 * T)) + T⁻¹ = 1 / (2 * T) := by
  have : T ≠ 0 := (inv_pos.mp hP.out).ne'
  field_simp
  norm_num

/-- The Fourier coefficients of the period are the samples of the signal. -/
private theorem fourierCoeff_period (band : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) (n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIoc T⁻¹ (-(1 / (2 * T))) X) n =
      T * 𝓕⁻ X ((-n : ℤ) * T) := by
  have hT : T ≠ 0 := (inv_pos.mp hP.out).ne'
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral,
    intervalIntegral.integral_of_le (by linarith [hP.out]), band_end,
    setIntegral_band (band.mono fun f h hf => by rw [h hf, smul_zero]), fourierInv_apply,
    Complex.real_smul]
  congr 1
  · congr 1
    field_simp
    norm_num
  · refine integral_congr_ae (ae_of_all _ fun f => ?_)
    beta_reduce
    rw [smul_eq_mul, AddCircle.fourier_coe_apply, Real.fourierChar_apply, sub_neg_eq_add,
      ← add_div, one_add_one_eq_two, div_mul_cancel_left₀ two_ne_zero]
    congr 2
    push_cast
    field_simp

/-- The inner product of the periods is that of the spectra, scaled by `T`. -/
private theorem inner_period (hX : MemLp X 2) (hY : MemLp Y 2)
    (band : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) :
    inner ℂ ((memLp_period hY T).toLp _) ((memLp_period hX T).toLp _) =
      T * ∫ f, X f * conj (Y f) := by
  have : inner ℂ ((memLp_period hY T).toLp _) ((memLp_period hX T).toLp _) =
      ∫ x, AddCircle.liftIoc T⁻¹ (-(1 / (2 * T))) (fun f => X f * conj (Y f)) x
        ∂AddCircle.haarAddCircle := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_period hX T).coeFn_toLp,
      (memLp_period hY T).coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply]
    simp only [AddCircle.liftIoc, Function.comp_apply, domRestrict_apply]
  rw [this, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by linarith [hP.out]), band_end,
    setIntegral_band (band.mono fun f h hf => by rw [h hf, zero_mul]), inv_inv, Complex.real_smul]

/-- Parseval's identity for the inner product of two functions on a circle. -/
private theorem hasSum_fourierCoeff_mul_conj {L : ℝ} [Fact (0 < L)] {F G : AddCircle L → ℂ}
    (hF : MemLp F 2 AddCircle.haarAddCircle) (hG : MemLp G 2 AddCircle.haarAddCircle) :
    HasSum (fun n => AddCircle.fourierCoeff F n * conj (AddCircle.fourierCoeff G n))
      (inner ℂ (hG.toLp G) (hF.toLp F)) := by
  refine (AddCircle.fourierBasis.hasSum_inner_mul_inner (hG.toLp G) (hF.toLp F)).congr_fun
    fun n => ?_
  rw [← inner_conj_symm (hG.toLp G), ← HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
    AddCircle.fourierCoeff_congr_ae hF.coeFn_toLp, AddCircle.fourierCoeff_congr_ae hG.coeFn_toLp,
    mul_comm]

end Circle

/-- The inner product of two spectra from the samples of the signals. -/
private theorem hasSum_mul_conj_spectrum (hT : 0 < T) (hX : MemLp X 2) (hY : MemLp Y 2)
    (bandX : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) (bandY : ∀ᵐ f, 1 / (2 * T) < |f| → Y f = 0) :
    HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ Y (n * T)))) (∫ f, X f * conj (Y f)) := by
  have hP : Fact (0 < T⁻¹) := ⟨inv_pos.mpr hT⟩
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have sum := hasSum_fourierCoeff_mul_conj (memLp_period hX T) (memLp_period hY T)
  rw [inner_period hX hY bandX] at sum
  have sum := (Equiv.neg ℤ).hasSum_iff.mpr (sum.mul_left (T : ℂ)⁻¹)
  rw [inv_mul_cancel_left₀ hTC] at sum
  refine sum.congr_fun fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [fourierCoeff_period bandX, fourierCoeff_period bandY, neg_neg, map_mul, Complex.conj_ofReal]
  field_simp

/-- Plancherel's theorem for the inverse Fourier integral of two integrable functions. -/
private theorem integral_fourierInv_mul_conj (hX₁ : Integrable X) (hX : MemLp X 2)
    (hY₁ : Integrable Y) (hY : MemLp Y 2) :
    ∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t) = ∫ f, X f * conj (Y f) := by
  open ForMathlib.Analysis.Fourier in
  have h : inner ℂ (𝓕⁻ (hY.toLp Y)) (𝓕⁻ (hX.toLp X)) = inner ℂ (hY.toLp Y) (hX.toLp X) := by
    rw [← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq,
      FourierTransform.fourier_fourierInv_eq]
  rw [L2.inner_def, L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [fourierInv_toLp_ae_eq_fourierIntegralInv hX₁ hX,
      fourierInv_toLp_ae_eq_fourierIntegralInv hY₁ hY] with t h₁ h₂
    rw [h₁, h₂]
    rfl
  · filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with f h₁ h₂
    rw [h₁, h₂]
    rfl

/-- **Inner products from samples.** The inner product of two signals with no frequencies above
`1 / (2 T)` is `T` times the inner product of their samples. -/
theorem hasSum_sample_mul_conj (hT : 0 < T) (hX : MemLp X 2) (hY : MemLp Y 2)
    (bandX : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) (bandY : ∀ᵐ f, 1 / (2 * T) < |f| → Y f = 0) :
    HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ Y (n * T))))
      (∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t)) := by
  rw [integral_fourierInv_mul_conj (integrable_of_band hX bandX) hX
    (integrable_of_band hY bandY) hY]
  exact hasSum_mul_conj_spectrum hT hX hY bandX bandY

/-- **Energy from samples.** The energy of a signal with no frequencies above `1 / (2 T)` is `T`
times the energy of its samples. -/
theorem hasSum_norm_sample_sq (hT : 0 < T) (hX : MemLp X 2)
    (band : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) :
    HasSum (fun n : ℤ => T * ‖𝓕⁻ X (n * T)‖ ^ 2) (∫ t, ‖𝓕⁻ X t‖ ^ 2) := by
  have h := hasSum_sample_mul_conj hT hX hX band band
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

/-- The part of a tone within the band. -/
private noncomputable def tone (T s f : ℝ) : ℂ :=
  (Icc (-(1 / (2 * T))) (1 / (2 * T))).indicator (fun f => (𝐞 (-(f * s)) : ℂ)) f

private theorem tone_band (T s : ℝ) {f : ℝ} (hf : 1 / (2 * T) < |f|) : tone T s f = 0 :=
  indicator_of_notMem (by rwa [mem_Icc, ← abs_le, not_le]) _

private theorem memLp_tone (T s : ℝ) : MemLp (tone T s) 2 := by
  have := Real.continuous_fourierChar
  refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr ?_
  have : IsFiniteMeasure (volume.restrict (Icc (-(1 / (2 * T))) (1 / (2 * T)))) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact .of_bound (by fun_prop : Continuous fun f : ℝ => (𝐞 (-(f * s)) : ℂ)).aestronglyMeasurable
    1 (ae_of_all _ fun f => (Circle.norm_coe _).le)

/-- The part of a tone within the band is the spectrum of a shifted `sinc`. -/
private theorem fourierInv_tone (hT : 0 < T) (s t : ℝ) :
    T * 𝓕⁻ (tone T s) t = (Real.sinc (π * ((t - s) / T)) : ℂ) := by
  have h : 𝓕⁻ (tone T s) t =
      ∫ f in -(1 / (2 * T))..1 / (2 * T), Complex.exp ((2 * π * (t - s) * f : ℝ) * Complex.I) := by
    rw [fourierInv_apply, intervalIntegral.integral_of_le (by
      have : 0 < 1 / (2 * T) := by positivity
      linarith), ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only [tone, indicator_apply]
    split_ifs
    · rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [mul_zero]
  rw [h]
  rcases eq_or_ne t s with rfl | hs
  · simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero,
      Complex.ofReal_one]
    push_cast
    field_simp
    norm_num
  · have hc : 2 * π * (t - s) ≠ 0 := by
      have := sub_ne_zero.mpr hs
      positivity
    rw [intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (x * Complex.I)) hc, mul_neg, integral_exp_mul_I_eq_sinc,
      show 2 * π * (t - s) * (1 / (2 * T)) = π * ((t - s) / T) by field_simp, Complex.real_smul]
    have hc' : (t - s : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs
    have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

/-- **The sampling theorem.** A signal of finite energy with no frequencies above `1 / (2 T)` is, at
every time, the sum of its samples at the multiples of `T` times shifted `sinc` functions. -/
theorem hasSum_sample_mul_sinc (hT : 0 < T) (hX : MemLp X 2)
    (band : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) (t : ℝ) :
    HasSum (fun n : ℤ => 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n))) (𝓕⁻ X t) := by
  have h := hasSum_mul_conj_spectrum hT hX (memLp_tone T t) band
    (ae_of_all _ fun f => tone_band T t)
  have value : ∫ f, X f * conj (tone T t f) = 𝓕⁻ X t := by
    rw [fourierInv_apply]
    refine integral_congr_ae (band.mono fun f h => ?_)
    beta_reduce
    by_cases hf : f ∈ Icc (-(1 / (2 * T))) (1 / (2 * T))
    · rw [tone, indicator_of_mem hf, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg,
        mul_comm]
    · rw [h (by rwa [mem_Icc, ← abs_le, not_le] at hf), zero_mul, mul_zero]
  rw [value] at h
  refine h.congr_fun fun n => ?_
  rw [mul_left_comm, ← Complex.conj_ofReal T, ← map_mul, fourierInv_tone hT, Complex.conj_ofReal,
    ← Real.sinc_neg]
  congr 3
  field_simp
  ring

/-- The signal that remains after some terms of the sampling series are removed. -/
private theorem fourierInv_sub_sum (hT : 0 < T) (hX : Integrable X) (c : ℤ → ℂ) (s : Finset ℤ)
    (t : ℝ) : 𝓕⁻ (fun f => X f - ∑ n ∈ s, c n * (T * tone T (n * T) f)) t =
      𝓕⁻ X t - ∑ n ∈ s, c n * Real.sinc (π * (t / T - n)) := by
  have char {Z : ℝ → ℂ} (hZ : Integrable Z) : Integrable fun f => (𝐞 (f * t) : ℂ) * Z f := by
    have := Real.continuous_fourierChar
    exact hZ.bdd_mul (c := 1) (by fun_prop : Continuous fun f : ℝ =>
      (𝐞 (f * t) : ℂ)).aestronglyMeasurable (ae_of_all _ fun f => (Circle.norm_coe _).le)
  have ht (n : ℤ) := char (integrable_of_band (memLp_tone T (n * T))
    (ae_of_all _ fun f => tone_band T _))
  simp only [fourierInv_apply, mul_sub, Finset.mul_sum]
  have e (n : ℤ) (f : ℝ) : (𝐞 (f * t) : ℂ) * (c n * (T * tone T (n * T) f)) =
      c n * T * (𝐞 (f * t) * tone T (n * T) f) := by ring
  simp only [e]
  rw [integral_sub (char hX) (integrable_finsetSum _ fun n _ => (ht n).const_mul _),
    integral_finsetSum _ fun n _ => (ht n).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, ← fourierInv_apply, mul_assoc, fourierInv_tone hT]
  congr 4
  field_simp

/-- **The energy of the error.** Rebuilding the signal from the samples in a finite set leaves an
error whose energy is `T` times the energy of the other samples. -/
theorem integral_norm_sub_sum_sq (hT : 0 < T) (hX : MemLp X 2)
    (band : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) (s : Finset ℤ) :
    ∫ t, ‖𝓕⁻ X t - ∑ n ∈ s, 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n))‖ ^ 2 =
      T * ∑' n : {n // n ∉ s}, ‖𝓕⁻ X (n * T)‖ ^ 2 := by
  set c : ℤ → ℂ := fun n => 𝓕⁻ X (n * T)
  have rest := fourierInv_sub_sum hT (integrable_of_band hX band) c s
  have h := hasSum_norm_sample_sq hT (X := fun f => X f - ∑ n ∈ s, c n * (T * tone T (n * T) f))
    (hX.sub (memLp_finsetSum _ fun n _ => ((memLp_tone T _).const_mul _).const_mul _))
    (band.mono fun f h hf => by simp [h hf, tone_band T _ hf])
  simp only [rest] at h
  rw [← h.tsum_eq, tsum_mul_left]
  congr 1
  refine Eq.trans (tsum_congr fun k => ?_) (tsum_subtype {n | n ∉ s} fun n => ‖c n‖ ^ 2).symm
  have node (n : ℤ) : (Real.sinc (π * (k * T / T - n)) : ℂ) = if n = k then 1 else 0 := by
    rw [mul_div_cancel_right₀ _ hT.ne']
    split_ifs with hn
    · simp [hn]
    · have : ((k - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hn)
      rw [← Int.cast_sub, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero this), mul_comm π,
        Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero]
  simp only [node, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', indicator_apply, mem_ofPred_eq]
  by_cases hk : k ∈ s <;> simp [hk, c]

/-- **The sampling theorem in energy.** The energy of the error of the sampling series tends to
zero as more samples are included, in any order. -/
theorem tendsto_integral_norm_sub_sum_sq (hT : 0 < T) (hX : MemLp X 2)
    (band : ∀ᵐ f, 1 / (2 * T) < |f| → X f = 0) :
    Tendsto (fun s : Finset ℤ =>
      ∫ t, ‖𝓕⁻ X t - ∑ n ∈ s, 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n))‖ ^ 2) atTop (𝓝 0) := by
  simp only [integral_norm_sub_sum_sq hT hX band]
  simpa using (tendsto_tsum_compl_atTop_zero fun n : ℤ => ‖𝓕⁻ X (n * T)‖ ^ 2).const_mul T

end Cslib.SamplingTheorem
