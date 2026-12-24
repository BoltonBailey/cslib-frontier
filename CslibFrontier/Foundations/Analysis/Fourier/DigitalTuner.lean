/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries

/-!
# Filtering and tuning a sampled signal

A receiver can select a radio channel with analogue parts: lower every frequency by `f₀`, filter,
and sample the result slowly. It can also sample the whole band quickly and do the same work on the
samples: lower every frequency, apply a digital filter, and keep every `M`th sample. This file shows
that the two give the same samples when the filters have the same frequency response at the
frequencies that are present, and bounds the difference when they do not.

The signal is the inverse Fourier transform of an integrable spectrum `X`, and `T` is the sampling
period. A digital filter with frequency response `H` acts on the frequency `f` of the signal as
`H (T f)`, which has period `1 / T` in `f`. No band limit is assumed, so frequencies beyond half the
sampling rate are included, with the response that aliasing gives them.

## Main definitions

* `Cslib.DiscreteTime.sample`: the samples of a signal.
* `Cslib.DiscreteTime.shiftDown`: the signal with every frequency lowered.

## Main results

* `Cslib.DiscreteTime.convolution_sample_fourierInv`: filtering the samples multiplies the spectrum
  of the signal by `H (T f)`.
* `Cslib.DiscreteTime.summable_sample_of_bandLimited`: the samples of an integrable band-limited
  signal are summable.
* `Cslib.DiscreteTime.dtft_sample_of_bandLimited`: impulse invariance, the digital filter with the
  frequency response of a given band-limited analogue filter.
* `Cslib.DiscreteTime.norm_decimate_convolution_sample_sub_le`: the difference between digital and
  analogue tuning, from the difference between the frequency responses.
* `Cslib.DiscreteTime.decimate_convolution_sample_eq`: digital and analogue tuning agree when the
  frequency responses do.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], Section 4.4.1, equations (4.36) to (4.38) (p. 168) and the remark
  on aliasing (p. 169); Section 4.4.2, impulse invariance (4.49), (4.54) and (4.55) (pp. 173-174).
  The book writes frequencies as the angles `Ω = 2 π f` and `ω = Ω T`. It states the first result
  for the output rebuilt from the samples by an ideal low-pass filter; here it is
  stated for the samples themselves.

The book does not discuss the summability of the samples. Impulse invariance is proved here for an
integrable impulse response, which leaves out the ideal low-pass filter of the book's Example 4.5.
Selecting a channel digitally is a classical technique, but the cited sections do not treat it. The
bound on its error, and the condition for exact agreement, are proved here without a source.
-/

@[expose] public section

open scoped DiscreteConvolution FourierTransform Convolution SchwartzMap ContDiff
open MeasureTheory ContinuousLinearMap

namespace Cslib.DiscreteTime

/-- The samples of the signal `u` at the multiples of the sampling period `T`. -/
def sample (T : ℝ) (u : ℝ → ℂ) (n : ℤ) : ℂ := u (n * T)

/-- The signal `u` with every frequency lowered by `f₀`. -/
noncomputable def shiftDown (f₀ : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ := 𝐞 (-(f₀ * t)) * u t

variable {h : ℤ → ℂ} {g X : ℝ → ℂ} {T f₀ : ℝ}

private theorem fourierInv_apply (X : ℝ → ℂ) (t : ℝ) : 𝓕⁻ X t = ∫ f, 𝐞 (f * t) * X f := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  simp [Circle.smul_def, mul_comm]

private theorem integrable_char_mul (hX : Integrable X) (t : ℝ) :
    Integrable fun f => (𝐞 (f * t) : ℂ) * X f := by
  refine hX.bdd_mul (c := 1) ?_ (ae_of_all _ fun f => (Circle.norm_coe _).le)
  have := Real.continuous_fourierChar
  exact (by fun_prop : Continuous fun f : ℝ => (𝐞 (f * t) : ℂ)).aestronglyMeasurable

/-- Lowering every frequency of a signal by `f₀` shifts its spectrum. -/
theorem shiftDown_fourierInv (f₀ : ℝ) (X : ℝ → ℂ) :
    shiftDown f₀ (𝓕⁻ X) = 𝓕⁻ fun f => X (f + f₀) := by
  funext t
  rw [shiftDown, fourierInv_apply, fourierInv_apply, ← integral_const_mul,
    ← integral_add_right_eq_self _ f₀]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  beta_reduce
  rw [← mul_assoc, ← coe_fourierChar_add]
  congr 3
  ring

/-- **Digital filtering of a sampled signal.** Filtering the samples of the signal with spectrum `X`
gives the samples of the signal with spectrum `H (T f) * X f`, where `H` is the frequency response
of the digital filter. The source assumes that `X` vanishes from half the sampling rate upwards, and
states the result for the output rebuilt from the samples; here the other frequencies may be
present, and the result is about the samples. -/
theorem convolution_sample_fourierInv (hh : Summable h) (hX : Integrable X) (T : ℝ) (n : ℤ) :
    (h ⋆ᵣ₊ sample T (𝓕⁻ X)) n = 𝓕⁻ (fun f => dtft h (T * f) * X f) (n * T) := by
  have term (k : ℤ) : h k * sample T (𝓕⁻ X) (n - k) =
      ∫ f, h k * (𝐞 (f * ((n - k : ℤ) * T)) * X f) := by
    rw [sample, fourierInv_apply, integral_const_mul]
  have norm (k : ℤ) : ∫ f, ‖h k * (𝐞 (f * ((n - k : ℤ) * T)) * X f)‖ = ‖h k‖ * ∫ f, ‖X f‖ := by
    simp only [norm_mul, Circle.norm_coe, one_mul, integral_const_mul]
  rw [convolution_apply, tsum_congr term, fourierInv_apply,
    integral_tsum_of_summable_integral_norm (fun k => (integrable_char_mul hX _).const_mul _)
      (by simpa only [norm] using hh.norm.mul_right _)]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  beta_reduce
  rw [dtft, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show f * ((n - k : ℤ) * T) = f * (n * T) + -(k * (T * f)) by push_cast; ring,
    coe_fourierChar_add]
  ring

/-- An analogue filter multiplies the spectrum by its frequency response. -/
private theorem convolution_fourierInv (hg : Integrable g) (hX : Integrable X) (t : ℝ) :
    (g ⋆[mul ℂ ℂ] 𝓕⁻ X) t = 𝓕⁻ (fun f => 𝓕 g f * X f) t := by
  have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hg (integrable_char_mul hX t)
  rw [fourierInv_apply, convolution_def]
  refine Eq.trans ?_ (flip.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    beta_reduce
    rw [mul_apply', fourierInv_apply, smul_eq_mul, VectorFourier.fourierIntegral]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    beta_reduce
    rw [Circle.smul_def, smul_eq_mul, ← mul_assoc, ← coe_fourierChar_add]
    congr 3
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    ring
  · refine integral_congr_ae (ae_of_all _ fun f => ?_)
    beta_reduce
    rw [smul_eq_mul, mul_left_comm]
    rfl

private theorem continuous_fourier (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg

/-- The frequency response of an integrable band-limited filter is integrable. -/
private theorem integrable_fourier {W : ℝ} (hg : Integrable g)
    (band : ∀ f, W < |f| → 𝓕 g f = 0) : Integrable (𝓕 g) := by
  refine (continuous_fourier hg).integrable_of_hasCompactSupport
    (.intro (isCompact_Icc (a := -W) (b := W)) fun x hx => band x ?_)
  rw [Set.mem_Icc, ← abs_le, not_le] at hx
  exact hx

/-- A continuous function that vanishes outside a band vanishes at the edges. -/
private theorem eq_zero_of_le_abs {G : ℝ → ℂ} {W f : ℝ} (hG : Continuous G)
    (band : ∀ f, W < |f| → G f = 0) (hf : W ≤ |f|) : G f = 0 := by
  have closed : IsClosed {x | G x = 0} := isClosed_eq hG continuous_const
  rcases le_total 0 f with h | h
  · rw [abs_of_nonneg h] at hf
    refine closure_minimal (s := Set.Ioi f) (fun x hx => band x ?_) closed ?_
    · exact (hf.trans_lt hx).trans_le (le_abs_self x)
    · rw [closure_Ioi]; exact Set.self_mem_Ici
  · rw [abs_of_nonpos h] at hf
    refine closure_minimal (s := Set.Iio f) (fun x hx => band x ?_) closed ?_
    · exact (hf.trans_lt (neg_lt_neg hx)).trans_le (neg_le_abs x)
    · rw [closure_Iio]; exact Set.self_mem_Iic

/-- A translate of `1 / (1 + t ^ 2)` has bounded sums over the multiples of `T`, whatever the
translation. -/
private theorem exists_sum_le {T : ℝ} (hT : 0 < T) : ∃ B, ∀ (s : ℝ) (S : Finset ℤ),
    ∑ n ∈ S, 1 / (1 + (n * T - s) ^ 2) ≤ B := by
  have base : Summable fun n : ℤ => 2 * (1 + T ^ 2) * (1 / (T ^ 2 * (n : ℝ) ^ 2)) := by
    have := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
    refine (this.mul_left (2 * (1 + T ^ 2) / T ^ 2)).congr fun n => ?_
    field_simp
  have dom : Summable fun n : ℤ => 2 * (1 + T ^ 2) * (1 / (1 + (n * T) ^ 2)) := by
    refine Summable.of_norm_bounded_eventually base ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith
  refine ⟨∑' n : ℤ, 2 * (1 + T ^ 2) * (1 / (1 + (n * T) ^ 2)), fun s S => ?_⟩
  set m := ⌊s / T⌋
  have lo : m * T ≤ s := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hi : s < (m + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  have inj := (Equiv.subRight m).injective
  refine le_trans ?_ ((dom.comp_injective inj).sum_le_tsum S fun _ _ => by
    dsimp; positivity) |>.trans_eq
    ((Equiv.subRight m).tsum_eq fun n : ℤ => 2 * (1 + T ^ 2) * (1 / (1 + (n * T) ^ 2)))
  refine Finset.sum_le_sum fun n _ => ?_
  simp only [Function.comp, Equiv.subRight_apply]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  set u := s - m * T
  have e : (n * T - s) = (n - m) * T - u := by ring
  have hu : u ^ 2 ≤ T ^ 2 := by
    have : 0 ≤ u := by linarith
    gcongr; linarith
  rw [e]
  nlinarith [sq_nonneg ((n - m) * T - 2 * u),
    mul_nonneg (sq_nonneg T) (sq_nonneg ((n - m) * T - u))]

/-- A Schwartz function that is one on a given band. -/
private theorem exists_cutoff {W : ℝ} (hW : 0 < W) : ∃ (Φ : 𝓢(ℝ, ℂ)), ∀ f, |f| ≤ W → Φ f = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨W, 2 * W, hW, by linarith⟩
  have hs : HasCompactSupport fun x => (b x : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ ∞ fun x => (b x : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hs.toSchwartzMap hc, fun f hf => ?_⟩
  exact congrArg Complex.ofReal (b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; exact hf))

private theorem exists_norm_le (φ : 𝓢(ℝ, ℂ)) : ∃ C, ∀ t, ‖φ t‖ ≤ C * (1 / (1 + t ^ 2)) := by
  obtain ⟨C₀, _, h₀⟩ := φ.decay 0 0
  obtain ⟨C₂, _, h₂⟩ := φ.decay 2 0
  refine ⟨C₀ + C₂, fun t => ?_⟩
  have h₀ := h₀ t
  have h₂ := h₂ t
  rw [norm_iteratedFDeriv_zero] at h₀ h₂
  rw [pow_zero, one_mul] at h₀
  rw [Real.norm_eq_abs, sq_abs] at h₂
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The samples of a band-limited signal are summable** if the signal is integrable, for every
nonzero sampling period and every band. -/
theorem summable_sample_of_bandLimited {W : ℝ} (hT : T ≠ 0) (hc : Continuous g)
    (hg : Integrable g) (band : ∀ f, W < |f| → 𝓕 g f = 0) : Summable (sample T g) := by
  wlog pos : 0 < T generalizing T
  · refine (Equiv.neg ℤ).summable_iff.mp ((this (neg_ne_zero.mpr hT)
      (neg_pos.mpr ((not_lt.mp pos).lt_of_ne hT))).congr fun n => ?_)
    simp [sample]
  obtain ⟨Φ, hΦ⟩ := exists_cutoff (lt_max_of_lt_right one_pos : 0 < max W 1)
  obtain ⟨C, hC⟩ := exists_norm_le (𝓕⁻ Φ)
  obtain ⟨B, hB⟩ := exists_sum_le pos
  have int := integrable_fourier hg band
  have cut (f : ℝ) : 𝓕 g f * Φ f = 𝓕 g f := by
    rcases le_or_gt |f| (max W 1) with h | h
    · rw [hΦ f h, mul_one]
    · rw [band f ((le_max_left _ _).trans_lt h), zero_mul]
  have rep (t : ℝ) : g t = ∫ s, g s * 𝓕⁻ (Φ : ℝ → ℂ) (t - s) := by
    have := convolution_fourierInv hg Φ.integrable t
    simp only [cut, hc.fourierInv_fourier_eq hg int] at this
    rw [← this, convolution_def]
    rfl
  have hC₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have bound (t s : ℝ) : ‖𝓕⁻ (Φ : ℝ → ℂ) (t - s)‖ ≤ C * (1 / (1 + (t - s) ^ 2)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact hC _
  have dom (t : ℝ) : Integrable fun s => ‖g s‖ * (C * (1 / (1 + (t - s) ^ 2))) := by
    refine hg.norm.mul_bdd (c := C) (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun s => ?_)
    · exact continuous_const.mul (continuous_const.div (by fun_prop) fun s => by positivity)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right hC₀ ((div_le_one (by positivity)).mpr ?_)
      linarith [sq_nonneg (t - s)]
  refine .of_norm (summable_of_sum_le (c := (∫ s, ‖g s‖) * (C * B)) (fun _ => norm_nonneg _)
    fun S => ?_)
  calc ∑ n ∈ S, ‖sample T g n‖
      ≤ ∑ n ∈ S, ∫ s, ‖g s‖ * (C * (1 / (1 + (n * T - s) ^ 2))) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [sample, rep]
        refine norm_integral_le_of_norm_le (dom _) (ae_of_all _ fun s => ?_)
        rw [norm_mul]
        gcongr
        exact bound _ s
    _ = ∫ s, ‖g s‖ * (C * ∑ n ∈ S, 1 / (1 + (n * T - s) ^ 2)) := by
        rw [← integral_finsetSum S fun n _ => dom _]
        simp only [Finset.mul_sum]
    _ ≤ ∫ s, ‖g s‖ * (C * B) := by
        refine integral_mono ?_ (hg.norm.mul_const _) fun s => ?_
        · simp only [Finset.mul_sum]
          exact integrable_finsetSum S fun n _ => dom _
        · beta_reduce
          gcongr
          exact hB s S
    _ = (∫ s, ‖g s‖) * (C * B) := integral_mul_const _ _

/-- **Impulse invariance.** Sampling the impulse response of a band-limited analogue filter `g`
gives a digital filter with the same frequency response below half the sampling rate. -/
theorem dtft_sample_of_bandLimited (hc : Continuous g) (hg : Integrable g)
    (band : ∀ f, 1 / (2 * T) < |f| → 𝓕 g f = 0) {f : ℝ} (hf : |f| < 1 / (2 * T)) :
    dtft (fun n => T * sample T g n) (T * f) = 𝓕 g f := by
  have hT : 0 < T := by
    have := one_div_pos.mp ((abs_nonneg f).trans_lt hf)
    linarith
  set a := -(1 / (2 * T)) with ha
  have hP : Fact (0 < T⁻¹) := ⟨inv_pos.mpr hT⟩
  have top : a + T⁻¹ = 1 / (2 * T) := by rw [ha]; field_simp; norm_num
  have pos : 0 < 1 / (2 * T) := by positivity
  have cont := continuous_fourier hg
  have int := integrable_fourier hg band
  replace band (f : ℝ) (hf : 1 / (2 * T) ≤ |f|) := eq_zero_of_le_abs cont band hf
  have edge : 𝓕 g a = 𝓕 g (a + T⁻¹) := by
    rw [band a (by rw [ha, abs_neg, abs_of_pos pos]), top, band _ (abs_of_pos pos).ge]
  have hs := summable_sample_of_bandLimited hT.ne' hc hg fun f hf => band f hf.le
  have char_eq (n : ℤ) (x : ℝ) :
      AddCircle.fourier n (x : AddCircle T⁻¹) = (𝐞 (n * T * x) : ℂ) := by
    rw [AddCircle.fourier_coe_apply, Real.fourierChar_apply]
    congr 1
    push_cast
    field_simp
  let F : C(AddCircle T⁻¹, ℂ) :=
    ⟨AddCircle.liftIco T⁻¹ a (𝓕 g), AddCircle.liftIco_continuous edge cont.continuousOn⟩
  have coeff (n : ℤ) : AddCircle.fourierCoeff F n = T * sample T g (-n) := by
    refine (AddCircle.fourierCoeff_liftIco_eq (T := T⁻¹) (a := a) (𝓕 g) n).trans ?_
    have inv := congrFun (hc.fourierInv_fourier_eq hg int) ((-n : ℤ) * T)
    rw [AddCircle.fourierCoeffOn_eq_integral, sample, ← inv, fourierInv_apply,
      intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hT]), add_sub_cancel_left,
      one_div, inv_inv, Complex.real_smul]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    · rw [top, ha, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rw [band x (le_abs.mpr (hx.elim (fun h => .inr (by linarith)) fun h => .inl h.le)), smul_zero]
    · beta_reduce
      rw [smul_eq_mul, char_eq]
      congr 3
      push_cast
      ring
  have sum := hasSum_apply (AddCircle.hasSum_fourier_series_of_summable (f := F) (by
    rw [funext coeff]
    exact ((Equiv.neg ℤ).summable_iff.mpr hs).mul_left _)) (f : AddCircle T⁻¹)
  have value : F f = 𝓕 g f := AddCircle.liftIco_coe_apply (p := T⁻¹) (a := a) (f := 𝓕 g)
    ⟨(abs_lt.mp hf).1.le, by rw [top]; exact (abs_lt.mp hf).2⟩
  rw [← value, ← sum.tsum_eq, dtft, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  change _ = AddCircle.fourierCoeff F n * AddCircle.fourier n (f : AddCircle T⁻¹)
  rw [coeff, char_eq, Equiv.neg_apply]
  congr 3
  push_cast
  ring

/-- **The error of digital tuning.** On the left are two ways to select a channel of the signal with
spectrum `X`: sample with period `T`, lower every frequency by `f₀`, apply the digital filter `h`
and keep every `M`th sample; or lower every frequency, apply the analogue filter `g` and sample with
period `M T`. They differ by at most the integral of the difference between the frequency responses,
weighted by the shifted spectrum. The statement lowers the frequencies before sampling, which gives
the same samples as lowering them afterwards. -/
theorem norm_decimate_convolution_sample_sub_le (hh : Summable h) (hg : Integrable g)
    (hX : Integrable X) (T f₀ : ℝ) (M : ℕ) (n : ℤ) :
    ‖decimate M (h ⋆ᵣ₊ sample T (shiftDown f₀ (𝓕⁻ X))) n -
        sample (M * T) (g ⋆[mul ℂ ℂ] shiftDown f₀ (𝓕⁻ X)) n‖ ≤
      ∫ f, ‖dtft h (T * f) - 𝓕 g f‖ * ‖X (f + f₀)‖ := by
  have hX' : Integrable fun f => X (f + f₀) := hX.comp_add_right f₀
  have int₁ : Integrable fun f => dtft h (T * f) * X (f + f₀) := by
    refine hX'.bdd_mul (c := ∑' n, ‖h n‖) ?_ (ae_of_all _ fun f => ?_)
    · exact ((continuous_dtft hh).comp (continuous_const_mul T)).aestronglyMeasurable
    · exact norm_dtft_le hh _
  have int₂ : Integrable fun f => 𝓕 g f * X (f + f₀) := by
    refine hX'.bdd_mul (c := ∫ t, ‖g t‖) ?_ (ae_of_all _ fun f => ?_)
    · exact (continuous_fourier hg).aestronglyMeasurable
    · exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [decimate, shiftDown_fourierInv, convolution_sample_fourierInv hh hX', sample,
    convolution_fourierInv hg hX', show ((M * n : ℤ) : ℝ) * T = n * (M * T) by push_cast; ring,
    fourierInv_apply, fourierInv_apply,
    ← integral_sub (integrable_char_mul int₁ _) (integrable_char_mul int₂ _)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  beta_reduce
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul]

/-- **Digital tuning is analogue tuning.** If the frequency responses of the digital filter `h` and
the analogue filter `g` agree at almost every frequency that the shifted signal contains, then
selecting a channel from the fast samples gives exactly the samples of the analogue receiver.
Aliasing does no harm as long as both filters remove the aliased frequencies. -/
theorem decimate_convolution_sample_eq (hh : Summable h) (hg : Integrable g) (hX : Integrable X)
    (hf : ∀ᵐ f, X (f + f₀) ≠ 0 → dtft h (T * f) = 𝓕 g f) (M : ℕ) :
    decimate M (h ⋆ᵣ₊ sample T (shiftDown f₀ (𝓕⁻ X))) =
      sample (M * T) (g ⋆[mul ℂ ℂ] shiftDown f₀ (𝓕⁻ X)) := by
  funext n
  refine sub_eq_zero.mp (norm_le_zero_iff.mp
    ((norm_decimate_convolution_sample_sub_le hh hg hX T f₀ M n).trans_eq ?_))
  refine integral_eq_zero_of_ae (hf.mono fun f hf => ?_)
  rcases eq_or_ne (X (f + f₀)) 0 with h0 | h0
  · simp [h0]
  · simp [hf h0]

end Cslib.DiscreteTime
