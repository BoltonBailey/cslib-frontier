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
import CslibFrontier.Foundations.Analysis.Fourier.CoefficientUniqueness
import CslibFrontier.Foundations.Analysis.Fourier.InverseIntegral
import CslibFrontier.Foundations.Analysis.Fourier.PeriodicSum
import CslibFrontier.Foundations.Analysis.Fourier.SamplingTheorem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor

/-!
# The error of sampling too slowly

The sampling theorem rebuilds a signal from its samples when the signal has no frequencies above
half the sampling rate. This file finds what the same series gives when the signal does have such
frequencies. Each frequency is replaced by its alias, the frequency within half the sampling rate
that has the same samples. The error at every time is therefore at most twice the integral of the
absolute spectrum above half the sampling rate, and the factor `2` cannot be reduced.

The signal is the inverse Fourier transform `𝓕⁻ X` of an integrable spectrum `X`, and `T` is the
sampling period. The samples are assumed to be square summable, which holds for every signal of
finite energy with a bounded band, however wide (`summable_norm_sample_sq`); the spectrum of such a
signal is integrable (`integrable_of_band`).

## Main definitions

* `Cslib.SamplingTheorem.aliasFreq`: the alias of a frequency.
* `Cslib.SamplingTheorem.folded`: the sum of the shifted copies of a spectrum, cut to one band.

## Main results

* `Cslib.SamplingTheorem.hasSum_sample_mul_sinc_aliasFreq`: the series replaces every frequency by
  its alias.
* `Cslib.SamplingTheorem.hasSum_sample_mul_sinc_tsum`: the series is the signal whose spectrum is
  the sum of the copies of `X` shifted by the multiples of `1 / T`, cut to one band.
* `Cslib.SamplingTheorem.norm_sub_tsum_sample_mul_sinc_le`: the bound on the error.
* `Cslib.SamplingTheorem.summable_norm_sample_sq`: a signal of finite energy with a bounded band has
  square-summable samples.
* `Cslib.SamplingTheorem.exists_norm_sub_tsum_sample_mul_sinc_eq`: the factor `2` is attained.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Exercise 8.13 (pp. 164-165), for signals of finite energy with a bounded band: the series as the
  signal with the folded spectrum in part (ii), its value band by band in the first identity of
  part (iii), and the bound on the error in part (iv).

In part (iii) each band is moved by a multiple of `1 / T` to the band around zero. Here `aliasFreq`
makes the sum over the bands one integral. The book writes `sinc ξ` for `sin (π ξ) / (π ξ)`, which
is `Real.sinc (π ξ)`, and numbers the samples in the opposite order. The sums here do not depend on
the order of the terms. The weaker hypothesis and the example that attains the bound are not in the
book.
-/

public section

open MeasureTheory Set
open scoped FourierTransform ComplexConjugate Real

namespace Cslib.SamplingTheorem

open ForMathlib.Analysis.Fourier

variable {X : ℝ → ℂ} {T W : ℝ}

/-- The alias of the frequency `f` at the sampling period `T`: the difference between `f` and the
nearest multiple of `1 / T`. It is at least `-1 / (2 T)` and less than `1 / (2 T)`, so a frequency
halfway between two multiples goes to `-1 / (2 T)`. For `T > 0` this is Mathlib's `toIcoMod` for the
period `1 / T` from `-1 / (2 T)`, without the proof argument; `Cslib.distMul` is the version without
a sign. A tone at `f` and a tone at its alias have the same samples. -/
@[expose] noncomputable def aliasFreq (T f : ℝ) : ℝ := f - round (f * T) / T

/-- Frequencies that differ by a multiple of `1 / T` have the same alias. -/
private theorem aliasFreq_add (T f : ℝ) (m : ℤ) : aliasFreq T (f + m * T⁻¹) = aliasFreq T f := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [aliasFreq]
  have : (f + m * T⁻¹) * T = f * T + m := by field_simp
  rw [aliasFreq, aliasFreq, this, round_add_intCast]
  push_cast
  field_simp
  ring

/-- A frequency within half the sampling rate is its own alias. -/
private theorem aliasFreq_eq_self {f : ℝ} (h₁ : -(1 / (2 * T)) ≤ f) (h₂ : f < 1 / (2 * T)) :
    aliasFreq T f = f := by
  have hT : 0 < T := by
    have : 0 < 1 / (2 * T) := by linarith
    simpa using this
  have : round (f * T) = 0 := by
    rw [round_eq_zero_iff]
    constructor
    · calc -(1 / 2 : ℝ) = -(1 / (2 * T)) * T := by field_simp
        _ ≤ f * T := by gcongr
    · calc f * T < 1 / (2 * T) * T := by gcongr
        _ = 1 / 2 := by field_simp
  rw [aliasFreq, this, Int.cast_zero, zero_div, sub_zero]

private theorem measurable_aliasFreq (T : ℝ) : Measurable (aliasFreq T) := by
  have : Measurable (round : ℝ → ℤ) := by
    simp only [funext (round_eq (α := ℝ))]
    exact (measurable_id.add_const _).floor
  unfold aliasFreq
  fun_prop

/-- A frequency and its alias have the same samples. -/
private theorem fourierChar_aliasFreq (T f : ℝ) (n : ℤ) :
    𝐞 (aliasFreq T f * (n * T)) = 𝐞 (f * (n * T)) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have : aliasFreq T f * (n * T) = f * (n * T) + (-(round (f * T) * n) : ℤ) := by
    rw [aliasFreq]
    push_cast
    field_simp
    ring
  rw [this, AddChar.map_add_eq_mul, Real.fourierChar_apply' (Int.cast _), Circle.exp_two_pi_mul_int,
    mul_one]

/-- The copies of the spectrum shifted by the multiples of `1 / T`, added up over the band from
`-1 / (2 T)`, excluded, to `1 / (2 T)`, included. It is `0` outside the band and
where the sum does not converge absolutely. For `T ≤ 0` the band is empty, so it is `0`. -/
noncomputable def folded (T : ℝ) (X : ℝ → ℂ) : ℝ → ℂ :=
  (Ioc (-(1 / (2 * T))) (-(1 / (2 * T)) + T⁻¹)).indicator fun f => ∑' m : ℤ, X (f + m * T⁻¹)

/-- The folded spectrum vanishes above half the sampling rate. -/
theorem folded_band {f : ℝ} (hf : 1 / (2 * T) < |f|) : folded T X f = 0 := by
  refine indicator_of_notMem (fun h => hf.not_ge ?_) _
  rw [show -(1 / (2 * T)) + T⁻¹ = 1 / (2 * T) by ring] at h
  exact abs_le.mpr ⟨h.1.le, h.2⟩

/-- Folding does not change the spectrum at a frequency of the band that the other copies do not
reach. -/
theorem folded_eq_self {f : ℝ} (hf : f ∈ Ioc (-(1 / (2 * T))) (1 / (2 * T)))
    (h : ∀ m : ℤ, m ≠ 0 → X (f + m * T⁻¹) = 0) : folded T X f = X f := by
  rw [folded, show -(1 / (2 * T)) + T⁻¹ = 1 / (2 * T) by ring, indicator_of_mem hf,
    tsum_eq_single 0 h, Int.cast_zero, zero_mul, add_zero]

private theorem fourierInv_folded (hT : 0 < T) (hX : Integrable X) (t : ℝ) :
    𝓕⁻ (folded T X) t = ∫ f, 𝐞 (aliasFreq T f * t) * X f := by
  rw [← ForMathlib.PeriodicSum.setIntegral_tsum (inv_pos.mpr hT) (integrable_fourierChar_mul hX
    ((measurable_aliasFreq T).mul_const t)) (-(1 / (2 * T))), fourierInv_apply,
    ← integral_indicator measurableSet_Ioc]
  have : ∀ᵐ f : ℝ, f ≠ 1 / (2 * T) := by simp [ae_iff]
  refine integral_congr_ae (this.mono fun f hf => ?_)
  beta_reduce
  by_cases h : f ∈ Ioc (-(1 / (2 * T))) (-(1 / (2 * T)) + T⁻¹)
  · rw [folded, indicator_of_mem h, indicator_of_mem h, ← tsum_mul_left]
    rw [show -(1 / (2 * T)) + T⁻¹ = 1 / (2 * T) by ring] at h
    simp only [aliasFreq_add T, aliasFreq_eq_self h.1.le (h.2.lt_of_ne hf)]
  · rw [folded, indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- Folding the spectrum does not change the samples. -/
theorem fourierInv_folded_sample (hT : 0 < T) (hX : Integrable X) (n : ℤ) :
    𝓕⁻ (folded T X) (n * T) = 𝓕⁻ X (n * T) := by
  rw [fourierInv_folded hT hX, fourierInv_apply]
  simp only [fourierChar_aliasFreq T]

/-- The folded spectrum is square integrable when the samples are square summable. -/
theorem memLp_folded (hX : Integrable X)
    (hs : Summable fun n : ℤ => ‖𝓕⁻ X (n * T)‖ ^ 2) : MemLp (folded T X) 2 := by
  rcases le_or_gt T 0 with hT | hT
  · have : folded T X = 0 := by
      rw [folded, Ioc_eq_empty (by simpa using hT), indicator_empty]
      rfl
    rw [this]
    exact MemLp.zero
  have hP : Fact (0 < T⁻¹) := ⟨inv_pos.mpr hT⟩
  have per := ForMathlib.PeriodicSum.periodic_tsum X T⁻¹
  have int : Integrable per.lift AddCircle.haarAddCircle := by
    have := (memLp_one_iff_integrable.mpr (ForMathlib.PeriodicSum.integrableOn_tsum hP.out hX
      (-(1 / (2 * T))))).memLp_liftIoc.haarAddCircle
    rwa [memLp_one_iff_integrable, AddCircle.liftIoc_eq_periodicLift per] at this
  have sq := ForMathlib.AddCircle.memLp_two_of_summable_sq_fourierCoeff int (by
    refine ((Equiv.neg ℤ).summable_iff.mpr hs).mul_left (T ^ 2) |>.congr fun n => ?_
    have arg : (n / T⁻¹ : ℝ) = -((-n : ℤ) * T) := by
      rw [div_inv_eq_mul, Int.cast_neg, neg_mul, neg_neg]
    rw [ForMathlib.PeriodicSum.fourierCoeff_lift hX, arg, ← Real.fourierInv_eq_fourier_neg]
    simp [mul_pow])
  refine (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr ?_
  exact sq.of_haarAddCircle.comp_measurePreserving (AddCircle.measurePreserving_mk T⁻¹ _)

/-- **Aliasing.** The sampling series replaces every frequency of the signal by its alias. -/
theorem hasSum_sample_mul_sinc_aliasFreq (hT : 0 < T) (hX : Integrable X)
    (hs : Summable fun n : ℤ => ‖𝓕⁻ X (n * T)‖ ^ 2) (t : ℝ) :
    HasSum (fun n : ℤ => 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n)))
      (∫ f, 𝐞 (aliasFreq T f * t) * X f) := by
  have h := hasSum_sample_mul_sinc hT (memLp_folded hX hs)
    (ae_of_all _ fun f => folded_band) t
  simpa only [fourierInv_folded_sample hT hX, fourierInv_folded hT hX t] using h

/-- **The folded spectrum.** The sampling series is the signal whose spectrum is the sum of the
copies of `X` shifted by the multiples of `1 / T`, cut to the band up to `1 / (2 T)`. -/
theorem hasSum_sample_mul_sinc_tsum (hT : 0 < T) (hX : Integrable X)
    (hs : Summable fun n : ℤ => ‖𝓕⁻ X (n * T)‖ ^ 2) (t : ℝ) :
    HasSum (fun n : ℤ => 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n)))
      (∫ f in Ioc (-(1 / (2 * T))) (1 / (2 * T)), 𝐞 (f * t) * ∑' m : ℤ, X (f + m / T)) := by
  have h := hasSum_sample_mul_sinc_aliasFreq hT hX hs t
  rw [← fourierInv_folded hT hX, fourierInv_apply] at h
  rw [← integral_indicator measurableSet_Ioc]
  convert h using 3 with f
  rw [folded, show -(1 / (2 * T)) + T⁻¹ = 1 / (2 * T) by ring]
  simp only [div_eq_mul_inv _ T]
  by_cases hf : f ∈ Ioc (-(1 / (2 * T))) (1 / (2 * T))
  · rw [indicator_of_mem hf, indicator_of_mem hf]
  · rw [indicator_of_notMem hf, indicator_of_notMem hf, mul_zero]

/-- **The aliasing error.** At every time, the sampling series differs from the signal by at most
twice the integral of the absolute spectrum above half the sampling rate. -/
theorem norm_sub_tsum_sample_mul_sinc_le (hT : 0 < T) (hX : Integrable X)
    (hs : Summable fun n : ℤ => ‖𝓕⁻ X (n * T)‖ ^ 2) (t : ℝ) :
    ‖𝓕⁻ X t - ∑' n : ℤ, 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n))‖ ≤
      2 * ∫ f in {f | 1 / (2 * T) < |f|}, ‖X f‖ := by
  have hm : MeasurableSet {f : ℝ | 1 / (2 * T) < |f|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have := measurable_aliasFreq T
  rw [(hasSum_sample_mul_sinc_aliasFreq hT hX hs t).tsum_eq, fourierInv_apply,
    ← integral_sub (integrable_fourierChar_mul hX (by fun_prop))
      (integrable_fourierChar_mul hX (by fun_prop)),
    ← integral_const_mul, ← integral_indicator hm]
  have ne : ∀ᵐ f : ℝ, f ≠ 1 / (2 * T) := by simp [ae_iff]
  refine norm_integral_le_of_norm_le ((hX.norm.const_mul 2).indicator hm) (ne.mono fun f hf => ?_)
  rw [← sub_mul, norm_mul]
  by_cases h : 1 / (2 * T) < |f|
  · rw [indicator_of_mem (by exact h)]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, Circle.norm_coe, one_add_one_eq_two]
  · have := abs_le.mp (not_lt.mp h)
    rw [aliasFreq_eq_self this.1 (this.2.lt_of_ne hf), sub_self, norm_zero, zero_mul]
    exact indicator_nonneg (fun _ _ => by positivity) _

/-- A square-integrable spectrum in a band of any width gives square-summable samples. -/
theorem summable_norm_sample_sq (hT : 0 < T) (hX : MemLp X 2) (band : ∀ᵐ f, W < |f| → X f = 0) :
    Summable fun n : ℤ => ‖𝓕⁻ X (n * T)‖ ^ 2 := by
  -- The samples are among those at a period short enough for the sampling theorem.
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * T * W)
  have hk₀ : (0 : ℝ) < k + 1 := by positivity
  have fine := (hasSum_norm_sample_sq (T := T / (k + 1)) (by positivity) hX
    (band.mono fun f h hf => h (lt_of_le_of_lt ?_ hf))).summable
  · rw [summable_mul_left_iff (by positivity)] at fine
    have inj : Function.Injective fun n : ℤ => n * (k + 1 : ℤ) :=
      mul_left_injective₀ (by positivity)
    refine (fine.comp_injective inj).congr fun n => ?_
    simp only [Function.comp_apply]
    congr 3
    push_cast
    field_simp
  · rw [show 1 / (2 * (T / (k + 1))) = (k + 1) / (2 * T) by field_simp, le_div_iff₀ (by positivity)]
    linarith

/-- Halfway between two samples, a tone in the second band and its alias have opposite signs. -/
private theorem opposite (hT : 0 < T) {f : ℝ} (h₁ : 1 / (2 * T) < f) (h₂ : f < 3 / (2 * T)) :
    (𝐞 (f * (T / 2)) * 𝐞 (-(f * (T / 2))) - 𝐞 (aliasFreq T f * (T / 2)) * 𝐞 (-(f * (T / 2))) : ℂ) =
      2 := by
  have shift : aliasFreq T f = f - T⁻¹ := by
    have := aliasFreq_add T (f - T⁻¹) 1
    rw [Int.cast_one, one_mul, sub_add_cancel] at this
    rw [this]
    have e₁ : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by
      field_simp
      norm_num
    have e₂ : 3 / (2 * T) = 1 / (2 * T) + T⁻¹ := by
      field_simp
      norm_num
    exact aliasFreq_eq_self (by linarith) (by linarith)
  have half : (f - T⁻¹) * (T / 2) + -(f * (T / 2)) = -(1 / 2) := by
    field_simp
    ring
  rw [shift, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, half, add_neg_cancel, AddChar.map_zero_eq_one, Real.fourierChar_apply]
  have : (2 * π * (-(1 / 2)) : ℝ) * Complex.I = -(π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, Circle.coe_one]
  norm_num

/-- **The factor `2` is the best possible.** For every sampling period, some signal with no
frequencies above three times the band edge `1 / (2 T)` attains the bound at some time. -/
theorem exists_norm_sub_tsum_sample_mul_sinc_eq (hT : 0 < T) :
    ∃ X : ℝ → ℂ, MemLp X 2 ∧ (∀ f, 3 / (2 * T) < |f| → X f = 0) ∧
      0 < ∫ f in {f | 1 / (2 * T) < |f|}, ‖X f‖ ∧ ∃ t,
        ‖𝓕⁻ X t - ∑' n : ℤ, 𝓕⁻ X (n * T) * Real.sinc (π * (t / T - n))‖ =
          2 * ∫ f in {f | 1 / (2 * T) < |f|}, ‖X f‖ := by
  set s := Ioc (1 / (2 * T)) (3 / (2 * T)) with hs
  have w : 0 < 1 / (2 * T) := by positivity
  have vol : volume.real s = T⁻¹ := by
    have ends : 3 / (2 * T) = 1 / (2 * T) + T⁻¹ := by
      field_simp
      norm_num
    rw [hs, ends, Real.volume_real_Ioc_of_le (by linarith [inv_pos.mpr hT]), add_sub_cancel_left]
  set X : ℝ → ℂ := s.indicator fun f => (𝐞 (-(f * (T / 2))) : ℂ) with hXdef
  have meas : Measurable fun f : ℝ => (𝐞 (-(f * (T / 2))) : ℂ) :=
    (continuous_subtypeVal.comp Real.continuous_fourierChar).measurable.comp (by fun_prop)
  have hX : MemLp X 2 := by
    refine (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr ?_
    have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact .of_bound meas.aestronglyMeasurable 1 (ae_of_all _ fun f => (Circle.norm_coe _).le)
  have band (f : ℝ) (hf : 3 / (2 * T) < |f|) : X f = 0 := by
    refine indicator_of_notMem (fun h => hf.not_ge ?_) _
    rw [abs_of_pos (w.trans h.1)]
    exact h.2
  have norm : ∫ f in {f | 1 / (2 * T) < |f|}, ‖X f‖ = T⁻¹ := by
    have sub : s ⊆ {f | 1 / (2 * T) < |f|} := fun f hf => hf.1.trans_le (le_abs_self f)
    have : (fun f => ‖X f‖) = s.indicator 1 := by
      ext f
      by_cases hf : f ∈ s <;> simp [hXdef, hf]
    rw [this, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr sub]
    simp [vol]
  have hX₁ : Integrable X := integrable_of_band hX (ae_of_all _ band)
  refine ⟨X, hX, band, by rw [norm]; positivity, T / 2, ?_⟩
  have := measurable_aliasFreq T
  rw [norm, (hasSum_sample_mul_sinc_aliasFreq hT hX₁
    (summable_norm_sample_sq hT hX (ae_of_all _ band)) _).tsum_eq, fourierInv_apply,
    ← integral_sub (integrable_fourierChar_mul hX₁ (by fun_prop))
      (integrable_fourierChar_mul hX₁ (by fun_prop))]
  have value : ∀ᵐ f : ℝ, 𝐞 (f * (T / 2)) * X f - 𝐞 (aliasFreq T f * (T / 2)) * X f =
      s.indicator (fun _ => (2 : ℂ)) f := by
    have ne : ∀ᵐ f : ℝ, f ≠ 3 / (2 * T) := by simp [ae_iff]
    refine ne.mono fun f hf => ?_
    by_cases h : f ∈ s
    · rw [hXdef, indicator_of_mem h, indicator_of_mem h]
      exact opposite hT h.1 (h.2.lt_of_ne hf)
    · rw [hXdef, indicator_of_notMem h, indicator_of_notMem h, mul_zero, mul_zero, sub_zero]
  rw [integral_congr_ae value, integral_indicator measurableSet_Ioc, setIntegral_const, vol]
  simp [abs_of_pos hT, mul_comm]

end Cslib.SamplingTheorem
