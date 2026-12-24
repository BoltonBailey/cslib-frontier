/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CslibFrontier.Foundations.Analysis.Fourier.DigitalTuner
import CslibFrontier.Foundations.Analysis.Fourier.InverseIntegral
import CslibFrontier.Foundations.Analysis.Fourier.MatchedFilter
import CslibFrontier.Foundations.Analysis.Fourier.SamplingTheorem
import CslibFrontier.Foundations.Analysis.Fourier.Undersampling

/-!
# Convolution from samples

The inner product of two signals can be computed from their samples, and so can their convolution at
the sampling times. At another time `t` the convolution is a sum over the samples `x (n T)` of one
signal and the values `y (t - n T)` of the other. The usual condition is that the sampling rate is
at least twice the bandwidth of each signal. This file proves both formulas under a weaker
condition, that the two bandwidths add up to at most the sampling rate. One of the signals may then
be sampled too slowly to be rebuilt from its samples, if the other one is narrow enough. For any two
positive bandwidths with a larger sum, both formulas can fail.

The signals are the inverse Fourier transforms `𝓕⁻ X` and `𝓕⁻ Y` of square-integrable spectra that
vanish at almost every frequency above `W` and `W'`, and `T` is the sampling period. The statements
also hold for `T ≤ 0`, where the condition makes one of the signals zero. In the proof, the wider
spectrum is replaced by the sum of its copies shifted by the multiples of `1 / T`, cut to one band.
This keeps the samples, and it changes nothing where the narrower spectrum is nonzero.

## Main results

* `Cslib.SamplingTheorem.hasSum_sample_mul_conj_of_add_le`: the inner product of two signals is `T`
  times the inner product of their samples.
* `Cslib.SamplingTheorem.hasSum_sample_mul_sample_sub`: the convolution of two signals at any time.
* `Cslib.SamplingTheorem.exists_not_hasSum_sample_mul_conj`: both formulas can fail for any two
  positive bandwidths with a larger sum.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Theorem 8.5.1 (p. 156): the convolution at the sampling times, for two signals of finite energy
  with the same bandwidth `W` and `T = 1 / (2 W)`; Theorem 8.4.3 (iii) and Note 8.4.4 (p. 155): the
  inner product, for the same signals and `T ≤ 1 / (2 W)`.

The book defines bandlimited signals of finite energy by filtering (Definition 6.4.1, p. 81). By
Proposition 6.4.5 (p. 84) this is the same class of signals, which is not proved here. The book
writes series from `-∞` to `∞`; the sums here do not depend on the order of the terms.

The condition on the sum of the bandwidths, the convolution at times between the samples and the
example are not in these theorems. Two parts of the book are close to them. Exercise 8.4 (i)
(p. 162) asks for a nonzero signal with bandwidth `W` whose samples are all zero, for
`T > 1 / (2 W)`; for such a signal the formula for the inner product with itself fails.
Exercise 8.11 (ii) (p. 164), applied to a product of two signals (Proposition 6.6.2, p. 92), gives
the inner product for `T ≤ 1 / (2 (W + W'))`, which is half of the largest period allowed here.

`Cslib.DiscreteTime.dtft_sample_of_bandLimited` treats filters with an integrable impulse response;
here it is square integrable.
-/

public section

open MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform ComplexConjugate Real Convolution

namespace Cslib.SamplingTheorem

open ForMathlib.Analysis.Fourier Nyquist

variable {X Y : ℝ → ℂ} {T W W' : ℝ}

/-- Where the narrower spectrum is nonzero, folding does not change the wider one. -/
private theorem mul_conj_folded (hT : 0 < T) (bandX : ∀ᵐ f, W < |f| → X f = 0)
    (bandY : ∀ᵐ f, W' < |f| → Y f = 0) (hW : W + W' ≤ 1 / T) (le : W ≤ W') :
    ∀ᵐ f, X f * conj (folded T Y f) = X f * conj (Y f) := by
  have shifts : ∀ᵐ f : ℝ, ∀ m : ℤ, W' < |f + m * T⁻¹| → Y (f + m * T⁻¹) = 0 :=
    ae_all_iff.mpr fun m => (measurePreserving_add_right volume (m * T⁻¹)).quasiMeasurePreserving.ae
      bandY
  have ne : ∀ᵐ f : ℝ, f ≠ W ∧ f ≠ -W := by
    rw [Filter.eventually_and]
    constructor <;> simp [ae_iff]
  filter_upwards [bandX, shifts, ne] with f hX hY hne
  rcases lt_or_ge W |f| with h | h
  · rw [hX h, zero_mul, zero_mul]
  have lt : |f| < W := h.lt_of_ne fun h => by
    rcases abs_eq_abs.mp (h.trans (abs_of_nonneg ((abs_nonneg f).trans h.le)).symm) with h | h
    · exact hne.1 h
    · exact hne.2 h
  rw [one_div] at hW
  have half : W ≤ 1 / (2 * T) := by
    have : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
    linarith
  rw [folded_eq_self ⟨(abs_lt.mp (lt.trans_le half)).1, (abs_lt.mp (lt.trans_le half)).2.le⟩]
  intro m hm
  refine hY m ?_
  have one : T⁻¹ ≤ |m * T⁻¹| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
    exact le_mul_of_one_le_left (inv_pos.mpr hT).le (by exact_mod_cast Int.one_le_abs hm)
  have := abs_sub_abs_le_abs_sub (m * T⁻¹) (-f)
  rw [abs_neg, sub_neg_eq_add, add_comm (m * T⁻¹)] at this
  linarith

/-- A signal without a band of positive width is zero. -/
private theorem fourierInv_eq_zero (hW : W ≤ 0) (band : ∀ᵐ f, W < |f| → X f = 0) : 𝓕⁻ X = 0 := by
  have ne : ∀ᵐ f : ℝ, f ≠ 0 := by simp [ae_iff]
  ext t
  rw [fourierInv_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [band, ne] with f h hf
  rw [h (hW.trans_lt (abs_pos.mpr hf)), mul_zero, Pi.zero_apply]

/-- **Inner products from samples.** The inner product of two signals is `T` times the inner product
of their samples when their bandwidths add up to at most the sampling rate. With both bandwidths
equal to `1 / (2 T)` this is `hasSum_sample_mul_conj`. -/
theorem hasSum_sample_mul_conj_of_add_le (hX : MemLp X 2) (hY : MemLp Y 2)
    (bandX : ∀ᵐ f, W < |f| → X f = 0) (bandY : ∀ᵐ f, W' < |f| → Y f = 0) (hW : W + W' ≤ 1 / T) :
    HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ Y (n * T))))
      (∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t)) := by
  wlog le : W ≤ W' generalizing X Y W W'
  · have h := this hY hX bandY bandX (by linarith) (not_le.mp le).le
    have h := h.star
    rw [← starRingEnd_apply, ← integral_conj] at h
    simpa [mul_comm] using h
  rcases le_or_gt T 0 with hT | hT
  · have := one_div_nonpos.mpr hT
    simp [fourierInv_eq_zero (by linarith) bandX, hasSum_zero]
  have hX₁ := integrable_of_band hX bandX
  have hY₁ := integrable_of_band hY bandY
  have hf := memLp_folded hY₁ (summable_norm_sample_sq hT hY bandY)
  have half : W ≤ 1 / (2 * T) := by
    have : 1 / T = 1 / (2 * T) + 1 / (2 * T) := by ring
    linarith
  have h := hasSum_sample_mul_conj hT hX hf (bandX.mono fun f h hf => h (half.trans_lt hf))
    (ae_of_all _ fun f => folded_band)
  simp only [fourierInv_folded_sample hT hY₁] at h
  rw [integral_fourierInv_mul_conj hX₁ hX (integrable_of_band hf (ae_of_all _ fun f => folded_band))
    hf, integral_congr_ae (mul_conj_folded hT bandX bandY hW le),
    ← integral_fourierInv_mul_conj hX₁ hX hY₁ hY] at h
  exact h

/-- The matched filter of `Y` at time `t` is the spectrum of `s ↦ conj (y (t - s))`. -/
private theorem conj_fourierInv_matchedFilter (t s : ℝ) :
    conj (𝓕⁻ (matchedFilter Y t) s) = 𝓕⁻ Y (t - s) := by
  rw [fourierInv_apply, fourierInv_apply, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  simp only [matchedFilter, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_conj,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← mul_assoc, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul]
  congr 3
  ring

private theorem matchedFilter_band (t : ℝ) (bandY : ∀ᵐ f, W' < |f| → Y f = 0) :
    ∀ᵐ f, W' < |f| → matchedFilter Y t f = 0 :=
  bandY.mono fun f h hf => by rw [matchedFilter, h hf, map_zero, smul_zero]

/-- **Convolution from samples.** At every time, the convolution of two signals is `T` times the sum
of the products `x (n T) * y (t - n T)` when their bandwidths add up to at most the sampling rate.
When `t` is a multiple of `T`, the values of `y` are samples too, and the sum is the convolution of
the two sequences of samples. -/
theorem hasSum_sample_mul_sample_sub (hX : MemLp X 2) (hY : MemLp Y 2)
    (bandX : ∀ᵐ f, W < |f| → X f = 0) (bandY : ∀ᵐ f, W' < |f| → Y f = 0) (hW : W + W' ≤ 1 / T)
    (t : ℝ) :
    HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * 𝓕⁻ Y (t - n * T)))
      ((𝓕⁻ X ⋆[mul ℂ ℂ] 𝓕⁻ Y) t) := by
  have h := hasSum_sample_mul_conj_of_add_le hX (memLp_matchedFilter hY t) bandX
    (matchedFilter_band t bandY) hW
  simpa only [conj_fourierInv_matchedFilter, convolution_def, mul_apply'] using h

/-- Lowering every frequency by `1 / T` does not change the samples. -/
private theorem fourierInv_add_sample (hT : T ≠ 0) (X : ℝ → ℂ) (n : ℤ) :
    𝓕⁻ (fun f => X (f + T⁻¹)) (n * T) = 𝓕⁻ X (n * T) := by
  have phase : -(T⁻¹ * (n * T)) = (-n : ℤ) := by
    push_cast
    field_simp
  rw [← DiscreteTime.shiftDown_fourierInv, DiscreteTime.shiftDown, phase,
    Real.fourierChar_apply' (Int.cast _), Circle.exp_two_pi_mul_int, Circle.coe_one, one_mul]

/-- If a spectrum does not meet its copy lower by `1 / T`, the two signals are orthogonal, but the
inner product of their samples is the energy of the samples of one of them. -/
private theorem eq_zero_of_hasSum (hT : 0 < T) (hX₁ : Integrable X) (hX : MemLp X 2)
    (disj : ∀ f, X f * conj (X (f + T⁻¹)) = 0)
    (sum : HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ (fun f => X (f + T⁻¹)) (n * T))))
      (∫ t, 𝓕⁻ X t * conj (𝓕⁻ (fun f => X (f + T⁻¹)) t))) :
    ∫ f, X f = 0 := by
  have hX₁' : Integrable fun f => X (f + T⁻¹) :=
    (measurePreserving_add_right volume T⁻¹).integrable_comp_of_integrable hX₁
  rw [integral_fourierInv_mul_conj hX₁ hX hX₁'
    (hX.comp_measurePreserving (measurePreserving_add_right volume T⁻¹))] at sum
  simp only [disj, integral_zero, fourierInv_add_sample hT.ne' X, Complex.mul_conj'] at sum
  have sum : HasSum (fun n : ℤ => T * ‖𝓕⁻ X (n * T)‖ ^ 2) 0 :=
    Complex.hasSum_ofReal.mp (by simpa using sum)
  have all := (hasSum_zero_iff_of_nonneg fun n => by positivity).mp sum
  have at0 := congrFun all 0
  simpa [hT.ne', fourierInv_apply] using at0

/-- For `T ≤ 0` the samples cannot give the energy of a nonzero signal. -/
private theorem exists_not_hasSum_of_nonpos (hT : T ≤ 0) (hW : 0 < W) :
    ∃ X : ℝ → ℂ, MemLp X 2 ∧ (∀ f, W < |f| → X f = 0) ∧ (∀ f, conj (X f) = X f) ∧
      ¬ HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ X (n * T))))
        (∫ t, 𝓕⁻ X t * conj (𝓕⁻ X t)) := by
  have hX : MemLp ((Ioo 0 W).indicator fun _ => (1 : ℂ)) 2 :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet 1 (.inr measure_Ioo_lt_top.ne)
  have band (f : ℝ) (hf : W < |f|) : (Ioo 0 W).indicator (fun _ => (1 : ℂ)) f = 0 :=
    indicator_of_notMem (fun m => hf.not_ge (by rw [abs_of_pos m.1]; exact m.2.le)) _
  have hX₁ := integrable_of_band hX (ae_of_all _ band)
  refine ⟨_, hX, band, fun f => by by_cases m : f ∈ Ioo 0 W <;> simp [m],
    fun sum => ?_⟩
  have sq (f : ℝ) : (Ioo 0 W).indicator (fun _ => (1 : ℂ)) f *
      conj ((Ioo 0 W).indicator (fun _ => (1 : ℂ)) f) = (Ioo 0 W).indicator (fun _ => 1) f := by
    by_cases m : f ∈ Ioo 0 W <;> simp [m]
  rw [integral_fourierInv_mul_conj hX₁ hX hX₁ hX] at sum
  simp only [sq, Complex.mul_conj'] at sum
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le hW.le,
    sub_zero, Complex.real_smul, mul_one] at sum
  have sum : HasSum (fun n : ℤ => T * ‖𝓕⁻ ((Ioo 0 W).indicator fun _ => (1 : ℂ)) (n * T)‖ ^ 2) W :=
    Complex.hasSum_ofReal.mp (by simpa using sum)
  exact hW.not_ge (hasSum_le (fun n => mul_nonpos_of_nonpos_of_nonneg hT (by positivity)) sum
    hasSum_zero)

/-- **The condition on the bandwidths is the best possible.** If two positive bandwidths add up to
more than the sampling rate, the formulas for the inner product and for the convolution at time `0`
both fail for some two signals with those bandwidths. -/
theorem exists_not_hasSum_sample_mul_conj (hW : 0 < W) (hW' : 0 < W') (h : 1 / T < W + W') :
    ∃ X Y : ℝ → ℂ, MemLp X 2 ∧ MemLp Y 2 ∧ (∀ f, W < |f| → X f = 0) ∧
      (∀ f, W' < |f| → Y f = 0) ∧
      ¬ HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ Y (n * T))))
        (∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t)) ∧
      ¬ HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * 𝓕⁻ Y (0 - n * T)))
        ((𝓕⁻ X ⋆[mul ℂ ℂ] 𝓕⁻ Y) 0) := by
  -- For a real `Y` the convolution at time `0` is the inner product.
  suffices ∃ X Y : ℝ → ℂ, MemLp X 2 ∧ MemLp Y 2 ∧ (∀ f, W < |f| → X f = 0) ∧
      (∀ f, W' < |f| → Y f = 0) ∧ (∀ f, conj (Y f) = Y f) ∧
      ¬ HasSum (fun n : ℤ => T * (𝓕⁻ X (n * T) * conj (𝓕⁻ Y (n * T))))
        (∫ t, 𝓕⁻ X t * conj (𝓕⁻ Y t)) by
    obtain ⟨X, Y, hX, hY, bandX, bandY, real, fails⟩ := this
    have self : matchedFilter Y 0 = Y := by
      ext f
      simp [matchedFilter, real]
    refine ⟨X, Y, hX, hY, bandX, bandY, fails, fun sum => fails ?_⟩
    simpa only [← conj_fourierInv_matchedFilter, self, convolution_def, mul_apply'] using sum
  rcases le_or_gt T 0 with hT | hT
  · obtain ⟨X, hX, band, real, fails⟩ := exists_not_hasSum_of_nonpos hT (lt_min hW hW')
    exact ⟨X, X, hX, hX, fun f hf => band f ((min_le_left _ _).trans_lt hf),
      fun f hf => band f ((min_le_right _ _).trans_lt hf), real, fails⟩
  rw [one_div] at h
  have hP := inv_pos.mpr hT
  -- A band of `X` whose copy, lower by `1 / T`, lies in the band of `Y`.
  obtain ⟨a, b, ab, a₁, a₂, b₁, b₂, b₃⟩ : ∃ a b : ℝ, a < b ∧ -W ≤ a ∧ T⁻¹ - W' ≤ a ∧ b ≤ W ∧
      b ≤ T⁻¹ + W' ∧ b ≤ a + T⁻¹ := by
    refine ⟨max (-W) (T⁻¹ - W'), min (min W (T⁻¹ + W')) (max (-W) (T⁻¹ - W') + T⁻¹),
      lt_min (lt_min ?_ ?_) (by linarith), le_max_left _ _, le_max_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩ <;> exact max_lt (by linarith) (by linarith)
  have hX : MemLp ((Ioo a b).indicator fun _ => (1 : ℂ)) 2 :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ) (.inr measure_Ioo_lt_top.ne)
  have bandX (f : ℝ) (hf : W < |f|) : (Ioo a b).indicator (fun _ => (1 : ℂ)) f = 0 :=
    indicator_of_notMem (fun m => hf.not_ge
      (abs_le.mpr ⟨by linarith [m.1], by linarith [m.2]⟩)) _
  refine ⟨_, fun f => (Ioo a b).indicator (fun _ => 1) (f + T⁻¹), hX,
    hX.comp_measurePreserving (measurePreserving_add_right volume T⁻¹), bandX, fun f hf =>
      indicator_of_notMem (fun m => hf.not_ge
        (abs_le.mpr ⟨by linarith [m.1], by linarith [m.2]⟩)) _,
      fun f => by by_cases m : f + T⁻¹ ∈ Ioo a b <;> simp [m], fun sum => ?_⟩
  have zero := eq_zero_of_hasSum hT (integrable_of_band hX (ae_of_all _ bandX)) hX (fun f => by
    by_cases m : f ∈ Ioo a b
    · have : f + T⁻¹ ∉ Ioo a b := fun m' => by linarith [m.1, m'.2]
      rw [indicator_of_notMem this, map_zero, mul_zero]
    · rw [indicator_of_notMem m, zero_mul]) sum
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le ab.le]
    at zero
  simp [sub_eq_zero, ab.ne'] at zero

end Cslib.SamplingTheorem
