/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.MatchedFilter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import CslibFrontier.Foundations.Analysis.Fourier.ContinuousEntropicUncertainty
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The raised cosine pulse and its square root

The raised cosine spectrum with roll-off factor `β` gives a pulse with zero intersymbol
interference at the symbol period `T` for every `β` from `0` to `1`
(`isNyquistPulse_raisedCosine`). This file computes the pulse and shows what the roll-off is for. A
receiver that samples at a wrong instant sees every other symbol, weighted by the pulse at that
offset. Without roll-off those weights are not absolutely summable, unless the timing error is a
multiple of `T`. With any roll-off they are, because the pulse decays like `1 / t³`.

In practice the spectrum is split evenly between the transmitter and the receiver. Each then has the
square root raised cosine spectrum, whose pulse has orthonormal delays
(`orthonormal_delay_sqrt_raisedCosine`). This file computes that pulse too, with a bound that falls
off as `1 / t²`.

## Main results

* `Cslib.Nyquist.fourierInv_raisedCosine`: the raised cosine pulse is
  `sinc (π t / T) cos (π β t / T) / (1 - 4 β² t² / T²)`.
* `Cslib.Nyquist.fourierInv_raisedCosine_of_sq_eq`: its value `(β / 2) sin (π / (2 β))` at
  `t = ± T / (2 β)`, where the formula reads `0 / 0`.
* `Cslib.Nyquist.norm_fourierInv_raisedCosine_le`: beyond those instants it is at most
  `T³ / (π |t| (4 β² t² - T²))`.
* `Cslib.Nyquist.summable_norm_fourierInv_raisedCosine_iff`: the samples at spacing `T` with offset
  `t` are absolutely summable exactly when `β > 0` or `t` is a multiple of `T`.
* `Cslib.Nyquist.fourierInv_sqrt_raisedCosine`: the square root raised cosine pulse, by a formula
  that also covers `t = 0`.
* `Cslib.Nyquist.fourierInv_sqrt_raisedCosine_of_ne_zero`: the same pulse in the textbook's form.
* `Cslib.Nyquist.fourierInv_sqrt_raisedCosine_of_sq_eq`: its value at `t = ± T / (4 β)`, where the
  formula reads `0 / 0`.
* `Cslib.Nyquist.norm_fourierInv_sqrt_raisedCosine_le`: beyond those instants it is at most
  `T² / (√T π |t| (4 β |t| - T))`.
* `Cslib.Nyquist.coeFn_fourierInv_sqrt_raisedCosine`: the pulse in
  `orthonormal_delay_sqrt_raisedCosine`, defined by the Fourier transform on `L²`, agrees almost
  everywhere with this function.

The textbook's formula for the square root raised cosine pulse does not have the factor `1 / √T`.
It is the pulse with spectrum `√(T X)`, where `X` is the raised cosine spectrum (9.2-26). The
factor belongs to the spectrum `√X` of (9.2-29), and makes the energy of the pulse `1`. The textbook
does not mention the exceptional instants or give a bound on the decay of this pulse.

## References

* [J. G. Proakis and M. Salehi, *Digital Communications*, fifth edition][ProakisSalehi2008],
  Section 9.2-1, pp. 607-609: the pulse without roll-off (9.2-25) and its timing errors, the
  raised cosine spectrum (9.2-26), the pulse (9.2-27), its decay and its timing errors, the square
  root raised cosine filters (9.2-28) and (9.2-29); Problem 9.5, p. 675: the square root raised
  cosine pulse.
-/

public section

open MeasureTheory Filter Set Real
open scoped FourierTransform

namespace Cslib.Nyquist

variable {β T t : ℝ}

/-- The inverse transform of a real even spectrum that vanishes above `B`, as an integral over
`[0, B]`. -/
private theorem fourierInv_eq_integral {X : ℝ → ℝ} {B : ℝ} (hX : Integrable X)
    (even : ∀ f, X (-f) = X f) (hB : 0 ≤ B) (supp : ∀ f, B < f → X f = 0) (t : ℝ) :
    𝓕⁻ (fun f => (X f : ℂ)) t =
      ((2 * ∫ f in (0 : ℝ)..B, X f * cos (2 * π * t * f) : ℝ) : ℂ) := by
  have habs (f : ℝ) : X |f| = X f := by rcases abs_choice f with h | h <;> simp [h, even]
  have hint : Integrable fun f : ℝ => Complex.exp (↑(2 * π * (f * t)) * Complex.I) * (X f : ℂ) := by
    refine hX.ofReal.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun f => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h1 : 𝓕⁻ (fun f => (X f : ℂ)) t = ((∫ f, X f * cos (2 * π * t * f) : ℝ) : ℂ) := by
    rw [Real.fourierInv_eq']
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm t]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun f : ℝ => Complex.exp (↑(2 * π * (f * t)) * Complex.I) * (X f : ℂ)) volume
    have key := integral_add hint hint.comp_neg
    rw [hneg, ← two_mul] at key
    rw [← mul_right_inj' (two_ne_zero' ℂ), ← key, ← integral_complex_ofReal,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only [even]
    rw [← add_mul, show ((2 * π * (-f * t) : ℝ) : ℂ) * Complex.I =
      -((2 * π * (f * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, ← Complex.two_cos,
      ← Complex.ofReal_cos, show 2 * π * (f * t) = 2 * π * t * f by ring]
    push_cast
    ring
  have h2 : ∫ f, X f * cos (2 * π * t * f) =
      2 * ∫ f in Ioi (0 : ℝ), X f * cos (2 * π * t * f) := by
    rw [← integral_comp_abs (f := fun f => X f * cos (2 * π * t * f))]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only [habs]
    rcases abs_choice f with h | h <;> simp [h]
  rw [h1, h2, intervalIntegral.integral_of_le hB]
  congr 2
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi (a := (0 : ℝ)))
    Ioc_subset_Ioi_self fun f hf => ?_
  rw [supp f (not_le.mp fun h => hf.2 ⟨hf.1, h⟩), zero_mul]

/-- Split the band integral at the start `a` of the roll-off. -/
private theorem integral_band {X g : ℝ → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ f ∈ Icc 0 a, X f = c) (hg : ∀ f ∈ Icc a b, X f = g f) (cont : Continuous g) (w : ℝ) :
    ∫ f in (0 : ℝ)..b, X f * cos (w * f) =
      c * (∫ f in (0 : ℝ)..a, cos (w * f)) + ∫ f in a..b, g f * cos (w * f) := by
  have e1 : EqOn (fun f => X f * cos (w * f)) (fun f => c * cos (w * f)) (uIcc 0 a) :=
    fun f hf => by simp only [hc f (uIcc_of_le ha ▸ hf)]
  have e2 : EqOn (fun f => X f * cos (w * f)) (fun f => g f * cos (w * f)) (uIcc a b) :=
    fun f hf => by simp only [hg f (uIcc_of_le hab ▸ hf)]
  have i1 : IntervalIntegrable (fun f => c * cos (w * f)) volume 0 a :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun f => g f * cos (w * f)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (i1.congr fun f hf => (e1 (uIoc_subset_uIcc hf)).symm)
    (i2.congr fun f hf => (e2 (uIoc_subset_uIcc hf)).symm),
    intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    intervalIntegral.integral_const_mul]

private theorem integral_cos_const_mul {w : ℝ} (hw : w ≠ 0) (a b : ℝ) :
    ∫ f in a..b, cos (w * f) = (sin (w * b) - sin (w * a)) / w := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hw, integral_cos, smul_eq_mul,
    inv_mul_eq_div]

private theorem integral_cos_eq_sinc (w a : ℝ) :
    ∫ f in (0 : ℝ)..a, cos (w * f) = a * sinc (w * a) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [integral_cos_const_mul hw, sinc_of_ne_zero (mul_ne_zero hw ha), mul_zero, sin_zero, sub_zero]
  field_simp

private theorem integral_cos_mul_cos {k w : ℝ} (hd : k ^ 2 - w ^ 2 ≠ 0) (a b : ℝ) :
    ∫ f in a..b, cos (k * (f - a)) * cos (w * f) =
      (k * sin (k * (b - a)) * cos (w * b) - w * cos (k * (b - a)) * sin (w * b) +
        w * sin (w * a)) / (k ^ 2 - w ^ 2) := by
  have hderiv (f : ℝ) : HasDerivAt (fun f =>
      (k * sin (k * (f - a)) * cos (w * f) - w * cos (k * (f - a)) * sin (w * f)) /
        (k ^ 2 - w ^ 2)) (cos (k * (f - a)) * cos (w * f)) f := by
    have hl : HasDerivAt (fun f => k * (f - a)) k f := by
      simpa using ((hasDerivAt_id f).sub_const a).const_mul k
    have hr : HasDerivAt (fun f => w * f) w f := by simpa using (hasDerivAt_id f).const_mul w
    refine ((((hl.sin.const_mul k).mul hr.cos).sub
      ((hl.cos.const_mul w).mul hr.sin)).div_const (k ^ 2 - w ^ 2)).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun f _ => hderiv f)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, sin_zero, cos_zero]
  ring

/-- The case `w = k` of `integral_cos_mul_cos`. -/
private theorem integral_cos_mul_cos_self {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    ∫ f in a..b, cos (k * (f - a)) * cos (k * f) =
      cos (k * a) * (b - a) / 2 + (sin (2 * k * b - k * a) - sin (k * a)) / (4 * k) := by
  have hderiv (f : ℝ) : HasDerivAt (fun f =>
      cos (k * a) * f / 2 + sin (2 * k * f - k * a) / (4 * k))
        (cos (k * (f - a)) * cos (k * f)) f := by
    have hl : HasDerivAt (fun f => 2 * k * f - k * a) (2 * k) f := by
      simpa using ((hasDerivAt_id f).const_mul (2 * k)).sub_const (k * a)
    refine ((((hasDerivAt_id' f).const_mul (cos (k * a))).div_const 2).add
      (hl.sin.div_const (4 * k))).congr_deriv ?_
    rw [show 2 * k * f - k * a = k * (f - a) + k * f by ring,
      show k * a = k * f - k * (f - a) by ring, cos_add, cos_sub]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun f _ => hderiv f)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show 2 * k * a - k * a = k * a by ring]
  ring

private theorem raisedCosine_neg (β T f : ℝ) : raisedCosine β T (-f) = raisedCosine β T f := by
  simp [raisedCosine]

private theorem band_le (hT : 0 < T) (h₀ : 0 ≤ β) : (1 - β) / (2 * T) ≤ (1 + β) / (2 * T) := by
  gcongr
  linarith

private theorem raisedCosine_of_gt (hT : 0 < T) (h₀ : 0 ≤ β) {f : ℝ} (hf : (1 + β) / (2 * T) < f) :
    raisedCosine β T f = 0 := by
  have hf0 : 0 < f := lt_of_le_of_lt (by positivity) hf
  simp [raisedCosine, abs_of_pos hf0, hf.not_ge, ((band_le hT h₀).trans_lt hf).not_ge]

private theorem raisedCosine_of_mem_flat {f : ℝ} (hf : f ∈ Icc 0 ((1 - β) / (2 * T))) :
    raisedCosine β T f = T := by
  simp [raisedCosine, abs_of_nonneg hf.1, hf.2]

private theorem raisedCosine_of_mem_rolloff (hT : 0 < T) (h₁ : β ≤ 1) {f : ℝ}
    (hf : f ∈ Icc ((1 - β) / (2 * T)) ((1 + β) / (2 * T))) :
    raisedCosine β T f = T / 2 * (1 + cos (π * T / β * (f - (1 - β) / (2 * T)))) := by
  have ha : 0 ≤ (1 - β) / (2 * T) := div_nonneg (by linarith) (by positivity)
  simp only [raisedCosine, abs_of_nonneg (ha.trans hf.1), hf.2, ite_true]
  split_ifs with h
  · rw [le_antisymm h hf.1]
    simp only [sub_self, mul_zero, cos_zero]
    ring
  · rfl

/-- The raised cosine pulse as two elementary integrals. -/
private theorem fourierInv_raisedCosine_eq (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) (t : ℝ) :
    𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t =
      ((2 * (T * (∫ f in (0 : ℝ)..(1 - β) / (2 * T), cos (2 * π * t * f)) +
        T / 2 * ((∫ f in (1 - β) / (2 * T)..(1 + β) / (2 * T), cos (2 * π * t * f)) +
          ∫ f in (1 - β) / (2 * T)..(1 + β) / (2 * T),
            cos (π * T / β * (f - (1 - β) / (2 * T))) * cos (2 * π * t * f))) : ℝ) : ℂ) := by
  rw [fourierInv_eq_integral (integrable_raisedCosine β T) (raisedCosine_neg β T)
    (by positivity) (fun f => raisedCosine_of_gt hT h₀), integral_band
    (div_nonneg (by linarith) (by positivity)) (band_le hT h₀)
    (fun f => raisedCosine_of_mem_flat) (fun f => raisedCosine_of_mem_rolloff hT h₁)
    (by fun_prop), ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_const_mul (T / 2)]
  simp only [mul_add, add_mul, mul_one, mul_assoc]

/-- **The raised cosine pulse** (9.2-27): the inverse Fourier transform of the raised cosine
spectrum, at every time where the denominator is not zero. For `β = 0` it is the sinc pulse. -/
theorem fourierInv_raisedCosine (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht : (2 * β * t / T) ^ 2 ≠ 1) :
    𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t =
      ((sinc (π * t / T) * (cos (π * β * t / T) / (1 - (2 * β * t / T) ^ 2)) : ℝ) : ℂ) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using isNyquistPulse_raisedCosine hT h₀ h₁ 0
  have hs : π * t / T ≠ 0 := by positivity
  rw [fourierInv_raisedCosine_eq hT h₀ h₁, sinc_of_ne_zero hs, Complex.ofReal_inj]
  set a := (1 - β) / (2 * T) with ha
  set b := (1 + β) / (2 * T) with hb
  set w := 2 * π * t with hw
  have hw0 : w ≠ 0 := by positivity
  rcases h₀.eq_or_lt with rfl | hβ
  · rw [show b = a by rw [ha, hb]; ring, integral_cos_const_mul hw0, intervalIntegral.integral_same,
      intervalIntegral.integral_same, show w * a = π * t / T by rw [hw, ha]; field_simp; ring]
    simp only [mul_zero, sin_zero, zero_mul, zero_div, cos_zero]
    rw [hw]
    field_simp
    ring
  set k := π * T / β with hk
  have hk0 : k ≠ 0 := by positivity
  have hwk : w = k * (2 * β * t / T) := by rw [hw, hk]; field_simp
  have hq : 1 - (2 * β * t / T) ^ 2 = (k ^ 2 - w ^ 2) / k ^ 2 := by rw [hwk]; field_simp
  have hd : k ^ 2 - w ^ 2 ≠ 0 := fun h => by
    rw [h, zero_div, sub_eq_zero] at hq
    exact ht hq.symm
  have hphase : k * (b - a) = π := by rw [hk, ha, hb]; field_simp; ring
  have hsum : sin (w * a) + sin (w * b) = 2 * (sin (π * t / T) * cos (π * β * t / T)) := by
    rw [show w * a = π * t / T - π * β * t / T by rw [hw, ha]; field_simp,
      show w * b = π * t / T + π * β * t / T by rw [hw, hb]; field_simp, sin_sub, sin_add]
    ring
  rw [integral_cos_const_mul hw0, integral_cos_const_mul hw0, integral_cos_mul_cos hd,
    hphase, hq]
  simp only [mul_zero, sin_zero, sin_pi, cos_pi]
  calc
    _ = T * (sin (w * a) + sin (w * b)) * k ^ 2 / (w * (k ^ 2 - w ^ 2)) := by field_simp; ring
    _ = _ := by rw [hsum, hw]; field_simp

/-- The raised cosine pulse at `t = ± T / (2 β)`, where the numerator and the denominator of
(9.2-27) both vanish. -/
theorem fourierInv_raisedCosine_of_sq_eq (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht : (2 * β * t / T) ^ 2 = 1) :
    𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t = ((β / 2 * sin (π / (2 * β)) : ℝ) : ℂ) := by
  have hβ : 0 < β := h₀.lt_of_ne (by rintro rfl; simp at ht)
  rw [fourierInv_raisedCosine_eq hT h₀ h₁, Complex.ofReal_inj]
  set a := (1 - β) / (2 * T) with ha
  set b := (1 + β) / (2 * T) with hb
  set k := π * T / β with hk
  have hk0 : k ≠ 0 := by positivity
  have hcos (f : ℝ) : cos (2 * π * t * f) = cos (k * f) := by
    have hwk : 2 * π * t = k * (2 * β * t / T) := by rw [hk]; field_simp
    rcases sq_eq_one_iff.mp ht with h | h <;> simp [hwk, h]
  have hba : b - a = β / T := by rw [ha, hb]; field_simp; ring
  have hkb : k * b = k * a + π := by
    have : k * (b - a) = π := by rw [hba, hk]; field_simp
    linarith
  have hka : k * a = π / (2 * β) - π / 2 := by rw [hk, ha]; field_simp
  simp only [hcos]
  rw [integral_cos_const_mul hk0, integral_cos_const_mul hk0, integral_cos_mul_cos_self hk0,
    show 2 * k * b - k * a = k * a + 2 * π by linarith, hkb, sin_add_pi, sin_add_two_pi, hba,
    show sin (π / (2 * β)) = cos (k * a) by
      rw [hka, cos_sub_pi_div_two]]
  simp only [mul_zero, sin_zero]
  field_simp
  ring

/-- **Cubic decay.** Beyond `|t| = T / (2 β)` the raised cosine pulse is bounded by an expression
that falls off as `1 / t³`. -/
theorem norm_fourierInv_raisedCosine_le (hT : 0 < T) (h₁ : β ≤ 1) (ht : T < 2 * β * |t|) :
    ‖𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t‖ ≤ T ^ 3 / (π * |t| * ((2 * β * t) ^ 2 - T ^ 2)) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  have h₀ : 0 ≤ β := by
    by_contra! h
    nlinarith [abs_nonneg t]
  have hsq : T ^ 2 < (2 * β * t) ^ 2 := by
    rw [← sq_abs (2 * β * t), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * β)]
    gcongr
  have h1 : 1 < (2 * β * t / T) ^ 2 := by rwa [div_pow, one_lt_div (by positivity)]
  have hd : 0 < (2 * β * t) ^ 2 - T ^ 2 := sub_pos.mpr hsq
  rw [fourierInv_raisedCosine hT h₀ h₁ h1.ne', Complex.norm_real, Real.norm_eq_abs,
    sinc_of_ne_zero (by positivity), abs_mul, abs_div, abs_div (cos _), abs_of_neg (by linarith :
      1 - (2 * β * t / T) ^ 2 < 0), abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hT]
  calc
    _ ≤ 1 / (π * |t| / T) * (1 / -(1 - (2 * β * t / T) ^ 2)) := by
      have : 0 < -(1 - (2 * β * t / T) ^ 2) := by linarith
      gcongr
      · exact abs_sin_le_one _
      · exact abs_cos_le_one _
    _ = _ := by
      rw [show -(1 - (2 * β * t / T) ^ 2) = ((2 * β * t) ^ 2 - T ^ 2) / T ^ 2 by field_simp; ring]
      field_simp

/-- **Timing errors.** Sampling with offset `t` weights the symbols by the pulse at `t + m T`. These
weights are absolutely summable for every offset when there is roll-off. Without roll-off they are
absolutely summable only when the offset is a multiple of the symbol period. -/
theorem summable_norm_fourierInv_raisedCosine_iff (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    (Summable fun m : ℤ => ‖𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) (t + m * T)‖) ↔
      0 < β ∨ ∃ m : ℤ, t = m * T := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hβ, ht⟩ := hc
    obtain rfl := le_antisymm hβ h₀
    have hne (m : ℤ) : t + m * T ≠ 0 := fun h => ht (-m) (by push_cast; linarith)
    have hsin : sin (π * t / T) ≠ 0 := fun h => by
      obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp h
      refine ht m ?_
      field_simp at hm
      linarith
    have key (m : ℤ) : ‖𝓕⁻ (fun f => (raisedCosine 0 T f : ℂ)) (t + m * T)‖ =
        |sin (π * t / T)| / π * (1 / |(m : ℝ) + t / T| ^ (1 : ℝ)) := by
      rw [fourierInv_raisedCosine hT le_rfl h₁ (by simp), Complex.norm_real, Real.norm_eq_abs,
        sinc_of_ne_zero (div_ne_zero (mul_ne_zero pi_ne_zero (hne m)) hT.ne'),
        show π * (t + m * T) / T = π * t / T + m * π by field_simp, sin_add_int_mul_pi,
        show π * t / T + m * π = π * (m + t / T) by ring]
      simp only [mul_zero, zero_mul, zero_div, cos_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero, div_one, mul_one, abs_div, abs_mul, abs_zpow,
        abs_neg, abs_one, one_zpow, one_mul, abs_of_pos pi_pos, rpow_one]
      field_simp
    simp only [key] at h
    rw [summable_mul_left_iff (by positivity), Real.summable_one_div_int_add_rpow] at h
    exact lt_irrefl _ h
  · rintro (hβ | ⟨n, rfl⟩)
    · have hs := ((Real.summable_one_div_int_add_rpow (t / T) 3).mpr (by norm_num)).mul_left
        (1 / (2 * π * β ^ 2))
      refine .of_norm_bounded_eventually hs ?_
      have hlim : Tendsto (fun m : ℤ => |(m : ℝ) + t / T|) cofinite atTop :=
        tendsto_norm_cocompact_atTop.comp
          ((Homeomorph.addRight (t / T)).isClosedEmbedding.tendsto_cocompact.comp
            Int.tendsto_coe_cofinite)
      filter_upwards [hlim.eventually_ge_atTop (1 / β)] with m hm
      set u := (m : ℝ) + t / T with hu
      have hs : t + m * T = u * T := by rw [hu]; field_simp; ring
      have hβu : 1 ≤ β * |u| := by rwa [div_le_iff₀' hβ] at hm
      have hu0 : 0 < |u| := by
        by_contra! h
        nlinarith
      rw [norm_norm, hs]
      refine (norm_fourierInv_raisedCosine_le hT h₁ ?_).trans ?_
      · rw [abs_mul, abs_of_pos hT]
        nlinarith
      · have h4 : 2 * β ^ 2 * |u| ^ 2 ≤ (2 * β * u) ^ 2 - 1 := by
          rw [mul_pow, ← sq_abs u]
          nlinarith
        have e : T ^ 3 / (π * |u * T| * ((2 * β * (u * T)) ^ 2 - T ^ 2)) =
            1 / (π * |u| * ((2 * β * u) ^ 2 - 1)) := by
          rw [abs_mul, abs_of_pos hT, show (2 * β * (u * T)) ^ 2 - T ^ 2 =
            T ^ 2 * ((2 * β * u) ^ 2 - 1) by ring]
          field_simp
        rw [e, show |u| ^ (3 : ℝ) = |u| ^ 3 by norm_cast, show
          1 / (2 * π * β ^ 2) * (1 / |u| ^ 3) = 1 / (π * |u| * (2 * β ^ 2 * |u| ^ 2)) by
            field_simp]
        gcongr
    · refine summable_of_ne_finset_zero (s := {-n}) fun m hm => ?_
      have h := isNyquistPulse_raisedCosine hT h₀ h₁ (n + m)
      rw [ite_eq_right (by simp at hm; omega)] at h
      rw [← add_mul, ← Int.cast_add, h, norm_zero]

/-! ### The square root raised cosine -/

private theorem integrable_sqrt_raisedCosine (β T : ℝ) :
    Integrable fun f => √(raisedCosine β T f) := by
  set B := max ((1 - β) / (2 * T)) ((1 + β) / (2 * T)) with hB
  have h : IntegrableOn (fun f => (√(raisedCosine β T f) : ℂ)) (Icc (-B) B) :=
    ((memLp_sqrt_raisedCosine β T).restrict _).integrable one_le_two
  rw [integrableOn_iff_integrable_of_support_subset] at h
  · simpa using h.re
  · intro f hf
    by_contra hc
    refine hf ?_
    rw [mem_Icc, ← abs_le, not_le, hB, max_lt_iff] at hc
    simp [raisedCosine, hc.1.not_ge, hc.2.not_ge]

/-- The square root turns the raised cosine into half of a cosine arch. -/
private theorem sqrt_raisedCosine_of_mem_rolloff (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) {f : ℝ}
    (hf : f ∈ Icc ((1 - β) / (2 * T)) ((1 + β) / (2 * T))) :
    √(raisedCosine β T f) = √T * cos (π * T / (2 * β) * (f - (1 - β) / (2 * T))) := by
  set θ := π * T / (2 * β) * (f - (1 - β) / (2 * T)) with hθ
  have h0 : 0 ≤ θ := mul_nonneg (by positivity) (sub_nonneg.mpr hf.1)
  have h1 : θ ≤ π / 2 := by
    rcases h₀.eq_or_lt with rfl | hβ
    · simpa [hθ] using pi_div_two_pos.le
    calc
      θ ≤ π * T / (2 * β) * ((1 + β) / (2 * T) - (1 - β) / (2 * T)) := by
        rw [hθ]; gcongr; exact hf.2
      _ = π / 2 := by field_simp; ring
  rw [raisedCosine_of_mem_rolloff hT h₁ hf, show π * T / β * (f - (1 - β) / (2 * T)) = 2 * θ by
    rw [hθ]; ring, cos_two_mul, show T / 2 * (1 + (2 * cos θ ^ 2 - 1)) = T * cos θ ^ 2 by ring,
    sqrt_mul hT.le, sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩)]

/-- The square root raised cosine pulse as two elementary integrals. -/
private theorem fourierInv_sqrt_raisedCosine_eq (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) (t : ℝ) :
    𝓕⁻ (fun f => (√(raisedCosine β T f) : ℂ)) t =
      ((2 * (√T * (∫ f in (0 : ℝ)..(1 - β) / (2 * T), cos (2 * π * t * f)) +
        √T * ∫ f in (1 - β) / (2 * T)..(1 + β) / (2 * T),
          cos (π * T / (2 * β) * (f - (1 - β) / (2 * T))) * cos (2 * π * t * f)) : ℝ) : ℂ) := by
  rw [fourierInv_eq_integral (B := (1 + β) / (2 * T)) (integrable_sqrt_raisedCosine β T)
    (fun f => by rw [raisedCosine_neg]) (by positivity)
    (fun f hf => by rw [raisedCosine_of_gt hT h₀ hf, sqrt_zero]), integral_band
    (div_nonneg (by linarith) (by positivity)) (band_le hT h₀)
    (fun f hf => by rw [raisedCosine_of_mem_flat hf])
    (fun f => sqrt_raisedCosine_of_mem_rolloff hT h₀ h₁) (by fun_prop)]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- **The square root raised cosine pulse**: the inverse Fourier transform of the square root of the
raised cosine spectrum, at every time where the denominator is not zero. Its value at `t = 0` is
`(1 - β + 4 β / π) / √T`. For `β = 0` it is a sinc pulse. -/
theorem fourierInv_sqrt_raisedCosine (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht : (4 * β * t / T) ^ 2 ≠ 1) :
    𝓕⁻ (fun f => (√(raisedCosine β T f) : ℂ)) t =
      ((1 / √T * (((1 - β) * sinc (π * (1 - β) * t / T) +
        4 * β / π * cos (π * (1 + β) * t / T)) / (1 - (4 * β * t / T) ^ 2)) : ℝ) : ℂ) := by
  have hr : √T * √T = T := mul_self_sqrt hT.le
  have hr0 : √T ≠ 0 := by positivity
  rw [fourierInv_sqrt_raisedCosine_eq hT h₀ h₁, Complex.ofReal_inj]
  set a := (1 - β) / (2 * T) with ha
  set b := (1 + β) / (2 * T) with hb
  set w := 2 * π * t with hw
  have hwa : w * a = π * (1 - β) * t / T := by rw [hw, ha]; field_simp
  have hwb : w * b = π * (1 + β) * t / T := by rw [hw, hb]; field_simp
  have h2a : 2 * √T * a = 1 / √T * (1 - β) := by
    rw [ha]; field_simp; linear_combination (1 - β) * hr
  rw [integral_cos_eq_sinc, ← hwa, ← hwb]
  rcases h₀.eq_or_lt with rfl | hβ
  · rw [show b = a by rw [ha, hb]; ring, intervalIntegral.integral_same]
    linear_combination sinc (w * a) * h2a
  set k := π * T / (2 * β) with hk
  have hk0 : k ≠ 0 := by positivity
  have hwk : w = k * (4 * β * t / T) := by rw [hw, hk]; field_simp; ring
  have hq : 1 - (4 * β * t / T) ^ 2 = (k ^ 2 - w ^ 2) / k ^ 2 := by rw [hwk]; field_simp
  have hd : k ^ 2 - w ^ 2 ≠ 0 := fun h => by
    rw [h, zero_div, sub_eq_zero] at hq
    exact ht hq.symm
  have hphase : k * (b - a) = π / 2 := by rw [hk, ha, hb]; field_simp; ring
  have hsin : sin (w * a) = w * a * sinc (w * a) := by
    rcases eq_or_ne (w * a) 0 with h | h
    · simp [h]
    · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have h2k : 2 * √T / k = 1 / √T * (4 * β / π) := by
    rw [hk]; field_simp; linear_combination 4 * hr
  rw [integral_cos_mul_cos hd, hphase, sin_pi_div_two, cos_pi_div_two, hsin, hq]
  calc
    _ = (2 * √T * a * sinc (w * a) + 2 * √T / k * cos (w * b)) / ((k ^ 2 - w ^ 2) / k ^ 2) := by
      field_simp; ring
    _ = _ := by rw [h2a, h2k]; ring

/-- The square root raised cosine pulse in the form of Problem 9.5. The textbook's formula omits the
factor `1 / √T`, which is stated here. -/
theorem fourierInv_sqrt_raisedCosine_of_ne_zero (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht0 : t ≠ 0) (ht : (4 * β * t / T) ^ 2 ≠ 1) :
    𝓕⁻ (fun f => (√(raisedCosine β T f) : ℂ)) t =
      ((1 / √T * ((4 * β * t / T * cos (π * (1 + β) * t / T) + sin (π * (1 - β) * t / T)) /
        (π * t / T * (1 - (4 * β * t / T) ^ 2))) : ℝ) : ℂ) := by
  have hs : (1 - β) * sinc (π * (1 - β) * t / T) = sin (π * (1 - β) * t / T) / (π * t / T) := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have : 1 - β ≠ 0 := by linarith
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  have hd : 1 - (4 * β * t / T) ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [fourierInv_sqrt_raisedCosine hT h₀ h₁ ht, hs, Complex.ofReal_inj, ← div_div]
  congr 2
  field_simp
  ring

/-- The square root raised cosine pulse at `t = ± T / (4 β)`, where the numerator and the
denominator of the formula both vanish. -/
theorem fourierInv_sqrt_raisedCosine_of_sq_eq (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht : (4 * β * t / T) ^ 2 = 1) :
    𝓕⁻ (fun f => (√(raisedCosine β T f) : ℂ)) t =
      ((β / √(2 * T) * ((1 + 2 / π) * sin (π / (4 * β)) + (1 - 2 / π) * cos (π / (4 * β))) : ℝ) :
        ℂ) := by
  have hβ : 0 < β := h₀.lt_of_ne (by rintro rfl; simp at ht)
  have hr : √T ^ 2 = T := sq_sqrt hT.le
  have hr2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  rw [fourierInv_sqrt_raisedCosine_eq hT h₀ h₁, Complex.ofReal_inj]
  set a := (1 - β) / (2 * T) with ha
  set b := (1 + β) / (2 * T) with hb
  set k := π * T / (2 * β) with hk
  have hk0 : k ≠ 0 := by positivity
  have hcos (f : ℝ) : cos (2 * π * t * f) = cos (k * f) := by
    have hwk : 2 * π * t = k * (4 * β * t / T) := by rw [hk]; field_simp; ring
    rcases sq_eq_one_iff.mp ht with h | h <;> simp [hwk, h]
  have hba : b - a = β / T := by rw [ha, hb]; field_simp; ring
  have hkb : k * (b - a) = π / 2 := by rw [hba, hk]; field_simp
  have hka : k * a = π / (4 * β) - π / 4 := by rw [hk, ha]; field_simp; ring
  have hI : ∫ f in (0 : ℝ)..a, cos (k * f) = sin (k * a) / k := by
    rw [integral_cos_const_mul hk0, mul_zero, sin_zero, sub_zero]
  simp only [hcos]
  rw [hI, integral_cos_mul_cos_self hk0, show 2 * k * b - k * a = k * a + π by linarith,
    sin_add_pi, hba, hka, sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four, hk,
    sqrt_mul zero_le_two]
  field_simp
  rw [hr, hr2]
  ring

/-- **Quadratic decay.** Beyond `|t| = T / (4 β)` the square root raised cosine pulse is bounded by
an expression that falls off as `1 / t²`. -/
theorem norm_fourierInv_sqrt_raisedCosine_le (hT : 0 < T) (h₁ : β ≤ 1) (ht : T < 4 * β * |t|) :
    ‖𝓕⁻ (fun f => (√(raisedCosine β T f) : ℂ)) t‖ ≤ T ^ 2 / (√T * π * |t| * (4 * β * |t| - T)) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  have h₀ : 0 ≤ β := by
    by_contra! h
    nlinarith [abs_nonneg t]
  set x := 4 * β * t / T with hx
  have hxa : |x| = 4 * β * |t| / T := by
    rw [hx, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * β), abs_of_pos hT]
  have hx1 : 1 < |x| := by rwa [hxa, one_lt_div hT]
  have hx2 : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith
  have hnum : |x * cos (π * (1 + β) * t / T) + sin (π * (1 - β) * t / T)| ≤ |x| + 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sin_le_one _))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hden : |1 - x ^ 2| = (|x| - 1) * (|x| + 1) := by
    rw [abs_of_neg (by linarith), ← sq_abs x]; ring
  rw [fourierInv_sqrt_raisedCosine_of_ne_zero hT h₀ h₁ ht0 hx2.ne', Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_div (_ + _), abs_mul (π * t / T), hden, abs_div (π * t),
    abs_mul π, abs_of_pos pi_pos, abs_of_pos hT, abs_of_pos (by positivity : 0 < 1 / √T)]
  have h3 : 0 < |x| - 1 := by linarith
  calc
    _ ≤ 1 / √T * ((|x| + 1) / (π * |t| / T * ((|x| - 1) * (|x| + 1)))) := by gcongr
    _ = 1 / √T * (1 / (π * |t| / T * (|x| - 1))) := by field_simp
    _ = _ := by
      rw [show |x| - 1 = (4 * β * |t| - T) / T by rw [hxa]; field_simp]
      field_simp

local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-- The square-integrable pulse of `orthonormal_delay_sqrt_raisedCosine` agrees almost everywhere
with the function computed here. -/
theorem coeFn_fourierInv_sqrt_raisedCosine (β T : ℝ) :
    ((𝓕⁻ ((memLp_sqrt_raisedCosine β T).toLp _) : L²) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ (fun f => (√(raisedCosine β T f) : ℂ)) :=
  ForMathlib.Analysis.Fourier.fourierInv_toLp_ae_eq_fourierIntegralInv
    (integrable_sqrt_raisedCosine β T).ofReal _

end Cslib.Nyquist
