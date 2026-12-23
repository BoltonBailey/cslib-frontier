/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.NyquistCriterion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The raised cosine pulse

The raised cosine spectrum with roll-off factor `β` gives a pulse with zero intersymbol
interference at the symbol period `T` for every `β` from `0` to `1`
(`isNyquistPulse_raisedCosine`). This file computes the pulse and shows what the roll-off is for. A
receiver that samples at a wrong instant sees every other symbol, weighted by the pulse at that
offset. Without roll-off those weights are not absolutely summable, unless the timing error is a
multiple of `T`. With any roll-off they are, because the pulse decays like `1 / t³`.

## Main results

* `Cslib.Nyquist.fourierInv_raisedCosine`: the pulse is
  `sinc (π t / T) cos (π β t / T) / (1 - 4 β² t² / T²)`.
* `Cslib.Nyquist.fourierInv_raisedCosine_of_sq_eq`: its value `(β / 2) sin (π / (2 β))` at
  `t = ± T / (2 β)`, where the formula reads `0 / 0`.
* `Cslib.Nyquist.norm_fourierInv_raisedCosine_le`: beyond those instants it is at most
  `T³ / (π |t| (4 β² t² - T²))`.
* `Cslib.Nyquist.summable_norm_fourierInv_raisedCosine_iff`: the samples at spacing `T` with offset
  `t` are absolutely summable exactly when `β > 0` or `t` is a multiple of `T`.

## References

* [J. G. Proakis and M. Salehi, *Digital Communications*, fifth edition][ProakisSalehi2008],
  Section 9.2-1, pp. 607-608: the pulse without roll-off (9.2-25) and its timing errors, the
  raised cosine spectrum (9.2-26), the pulse (9.2-27), its decay and its timing errors.
-/

public section

open MeasureTheory Filter Set Real
open scoped FourierTransform

namespace Cslib.Nyquist

variable {β T t : ℝ}

/-- The inverse transform of the raised cosine as an integral over its band. -/
private theorem fourierInv_eq_integral (hT : 0 < T) (h₀ : 0 ≤ β) (t : ℝ) :
    𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t =
      ((2 * ∫ f in (0 : ℝ)..(1 + β) / (2 * T), raisedCosine β T f * cos (2 * π * t * f) : ℝ) :
        ℂ) := by
  set X := raisedCosine β T with hX
  have even (f : ℝ) : X (-f) = X f := by simp [hX, raisedCosine]
  have habs (f : ℝ) : X |f| = X f := by simp [hX, raisedCosine]
  have hint : Integrable fun f : ℝ => Complex.exp (↑(2 * π * (f * t)) * Complex.I) * (X f : ℂ) := by
    refine (integrable_raisedCosine β T).ofReal.bdd_mul (c := 1)
      (by fun_prop) (ae_of_all _ fun f => ?_)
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
  have hb : 0 ≤ (1 + β) / (2 * T) := by positivity
  rw [h1, h2, intervalIntegral.integral_of_le hb]
  congr 2
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi (a := (0 : ℝ)))
    Ioc_subset_Ioi_self fun f hf => ?_
  have hf0 : 0 < f := hf.1
  have hf1 : (1 + β) / (2 * T) < f := not_le.mp fun h => hf.2 ⟨hf0, h⟩
  have hf2 : ¬ f ≤ (1 - β) / (2 * T) := by
    have : (1 - β) / (2 * T) ≤ (1 + β) / (2 * T) := by gcongr; linarith
    linarith
  simp [hX, raisedCosine, abs_of_pos hf0, hf1.not_ge, hf2]

/-- Split the band integral at the start of the roll-off. -/
private theorem integral_band (hT : 0 < T) (h₀ : 0 < β) (h₁ : β ≤ 1) (w : ℝ) :
    ∫ f in (0 : ℝ)..(1 + β) / (2 * T), raisedCosine β T f * cos (w * f) =
      (∫ f in (0 : ℝ)..(1 - β) / (2 * T), T * cos (w * f)) +
        ∫ f in (1 - β) / (2 * T)..(1 + β) / (2 * T),
          T / 2 * (1 + cos (π * T / β * (f - (1 - β) / (2 * T)))) * cos (w * f) := by
  have ha : 0 ≤ (1 - β) / (2 * T) := div_nonneg (by linarith) (by positivity)
  have hab : (1 - β) / (2 * T) ≤ (1 + β) / (2 * T) := by gcongr; linarith
  have hi (a b : ℝ) : IntervalIntegrable (fun f => raisedCosine β T f * cos (w * f)) volume a b :=
    ((integrable_raisedCosine β T).intervalIntegrable).mul_continuousOn (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1 - β) / (2 * T))) (hi _ _)]
  congr 1
  · refine intervalIntegral.integral_congr fun f hf => ?_
    rw [uIcc_of_le ha] at hf
    simp [raisedCosine, abs_of_nonneg hf.1, hf.2]
  · refine intervalIntegral.integral_congr fun f hf => ?_
    rw [uIcc_of_le hab] at hf
    simp only [raisedCosine, abs_of_nonneg (ha.trans hf.1), hf.2, ite_true]
    split_ifs with h
    · rw [le_antisymm h hf.1]
      simp only [sub_self, mul_zero, cos_zero]
      ring
    · rfl

/-- The start of the roll-off, as a phase of the roll-off cosine. -/
private theorem rolloff_phase (hT : 0 < T) (h₀ : 0 < β) :
    π * T / β * ((1 + β) / (2 * T) - (1 - β) / (2 * T)) = π := by
  field_simp
  ring

/-- **The raised cosine pulse** (9.2-27): the inverse Fourier transform of the raised cosine
spectrum, at every time where the denominator is not zero. For `β = 0` it is the sinc pulse. -/
theorem fourierInv_raisedCosine (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht : (2 * β * t / T) ^ 2 ≠ 1) :
    𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t =
      ((sinc (π * t / T) * (cos (π * β * t / T) / (1 - (2 * β * t / T) ^ 2)) : ℝ) : ℂ) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using isNyquistPulse_raisedCosine hT h₀ h₁ 0
  have hw : 2 * π * t ≠ 0 := by positivity
  have hs : π * t / T ≠ 0 := by positivity
  rw [fourierInv_eq_integral hT h₀, sinc_of_ne_zero hs, Complex.ofReal_inj]
  rcases h₀.eq_or_lt with rfl | hβ
  · have : ∫ f in (0 : ℝ)..(1 + 0) / (2 * T), raisedCosine 0 T f * cos (2 * π * t * f) =
        ∫ f in (0 : ℝ)..(1 + 0) / (2 * T), T * cos (2 * π * t * f) := by
      refine intervalIntegral.integral_congr fun f hf => ?_
      rw [uIcc_of_le (by positivity)] at hf
      rw [add_zero, ← sub_zero (1 : ℝ)] at hf
      simp only [raisedCosine, abs_of_nonneg hf.1, ite_eq_left hf.2]
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => cos x) hw, integral_cos,
      show 2 * π * t * ((1 + 0) / (2 * T)) = π * t / T by field_simp; ring]
    simp only [mul_zero, sin_zero, zero_mul, zero_div, cos_zero, smul_eq_mul]
    field_simp
    ring
  set a := (1 - β) / (2 * T) with ha
  set b := (1 + β) / (2 * T) with hb
  set k := π * T / β with hk
  set w := 2 * π * t with hw'
  have hk0 : k ≠ 0 := by positivity
  have hwk : w = k * (2 * β * t / T) := by rw [hw', hk]; field_simp
  have hd : k ^ 2 - w ^ 2 ≠ 0 := by
    rw [hwk, show k ^ 2 - (k * (2 * β * t / T)) ^ 2 = k ^ 2 * (1 - (2 * β * t / T) ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hk0) (sub_ne_zero.mpr ht.symm)
  have hphase : k * (b - a) = π := rolloff_phase hT hβ
  have hderiv (f : ℝ) : HasDerivAt (fun f => T / 2 * (sin (w * f) / w +
      (k * sin (k * (f - a)) * cos (w * f) - w * cos (k * (f - a)) * sin (w * f)) /
        (k ^ 2 - w ^ 2))) (T / 2 * (1 + cos (k * (f - a))) * cos (w * f)) f := by
    have hl : HasDerivAt (fun f => k * (f - a)) k f := by
      simpa using ((hasDerivAt_id f).sub_const a).const_mul k
    have hr : HasDerivAt (fun f => w * f) w f := by simpa using (hasDerivAt_id f).const_mul w
    refine (((hr.sin.div_const w).add ((((hl.sin.const_mul k).mul hr.cos).sub
      ((hl.cos.const_mul w).mul hr.sin)).div_const (k ^ 2 - w ^ 2))).const_mul
        (T / 2)).congr_deriv ?_
    field_simp
    ring
  have hband (w : ℝ) := integral_band hT hβ h₁ w
  simp only [← ha, ← hb, ← hk] at hband
  rw [hband, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => cos x) hw, integral_cos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun f _ => hderiv f)
      (by apply Continuous.intervalIntegrable; fun_prop), hphase, sub_self]
  have hsum : sin (w * a) + sin (w * b) = 2 * (sin (π * t / T) * cos (π * β * t / T)) := by
    rw [show w * a = π * t / T - π * β * t / T by rw [hw', ha]; field_simp,
      show w * b = π * t / T + π * β * t / T by rw [hw', hb]; field_simp, sin_sub, sin_add]
    ring
  have hq : 1 - (2 * β * t / T) ^ 2 = (k ^ 2 - w ^ 2) / k ^ 2 := by rw [hwk]; field_simp
  rw [hq]
  simp only [mul_zero, sin_zero, sin_pi, cos_pi, cos_zero, smul_eq_mul]
  calc
    _ = T * (sin (w * a) + sin (w * b)) * k ^ 2 / (w * (k ^ 2 - w ^ 2)) := by field_simp; ring
    _ = _ := by rw [hsum, hw']; field_simp

/-- The raised cosine pulse at `t = ± T / (2 β)`, where the numerator and the denominator of
(9.2-27) both vanish. -/
theorem fourierInv_raisedCosine_of_sq_eq (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1)
    (ht : (2 * β * t / T) ^ 2 = 1) :
    𝓕⁻ (fun f => (raisedCosine β T f : ℂ)) t = ((β / 2 * sin (π / (2 * β)) : ℝ) : ℂ) := by
  have hβ : 0 < β := h₀.lt_of_ne (by rintro rfl; simp at ht)
  rw [fourierInv_eq_integral hT h₀, Complex.ofReal_inj]
  set a := (1 - β) / (2 * T) with ha
  set b := (1 + β) / (2 * T) with hb
  set k := π * T / β with hk
  have hk0 : k ≠ 0 := by positivity
  have hcos (f : ℝ) : cos (2 * π * t * f) = cos (k * f) := by
    have hwk : 2 * π * t = k * (2 * β * t / T) := by rw [hk]; field_simp
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ℝ))).mp (by simpa using ht) with h | h <;>
      simp [hwk, h]
  have hphase : k * (b - a) = π := rolloff_phase hT hβ
  have hderiv (f : ℝ) : HasDerivAt (fun f => T / 2 * (sin (k * f) / k +
      (cos (k * a) * f / 2 + sin (2 * k * f - k * a) / (4 * k))))
        (T / 2 * (1 + cos (k * (f - a))) * cos (k * f)) f := by
    have hr : HasDerivAt (fun f => k * f) k f := by simpa using (hasDerivAt_id f).const_mul k
    have hl : HasDerivAt (fun f => 2 * k * f - k * a) (2 * k) f := by
      simpa using ((hasDerivAt_id f).const_mul (2 * k)).sub_const (k * a)
    refine (((hr.sin.div_const k).add ((((hasDerivAt_id' f).const_mul (cos (k * a))).div_const
      2).add (hl.sin.div_const (4 * k)))).const_mul (T / 2)).congr_deriv ?_
    rw [show 2 * k * f - k * a = k * (f - a) + k * f by ring,
      show k * a = k * f - k * (f - a) by ring, cos_add, cos_sub]
    field_simp
    ring
  simp only [hcos]
  have hband (w : ℝ) := integral_band hT hβ h₁ w
  simp only [← ha, ← hb, ← hk] at hband
  rw [hband, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => cos x) hk0, integral_cos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun f _ => hderiv f)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  have hkb : k * b = k * a + π := by linarith
  have e : 2 * k * b - k * a = k * a + 2 * π := by linarith
  have e' : 2 * k * a - k * a = k * a := by ring
  have hka : k * a = π / (2 * β) - π / 2 := by rw [hk, ha]; field_simp
  have hba : b - a = β / T := by rw [ha, hb]; field_simp; ring
  rw [e, e', hkb, sin_add_pi, sin_add_two_pi, show sin (π / (2 * β)) = cos (k * a) by
    rw [hka, cos_sub_pi_div_two]]
  simp only [mul_zero, sin_zero, smul_eq_mul]
  calc
    _ = T * cos (k * a) * (b - a) / 2 := by field_simp; ring
    _ = _ := by rw [hba]; field_simp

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

end Cslib.Nyquist
