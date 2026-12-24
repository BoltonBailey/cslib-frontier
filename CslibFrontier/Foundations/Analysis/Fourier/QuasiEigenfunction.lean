/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.ZetaValues

/-!
# Filtering a modulated signal: the quasi-eigenfunction approximation

A filter multiplies a pure tone by its frequency response at the frequency of the tone. A signal
`a n * e ^ (2 π i φ n)` whose envelope `a` and frequency `φ'` vary slowly is nearly a tone around
each instant, so the output of the filter is close to the input times the frequency response at the
instantaneous frequency `φ' n`. This file bounds the error of that approximation, and the error it
leaves in the phase of the output.

## Main definitions

* `Cslib.DiscreteTime.modulated`: the samples of a signal with given envelope and phase.

## Main results

* `Cslib.DiscreteTime.norm_convolution_modulated_sub_le`: the error at one instant, from the
  variation of the envelope and of the frequency over the reach of the filter.
* `Cslib.DiscreteTime.norm_convolution_modulated_sub_le_of_integrable`: a bound from the total
  variation of both and the second and fourth moments of the squared impulse response.
* `Cslib.DiscreteTime.norm_convolution_modulated_sub_le_of_lipschitz`: a bound from the largest
  rates of change, without a second derivative of the phase.
* `Cslib.DiscreteTime.abs_arg_convolution_modulated_le`: how far filtering can move the phase of a
  signal of unit envelope from the phase that the frequency response predicts.

## References

* [J. P. Havlicek, *AM-FM Image Models*][Havlicek1996], Section 3.8.1 (pp. 97-99): Lemma 3.2 and
  Theorem 3.3 (p. 99), proved in Appendices D and E (pp. 328-332). The dissertation measures
  frequency as the angle `2 π φ'` and takes a nonnegative envelope; here the envelope may be
  complex. Its bounds use the supremum of the envelope where these use the value at the instant. The
  integrals in its Lemma 3.2 have the wrong sign for negative delays, which is corrected here. It
  credits the bounds to Bovik et al.

The bound for Lipschitz modulations and the bound on the phase are original to this library.
-/

@[expose] public section

open scoped DiscreteConvolution FourierTransform NNReal
open MeasureTheory Set

namespace Cslib.DiscreteTime

/-- The samples of the signal with complex envelope `a` and phase `φ`, in cycles. Its instantaneous
frequency, in cycles per sample, is the derivative of `φ`. -/
noncomputable def modulated (a : ℝ → ℂ) (φ : ℝ → ℝ) (n : ℤ) : ℂ := a n * 𝐞 (φ n)

variable {g : ℤ → ℂ} {a a' : ℝ → ℂ} {φ φ' φ'' : ℝ → ℝ}

private theorem norm_char_sub_le (s t : ℝ) : ‖(𝐞 s : ℂ) - 𝐞 t‖ ≤ 2 * Real.pi * |s - t| := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  refine (Complex.norm_exp_ofReal_mul_I_sub_le _ _).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]

/-- One term of the error, from the change of the envelope and the curvature of the phase. -/
private theorem norm_term_sub_le (a : ℝ → ℂ) (φ : ℝ → ℝ) (ν : ℝ) (k n : ℤ) :
    ‖modulated a φ (k - n) - 𝐞 (-(n * ν)) * modulated a φ k‖ ≤
      ‖a (k - n) - a k‖ + 2 * Real.pi * ‖a k‖ * |φ (k - n) - φ k + n * ν| := by
  have e : modulated a φ (k - n) - 𝐞 (-(n * ν)) * modulated a φ k =
      (a (k - n) - a k) * 𝐞 (φ (k - n)) +
        a k * ((𝐞 (φ (k - n)) : ℂ) - 𝐞 (φ k - n * ν)) := by
    rw [modulated, modulated, Int.cast_sub, sub_eq_add_neg (φ k), AddChar.map_add_eq_mul,
      Circle.coe_mul]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, mul_comm (2 * Real.pi), mul_assoc]
  gcongr
  refine (norm_char_sub_le _ _).trans_eq ?_
  ring_nf

/-- The error is at most the sum of any summable bounds on its terms. When the terms of the
frequency response at the tone are not summable, those of the output are not either, and both sums
are zero. -/
private theorem norm_convolution_sub_le_tsum {ν : ℝ} {k : ℤ} {b : ℤ → ℝ}
    (hb : Summable fun n => ‖g n‖ * b n)
    (h : ∀ n : ℤ, ‖a (k - n) - a k‖ + 2 * Real.pi * ‖a k‖ * |φ (k - n) - φ k + n * ν| ≤ b n) :
    ‖(g ⋆ᵣ₊ modulated a φ) k - dtft g ν * modulated a φ k‖ ≤ ∑' n, ‖g n‖ * b n := by
  have le (n : ℤ) : ‖g n * modulated a φ (k - n) - g n * 𝐞 (-(n * ν)) * modulated a φ k‖ ≤
      ‖g n‖ * b n := by
    rw [mul_assoc, ← mul_sub, norm_mul]
    gcongr
    exact (norm_term_sub_le a φ ν k n).trans (h n)
  have err := Summable.of_norm_bounded hb le
  rw [convolution_apply, dtft, ← tsum_mul_right]
  by_cases main : Summable fun n : ℤ => g n * 𝐞 (-(n * ν)) * modulated a φ k
  · have all : Summable fun n => g n * modulated a φ (k - n) :=
      (err.add main).congr fun n => sub_add_cancel _ _
    rw [← all.tsum_sub main]
    exact tsum_of_norm_bounded hb.hasSum le
  · have all : ¬Summable fun n => g n * modulated a φ (k - n) := fun all =>
      main ((all.sub err).congr fun n => sub_sub_cancel _ _)
    rw [tsum_eq_zero_of_not_summable all, tsum_eq_zero_of_not_summable main, sub_zero, norm_zero]
    exact tsum_nonneg fun n => (norm_nonneg _).trans (le n)

/-- The phase leaves its tangent by at most the distance times the total change of slope. -/
private theorem abs_tangent_le (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t) (hi : ∀ s t, IntervalIntegrable φ'' volume s t)
    (k s : ℝ) : |φ s - φ k - (s - k) * φ' k| ≤ |s - k| * |∫ t in k..s, ‖φ'' t‖| := by
  have slope (u : ℝ) (hu : u ∈ uIcc k s) : ‖φ' u - φ' k‖ ≤ |∫ t in k..s, ‖φ'' t‖| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ' t) (hi k u)]
    exact intervalIntegral.norm_integral_le_abs_integral_norm.trans
      (intervalIntegral.abs_integral_mono_interval (uIoc_subset_uIoc_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc left_mem_uIcc hu)) (.of_forall fun _ => norm_nonneg _) (hi k s).norm)
  have := (convex_uIcc k s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => φ u - u * φ' k) (fun u _ => ((hφ u).sub ((hasDerivAt_id u).mul_const
      (φ' k))).hasDerivWithinAt) (by simpa using slope) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [mul_comm |s - k|, show φ s - φ k - (s - k) * φ' k = φ s - s * φ' k - (φ k - k * φ' k) by ring]
  exact this

/-- The phase leaves its tangent quadratically when its slope is Lipschitz. -/
private theorem abs_tangent_le_of_lipschitz (hφ : ∀ t, HasDerivAt φ (φ' t) t) {C : ℝ≥0}
    (hC : LipschitzWith C φ') (k s : ℝ) :
    |φ s - φ k - (s - k) * φ' k| ≤ C / 2 * (s - k) ^ 2 := by
  have lip {ψ : ℝ → ℝ} (h : LipschitzWith C ψ) :
      LipschitzWith C fun t => ContinuousLinearMap.toSpanSingleton ℝ (ψ t) :=
    .of_dist_le_mul fun s t => by
      rw [dist_eq_norm, ← ContinuousLinearMap.toSpanSingleton_sub,
        ContinuousLinearMap.norm_toSpanSingleton, ← dist_eq_norm]
      exact h.dist_le_mul s t
  have up := ForMathlib.image_le_of_lipschitzWith_hasFDerivAt
    (fun t => (hφ t).hasFDerivAt) (lip hC) k s
  have down := ForMathlib.image_le_of_lipschitzWith_hasFDerivAt
    (fun t => (hφ t).neg.hasFDerivAt) (lip hC.neg) k s
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Pi.neg_apply,
    Real.norm_eq_abs, sq_abs] at up down
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The quasi-eigenfunction approximation, local bound.** At sample `k` the output of the filter
`g` differs from the input times the frequency response at the instantaneous frequency by at most
the variation of the envelope and of the frequency between `k - n` and `k`, summed over the delays
`n` with weights `‖g n‖`.

This corrects Lemma 3.2 of the source, which prints the integrals from `k - n` to `k` without
absolute values, also for `n < 0`. With signed integrals those terms are negative, and the printed
bound fails: for `k = 0`, a filter whose only tap is `g (-1) = 1`, envelope `1 + arctan t` and
constant phase, the error is `π / 4` and the printed bound is `-π / 4`. Here each integral is over
the interval between `k - n` and `k`, whatever the sign of `n`.

The source's conditions imply that the sum converges and that `g` is summable. The latter is not
needed: when the terms of the frequency response are not summable and the input is not zero at `k`,
those of the output are not either, and both sums are zero. -/
theorem norm_convolution_modulated_sub_le (ha : ∀ t, HasDerivAt a (a' t) t)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hai : ∀ s t, IntervalIntegrable a' volume s t)
    (hφi : ∀ s t, IntervalIntegrable φ'' volume s t) (k : ℤ)
    (hs : Summable fun n : ℤ => ‖g n‖ * (|∫ t in (k : ℝ)..(k - n), ‖a' t‖| +
      2 * Real.pi * ‖a k‖ * (|(n : ℝ)| * |∫ t in (k : ℝ)..(k - n), ‖φ'' t‖|))) :
    ‖(g ⋆ᵣ₊ modulated a φ) k - dtft g (φ' k) * modulated a φ k‖ ≤
      ∑' n : ℤ, ‖g n‖ * (|∫ t in (k : ℝ)..(k - n), ‖a' t‖| +
        2 * Real.pi * ‖a k‖ * (|(n : ℝ)| * |∫ t in (k : ℝ)..(k - n), ‖φ'' t‖|)) := by
  refine norm_convolution_sub_le_tsum hs fun n => ?_
  gcongr
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha t) (hai k (k - n))
    rw [← this]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  · have := abs_tangent_le hφ hφ' hφi k (k - n)
    rw [sub_sub_cancel_left, abs_neg, neg_mul, sub_neg_eq_add] at this
    exact this

/-- Cauchy-Schwarz against `1 / n`, whose squares sum to `π ^ 2 / 3`. -/
private theorem summable_and_tsum_le {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hz : f 0 = 0)
    (hf : Summable fun n : ℤ => (n : ℝ) ^ 2 * f n ^ 2) :
    Summable f ∧ ∑' n, f n ≤ √(Real.pi ^ 2 / 3) * √(∑' n : ℤ, (n : ℝ) ^ 2 * f n ^ 2) := by
  have zeta : HasSum (fun n : ℤ => |(n : ℝ)|⁻¹ ^ 2) (Real.pi ^ 2 / 3) := by
    have h : HasSum (fun n : ℕ => |((n : ℤ) : ℝ)|⁻¹ ^ 2) (Real.pi ^ 2 / 6) := by
      simpa [one_div] using hasSum_zeta_two
    convert HasSum.of_nat_of_neg (f := fun n : ℤ => |(n : ℝ)|⁻¹ ^ 2) h (by simpa using h) using 1
    norm_num
    ring
  have hf' : Summable fun n : ℤ => (|(n : ℝ)| * f n) ^ 2 := by simpa only [mul_pow, sq_abs] using hf
  have e (n : ℤ) : |(n : ℝ)|⁻¹ * (|(n : ℝ)| * f n) = f n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hz]
    · exact inv_mul_cancel_left₀ (by simpa using hn) _
  have := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun n : ℤ => inv_nonneg.mpr (abs_nonneg (n : ℝ)))
    (fun n => mul_nonneg (abs_nonneg _) (h0 n))
    (by simpa only [Real.rpow_two] using zeta.summable)
    (by simpa only [Real.rpow_two] using hf')
  simpa only [e, Real.rpow_two, ← Real.sqrt_eq_rpow, zeta.tsum_eq, mul_pow, sq_abs] using this

/-- **The quasi-eigenfunction approximation, global bound.** The error is small when the envelope
and the frequency have small total variation, or the impulse response is concentrated near `0`. -/
theorem norm_convolution_modulated_sub_le_of_integrable
    (hg : Summable fun n : ℤ => (n : ℝ) ^ 4 * ‖g n‖ ^ 2) (ha : ∀ t, HasDerivAt a (a' t) t)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hai : Integrable a') (hφi : Integrable φ'') (k : ℤ) :
    ‖(g ⋆ᵣ₊ modulated a φ) k - dtft g (φ' k) * modulated a φ k‖ ≤
      √(Real.pi ^ 2 / 3) * (√(∑' n : ℤ, (n : ℝ) ^ 2 * ‖g n‖ ^ 2) * (∫ t, ‖a' t‖) +
        2 * Real.pi * ‖a k‖ * √(∑' n : ℤ, (n : ℝ) ^ 4 * ‖g n‖ ^ 2) * ∫ t, ‖φ'' t‖) := by
  have one (n : ℤ) (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have total {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Integrable f) (s t : ℝ) :
      |∫ x in s..t, ‖f x‖| ≤ ∫ x, ‖f x‖ := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    simp only [norm_norm]
    exact setIntegral_le_integral hf.norm (.of_forall fun _ => norm_nonneg _)
  let f (n : ℤ) : ℝ := if n = 0 then 0 else ‖g n‖
  have f0 (n : ℤ) : 0 ≤ f n := by dsimp only [f]; split_ifs <;> positivity
  have ef (n : ℤ) : (n : ℝ) ^ 2 * f n ^ 2 = (n : ℝ) ^ 2 * ‖g n‖ ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn <;> simp_all [f]
  have eh (n : ℤ) : (n : ℝ) ^ 2 * (|(n : ℝ)| * ‖g n‖) ^ 2 = (n : ℝ) ^ 4 * ‖g n‖ ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  have hg2 : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖g n‖ ^ 2 :=
    hg.of_nonneg_of_le (fun n => by positivity) fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · gcongr ?_ * _
        rw [← sq_abs, ← Even.pow_abs (n := 4) (by decide)]
        exact pow_le_pow_right₀ (one n hn) (by norm_num)
  obtain ⟨s1, t1⟩ := summable_and_tsum_le f0 (by simp [f]) (hg2.congr fun n => (ef n).symm)
  obtain ⟨s2, t2⟩ := summable_and_tsum_le (f := fun n : ℤ => |(n : ℝ)| * ‖g n‖)
    (fun n => by positivity) (by simp) (hg.congr fun n => (eh n).symm)
  rw [tsum_congr ef] at t1
  rw [tsum_congr eh] at t2
  have hs := (s1.mul_right (∫ t, ‖a' t‖)).add
    (s2.mul_right (2 * Real.pi * ‖a k‖ * ∫ t, ‖φ'' t‖))
  have le (n : ℤ) : ‖g n‖ * (|∫ t in (k : ℝ)..(k - n), ‖a' t‖| +
      2 * Real.pi * ‖a k‖ * (|(n : ℝ)| * |∫ t in (k : ℝ)..(k - n), ‖φ'' t‖|)) ≤
      f n * (∫ t, ‖a' t‖) + |(n : ℝ)| * ‖g n‖ * (2 * Real.pi * ‖a k‖ * ∫ t, ‖φ'' t‖) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · have h1 := total hai k (k - n)
      have h2 := total hφi k (k - n)
      simp only [f, ite_eq_right hn]
      calc _ ≤ ‖g n‖ * ((∫ t, ‖a' t‖) +
            2 * Real.pi * ‖a k‖ * (|(n : ℝ)| * ∫ t, ‖φ'' t‖)) := by gcongr
        _ = _ := by ring
  have sum := hs.of_nonneg_of_le (fun n => by positivity) le
  refine (norm_convolution_modulated_sub_le ha hφ hφ' (fun _ _ => hai.intervalIntegrable)
    (fun _ _ => hφi.intervalIntegrable) k sum).trans ((sum.tsum_le_tsum le hs).trans ?_)
  rw [(s1.mul_right _).tsum_add (s2.mul_right _), tsum_mul_right, tsum_mul_right]
  have ia : 0 ≤ ∫ t, ‖a' t‖ := integral_nonneg fun _ => norm_nonneg _
  have iφ : 0 ≤ ∫ t, ‖φ'' t‖ := integral_nonneg fun _ => norm_nonneg _
  calc _ ≤ √(Real.pi ^ 2 / 3) * √(∑' n : ℤ, (n : ℝ) ^ 2 * ‖g n‖ ^ 2) * (∫ t, ‖a' t‖) +
        √(Real.pi ^ 2 / 3) * √(∑' n : ℤ, (n : ℝ) ^ 4 * ‖g n‖ ^ 2) *
          (2 * Real.pi * ‖a k‖ * ∫ t, ‖φ'' t‖) := by gcongr
    _ = _ := by ring

/-- **The quasi-eigenfunction approximation, uniform bound.** The envelope changes by at most `K`
and the frequency by at most `C` per sample. The phase needs no second derivative, and neither rate
has to be integrable, as the source's bounds require: a chirp, whose frequency changes at a constant
rate, is covered. -/
theorem norm_convolution_modulated_sub_le_of_lipschitz {K C : ℝ≥0}
    (hg : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖g n‖) (ha : LipschitzWith K a)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hC : LipschitzWith C φ') (k : ℤ) :
    ‖(g ⋆ᵣ₊ modulated a φ) k - dtft g (φ' k) * modulated a φ k‖ ≤
      K * ∑' n : ℤ, |(n : ℝ)| * ‖g n‖ +
        Real.pi * C * ‖a k‖ * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖g n‖ := by
  have one (n : ℤ) (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have h1 : Summable fun n : ℤ => |(n : ℝ)| * ‖g n‖ :=
    hg.of_nonneg_of_le (fun n => by positivity) fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [← sq_abs]
        gcongr
        nlinarith [one n hn]
  have hs := (h1.mul_left (K : ℝ)).add (hg.mul_left (Real.pi * C * ‖a k‖))
  have e (n : ℤ) : K * (|(n : ℝ)| * ‖g n‖) + Real.pi * C * ‖a k‖ * ((n : ℝ) ^ 2 * ‖g n‖) =
      ‖g n‖ * (K * |(n : ℝ)| + 2 * Real.pi * ‖a k‖ * (C / 2 * (n : ℝ) ^ 2)) := by ring
  rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.mul_left _).tsum_add (hg.mul_left _), tsum_congr e]
  refine norm_convolution_sub_le_tsum (hs.congr e) fun n => ?_
  gcongr
  · have := ha.dist_le_mul (k - n) k
    rwa [dist_eq_norm, Real.dist_eq, sub_sub_cancel_left, abs_neg] at this
  · have := abs_tangent_le_of_lipschitz hφ hC k (k - n)
    rwa [sub_sub_cancel_left, neg_sq, neg_mul, sub_neg_eq_add] at this

/-- A number within `r < 1` of one has argument at most `arcsin r`. -/
private theorem abs_arg_le_arcsin {w : ℂ} {r : ℝ} (hr : r < 1) (h : ‖w - 1‖ ≤ r) :
    |w.arg| ≤ Real.arcsin r := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans h
  have sq : (w.re - 1) ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at this
    linarith
  have re : 0 < w.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have pos : 0 < ‖w‖ := re.trans_le (Complex.re_le_norm w)
  have im : |w.im| ≤ r * ‖w‖ := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg r0 (norm_nonneg w))
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (w.re - (1 - r ^ 2)), mul_le_mul_of_nonneg_right sq
      (show 0 ≤ 1 - r ^ 2 by nlinarith)]
  rw [Complex.arg_of_re_nonneg re.le, abs_le, ← Real.arcsin_neg]
  obtain ⟨lo, hi⟩ := abs_le.mp im
  exact ⟨Real.arcsin_le_arcsin (by rw [le_div_iff₀ pos]; linarith),
    Real.arcsin_le_arcsin (by rwa [div_le_iff₀ pos])⟩

/-- **Phase error of a filtered frequency-modulated signal** of unit envelope. If the frequency
changes by at most `C` per sample and the error bound is smaller than the gain at the instantaneous
frequency, then the phase of the output is within an arcsine of the phase that the frequency
response predicts. -/
theorem abs_arg_convolution_modulated_le {C : ℝ≥0}
    (hg : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖g n‖)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hC : LipschitzWith C φ') (k : ℤ)
    (h : Real.pi * C * ∑' n : ℤ, (n : ℝ) ^ 2 * ‖g n‖ < ‖dtft g (φ' k)‖) :
    |((g ⋆ᵣ₊ modulated 1 φ) k / (dtft g (φ' k) * modulated 1 φ k)).arg| ≤
      Real.arcsin (Real.pi * C * (∑' n : ℤ, (n : ℝ) ^ 2 * ‖g n‖) / ‖dtft g (φ' k)‖) := by
  have pos : 0 < ‖dtft g (φ' k)‖ := lt_of_le_of_lt
    (mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)) h
  have unit : ‖modulated 1 φ k‖ = 1 := by simp [modulated]
  have ne : dtft g (φ' k) * modulated 1 φ k ≠ 0 := by
    rw [← norm_pos_iff, norm_mul, unit, mul_one]
    exact pos
  have := norm_convolution_modulated_sub_le_of_lipschitz (a := 1) (K := 0) hg
    (show LipschitzWith 0 (1 : ℝ → ℂ) from .const 1) hφ hC k
  refine abs_arg_le_arcsin ((div_lt_one pos).mpr h) ?_
  rw [div_sub_one ne, norm_div, norm_mul, unit, mul_one]
  gcongr
  simpa using this

/-- A chirp through a filter with two taps satisfies the hypotheses with a positive rate. -/
private example (k : ℤ) :
    let g : ℤ → ℂ := fun n => if n = 0 then 1 else if n = 1 then 1 / 2 else 0
    |((g ⋆ᵣ₊ modulated 1 fun t => t ^ 2 / 16) k /
      (dtft g (k / 8) * modulated 1 (fun t => t ^ 2 / 16) k)).arg| ≤
        Real.arcsin (Real.pi / 16 / ‖dtft g (k / 8)‖) := by
  intro g
  have off (n : ℤ) (hn : n ∉ ({0, 1} : Finset ℤ)) : g n = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [g, hn.1, hn.2]
  have moment : HasSum (fun n : ℤ => (n : ℝ) ^ 2 * ‖g n‖) (1 / 2) := by
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := {0, 1})
      (f := fun n : ℤ => (n : ℝ) ^ 2 * ‖g n‖)
      fun n hn => by simp [off n hn]
    simpa [g] using this
  have gain : 1 / 2 ≤ ‖dtft g (k / 8)‖ := by
    rw [dtft, tsum_eq_sum (s := {0, 1}) fun n hn => by simp [off n hn], Finset.sum_pair zero_ne_one]
    have := norm_sub_le_norm_add (1 : ℂ) (1 / 2 * 𝐞 (-(k / 8 : ℝ)))
    rw [norm_mul, Circle.norm_coe] at this
    norm_num [g] at this ⊢
    linarith
  have lip : LipschitzWith (1 / 8) fun t : ℝ => t / 8 := .of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    norm_num
    linarith
  have := abs_arg_convolution_modulated_le (g := g) (φ := fun t => t ^ 2 / 16) moment.summable
    (fun t => ((hasDerivAt_pow 2 t).div_const 16).congr_deriv (by push_cast; ring)) lip k (by
      rw [moment.tsum_eq]
      push_cast
      linarith [Real.pi_le_four])
  rw [moment.tsum_eq] at this
  convert this using 3
  push_cast
  ring

end Cslib.DiscreteTime
