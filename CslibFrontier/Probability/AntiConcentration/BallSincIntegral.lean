/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Keith Ball's Sharp $L^p$ Sinc Integral Inequality

This module proves Keith Ball's sharp $L^p$ sinc integral inequality [Ball1986] (Proc. Amer. Math.
Soc. 97(3):465–473; exact lemma/page locator unverified against the journal PDF):
$$\forall p \ge 2,\qquad \frac{1}{\pi} \int_{-\infty}^{\infty} |\operatorname{sinc} t|^p\,dt
  \le \sqrt{\frac{2}{p}},$$
using Mathlib's `Real.sinc t = Real.sin t / t` (so `Real.sinc 0 = 1`). Equality holds at `p = 2`,
witnessed by `integral_sinc_sq`.

## Main results

- `integrable_abs_sinc_rpow`: `|Real.sinc t| ^ p` is integrable on `ℝ` for every `p > 1`.
- `integral_sinc_sq`: exact `p = 2` Plancherel identity
  `(1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1` via tent-function Fourier inversion,
  witnessing tightness of `ball_sinc_integral_le` at `p = 2`.
- `ball_sinc_integral_three_le_exp`: sharp `p = 3` exponential bound
  `(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))`, used as the
  `p = 3` endpoint for Hölder interpolation on `2 < p < 3`.
- `ball_sinc_integral_le`: full Keith Ball sharp inequality [Ball1986] for all `p ≥ 2`, bridging
  `2 < p < 3` by Hölder interpolation between `p = 2` and `p = 3`.
- `integral_abs_sinc_mul_rpow_le`: scaled inequality for `t ↦ |Real.sinc (c * t)| ^ p`.

## References

- [K. Ball, *Cube slicing in $\mathbb{R}^n$*][Ball1986]
-/

set_option autoImplicit false

namespace Cslib.Probability.AntiConcentration.BallSincIntegral

open MeasureTheory Set Filter Topology

/-- Tent function `x ↦ max (1 - |x|) 0` viewed in `ℂ`, whose Fourier transform is
`t ↦ (Real.sinc (Real.pi * t)) ^ 2`. -/
private noncomputable def tentComplex (x : ℝ) : ℂ :=
  ((max (1 - |x|) 0 : ℝ) : ℂ)

/-! ### Part 1: Integrability, Evenness, Gaussian Normalization, and `p = 2` Plancherel -/

/-- Pointwise inverse-modulus bound `|Real.sinc t| ≤ |t|⁻¹` for `t ≠ 0`. -/
private theorem abs_sinc_le_inv_abs {t : ℝ} (ht : t ≠ 0) : |Real.sinc t| ≤ |t|⁻¹ := by
  rw [Real.sinc_of_ne_zero ht, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t)) (Real.abs_sin_le_one t)

/-- Continuity of `t ↦ |Real.sinc t| ^ p` for `0 < p`. -/
private theorem continuous_abs_sinc_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ => |Real.sinc t| ^ p) :=
  (Real.continuous_sinc.abs).rpow_const fun _ => Or.inr hp.le

/-- Integrability of `|Real.sinc t| ^ p` on `Set.Ioi (0 : ℝ)` for `p > 1`. -/
private theorem integrableOn_abs_sinc_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (0 : ℝ)) volume := by
  have hp0 : 0 < p := by linarith
  have h1 : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (continuous_abs_sinc_rpow hp0).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one).mono'
      (continuous_abs_sinc_rpow hp0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
    have hle : |Real.sinc t| ≤ t⁻¹ := by
      simpa [abs_of_pos ht0] using abs_sinc_le_inv_abs ht0.ne'
    gcongr
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

/-- Integrability of `|Real.sinc t| ^ p` on `ℝ` for every `p > 1`. -/
public theorem integrable_abs_sinc_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => |Real.sinc t| ^ p) volume := by
  have hpos := integrableOn_abs_sinc_rpow_Ioi hp
  have hneg : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Iio (0 : ℝ)) volume := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 from Set.ext fun _ => by simp] at h
    simpa [Function.comp_def, Real.sinc_neg] using h
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hneg.congr_set_ae Iio_ae_eq_Iic.symm).union hpos

/-- Evenness folding: `∫ t : ℝ, |Real.sinc t| ^ p = 2 * ∫ t in Set.Ioi 0, |Real.sinc t| ^ p`. -/
private theorem integral_abs_sinc_rpow_eq_two_mul_Ioi {p : ℝ} (hp : 1 < p) :
    ∫ t : ℝ, |Real.sinc t| ^ p = 2 * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p := by
  have hneg : ∫ t in Set.Iio (0 : ℝ), |Real.sinc t| ^ p =
      ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi 0)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 from Set.ext fun _ => by simp] at h
    simpa [Real.sinc_neg] using h
  rw [← integral_add_compl measurableSet_Ioi (integrable_abs_sinc_rpow hp), Set.compl_Ioi,
    integral_Iic_eq_integral_Iio, hneg, two_mul]

/-- Integrability of `(Real.sinc t) ^ 2` on `ℝ`. -/
private theorem integrable_sinc_sq : Integrable (fun t : ℝ => (Real.sinc t) ^ 2) volume :=
  (integrable_abs_sinc_rpow (p := 2) (by norm_num)).congr (Filter.Eventually.of_forall fun _ => by
    simp)

@[local fun_prop]
private theorem continuous_tentComplex : Continuous tentComplex := by
  unfold tentComplex
  fun_prop

private theorem integrable_tentComplex : Integrable tentComplex volume :=
  continuous_tentComplex.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx => abs_le.mp <| by
        by_contra h
        exact hx (by simp [tentComplex, max_eq_right (by linarith : 1 - |x| ≤ 0)]))

private theorem fourier_tentComplex (t : ℝ) :
    FourierTransform.fourier tentComplex t = ((Real.sinc (Real.pi * t) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (-1 : ℝ) 1 →
      Real.fourierChar (-inner ℝ x t) • tentComplex x = 0 := fun x hx => by
    have habs : 1 ≤ |x| := by
      rcases le_or_gt x 0 with h | h
      · rw [abs_of_nonpos h]
        by_contra hlt
        exact hx ⟨by linarith, by linarith⟩
      · rw [abs_of_pos h]
        by_contra hlt
        exact hx ⟨by linarith, by linarith⟩
    simp [tentComplex, max_eq_right (by linarith : 1 - |x| ≤ 0)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • tentComplex x) := by
    simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    fun_prop
  have hcont_neg :
      Continuous (fun x : ℝ => Real.fourierChar (-inner ℝ (-x) t) • tentComplex (-x)) :=
    hcont.comp continuous_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1),
    show ∫ x in (-1 : ℝ)..0, Real.fourierChar (-inner ℝ x t) • tentComplex x =
      ∫ x in (0 : ℝ)..1, Real.fourierChar (-inner ℝ (-x) t) • tentComplex (-x) from by
        simpa using (intervalIntegral.integral_comp_neg
          (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • tentComplex x)
          (a := (0 : ℝ)) (b := 1)).symm,
    ← intervalIntegral.integral_add (hcont_neg.intervalIntegrable 0 1)
      (hcont.intervalIntegrable 0 1)]
  have hsum : ∫ x in (0 : ℝ)..1,
      (Real.fourierChar (-inner ℝ (-x) t) • tentComplex (-x) +
        Real.fourierChar (-inner ℝ x t) • tentComplex x) =
      ∫ x in (0 : ℝ)..1, (((2 * ((1 - x) * Real.cos (2 * Real.pi * t * x)) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hmax : max (1 - |x|) 0 = 1 - x := by
      rw [abs_of_nonneg hx.1]
      exact max_eq_left (by linarith [hx.2])
    simp only [tentComplex, abs_neg, hmax, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, mul_neg, neg_neg]
    rw [show (((2 * Real.pi * (t * x) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) by
          push_cast
          ring,
      show (((-(2 * Real.pi * (t * x)) : ℝ) : ℂ) * Complex.I) =
        (-((2 * Real.pi * t * x : ℝ) : ℂ)) * Complex.I by
          push_cast
          ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hsum, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  congr 1
  by_cases ht : t = 0
  · subst ht
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) ((1 - x) * Real.cos (2 * Real.pi * 0 * x)) x :=
      fun x _ => ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by
        simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
        ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    norm_num [Real.sinc_zero]
  · set ω : ℝ := 2 * Real.pi * t
    have hω : ω ≠ 0 := by positivity
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => (1 - y) * Real.sin (ω * y) / ω - Real.cos (ω * y) / ω ^ 2)
          ((1 - x) * Real.cos (ω * x)) x := fun x _ => by
      have h2 : HasDerivAt (fun y : ℝ => ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      refine (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul
        ((Real.hasDerivAt_sin (ω * x)).comp x h2)).div_const ω).sub
        (((Real.hasDerivAt_cos (ω * x)).comp x h2).div_const (ω ^ 2))).congr_deriv ?_
      simp only [Function.comp_apply, Pi.sub_apply, id_eq]
      field_simp [hω]
      ring
    rw [show (fun x : ℝ => (1 - x) * Real.cos (2 * Real.pi * t * x)) =
        fun x => (1 - x) * Real.cos (ω * x) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
    have hcos : Real.cos ω = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show ω = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    simp only [sub_self, zero_mul, zero_div, zero_sub, sub_zero, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero, hcos]
    rw [show ω = 2 * (Real.pi * t) by ring]
    field_simp [Real.pi_ne_zero, ht]
    ring

/-- Exact `p = 2` Plancherel identity for `Real.sinc`:
`(1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1`. -/
public theorem integral_sinc_sq : (1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1 := by
  have hf_eq : FourierTransform.fourier tentComplex =
      fun t : ℝ => ((Real.sinc (Real.pi * t) ^ 2 : ℝ) : ℂ) := funext fourier_tentComplex
  have hf_int_real : Integrable (fun t : ℝ => Real.sinc (Real.pi * t) ^ 2) volume :=
    integrable_sinc_sq.comp_mul_left' Real.pi_ne_zero
  have hinv := Continuous.fourierInv_fourier_eq continuous_tentComplex integrable_tentComplex
    (hf_eq ▸ Complex.ofRealCLM.integrable_comp hf_int_real)
  have h0 := congrFun hinv (0 : ℝ)
  rw [Real.fourierInv_eq, hf_eq] at h0
  simp only [inner_zero_right, Circle.smul_def, Real.fourierChar_apply, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, one_mul,
    tentComplex, abs_zero, sub_zero, max_eq_left zero_le_one, Complex.ofReal_one] at h0
  have hcomm : ∫ v : ℝ, ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) =
      ((∫ v : ℝ, Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int_real
  rw [hcomm] at h0
  have hreal : ∫ t : ℝ, Real.sinc (Real.pi * t) ^ 2 = 1 := Complex.ofReal_injective h0
  have hscale := Measure.integral_comp_mul_left (fun t : ℝ => Real.sinc t ^ 2) Real.pi
  rw [hreal, smul_eq_mul, abs_of_pos (by positivity)] at hscale
  simpa [one_div] using hscale.symm

/-! ### Part 2: Elementary Sharp Bound for `p ≥ 3` -/

private theorem nonpos_of_deriv_nonpos_Icc {b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f (Set.Icc 0 b)) (h0 : f 0 ≤ 0)
    (h' : ∀ x ∈ Set.Ioo (0 : ℝ) b, f' x ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 b) : f x ≤ 0 :=
  (antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hcont
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hf t ht).deriv]
      exact h' t ht)
    ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).trans h0

private theorem auxR_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    7 * t * Real.cos t - (7 + t ^ 2) * Real.sin t ≤ 0 := by
  by_cases hhalf : t ≤ Real.pi / 2
  · have hderiv (x : ℝ) :
        HasDerivAt (fun y : ℝ => 7 * y * Real.cos y - (7 + y ^ 2) * Real.sin y)
          (-x * (x * Real.cos x + 9 * Real.sin x)) x :=
      ((((hasDerivAt_id x).const_mul (7 : ℝ)).mul (Real.hasDerivAt_cos x)).sub
        (((hasDerivAt_const x (7 : ℝ)).add (hasDerivAt_pow 2 x)).mul
          (Real.hasDerivAt_sin x))).congr_deriv (by
            simp only [Pi.add_apply, id_eq]
            ring)
    exact nonpos_of_deriv_nonpos_Icc (fun x _ => hderiv x)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (by simp)
      (fun x ⟨hx0, hxpi2⟩ => by
        have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hxpi2.le⟩
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith)
        nlinarith [mul_nonneg hx0.le hcos])
      ⟨ht0, hhalf⟩
  · push Not at hhalf
    have hcos : Real.cos t ≤ 0 := by
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ t - Real.pi / 2) (by linarith)
      rw [show t = (t - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      linarith
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi
    nlinarith [sq_nonneg t]

private theorem auxQ_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    (15 * t + t ^ 3) * Real.cos t + (-15 + 4 * t ^ 2) * Real.sin t ≤ 0 := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => (15 * y + y ^ 3) * Real.cos y + (-15 + 4 * y ^ 2) * Real.sin y)
        (x * (7 * x * Real.cos x - (7 + x ^ 2) * Real.sin x)) x :=
    (((((hasDerivAt_id x).const_mul (15 : ℝ)).add (hasDerivAt_pow 3 x)).mul
      (Real.hasDerivAt_cos x)).add
      (((hasDerivAt_const x (-15 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul 4)).mul
        (Real.hasDerivAt_sin x))).congr_deriv (by
          simp only [Pi.add_apply, id_eq]
          ring)
  exact nonpos_of_deriv_nonpos_Icc (fun x _ => hderiv x)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (by simp)
    (fun x ⟨hx0, hxpi⟩ => mul_nonpos_of_nonneg_of_nonpos hx0.le (auxR_nonpos hx0.le hxpi.le))
    ⟨ht0, htpi⟩

private theorem auxP_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    t * Real.cos t + (-1 + t ^ 2 / 3 + t ^ 4 / 45) * Real.sin t ≤ 0 := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => y * Real.cos y + (-1 + y ^ 2 / 3 + y ^ 4 / 45) * Real.sin y)
        ((x / 45) * ((15 * x + x ^ 3) * Real.cos x + (-15 + 4 * x ^ 2) * Real.sin x)) x :=
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).add
      (((((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 3)).add
        ((hasDerivAt_pow 4 x).div_const 45))).mul (Real.hasDerivAt_sin x))).congr_deriv
      (by
        simp only [Pi.add_apply, id_eq]
        ring)
  exact nonpos_of_deriv_nonpos_Icc (fun x _ => hderiv x)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (by simp)
    (fun x ⟨hx0, hxpi⟩ =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (auxQ_nonpos hx0.le hxpi.le))
    ⟨ht0, htpi⟩

/-- Elementary sharp bound on `[0, π]`:
`Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)`. -/
private theorem sinc_le_exp_neg_sq_div_six_sub_pow_four (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180) := by
  set H : ℝ → ℝ := fun x => Real.sinc x * Real.exp (x ^ 2 / 6 + x ^ 4 / 180) - 1
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt H (Real.exp (x ^ 2 / 6 + x ^ 4 / 180) / x ^ 2 *
        (x * Real.cos x + (-1 + x ^ 2 / 3 + x ^ 4 / 45) * Real.sin x)) x := by
    intro x ⟨hx0_lt, _⟩
    have hx0 : x ≠ 0 := hx0_lt.ne'
    have hsinc : HasDerivAt Real.sinc ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
      (((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0).congr_of_eventuallyEq
        ((eventually_ne_nhds hx0).mono fun _ => Real.sinc_of_ne_zero)).congr_deriv
        (by
          simp only [id_eq]
          ring)
    have hexp := ((Real.hasDerivAt_exp _).comp x
      (((hasDerivAt_pow 2 x).div_const 6).add ((hasDerivAt_pow 4 x).div_const 180)))
    refine ((hsinc.mul hexp).sub_const 1).congr_deriv ?_
    rw [Real.sinc_of_ne_zero hx0]
    simp only [Function.comp_apply, Pi.add_apply]
    field_simp [hx0]
    ring
  have hH : H t ≤ 0 := nonpos_of_deriv_nonpos_Icc hderiv (by fun_prop : Continuous H).continuousOn
    (by simp [H, Real.sinc_zero])
    (fun x ⟨hx0, hxpi⟩ =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (auxP_nonpos hx0.le hxpi.le))
    ht
  rw [show Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180) =
      (Real.exp (t ^ 2 / 6 + t ^ 4 / 180))⁻¹ by real_log, ← one_div, le_div_iff₀ (by positivity)]
  linarith [hH]

/-- Elementary tail bound on `(a, ∞)` for `a > 0` and `p > 1`. -/
private theorem integral_Ioi_abs_sinc_rpow_le {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    ∫ t in Set.Ioi a, |Real.sinc t| ^ p ≤ a ^ (1 - p) / (p - 1) := by
  have hmono : ∫ t in Set.Ioi a, |Real.sinc t| ^ p ≤ ∫ t in Set.Ioi a, t ^ (-p) := by
    refine setIntegral_mono_on
      ((integrableOn_abs_sinc_rpow_Ioi hp).mono_set (Set.Ioi_subset_Ioi ha.le))
      (integrableOn_Ioi_rpow_of_lt (by linarith) ha) measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ha.trans ht
    rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
    have hle : |Real.sinc t| ≤ t⁻¹ := by
      simpa [abs_of_pos ht0] using abs_sinc_le_inv_abs ht0.ne'
    gcongr
  refine hmono.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by linarith) ha, show -p + 1 = 1 - p by ring]
  have hp1 : p - 1 ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  field_simp [hp1, h1p]
  ring

/-- Elementary tail bound for `p > 1`:
`(2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤ 2 / ((p - 1) * Real.pi ^ p)`. -/
private theorem sinc_tail_integral_le {p : ℝ} (hp : 1 < p) :
    (2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤
      2 / ((p - 1) * Real.pi ^ p) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p
      ≤ (2 / Real.pi) * (Real.pi ^ (1 - p) / (p - 1)) := by
        gcongr
        exact integral_Ioi_abs_sinc_rpow_le hpi hp
    _ = 2 / ((p - 1) * Real.pi ^ p) := by
        rw [Real.rpow_sub hpi, Real.rpow_one]
        have hpip : Real.pi ^ p ≠ 0 := by positivity
        have hp1 : p - 1 ≠ 0 := by linarith
        field_simp [hpi.ne', hpip, hp1]

private theorem integrableOn_pow_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
    (fun _ _ => by simp [Real.rpow_natCast]) measurableSet_Ioi

private theorem integral_Ioi_pow_add_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (n + 2) * Real.exp (-b * x ^ 2) =
      ((n + 1 : ℝ) / (2 * b)) * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-b * x ^ 2) := by
  set F : ℝ → ℝ := fun x => -(1 / (2 * b)) * x ^ (n + 1) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F
      (x ^ (n + 2) * Real.exp (-b * x ^ 2) -
        ((n + 1 : ℝ) / (2 * b)) * (x ^ n * Real.exp (-b * x ^ 2))) x := fun x _ => by
    have h1 := (hasDerivAt_pow (n + 1) x).const_mul (-(1 / (2 * b)))
    have h2 := (Real.hasDerivAt_exp (-b * x ^ 2)).comp x ((hasDerivAt_pow 2 x).const_mul (-b))
    refine (h1.mul h2).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hb.ne']
    ring
  have hint := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2)).sub
    ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul ((n + 1 : ℝ) / (2 * b)))
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
        fun x => by simp only [Function.comp_apply, id_eq, neg_mul]
    have hlim := ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (n + 1 : ℝ)).trans_tendsto
      hexp).const_mul (-(1 / (2 * b)))
    rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ => ?_)
    rw [show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by
        push_cast
        ring, Real.rpow_natCast]
    simp [F, mul_assoc]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (by fun_prop : Continuous F).continuousWithinAt hderiv hint htend
  rw [show F 0 = 0 by simp [F], sub_zero,
    integral_sub (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2))
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul _),
    integral_const_mul] at hftc
  linarith

private theorem ball_p_ge_three_algebra {p : ℝ} (hp : 3 ≤ p) :
    Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) +
      Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_sq : (9.869 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hsq3pi : Real.sqrt (3 / Real.pi) ≤ 978 / 1000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, (div_le_iff₀ hpi).mpr (by nlinarith)⟩
  have hpoly_nn : 0 ≤ 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) := by
    rw [show 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) =
        (160 * p ^ 2 - 24 * p + 21) / (160 * p ^ 2) by
      field_simp [hp0.ne']
      ring]
    exact div_nonneg (by nlinarith) (by positivity)
  have htail_bound {k : ℕ} {c r u : ℝ} (hk : (k : ℝ) ≤ p) (hc : 0 < c) (hpk : c ≤ Real.pi ^ k)
      (hr : Real.sqrt (2 * p) / (p - 1) ≤ r) (hu : r ≤ u * c) :
      Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ u := by
    have hpip : c ≤ Real.pi ^ p := by real_log [hpk]
    have hp1 : 0 < p - 1 := by linarith
    rw [div_mul_eq_div_div, div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ Real.sqrt (2 * p) / (p - 1) by positivity]
  by_cases hp4 : p ≤ 4
  · have hpoly : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) ≤ 497 / 512 := by
      have hdiff : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) - 497 / 512 =
          (75 * p ^ 2 - 384 * p + 336) / (2560 * p ^ 2) := by
        field_simp [hp0.ne']
        ring
      have hdiv : (75 * p ^ 2 - 384 * p + 336) / (2560 * p ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      linarith
    have hrat : Real.sqrt (2 * p) / (p - 1) ≤ 245 / 200 := by
      rw [div_le_iff₀ (by linarith), Real.sqrt_le_iff]
      exact ⟨by nlinarith, by nlinarith⟩
    have htail := htail_bound (k := 3) (c := 31) (u := 4 / 100) (by exact_mod_cast hp)
      (by norm_num) (by nlinarith) hrat (by norm_num)
    nlinarith [mul_le_mul hsq3pi hpoly hpoly_nn (by norm_num)]
  · push Not at hp4
    have hpoly : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) ≤ 1 := by
      have h1 : 1 - (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) =
          (24 * p - 21) / (160 * p ^ 2) := by
        field_simp [hp0.ne']
        ring
      have h2 : 0 ≤ (24 * p - 21) / (160 * p ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    have hrat : Real.sqrt (2 * p) / (p - 1) ≤ 1 := by
      rw [div_le_one (by linarith), Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have htail := htail_bound (k := 4) (c := 97) (u := 2 / 100) (by exact_mod_cast hp4.le)
      (by norm_num) (by nlinarith [show Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 by ring]) hrat (by norm_num)
    nlinarith [mul_le_mul hsq3pi hpoly hpoly_nn (by norm_num)]

/-- Elementary proof of Keith Ball's inequality for all `p ≥ 3`:
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p)`. -/
private theorem ball_sinc_integral_le_of_three_le {p : ℝ} (hp : 3 ≤ p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [integral_abs_sinc_rpow_eq_two_mul_Ioi hp1,
    show (1 / Real.pi) * (2 * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p by ring,
    ← Set.Ioc_union_Ioi_eq_Ioi hpi.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set (Set.Ioi_subset_Ioi hpi.le)),
    mul_add]
  -- Bound the main integral on `(0, π]` by Gaussian moments on `(0, ∞)`.
  set b : ℝ := p / 6
  have hb : 0 < b := by positivity
  set g : ℝ → ℝ := fun t =>
    Real.exp (-b * t ^ 2) - (p / 180) * (t ^ 4 * Real.exp (-b * t ^ 2)) +
      (p ^ 2 / 64800) * (t ^ 8 * Real.exp (-b * t ^ 2))
  have h0int : IntegrableOn (fun t : ℝ => Real.exp (-b * t ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have h4int := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 4).const_mul (p / 180)
  have h8int := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 8).const_mul (p ^ 2 / 64800)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := (h0int.sub h4int).add h8int
  have hg_nonneg (t : ℝ) : 0 ≤ g t := by
    rw [show g t = Real.exp (-b * t ^ 2) *
      (1 - (p * t ^ 4 / 180) + (p * t ^ 4 / 180) ^ 2 / 2) by
        simp only [g]
        ring]
    exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (p * t ^ 4 / 180 - 1)])
  have hmain_le : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p ≤
      ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine (setIntegral_mono_on
      ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ⟨ht0, htpi⟩ => ?_).trans
      (setIntegral_mono_set hg_int (Eventually.of_forall hg_nonneg)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self))
    have hsn : 0 ≤ Real.sinc t := by
      rw [Real.sinc_of_ne_zero ht0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le
    rw [abs_of_nonneg hsn]
    calc (Real.sinc t) ^ p ≤ (Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)) ^ p :=
          Real.rpow_le_rpow hsn (sinc_le_exp_neg_sq_div_six_sub_pow_four t ⟨ht0.le, htpi⟩) hp0.le
      _ = Real.exp (-b * t ^ 2) * Real.exp (-(p * t ^ 4 / 180)) := by
          rw [← Real.exp_mul, ← Real.exp_add]
          congr 1
          simp only [b]
          ring
      _ ≤ Real.exp (-b * t ^ 2) * (1 - (p * t ^ 4 / 180) + (p * t ^ 4 / 180) ^ 2 / 2) := by
          gcongr
          exact Real.exp_neg_le_one_sub_add_sq_div_two (by positivity)
      _ = g t := by
          simp only [g]
          ring
  -- Evaluate `∫ t in Set.Ioi 0, g t` via Gaussian moment recursion.
  have hI0 := integral_gaussian_Ioi b
  have hI4_val : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-b * t ^ 2) =
      (27 / p ^ 2) * (Real.sqrt (Real.pi / b) / 2) := by
    rw [integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 2,
      integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 0, show (fun t : ℝ => t ^ 0 *
        Real.exp (-b * t ^ 2)) = fun t => Real.exp (-b * t ^ 2) from
        funext fun _ => by simp, hI0]
    simp only [b]
    field_simp [hp0.ne']
    ring
  have hI8_val : ∫ t in Set.Ioi (0 : ℝ), t ^ 8 * Real.exp (-b * t ^ 2) =
      (8505 / p ^ 4) * (Real.sqrt (Real.pi / b) / 2) := by
    rw [integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 6,
      integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 4, hI4_val]
    simp only [b]
    field_simp [hp0.ne']
    ring
  have h04int : IntegrableOn
      (fun t : ℝ => Real.exp (-b * t ^ 2) - p / 180 * (t ^ 4 * Real.exp (-b * t ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := h0int.sub h4int
  have hg_eval : (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t =
      Real.sqrt (2 / p) * (Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2))) := by
    rw [show ∫ t in Set.Ioi (0 : ℝ), g t = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2)) -
        (p / 180) * (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-b * t ^ 2)) +
        (p ^ 2 / 64800) * (∫ t in Set.Ioi (0 : ℝ), t ^ 8 * Real.exp (-b * t ^ 2)) by
      simp only [g]
      rw [integral_add h04int h8int, integral_sub h0int h4int,
        integral_const_mul, integral_const_mul], hI0, hI4_val, hI8_val]
    have hsqrt : (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
        Real.sqrt (2 / p) * Real.sqrt (3 / Real.pi) := by real_log [b]
    rw [show (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2 -
        p / 180 * (27 / p ^ 2 * (Real.sqrt (Real.pi / b) / 2)) +
        p ^ 2 / 64800 * (8505 / p ^ 4 * (Real.sqrt (Real.pi / b) / 2))) =
        ((2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2)) *
          (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) by
      field_simp [hp0.ne']
      ring, hsqrt, mul_assoc]
  calc ((2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p) +
        ((2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p)
      ≤ ((2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t) + 2 / ((p - 1) * Real.pi ^ p) :=
        add_le_add (by gcongr) (sinc_tail_integral_le hp1)
    _ = Real.sqrt (2 / p) * (Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) +
          Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p)) := by
        rw [hg_eval, show 2 / ((p - 1) * Real.pi ^ p) =
          Real.sqrt (2 / p) * (Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p)) by real_log, ← mul_add]
    _ ≤ Real.sqrt (2 / p) := mul_le_of_le_one_right (by positivity) (ball_p_ge_three_algebra hp)

/-! ### Part 3: Full Sharp Keith Ball (1986) Inequality for All `p ≥ 2` -/

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (h' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  h0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hf t).deriv]
      exact h' t ht.le)
    (Set.mem_Ici.mpr le_rfl) hx hx)

private theorem sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  let cosT (k : ℕ) (t : ℝ) : ℝ :=
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ)
  let sinT (k : ℕ) (t : ℝ) : ℝ :=
    ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
  have hdterm (c : ℝ) (n : ℕ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => c * s ^ (n + 1) / ((n + 1).factorial : ℝ))
        (c * t ^ n / (n.factorial : ℝ)) t := by
    refine (((hasDerivAt_pow (n + 1) t).const_mul c).div_const _).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [Nat.cast_add_one_ne_zero n]
  have hdsin (k : ℕ) (t : ℝ) : HasDerivAt (sinT k) (cosT k t) t :=
    HasDerivAt.fun_sum fun j _ => hdterm ((-1 : ℝ) ^ j) (2 * j) t
  have hdcos (k : ℕ) (t : ℝ) : HasDerivAt (cosT (k + 1)) (-sinT k t) t := by
    have heq : cosT (k + 1) = fun s =>
        1 + ∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ (j + 1) * s ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) :=
      funext fun s => by simp [cosT, Finset.sum_range_succ', add_comm, mul_add]
    rw [heq]
    refine ((hasDerivAt_const t (1 : ℝ)).fun_add
      (HasDerivAt.fun_sum fun j _ => hdterm ((-1 : ℝ) ^ (j + 1)) (2 * j + 1) t)).congr_deriv ?_
    rw [zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [pow_succ]; ring
  have hbound : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1 : ℝ) ^ m * (sinT (m + 1) t - Real.sin t) := by
    intro m
    induction m with
    | zero => exact fun t ht => by simpa [sinT] using Real.sin_le ht
    | succ m ih =>
      have hcos : ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1 : ℝ) ^ (m + 1) * (cosT (m + 2) t - Real.cos t) :=
        fun t ht => nonneg_of_deriv_nonneg
          (fun y => (((hdcos (m + 1) y).sub (Real.hasDerivAt_cos y)).const_mul _).congr_deriv
            (by simp only [pow_succ]; ring))
          (by simp [cosT, Finset.sum_range_succ']) ih ht
      exact fun t ht => nonneg_of_deriv_nonneg
        (fun y => (((hdsin (m + 2) y).sub (Real.hasDerivAt_sin y)).const_mul _).congr_deriv
          (by ring))
        (by simp [sinT]) hcos ht
  have h9 := hbound 4 x hx
  simp only [sinT, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h9
  norm_num [Nat.factorial] at h9
  linarith

private noncomputable def sincPoly9 (t : ℝ) : ℝ :=
  1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 + t ^ 8 / 362880

private noncomputable def sincPoly9CubeAntideriv (t : ℝ) : ℝ :=
  t - (1 / 6) * t ^ 3 + (13 / 600) * t ^ 5 - (41 / 21168) * t ^ 7 +
    (671 / 5443200) * t ^ 9 - (29 / 4989600) * t ^ 11 + (2071 / 9906624000) * t ^ 13 -
    (19 / 3265920000) * t ^ 15 + (467 / 3730987008000) * t ^ 17 -
    (359 / 175136919552000) * t ^ 19 + (19 / 774289539072000) * t ^ 21 -
    (1 / 5088188399616000) * t ^ 23 + (1 / 1194618145996800000) * t ^ 25

private theorem hasDerivAt_sincPoly9CubeAntideriv (t : ℝ) :
    HasDerivAt sincPoly9CubeAntideriv ((sincPoly9 t) ^ 3) t := by
  have h01 := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))
  have h02 := h01.add ((hasDerivAt_pow 5 t).const_mul (13 / 600 : ℝ))
  have h03 := h02.sub ((hasDerivAt_pow 7 t).const_mul (41 / 21168 : ℝ))
  have h04 := h03.add ((hasDerivAt_pow 9 t).const_mul (671 / 5443200 : ℝ))
  have h05 := h04.sub ((hasDerivAt_pow 11 t).const_mul (29 / 4989600 : ℝ))
  have h06 := h05.add ((hasDerivAt_pow 13 t).const_mul (2071 / 9906624000 : ℝ))
  have h07 := h06.sub ((hasDerivAt_pow 15 t).const_mul (19 / 3265920000 : ℝ))
  have h08 := h07.add ((hasDerivAt_pow 17 t).const_mul (467 / 3730987008000 : ℝ))
  have h09 := h08.sub ((hasDerivAt_pow 19 t).const_mul (359 / 175136919552000 : ℝ))
  have h10 := h09.add ((hasDerivAt_pow 21 t).const_mul (19 / 774289539072000 : ℝ))
  have h11 := h10.sub ((hasDerivAt_pow 23 t).const_mul (1 / 5088188399616000 : ℝ))
  have h12 := h11.add ((hasDerivAt_pow 25 t).const_mul (1 / 1194618145996800000 : ℝ))
  exact h12.congr_deriv (by simp only [sincPoly9]; ring)

private theorem integral_Ioc_zero_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ) ≤
      7574 / 10000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont_poly : Continuous (fun t : ℝ => (sincPoly9 t) ^ 3) := by
    unfold sincPoly9
    fun_prop
  have hmono : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ) ≤
      ∫ t in Set.Ioc (0 : ℝ) Real.pi, (sincPoly9 t) ^ 3 := by
    refine setIntegral_mono_on
      ((integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set Set.Ioc_subset_Ioi_self)
      (hcont_poly.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ⟨ht0, htpi⟩ => ?_
    have hsn : 0 ≤ Real.sinc t := by
      rw [Real.sinc_of_ne_zero ht0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le
    have hle : Real.sinc t ≤ sincPoly9 t := by
      rw [Real.sinc_of_ne_zero ht0.ne', div_le_iff₀ ht0]
      have h9 := sin_le_taylor9 ht0.le
      have hrew : sincPoly9 t * t =
          t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
        simp only [sincPoly9]
        ring
      linarith
    rw [abs_of_nonneg hsn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    gcongr
  have heval : ∫ t in Set.Ioc (0 : ℝ) Real.pi, (sincPoly9 t) ^ 3 =
      sincPoly9CubeAntideriv Real.pi := by
    rw [← intervalIntegral.integral_of_le hpi.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_sincPoly9CubeAntideriv x) (hcont_poly.intervalIntegrable 0 Real.pi)]
    simp [sincPoly9CubeAntideriv]
  set u : ℝ := Real.pi ^ 2
  have hu_lo : (98696 / 10000 : ℝ) ≤ u := by
    have := Real.pi_gt_d6
    nlinarith
  have hu_hi : u ≤ (986961 / 100000 : ℝ) := by
    have := Real.pi_lt_d6
    nlinarith
  calc (2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ)
      ≤ (2 / Real.pi) * sincPoly9CubeAntideriv Real.pi := by
        rw [← heval]
        gcongr
    _ = 2 - (1 / 3) * u + (13 / 300) * u ^ 2 - (41 / 10584) * u ^ 3 +
        (671 / 2721600) * u ^ 4 - (29 / 2494800) * u ^ 5 + (2071 / 4953312000) * u ^ 6 -
        (19 / 1632960000) * u ^ 7 + (467 / 1865493504000) * u ^ 8 -
        (359 / 87568459776000) * u ^ 9 + (19 / 387144769536000) * u ^ 10 -
        (1 / 2544094199808000) * u ^ 11 + (1 / 597309072998400000) * u ^ 12 := by
        simp only [u, sincPoly9CubeAntideriv]
        field_simp [hpi.ne']
        ring
    _ ≤ 2 - (1 / 3) * (98696 / 10000) + (13 / 300) * (986961 / 100000) ^ 2 -
        (41 / 10584) * (98696 / 10000) ^ 3 + (671 / 2721600) * (986961 / 100000) ^ 4 -
        (29 / 2494800) * (98696 / 10000) ^ 5 + (2071 / 4953312000) * (986961 / 100000) ^ 6 -
        (19 / 1632960000) * (98696 / 10000) ^ 7 + (467 / 1865493504000) * (986961 / 100000) ^ 8 -
        (359 / 87568459776000) * (98696 / 10000) ^ 9 +
        (19 / 387144769536000) * (986961 / 100000) ^ 10 -
        (1 / 2544094199808000) * (98696 / 10000) ^ 11 +
        (1 / 597309072998400000) * (986961 / 100000) ^ 12 := by gcongr
    _ ≤ 7574 / 10000 := by norm_num

private theorem integral_Ioc_abs_sinc_cube_le {a b : ℝ} (ha : Real.pi ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * Real.pi) :
    ∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ) ≤
      ((Real.cos b - Real.cos b ^ 3 / 3) - (Real.cos a - Real.cos a ^ 3 / 3)) / a ^ 3 := by
  have ha0 : 0 < a := Real.pi_pos.trans_le ha
  have hcont_dom : Continuous (fun t : ℝ => (-Real.sin t) ^ 3 / a ^ 3) := by fun_prop
  have hmono : ∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ) ≤
      ∫ t in Set.Ioc a b, (-Real.sin t) ^ 3 / a ^ 3 := by
    refine setIntegral_mono_on
      ((integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set
        fun _ ht => ha0.trans ht.left)
      (hcont_dom.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ⟨hat, htb⟩ => ?_
    have ht0 : 0 < t := ha0.trans hat
    have hsin_np : Real.sin t ≤ 0 := by
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - Real.pi) (by linarith)
      rw [show t = (t - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith
    rw [Real.sinc_of_ne_zero ht0.ne', abs_div, abs_of_nonpos hsin_np, abs_of_pos ht0,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show ((-Real.sin t) ^ 3 / a ^ 3) = ((-Real.sin t) / a) ^ 3 by ring]
    have hnsin : 0 ≤ -Real.sin t := by linarith
    gcongr
  have hder : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (Real.cos t - Real.cos t ^ 3 / 3) / a ^ 3)
        ((-Real.sin x) ^ 3 / a ^ 3) x := fun x _ => by
    have hc3 := ((hasDerivAt_pow 3 (Real.cos x)).comp x (Real.hasDerivAt_cos x)).div_const 3
    refine (((Real.hasDerivAt_cos x).sub hc3).div_const (a ^ 3)).congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq x
    congr 1
    norm_num
    linear_combination Real.sin x * hcs
  refine hmono.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont_dom.intervalIntegrable a b)]
  ring

private theorem integral_Ioc_pi_two_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      1315 / 100000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint := integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  have hsplit (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
      ∫ t in Set.Ioc a c, |Real.sinc t| ^ (3 : ℝ) =
        (∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ)) +
        (∫ t in Set.Ioc b c, |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set fun _ ht => ha.trans ht.left)
      (hint.mono_set fun _ ht => (ha.trans_le hab).trans ht.left),
      Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    ring
  have hc53 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have hb1 := integral_Ioc_abs_sinc_cube_le (a := Real.pi) (b := 4 * Real.pi / 3)
    le_rfl (by linarith) (by linarith)
  have hb2 := integral_Ioc_abs_sinc_cube_le (a := 4 * Real.pi / 3) (b := 5 * Real.pi / 3)
    (by linarith) (by linarith) (by linarith)
  have hb3 := integral_Ioc_abs_sinc_cube_le (a := 5 * Real.pi / 3) (b := 2 * Real.pi)
    (by linarith) (by linarith) le_rfl
  rw [Real.cos_pi, hc43] at hb1
  rw [hc43, hc53] at hb2
  rw [hc53, Real.cos_two_pi] at hb3
  have hsum : ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      (12289 / 19200) / Real.pi ^ 3 := by
    rw [hsplit Real.pi (4 * Real.pi / 3) (2 * Real.pi) hpi (by linarith) (by linarith),
      hsplit (4 * Real.pi / 3) (5 * Real.pi / 3) (2 * Real.pi) (by positivity)
        (by linarith) (by linarith)]
    have hcomb : ((5 / 24 : ℝ) / Real.pi ^ 3) + ((11 / 12 : ℝ) / (4 * Real.pi / 3) ^ 3) +
        ((5 / 24 : ℝ) / (5 * Real.pi / 3) ^ 3) = (12289 / 19200) / Real.pi ^ 3 := by
      field_simp [hpi.ne']
      ring
    linarith
  have hpi4 : (98696 / 10000 : ℝ) ^ 2 ≤ Real.pi ^ 4 := by
    have := Real.pi_gt_d6
    have hsq : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    rw [show Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 by ring]
    nlinarith
  calc (2 / Real.pi) * ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)
      ≤ (2 / Real.pi) * ((12289 / 19200) / Real.pi ^ 3) := by gcongr
    _ = (12289 / 9600) / Real.pi ^ 4 := by field_simp [hpi.ne']; ring
    _ ≤ (12289 / 9600) / (98696 / 10000 : ℝ) ^ 2 := by gcongr
    _ ≤ 1315 / 100000 := by norm_num

private theorem integral_Ioi_two_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      807 / 100000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi3 : (31415 / 10000 : ℝ) ^ 3 ≤ Real.pi ^ 3 := by
    have := Real.pi_gt_d6
    gcongr
    linarith
  calc (2 / Real.pi) * ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)
      ≤ (2 / Real.pi) * ((2 * Real.pi) ^ (1 - 3 : ℝ) / (3 - 1)) := by
        gcongr
        exact integral_Ioi_abs_sinc_rpow_le h2pi (by norm_num)
    _ = 1 / (4 * Real.pi ^ 3) := by
        rw [show (2 * Real.pi) ^ (1 - 3 : ℝ) = ((2 * Real.pi) ^ 2)⁻¹ by
          rw [show (1 - 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2pi.le,
            Real.rpow_natCast]]
        field_simp [hpi.ne']
        ring
    _ ≤ 1 / (4 * (31415 / 10000 : ℝ) ^ 3) := by gcongr
    _ ≤ 807 / 100000 := by norm_num

/-- Sharp `p = 3` exponential bound
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))`, proved via a
degree-25 antiderivative on `[0, π]` and tail estimates on `(π, ∞)`. Used as the `p = 3` endpoint
for Hölder interpolation in `ball_sinc_integral_le` on `2 < p < 3`. -/
public theorem ball_sinc_integral_three_le_exp :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint := integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  have hsplit (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      ∫ t in Set.Ioi a, |Real.sinc t| ^ (3 : ℝ) =
        (∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ)) +
        (∫ t in Set.Ioi b, |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set fun _ ht => ha.trans_lt ht.left)
      (hint.mono_set (Set.Ioi_subset_Ioi (ha.trans hab))),
      Set.Ioc_union_Ioi_eq_Ioi hab]
  rw [integral_abs_sinc_rpow_eq_two_mul_Ioi (p := 3) (by norm_num),
    show (1 / Real.pi) * (2 * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ (3 : ℝ)) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ (3 : ℝ) by ring,
    hsplit 0 Real.pi le_rfl hpi.le, hsplit Real.pi (2 * Real.pi) hpi.le (by linarith),
    mul_add, mul_add]
  have hexp : (299 / 384 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have hb := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
    norm_num [Nat.factorial] at hb
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
    linarith [(abs_le.mp hb).2]
  linarith [integral_Ioc_zero_pi_abs_sinc_cube_le, integral_Ioc_pi_two_pi_abs_sinc_cube_le,
    integral_Ioi_two_pi_abs_sinc_cube_le]

private theorem ball_sinc_integral_le_of_between_two_three {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  set θ : ℝ := p - 2
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  set r : ℝ := (1 - θ)⁻¹
  set q : ℝ := θ⁻¹
  have hrq : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩, ?_⟩
    simp only [r, q, inv_inv]
    ring
  set f : ℝ → ℝ := fun t => |Real.sinc t| ^ (2 * (1 - θ))
  set g : ℝ → ℝ := fun t => |Real.sinc t| ^ (3 * θ)
  have hprod (t : ℝ) : |Real.sinc t| ^ p = f t * g t := by
    by_cases h0 : |Real.sinc t| = 0
    · simp [f, g, h0, Real.zero_rpow (by linarith : p ≠ 0),
        Real.zero_rpow (by nlinarith : 2 * (1 - θ) ≠ 0),
        Real.zero_rpow (by nlinarith : 3 * θ ≠ 0)]
    · have hpos : 0 < |Real.sinc t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      simp only [f, g, ← Real.rpow_add hpos]
      congr 1
      simp only [θ]
      ring
  have hfp (t : ℝ) : f t ^ r = |Real.sinc t| ^ (2 : ℝ) := by
    simp only [f, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    simp only [r]
    field_simp [show 1 - θ ≠ 0 by linarith]
  have hgq (t : ℝ) : g t ^ q = |Real.sinc t| ^ (3 : ℝ) := by
    simp only [g, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    simp only [q]
    field_simp [hθ0.ne']
  have hmem {s α β : ℝ} (hs : 0 < s) (hα : 1 < α) (hβ : 0 < β)
      (hpow : ∀ t : ℝ, (|Real.sinc t| ^ β) ^ s = |Real.sinc t| ^ α) :
      MemLp (fun t : ℝ => |Real.sinc t| ^ β) (ENNReal.ofReal s) volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hs).ne',
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hs).ne'
        ENNReal.ofReal_ne_top (continuous_abs_sinc_rpow hβ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hs.le]
    have heq : (fun t : ℝ => ‖|Real.sinc t| ^ β‖ₑ ^ s) = fun t : ℝ => ‖|Real.sinc t| ^ α‖ₑ :=
      funext fun t => by
        rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le, hpow t]
    rw [heq]
    exact (integrable_abs_sinc_rpow hα).hasFiniteIntegral
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (f := f) (g := g) hrq
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (hmem (inv_pos.mpr (by linarith)) (by norm_num) (by nlinarith) hfp)
    (hmem (inv_pos.mpr hθ0) (by norm_num) (by nlinarith) hgq)
  simp_rw [← hprod, hfp, hgq] at hholder
  rw [show (1 : ℝ) / r = 1 - θ by simp [r], show (1 : ℝ) / q = θ by simp [q]] at hholder
  have hpi : 0 < Real.pi := Real.pi_pos
  have hI2 : ∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ) = Real.pi := by
    have hfull := integral_sinc_sq
    rw [show (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t => (Real.sinc t) ^ 2 from
      funext fun _ => by simp]
    field_simp [hpi.ne'] at hfull
    linarith
  have hI3 : ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.pi * Real.exp (-(1 / 4 : ℝ)) := by
    simpa [one_div, inv_mul_le_iff₀ hpi] using ball_sinc_integral_three_le_exp
  have hstep : (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.exp (-(θ / 4)) := by
    calc (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p
        ≤ (1 / Real.pi) * ((∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ)) ^ (1 - θ) *
            (∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ)) ^ θ) := by gcongr
      _ ≤ (1 / Real.pi) * (Real.pi ^ (1 - θ) * (Real.pi * Real.exp (-(1 / 4 : ℝ))) ^ θ) := by
          rw [hI2]
          gcongr
      _ = Real.exp (-(θ / 4)) := by real_log
  refine hstep.trans ?_
  have hlin : p / 2 ≤ Real.exp (θ / 2) := by
    have h := Real.add_one_le_exp (θ / 2)
    have hrew : θ / 2 + 1 = p / 2 := by
      simp only [θ]
      ring
    linarith
  real_log [hlin]

/-- Keith Ball's sharp `L^p` sinc integral inequality [Ball1986] (Proc. Amer. Math. Soc.
97(3):465–473; exact lemma/page locator unverified against the journal PDF): for all `p ≥ 2`,
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p)`, where `Real.sinc t = sin t / t`.
Equality holds at `p = 2` (`integral_sinc_sq`). -/
public theorem ball_sinc_integral_le {p : ℝ} (hp : 2 ≤ p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [show (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t => (Real.sinc t) ^ 2 from
        funext fun _ => by simp,
      integral_sinc_sq]
    norm_num
  · by_cases hp3 : p < 3
    · exact ball_sinc_integral_le_of_between_two_three hp2 hp3
    · exact ball_sinc_integral_le_of_three_le (not_lt.mp hp3)

/-- Scaled Keith Ball inequality for `t ↦ |Real.sinc (c * t)| ^ p`:
for `c ≠ 0` and `p ≥ 2`,
`∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c|`. -/
public theorem integral_abs_sinc_mul_rpow_le {c p : ℝ} (hc : c ≠ 0) (hp : 2 ≤ p) :
    ∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c| := by
  rw [Measure.integral_comp_mul_left (fun u : ℝ => |Real.sinc u| ^ p) c, smul_eq_mul, abs_inv]
  have hint : ∫ u : ℝ, |Real.sinc u| ^ p ≤ Real.pi * Real.sqrt (2 / p) := by
    simpa [one_div, inv_mul_le_iff₀ Real.pi_pos] using ball_sinc_integral_le hp
  calc |c|⁻¹ * ∫ u : ℝ, |Real.sinc u| ^ p
      ≤ |c|⁻¹ * (Real.pi * Real.sqrt (2 / p)) := by gcongr
    _ = Real.pi * Real.sqrt (2 / p) / |c| := by ring

end Cslib.Probability.AntiConcentration.BallSincIntegral
