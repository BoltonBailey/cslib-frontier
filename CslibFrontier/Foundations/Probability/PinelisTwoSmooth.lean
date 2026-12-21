/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinelis (1994) 2-uniform smoothness of `L^q` spaces (`q ≥ 2`)

This module establishes the 2-uniform smoothness inequality for real-valued `L^q` spaces with
`q ≥ 2`, following [Pinelis1994] (*Ann. Probab.* 22(4), 1679–1706, Section 2: `(2.2)` and
Proposition 2.1, p. 1680; `(2.3)`, p. 1681; together with the one-step Taylor increment argument
of Proposition 2.5, p. 1683; cross-checked against `arXiv:1208.2200v2`): for `f, g ∈ L^q(μ)`
satisfying the first-order orthogonality condition
`∫ x, |f x| ^ (q - 2) * f x * g x ∂μ = 0`,

`‖f + g‖_q ^ 2 ≤ ‖f‖_q ^ 2 + (q - 1) * ‖g‖_q ^ 2`,

and in unconditional symmetric `(2.1)` form
(`eLpNorm_add_sq_add_sub_sq_le_pinelis`, Proposition 2.1):

`‖f + g‖_q ^ 2 + ‖f - g‖_q ^ 2 ≤ 2 * ‖f‖_q ^ 2 + 2 * (q - 1) * ‖g‖_q ^ 2`.

This asymmetric form sharpens `(2.1)` (`‖x + y‖² + ‖x - y‖² ≤ 2‖x‖² + 2D²‖y‖²`, p. 1680) for
`D = √(q - 1)` by replacing symmetry with vanishing first derivative at `t = 0` along
`t ↦ ‖f + t g‖_q ^ 2` (as in Proposition 2.5). From this master inequality we derive:

* `Cslib.ForMathlib.Probability.eLpNorm_const_add_sq_le_pinelis`: adding a mean-zero `L^q` random
  variable to a constant on a probability space.
* `Cslib.ForMathlib.Probability.eLpNorm_add_sq_le_pinelis_of_condExp_eq_zero`: martingale-difference
  step `μ[g | m] =ᵐ[μ] 0` with `f` strongly `m`-measurable on a finite measure space.
* `Cslib.ForMathlib.Probability.eLpNorm_add_sq_le_pinelis`: independent pair `f ⟂ᵢ[P] g` with
  `∫ ω, g ω ∂P = 0`.
* `Cslib.ForMathlib.Probability.eLpNorm_sum_sq_le_pinelis`: finite sum of mutually independent
  mean-zero `L^q` random variables, giving `‖∑ i ∈ s, X i‖_q ^ 2 ≤ (q - 1) * ∑ i ∈ s, ‖X i‖_q ^ 2`.

## Main results

* `Cslib.ForMathlib.Probability.eLpNorm_add_sq_add_sub_sq_le_pinelis`
* `Cslib.ForMathlib.Probability.eLpNorm_add_sq_le_pinelis_of_integral_eq_zero`
* `Cslib.ForMathlib.Probability.eLpNorm_const_add_sq_le_pinelis`
* `Cslib.ForMathlib.Probability.eLpNorm_add_sq_le_pinelis_of_condExp_eq_zero`
* `Cslib.ForMathlib.Probability.eLpNorm_add_sq_le_pinelis`
* `Cslib.ForMathlib.Probability.eLpNorm_sum_sq_le_pinelis`

## References

* [I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*][Pinelis1994],
  *The Annals of Probability* 22(4), 1679–1706 (1994), Section 2 (`(2.1)`–`(2.2)` and
  Proposition 2.1, p. 1680; `(2.3)` and Remark, p. 1681; Proposition 2.5, p. 1683;
  cross-checked against `arXiv:1208.2200v2`)
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal Topology

namespace Cslib.ForMathlib.Probability

/-! ### Real power derivative helpers -/

/-- Derivative of `y ↦ |y| ^ r` at `x` for `1 < r`. -/
private lemma hasDerivAt_abs_rpow (x : ℝ) {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun y : ℝ => |y| ^ r) (r * |x| ^ (r - 2) * x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : (fun y : ℝ => |y| ^ r) =ᶠ[𝓝 x] fun y => (-y) ^ r := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have hd := (Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr hx).ne')).comp x hneg
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq h_ev
    rw [abs_of_neg hx, show r - 1 = (r - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hx),
      Real.rpow_one]
    ring
  · simp only [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have ht : Filter.Tendsto (fun t : ℝ => |t| ^ (r - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ => |t| ^ (r - 1)) 0 :=
        (continuous_abs.rpow_const (fun _ => Or.inr hr1.le)).continuousAt
      simpa [Real.zero_rpow hr1.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine (tendsto_zero_iff_norm_tendsto_zero.mpr ?_).mono_left le_rfl
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht_ne : t ≠ 0 := ht0
    simp only [smul_eq_mul, zero_add, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [Real.zero_rpow (by linarith), sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), ← Real.rpow_neg_one |t|,
      ← Real.rpow_add (abs_pos.mpr ht_ne), show r - 1 = -1 + r by ring]
  · have h_ev : (fun y : ℝ => |y| ^ r) =ᶠ[𝓝 x] fun y => y ^ r := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx.ne')
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq h_ev
    rw [abs_of_pos hx, show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
    ring

/-- Derivative of `y ↦ |y| ^ r * y` at `x` for `0 < r`. -/
private lemma hasDerivAt_abs_rpow_mul (x : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ => |y| ^ r * y) ((r + 1) * |x| ^ r) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : (fun y : ℝ => |y| ^ r * y) =ᶠ[𝓝 x] fun y => -((-y) ^ (r + 1)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy, Real.rpow_add (neg_pos.mpr hy), Real.rpow_one]
      ring
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have hd := ((Real.hasDerivAt_rpow_const (p := r + 1)
      (Or.inl (neg_pos.mpr hx).ne')).comp x hneg).neg
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq h_ev
    rw [abs_of_neg hx, add_sub_cancel_right]
    ring
  · simp only [abs_zero, Real.zero_rpow hr.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht : Filter.Tendsto (fun t : ℝ => |t| ^ r) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ => |t| ^ r) 0 :=
        (continuous_abs.rpow_const (fun _ => Or.inr hr.le)).continuousAt
      simpa [Real.zero_rpow hr.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht_ne : t ≠ 0 := ht0
    rw [smul_eq_mul, zero_add, sub_zero, mul_comm (|t| ^ r) t, inv_mul_cancel_left₀ ht_ne]
  · have h_ev : (fun y : ℝ => |y| ^ r * y) =ᶠ[𝓝 x] fun y => y ^ (r + 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy, Real.rpow_add hy, Real.rpow_one]
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := r + 1) (Or.inl hx.ne')
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq h_ev
    rw [abs_of_pos hx, add_sub_cancel_right]

/-! ### Differentiability and convexity along `t ↦ ‖f + t g‖_q^2` -/

/-- Dominating envelope `(|f| + R |g|) ^ q` is integrable whenever `f, g ∈ L^q(μ)`. -/
private lemma pinelis_integrable_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x => (|f x| + R * |g x|) ^ q) μ := by
  have hmem : MemLp (fun x => |f x| + R * |g x|) (ENNReal.ofReal q) μ :=
    hf.norm.add (hg.norm.const_smul R)
  have hint := hmem.integrable_norm_rpow (by simp [hq]) ENNReal.ofReal_ne_top
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ |f x| + R * |g x| := by positivity
  simp [Real.norm_eq_abs, abs_of_nonneg hnn, ENNReal.toReal_ofReal hq.le]

/-- If `∫ |f + t * g| ^ q = 0` for `0 < q` and `f, g ∈ L^q(μ)`, then `f + t • g = 0` a.e. -/
private lemma pinelis_integral_abs_add_eq_zero_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) (t : ℝ)
    (h0 : ∫ x, |f x + t * g x| ^ q ∂μ = 0) :
    (fun x => f x + t * g x) =ᵐ[μ] 0 := by
  have h_int : Integrable (fun x => |f x + t * g x| ^ q) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      (hf.add (hg.const_smul t)).integrable_norm_rpow (by simp [hq]) ENNReal.ofReal_ne_top
  have h_nn : 0 ≤ᵐ[μ] fun x => |f x + t * g x| ^ q :=
    Filter.Eventually.of_forall fun x => by positivity
  have h_ae0 : (fun x => |f x + t * g x| ^ q) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_nn h_int).mp h0
  filter_upwards [h_ae0] with x hx
  simp only [Pi.zero_apply] at hx ⊢
  by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hx

/-- Strict positivity of `∫ |f + t g|^q ∂μ` along all `t : ℝ` when `f ≠ 0` in `L^q` and
`∫ |f|^(q - 2) f g = 0`. -/
private lemma pinelis_h_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (horth : ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ = 0)
    (hf_pos : 0 < ∫ x, |f x| ^ q ∂μ) (t : ℝ) :
    0 < ∫ x, |f x + t * g x| ^ q ∂μ := by
  have hq_pos : 0 < q := by linarith
  have h_nn : 0 ≤ ∫ x, |f x + t * g x| ^ q ∂μ := integral_nonneg fun _ => by positivity
  by_contra h_le
  push Not at h_le
  have h_aff0 : (fun x => f x + t * g x) =ᵐ[μ] 0 :=
    pinelis_integral_abs_add_eq_zero_ae hq_pos hf hg t (le_antisymm h_le h_nn)
  have ht_ne : t ≠ 0 := by
    rintro rfl
    have hf0 : f =ᵐ[μ] 0 := by simpa using h_aff0
    have hfint0 : ∫ x, |f x| ^ q ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf0] with x hx
      simp [hx, Real.zero_rpow hq_pos.ne']
    linarith
  have hfg_ae : (fun x => |f x| ^ (q - 2) * f x * g x) =ᵐ[μ]
      fun x => (-t⁻¹) * |f x| ^ q := by
    filter_upwards [h_aff0] with x hx
    have hgx : g x = -t⁻¹ * f x := by
      have : t * g x = -f x := eq_neg_of_add_eq_zero_right hx
      calc g x = t⁻¹ * (t * g x) := (inv_mul_cancel_left₀ ht_ne _).symm
        _ = -t⁻¹ * f x := by rw [this]; ring
    rw [hgx]
    by_cases hfx : f x = 0
    · simp [hfx, Real.zero_rpow hq_pos.ne']
    · have hsq : f x * f x = |f x| ^ (2 : ℝ) := by rw [← sq, Real.rpow_two, sq_abs]
      calc |f x| ^ (q - 2) * f x * (-t⁻¹ * f x)
          = (-t⁻¹) * (|f x| ^ (q - 2) * (f x * f x)) := by ring
        _ = (-t⁻¹) * (|f x| ^ (q - 2) * |f x| ^ (2 : ℝ)) := by rw [hsq]
        _ = (-t⁻¹) * |f x| ^ q := by
            rw [← Real.rpow_add (abs_pos.mpr hfx), sub_add_cancel]
  have hint_eq : ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ = (-t⁻¹) * ∫ x, |f x| ^ q ∂μ := by
    rw [integral_congr_ae hfg_ae, integral_const_mul]
  rw [horth] at hint_eq
  exact absurd hint_eq.symm (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ht_ne)) hf_pos.ne')

/-- Pointwise envelope bounds for `|a + t b|` and `|b|` when `|t| ≤ R` and `1 ≤ R`. -/
private lemma pinelis_envelope_bounds (a b : ℝ) {t R : ℝ} (ht : |t| ≤ R) (hR : 1 ≤ R) :
    |a + t * b| ≤ |a| + R * |b| ∧ |b| ≤ |a| + R * |b| := by
  refine ⟨?_, by nlinarith [abs_nonneg a, abs_nonneg b]⟩
  calc |a + t * b| ≤ |a| + |t * b| := abs_add_le _ _
    _ = |a| + |t| * |b| := by rw [abs_mul]
    _ ≤ |a| + R * |b| := by gcongr

/-- First derivative of `t ↦ ∫ |f + t g|^q ∂μ` by dominated differentiation. -/
private lemma pinelis_hasDerivAt_first {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) (t₀ : ℝ) :
    Integrable (fun x => q * |f x + t₀ * g x| ^ (q - 2) * (f x + t₀ * g x) * g x) μ ∧
      HasDerivAt (fun t => ∫ x, |f x + t * g x| ^ q ∂μ)
        (∫ x, q * |f x + t₀ * g x| ^ (q - 2) * (f x + t₀ * g x) * g x ∂μ) t₀ := by
  have hq_pos : 0 < q := by linarith
  set F0 : ℝ → Ω → ℝ := fun t x => |f x + t * g x| ^ q
  set F1 : ℝ → Ω → ℝ := fun t x => q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x
  have hF0_int (t : ℝ) : Integrable (F0 t) μ := by
    simpa [F0, Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
      (hf.add (hg.const_smul t)).integrable_norm_rpow (by simp [hq_pos]) ENNReal.ofReal_ne_top
  have hF1_meas (t : ℝ) : AEStronglyMeasurable (F1 t) μ := by
    have hae : AEMeasurable (fun x => f x + t * g x) μ :=
      hf.aestronglyMeasurable.aemeasurable.add (hg.aestronglyMeasurable.aemeasurable.const_mul t)
    have hae_abs : AEMeasurable (fun x => |f x + t * g x|) μ :=
      continuous_abs.measurable.comp_aemeasurable hae
    exact (((aemeasurable_const.mul (hae_abs.pow_const (q - 2))).mul hae).mul
      hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  set R : ℝ := |t₀| + 1
  have hR1 : 1 ≤ R := by simp [R, abs_nonneg]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
    (Filter.Eventually.of_forall fun t => (hF0_int t).aestronglyMeasurable)
    (hF0_int t₀) (hF1_meas t₀) (Filter.Eventually.of_forall fun x t ht => ?_)
    ((pinelis_integrable_envelope hq_pos (R := R) (by linarith) hf hg).const_mul q)
    (Filter.Eventually.of_forall fun x t _ => ?_)
  · have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1, neg_abs_le t₀],
      by linarith [ht.2, le_abs_self t₀]⟩
    obtain ⟨hu, hg_le⟩ := pinelis_envelope_bounds (f x) (g x) htR hR1
    have hnorm : ‖F1 t x‖ = q * |f x + t * g x| ^ (q - 1) * |g x| := by
      simp only [F1, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_pos.le,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hrp : |f x + t * g x| ^ (q - 2) * |f x + t * g x| = |f x + t * g x| ^ (q - 1) := by
        rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith)]
        ring_nf
      rw [mul_assoc q (|f x + t * g x| ^ (q - 2)), hrp]
    rw [hnorm]
    have hq1_nn : 0 ≤ q - 1 := by linarith
    calc q * |f x + t * g x| ^ (q - 1) * |g x|
        ≤ q * (|f x| + R * |g x|) ^ (q - 1) * (|f x| + R * |g x|) := by gcongr
      _ = q * (|f x| + R * |g x|) ^ q := by
          rw [mul_assoc, ← Real.rpow_add_one' (by positivity) (by linarith)]
          ring_nf
  · have hlin : HasDerivAt (fun s : ℝ => f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    exact (hasDerivAt_abs_rpow (f x + t * g x) (by linarith : 1 < q)).comp t hlin

/-- Second derivative of `t ↦ ∫ |f + t g|^q ∂μ` by dominated differentiation. -/
private lemma pinelis_hasDerivAt_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) (t₀ : ℝ) :
    Integrable (fun x => q * (q - 1) * |f x + t₀ * g x| ^ (q - 2) * g x ^ 2) μ ∧
      HasDerivAt (fun t => ∫ x, q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x ∂μ)
        (∫ x, q * (q - 1) * |f x + t₀ * g x| ^ (q - 2) * g x ^ 2 ∂μ) t₀ := by
  have hq_pos : 0 < q := by linarith
  have hq1_nn : 0 ≤ q - 1 := by linarith
  set F1 : ℝ → Ω → ℝ := fun t x => q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x
  set F2 : ℝ → Ω → ℝ := fun t x => q * (q - 1) * |f x + t * g x| ^ (q - 2) * g x ^ 2
  have hF1_int (t : ℝ) : Integrable (F1 t) μ := (pinelis_hasDerivAt_first hq hf hg t).1
  have hF2_meas (t : ℝ) : AEStronglyMeasurable (F2 t) μ := by
    have hae : AEMeasurable (fun x => f x + t * g x) μ :=
      hf.aestronglyMeasurable.aemeasurable.add (hg.aestronglyMeasurable.aemeasurable.const_mul t)
    have hae_abs : AEMeasurable (fun x => |f x + t * g x|) μ :=
      continuous_abs.measurable.comp_aemeasurable hae
    exact ((aemeasurable_const.mul (hae_abs.pow_const (q - 2))).mul
      (hg.aestronglyMeasurable.aemeasurable.pow_const 2)).aestronglyMeasurable
  set R : ℝ := |t₀| + 1
  have hR1 : 1 ≤ R := by simp [R, abs_nonneg]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1))
    (Filter.Eventually.of_forall fun t => (hF1_int t).aestronglyMeasurable)
    (hF1_int t₀) (hF2_meas t₀) (Filter.Eventually.of_forall fun x t ht => ?_)
    ((pinelis_integrable_envelope hq_pos (R := R) (by linarith) hf hg).const_mul (q * (q - 1)))
    (Filter.Eventually.of_forall fun x t _ => ?_)
  · have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1, neg_abs_le t₀],
      by linarith [ht.2, le_abs_self t₀]⟩
    obtain ⟨hu, hg_le⟩ := pinelis_envelope_bounds (f x) (g x) htR hR1
    have hnorm : ‖F2 t x‖ = q * (q - 1) * |f x + t * g x| ^ (q - 2) * |g x| ^ 2 := by
      simp only [F2, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_pos.le,
        abs_of_nonneg hq1_nn, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (sq_nonneg (g x)), sq_abs]
    rw [hnorm]
    have hq2_nn : 0 ≤ q - 2 := by linarith
    calc q * (q - 1) * |f x + t * g x| ^ (q - 2) * |g x| ^ 2
        ≤ q * (q - 1) * (|f x| + R * |g x|) ^ (q - 2) * (|f x| + R * |g x|) ^ 2 := by gcongr
      _ = q * (q - 1) * (|f x| + R * |g x|) ^ q := by
          have hnn : 0 ≤ |f x| + R * |g x| := by positivity
          have h2r : (|f x| + R * |g x|) ^ (2 : ℝ) = (|f x| + R * |g x|) ^ 2 := by norm_num
          rw [mul_assoc, ← h2r, ← Real.rpow_add' hnn (by linarith)]
          ring_nf
  · have hlin : HasDerivAt (fun s : ℝ => f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    have hrp := (hasDerivAt_abs_rpow_mul (f x + t * g x) (by linarith : 0 < q - 2)).comp t hlin
    have hsc := (hrp.const_mul q).mul_const (g x)
    have hfun : (fun s : ℝ => F1 s x) =
        fun s => q * ((fun y => |y| ^ (q - 2) * y) (f x + s * g x)) * g x := by
      ext s; simp only [F1]; ring
    have hval : q * ((q - 2 + 1) * |f x + t * g x| ^ (q - 2) * g x) * g x = F2 t x := by
      simp only [F2]; ring
    rw [hfun, ← hval]
    exact hsc

/-- Hölder bound on `∫ |f + t g|^(q - 2) g^2 ∂μ` for `q > 2`. -/
private lemma pinelis_second_moment_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) (t : ℝ) :
    ∫ x, |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ ≤
      (∫ x, |f x + t * g x| ^ q ∂μ) ^ ((q - 2) / q) *
        (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hq_ne_zero : ENNReal.ofReal q ≠ 0 := by simp [hq_pos]
  have h_conj : Real.HolderConjugate (q / (q - 2)) (q / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div (by linarith)]; linarith, ?_⟩
    field_simp
    ring
  have h_mem1 : MemLp (fun x => |f x + t * g x| ^ (q - 2))
      (ENNReal.ofReal (q / (q - 2))) μ := by
    have hmem := (hf.add (hg.const_smul t)).norm_rpow_div (q := ENNReal.ofReal (q - 2))
      (Or.inl hq_ne_zero) ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_div_of_pos (by linarith)] at hmem
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q - 2)] using hmem
  have h_mem2 : MemLp (fun x => g x ^ 2) (ENNReal.ofReal (q / 2)) μ := by
    have hmem := hg.norm_rpow_div (q := ENNReal.ofReal 2)
      (Or.inl hq_ne_zero) ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_div_of_pos zero_lt_two] at hmem
    simpa [Real.norm_eq_abs, sq_abs] using hmem
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg h_conj
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (Filter.Eventually.of_forall fun x => sq_nonneg (g x)) h_mem1 h_mem2
  have hL1 : ∫ x, (|f x + t * g x| ^ (q - 2)) ^ (q / (q - 2)) ∂μ =
      ∫ x, |f x + t * g x| ^ q ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by linarith)]
  have hL2 : ∫ x, (g x ^ 2) ^ (q / 2) ∂μ = ∫ x, |g x| ^ q ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← sq_abs (g x), ← Real.rpow_natCast |g x| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; norm_num; ring
  have hgnorm : (∫ x, |g x| ^ q ∂μ) ^ (2 / q) = (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hq_ne_zero ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable]
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le]
    have hint_nn : 0 ≤ ∫ x, |g x| ^ q ∂μ := integral_nonneg fun x => by positivity
    rw [← Real.rpow_natCast ((∫ x, |g x| ^ q ∂μ) ^ q⁻¹) 2, ← Real.rpow_mul hint_nn]
    simp [div_eq_mul_inv, mul_comm]
  rw [hL1, hL2] at hi
  simpa [one_div_div, hgnorm] using hi

/-- Second-order Taylor upper bound on `[0, 1]` from `F' 0 = 0` and `F'' ≤ C`. -/
private lemma taylor_quadratic_bound_of_hasDerivAt {F F' F'' : ℝ → ℝ} {C : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : ∀ t, HasDerivAt F' (F'' t) t)
    (h0 : F' 0 = 0) (hC : ∀ t, F'' t ≤ C) :
    F 1 ≤ F 0 + C / 2 := by
  have hH_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, F' t ≤ C * t := by
    have h_anti : Antitone (fun t => F' t - C * t) := by
      refine antitone_of_hasDerivAt_nonpos (f' := fun t => F'' t - C) (fun t => ?_)
        (fun t => sub_nonpos.mpr (hC t))
      have hd := (hF' t).sub ((hasDerivAt_id t).const_mul C)
      have hfun : (fun s => F' s - C * s) = F' - fun y => C * id y := by
        ext y; simp [Pi.sub_apply]
      have hder : F'' t - C * 1 = F'' t - C := by ring
      rw [hfun, ← hder]
      exact hd
    intro t ht
    have h0' := h_anti ht.1
    simp only [h0, mul_zero, sub_zero] at h0'
    linarith
  have h_anti : AntitoneOn (fun t => F t - (C / 2) * t ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun t => F' t - C * t) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt).continuousOn.sub
        (continuous_const.mul (continuous_pow 2)).continuousOn
    · intro t _
      have hd2 : HasDerivAt (fun s : ℝ => (C / 2) * s ^ 2) (C * t) t := by
        have hfun : (fun s : ℝ => (C / 2) * s ^ 2) =
            fun y : ℝ => (C / 2) * (id * id : ℝ → ℝ) y := by
          ext s; simp only [Pi.mul_apply, id_eq, sq]
        rw [hfun]
        exact (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (C / 2)).congr_deriv
          (by simp only [id_eq]; ring)
      exact ((hF t).sub hd2).hasDerivWithinAt
    · intro t ht
      exact sub_nonpos.mpr (hH_le t (interior_subset ht))
  have h01 := h_anti (by simp) (by simp) zero_le_one
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h01
  linarith

/-- `‖u‖_q ^ 2 = (∫ |u|^q) ^ (2 / q)` for `0 < q`. -/
private lemma toReal_eLpNorm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) {u : Ω → ℝ} (hu : AEStronglyMeasurable u μ) :
    (eLpNorm u (ENNReal.ofReal q) μ).toReal ^ 2 = (∫ x, |u x| ^ q ∂μ) ^ (2 / q) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by simp [hq]) ENNReal.ofReal_ne_top hu]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le]
  have hint_nn : 0 ≤ ∫ x, |u x| ^ q ∂μ := integral_nonneg fun x => by positivity
  rw [← Real.rpow_natCast ((∫ x, |u x| ^ q ∂μ) ^ q⁻¹) 2, ← Real.rpow_mul hint_nn]
  simp [div_eq_mul_inv, mul_comm]

/-- `‖u‖_2 ^ 2 = ∫ u ^ 2` for `u ∈ L^2(μ)`. -/
private lemma eLpNorm_two_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  have hq2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [← hq2, toReal_eLpNorm_sq_eq zero_lt_two hu.aestronglyMeasurable]
  simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_two, sq_abs]

/-- Pythagorean identity in `L^2(μ)`: `‖f + g‖_2 ^ 2 = ‖f‖_2 ^ 2 + ‖g‖_2 ^ 2` when `∫ f * g = 0`. -/
private lemma eLpNorm_two_add_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfg0 : ∫ x, f x * g x ∂μ = 0) :
    (eLpNorm (f + g) 2 μ).toReal ^ 2 =
      (eLpNorm f 2 μ).toReal ^ 2 + (eLpNorm g 2 μ).toReal ^ 2 := by
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow two_ne_zero
  have hg2 : Integrable (fun x => g x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow two_ne_zero
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hexpand : ∫ x, (f + g) x ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ + ∫ x, g x ^ 2 ∂μ := by
    have heq : (fun x => (f + g) x ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq, integral_add (f := fun x => f x ^ 2 + 2 * (f x * g x))
      (hf2.add (hfg.const_mul 2)) hg2, integral_add hf2 (hfg.const_mul 2),
      integral_const_mul, hfg0, mul_zero, add_zero]
  rw [eLpNorm_two_sq_eq_integral (hf.add hg), eLpNorm_two_sq_eq_integral hf,
    eLpNorm_two_sq_eq_integral hg, hexpand]

/-- Second-derivative convexity and Hölder bound along `t ↦ (∫ |f + t g|^q) ^ (2 / q)`. -/
private lemma pinelis_second_deriv_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hh_pos : ∀ t, 0 < ∫ x, |f x + t * g x| ^ q ∂μ) (t : ℝ) :
    let h := ∫ x, |f x + t * g x| ^ q ∂μ
    let h' := ∫ x, q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x ∂μ
    let h'' := ∫ x, q * (q - 1) * |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ
    (2 / q) * ((2 / q - 1) * h ^ (2 / q - 2) * h') * h' + (2 / q) * h ^ (2 / q - 1) * h'' ≤
      2 * (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  intro h h' h''
  have hq_pos : 0 < q := by linarith
  have hht_pos : 0 < h := hh_pos t
  have ht1 : (2 / q) * ((2 / q - 1) * h ^ (2 / q - 2) * h') * h' ≤ 0 := by
    have h2q_neg : 2 / q - 1 < 0 := by rw [sub_lt_zero, div_lt_one hq_pos]; exact hq
    have hpow_nn : 0 ≤ h ^ (2 / q - 2) := Real.rpow_nonneg hht_pos.le _
    have h12 : (2 / q) * (2 / q - 1) ≤ 0 := by nlinarith [show (0 : ℝ) ≤ 2 / q by positivity]
    rw [show (2 / q) * ((2 / q - 1) * h ^ (2 / q - 2) * h') * h' =
      (2 / q) * (2 / q - 1) * h ^ (2 / q - 2) * (h' * h') by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h12 hpow_nn)
      (mul_self_nonneg h')
  have hh''_eq : h'' = q * (q - 1) * ∫ x, |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ := by
    simp only [h'', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hpow_cancel : h ^ (2 / q - 1) * h ^ ((q - 2) / q) = 1 := by
    rw [← Real.rpow_add hht_pos, show (2 / q - 1) + (q - 2) / q = 0 by field_simp; ring,
      Real.rpow_zero]
  have hholder := pinelis_second_moment_holder hq hf hg t
  have hpow_nn : 0 ≤ h ^ (2 / q - 1) := Real.rpow_nonneg hht_pos.le _
  have hq1_nn : 0 ≤ q - 1 := by linarith
  have hmain : (2 / q) * h ^ (2 / q - 1) * h'' ≤
      2 * (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
    rw [hh''_eq]
    calc (2 / q) * h ^ (2 / q - 1) *
          (q * (q - 1) * ∫ x, |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ)
        = 2 * (q - 1) * (h ^ (2 / q - 1) *
            ∫ x, |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ) := by field_simp
      _ ≤ 2 * (q - 1) * (h ^ (2 / q - 1) *
            (h ^ ((q - 2) / q) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2)) := by gcongr
      _ = 2 * (q - 1) * ((h ^ (2 / q - 1) * h ^ ((q - 2) / q)) *
            (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2) := by ring
      _ = 2 * (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
          rw [hpow_cancel, one_mul]
  linarith

/-- First and second derivatives of `t ↦ (∫ |f + t g|^q) ^ (2 / q)` when positive everywhere. -/
private lemma pinelis_F_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hh_pos : ∀ t, 0 < ∫ x, |f x + t * g x| ^ q ∂μ) :
    let h : ℝ → ℝ := fun t => ∫ x, |f x + t * g x| ^ q ∂μ
    let h' : ℝ → ℝ := fun t => ∫ x, q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x ∂μ
    let h'' : ℝ → ℝ := fun t => ∫ x, q * (q - 1) * |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ
    let F : ℝ → ℝ := fun t => h t ^ (2 / q)
    let F' : ℝ → ℝ := fun t => (2 / q) * h t ^ (2 / q - 1) * h' t
    let F'' : ℝ → ℝ := fun t =>
      (2 / q) * ((2 / q - 1) * h t ^ (2 / q - 2) * h' t) * h' t +
        (2 / q) * h t ^ (2 / q - 1) * h'' t
    (∀ t, HasDerivAt F (F' t) t) ∧ (∀ t, HasDerivAt F' (F'' t) t) := by
  intro h h' h'' F F' F''
  have hh1 : ∀ t, HasDerivAt h (h' t) t := fun t => (pinelis_hasDerivAt_first hq hf hg t).2
  have hh2 : ∀ t, HasDerivAt h' (h'' t) t := fun t => (pinelis_hasDerivAt_second hq hf hg t).2
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h0 := (Real.hasDerivAt_rpow_const (p := 2 / q) (x := h t)
      (Or.inl (hh_pos t).ne')).comp t (hh1 t)
    have hfunF : (fun x : ℝ => x ^ (2 / q)) ∘ h = F := by ext y; rfl
    rw [hfunF] at h0
    exact h0.congr_deriv (by ring)
  have hd1 := ((Real.hasDerivAt_rpow_const (p := 2 / q - 1)
    (Or.inl (hh_pos t).ne')).comp t (hh1 t)).const_mul (2 / q)
  have hfun : F' = (fun y => 2 / q * ((fun x => x ^ (2 / q - 1)) ∘ h) y) * h' := by ext y; rfl
  have hder : 2 / q * ((2 / q - 1) * h t ^ (2 / q - 1 - 1) * h' t) * h' t +
      2 / q * ((fun x => x ^ (2 / q - 1)) ∘ h) t * h'' t = F'' t := by
    dsimp only [F'', Function.comp_apply]
    rw [show 2 / q - 1 - 1 = 2 / q - 2 by ring]
  rw [hfun, ← hder]
  exact hd1.mul (hh2 t)

/-- Positive-norm `q > 2` case of Pinelis's 2-uniform smoothness inequality. -/
private lemma eLpNorm_add_sq_le_pinelis_gt_two_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (horth : ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ = 0) (hf_pos : 0 < ∫ x, |f x| ^ q ∂μ) :
    (eLpNorm (f + g) (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 +
        (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hh_pos : ∀ t, 0 < ∫ x, |f x + t * g x| ^ q ∂μ := pinelis_h_pos hq hf hg horth hf_pos
  obtain ⟨hF_deriv, hF'_deriv⟩ := pinelis_F_hasDerivAt hq hf hg hh_pos
  have hF'0 : (2 / q) * (∫ x, |f x + 0 * g x| ^ q ∂μ) ^ (2 / q - 1) *
      (∫ x, q * |f x + 0 * g x| ^ (q - 2) * (f x + 0 * g x) * g x ∂μ) = 0 := by
    have hh'0 : (∫ x, q * |f x + 0 * g x| ^ (q - 2) * (f x + 0 * g x) * g x ∂μ) =
        q * ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ := by
      simp only [zero_mul, add_zero, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hh'0, horth, mul_zero, mul_zero]
  have hbound := taylor_quadratic_bound_of_hasDerivAt hF_deriv hF'_deriv hF'0
    (pinelis_second_deriv_le hq hf hg hh_pos)
  rw [toReal_eLpNorm_sq_eq hq_pos hf.aestronglyMeasurable,
    toReal_eLpNorm_sq_eq hq_pos (hf.add hg).aestronglyMeasurable]
  simp only [one_mul, zero_mul, add_zero] at hbound
  simpa only [Pi.add_apply] using hbound.trans_eq (by ring)

/-- Symmetric `(2, √(q - 1))`-smoothness for `L^q` (`q > 2`) when `f + t • g ≠ 0` everywhere. -/
private lemma eLpNorm_add_sq_add_sub_sq_gt_two_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 < q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hh_pos : ∀ t, 0 < ∫ x, |f x + t * g x| ^ q ∂μ) :
    (eLpNorm (f + g) (ENNReal.ofReal q) μ).toReal ^ 2 +
      (eLpNorm (f - g) (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      2 * (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 +
        2 * (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  have hq_pos : 0 < q := by linarith
  set h : ℝ → ℝ := fun t => ∫ x, |f x + t * g x| ^ q ∂μ
  set h' : ℝ → ℝ := fun t => ∫ x, q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x ∂μ
  set h'' : ℝ → ℝ := fun t => ∫ x, q * (q - 1) * |f x + t * g x| ^ (q - 2) * g x ^ 2 ∂μ
  set F : ℝ → ℝ := fun t => h t ^ (2 / q)
  set F' : ℝ → ℝ := fun t => (2 / q) * h t ^ (2 / q - 1) * h' t
  set F'' : ℝ → ℝ := fun t =>
    (2 / q) * ((2 / q - 1) * h t ^ (2 / q - 2) * h' t) * h' t +
      (2 / q) * h t ^ (2 / q - 1) * h'' t
  obtain ⟨hF_deriv, hF'_deriv⟩ := pinelis_F_hasDerivAt hq hf hg hh_pos
  have hG_deriv : ∀ t, HasDerivAt (fun s => F s + F (-s)) (F' t - F' (-t)) t := fun t => by
    have hneg : HasDerivAt (fun s => F (-s)) (-F' (-t)) t :=
      ((hF_deriv (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    exact ((hF_deriv t).fun_add hneg).congr_deriv (by ring)
  have hG'_deriv : ∀ t, HasDerivAt (fun s => F' s - F' (-s)) (F'' t + F'' (-t)) t := fun t => by
    have hneg : HasDerivAt (fun s => F' (-s)) (-F'' (-t)) t :=
      ((hF'_deriv (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    exact ((hF'_deriv t).fun_sub hneg).congr_deriv (by ring)
  have hC : ∀ t, F'' t + F'' (-t) ≤ 4 * (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 :=
    fun t => by
      linarith [pinelis_second_deriv_le hq hf hg hh_pos t,
        pinelis_second_deriv_le hq hf hg hh_pos (-t)]
  have hbound := taylor_quadratic_bound_of_hasDerivAt hG_deriv hG'_deriv (by simp) hC
  have hF0 : F 0 = (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 := by
    rw [toReal_eLpNorm_sq_eq hq_pos hf.aestronglyMeasurable]; simp [F, h]
  have hF1 : F 1 = (eLpNorm (f + g) (ENNReal.ofReal q) μ).toReal ^ 2 := by
    rw [toReal_eLpNorm_sq_eq hq_pos (hf.add hg).aestronglyMeasurable]; simp [F, h, Pi.add_apply]
  have hFm1 : F (-1) = (eLpNorm (f - g) (ENNReal.ofReal q) μ).toReal ^ 2 := by
    rw [toReal_eLpNorm_sq_eq hq_pos (hf.sub hg).aestronglyMeasurable]
    simp [F, h, Pi.sub_apply, sub_eq_add_neg]
  linarith [hbound, hF0, hF1, hFm1]

/-! ### Main 2-uniform smoothness inequalities -/

/-- **Pinelis's symmetric `(2, √(q - 1))`-uniform smoothness inequality for `L^q` (`q ≥ 2`)**
[Pinelis1994] (*Ann. Probab.* 22(4), `(2.1)` and Proposition 2.1, p. 1680, and `(2.3)`, p. 1681):
for any measure `μ`, exponent `2 ≤ q`, and `f, g ∈ L^q(μ)`,
`‖f + g‖_q ^ 2 + ‖f - g‖_q ^ 2 ≤ 2 * ‖f‖_q ^ 2 + 2 * (q - 1) * ‖g‖_q ^ 2`. -/
theorem eLpNorm_add_sq_add_sub_sq_le_pinelis {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 2 ≤ q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    (eLpNorm (f + g) (ENNReal.ofReal q) μ).toReal ^ 2 +
      (eLpNorm (f - g) (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      2 * (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 +
        2 * (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · have hq2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [hq2] at hf hg ⊢
    have hexp : ∫ x, (f + g) x ^ 2 ∂μ + ∫ x, (f - g) x ^ 2 ∂μ =
        2 * ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, g x ^ 2 ∂μ := by
      rw [← integral_add ((hf.add hg).integrable_sq) ((hf.sub hg).integrable_sq)]
      have heq : (fun x => (f + g) x ^ 2 + (f - g) x ^ 2) = fun x => 2 * f x ^ 2 + 2 * g x ^ 2 := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [heq, integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    rw [eLpNorm_two_sq_eq_integral (hf.add hg), eLpNorm_two_sq_eq_integral (hf.sub hg),
      eLpNorm_two_sq_eq_integral hf, eLpNorm_two_sq_eq_integral hg]
    linarith [hexp]
  · have hq_pos : 0 < q := by linarith
    by_cases hh_pos : ∀ t, 0 < ∫ x, |f x + t * g x| ^ q ∂μ
    · exact eLpNorm_add_sq_add_sub_sq_gt_two_pos hq_lt hf hg hh_pos
    · push Not at hh_pos
      obtain ⟨t, ht⟩ := hh_pos
      have h_aff0 := pinelis_integral_abs_add_eq_zero_ae hq_pos hf hg t
        (le_antisymm ht (integral_nonneg fun _ => by positivity))
      rcases eq_or_ne t 0 with rfl | ht_ne
      · have hf0 : f =ᵐ[μ] 0 := by simpa using h_aff0
        have hadd : f + g =ᵐ[μ] g := by filter_upwards [hf0] with x hx; simp [Pi.add_apply, hx]
        have hsub : f - g =ᵐ[μ] -g := by filter_upwards [hf0] with x hx; simp [Pi.sub_apply, hx]
        rw [eLpNorm_congr_ae hadd, eLpNorm_congr_ae hsub, eLpNorm_neg, eLpNorm_congr_ae hf0,
          eLpNorm_zero, ENNReal.toReal_zero]
        nlinarith [sq_nonneg (eLpNorm g (ENNReal.ofReal q) μ).toReal]
      · have hga : g =ᵐ[μ] (-t⁻¹) • f := by
          filter_upwards [h_aff0] with x hx
          simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
          have : t * g x = -f x := eq_neg_of_add_eq_zero_right hx
          calc g x = t⁻¹ * (t * g x) := (inv_mul_cancel_left₀ ht_ne _).symm
            _ = -t⁻¹ * f x := by rw [this]; ring
        have hadd : f + g =ᵐ[μ] (1 - t⁻¹) • f := by
          filter_upwards [hga] with x hx; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx]; ring
        have hsub : f - g =ᵐ[μ] (1 + t⁻¹) • f := by
          filter_upwards [hga] with x hx; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx]; ring
        rw [eLpNorm_congr_ae hadd, eLpNorm_congr_ae hsub, eLpNorm_congr_ae hga,
          eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_const_smul]
        simp only [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), mul_pow, sq_abs]
        nlinarith [sq_nonneg (eLpNorm f (ENNReal.ofReal q) μ).toReal,
          sq_nonneg (t⁻¹ * (eLpNorm f (ENNReal.ofReal q) μ).toReal)]

/-- **Pinelis's 2-uniform smoothness inequality for `L^q` (`q ≥ 2`) under orthogonality**
[Pinelis1994] (*Ann. Probab.* 22(4), Proposition 2.1, p. 1680, and `(2.3)`, p. 1681, combined
with the Taylor increment step of Proposition 2.5, p. 1683): for any measure `μ`, exponent
`2 ≤ q`, and `f, g ∈ L^q(μ)` satisfying `∫ x, |f x| ^ (q - 2) * f x * g x ∂μ = 0`, we have
`‖f + g‖_q ^ 2 ≤ ‖f‖_q ^ 2 + (q - 1) * ‖g‖_q ^ 2`. -/
theorem eLpNorm_add_sq_le_pinelis_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {q : ℝ} (hq : 2 ≤ q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (horth : ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ = 0) :
    (eLpNorm (f + g) (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 +
        (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · have hq2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [hq2] at hf hg ⊢
    rw [eLpNorm_two_add_sq_eq hf hg (by simpa using horth)]
    linarith
  · have hq_pos : 0 < q := by linarith
    have hf_nn : 0 ≤ ∫ x, |f x| ^ q ∂μ := integral_nonneg fun _ => by positivity
    rcases eq_or_lt_of_le hf_nn with hf0 | hf_pos
    · have hf_int : Integrable (fun x => |f x| ^ q) μ := by
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
          hf.integrable_norm_rpow (by simp [hq_pos]) ENNReal.ofReal_ne_top
      have hf_ae0 : f =ᵐ[μ] 0 := by
        have h_ae : (fun x => |f x| ^ q) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity)
            hf_int).mp hf0.symm
        filter_upwards [h_ae] with x hx
        by_contra hne
        exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hx
      have hfg_ae : f + g =ᵐ[μ] g := by
        filter_upwards [hf_ae0] with x hx; simp [Pi.add_apply, hx]
      rw [eLpNorm_congr_ae hfg_ae, eLpNorm_congr_ae hf_ae0, eLpNorm_zero, ENNReal.toReal_zero,
        zero_pow two_ne_zero, zero_add]
      nlinarith [sq_nonneg (eLpNorm g (ENNReal.ofReal q) μ).toReal]
    · exact eLpNorm_add_sq_le_pinelis_gt_two_pos hq_lt hf hg horth hf_pos

/-- **Pinelis's 2-uniform smoothness inequality for `a + g`** [Pinelis1994]:
for a probability measure `μ`, exponent `2 ≤ q`, constant `a : ℝ`, and `g ∈ L^q(μ)` with
`∫ x, g x ∂μ = 0`, we have
`‖a + g‖_q ^ 2 ≤ a ^ 2 + (q - 1) * ‖g‖_q ^ 2`. -/
theorem eLpNorm_const_add_sq_le_pinelis {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (hq : 2 ≤ q) (a : ℝ)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal q) μ) (hm : ∫ x, g x ∂μ = 0) :
    (eLpNorm (fun x => a + g x) (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      a ^ 2 + (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hconst : MemLp (fun _ : Ω => a) (ENNReal.ofReal q) μ := memLp_const a
  have horth : ∫ x, |a| ^ (q - 2) * a * g x ∂μ = 0 := by
    rw [integral_const_mul, hm, mul_zero]
  have hmain := eLpNorm_add_sq_le_pinelis_of_integral_eq_zero hq hconst hg horth
  have ha_norm : (eLpNorm (fun _ : Ω => a) (ENNReal.ofReal q) μ).toReal ^ 2 = a ^ 2 := by
    rw [toReal_eLpNorm, lpNorm_const (by simp [hq_pos]) (IsProbabilityMeasure.ne_zero μ) a]
    simp
  simpa only [Pi.add_def, ha_norm] using hmain

/-- **Pinelis's 2-uniform smoothness inequality for a martingale-difference step** [Pinelis1994]
(*Ann. Probab.* 22(4), Proposition 2.1, p. 1680, and Proposition 2.5, p. 1683, specialized to
`L^q(μ)`): if `m ≤ m₀` is a sub-σ-algebra on a finite measure space `(Ω, μ)`, `f` is `m`-a.e.
strongly measurable, `f, g ∈ L^q(μ)` with `2 ≤ q`, and `μ[g | m] =ᵐ[μ] 0`, then
`‖f + g‖_q ^ 2 ≤ ‖f‖_q ^ 2 + (q - 1) * ‖g‖_q ^ 2`. -/
theorem eLpNorm_add_sq_le_pinelis_of_condExp_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ] {q : ℝ} (hq : 2 ≤ q) {f g : Ω → ℝ}
    (hf_m : AEStronglyMeasurable[m] f μ)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hcond : μ[g | m] =ᵐ[μ] 0) :
    (eLpNorm (f + g) (ENNReal.ofReal q) μ).toReal ^ 2 ≤
      (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ 2 +
        (q - 1) * (eLpNorm g (ENNReal.ofReal q) μ).toReal ^ 2 := by
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hg_int : Integrable g μ := hg.integrable hq1
  let φ : ℝ → ℝ := fun y => |y| ^ (q - 2) * y
  have hφ_cont : Continuous φ :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).mul continuous_id
  have hφf_m : AEStronglyMeasurable[m] (fun ω => φ (f ω)) μ :=
    hφ_cont.comp_aestronglyMeasurable hf_m
  have hφf_mem : MemLp (fun ω => φ (f ω)) (ENNReal.ofReal (q / (q - 1))) μ := by
    have hmem := hf.norm_rpow_div (q := ENNReal.ofReal (q - 1))
      (Or.inl (by simp [show 0 < q by linarith])) ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_div_of_pos (by linarith)] at hmem
    refine hmem.mono' (hφ_cont.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [φ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [ENNReal.toReal_ofReal (by linarith),
      ← Real.rpow_add_one' (abs_nonneg _) (by linarith : q - 2 + 1 ≠ 0),
      show q - 2 + 1 = q - 1 by ring]
  have h_conj : Real.HolderConjugate (q / (q - 1)) q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div (by linarith)]; linarith, ?_⟩
    field_simp
    ring
  have : ENNReal.HolderConjugate (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) :=
    h_conj.ennrealOfReal
  have hfg_int : Integrable (fun ω => φ (f ω) * g ω) μ := hφf_mem.integrable_mul hg
  have hpulled : μ[(fun ω => φ (f ω) * g ω) | m] =ᵐ[μ] 0 := by
    have h1 := condExp_mul_of_aestronglyMeasurable_left hφf_m hfg_int hg_int
    filter_upwards [h1, hcond] with ω hω1 hω2
    change μ[(fun ω => φ (f ω)) * g | m] ω = 0
    rw [hω1, Pi.mul_apply, hω2, Pi.zero_apply, mul_zero]
  have horth : ∫ ω, |f ω| ^ (q - 2) * f ω * g ω ∂μ = 0 := by
    calc ∫ ω, |f ω| ^ (q - 2) * f ω * g ω ∂μ
        = ∫ ω, μ[(fun ω => φ (f ω) * g ω) | m] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae hpulled
      _ = 0 := MeasureTheory.integral_zero Ω ℝ
  exact eLpNorm_add_sq_le_pinelis_of_integral_eq_zero hq hf hg horth

/-- **Pinelis's 2-uniform smoothness inequality for independent random variables** [Pinelis1994]:
if `f ⟂ᵢ[P] g` with `f, g ∈ L^q(P)`, `2 ≤ q`, and `∫ ω, g ω ∂P = 0`, then
`‖f + g‖_q ^ 2 ≤ ‖f‖_q ^ 2 + (q - 1) * ‖g‖_q ^ 2`. -/
theorem eLpNorm_add_sq_le_pinelis {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 2 ≤ q) {f g : Ω → ℝ} (hind : IndepFun f g P)
    (hf : MemLp f (ENNReal.ofReal q) P) (hg : MemLp g (ENNReal.ofReal q) P)
    (hm : ∫ ω, g ω ∂P = 0) :
    (eLpNorm (f + g) (ENNReal.ofReal q) P).toReal ^ 2 ≤
      (eLpNorm f (ENNReal.ofReal q) P).toReal ^ 2 +
        (q - 1) * (eLpNorm g (ENNReal.ofReal q) P).toReal ^ 2 := by
  let φ : ℝ → ℝ := fun y => |y| ^ (q - 2) * y
  have hφ_cont : Continuous φ :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).mul continuous_id
  have horth : ∫ ω, |f ω| ^ (q - 2) * f ω * g ω ∂P = 0 := by
    have hmul := hind.integral_fun_comp_mul_comp
      hf.aestronglyMeasurable.aemeasurable hg.aestronglyMeasurable.aemeasurable
      hφ_cont.aestronglyMeasurable continuous_id.aestronglyMeasurable
    simpa [φ, hm] using hmul
  exact eLpNorm_add_sq_le_pinelis_of_integral_eq_zero hq hf hg horth

private lemma eLpNorm_sum_sq_le_pinelis_fintype {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℝ} (hq : 2 ≤ q) {Y : κ → Ω → ℝ}
    (h_ind : iIndepFun Y P) (hL : ∀ j, MemLp (Y j) (ENNReal.ofReal q) P)
    (hm : ∀ j, ∫ ω, Y j ω ∂P = 0) (t : Finset κ) :
    (eLpNorm (fun ω => ∑ j ∈ t, Y j ω) (ENNReal.ofReal q) P).toReal ^ 2 ≤
      (q - 1) * ∑ j ∈ t, (eLpNorm (Y j) (ENNReal.ofReal q) P).toReal ^ 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have h_sum_mem : MemLp (fun ω => ∑ k ∈ s, Y k ω) (ENNReal.ofReal q) P :=
      memLp_finsetSum s fun k _ => hL k
    have h_ind_step : IndepFun (fun ω => ∑ k ∈ s, Y k ω) (Y j) P := by
      convert h_ind.indepFun_finsetSum_of_notMem₀
        (fun k => (hL k).aestronglyMeasurable.aemeasurable) hj using 1
      ext ω
      simp only [Finset.sum_apply]
    have hstep := eLpNorm_add_sq_le_pinelis hq h_ind_step h_sum_mem (hL j) (hm j)
    have hstep' : (eLpNorm (fun ω => Y j ω + ∑ k ∈ s, Y k ω) (ENNReal.ofReal q) P).toReal ^ 2 ≤
        (eLpNorm (fun ω => ∑ k ∈ s, Y k ω) (ENNReal.ofReal q) P).toReal ^ 2 +
          (q - 1) * (eLpNorm (Y j) (ENNReal.ofReal q) P).toReal ^ 2 := by
      have h_eq : (fun ω => Y j ω + ∑ k ∈ s, Y k ω) = (fun ω => ∑ k ∈ s, Y k ω) + Y j := by
        ext ω
        simp [Pi.add_apply, add_comm]
      rw [h_eq]
      exact hstep
    linarith [hstep', ih]

/-- **Pinelis's 2-uniform smoothness inequality for finite independent sums** [Pinelis1994]
(*Ann. Probab.* 22(4), Proposition 2.1, p. 1680, and Proposition 2.5, p. 1683, iterated over
independent increments): if `X : ι → Ω → ℝ` are mutually independent with `X i ∈ L^q(P)` and
`∫ ω, X i ω ∂P = 0` for all `i ∈ s`, and `2 ≤ q`, then
`‖∑ i ∈ s, X i‖_q ^ 2 ≤ (q - 1) * ∑ i ∈ s, ‖X i‖_q ^ 2`. -/
theorem eLpNorm_sum_sq_le_pinelis {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 2 ≤ q) (s : Finset ι) {X : ι → Ω → ℝ}
    (h_ind : iIndepFun X P) (hL : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal q) P)
    (hm : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) :
    (eLpNorm (fun ω => ∑ i ∈ s, X i ω) (ENNReal.ofReal q) P).toReal ^ 2 ≤
      (q - 1) * ∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal q) P).toReal ^ 2 := by
  have hmain := eLpNorm_sum_sq_le_pinelis_fintype hq (h_ind.restrict s)
    (fun j => hL j.val j.property) (fun j => hm j.val j.property) Finset.univ
  have hsum_fn : (fun ω => ∑ j ∈ (Finset.univ : Finset s), s.restrict X j ω) =
      fun ω => ∑ i ∈ s, X i ω := by
    ext ω
    simpa [Finset.sum_attach] using (Finset.sum_attach s fun i => X i ω)
  have hsum_rhs : (∑ j ∈ (Finset.univ : Finset s),
      (eLpNorm (s.restrict X j) (ENNReal.ofReal q) P).toReal ^ 2) =
      ∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal q) P).toReal ^ 2 :=
    Finset.sum_attach s fun i => (eLpNorm (X i) (ENNReal.ofReal q) P).toReal ^ 2
  rw [hsum_fn, hsum_rhs] at hmain
  exact hmain

/-! ### Non-vacuity and sharpness witnesses -/

private lemma integral_bool_rademacher (μ : Measure Bool)
    (hμ : μ = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)
    (f : Bool → ℝ) : ∫ b, f b ∂μ = (f true + f false) / 2 := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ]
  simp only [Measure.real_def, add_apply, smul_apply, Measure.dirac_apply,
    Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true, Set.indicator_of_mem,
    Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply, mul_one, mul_zero, add_zero,
    zero_add, smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private example :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let g : Bool → ℝ := fun b => if b then 1 else -1
    (eLpNorm (fun b => (1 : ℝ) + g b) (ENNReal.ofReal 2) μ).toReal ^ 2 =
      1 ^ 2 + (2 - 1) * (eLpNorm g (ENNReal.ofReal 2) μ).toReal ^ 2 := by
  intro μ g
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hg : MemLp g (ENNReal.ofReal 2) μ := MemLp.of_discrete
  have hm : ∫ b, g b ∂μ = 0 := by rw [integral_bool_rademacher μ rfl g]; norm_num [g]
  have h_le := eLpNorm_const_add_sq_le_pinelis (le_refl 2) 1 hg hm
  have h_lhs : (eLpNorm (fun b => (1 : ℝ) + g b) (ENNReal.ofReal 2) μ).toReal ^ 2 = 2 := by
    rw [toReal_eLpNorm_sq_eq zero_lt_two AEStronglyMeasurable.of_discrete,
      integral_bool_rademacher μ rfl]
    norm_num [g]
  have h_rhs : 1 ^ 2 + (2 - 1) * (eLpNorm g (ENNReal.ofReal 2) μ).toReal ^ 2 = 2 := by
    rw [toReal_eLpNorm_sq_eq zero_lt_two AEStronglyMeasurable.of_discrete,
      integral_bool_rademacher μ rfl]
    norm_num [g]
  linarith [h_le]

private example :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let g : Bool → ℝ := fun b => if b then 1 else -1
    (eLpNorm (fun b => (1 : ℝ) + g b) (ENNReal.ofReal 4) μ).toReal ^ 2 ≤
      1 ^ 2 + (4 - 1) * (eLpNorm g (ENNReal.ofReal 4) μ).toReal ^ 2 ∧
      (eLpNorm (fun b => (1 : ℝ) + g b) (ENNReal.ofReal 4) μ).toReal ^ 2 < 4 := by
  intro μ g
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hg : MemLp g (ENNReal.ofReal 4) μ := MemLp.of_discrete
  have hm : ∫ b, g b ∂μ = 0 := by rw [integral_bool_rademacher μ rfl g]; norm_num [g]
  refine ⟨eLpNorm_const_add_sq_le_pinelis (by norm_num) 1 hg hm, ?_⟩
  rw [toReal_eLpNorm_sq_eq (by norm_num) AEStronglyMeasurable.of_discrete,
    integral_bool_rademacher μ rfl]
  have hint : (|(1 : ℝ) + g true| ^ (4 : ℝ) + |(1 : ℝ) + g false| ^ (4 : ℝ)) / 2 = 8 := by
    norm_num [g]
  rw [hint, show (2 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
  norm_num

end Cslib.ForMathlib.Probability
