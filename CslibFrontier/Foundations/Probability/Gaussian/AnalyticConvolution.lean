/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Analysis.Complex.HolomorphicIntegral
import CslibFrontier.Foundations.Probability.Gaussian.PiDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Holomorphic extension and derivative bounds for Gaussian convolutions

Following Section 2.4 (Lemma 2.9, p. 11) of the fourth paper of `anthropics/formal-math`
(*Public-key encryption from GapSVP, classically*, commit `6bb031d7`, ported from
`QL.P04.Prelim.Average`), this module studies the convolution
`u(x) = E[P(x + g)]` of a bounded measurable function `P : (ι → ℝ) → ℝ` with a vector `g` of
independent width-`1` real Gaussian coordinates (variance `(2π)⁻¹`, density `exp(-π y²)`):

* `Cslib.ForMathlib.ProbabilityTheory.gaussianAverage P x`: the real convolution `E[P(x + g)]`.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianAverageC P z`: the entire extension
  `∫ y, P y * exp(-π * ∑ i, (y i - z i) ^ 2)` to `ℂ^ι`.
* `Cslib.ForMathlib.ProbabilityTheory.directionalDeriv j a x v`: the `j`-th directional derivative
  `iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) 0`.

For every a.e. strongly measurable `P` with `∀ y, |P y| ≤ M`, `gaussianAverageC P` is entire
(`Cslib.ForMathlib.ProbabilityTheory.differentiable_gaussianAverageC`), restricts to
`gaussianAverage P` on `ℝ^ι` (`Cslib.ForMathlib.ProbabilityTheory.gaussianAverageC_ofReal`),
satisfies `‖gaussianAverageC P z‖ ≤ M * exp(π * ∑ i, (z i).im ^ 2)`
(`Cslib.ForMathlib.ProbabilityTheory.norm_gaussianAverageC_le`), and makes `gaussianAverage P`
smooth (`C^∞`, `Cslib.ForMathlib.ProbabilityTheory.contDiff_gaussianAverage`) with Cauchy
directional-derivative bound `|∂_v^j u(x)| ≤ M * exp π * j! * ‖v‖₂ ^ j`
(`Cslib.ForMathlib.ProbabilityTheory.abs_directionalDeriv_gaussianAverage_le`). For `M = 1`,
`Real.exp Real.pi < 24` yields the exact constant `24 * j! * ‖v‖₂ ^ j` of Lemma 2.9
(`Cslib.ForMathlib.ProbabilityTheory.abs_directionalDeriv_gaussianAverage_le_24`,
`Cslib.ForMathlib.ProbabilityTheory.gaussianAverage_convolve_holomorphic`).

We also record the first-derivative and Hessian quadratic-form identities for `directionalDeriv`
(`Cslib.ForMathlib.ProbabilityTheory.directionalDeriv_one_eq`,
`Cslib.ForMathlib.ProbabilityTheory.exists_hessian_directionalDeriv_two`) consumed by second-order
Taylor analyses of Gaussian averages.

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.unitWidthGaussian`: centered real Gaussian of width `1`
  (variance `(2π)⁻¹`).
* `Cslib.ForMathlib.ProbabilityTheory.directionalDeriv`: `j`-th iterated derivative along a line
  `x + ξ • v`.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianAverage`: convolution `x ↦ E[P(x + g)]` with
  width-`1` Gaussian.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianAverageC`: holomorphic extension of
  `gaussianAverage` to `ℂ^ι`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.directionalDeriv_smul`,
  `Cslib.ForMathlib.ProbabilityTheory.iteratedDeriv_line`: scaling and translation of directional
  derivatives.
* `Cslib.ForMathlib.ProbabilityTheory.directionalDeriv_one_eq`,
  `Cslib.ForMathlib.ProbabilityTheory.exists_hessian_directionalDeriv_two`: first derivative and
  symmetric Hessian representation of `directionalDeriv 2`.
* `Cslib.ForMathlib.ProbabilityTheory.integral_pi_unitWidthGaussian`: Lebesgue-density formula for
  width-`1` Gaussian expectations.
* `Cslib.ForMathlib.ProbabilityTheory.differentiable_gaussianAverageC`,
  `Cslib.ForMathlib.ProbabilityTheory.measurable_gaussianAverageC`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianAverageC_ofReal`,
  `Cslib.ForMathlib.ProbabilityTheory.norm_gaussianAverageC_le`,
  `Cslib.ForMathlib.ProbabilityTheory.contDiff_gaussianAverage`: analyticity, parametric
  measurability, real restriction, growth, and `C^∞` smoothness.
* `Cslib.ForMathlib.ProbabilityTheory.abs_directionalDeriv_gaussianAverage_le`,
  `Cslib.ForMathlib.ProbabilityTheory.abs_directionalDeriv_gaussianAverage_le_24`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianAverage_convolve_holomorphic`: Lemma 2.9 derivative
  bounds.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology Matrix Real
open scoped NNReal ENNReal

namespace Cslib.ForMathlib.ProbabilityTheory

/-! ### Directional derivatives and Hessian representation -/

/-- The `j`-th directional derivative `∂_v^j a(x)` along the line `ξ ↦ x + ξ • v`. -/
@[expose] def directionalDeriv {V : Type*} [AddCommGroup V] [Module ℝ V] (j : ℕ) (a : V → ℝ)
    (x v : V) : ℝ :=
  iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) 0

section Directional

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {a : V → ℝ} {x v : V} {j : ℕ}

/-- Homogeneity of order `j` for directional derivatives in the direction argument. -/
theorem directionalDeriv_smul (h : ContDiff ℝ j fun ξ : ℝ => a (x + ξ • v)) (c : ℝ) :
    directionalDeriv j a x (c • v) = c ^ j * directionalDeriv j a x v := by
  simpa only [directionalDeriv, smul_smul, mul_comm, Function.comp_def, mul_zero] using
    congrFun (iteratedDeriv_comp_const_mul h c) 0

/-- The `j`-th derivative along the line `ξ ↦ a (x + ξ • v)` at `t` is the directional derivative
at `x + t • v`. -/
theorem iteratedDeriv_line (t : ℝ) :
    iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) t = directionalDeriv j a (x + t • v) v := by
  simpa only [directionalDeriv, add_smul, add_assoc, add_zero] using
    (congrFun (iteratedDeriv_comp_const_add j (fun ξ : ℝ => a (x + ξ • v)) t) 0).symm

private theorem abs_directionalDeriv_le {N : V → ℝ} (h0 : ∀ v, 0 ≤ N v)
    (hz : ∀ v, N v = 0 → v = 0) (hs : ∀ (c : ℝ) v, N (c • v) = |c| * N v) {B : ℝ}
    (hx : j = 0 → |a x| ≤ B)
    (h : ∀ v, N v = 1 → ContDiff ℝ j (fun ξ : ℝ => a (x + ξ • v)) ∧
      |directionalDeriv j a x v| ≤ B) (v : V) :
    |directionalDeriv j a x v| ≤ B * N v ^ j := by
  rcases (h0 v).eq_or_lt with he | hv
  · obtain rfl := hz v he.symm
    rw [← he]
    cases j with
    | zero =>
      simpa only [directionalDeriv, iteratedDeriv_zero, smul_zero, add_zero, pow_zero, mul_one]
        using hx rfl
    | succ j =>
      simp [directionalDeriv, iteratedDeriv_const]
  · obtain ⟨hsmooth, hbound⟩ := h ((N v)⁻¹ • v) (by
      rw [hs, abs_of_pos (inv_pos.2 hv), inv_mul_cancel₀ hv.ne'])
    have hsmul := directionalDeriv_smul hsmooth (N v)
    rw [smul_inv_smul₀ hv.ne'] at hsmul
    rw [hsmul, abs_mul, abs_of_pos (pow_pos hv j), mul_comm]
    gcongr

end Directional

private theorem hasDerivAt_along_real {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x v y : V} {t : ℝ}
    (h : DifferentiableAt ℝ f y) (ht : y = x + t • v := by simp) :
    HasDerivAt (fun ξ : ℝ => f (x + ξ • v)) (fderiv ℝ f y v) t := by
  have hline : HasDerivAt (fun ξ : ℝ => x + ξ • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq t hline ht

/-- For a function differentiable at `x`, the first directional derivative equals `fderiv`. -/
theorem directionalDeriv_one_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) :
    directionalDeriv 1 f x v = fderiv ℝ f x v := by
  simpa only [directionalDeriv, iteratedDeriv_one] using
    (hasDerivAt_along_real (x := x) (v := v) (t := 0) hf).deriv

private theorem clm_eq_sum_single {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : (ι → ℝ) →L[ℝ] W) (v : ι → ℝ) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]

/-- For a function `C²` at `x` on `ι → ℝ`, the second directional derivative at `x` is the
quadratic form of the symmetric Hessian matrix of second partial derivatives. -/
theorem exists_hessian_directionalDeriv_two {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∃ E : Matrix ι ι ℝ, E.IsSymm ∧ ∀ v, directionalDeriv 2 f x v = dotProduct v (E *ᵥ v) := by
  classical
  refine ⟨.of fun i j => fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1),
    .ext fun i j => hf.isSymmSndFDerivAt (by simp) _ _, fun v => ?_⟩
  have hline : Tendsto (fun ξ : ℝ => x + ξ • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (by fun_prop : Continuous fun ξ : ℝ => x + ξ • v).tendsto (0 : ℝ)
  have hfirst : deriv (fun ξ : ℝ => f (x + ξ • v)) =ᶠ[𝓝 0]
      fun ξ => fderiv ℝ f (x + ξ • v) v :=
    (hline.eventually (hf.eventually (by simp))).mono fun t ht =>
      (hasDerivAt_along_real (ht.differentiableAt (by simp)) rfl).deriv
  have hsecond := (hasDerivAt_along_real (x := x) (v := v) (t := 0)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))).clm_apply
    (hasDerivAt_const 0 v)
  rw [directionalDeriv, iteratedDeriv_succ, iteratedDeriv_one, hfirst.deriv_eq, hsecond.deriv]
  rw [map_zero, add_zero, clm_eq_sum_single _ v, clm_eq_sum_single _ v]
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Width-`1` Gaussian convolutions and entire extensions -/

/-- Centered real Gaussian measure of width `1` (variance `(2π)⁻¹`, Lebesgue density
`y ↦ exp(-π y²)`). -/
@[expose] def unitWidthGaussian : Measure ℝ :=
  gaussianReal 0 ((2 * Real.pi)⁻¹).toNNReal

/-- `unitWidthGaussian` is a probability measure. -/
instance : IsProbabilityMeasure unitWidthGaussian :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 _))

/-- The convolution `u(x) = E[P(x + g)]` of `P : (ι → ℝ) → ℝ` with independent width-`1` real
Gaussian coordinates. -/
@[expose] def gaussianAverage {ι : Type*} [Fintype ι] (P : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ g, P (x + g) ∂Measure.pi fun _ => unitWidthGaussian

/-- The entire extension `u(z) = ∫ y, P(y) * exp(-π * ∑ i, (y i - z i)²)` of `gaussianAverage P`
to `ℂ^ι`. -/
@[expose] def gaussianAverageC {ι : Type*} [Fintype ι] (P : (ι → ℝ) → ℝ) (z : ι → ℂ) : ℂ :=
  ∫ y : ι → ℝ, (P y : ℂ) * Complex.exp (-Real.pi * ∑ i, ((y i : ℂ) - z i) ^ 2)

private theorem gaussianPDFReal_unitWidth (y : ℝ) :
    gaussianPDFReal 0 ((2 * Real.pi)⁻¹).toNNReal y = Real.exp (-Real.pi * y ^ 2) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity)]
  dsimp only
  rw [sub_zero, mul_inv_cancel₀ hpi, Real.sqrt_one, inv_one, one_mul]
  congr 1
  field_simp

/-- Expectation of `f (x + g)` against independent width-`1` Gaussians equals the Lebesgue integral
against the shifted Gaussian weight `exp(-π * ∑ i, (y i - x i)²)`. -/
theorem integral_pi_unitWidthGaussian {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    ∫ g, f (x + g) ∂(Measure.pi fun _ => unitWidthGaussian) =
      ∫ y, f y * Real.exp (-Real.pi * ∑ i, (y i - x i) ^ 2) := by
  set v : ℝ≥0 := ((2 * Real.pi)⁻¹).toNNReal
  have hv : v ≠ 0 := by
    intro h
    have hval : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ (by positivity)] at hval
    exact (inv_pos.2 (by positivity : 0 < 2 * Real.pi)).ne' hval
  have hmeas : Measurable (fun g : ι → ℝ =>
      ENNReal.ofReal (Cslib.Probability.gaussProd (fun _ : ι => (0 : ℝ)) v g)) :=
    (Cslib.Probability.measurable_gaussProd _ _).ennreal_ofReal
  have hlt : ∀ᵐ g : ι → ℝ ∂volume,
      ENNReal.ofReal (Cslib.Probability.gaussProd (fun _ : ι => (0 : ℝ)) v g) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [unitWidthGaussian, Cslib.Probability.pi_gaussianReal_eq_withDensity _ hv,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hdens (g : ι → ℝ) :
      (ENNReal.ofReal (Cslib.Probability.gaussProd (fun _ : ι => (0 : ℝ)) v g)).toReal =
        Real.exp (-Real.pi * ∑ i, g i ^ 2) := by
    rw [ENNReal.toReal_ofReal (Cslib.Probability.gaussProd_nonneg _ _ _),
      Cslib.Probability.gaussProd]
    simp only [v, gaussianPDFReal_unitWidth, Finset.mul_sum, Real.exp_sum]
  simp_rw [hdens, smul_eq_mul, mul_comm (Real.exp _)]
  rw [← integral_add_left_eq_self (fun y => f y * Real.exp (-Real.pi * ∑ i, (y i - x i) ^ 2)) x]
  simp only [Pi.add_apply, add_sub_cancel_left]

section AverageBounds

variable {ι : Type*} [Fintype ι] {P : (ι → ℝ) → ℝ}

private theorem norm_complexGaussianWeight (y : ι → ℝ) (z : ι → ℂ) :
    ‖Complex.exp (-Real.pi * ∑ i, ((y i : ℂ) - z i) ^ 2)‖ =
      Real.exp (-Real.pi * ∑ i, (y i - (z i).re) ^ 2) *
        Real.exp (Real.pi * ∑ i, (z i).im ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, sq, Complex.sub_re, Complex.sub_im, zero_sub, neg_mul, mul_neg,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem integrable_exp_neg_mul_sum_sq {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    Integrable fun y : ι → ℝ => Real.exp (-c * ∑ i, (y i - x i) ^ 2) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i t => Real.exp (-c * (t - x i) ^ 2)) fun i =>
    (integrable_exp_neg_mul_sq hc).comp_sub_right (x i)

/-- The holomorphic extension `gaussianAverageC P` is entire on `ℂ^ι` for every bounded a.e.
strongly measurable function `P`. -/
theorem differentiable_gaussianAverageC (hP : AEStronglyMeasurable P volume) {M : ℝ}
    (hbound : ∀ y, |P y| ≤ M) : Differentiable ℂ (gaussianAverageC P) := fun z => by
  have hM : 0 ≤ M := (abs_nonneg (P 0)).trans (hbound 0)
  set R := ‖z‖ + 1
  have hdom : Integrable (fun y : ι → ℝ =>
      Real.exp (-(Real.pi / 2) * ∑ i, (y i - (0 : ι → ℝ) i) ^ 2) *
        (M * (Real.exp (Real.pi * ∑ _i : ι, R ^ 2) * Real.exp (Real.pi * ∑ _i : ι, R ^ 2)))) :=
    (integrable_exp_neg_mul_sum_sq (half_pos Real.pi_pos) 0).mul_const _
  refine (Complex.differentiableOn_integral
    (F := fun (w : ι → ℂ) (y : ι → ℝ) =>
      (P y : ℂ) * Complex.exp (-Real.pi * ∑ i, ((y i : ℂ) - w i) ^ 2))
    (s := ball 0 R) isOpen_ball
    (fun w _ => (Complex.continuous_ofReal.comp_aestronglyMeasurable hP).mul
      (by fun_prop : Continuous fun y : ι → ℝ =>
        Complex.exp (-Real.pi * ∑ i, ((y i : ℂ) - w i) ^ 2)).aestronglyMeasurable)
    (.of_forall fun _ => by fun_prop) hdom
    (.of_forall fun y w hw => ?_)).differentiableAt (isOpen_ball.mem_nhds (by simp [R]))
  have hw (i) : ‖w i‖ ≤ R := (norm_le_pi_norm w i).trans (mem_ball_zero_iff.1 hw).le
  have hre (i) : (w i).re ^ 2 ≤ R ^ 2 :=
    sq_le_sq.2 (((w i).abs_re_le_norm.trans (hw i)).trans (le_abs_self R))
  have him (i) : (w i).im ^ 2 ≤ R ^ 2 :=
    sq_le_sq.2 (((w i).abs_im_le_norm.trans (hw i)).trans (le_abs_self R))
  rw [norm_mul, norm_complexGaussianWeight, Complex.norm_real, Real.norm_eq_abs]
  have hstep1 : Real.exp (-Real.pi * ∑ i, (y i - (w i).re) ^ 2) ≤
      Real.exp (-(Real.pi / 2) * ∑ i, (y i - (0 : ι → ℝ) i) ^ 2) *
        Real.exp (Real.pi * ∑ _i : ι, R ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.zero_apply, sub_zero]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (y i - 2 * (w i).re)), hre i, Real.pi_pos]
  have hstep2 : Real.exp (Real.pi * ∑ i, (w i).im ^ 2) ≤ Real.exp (Real.pi * ∑ _i : ι, R ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => him i)
      Real.pi_pos.le)
  calc |P y| * (Real.exp (-Real.pi * ∑ i, (y i - (w i).re) ^ 2) *
          Real.exp (Real.pi * ∑ i, (w i).im ^ 2))
      ≤ M * ((Real.exp (-(Real.pi / 2) * ∑ i, (y i - (0 : ι → ℝ) i) ^ 2) *
          Real.exp (Real.pi * ∑ _i : ι, R ^ 2)) * Real.exp (Real.pi * ∑ _i : ι, R ^ 2)) :=
        mul_le_mul (hbound y) (mul_le_mul hstep1 hstep2 (by positivity) (by positivity))
          (by positivity) hM
    _ = Real.exp (-(Real.pi / 2) * ∑ i, (y i - (0 : ι → ℝ) i) ^ 2) *
          (M * (Real.exp (Real.pi * ∑ _i : ι, R ^ 2) * Real.exp (Real.pi * ∑ _i : ι, R ^ 2))) := by
        ring

/-- `gaussianAverageC` depends measurably on parameters. -/
theorem measurable_gaussianAverageC {α : Type*} [MeasurableSpace α] {Q : α → (ι → ℝ) → ℝ}
    (hQ : Measurable (Function.uncurry Q)) {z : α → ι → ℂ} (hz : Measurable z) :
    Measurable fun ω => gaussianAverageC (Q ω) (z ω) :=
  (StronglyMeasurable.integral_prod_right
    (f := fun ω (y : ι → ℝ) =>
      (Q ω y : ℂ) * Complex.exp (-Real.pi * ∑ i, ((y i : ℂ) - z ω i) ^ 2))
    (Measurable.stronglyMeasurable (by
      unfold Function.uncurry
      fun_prop))).measurable

/-- On real vectors, `gaussianAverageC P` agrees with `gaussianAverage P`. -/
theorem gaussianAverageC_ofReal (x : ι → ℝ) :
    gaussianAverageC P (fun i => (x i : ℂ)) = (gaussianAverage P x : ℂ) := by
  rw [gaussianAverage, integral_pi_unitWidthGaussian, ← integral_complex_ofReal, gaussianAverageC]
  congr 1
  funext y
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_sub]

/-- Growth bound on the entire extension: `‖gaussianAverageC P z‖ ≤ M * exp(π * ∑ i, (z i).im²)`
whenever `|P| ≤ M`. -/
theorem norm_gaussianAverageC_le {M : ℝ} (hbound : ∀ y, |P y| ≤ M) (z : ι → ℂ) :
    ‖gaussianAverageC P z‖ ≤ M * Real.exp (Real.pi * ∑ i, (z i).im ^ 2) := by
  have hone := integral_pi_unitWidthGaussian (fun _ : ι → ℝ => (1 : ℝ)) fun i => (z i).re
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at hone
  refine (norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sum_sq Real.pi_pos fun i => (z i).re).mul_const
      (M * Real.exp (Real.pi * ∑ i, (z i).im ^ 2)))
    (.of_forall fun y => ?_)).trans_eq (by rw [integral_mul_const, ← hone, one_mul])
  rw [norm_mul, norm_complexGaussianWeight, Complex.norm_real, Real.norm_eq_abs]
  calc |P y| * (Real.exp (-Real.pi * ∑ i, (y i - (z i).re) ^ 2) *
          Real.exp (Real.pi * ∑ i, (z i).im ^ 2))
      ≤ M * (Real.exp (-Real.pi * ∑ i, (y i - (z i).re) ^ 2) *
          Real.exp (Real.pi * ∑ i, (z i).im ^ 2)) :=
        mul_le_mul_of_nonneg_right (hbound y) (by positivity)
    _ = Real.exp (-Real.pi * ∑ i, (y i - (z i).re) ^ 2) *
          (M * Real.exp (Real.pi * ∑ i, (z i).im ^ 2)) := by ring

open scoped ContDiff in
/-- The Gaussian average of a bounded a.e. strongly measurable function is `C^∞`. -/
theorem contDiff_gaussianAverage (hP : AEStronglyMeasurable P volume) {M : ℝ}
    (hbound : ∀ y, |P y| ≤ M) : ContDiff ℝ ∞ (gaussianAverage P) := by
  have h := (contDiffOn_univ.1 (Complex.contDiffOn_of_differentiableOn isOpen_univ
    (differentiable_gaussianAverageC hP hbound).differentiableOn)).restrict_scalars ℝ
  have heq : gaussianAverage P =
      fun x => Complex.reCLM (gaussianAverageC P fun i => Complex.ofRealCLM (x i)) := by
    funext x
    simp only [Complex.ofRealCLM_apply, gaussianAverageC_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re]
  rw [heq]
  fun_prop

private theorem exp_pi_lt_24 : Real.exp Real.pi < 24 := by
  have hpi : Real.pi < 3 + 0.1416 := by linarith [Real.pi_lt_d4]
  have he1 : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have he3 : Real.exp 3 < 20.09 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h3]
    have hpos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hpow : Real.exp 1 ^ 3 < (2.7183 : ℝ) ^ 3 := by gcongr
    linarith [show (2.7183 : ℝ) ^ 3 < 20.09 by norm_num]
  have hrem : Real.exp 0.1416 ≤ (1 - 0.1416 : ℝ)⁻¹ := by
    have hle : (1 - 0.1416 : ℝ) ≤ Real.exp (-0.1416) := by
      linarith [Real.add_one_le_exp (-0.1416 : ℝ)]
    rw [Real.exp_neg] at hle
    exact (le_inv_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 - 0.1416)).2 hle
  calc Real.exp Real.pi < Real.exp (3 + 0.1416) := Real.exp_lt_exp.2 hpi
    _ = Real.exp 3 * Real.exp 0.1416 := Real.exp_add 3 0.1416
    _ < 20.09 * Real.exp 0.1416 := mul_lt_mul_of_pos_right he3 (Real.exp_pos _)
    _ ≤ 20.09 * (1 - 0.1416 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrem (by norm_num)
    _ < 24 := by norm_num

/-- Sharp Cauchy directional-derivative bound for `gaussianAverage P`:
`|∂_v^j u(x)| ≤ M * exp π * j! * ‖v‖₂ ^ j`. -/
theorem abs_directionalDeriv_gaussianAverage_le (hP : AEStronglyMeasurable P volume) {M : ℝ}
    (hbound : ∀ y, |P y| ≤ M) (j : ℕ) (x v : ι → ℝ) :
    |directionalDeriv j (gaussianAverage P) x v| ≤
      M * Real.exp Real.pi * j.factorial * ‖WithLp.toLp 2 v‖ ^ j := by
  have hM : 0 ≤ M := (abs_nonneg (P 0)).trans (hbound 0)
  refine abs_directionalDeriv_le (N := fun w : ι → ℝ => ‖WithLp.toLp 2 w‖)
    (fun _ => norm_nonneg _)
    (fun w hw => by
      have : WithLp.toLp 2 w = 0 := norm_eq_zero.1 hw
      exact congrArg WithLp.ofLp this)
    (fun c w => by simp only [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]) ?_
    (fun w hw => ⟨((contDiff_gaussianAverage hP hbound).of_le (by simp)).comp (by fun_prop), ?_⟩) v
  · rintro rfl
    have hreal := norm_gaussianAverageC_le hbound fun i => (x i : ℂ)
    simp only [gaussianAverageC_ofReal, Complex.norm_real, Real.norm_eq_abs,
      Complex.ofReal_im, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero,
      Real.exp_zero, mul_one, Nat.factorial_zero, Nat.cast_one] at hreal ⊢
    exact hreal.trans (le_mul_of_one_le_right hM (Real.one_le_exp Real.pi_pos.le))
  · let U (ξ : ℂ) := gaussianAverageC P fun i => (x i : ℂ) + ξ * (w i : ℂ)
    have entire : Differentiable ℂ U :=
      (differentiable_gaussianAverageC hP hbound).comp (by fun_prop)
    have hsq : ∑ i, w i ^ 2 = 1 := by
      have hnorm : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by rw [hw, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hnorm
    have hsphere (ξ) (hξ : ξ ∈ sphere ((0 : ℝ) : ℂ) 1) : ‖U ξ‖ ≤ M * Real.exp Real.pi := by
      have him : |ξ.im| ≤ 1 := (Complex.abs_im_le_norm ξ).trans (le_of_eq (by simpa using hξ))
      refine (norm_gaussianAverageC_le hbound _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
        zero_add, mul_pow, ← Finset.mul_sum, hsq, mul_one]
      exact mul_le_of_le_one_right Real.pi_pos.le ((sq_le_one_iff_abs_le_one _).2 him)
    have hline : (fun ξ : ℝ => gaussianAverage P (x + ξ • w)) = fun ξ : ℝ => (U ξ).re :=
      funext fun ξ => by
        rw [← Complex.ofReal_re (gaussianAverage P _), ← gaussianAverageC_ofReal]
        simp [U]
    have hcauchy := Complex.abs_iteratedDeriv_re_le one_pos entire.diffContOnCl hsphere j
    rw [one_pow, div_one, ← hline] at hcauchy
    simpa only [directionalDeriv, mul_comm (j.factorial : ℝ)] using hcauchy

/-- Paper 4 Lemma 2.9 derivative bound: for a.e. strongly measurable `P : (ι → ℝ) → ℝ` with
`|P y| ≤ 1`, `|∂_v^j (gaussianAverage P)(x)| ≤ 24 * j! * ‖v‖₂ ^ j`. -/
theorem abs_directionalDeriv_gaussianAverage_le_24 (hP : AEStronglyMeasurable P volume)
    (hbound : ∀ y, |P y| ≤ 1) (j : ℕ) (x v : ι → ℝ) :
    |directionalDeriv j (gaussianAverage P) x v| ≤
      24 * j.factorial * ‖WithLp.toLp 2 v‖ ^ j := by
  have h := abs_directionalDeriv_gaussianAverage_le hP hbound j x v
  rw [one_mul] at h
  exact h.trans (by
    gcongr
    exact exp_pi_lt_24.le)

/-- Bundled statement of Paper 4 Section 2.4, Lemma 2.9: for every measurable `P : (ι → ℝ) → ℝ`
with `|P y| ≤ 1`, `gaussianAverage P` extends to the entire function `gaussianAverageC P` on `ℂ^ι`
with growth `‖gaussianAverageC P z‖ ≤ exp(π * ∑ i, (z i).im²)` and directional-derivative bounds
`|∂_v^j (gaussianAverage P)(x)| ≤ 24 * j! * ‖v‖₂ ^ j`. -/
theorem gaussianAverage_convolve_holomorphic (hP : Measurable P) (hbound : ∀ y, |P y| ≤ 1) :
    (Differentiable ℂ (gaussianAverageC P) ∧
      (∀ x : ι → ℝ, gaussianAverageC P (fun i => (x i : ℂ)) = (gaussianAverage P x : ℂ)) ∧
      ∀ z : ι → ℂ, ‖gaussianAverageC P z‖ ≤ Real.exp (Real.pi * ∑ i, (z i).im ^ 2)) ∧
    ∀ j x v, |directionalDeriv j (gaussianAverage P) x v| ≤
      24 * j.factorial * ‖WithLp.toLp 2 v‖ ^ j :=
  ⟨⟨differentiable_gaussianAverageC hP.aestronglyMeasurable hbound, gaussianAverageC_ofReal,
      fun z => by simpa only [one_mul] using norm_gaussianAverageC_le hbound z⟩,
    abs_directionalDeriv_gaussianAverage_le_24 hP.aestronglyMeasurable hbound⟩

end AverageBounds

/-! ### Inline concrete witnesses -/

private example (x : Fin 2 → ℝ) :
    gaussianAverage (fun _ : Fin 2 → ℝ => (1 : ℝ)) x = 1 := by
  simp only [gaussianAverage, integral_const, probReal_univ, smul_eq_mul, mul_one]

private example :
    gaussianAverageC (fun _ : Fin 2 → ℝ => (1 : ℝ)) 0 = 1 := by
  have h0 : (0 : Fin 2 → ℂ) = fun i => ((0 : Fin 2 → ℝ) i : ℂ) := funext fun _ => by simp
  rw [h0, gaussianAverageC_ofReal]
  simp only [gaussianAverage, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Complex.ofReal_one]

private example (x v : Fin 2 → ℝ) :
    |directionalDeriv 2 (gaussianAverage fun y : Fin 2 → ℝ => Real.sin (y 0 + y 1)) x v| ≤
      48 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h := abs_directionalDeriv_gaussianAverage_le_24
    (P := fun y : Fin 2 → ℝ => Real.sin (y 0 + y 1)) (by fun_prop)
    (fun y => Real.abs_sin_le_one _) 2 x v
  simpa only [Nat.factorial, Nat.cast_ofNat] using h.trans_eq (by ring)

end Cslib.ForMathlib.ProbabilityTheory
