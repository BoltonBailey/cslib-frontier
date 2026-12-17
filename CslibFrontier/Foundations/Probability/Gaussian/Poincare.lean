/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Gaussian Poincaré inequality and finite-maximum bounds

This module proves the bounded-gradient multivariate Gaussian Poincaré inequality on
`EuclideanSpace ℝ ι` under `stdGaussian` and its applications to finite maxima of linear
functionals:

1. **Bounded-gradient Gaussian Poincaré inequality** (exact constant `1`, `Var f ≤ L ^ 2`;
   `integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian`): for every `C¹` function
   `f : EuclideanSpace ℝ ι → ℝ` with continuous gradient bounded in Euclidean norm by `L`,
   `Var(f) ≤ L ^ 2` under `stdGaussian`, proved via the rotational interpolation
   `θ ↦ E[f(g) f(cos θ • g + sin θ • h)]` on `[0, π / 2]` and coordinatewise Stein integration by
   parts.
2. **Smooth-max `L²` Gaussian Poincaré inequality** (`integral_sub_mean_sq_sup'_inner_le`):
   applying the `C¹` bound to the `C^∞` log-sum-exp smoothing of
   `F z := S.sup' hS (fun w => ⟪v w, z⟫)` yields `Var(F) ≤ L ^ 2` when `∀ w ∈ S, ‖v w‖ ≤ L`,
   complementing the `L¹` Maurey–Pisier bound [Pisier1986].
3. **Gaussian finite-maximum expectation bound** (`integral_sup'_inner_stdGaussian_le`):
   `E[max_{w ∈ S} ⟪v w, z⟫] ≤ √(2 R log |S|)` when `∀ w ∈ S, ‖v w‖ ^ 2 ≤ R`.

## Main results

* `Cslib.Probability.Gaussian.integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian`
* `Cslib.Probability.Gaussian.integral_sub_mean_sq_sup'_inner_le`
* `Cslib.Probability.Gaussian.integral_sup'_inner_stdGaussian_le`

## References

* [G. Pisier, *Probabilistic Methods in the Geometry of Banach Spaces*][Pisier1986]
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Cslib.Probability.Gaussian

/-! ### 1. Rotational invariance, moments, and coordinatewise Stein identity -/

private theorem integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

private theorem norm_linComb_le {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (u v : EuclideanSpace ℝ ι) :
    ‖a • u + b • v‖ ≤ ‖u‖ + ‖v‖ :=
  (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg v])

/-- Negation preserves `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem measurePreserving_neg_stdGaussian (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun g : EuclideanSpace ℝ ι => -g)
      (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨continuous_neg.measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩

private def rotSumEquiv (ι : Type*) [Fintype ι] (θ : ℝ) :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun x := WithLp.toLp 2 fun k => match k with
    | .inl i => Real.cos θ * x (.inl i) + Real.sin θ * x (.inr i)
    | .inr i => -Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)
  map_add' x y := by ext k; cases k <;> simp only [WithLp.ofLp_add, Pi.add_apply] <;> ring
  map_smul' c x := by
    ext k; cases k <;> simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring
  invFun x := WithLp.toLp 2 fun k => match k with
    | .inl i => Real.cos θ * x (.inl i) - Real.sin θ * x (.inr i)
    | .inr i => Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)
  left_inv x := by
    ext k; cases k with
    | inl i => linear_combination x (.inl i) * Real.cos_sq_add_sin_sq θ
    | inr i => linear_combination x (.inr i) * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext k; cases k with
    | inl i => linear_combination x (.inl i) * Real.cos_sq_add_sin_sq θ
    | inr i => linear_combination x (.inr i) * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
    congr 1; rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (Real.cos θ * x (.inl i) + Real.sin θ * x (.inr i)) ^ 2 +
        (-Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)) ^ 2 =
      x (.inl i) ^ 2 + x (.inr i) ^ 2
    linear_combination (x (.inl i) ^ 2 + x (.inr i) ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem measurePreserving_sumToProd_stdGaussian (ι : Type*) [Fintype ι] :
    MeasurePreserving
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) =>
        (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i)))
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  have h1 := measurePreserving_toLp_pi_gaussianReal (ι ⊕ ι)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => gaussianReal 0 1)
  have h3 := (measurePreserving_toLp_pi_gaussianReal ι).prod
    (measurePreserving_toLp_pi_gaussianReal ι)
  have hm : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) =>
      (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i))) :=
    (((PiLp.continuous_toLp 2 fun _ : ι => ℝ).comp
      (continuous_pi fun i => (EuclideanSpace.proj (Sum.inl i)).continuous)).prodMk
      ((PiLp.continuous_toLp 2 fun _ : ι => ℝ).comp
        (continuous_pi fun i => (EuclideanSpace.proj (Sum.inr i)).continuous))).measurable
  refine ⟨hm, ?_⟩
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  exact (h3.comp h2).map_eq

private theorem measurePreserving_rotProd_stdGaussian (ι : Type*) [Fintype ι] (θ : ℝ) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  have hrm : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)) :=
    (by fun_prop : Continuous _).measurable
  have htp := measurePreserving_sumToProd_stdGaussian ι
  have hiso : MeasurePreserving (rotSumEquiv ι θ)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) :=
    ⟨(rotSumEquiv ι θ).continuous.measurable, stdGaussian_map (rotSumEquiv ι θ)⟩
  refine ⟨hrm, ?_⟩
  conv_lhs => rw [← htp.map_eq]
  rw [Measure.map_map hrm htp.measurable]
  exact (htp.comp hiso).map_eq

private theorem linear_growth_of_hasFDerivAt {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hbd : ∀ x, ‖grad x‖ ≤ L) (x : EuclideanSpace ℝ ι) :
    |f x| ≤ |f 0| + L * ‖x‖ := by
  have hlip : ‖f x - f 0‖ ≤ L * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hf y).differentiableAt)
      (fun y _ => by rw [(hf y).fderiv, innerSL_apply_norm]; exact hbd y)
      convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at hlip
  have htri : |f x| ≤ |f 0| + |f x - f 0| := by
    simpa only [add_sub_cancel] using abs_add_le (f 0) (f x - f 0)
  linarith only [hlip, htri]

private theorem integrable_norm_sq_stdGaussian (ι : Type*) [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).integrable_norm_pow
    (by decide)

private theorem integrable_norm_stdGaussian (ι : Type*) [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (memLp_one_iff_integrable.1
    ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).mono_exponent
      (by norm_num))).norm

/-- Every continuous function of linear growth is integrable under `stdGaussian`. -/
theorem integrable_of_linear_growth_stdGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {A B : ℝ}
    (hbd : ∀ x, |g x| ≤ A + B * ‖x‖) :
    Integrable g (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((integrable_const A).add ((integrable_norm_stdGaussian ι).const_mul B)).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd x)

/-- The square of a continuous function of linear growth is integrable under `stdGaussian`. -/
theorem integrable_sq_of_linear_growth_stdGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {A B : ℝ}
    (hbd : ∀ x, |g x| ≤ A + B * ‖x‖) :
    Integrable (fun x => g x ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine ((integrable_const (2 * A ^ 2)).add
    ((integrable_norm_sq_stdGaussian ι).const_mul (2 * B ^ 2))).mono'
    (hg.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
  change |g x| ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * ‖x‖ ^ 2
  have hx := hbd x
  have h1 : |g x| ^ 2 ≤ (A + B * ‖x‖) ^ 2 := by nlinarith only [hx, abs_nonneg (g x)]
  nlinarith only [h1, sq_nonneg (A - B * ‖x‖)]

private theorem abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Coordinatewise Gaussian Stein identity on `EuclideanSpace ℝ ι`, using `PiUpdate` and
`ProbabilityTheory.integral_sub_mul_gaussianReal`. -/
private theorem integral_coord_mul_stdGaussian {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {M : ℝ}
    (hh : ∀ x, HasFDerivAt h (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad)
    (hbd : ∀ x, ‖grad x‖ ≤ M) (i : ι) :
    ∫ x, x i * h x ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ x, grad x i ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have hh_cont : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have hmp := measurePreserving_toLp_pi_gaussianReal ι
  have h1 : Integrable h (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_of_linear_growth_stdGaussian hh_cont (linear_growth_of_hasFDerivAt hh hbd)
  have h2 : Integrable (fun x : EuclideanSpace ℝ ι => x i * h x)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((integrable_const (|h 0| ^ 2)).add
      ((integrable_norm_sq_stdGaussian ι).const_mul (M + 1))).mono'
      ((EuclideanSpace.proj i).continuous.mul hh_cont).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        change |x i| * |h x| ≤ |h 0| ^ 2 + (M + 1) * ‖x‖ ^ 2
        have hx := mul_le_mul (abs_apply_le_norm x i) (linear_growth_of_hasFDerivAt hh hbd x)
          (abs_nonneg _) (norm_nonneg _)
        nlinarith only [hx, sq_nonneg (‖x‖ - |h 0|)])
  have h3 : Integrable (fun x : EuclideanSpace ℝ ι => grad x i)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_const M).mono'
      ((EuclideanSpace.proj i).continuous.comp hgrad_cont).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (abs_apply_le_norm _ i).trans (hbd x))
  rw [← integral_comp_mp hmp h2.aestronglyMeasurable,
    ← integral_comp_mp hmp h3.aestronglyMeasurable]
  have hp1 : Integrable (fun w : ι → ℝ => h (WithLp.toLp 2 w))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := hmp.integrable_comp_of_integrable h1
  have hp2 : Integrable (fun w : ι → ℝ => w i * h (WithLp.toLp 2 w))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := hmp.integrable_comp_of_integrable h2
  have hp3 : Integrable (fun w : ι → ℝ => grad (WithLp.toLp 2 w) i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := hmp.integrable_comp_of_integrable h3
  rw [← integral_integral_update _ hp2 i, ← integral_integral_update _ hp3 i]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_update _ hp1 i, ae_integrable_update _ hp2 i,
    ae_integrable_update _ hp3 i] with w hw1 hw2 hw3
  have hd : ∀ t : ℝ, HasDerivAt (fun s => h (WithLp.toLp 2 (Function.update w i s)))
      (grad (WithLp.toLp 2 (Function.update w i t)) i) t := fun t => by
    have hupd : ∀ s : ℝ, WithLp.toLp 2 (Function.update w i s) =
        WithLp.toLp 2 (Function.update w i 0) + s • EuclideanSpace.single i (1 : ℝ) := fun s => by
      ext j
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Function.update_apply]
      split_ifs <;> ring
    have hld : HasDerivAt (fun s => WithLp.toLp 2 (Function.update w i s))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      have ha : HasDerivAt
          (fun s : ℝ => WithLp.toLp 2 (Function.update w i 0) +
            s • EuclideanSpace.single i (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
        ((hasDerivAt_id t).smul_const _).const_add _
      rw [one_smul] at ha
      exact ha.congr_of_eventuallyEq (Filter.Eventually.of_forall hupd)
    have hcomp := (hh (WithLp.toLp 2 (Function.update w i t))).comp_hasDerivAt t hld
    refine hcomp.congr_deriv ?_
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hw2' : Integrable (fun t => (t - 0) * h (WithLp.toLp 2 (Function.update w i t)))
      (gaussianReal 0 1) := by
    simpa only [sub_zero, Function.update_self] using hw2
  have hst := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hd hw1 hw2' hw3
  simpa only [sub_zero, NNReal.coe_one, one_mul, Function.update_self] using hst

/-! ### 2. Multivariate `C¹` and smooth-max `L²` Gaussian Poincaré inequality -/

private theorem poincare_stein_coord_eq {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L θ : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L)
    (i : ι)
    (hterm_int : Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))
    (hgterm_int : Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) :
    ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) =
    -Real.sin θ * ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  rw [integral_prod _ hterm_int, integral_prod _ hgterm_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  have hhz : ∀ w : EuclideanSpace ℝ ι,
      HasFDerivAt (fun u => f (Real.cos θ • z - Real.sin θ • u))
        (innerSL ℝ ((-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w))) w := fun w => by
    have ha : HasFDerivAt (fun u : EuclideanSpace ℝ ι => Real.cos θ • z - Real.sin θ • u)
        ((-Real.sin θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w := by
      have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ ι => Real.sin θ • u)
          (Real.sin θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w :=
        (hasFDerivAt_id (𝕜 := ℝ) w).const_smul (Real.sin θ)
      have h2 := h1.const_sub (Real.cos θ • z)
      refine h2.congr_fderiv ?_
      ext u
      simp [neg_smul]
    refine ((hf (Real.cos θ • z - Real.sin θ • w)).comp w ha).congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left,
      real_inner_smul_right]
  have hgz_bd : ∀ w : EuclideanSpace ℝ ι,
      ‖(-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)‖ ≤ L := fun w => by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    simpa only [one_mul] using
      mul_le_mul (Real.abs_sin_le_one θ) (hbd _) (norm_nonneg _) zero_le_one
  have hgz_c : Continuous (fun w : EuclideanSpace ℝ ι =>
      (-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)) := by fun_prop
  rw [integral_coord_mul_stdGaussian hhz hgz_c hgz_bd i]
  have hpull : (fun w : EuclideanSpace ℝ ι =>
      ((-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)) i) =
      fun w => -Real.sin θ * grad (Real.cos θ • z - Real.sin θ • w) i := rfl
  rw [hpull, integral_const_mul]
  ring

private theorem poincare_deriv_ge {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    -L ^ 2 * Real.sin θ ≤
      ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  classical
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlin := linear_growth_of_hasFDerivAt hf hbd
  have hsub_c : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Real.cos θ • q.1 - Real.sin θ • q.2) := by fun_prop
  have hrot_eq :
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫) =
      fun p => f (Real.cos θ • (Real.cos θ • p.1 + Real.sin θ • p.2) -
        Real.sin θ • ((-Real.sin θ) • p.1 + Real.cos θ • p.2)) *
        ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫ := funext fun p => by
    congr 2
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination -p.1 i * Real.cos_sq_add_sin_sq θ
  rw [hrot_eq, integral_comp_mp (g := fun q => f (Real.cos θ • q.1 - Real.sin θ • q.2) *
      ⟪grad q.1, q.2⟫) (measurePreserving_rotProd_stdGaussian ι θ)
    ((hf_cont.comp hsub_c).mul ((hgrad_cont.comp continuous_fst).inner
      continuous_snd)).aestronglyMeasurable]
  have hterm_int : ∀ i : ι, Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := fun i =>
    (((integrable_norm_stdGaussian ι).comp_snd _).const_mul (L * |f 0|)).add
      ((((integrable_norm_sq_stdGaussian ι).comp_fst _).add
        (((integrable_norm_sq_stdGaussian ι).comp_snd _).const_mul 2)).const_mul (L ^ 2))
      |>.mono' (((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp continuous_fst)).mul
        (((EuclideanSpace.proj i).continuous.comp continuous_snd).mul
          (hf_cont.comp hsub_c))).aestronglyMeasurable (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        change |grad q.1 i| * (|q.2 i| * |f (Real.cos θ • q.1 - Real.sin θ • q.2)|) ≤
          L * |f 0| * ‖q.2‖ + L ^ 2 * (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2)
        have hns : ‖Real.cos θ • q.1 - Real.sin θ • q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := by
          rw [sub_eq_add_neg, ← neg_smul]
          exact norm_linComb_le (Real.abs_cos_le_one θ)
            (abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ) q.1 q.2
        have hfb : |f (Real.cos θ • q.1 - Real.sin θ • q.2)| ≤ |f 0| + L * (‖q.1‖ + ‖q.2‖) :=
          (hlin _).trans (by nlinarith only [hns, hL])
        have h2 := mul_le_mul ((abs_apply_le_norm (grad q.1) i).trans (hbd q.1))
          (mul_le_mul (abs_apply_le_norm q.2 i) hfb (abs_nonneg _) (norm_nonneg _))
          (by positivity) hL
        nlinarith only [h2, sq_nonneg (‖q.1‖ - ‖q.2‖), sq_nonneg L])
  have hgterm_int : ∀ i : ι, Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := fun i =>
    (integrable_const (L ^ 2)).mono'
      (((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp continuous_fst)).mul
        ((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp hsub_c))).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul ((abs_apply_le_norm _ i).trans (hbd _))
          ((abs_apply_le_norm _ i).trans (hbd _)) (abs_nonneg _) hL)
  have hsum_eq :
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        f (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪grad q.1, q.2⟫) =
      fun q => ∑ i : ι, grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)) :=
    funext fun q => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  rw [hsum_eq, integral_finsetSum univ fun i _ => hterm_int i]
  have hrewrite :
      ∑ i : ι, ∫ q, grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) =
      -Real.sin θ * ∫ q, ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    have hin : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫) =
        fun q => ∑ i : ι, grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i :=
      funext fun q => by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hin, integral_finsetSum univ fun i _ => hgterm_int i, mul_sum]
    exact sum_congr rfl fun i _ =>
      poincare_stein_coord_eq hf hgrad_cont hbd i (hterm_int i) (hgterm_int i)
  rw [hrewrite]
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_nonneg))
  have hinner_bd : ∀ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      |⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫| ≤ L ^ 2 := fun q => by
    rw [sq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd _) (hbd _) (norm_nonneg _) hL)
  have hin_le : ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤ L ^ 2 :=
    (integral_mono
      ((integrable_const (L ^ 2)).mono'
        ((hgrad_cont.comp continuous_fst).inner (hgrad_cont.comp hsub_c)).aestronglyMeasurable
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hinner_bd q))
      (integrable_const _) fun q => (abs_le.1 (hinner_bd q)).2).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  nlinarith only [hsin_nn, hin_le]

private theorem hasDerivAt_rotGaussian_corr {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L) :
    (∀ θ : ℝ, Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) ∧
    (∀ θ : ℝ, HasDerivAt
      (fun t => ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * f (Real.cos t • p.1 + Real.sin t • p.2)
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) θ) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlin := linear_growth_of_hasFDerivAt hf hbd
  have hadd_c : ∀ θ : ℝ, Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Real.cos θ • p.1 + Real.sin θ • p.2) := fun _ => by fun_prop
  have hrot'_c : ∀ θ : ℝ, Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (-Real.sin θ) • p.1 + Real.cos θ • p.2) := fun _ => by fun_prop
  have hF_int : ∀ θ : ℝ, Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := fun θ =>
    ((integrable_const (|f 0| ^ 2)).add
      (((((integrable_norm_stdGaussian ι).comp_fst _).add
        ((integrable_norm_stdGaussian ι).comp_snd _)).const_mul (2 * |f 0| * L)).add
        (((((integrable_norm_sq_stdGaussian ι).comp_fst _).const_mul 2).add
          ((integrable_norm_sq_stdGaussian ι).comp_snd _)).const_mul (L ^ 2)))).mono'
      ((hf_cont.comp continuous_fst).mul (hf_cont.comp (hadd_c θ))).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        change |f p.1| * |f (Real.cos θ • p.1 + Real.sin θ • p.2)| ≤
          |f 0| ^ 2 + (2 * |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
        have hc := norm_linComb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) p.1 p.2
        have h2 : |f (Real.cos θ • p.1 + Real.sin θ • p.2)| ≤ |f 0| + L * (‖p.1‖ + ‖p.2‖) :=
          (hlin _).trans (by nlinarith only [hc, hL])
        have h3 := mul_le_mul (hlin p.1) h2 (abs_nonneg _) (by positivity)
        have hpos2 : 0 ≤ |f 0| * L * ‖p.2‖ := by positivity
        nlinarith only [h3, hpos2, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg L])
  refine ⟨hF_int, fun θ => ?_⟩
  have hdom : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    ((((integrable_norm_stdGaussian ι).comp_fst _).add
      ((integrable_norm_stdGaussian ι).comp_snd _)).const_mul (|f 0| * L)).add
      (((((integrable_norm_sq_stdGaussian ι).comp_fst _).const_mul 2).add
        ((integrable_norm_sq_stdGaussian ι).comp_snd _)).const_mul (L ^ 2))
  have hF'_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫) :=
    (hf_cont.comp continuous_fst).mul ((hgrad_cont.comp (hadd_c θ)).inner (hrot'_c θ))
  have hF'_bd : ∀ (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ),
      ‖f p.1 * ⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
        (-Real.sin t) • p.1 + Real.cos t • p.2⟫‖ ≤
      |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := fun p t => by
    rw [Real.norm_eq_abs, abs_mul]
    have hc := norm_linComb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t)
      (Real.abs_cos_le_one t) p.1 p.2
    have hin : |⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
        (-Real.sin t) • p.1 + Real.cos t • p.2⟫| ≤ L * (‖p.1‖ + ‖p.2‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd _) hc (norm_nonneg _) hL)
    have hp := mul_le_mul (hlin p.1) hin (abs_nonneg _) (by positivity)
    nlinarith only [hp, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg L]
  have hpt : ∀ (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ),
      HasDerivAt (fun s => f p.1 * f (Real.cos s • p.1 + Real.sin s • p.2))
        (f p.1 * ⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
          (-Real.sin t) • p.1 + Real.cos t • p.2⟫) t := fun p t => by
    have hg : HasDerivAt (fun s : ℝ => Real.cos s • p.1 + Real.sin s • p.2)
        ((-Real.sin t) • p.1 + Real.cos t • p.2) t :=
      ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)
    have hc := ((hf (Real.cos t • p.1 + Real.sin t • p.2)).comp_hasDerivAt t hg).const_mul (f p.1)
    exact hc.congr_deriv (by simp only [innerSL_apply_apply])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hF_int t).aestronglyMeasurable) (hF_int θ)
    hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ => hF'_bd p t) hdom
    (ae_of_all _ fun p t _ => hpt p t)).2

/-- **Bounded-gradient Gaussian Poincaré inequality** (exact constant `1`, `Var f ≤ L ^ 2`): if
`f : EuclideanSpace ℝ ι → ℝ` has continuous gradient `grad` satisfying `‖grad x‖ ≤ L` everywhere,
then `∫ x, (f x - E[f]) ^ 2 ∂stdGaussian ≤ L ^ 2`. -/
theorem integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hgrad_cont : Continuous grad) (hbd : ∀ x, ‖grad x‖ ≤ L) :
    ∫ x, (f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L ^ 2 := by
  classical
  have hL : 0 ≤ L := (norm_nonneg (grad 0)).trans (hbd 0)
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hlin := linear_growth_of_hasFDerivAt hf hbd
  have hf_int := integrable_of_linear_growth_stdGaussian hf_cont hlin
  have hf2_int := integrable_sq_of_linear_growth_stdGaussian hf_cont hlin
  obtain ⟨hF_int, hphi_d⟩ := hasDerivAt_rotGaussian_corr hL hf hgrad_cont hbd
  let F : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun θ p => f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2)
  let ψ : ℝ → ℝ := fun θ =>
    (∫ p, F θ p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) -
      L ^ 2 * Real.cos θ
  have hψ_d : ∀ θ, HasDerivAt ψ
      ((∫ p, f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) +
        L ^ 2 * Real.sin θ) θ := fun θ => by
    convert (hphi_d θ).sub ((Real.hasDerivAt_cos θ).const_mul (L ^ 2)) using 1
    ring
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := div_nonneg Real.pi_nonneg zero_le_two
  have hineq := monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    (fun θ _ => (hψ_d θ).continuousAt.continuousWithinAt)
    (fun θ _ => (hψ_d θ).differentiableAt.differentiableWithinAt)
    (fun θ hθ => by
      rw [(hψ_d θ).deriv]
      linarith only [poincare_deriv_ge hL hf hgrad_cont hbd (interior_subset hθ)])
    (Set.left_mem_Icc.2 hpi2) (Set.right_mem_Icc.2 hpi2) hpi2
  simp only [ψ, Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero, sub_zero] at hineq
  have hphi0 : ∫ p, F 0 p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod
      (stdGaussian (EuclideanSpace ℝ ι))) = ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
    have : F 0 = fun p => f p.1 ^ 2 := funext fun p => by
      simp only [F, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, sq]
    rw [this, integral_prod _ (by rw [← this]; exact hF_int 0)]
    simp only [integral_const, probReal_univ, one_smul]
  have hphipi2 : ∫ p, F (Real.pi / 2) p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod
      (stdGaussian (EuclideanSpace ℝ ι))) = (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
    have : F (Real.pi / 2) = fun p => f p.1 * f p.2 := funext fun p => by
      simp only [F, Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add]
    rw [this, integral_prod_mul, sq]
  set m := ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hvar : ∫ x, (f x - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) - m ^ 2 := by
    have : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 :=
      funext fun _ => by ring
    have hsub_i : Integrable (fun x => f x ^ 2 - (2 * m) * f x)
        (stdGaussian (EuclideanSpace ℝ ι)) := hf2_int.sub (hf_int.const_mul (2 * m))
    rw [this, integral_add hsub_i (integrable_const (m ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  rw [hvar]
  linarith only [hineq, hphi0, hphipi2]

/-- The pointwise maximum of finitely many inner products is continuous. -/
theorem continuous_sup'_inner {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) :
    Continuous (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [sup'_singleton] using (continuous_const.inner continuous_id :
      Continuous fun z : EuclideanSpace ℝ ι => ⟪v a, z⟫)
  | cons a s ha hs ih =>
    have : (fun z : EuclideanSpace ℝ ι => (s.cons a ha).sup' (cons_nonempty ha)
        (fun w => ⟪v w, z⟫)) = fun z => max ⟪v a, z⟫ (s.sup' hs (fun w => ⟪v w, z⟫)) :=
      funext fun z => sup'_cons hs _
    rw [this]; exact (continuous_const.inner continuous_id).max ih

/-- Pointwise linear bound on a finite maximum of inner products. -/
theorem sup'_inner_abs_le {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {L : ℝ}
    (hv : ∀ w ∈ S, ‖v w‖ ≤ L) (z : EuclideanSpace ℝ ι) :
    |S.sup' hS (fun w => ⟪v w, z⟫)| ≤ L * ‖z‖ := by
  obtain ⟨w, hw, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
  rw [hmax]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv w hw) (norm_nonneg z))

private theorem logSumExp_hasFDerivAt_and_bound {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {L β : ℝ}
    (hv : ∀ w ∈ S, ‖v w‖ ≤ L) (hβ : 0 < β) :
    let Z : EuclideanSpace ℝ ι → ℝ := fun x => ∑ w ∈ S, Real.exp (β * ⟪v w, x⟫)
    let f : EuclideanSpace ℝ ι → ℝ := fun x => β⁻¹ * Real.log (Z x)
    let grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun x => ∑ w ∈ S, (Real.exp (β * ⟪v w, x⟫) / Z x) • v w
    (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧ Continuous grad ∧ (∀ x, ‖grad x‖ ≤ L) ∧
      ∀ z, 0 ≤ f z - S.sup' hS (fun w => ⟪v w, z⟫) ∧
        f z - S.sup' hS (fun w => ⟪v w, z⟫) ≤ Real.log S.card / β := by
  intro Z f grad
  have hZ_pos : ∀ x, 0 < Z x := fun x => sum_pos (fun _ _ => Real.exp_pos _) hS
  have hf_d : ∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x := fun x => by
    have hterm : ∀ w ∈ S, HasFDerivAt (fun y : EuclideanSpace ℝ ι => Real.exp (β * ⟪v w, y⟫))
        ((Real.exp (β * ⟪v w, x⟫) * β) • innerSL ℝ (v w)) x := fun w _ => by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι => β * ⟪v w, y⟫)
          (β • innerSL ℝ (v w)) x := (innerSL ℝ (v w)).hasFDerivAt.const_mul β
      have h2 := h1.exp
      rwa [smul_smul] at h2
    convert ((HasFDerivAt.fun_sum hterm).log (hZ_pos x).ne').const_mul β⁻¹ using 1
    ext u
    simp only [grad, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, sum_inner, real_inner_smul_left, mul_sum]
    exact sum_congr rfl fun w _ => by
      dsimp only [Z]
      field_simp [hβ.ne', (hZ_pos x).ne']
  have hZ_cont : Continuous Z := continuous_finsetSum S fun _ _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have hgrad_cont : Continuous grad := continuous_finsetSum S fun _ _ =>
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).div hZ_cont
      fun x => (hZ_pos x).ne').smul continuous_const
  have hgrad_bd : ∀ x, ‖grad x‖ ≤ L := fun x =>
    calc ‖grad x‖ ≤ ∑ w ∈ S, ‖(Real.exp (β * ⟪v w, x⟫) / Z x) • v w‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ S, (Real.exp (β * ⟪v w, x⟫) / Z x) * L := sum_le_sum fun w hw => by
          have hp : 0 < Real.exp (β * ⟪v w, x⟫) / Z x := div_pos (Real.exp_pos _) (hZ_pos x)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
          exact mul_le_mul_of_nonneg_left (hv w hw) hp.le
      _ = L := by rw [← sum_mul, ← sum_div, div_self (hZ_pos x).ne', one_mul]
  refine ⟨hf_d, hgrad_cont, hgrad_bd, fun z => ?_⟩
  obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
  have hlo : S.sup' hS (fun w => ⟪v w, z⟫) ≤ f z := by
    have h1 := Real.log_le_log (Real.exp_pos _)
      (single_le_sum (f := fun w => Real.exp (β * ⟪v w, z⟫))
        (fun _ _ => (Real.exp_pos _).le) hw₀)
    rw [Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hβ).le
    rw [inv_mul_cancel_left₀ hβ.ne'] at h2
    exact hmax.trans_le h2
  have hhi : f z - S.sup' hS (fun w => ⟪v w, z⟫) ≤ Real.log S.card / β := by
    set Fz := S.sup' hS (fun w => ⟪v w, z⟫)
    have hle : Z z ≤ (S.card : ℝ) * Real.exp (β * Fz) :=
      calc Z z ≤ ∑ _w ∈ S, Real.exp (β * Fz) := sum_le_sum fun w hw =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_sup' (fun w => ⟪v w, z⟫) hw) hβ.le)
        _ = (S.card : ℝ) * Real.exp (β * Fz) := by rw [sum_const, nsmul_eq_mul]
    have h2 := Real.log_le_log (hZ_pos z) hle
    rw [Real.log_mul (Nat.cast_pos.2 hS.card_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hβ).le
    rw [mul_add, inv_mul_cancel_left₀ hβ.ne'] at h3
    dsimp only [f]
    rw [div_eq_inv_mul]
    linarith only [h3]
  exact ⟨sub_nonneg.2 hlo, hhi⟩

private theorem variance_le_of_uniform_approx {ι : Type*} [Fintype ι]
    {F f : EuclideanSpace ℝ ι → ℝ} {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hFc : Continuous F) (hFlin : ∀ z, |F z| ≤ 0 + L * ‖z‖)
    (hfc : Continuous f) (hflin : ∀ z, |f z| ≤ |f 0| + L * ‖z‖)
    (hvar_f : ∫ z, (f z - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L ^ 2)
    (hbr : ∀ z, 0 ≤ f z - F z ∧ f z - F z ≤ e) :
    ∫ z, (F z - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (L + e) ^ 2 := by
  set m := ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)
  set mβ := ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hF_int := integrable_of_linear_growth_stdGaussian hFc hFlin
  have hf_sub : Integrable (fun z => f z - mβ) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_of_linear_growth_stdGaussian hfc hflin).sub (integrable_const _)
  have hf_sub2 : Integrable (fun z => (f z - mβ) ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_sq_of_linear_growth_stdGaussian (A := |f 0| + |mβ|) (B := L)
      (hfc.sub continuous_const) fun z => by
      linarith only [hflin z, abs_sub (f z) mβ]
  have hF_sub2 : ∀ c : ℝ,
      Integrable (fun z => (F z - c) ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := fun c =>
    integrable_sq_of_linear_growth_stdGaussian (A := |c|) (B := L)
      (hFc.sub continuous_const) fun z => by
      linarith only [hFlin z, abs_sub (F z) c]
  have hmin : ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫ z, (F z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
    have hexp : (fun z => (F z - mβ) ^ 2) =
        fun z => (F z - m) ^ 2 + (2 * (m - mβ)) * (F z - m) + (m - mβ) ^ 2 :=
      funext fun _ => by ring
    have h0 : ∫ z, (F z - m) ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
      rw [integral_sub hF_int (integrable_const m), integral_const, probReal_univ, one_smul,
        sub_self]
    have hlin_m : Integrable (fun z => (2 * (m - mβ)) * (F z - m))
        (stdGaussian (EuclideanSpace ℝ ι)) := (hF_int.sub (integrable_const m)).const_mul _
    rw [hexp, integral_add (f := fun z => (F z - m) ^ 2 + (2 * (m - mβ)) * (F z - m))
        ((hF_sub2 m).add hlin_m) (integrable_const ((m - mβ) ^ 2)),
      integral_add (hF_sub2 m) hlin_m, integral_const_mul, h0, mul_zero,
      add_zero, integral_const, probReal_univ, one_smul]
    nlinarith only [sq_nonneg (m - mβ)]
  have habs : ∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L := by
    have hj := (convexOn_pow 2).map_integral_le (μ := stdGaussian (EuclideanSpace ℝ ι))
      (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun z => abs_nonneg (f z - mβ)) hf_sub.norm
      (by simpa only [Function.comp_def, sq_abs] using hf_sub2)
    have hsq : (∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤
        ∫ z, (f z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
      simpa only [Function.comp_def, sq_abs] using hj
    have hnn : 0 ≤ ∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι) :=
      integral_nonneg fun z => abs_nonneg (f z - mβ)
    nlinarith only [hsq, hvar_f, hL, hnn]
  have hmul_abs : Integrable (fun z => (2 * e) * |f z - mβ|)
      (stdGaussian (EuclideanSpace ℝ ι)) := hf_sub.abs.const_mul (2 * e)
  calc ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ ∫ z, (F z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := hmin
    _ ≤ ∫ z, ((f z - mβ) ^ 2 + (2 * e) * |f z - mβ| + e ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ ι) :=
        integral_mono (hF_sub2 mβ)
          ((hf_sub2.add hmul_abs).add (integrable_const (e ^ 2))) fun z => by
          obtain ⟨h0, h1⟩ := hbr z
          have hd : F z - mβ = (f z - mβ) - (f z - F z) := by ring
          rw [hd]
          nlinarith only [h0, h1, neg_abs_le (f z - mβ), le_abs_self (f z - mβ)]
    _ = (∫ z, (f z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) +
          (2 * e) * (∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι)) + e ^ 2 := by
        rw [integral_add (f := fun z => (f z - mβ) ^ 2 + (2 * e) * |f z - mβ|)
            (hf_sub2.add hmul_abs) (integrable_const (e ^ 2)),
          integral_add hf_sub2 hmul_abs, integral_const_mul, integral_const,
          probReal_univ, one_smul]
    _ ≤ (L + e) ^ 2 := by nlinarith only [hvar_f, habs, he]

/-- **Smooth-max `L²` Gaussian Poincaré inequality:** for any nonempty finite set `S` and vectors
`v : α → EuclideanSpace ℝ ι` with `∀ w ∈ S, ‖v w‖ ≤ L`, the finite linear maximum
`F z := S.sup' hS (fun w => ⟪v w, z⟫)` satisfies `Var(F) ≤ L ^ 2` under `stdGaussian`. -/
theorem integral_sub_mean_sq_sup'_inner_le {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {L : ℝ}
    (hv : ∀ w ∈ S, ‖v w‖ ≤ L) :
    ∫ z, (S.sup' hS (fun w => ⟪v w, z⟫) -
        ∫ y, S.sup' hS (fun w => ⟪v w, y⟫) ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L ^ 2 := by
  have hL : 0 ≤ L := let ⟨w, hw⟩ := hS; (norm_nonneg (v w)).trans (hv w hw)
  let F : EuclideanSpace ℝ ι → ℝ := fun z => S.sup' hS (fun w => ⟪v w, z⟫)
  set m : ℝ := ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hF_lin : ∀ z, |F z| ≤ 0 + L * ‖z‖ := fun z => by
    rw [zero_add]
    exact sup'_inner_abs_le hS v hv z
  have hbeta : ∀ β : ℝ, 0 < β →
      ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (L + Real.log S.card / β) ^ 2 := by
    intro β hβ
    obtain ⟨hf_d, hgrad_cont, hgrad_bd, hbr⟩ := logSumExp_hasFDerivAt_and_bound hS v hv hβ
    exact variance_le_of_uniform_approx hL (div_nonneg (Real.log_natCast_nonneg S.card) hβ.le)
      (continuous_sup'_inner hS v) hF_lin
      (continuous_iff_continuousAt.2 fun x => (hf_d x).continuousAt)
      (linear_growth_of_hasFDerivAt hf_d hgrad_bd)
      (integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian hf_d hgrad_cont hgrad_bd) hbr
  by_contra hlt
  push Not at hlt
  set d := (∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) - L ^ 2
  have hd : 0 < d := sub_pos.2 hlt
  set c := Real.log S.card
  have hc : 0 ≤ c := Real.log_natCast_nonneg S.card
  set β : ℝ := (2 * L + 2) * (c + 1) / d + (c + 1)
  have hβ : 0 < β := by positivity
  have he1 : c / β < 1 := (div_lt_one hβ).2 <| by
    have hpos : 0 < (2 * L + 2) * (c + 1) / d := by positivity
    linarith only [hpos]
  have he2 : c / β * (2 * L + 1) < d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hβ]
    have hdb : d * β = (2 * L + 2) * (c + 1) + d * (c + 1) := by
      dsimp only [β]
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
    have hpos : 0 < d * (c + 1) := by positivity
    nlinarith only [hdb, hpos, hL, hc]
  nlinarith only [hbeta β hβ, he1, he2, div_nonneg hc hβ.le]

/-! ### 3. Gaussian finite-maximum expectation upper bound -/

private theorem integrable_exp_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (t : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (t * ⟪u, z⟫))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hm : AEMeasurable (fun z : EuclideanSpace ℝ ι => ⟪u, z⟫)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (continuous_const.inner continuous_id).aemeasurable
  have hc : Continuous fun r : ℝ => Real.exp (t * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine (integrable_map_measure hc.aestronglyMeasurable hm).1 ?_
  rw [stdGaussian_map_inner]
  exact integrable_exp_mul_gaussianReal t

private theorem integral_exp_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (t : ℝ) :
    ∫ z, Real.exp (t * ⟪u, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) =
      Real.exp (‖u‖ ^ 2 * t ^ 2 / 2) := by
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => ⟪u, z⟫)
      (gaussianReal 0 (‖u‖₊ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨(continuous_const.inner continuous_id).aemeasurable, stdGaussian_map_inner u⟩
  simpa only [mgf, zero_mul, zero_add, NNReal.coe_pow, coe_nnNorm] using mgf_gaussianReal hlaw t

/-- **Gaussian maximum expectation bound:** for any nonempty finite set `S` and vectors
`v : α → EuclideanSpace ℝ ι` with `∀ w ∈ S, ‖v w‖ ^ 2 ≤ R`,
`E[max_{w ∈ S} ⟪v w, z⟫] ≤ √(2 * R * log |S|)`. -/
theorem integral_sup'_inner_stdGaussian_le {α ι : Type*} [Fintype ι]
    {S : Finset α} (hS : S.Nonempty) (v : α → EuclideanSpace ℝ ι) {R : ℝ}
    (hv : ∀ w ∈ S, ‖v w‖ ^ 2 ≤ R) :
    ∫ z, S.sup' hS (fun w => ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      Real.sqrt (2 * R * Real.log S.card) := by
  have hR : 0 ≤ R := hS.elim fun w hw => (sq_nonneg ‖v w‖).trans (hv w hw)
  have hL : ∀ w ∈ S, ‖v w‖ ≤ Real.sqrt R := fun w hw => by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hv w hw)
  have hF_int : Integrable (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_of_linear_growth_stdGaussian (continuous_sup'_inner hS v) fun z => by
      rw [zero_add]
      exact sup'_inner_abs_le hS v hL z
  rcases hR.eq_or_lt with rfl | hRpos
  · have h0 : (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫)) = fun _ => 0 :=
      funext fun z => abs_nonpos_iff.1 (by
        simpa only [Real.sqrt_zero, zero_mul] using sup'_inner_abs_le hS v hL z)
    rw [h0, integral_zero, mul_zero, zero_mul, Real.sqrt_zero]
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hS.card_pos) with hcard1 | hcard2
    · obtain ⟨w₀, rfl⟩ := card_eq_one.1 hcard1.symm
      have hint0 : ∫ z, ⟪v w₀, z⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
        have h1 := integral_map (μ := stdGaussian (EuclideanSpace ℝ ι))
          (φ := fun z : EuclideanSpace ℝ ι => ⟪v w₀, z⟫)
          (f := fun t : ℝ => t)
          (continuous_const.inner continuous_id).aemeasurable
          continuous_id.aestronglyMeasurable
        rw [stdGaussian_map_inner (v w₀), integral_id_gaussianReal] at h1
        exact h1.symm
      simpa only [sup'_singleton, hint0] using Real.sqrt_nonneg _
    · have hlog_pos : 0 < Real.log S.card := Real.log_pos (by exact_mod_cast hcard2)
      set t : ℝ := Real.sqrt (2 * Real.log S.card / R)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hle_sum : ∀ z : EuclideanSpace ℝ ι,
          Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫)) ≤ ∑ w ∈ S, Real.exp (t * ⟪v w, z⟫) :=
        fun z => by
          obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
          rw [hmax]
          exact single_le_sum (f := fun w => Real.exp (t * ⟪v w, z⟫))
            (fun _ _ => (Real.exp_pos _).le) hw₀
      have hexpF : Integrable
          (fun z : EuclideanSpace ℝ ι => Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫)))
          (stdGaussian (EuclideanSpace ℝ ι)) :=
        (integrable_finsetSum S fun w _ => integrable_exp_mul_inner_stdGaussian (v w) t).mono'
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_sup'_inner hS v))).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact hle_sum z)
      have hj := convexOn_exp.map_integral_le (μ := stdGaussian (EuclideanSpace ℝ ι))
        Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => Set.mem_univ _) (hF_int.const_mul t) hexpF
      simp only [integral_const_mul] at hj
      have hup : ∫ z, Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫))
          ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (S.card : ℝ) * Real.exp (R * t ^ 2 / 2) :=
        calc _ ≤ ∫ z, ∑ w ∈ S, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_mono hexpF
                (integrable_finsetSum S fun w _ => integrable_exp_mul_inner_stdGaussian (v w) t)
                hle_sum
          _ = ∑ w ∈ S, ∫ z, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_finsetSum S fun w _ => integrable_exp_mul_inner_stdGaussian (v w) t
          _ ≤ ∑ _w ∈ S, Real.exp (R * t ^ 2 / 2) := sum_le_sum fun w hw => by
              rw [integral_exp_mul_inner_stdGaussian]
              exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hv w hw) (sq_nonneg t)) zero_le_two)
          _ = (S.card : ℝ) * Real.exp (R * t ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
      have hlog := Real.log_le_log (Real.exp_pos _) (hj.trans hup)
      rw [Real.log_exp, Real.log_mul (Nat.cast_pos.2 hS.card_pos).ne' (Real.exp_pos _).ne',
        Real.log_exp] at hlog
      have htsq : t ^ 2 = 2 * Real.log S.card / R := Real.sq_sqrt (by positivity)
      have h2l : Real.log S.card + R * t ^ 2 / 2 = 2 * Real.log S.card := by
        rw [htsq]
        field_simp [hRpos.ne']
        ring
      rw [h2l] at hlog
      refine ((le_div_iff₀' ht_pos).2 hlog).trans_eq ?_
      have hsq : (2 * Real.log S.card / t) ^ 2 = 2 * R * Real.log S.card := by
        rw [div_pow, htsq]
        field_simp [hRpos.ne', hlog_pos.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]

end Cslib.Probability.Gaussian
