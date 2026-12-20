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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique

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

private theorem norm_linComb_le {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (u v : EuclideanSpace ℝ ι) :
    ‖a • u + b • v‖ ≤ ‖u‖ + ‖v‖ :=
  (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith only [ha, hb, norm_nonneg u, norm_nonneg v]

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
  map_add' x y := by
    ext k
    cases k <;> simp only [WithLp.ofLp_add, Pi.add_apply] <;> ring
  map_smul' c x := by
    ext k
    cases k <;> simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  invFun x := WithLp.toLp 2 fun k => match k with
    | .inl i => Real.cos θ * x (.inl i) - Real.sin θ * x (.inr i)
    | .inr i => Real.sin θ * x (.inl i) + Real.cos θ * x (.inr i)
  left_inv x := by
    ext k
    cases k with
    | inl i => linear_combination x (.inl i) * Real.cos_sq_add_sin_sq θ
    | inr i => linear_combination x (.inr i) * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext k
    cases k with
    | inl i => linear_combination x (.inl i) * Real.cos_sq_add_sin_sq θ
    | inr i => linear_combination x (.inr i) * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
    congr 1
    rw [← sum_add_distrib, ← sum_add_distrib]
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
      (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i))) := by fun_prop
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
      (Real.cos θ • p.1 + Real.sin θ • p.2, (-Real.sin θ) • p.1 + Real.cos θ • p.2)) := by fun_prop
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
  have hlip : |f x - f 0| ≤ L * ‖x‖ := by
    simpa only [sub_zero, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hf y).differentiableAt)
        (fun y _ => by
          rw [(hf y).fderiv, innerSL_apply_norm]
          exact hbd y)
        convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  linarith only [hlip, abs_sub_abs_le_abs_sub (f x) (f 0)]

private theorem integrable_norm_sq_stdGaussian (ι : Type*) [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).integrable_norm_pow
    (by decide)

private theorem integrable_norm_stdGaussian (ι : Type*) [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).integrable one_le_two).norm

/-- Every continuous function of linear growth is integrable under `stdGaussian`. -/
theorem integrable_of_linear_growth_stdGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {A B : ℝ}
    (hbd : ∀ x, |g x| ≤ A + B * ‖x‖) :
    Integrable g (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((integrable_const A).fun_add ((integrable_norm_stdGaussian ι).const_mul B)).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbd x)

/-- The square of a continuous function of linear growth is integrable under `stdGaussian`. -/
theorem integrable_sq_of_linear_growth_stdGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {A B : ℝ}
    (hbd : ∀ x, |g x| ≤ A + B * ‖x‖) :
    Integrable (fun x => g x ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine ((integrable_const (2 * A ^ 2)).fun_add
    ((integrable_norm_sq_stdGaussian ι).const_mul (2 * B ^ 2))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
  nlinarith only [hbd x, abs_nonneg (g x), sq_nonneg (A - B * ‖x‖)]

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
    ((integrable_const (|h 0| ^ 2)).fun_add
      ((integrable_norm_sq_stdGaussian ι).const_mul (M + 1))).mono'
      (by fun_prop) (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs (h x)]
        have hx := mul_le_mul (PiLp.norm_apply_le x i) (linear_growth_of_hasFDerivAt hh hbd x)
          (abs_nonneg _) (norm_nonneg _)
        nlinarith only [hx, sq_nonneg (‖x‖ - |h 0|)])
  have h3 : Integrable (fun x : EuclideanSpace ℝ ι => grad x i)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (integrable_const M).mono' (by fun_prop)
      (ae_of_all _ fun x => (PiLp.norm_apply_le (grad x) i).trans (hbd x))
  have hemb := (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hemb, ← hmp.integral_comp hemb]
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
      simpa only [one_smul] using
        (((hasDerivAt_id t).smul_const _).const_add _).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hupd)
    refine ((hh _).comp_hasDerivAt t hld).congr_deriv ?_
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  simpa only [sub_zero, NNReal.coe_one, one_mul, Function.update_self] using
    integral_sub_mul_gaussianReal (μ := 0) (v := 1) hd hw1
      (by simpa only [sub_zero, Function.update_self] using hw2) hw3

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
  have hhz (w : EuclideanSpace ℝ ι) :
      HasFDerivAt (fun u => f (Real.cos θ • z - Real.sin θ • u))
        (innerSL ℝ ((-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w))) w := by
    have ha : HasFDerivAt (fun u : EuclideanSpace ℝ ι => Real.cos θ • z - Real.sin θ • u)
        ((-Real.sin θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w :=
      (((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (Real.sin θ)).const_sub
          (Real.cos θ • z)).congr_fderiv
        (neg_smul (Real.sin θ) _).symm
    refine ((hf _).comp w ha).congr_fderiv ?_
    ext u
    simp
  have hgz_bd (w : EuclideanSpace ℝ ι) :
      ‖(-Real.sin θ) • grad (Real.cos θ • z - Real.sin θ • w)‖ ≤ L := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    simpa only [one_mul] using
      mul_le_mul (Real.abs_sin_le_one θ) (hbd _) (norm_nonneg _) zero_le_one
  rw [integral_coord_mul_stdGaussian hhz (by fun_prop) hgz_bd i]
  change grad z i * ∫ w, -Real.sin θ * grad (Real.cos θ • z - Real.sin θ • w) i ∂_ = _
  rw [integral_const_mul]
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
  have hrot_int : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
          (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) =
      ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        f (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪grad q.1, q.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    have hmp := measurePreserving_rotProd_stdGaussian ι θ
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    congr 2
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination -p.1 i * Real.cos_sq_add_sin_sq θ
  rw [hrot_int]
  have hterm_int (i : ι) : Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    (((integrable_norm_stdGaussian ι).comp_snd _).const_mul (L * |f 0|)).fun_add
      ((((integrable_norm_sq_stdGaussian ι).comp_fst _).fun_add
        (((integrable_norm_sq_stdGaussian ι).comp_snd _).const_mul 2)).const_mul (L ^ 2))
      |>.mono' (by fun_prop) (ae_of_all _ fun q => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (f _)]
        have hns : ‖Real.cos θ • q.1 - Real.sin θ • q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := by
          rw [sub_eq_add_neg, ← neg_smul]
          exact norm_linComb_le (Real.abs_cos_le_one θ)
            (abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ) q.1 q.2
        have hfb : |f (Real.cos θ • q.1 - Real.sin θ • q.2)| ≤ |f 0| + L * (‖q.1‖ + ‖q.2‖) :=
          (hlin _).trans (by nlinarith only [hns, hL])
        have h2 := mul_le_mul ((PiLp.norm_apply_le (grad q.1) i).trans (hbd q.1))
          (mul_le_mul (PiLp.norm_apply_le q.2 i) hfb (abs_nonneg _) (norm_nonneg _))
          (by positivity) hL
        nlinarith only [h2, sq_nonneg (‖q.1‖ - ‖q.2‖), sq_nonneg L])
  have hgterm_int (i : ι) : Integrable
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    (integrable_const (L ^ 2)).mono' (by fun_prop) (ae_of_all _ fun q => by
      rw [norm_mul, sq]
      exact mul_le_mul ((PiLp.norm_apply_le _ i).trans (hbd _))
        ((PiLp.norm_apply_le _ i).trans (hbd _)) (norm_nonneg _) hL)
  have hsum_eq : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        f (Real.cos θ • q.1 - Real.sin θ • q.2) * ⟪grad q.1, q.2⟫) =
      fun q => ∑ i : ι, grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2)) :=
    funext fun q => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  have hin : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫) =
      fun q => ∑ i : ι, grad q.1 i * grad (Real.cos θ • q.1 - Real.sin θ • q.2) i :=
    funext fun q => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum_eq, integral_finsetSum univ fun i _ => hterm_int i,
    show ∑ i : ι, ∫ q, grad q.1 i * (q.2 i * f (Real.cos θ • q.1 - Real.sin θ • q.2))
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) =
      -Real.sin θ * ∫ q, ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) from by
      rw [hin, integral_finsetSum univ fun i _ => hgterm_int i, mul_sum]
      exact sum_congr rfl fun i _ =>
        poincare_stein_coord_eq hf hgrad_cont hbd i (hterm_int i) (hgterm_int i)]
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_nonneg))
  have hinner_bd (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      |⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫| ≤ L ^ 2 := by
    rw [sq]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd _) (hbd _) (norm_nonneg _) hL)
  have hin_le : ∫ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ⟪grad q.1, grad (Real.cos θ • q.1 - Real.sin θ • q.2)⟫
      ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤ L ^ 2 :=
    (integral_mono
      ((integrable_const (L ^ 2)).mono' (by fun_prop)
        (ae_of_all _ fun q => by simpa only [Real.norm_eq_abs] using hinner_bd q))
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
  have hnorm_sum : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => ‖p.1‖ + ‖p.2‖)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    ((integrable_norm_stdGaussian ι).comp_fst _).add ((integrable_norm_stdGaussian ι).comp_snd _)
  have hnorm_sq : Integrable
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => 2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    (((integrable_norm_sq_stdGaussian ι).comp_fst _).const_mul 2).add
      ((integrable_norm_sq_stdGaussian ι).comp_snd _)
  have hF_int (θ : ℝ) : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      f p.1 * f (Real.cos θ • p.1 + Real.sin θ • p.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    ((integrable_const (|f 0| ^ 2)).fun_add
      ((hnorm_sum.const_mul (2 * |f 0| * L)).fun_add (hnorm_sq.const_mul (L ^ 2)))).mono'
      (by fun_prop) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        have hc := norm_linComb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) p.1 p.2
        have h2 : |f (Real.cos θ • p.1 + Real.sin θ • p.2)| ≤ |f 0| + L * (‖p.1‖ + ‖p.2‖) :=
          (hlin _).trans (by nlinarith only [hc, hL])
        have h3 := mul_le_mul (hlin p.1) h2 (abs_nonneg _) (by positivity)
        have hpos2 : 0 ≤ |f 0| * L * ‖p.2‖ := by positivity
        nlinarith only [h3, hpos2, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg L])
  refine ⟨hF_int, fun θ => ?_⟩
  have hF'_bd (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ) :
      ‖f p.1 * ⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
        (-Real.sin t) • p.1 + Real.cos t • p.2⟫‖ ≤
      |f 0| * L * (‖p.1‖ + ‖p.2‖) + L ^ 2 * (2 * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hc := norm_linComb_le (abs_neg (Real.sin t) ▸ Real.abs_sin_le_one t)
      (Real.abs_cos_le_one t) p.1 p.2
    have hin := (abs_real_inner_le_norm (grad (Real.cos t • p.1 + Real.sin t • p.2)) _).trans
      (mul_le_mul (hbd _) hc (norm_nonneg _) hL)
    have hp := mul_le_mul (hlin p.1) hin (abs_nonneg _) (by positivity)
    nlinarith only [hp, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg L]
  have hpt (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ) :
      HasDerivAt (fun s => f p.1 * f (Real.cos s • p.1 + Real.sin s • p.2))
        (f p.1 * ⟪grad (Real.cos t • p.1 + Real.sin t • p.2),
          (-Real.sin t) • p.1 + Real.cos t • p.2⟫) t :=
    (((hf _).comp_hasDerivAt t (((Real.hasDerivAt_cos t).smul_const p.1).fun_add
      ((Real.hasDerivAt_sin t).smul_const p.2))).const_mul (f p.1)).congr_deriv
      (by simp only [innerSL_apply_apply])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hF_int t).aestronglyMeasurable) (hF_int θ)
    (by fun_prop) (ae_of_all _ fun p t _ => hF'_bd p t)
    ((hnorm_sum.const_mul (|f 0| * L)).fun_add (hnorm_sq.const_mul (L ^ 2)))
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
  have hψ_d (θ : ℝ) : HasDerivAt ψ
      ((∫ p, f p.1 * ⟪grad (Real.cos θ • p.1 + Real.sin θ • p.2),
        (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))) +
        L ^ 2 * Real.sin θ) θ := by
    convert (hphi_d θ).sub ((Real.hasDerivAt_cos θ).const_mul (L ^ 2)) using 1
    ring
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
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
    have h0 : F 0 = fun p => f p.1 ^ 2 := funext fun p => by
      simp only [F, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, sq]
    rw [h0, integral_prod _ (h0 ▸ hF_int 0)]
    simp only [integral_const, probReal_univ, one_smul]
  have hphipi2 : ∫ p, F (Real.pi / 2) p ∂((stdGaussian (EuclideanSpace ℝ ι)).prod
      (stdGaussian (EuclideanSpace ℝ ι))) = (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
    rw [show F (Real.pi / 2) = fun p => f p.1 * f p.2 from funext fun p => by
      simp only [F, Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add],
      integral_prod_mul, sq]
  set m := ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)
  have hvar : ∫ x, (f x - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) - m ^ 2 := by
    rw [show (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 from
        funext fun _ => by ring,
      integral_add (f := fun x => f x ^ 2 - (2 * m) * f x)
        (hf2_int.sub (hf_int.const_mul (2 * m))) (integrable_const (m ^ 2)),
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
    simpa only [sup'_singleton] using
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι => ⟪v a, z⟫)
  | cons a s ha hs ih =>
    rw [show (fun z : EuclideanSpace ℝ ι => (s.cons a ha).sup' (cons_nonempty ha)
        (fun w => ⟪v w, z⟫)) = fun z => max ⟪v a, z⟫ (s.sup' hs (fun w => ⟪v w, z⟫)) from
      funext fun z => sup'_cons hs _]
    fun_prop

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
  have hZ_pos (x : EuclideanSpace ℝ ι) : 0 < Z x := sum_pos (fun _ _ => Real.exp_pos _) hS
  have hf_d (x : EuclideanSpace ℝ ι) : HasFDerivAt f (innerSL ℝ (grad x)) x := by
    have hterm (w : α) (_ : w ∈ S) :
        HasFDerivAt (fun y : EuclideanSpace ℝ ι => Real.exp (β * ⟪v w, y⟫))
          ((Real.exp (β * ⟪v w, x⟫) * β) • innerSL ℝ (v w)) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι => β * ⟪v w, y⟫)
          (β • innerSL ℝ (v w)) x := (innerSL ℝ (v w)).hasFDerivAt.const_mul β
      simpa only [smul_smul] using h1.exp
    convert ((HasFDerivAt.fun_sum hterm).log (hZ_pos x).ne').const_mul β⁻¹ using 1
    ext u
    simp only [grad, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
      Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, sum_inner, real_inner_smul_left, mul_sum]
    exact sum_congr rfl fun w _ => by
      dsimp only [Z]
      field_simp [hβ.ne', (hZ_pos x).ne']
  have hgrad_bd (x : EuclideanSpace ℝ ι) : ‖grad x‖ ≤ L :=
    calc ‖grad x‖ ≤ ∑ w ∈ S, ‖(Real.exp (β * ⟪v w, x⟫) / Z x) • v w‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ S, (Real.exp (β * ⟪v w, x⟫) / Z x) * L := sum_le_sum fun w hw => by
          have hp : 0 < Real.exp (β * ⟪v w, x⟫) / Z x := div_pos (Real.exp_pos _) (hZ_pos x)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
          exact mul_le_mul_of_nonneg_left (hv w hw) hp.le
      _ = L := by rw [← sum_mul, ← sum_div, div_self (hZ_pos x).ne', one_mul]
  refine ⟨hf_d, (by fun_prop (disch := exact fun x => (hZ_pos x).ne')), hgrad_bd, fun z => ?_⟩
  obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
  have hlo : S.sup' hS (fun w => ⟪v w, z⟫) ≤ f z := by
    have h1 := Real.log_le_log (Real.exp_pos _)
      (single_le_sum (f := fun w => Real.exp (β * ⟪v w, z⟫)) (fun _ _ => by positivity) hw₀)
    rw [Real.log_exp] at h1
    exact hmax.trans_le (by simpa only [inv_mul_cancel_left₀ hβ.ne'] using
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β⁻¹))
  have hhi : f z - S.sup' hS (fun w => ⟪v w, z⟫) ≤ Real.log S.card / β := by
    set Fz := S.sup' hS (fun w => ⟪v w, z⟫)
    have hle : Z z ≤ (S.card : ℝ) * Real.exp (β * Fz) :=
      (sum_le_sum fun w hw => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (le_sup' (fun w => ⟪v w, z⟫) hw) hβ.le)).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have h2 := Real.log_le_log (hZ_pos z) hle
    rw [Real.log_mul (Nat.cast_pos.2 hS.card_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β⁻¹)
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
      (by fun_prop) fun z => by linarith only [hflin z, abs_sub (f z) mβ]
  have hF_sub2 (c : ℝ) : Integrable (fun z => (F z - c) ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_sq_of_linear_growth_stdGaussian (A := |c|) (B := L)
      (by fun_prop) fun z => by linarith only [hFlin z, abs_sub (F z) c]
  have hmin : ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫ z, (F z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
    have h0 : ∫ z, (F z - m) ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
      rw [integral_sub hF_int (integrable_const m), integral_const, probReal_univ, one_smul,
        sub_self]
    have hlin_m : Integrable (fun z => (2 * (m - mβ)) * (F z - m))
        (stdGaussian (EuclideanSpace ℝ ι)) := (hF_int.sub (integrable_const m)).const_mul _
    rw [show (fun z => (F z - mβ) ^ 2) =
          fun z => (F z - m) ^ 2 + (2 * (m - mβ)) * (F z - m) + (m - mβ) ^ 2 from
        funext fun _ => by ring,
      integral_add ((hF_sub2 m).fun_add hlin_m) (integrable_const _),
      integral_add (hF_sub2 m) hlin_m, integral_const_mul, h0, mul_zero,
      add_zero, integral_const, probReal_univ, one_smul]
    nlinarith only [sq_nonneg (m - mβ)]
  have habs : ∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι) ≤ L := by
    have hsq : (∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤
        ∫ z, (f z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
      simpa only [Function.comp_def, sq_abs] using
        (convexOn_pow 2).map_integral_le (μ := stdGaussian (EuclideanSpace ℝ ι))
          (continuous_pow 2).continuousOn isClosed_Ici
          (ae_of_all _ fun z => abs_nonneg (f z - mβ)) hf_sub.norm
          (by simpa only [Function.comp_def, sq_abs] using hf_sub2)
    nlinarith only [hsq, hvar_f, hL,
      integral_nonneg (μ := stdGaussian (EuclideanSpace ℝ ι)) fun z => abs_nonneg (f z - mβ)]
  have hmul_abs := hf_sub.abs.const_mul (2 * e)
  calc ∫ z, (F z - m) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)
      ≤ ∫ z, (F z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := hmin
    _ ≤ ∫ z, ((f z - mβ) ^ 2 + (2 * e) * |f z - mβ| + e ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ ι) :=
        integral_mono (hF_sub2 mβ)
          ((hf_sub2.fun_add hmul_abs).fun_add (integrable_const (e ^ 2))) fun z => by
          obtain ⟨h0, h1⟩ := hbr z
          rw [show F z - mβ = (f z - mβ) - (f z - F z) by ring]
          nlinarith only [h0, h1, neg_abs_le (f z - mβ), le_abs_self (f z - mβ)]
    _ = (∫ z, (f z - mβ) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) +
          (2 * e) * (∫ z, |f z - mβ| ∂stdGaussian (EuclideanSpace ℝ ι)) + e ^ 2 := by
        rw [integral_add (hf_sub2.fun_add hmul_abs) (integrable_const (e ^ 2)),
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
  have hL : 0 ≤ L := hS.elim fun w hw => (norm_nonneg (v w)).trans (hv w hw)
  have hF_lin (z : EuclideanSpace ℝ ι) : |S.sup' hS (fun w => ⟪v w, z⟫)| ≤ 0 + L * ‖z‖ := by
    rw [zero_add]
    exact sup'_inner_abs_le hS v hv z
  have htend : Filter.Tendsto (fun β : ℝ => (L + Real.log S.card / β) ^ 2)
      Filter.atTop (nhds (L ^ 2)) := by
    simpa only [add_zero, id_eq] using
      ((tendsto_const_nhds.div_atTop Filter.tendsto_id).const_add L).pow 2
  refine ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨1, fun β hβ => ?_⟩)
  have hβpos : 0 < β := by linarith
  obtain ⟨hf_d, hgrad_cont, hgrad_bd, hbr⟩ := logSumExp_hasFDerivAt_and_bound hS v hv hβpos
  exact variance_le_of_uniform_approx hL (div_nonneg (Real.log_natCast_nonneg S.card) hβpos.le)
    (continuous_sup'_inner hS v) hF_lin
    (continuous_iff_continuousAt.2 fun x => (hf_d x).continuousAt)
    (linear_growth_of_hasFDerivAt hf_d hgrad_bd)
    (integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian hf_d hgrad_cont hgrad_bd) hbr

/-! ### 3. Gaussian finite-maximum expectation upper bound -/

private theorem integrable_exp_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (t : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (t * ⟪u, z⟫))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine (integrable_map_measure (g := fun r : ℝ => Real.exp (t * r))
    (f := fun z : EuclideanSpace ℝ ι => ⟪u, z⟫) (by fun_prop) (by fun_prop)).1 ?_
  rw [stdGaussian_map_inner]
  exact integrable_exp_mul_gaussianReal t

private theorem integral_exp_mul_inner_stdGaussian {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (t : ℝ) :
    ∫ z, Real.exp (t * ⟪u, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) =
      Real.exp (‖u‖ ^ 2 * t ^ 2 / 2) := by
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ ι => ⟪u, z⟫)
      (gaussianReal 0 (‖u‖₊ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, stdGaussian_map_inner u⟩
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
  have hL : ∀ w ∈ S, ‖v w‖ ≤ Real.sqrt R := fun w hw => Real.le_sqrt_of_sq_le (hv w hw)
  have hF_int : Integrable (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_of_linear_growth_stdGaussian (continuous_sup'_inner hS v) fun z => by
      rw [zero_add]
      exact sup'_inner_abs_le hS v hL z
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [show (fun z : EuclideanSpace ℝ ι => S.sup' hS (fun w => ⟪v w, z⟫)) = fun _ => 0 from
      funext fun z => abs_nonpos_iff.1 (by
        simpa only [Real.sqrt_zero, zero_mul] using sup'_inner_abs_le hS v hL z),
      integral_zero, mul_zero, zero_mul, Real.sqrt_zero]
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hS.card_pos) with hcard1 | hcard2
    · obtain ⟨w₀, rfl⟩ := card_eq_one.1 hcard1.symm
      have hint0 : ∫ z, ⟪v w₀, z⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
        simpa only [stdGaussian_map_inner, integral_id_gaussianReal] using
          (integral_map (μ := stdGaussian (EuclideanSpace ℝ ι))
            (φ := fun z : EuclideanSpace ℝ ι => ⟪v w₀, z⟫) (f := fun t : ℝ => t)
            (by fun_prop) (by fun_prop)).symm
      simpa only [sup'_singleton, hint0] using Real.sqrt_nonneg _
    · have hlog_pos : 0 < Real.log S.card := Real.log_pos (by exact_mod_cast hcard2)
      set t : ℝ := Real.sqrt (2 * Real.log S.card / R)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hle_sum (z : EuclideanSpace ℝ ι) :
          Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫)) ≤ ∑ w ∈ S, Real.exp (t * ⟪v w, z⟫) := by
        obtain ⟨w₀, hw₀, hmax⟩ := exists_mem_eq_sup' hS (fun w => ⟪v w, z⟫)
        rw [hmax]
        exact single_le_sum (f := fun w => Real.exp (t * ⟪v w, z⟫)) (fun _ _ => by positivity) hw₀
      have hsum_int :=
        integrable_finsetSum S fun w _ => integrable_exp_mul_inner_stdGaussian (v w) t
      have hexpF : Integrable
          (fun z : EuclideanSpace ℝ ι => Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫)))
          (stdGaussian (EuclideanSpace ℝ ι)) := by
        have := continuous_sup'_inner hS v
        refine hsum_int.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hle_sum z
      have hj := convexOn_exp.map_integral_le (μ := stdGaussian (EuclideanSpace ℝ ι))
        Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => Set.mem_univ _) (hF_int.const_mul t) hexpF
      simp only [integral_const_mul] at hj
      have hup : ∫ z, Real.exp (t * S.sup' hS (fun w => ⟪v w, z⟫))
          ∂stdGaussian (EuclideanSpace ℝ ι) ≤ (S.card : ℝ) * Real.exp (R * t ^ 2 / 2) :=
        calc _ ≤ ∫ z, ∑ w ∈ S, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_mono hexpF hsum_int hle_sum
          _ = ∑ w ∈ S, ∫ z, Real.exp (t * ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ ι) :=
              integral_finsetSum S fun w _ => integrable_exp_mul_inner_stdGaussian (v w) t
          _ ≤ ∑ _w ∈ S, Real.exp (R * t ^ 2 / 2) := sum_le_sum fun w hw => by
              rw [integral_exp_mul_inner_stdGaussian]
              gcongr
              exact hv w hw
          _ = (S.card : ℝ) * Real.exp (R * t ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
      have hlog := Real.log_le_log (Real.exp_pos _) (hj.trans hup)
      rw [Real.log_exp, Real.log_mul (Nat.cast_pos.2 hS.card_pos).ne' (Real.exp_pos _).ne',
        Real.log_exp] at hlog
      have htsq : t ^ 2 = 2 * Real.log S.card / R := Real.sq_sqrt (by positivity)
      rw [show Real.log S.card + R * t ^ 2 / 2 = 2 * Real.log S.card by
        rw [htsq]
        field_simp [hRpos.ne']
        ring] at hlog
      refine ((le_div_iff₀' ht_pos).2 hlog).trans_eq ?_
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.log S.card / t), div_pow, htsq]
      congr 1
      field_simp [hRpos.ne', hlog_pos.ne']

end Cslib.Probability.Gaussian
