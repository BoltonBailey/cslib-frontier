/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Borell's Isoperimetric Theorem: the one-dimensional Two-Function Borell inequality

`CslibFrontier.Foundations.Probability.Gaussian.Borell` reduces the Two-Function Borell
inequality `E[Λ_ρ(f z, g z')] ≤ Λ_ρ(E f, E g)` in every finite dimension, and with it Borell's
Isoperimetric Theorem, to the case of one coordinate, which it takes as the hypothesis
`TwoFunctionBorellInequality ρ (Fin 1)`. This file proves that hypothesis for `0 ≤ ρ ≤ 1` by the
Ornstein–Uhlenbeck semigroup argument of Mossel and Neeman [MosselNeeman2015], so the reductions
become unconditional theorems.

Deviation from `[MosselNeeman2015]`: Mossel and Neeman treat `0 < ρ < 1` directly on `ℝⁿ`, whereas
here the semigroup proof handles dimension one (`0 < ρ < 1`), O'Donnell's Exercise 11.27
tensorization (`Borell.lean`) extends it to all finite `ι`, and `ρ = 0, 1` come from
`twoFunctionBorellInequality_zero` and `twoFunctionBorellInequality_one`.

The hypothesis `0 ≤ ρ` is needed: for `ρ = -1/2` and two opposite half-lines of Gaussian measure
`1/2`, the two-set probability is `1/3` while `Λ_ρ(1/2, 1/2) = 1/6`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.twoFunctionBorellInequality_fin_one`: the Two-Function Borell
  inequality in dimension one, for `0 ≤ ρ ≤ 1`.
* `Cslib.ForMathlib.ProbabilityTheory.twoFunctionBorellInequality_of_nonneg`,
  `Cslib.ForMathlib.ProbabilityTheory.twoSetBorellInequality_of_nonneg`: the two-function and
  two-set inequalities in every finite dimension.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant_of_ae`: Borell's
  Isoperimetric Theorem `Stab_ρ[f] ≤ Λ_ρ(E f, E f)` for `[0, 1]`-valued `f` on `ℝ^n`.
* `Cslib.ForMathlib.ProbabilityTheory.gaussianNoiseStability_le_of_integral_eq_half`: the case
  `E f = 1/2`, `Stab_ρ[f] ≤ 1/2 - arccos ρ / (2π)`.

## Proof outline

Write `U_t h (x) = E[h(t x + √(1 - t²) z)]` for the one-dimensional Gaussian noise operator, and
let `(x, y)` be a `ρ`-correlated Gaussian pair with `0 < ρ < 1`.

* *Step A (regular functions).* For `h, k : ℝ → [ε, 1 - ε]` with bounded first and second
  derivatives, `R(t) = E[Λ_ρ(U_t h (x), U_t k (y))]` is continuous on `[0, 1]` with
  `R(1) = E[Λ_ρ(h x, k y)]` and `R(0) = Λ_ρ(E h, E k)`. On `(0, 1)` it is differentiable:
  `∂ₜ U_t h (x) = x U_t h' (x) - t U_t h'' (x)` by Stein's lemma, and a Gaussian integration by
  parts in each coordinate of `(x, y)` gives `R'(t) = t E[v ⬝ᵥ (H_ρ Λ_ρ) v]` with
  `v = (U_t h' (x), U_t k' (y))` and `H_ρ Λ_ρ` the `ρ`-Hessian at `(U_t h (x), U_t k (y))`. The
  quadratic form is nonpositive (`dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos`), so `R`
  is antitone and `R(1) ≤ R(0)`.
* *Step B (measurable functions).* For measurable `f, g : ℝ → [ε, 1 - ε]`, the functions `U_r f`
  and `U_r g` with `0 < r < 1` are regular (differentiate the Gaussian density under the
  integral), have the same means as `f` and `g`, and converge to them in `L¹` as `r → 1⁻`
  (`tendsto_eLpNorm_gaussianNoiseOp_sub`); since `Λ_ρ` is `1`-Lipschitz in each argument, Step A
  passes to the limit. Finally `[0, 1]`-valued functions are approximated uniformly by
  `ε + (1 - 2ε) f`.

## References

* [E. Mossel and J. Neeman, *Robust optimality of Gaussian noise stability*][MosselNeeman2015]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Cslib.ForMathlib.ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### The one-dimensional Ornstein–Uhlenbeck average -/

/-- `ouAvg t h x = E[h (t x + √(1 - t²) z)]` for a standard Gaussian `z`: the Gaussian noise
operator `gaussianNoiseOp t` in one dimension, written on `ℝ` so that it can be differentiated in
`x` and in `t` with `deriv`. -/
private noncomputable def ouAvg (t : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, h (t * x + √(1 - t ^ 2) * z) ∂gaussianReal 0 1

private theorem hasDerivAt_sqrt_one_sub_sq {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun τ : ℝ => √(1 - τ ^ 2)) (-(t / √(1 - t ^ 2))) t := by
  have hpos : 0 < 1 - t ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one t).2 ht)
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp t
    (by simpa using (hasDerivAt_pow 2 t).const_sub 1)).congr_deriv ?_
  field_simp [(sqrt_pos.2 hpos).ne']

private theorem integrable_comp_affine {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (a b : ℝ) :
    Integrable (fun z : ℝ => h (a + b * z)) (gaussianReal 0 1) :=
  Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable C
    (ae_of_all _ fun _ => hC _)

private theorem abs_ouAvg_le {h : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |h x| ≤ C) (t x : ℝ) :
    |ouAvg t h x| ≤ C := by
  simpa [ouAvg] using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun z => h (t * x + √(1 - t ^ 2) * z)) (ae_of_all _ fun _ => hC _)

private theorem ouAvg_mem_Icc {h : ℝ → ℝ} (hm : Measurable h) {a b : ℝ}
    (hI : ∀ x, h x ∈ Icc a b) (t x : ℝ) : ouAvg t h x ∈ Icc a b := by
  have hint := integrable_comp_affine hm (fun y => abs_le_max_abs_abs (hI y).1 (hI y).2)
    (t * x) √(1 - t ^ 2)
  exact ⟨by simpa [ouAvg] using integral_mono (integrable_const a) hint fun _ => (hI _).1,
    by simpa [ouAvg] using integral_mono hint (integrable_const b) fun _ => (hI _).2⟩

/-- Differentiating `ouAvg t h` in the space variable: `(U_t h)' = t U_t h'`. -/
private theorem hasDerivAt_ouAvg {h : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ h)
    (hb : ∀ x, |deriv h x| ≤ C) (hh : ∀ x, |h x| ≤ C) (t x : ℝ) :
    HasDerivAt (ouAvg t h) (t * ouAvg t (deriv h) x) x := by
  have hm : Measurable h := hd.continuous.measurable
  change HasDerivAt (fun y => ∫ z, h (t * y + √(1 - t ^ 2) * z) ∂gaussianReal 0 1) _ x
  simpa only [ouAvg, integral_const_mul] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaussianReal 0 1) (F := fun y z => h (t * y + √(1 - t ^ 2) * z))
    (F' := fun y z => t * deriv h (t * y + √(1 - t ^ 2) * z)) (x₀ := x)
    (bound := fun _ => |t| * C) univ_mem
    (Eventually.of_forall fun _ => (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_comp_affine hm hh _ _) (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_of_all _ fun z y _ => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg t))
    (integrable_const _) (ae_of_all _ fun z y _ =>
      ((hd _).hasDerivAt.comp y
        (by simpa using ((hasDerivAt_id y).const_mul t).add_const (√(1 - t ^ 2) * z))).congr_deriv
        (mul_comm _ _))).2

/-- Differentiating `ouAvg t h x` in the time variable: for `0 < t < 1`,
`∂ₜ (U_t h)(x) = x U_t h'(x) - t U_t h''(x)`, by Stein's lemma. -/
private theorem hasDerivAt_ouAvg_left {h : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ h)
    (hd' : Differentiable ℝ (deriv h)) (hb : ∀ x, |deriv h x| ≤ C)
    (hb' : ∀ x, |deriv (deriv h) x| ≤ C) (hh : ∀ x, |h x| ≤ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (x : ℝ) :
    HasDerivAt (fun τ => ouAvg τ h x)
      (x * ouAvg t (deriv h) x - t * ouAvg t (deriv (deriv h)) x) t := by
  have hm : Measurable h := hd.continuous.measurable
  have hm' : Measurable (deriv h) := hd'.continuous.measurable
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  set u : ℝ := (1 + t) / 2 with hu
  have hu1 : u < 1 := by linarith
  have htu : t < u := by linarith
  have hσu : 0 < √(1 - u ^ 2) := sqrt_pos.2 (by nlinarith)
  have hσt : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by nlinarith)
  have hzf : Integrable (fun z : ℝ => z * deriv h (t * x + √(1 - t ^ 2) * z))
      (gaussianReal 0 1) :=
    hid.mul_bdd (by fun_prop : Measurable _).aestronglyMeasurable (c := C)
      (ae_of_all _ fun _ => hb _)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun τ z => h (τ * x + √(1 - τ ^ 2) * z))
    (F' := fun τ z => deriv h (τ * x + √(1 - τ ^ 2) * z) * (x - τ / √(1 - τ ^ 2) * z))
    (x₀ := t) (bound := fun z => C * (|x| + (√(1 - u ^ 2))⁻¹ * |z|)) (s := Ioo 0 u)
    (Ioo_mem_nhds ht0 htu)
    (Eventually.of_forall fun _ => (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_comp_affine hm hh _ _) (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_of_all _ fun z τ hτ => by
      have hστ : √(1 - u ^ 2) ≤ √(1 - τ ^ 2) := sqrt_le_sqrt (by nlinarith [hτ.1, hτ.2])
      have hratio : τ / √(1 - τ ^ 2) ≤ (√(1 - u ^ 2))⁻¹ :=
        (div_le_div₀ zero_le_one (by linarith [hτ.2]) hσu hστ).trans_eq (one_div _)
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      refine mul_le_mul (hb _) ((abs_sub _ _).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans (hh 0))
      rw [abs_mul, abs_of_nonneg (div_nonneg hτ.1.le (sqrt_nonneg _))]
      gcongr)
    (((integrable_const |x|).add (hid.abs.const_mul _)).const_mul C)
    (ae_of_all _ fun z τ hτ =>
      ((hd _).hasDerivAt.comp τ (((hasDerivAt_id τ).mul_const x).add
        ((hasDerivAt_sqrt_one_sub_sq
          (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).mul_const z))).congr_deriv
        (by
          simp only [Pi.add_apply, id_eq]
          ring))).2
  refine key.congr_deriv ?_
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1)
    (f := fun z => deriv h (t * x + √(1 - t ^ 2) * z))
    (f' := fun z => √(1 - t ^ 2) * deriv (deriv h) (t * x + √(1 - t ^ 2) * z))
    (fun z => ((hd' _).hasDerivAt.comp z
      (by simpa using ((hasDerivAt_id z).const_mul √(1 - t ^ 2)).const_add (t * x))).congr_deriv
      (mul_comm _ _))
    (integrable_comp_affine hm' hb _ _) (by simpa using hzf)
    ((integrable_comp_affine (measurable_deriv _) hb' _ _).const_mul _)
  simp only [sub_zero, NNReal.coe_one, one_mul, integral_const_mul] at hstein
  rw [show (fun z => deriv h (t * x + √(1 - t ^ 2) * z) * (x - t / √(1 - t ^ 2) * z)) =
      fun z => x * deriv h (t * x + √(1 - t ^ 2) * z) -
        t / √(1 - t ^ 2) * (z * deriv h (t * x + √(1 - t ^ 2) * z)) from funext fun _ => by ring,
    integral_sub ((integrable_comp_affine hm' hb _ _).const_mul _) (hzf.const_mul _),
    integral_const_mul, integral_const_mul, hstein]
  change x * ouAvg t (deriv h) x -
    t / √(1 - t ^ 2) * (√(1 - t ^ 2) * ouAvg t (deriv (deriv h)) x) = _
  field_simp [hσt.ne']

/-! ### Mean preservation, `L¹` convergence, and the transfer to `Fin 1` -/

/-- `ouAvg t f` is measurable for measurable `f`. -/
private theorem measurable_ouAvg {f : ℝ → ℝ} (hm : Measurable f) (t : ℝ) :
    Measurable (ouAvg t f) :=
  (by fun_prop : Measurable fun p : ℝ × ℝ =>
    f (t * p.1 + √(1 - t ^ 2) * p.2)).stronglyMeasurable.integral_prod_right'.measurable

/-- The identification `(Fin 1 → ℝ) ≃ᵐ ℝ` carries the one-dimensional standard Gaussian product
measure to the standard Gaussian on the line. -/
private theorem measurePreserving_funUnique_fin_one :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) := by
  convert measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)

/-- In one dimension the Gaussian noise operator is `ouAvg`. -/
private theorem gaussianNoiseOp_comp_funUnique (f : ℝ → ℝ) (r : ℝ) (z : Fin 1 → ℝ) :
    gaussianNoiseOp r (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) z =
      ouAvg r f (MeasurableEquiv.funUnique (Fin 1) ℝ z) :=
  measurePreserving_funUnique_fin_one.integral_comp'
    fun y => f (r * MeasurableEquiv.funUnique (Fin 1) ℝ z + √(1 - r ^ 2) * y)

/-- The Ornstein–Uhlenbeck average preserves the Gaussian mean. -/
private theorem integral_ouAvg {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    {r : ℝ} (hr : |r| ≤ 1) :
    ∫ x, ouAvg r f x ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 := by
  have hF : Integrable (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    Integrable.of_bound (hm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable M
      (ae_of_all _ fun _ => hb _)
  rw [← measurePreserving_funUnique_fin_one.integral_comp' (ouAvg r f),
    ← measurePreserving_funUnique_fin_one.integral_comp' f]
  simpa only [Function.comp_apply, ← gaussianNoiseOp_comp_funUnique] using
    integral_gaussianNoiseOp hr hF

/-- `ouAvg r f → f` in `L¹(γ)` as `r → 1⁻`, for bounded measurable `f`. -/
private theorem tendsto_integral_abs_ouAvg_sub {f : ℝ → ℝ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun r => ∫ x, |ouAvg r f x - f x| ∂gaussianReal 0 1) (𝓝[<] 1) (𝓝 0) := by
  have hF : Integrable (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    Integrable.of_bound (hm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable M
      (ae_of_all _ fun _ => hb _)
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_gaussianNoiseOp_sub hF)
  rw [ENNReal.toReal_zero] at h0
  refine h0.congr fun r => ?_
  have hmeas : AEStronglyMeasurable (fun x => ouAvg r f x - f x) (gaussianReal 0 1) :=
    ((measurable_ouAvg hm r).sub hm).aestronglyMeasurable
  change (eLpNorm _ 1 _).toReal = ∫ x, ‖ouAvg r f x - f x‖ ∂gaussianReal 0 1
  rw [show gaussianNoiseOp r (f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) -
      f ∘ MeasurableEquiv.funUnique (Fin 1) ℝ =
        (fun x => ouAvg r f x - f x) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ from
      funext fun z => by
        simp only [Pi.sub_apply, Function.comp_apply, gaussianNoiseOp_comp_funUnique],
    eLpNorm_comp_measurePreserving (p := 1) hmeas measurePreserving_funUnique_fin_one,
    eLpNorm_one_eq_lintegral_eNorm hmeas]
  exact (integral_norm_eq_lintegral_eNorm hmeas).symm

/-- The Two-Function Borell inequality on the real line gives the predicate
`TwoFunctionBorellInequality ρ (Fin 1)`. -/
private theorem twoFunctionBorellInequality_fin_one_of_real {ρ : ℝ}
    (h : ∀ f g : ℝ → ℝ, Measurable f → Measurable g → (∀ x, f x ∈ Icc 0 1) →
      (∀ x, g x ∈ Icc 0 1) →
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
        gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1)) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rw [twoFunctionBorellInequality_iff]
  intro F G hF hG hF01 hG01
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmap : (correlatedGaussianPi (Fin 1) ρ).map (MeasurableEquiv.prodCongr e e) =
      correlatedGaussian ρ := correlatedGaussianPi_map_eval (ι := Fin 1) ρ 0
  have key := h (F ∘ e.symm) (G ∘ e.symm) (hF.comp e.symm.measurable)
    (hG.comp e.symm.measurable) (fun _ => hF01 _) (fun _ => hG01 _)
  simp only [Function.comp_apply] at key
  rw [(measurePreserving_funUnique_fin_one.symm e).integral_comp' F,
    (measurePreserving_funUnique_fin_one.symm e).integral_comp' G, ← hmap,
    integral_map_equiv] at key
  change ∫ p, gaussianQuadrant ρ (F (e.symm (e p.1))) (G (e.symm (e p.2)))
    ∂correlatedGaussianPi (Fin 1) ρ ≤ _ at key
  simpa only [e.symm_apply_apply] using key

/-! ### Polynomially weighted Gaussian averages and smoothness of `ouAvg` -/

/-- `polyAvg F p u = E[F (u + z) p(z)]` for a standard Gaussian `z`: a Gaussian average of a
translate of `F`, weighted by a polynomial. Differentiating in `u` only changes the weight
(`hasDerivAt_polyAvg`), which is what makes `ouAvg r f` smooth for merely measurable `f`. -/
private noncomputable def polyAvg (F : ℝ → ℝ) (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  ∫ z, F (u + z) * p.eval z ∂gaussianReal 0 1

/-- `polyAvg` as a Lebesgue integral in which `u` only enters through the Gaussian weight. -/
private theorem polyAvg_eq_integral (F : ℝ → ℝ) (p : Polynomial ℝ) (u : ℝ) :
    polyAvg F p u = ∫ w, F w * (φ (w - u) * p.eval (w - u)) := by
  rw [polyAvg, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub_right_eq_self _ u]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul, add_sub_cancel]
  ring

/-- A polynomial times `exp (-v² / 4)` is bounded. -/
private theorem exists_abs_eval_mul_exp_le (p : Polynomial ℝ) :
    ∃ C, ∀ v : ℝ, |p.eval v| * rexp (-v ^ 2 / 4) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, h₁⟩ := hp
    obtain ⟨C₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, fun v => ?_⟩
    rw [Polynomial.eval_add]
    nlinarith [abs_add_le (p.eval v) (q.eval v), exp_pos (-v ^ 2 / 4), h₁ v, h₂ v]
  | monomial n a =>
    refine ⟨|a| * (n.factorial * rexp 1), fun v => ?_⟩
    have h1 : |v| ^ n ≤ n.factorial * rexp |v| := by
      have := Real.pow_div_factorial_le_exp |v| (abs_nonneg v) n
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have h2 : rexp |v| * rexp (-v ^ 2 / 4) ≤ rexp 1 := by
      real_log [sq_nonneg (|v| - 2), sq_abs v]
    rw [Polynomial.eval_monomial, abs_mul, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity))) (abs_nonneg a)

/-- The integrand of `polyAvg_eq_integral` is dominated by a fixed Gaussian, uniformly for `u`
within distance `1` of `u₀`. -/
private theorem exists_abs_mul_gaussianPDFReal_mul_eval_le {F : ℝ → ℝ} {M : ℝ}
    (hb : ∀ x, |F x| ≤ M) (q : Polynomial ℝ) :
    ∃ C, ∀ u₀ u w : ℝ, |u - u₀| < 1 →
      |F w * (φ (w - u) * q.eval (w - u))| ≤ C * rexp (-(1 / 8) * (w - u₀) ^ 2) := by
  obtain ⟨C, hC⟩ := exists_abs_eval_mul_exp_le q
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine ⟨M * ((√(2 * π))⁻¹ * (C * rexp (1 / 4))), fun u₀ u w hu => ?_⟩
  have hφ : φ (w - u) =
      (√(2 * π))⁻¹ * (rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    real_log
  have hexp : rexp (-(w - u) ^ 2 / 4) ≤ rexp (1 / 4) * rexp (-(1 / 8) * (w - u₀) ^ 2) := by
    have h1 := abs_lt.1 hu
    real_log [sq_nonneg (w - u₀ - 2 * (u - u₀)),
      mul_pos (by linarith [h1.2] : 0 < 1 - (u - u₀)) (by linarith [h1.1] : 0 < 1 + (u - u₀))]
  rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), hφ,
    show |F w| * ((√(2 * π))⁻¹ * (rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4)) *
        |q.eval (w - u)|) =
      |F w| * ((√(2 * π))⁻¹ *
        (|q.eval (w - u)| * rexp (-(w - u) ^ 2 / 4) * rexp (-(w - u) ^ 2 / 4))) by ring,
    show M * ((√(2 * π))⁻¹ * (C * rexp (1 / 4))) * rexp (-(1 / 8) * (w - u₀) ^ 2) =
      M * ((√(2 * π))⁻¹ * (C * (rexp (1 / 4) * rexp (-(1 / 8) * (w - u₀) ^ 2)))) by ring]
  gcongr
  exacts [hb w, hC _]

/-- **Differentiating a polynomially weighted Gaussian average**: for bounded measurable `F`,
`d/du E[F (u + z) p(z)] = E[F (u + z) (z p(z) - p'(z))]`. -/
private theorem hasDerivAt_polyAvg {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hb : ∀ x, |F x| ≤ M) (p : Polynomial ℝ) (u : ℝ) :
    HasDerivAt (polyAvg F p) (polyAvg F (Polynomial.X * p - Polynomial.derivative p) u) u := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_mul_gaussianPDFReal_mul_eval_le hb p
  obtain ⟨C₂, hC₂⟩ := exists_abs_mul_gaussianPDFReal_mul_eval_le hb
    (Polynomial.X * p - Polynomial.derivative p)
  have hint (C : ℝ) : Integrable fun w : ℝ => C * rexp (-(1 / 8) * (w - u) ^ 2) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right u).const_mul C
  have hmeas (q : Polynomial ℝ) (y : ℝ) :
      AEStronglyMeasurable (fun w => F w * (φ (w - y) * q.eval (w - y))) volume := by
    have := q.continuous.measurable
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  rw [show polyAvg F p = fun y => ∫ w, F w * (φ (w - y) * p.eval (w - y)) from
      funext (polyAvg_eq_integral F p), polyAvg_eq_integral]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w => F w * (φ (w - y) * p.eval (w - y)))
    (F' := fun y w => F w *
      (φ (w - y) * (Polynomial.X * p - Polynomial.derivative p).eval (w - y)))
    (x₀ := u) (bound := fun w => C₂ * rexp (-(1 / 8) * (w - u) ^ 2))
    (s := Ioo (u - 1) (u + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (hmeas p))
    ((hint C₁).mono' (hmeas p u) (ae_of_all _ fun w => hC₁ u u w (by simp)))
    (hmeas _ u)
    (ae_of_all _ fun w y hy => hC₂ u y w (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    (hint C₂)
    (ae_of_all _ fun w y _ => by
      have h1 : HasDerivAt (fun y : ℝ => w - y) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub w
      have hφ : HasDerivAt φ (-(w - y) * φ (w - y)) (w - y) := by
        simpa using hasDerivAt_gaussianPDFReal 0 1 (w - y)
      refine (((hφ.comp y h1).mul ((Polynomial.hasDerivAt p (w - y)).comp y h1)).const_mul
        (F w)).congr_deriv ?_
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      ring)).2

/-- The chain rule for `hasDerivAt_polyAvg` along `y ↦ c y`. -/
private theorem hasDerivAt_polyAvg_comp_mul {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hb : ∀ x, |F x| ≤ M) (p : Polynomial ℝ) (c x : ℝ) :
    HasDerivAt (fun y => polyAvg F p (c * y))
      (c * polyAvg F (Polynomial.X * p - Polynomial.derivative p) (c * x)) x :=
  ((hasDerivAt_polyAvg hm hb p (c * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul c)).congr_deriv (mul_comm _ _)

/-- A polynomially weighted Gaussian average of a bounded function is bounded. -/
private theorem abs_polyAvg_le {F : ℝ → ℝ} {M : ℝ} (hb : ∀ x, |F x| ≤ M) (p : Polynomial ℝ)
    (u : ℝ) : |polyAvg F p u| ≤ M * ∫ z, |p.eval z| ∂gaussianReal 0 1 :=
  (norm_integral_le_of_norm_le (f := fun z => F (u + z) * p.eval z)
    ((integrable_eval_gaussianReal p).abs.const_mul M)
    (ae_of_all _ fun z => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))).trans_eq (integral_const_mul _ _)

/-- Regularity package for the semigroup argument: `h` is twice differentiable, `h`, `h'` and
`h''` are bounded by `C`, and `h` takes values in `[ε, 1 - ε]`. -/
private structure Nice (h : ℝ → ℝ) (ε C : ℝ) : Prop where
  diff : Differentiable ℝ h
  diff' : Differentiable ℝ (deriv h)
  bd : ∀ x, |h x| ≤ C
  bd' : ∀ x, |deriv h x| ≤ C
  bd'' : ∀ x, |deriv (deriv h) x| ≤ C
  mem : ∀ x, h x ∈ Icc ε (1 - ε)

private theorem Nice.mono {h : ℝ → ℝ} {ε C C' : ℝ} (hh : Nice h ε C) (hC : C ≤ C') :
    Nice h ε C' :=
  ⟨hh.diff, hh.diff', fun x => (hh.bd x).trans hC, fun x => (hh.bd' x).trans hC,
    fun x => (hh.bd'' x).trans hC, hh.mem⟩

/-- **Smoothing**: for measurable `f : ℝ → [ε, 1 - ε]` and `|r| < 1`, the Ornstein–Uhlenbeck
average `ouAvg r f` satisfies `Nice`. -/
private theorem nice_ouAvg {f : ℝ → ℝ} (hm : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hfm : ∀ x, f x ∈ Icc ε (1 - ε)) {r : ℝ} (hr : |r| < 1) :
    ∃ C, Nice (ouAvg r f) ε C := by
  have hσ : 0 < √(1 - r ^ 2) := sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one r).2 hr))
  have hb : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hfm x).1], by linarith [(hfm x).2]⟩
  set σ := √(1 - r ^ 2)
  set c := r / σ
  set F : ℝ → ℝ := fun w => f (σ * w)
  set p₁ : Polynomial ℝ := Polynomial.X * 1 - Polynomial.derivative 1
  set p₂ : Polynomial ℝ := Polynomial.X * p₁ - Polynomial.derivative p₁
  have h := hasDerivAt_polyAvg_comp_mul (hm.comp (measurable_const_mul σ)) (fun _ => hb _)
  have e0 : ouAvg r f = fun x => polyAvg F 1 (c * x) := funext fun x =>
    integral_congr_ae (ae_of_all _ fun z => by
      simp only [F, Polynomial.eval_one, mul_one, c]
      congr 1
      field_simp [hσ.ne']
      ring)
  have e1 : deriv (ouAvg r f) = fun x => c * polyAvg F p₁ (c * x) :=
    e0 ▸ funext fun x => (h 1 c x).deriv
  have e2 : deriv (deriv (ouAvg r f)) = fun x => c * (c * polyAvg F p₂ (c * x)) :=
    e1 ▸ funext fun x => ((h p₁ c x).const_mul c).deriv
  refine ⟨max 1 (max (|c| * (1 * ∫ z, |p₁.eval z| ∂gaussianReal 0 1))
      (|c| * (|c| * (1 * ∫ z, |p₂.eval z| ∂gaussianReal 0 1)))),
    e0 ▸ fun x => (h 1 c x).differentiableAt,
    e1 ▸ fun x => ((h p₁ c x).const_mul c).differentiableAt,
    fun x => (abs_ouAvg_le hb r x).trans (le_max_left _ _), fun x => ?_, fun x => ?_,
    fun x => ouAvg_mem_Icc hm hfm r x⟩
  · rw [e1, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_polyAvg_le (fun _ => hb _) p₁ _) (abs_nonneg c)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [e2, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_polyAvg_le (fun _ => hb _) p₂ _) (abs_nonneg c)) (abs_nonneg c)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Bounded measurable functions -/

/-- `BM f`: `f` is measurable and bounded. A bookkeeping predicate: sums and products of such
functions are integrable against every finite measure, with no explicit bound to track. -/
private def BM {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C

private theorem BM.mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f) (hg : BM g) :
    BM fun x => f x * g x := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.mul hgm, C * D, fun x =>
    (norm_mul _ _).trans_le
      (mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))⟩

private theorem BM.add {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f) (hg : BM g) :
    BM fun x => f x + g x := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.add hgm, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BM.const_mul {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ} (hf : BM f) :
    BM fun x => c * f x :=
  let ⟨C, hC⟩ := hf.2
  ⟨hf.1.const_mul c, ‖c‖ * C, fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩

private theorem BM.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : β → ℝ}
    (hf : BM f) {g : α → β} (hg : Measurable g) : BM fun x => f (g x) :=
  ⟨hf.1.comp hg, hf.2.imp fun _ h _ => h _⟩

private theorem BM.integrable {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : BM f)
    (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ :=
  let ⟨C, hC⟩ := hf.2
  Integrable.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC)

private theorem BM.mul_integrable {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f)
    {μ : Measure α} (hg : Integrable g μ) : Integrable (fun x => f x * g x) μ :=
  let ⟨C, hC⟩ := hf.2
  hg.bdd_mul hf.1.aestronglyMeasurable (c := C) (ae_of_all _ hC)

private theorem BM.integrable_mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : BM f)
    {μ : Measure α} (hg : Integrable g μ) : Integrable (fun x => g x * f x) μ :=
  let ⟨C, hC⟩ := hf.2
  hg.mul_bdd hf.1.aestronglyMeasurable (c := C) (ae_of_all _ hC)

/-! ### The first and second derivatives of `Λ_ρ` -/

/-- `∂Λ_ρ(α, β) / ∂α` on the open unit square (`deriv_gaussianQuadrant_left`). -/
private noncomputable abbrev qD (ρ α β : ℝ) : ℝ :=
  Φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2))

/-- `∂²Λ_ρ(α, β) / ∂α²` on the open unit square (`hasDerivAt_gaussianQuadrant_left_left`). -/
private noncomputable abbrev qDD (ρ α β : ℝ) : ℝ :=
  -(ρ / √(1 - ρ ^ 2)) * (φ (gaussianQuantile α))⁻¹ *
    φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2))

/-- `∂/∂β (∂Λ_ρ(α, β) / ∂α)` on the open unit square
(`hasDerivAt_gaussianQuadrant_left_right`). -/
private noncomputable abbrev qDM (ρ α β : ℝ) : ℝ :=
  (√(1 - ρ ^ 2))⁻¹ * (φ (gaussianQuantile β))⁻¹ *
    φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2))

private theorem hasFDerivAt_qD {ρ : ℝ} (hρ : |ρ| < 1) {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun p : ℝ × ℝ => qD ρ p.1 p.2)
      (qDD ρ α β • ContinuousLinearMap.fst ℝ ℝ ℝ + qDM ρ α β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (α, β) := by
  refine (hasFDerivAt_deriv_gaussianQuadrant_left hρ hα hβ).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hα.1 hα.2) (Ioo_mem_nhds hβ.1 hβ.2)] with p hp
  exact (deriv_gaussianQuadrant_left hρ hp.1 hp.2).symm

/-- A function continuous on the open unit square, composed with continuous maps into a compact
subsquare, is bounded and measurable. -/
private theorem bm_comp_of_continuousOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Q : ℝ → ℝ → ℝ}
    (hQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1)) {ε : ℝ} (hε : 0 < ε)
    {A B : X → ℝ} (hA : Continuous A) (hB : Continuous B) (hAm : ∀ x, A x ∈ Icc ε (1 - ε))
    (hBm : ∀ x, B x ∈ Icc ε (1 - ε)) : BM fun x => Q (A x) (B x) := by
  have hI : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun _ hx =>
    ⟨hε.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have hsub : Icc ε (1 - ε) ×ˢ Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := prod_mono hI hI
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hQ.mono hsub)
  exact ⟨(hQ.comp_continuous (hA.prodMk hB) fun x => hsub ⟨hAm x, hBm x⟩).measurable, C,
    fun x => hC (A x, B x) ⟨hAm x, hBm x⟩⟩

/-- `ρ`-concavity of `Λ_ρ` in coordinates: the quadratic form of the `ρ`-Hessian is nonpositive
(`dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos`). -/
private theorem quad_nonpos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (u v : ℝ) :
    qDD ρ α β * (u * u) + ρ * (qDM ρ α β * (u * v)) +
      (qDD ρ β α * (v * v) + ρ * (qDM ρ β α * (v * u))) ≤ 0 := by
  have h := dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos hρ0 hρ1 hα hβ ![u, v]
  rw [rhoHessian_gaussianQuadrant (abs_lt.2 ⟨by linarith, hρ1⟩) hα hβ] at h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  linarith

/-! ### Integrals against the correlated Gaussian -/

/-- Disintegrating `correlatedGaussian ρ` along its defining parametrization
`(x, z) ↦ (x, ρ x + √(1 - ρ²) z)`. -/
private theorem integral_correlatedGaussian_eq {ρ : ℝ} {F : ℝ × ℝ → ℝ}
    (hint : Integrable F (correlatedGaussian ρ)) :
    ∫ p, F p ∂correlatedGaussian ρ =
      ∫ z, ∫ x, F (x, ρ * x + √(1 - ρ ^ 2) * z) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  rw [correlatedGaussian_def] at hint ⊢
  rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  exact integral_prod_symm _
    ((integrable_map_measure hint.aestronglyMeasurable (by fun_prop)).1 hint)

/-- The `h`-part of the time derivative of `Λ_ρ(U_t h(x), U_t k(y))`: `∂Λ_ρ/∂α` times
`∂ₜ U_t h(x) = x U_t h'(x) - t U_t h''(x)`. -/
private noncomputable def genTerm (ρ t : ℝ) (h k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  qD ρ (ouAvg t h p.1) (ouAvg t k p.2) *
    (p.1 * ouAvg t (deriv h) p.1 - t * ouAvg t (deriv (deriv h)) p.1)

/-- The first row of the `ρ`-Hessian quadratic form of `Λ_ρ` at `(U_t h(x), U_t k(y))`, evaluated
on `(U_t h'(x), U_t k'(y))` and scaled by `t`. -/
private noncomputable def hessTerm (ρ t : ℝ) (h k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  t * (qDD ρ (ouAvg t h p.1) (ouAvg t k p.2) * (ouAvg t (deriv h) p.1 * ouAvg t (deriv h) p.1) +
    ρ * (qDM ρ (ouAvg t h p.1) (ouAvg t k p.2) *
      (ouAvg t (deriv h) p.1 * ouAvg t (deriv k) p.2)))

/-- **Gaussian integration by parts against `∂Λ_ρ/∂α`.** Stein's lemma in the first coordinate of a
`ρ`-correlated pair turns the Ornstein–Uhlenbeck generator applied to `U_t h` into the first row of
the `ρ`-Hessian of `Λ_ρ`. -/
private theorem integral_qD_mul_stein {ρ : ℝ} (hρ : |ρ| < 1) {ε C : ℝ} (hε : 0 < ε)
    {h k : ℝ → ℝ} (hh : Nice h ε C) (hk : Nice k ε C) (t : ℝ) :
    Integrable (genTerm ρ t h k) (correlatedGaussian ρ) ∧
      Integrable (hessTerm ρ t h k) (correlatedGaussian ρ) ∧
      ∫ p, genTerm ρ t h k p ∂correlatedGaussian ρ =
        ∫ p, hessTerm ρ t h k p ∂correlatedGaussian ρ := by
  set a := ouAvg t h
  set a1 := ouAvg t (deriv h)
  set a2 := ouAvg t (deriv (deriv h))
  set b := ouAvg t k
  set b1 := ouAvg t (deriv k)
  have ha (x : ℝ) : HasDerivAt a (t * a1 x) x := hasDerivAt_ouAvg hh.diff hh.bd' hh.bd t x
  have ha1 (x : ℝ) : HasDerivAt a1 (t * a2 x) x := hasDerivAt_ouAvg hh.diff' hh.bd'' hh.bd' t x
  have hb (x : ℝ) : HasDerivAt b (t * b1 x) x := hasDerivAt_ouAvg hk.diff hk.bd' hk.bd t x
  have ham (x : ℝ) : a x ∈ Icc ε (1 - ε) := ouAvg_mem_Icc hh.diff.continuous.measurable hh.mem t x
  have hbm (x : ℝ) : b x ∈ Icc ε (1 - ε) := ouAvg_mem_Icc hk.diff.continuous.measurable hk.mem t x
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  have hIoo {x : ℝ} (hx : x ∈ Icc ε (1 - ε)) : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨hε.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have hQcont {Q : ℝ → ℝ → ℝ}
      (hQ : ∀ {α β : ℝ}, ContinuousAt gaussianQuantile α → ContinuousAt gaussianQuantile β →
        ContinuousAt (fun p : ℝ × ℝ => Q p.1 p.2) (α, β)) :
      BM fun p : ℝ × ℝ => Q (a p.1) (b p.2) :=
    bm_comp_of_continuousOn
      (fun ⟨_, _⟩ ⟨hα, hβ⟩ => (hQ (continuousAt_gaussianQuantile hα)
        (continuousAt_gaussianQuantile hβ)).continuousWithinAt)
      hε ((continuous_iff_continuousAt.2 fun x => (ha x).continuousAt).comp continuous_fst)
      ((continuous_iff_continuousAt.2 fun x => (hb x).continuousAt).comp continuous_snd)
      (fun _ => ham _) fun _ => hbm _
  have A1' : BM a1 := ⟨(continuous_iff_continuousAt.2 fun x => (ha1 x).continuousAt).measurable,
    C, abs_ouAvg_le hh.bd' t⟩
  have A2' : BM a2 := ⟨measurable_ouAvg (measurable_deriv _) t, C, abs_ouAvg_le hh.bd'' t⟩
  have B1' : BM b1 := ⟨measurable_ouAvg (measurable_deriv _) t, C, abs_ouAvg_le hk.bd' t⟩
  have Q0 : BM fun p : ℝ × ℝ => qD ρ (a p.1) (b p.2) := hQcont fun _ _ => by fun_prop
  have Q1 : BM fun p : ℝ × ℝ => qDD ρ (a p.1) (b p.2) := hQcont fun _ _ => by
    fun_prop (disch := exact (gaussianPDFReal_pos _ _ _ one_ne_zero).ne')
  have Q2 : BM fun p : ℝ × ℝ => qDM ρ (a p.1) (b p.2) := hQcont fun _ _ => by
    fun_prop (disch := exact (gaussianPDFReal_pos _ _ _ one_ne_zero).ne')
  have hLi : Integrable (genTerm ρ t h k) (correlatedGaussian ρ) :=
    Q0.mul_integrable (((A1'.comp measurable_fst).integrable_mul
      ((IsGaussian.memLp_dual (correlatedGaussian ρ) (ContinuousLinearMap.fst ℝ ℝ ℝ) 1
        (by simp)).integrable le_rfl)).sub (((A2'.comp measurable_fst).const_mul t).integrable _))
  have hR : BM (hessTerm ρ t h k) :=
    ((Q1.mul ((A1'.comp measurable_fst).mul (A1'.comp measurable_fst))).add
      ((Q2.mul ((A1'.comp measurable_fst).mul (B1'.comp measurable_snd))).const_mul ρ)).const_mul t
  refine ⟨hLi, hR.integrable _, ?_⟩
  rw [integral_correlatedGaussian_eq hLi, integral_correlatedGaussian_eq (hR.integrable _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hg : Measurable fun x : ℝ => (x, ρ * x + √(1 - ρ ^ 2) * z) := by fun_prop
  set G : ℝ → ℝ := fun x => qD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * a1 x
  set K : ℝ → ℝ := fun x => qD ρ (a x) (b (ρ * x + √(1 - ρ ^ 2) * z)) * (t * a2 x)
  have hG (x : ℝ) : HasDerivAt G (hessTerm ρ t h k (x, ρ * x + √(1 - ρ ^ 2) * z) + K x) x := by
    have hby : HasDerivAt (fun x => b (ρ * x + √(1 - ρ ^ 2) * z))
        (ρ * (t * b1 (ρ * x + √(1 - ρ ^ 2) * z))) x :=
      ((hb _).comp x
        (by simpa using ((hasDerivAt_id x).const_mul ρ).add_const (√(1 - ρ ^ 2) * z))).congr_deriv
        (by ring)
    refine (((hasFDerivAt_qD hρ (hIoo (ham x)) (hIoo (hbm _))).comp_hasDerivAt x
      ((ha x).prodMk hby)).mul (ha1 x)).congr_deriv ?_
    simp only [hessTerm, K, a, a1, a2, b, b1, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hGbm : BM G := (Q0.comp hg).mul A1'
  have hKbm : BM K := (Q0.comp hg).mul (A2'.const_mul t)
  have hHbm : BM fun x => hessTerm ρ t h k (x, ρ * x + √(1 - ρ ^ 2) * z) := hR.comp hg
  have hxGi : Integrable (fun x : ℝ => x * G x) (gaussianReal 0 1) :=
    hGbm.integrable_mul ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hG (hGbm.integrable _)
    (by simpa only [sub_zero] using hxGi) ((hHbm.add hKbm).integrable _)
  simp only [sub_zero, NNReal.coe_one, one_mul,
    integral_add (hHbm.integrable _) (hKbm.integrable _)] at hstein
  dsimp only
  rw [show (fun x => genTerm ρ t h k (x, ρ * x + √(1 - ρ ^ 2) * z)) = fun x => x * G x - K x from
      funext fun _ => by
        simp only [genTerm, G, K, a, a1, a2, b]
        ring,
    integral_sub hxGi (hKbm.integrable _)]
  linarith

/-! ### Step A: the semigroup argument for regular functions -/

private theorem bm_quadrant_comp {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) : BM fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2) :=
  ⟨(continuous_gaussianQuadrant hρ).measurable.comp
      ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd)), 1, fun _ => by
    rw [norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
    exact gaussianQuadrant_le_one _ _ _⟩

private theorem continuous_ouAvg_left {h : ℝ → ℝ} (hc : Continuous h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) (x : ℝ) : Continuous fun t => ouAvg t h x :=
  continuous_of_dominated (bound := fun _ => C)
    (fun _ => (hc.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => hb _) (integrable_const _)
    (ae_of_all _ fun _ => hc.comp (by fun_prop))

private theorem continuous_integral_quadrant_ouAvg {ρ : ℝ} (hρ : |ρ| ≤ 1) {h k : ℝ → ℝ}
    (hh : Continuous h) (hk : Continuous k) {C : ℝ} (hbh : ∀ x, |h x| ≤ C)
    (hbk : ∀ x, |k x| ≤ C) :
    Continuous fun t =>
      ∫ p, gaussianQuadrant ρ (ouAvg t h p.1) (ouAvg t k p.2) ∂correlatedGaussian ρ :=
  continuous_of_dominated (bound := fun _ => 1)
    (fun t => (bm_quadrant_comp hρ (measurable_ouAvg hh.measurable t)
      (measurable_ouAvg hk.measurable t)).1.aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by
      rw [norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
      exact gaussianQuadrant_le_one _ _ _)
    (integrable_const _) (ae_of_all _ fun p =>
      (continuous_gaussianQuadrant hρ).comp
        ((continuous_ouAvg_left hh hbh p.1).prodMk (continuous_ouAvg_left hk hbk p.2)))

/-- **The Mossel–Neeman monotonicity.** For regular `h`, `k` and `0 < t < 1`, the function
`t ↦ E[Λ_ρ(U_t h(x), U_t k(y))]` over `ρ`-correlated `(x, y)` is differentiable with nonpositive
derivative: by Gaussian integration by parts the derivative is `t` times the expectation of the
`ρ`-Hessian quadratic form of `Λ_ρ`, which is nonpositive by `ρ`-concavity. -/
private theorem exists_hasDerivAt_nonpos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε C : ℝ}
    (hε : 0 < ε) {h k : ℝ → ℝ} (hh : Nice h ε C) (hk : Nice k ε C) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ d, HasDerivAt (fun τ =>
      ∫ p, gaussianQuadrant ρ (ouAvg τ h p.1) (ouAvg τ k p.2) ∂correlatedGaussian ρ) d t ∧
      d ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hIoo {x : ℝ} (hx : x ∈ Icc ε (1 - ε)) : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨hε.trans_le hx.1, hx.2.trans_lt (by linarith)⟩
  have hmh : Measurable h := hh.diff.continuous.measurable
  have hmk : Measurable k := hk.diff.continuous.measurable
  have hsw : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
      (correlatedGaussian ρ) (correlatedGaussian ρ) :=
    ⟨MeasurableEquiv.measurable _, correlatedGaussian_map_swap hρ.le⟩
  obtain ⟨hLi, hRi, hEq⟩ := integral_qD_mul_stein hρ hε hh hk t
  obtain ⟨hLi', hRi', hEq'⟩ := integral_qD_mul_stein hρ hε hk hh t
  have hbd_gen {f g : ℝ → ℝ} (hf : Nice f ε C) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (p : ℝ × ℝ) :
      |genTerm ρ τ f g p| ≤ |p.1| * C + C := by
    rw [genTerm, abs_mul, abs_of_nonneg (cdf_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (cdf_le_one _ _)).trans ?_
    nlinarith [abs_sub (p.1 * ouAvg τ (deriv f) p.1) (τ * ouAvg τ (deriv (deriv f)) p.1),
      abs_mul p.1 (ouAvg τ (deriv f) p.1), abs_mul τ (ouAvg τ (deriv (deriv f)) p.1),
      abs_of_pos hτ.1, abs_ouAvg_le hf.bd' τ p.1, abs_ouAvg_le hf.bd'' τ p.1,
      abs_nonneg p.1, abs_nonneg (ouAvg τ (deriv (deriv f)) p.1), hτ.1, hτ.2]
  have hcoord (L : StrongDual ℝ (ℝ × ℝ)) : Integrable L (correlatedGaussian ρ) :=
    (IsGaussian.memLp_dual (correlatedGaussian ρ) L 1 (by simp)).integrable le_rfl
  refine ⟨_, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := correlatedGaussian ρ)
    (F := fun τ p => gaussianQuadrant ρ (ouAvg τ h p.1) (ouAvg τ k p.2))
    (F' := fun τ p => genTerm ρ τ h k p + genTerm ρ τ k h p.swap) (x₀ := t)
    (bound := fun p => (|p.1| * C + C) + (|p.2| * C + C)) (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun τ => (bm_quadrant_comp hρ.le (measurable_ouAvg hmh τ)
      (measurable_ouAvg hmk τ)).1.aestronglyMeasurable)
    ((bm_quadrant_comp hρ.le (measurable_ouAvg hmh t) (measurable_ouAvg hmk t)).integrable _)
    (hLi.aestronglyMeasurable.add (hsw.integrable_comp_of_integrable hLi').aestronglyMeasurable)
    (ae_of_all _ fun p τ hτ =>
      (abs_add_le _ _).trans (add_le_add (hbd_gen hh hτ p) (hbd_gen hk hτ p.swap)))
    ((((hcoord (ContinuousLinearMap.fst ℝ ℝ ℝ)).abs.mul_const C).add (integrable_const C)).add
      (((hcoord (ContinuousLinearMap.snd ℝ ℝ ℝ)).abs.mul_const C).add (integrable_const C)))
    (ae_of_all _ fun p τ hτ => by
      refine ((hasFDerivAt_gaussianQuadrant hρ (hIoo (ouAvg_mem_Icc hmh hh.mem τ p.1))
        (hIoo (ouAvg_mem_Icc hmk hk.mem τ p.2))).comp_hasDerivAt τ
          ((hasDerivAt_ouAvg_left hh.diff hh.diff' hh.bd' hh.bd'' hh.bd hτ.1 hτ.2 p.1).prodMk
            (hasDerivAt_ouAvg_left hk.diff hk.diff' hk.bd' hk.bd'' hk.bd hτ.1 hτ.2
              p.2))).congr_deriv ?_
      simp only [genTerm, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_swap, Prod.snd_swap])).2, ?_⟩
  change ∫ p, (genTerm ρ t h k p + genTerm ρ t k h (MeasurableEquiv.prodComm p))
    ∂correlatedGaussian ρ ≤ 0
  rw [integral_add hLi (g := fun p => genTerm ρ t k h (MeasurableEquiv.prodComm p))
      (hsw.integrable_comp_of_integrable hLi'),
    hsw.integral_comp' (genTerm ρ t k h), hEq, hEq',
    ← hsw.integral_comp' (hessTerm ρ t k h),
    ← integral_add hRi (g := fun p => hessTerm ρ t k h (MeasurableEquiv.prodComm p))
      (hsw.integrable_comp_of_integrable hRi')]
  refine integral_nonpos fun p => ?_
  have hq := mul_nonpos_of_nonneg_of_nonpos ht.1.le
    (quad_nonpos hρ0 hρ1 (hIoo (ouAvg_mem_Icc hmh hh.mem t p.1))
      (hIoo (ouAvg_mem_Icc hmk hk.mem t p.2)) (ouAvg t (deriv h) p.1) (ouAvg t (deriv k) p.2))
  change hessTerm ρ t h k p + hessTerm ρ t k h p.swap ≤ 0
  simp only [hessTerm, Prod.fst_swap, Prod.snd_swap]
  linarith

/-- **Step A.** The two-function inequality on the line for regular `h`, `k`: interpolate with
the Ornstein–Uhlenbeck semigroup between `t = 1` (the left side) and `t = 0` (the right side). -/
private theorem borell_of_nice {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε C : ℝ} (hε : 0 < ε)
    {h k : ℝ → ℝ} (hh : Nice h ε C) (hk : Nice k ε C) :
    ∫ p, gaussianQuadrant ρ (h p.1) (k p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, h x ∂gaussianReal 0 1) (∫ x, k x ∂gaussianReal 0 1) := by
  have hd (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :=
    exists_hasDerivAt_nonpos hρ0 hρ1 hε hh hk (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht)
  simpa [ouAvg] using antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_integral_quadrant_ouAvg (abs_lt.2 ⟨by linarith, hρ1⟩).le
      hh.diff.continuous hk.diff.continuous hh.bd hk.bd).continuousOn
    (fun t ht => (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).choose_spec.1.deriv.symm ▸ (hd t ht).choose_spec.2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one

/-! ### Step B: approximation of bounded measurable functions -/

private theorem abs_integral_quadrant_sub_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {f f' g g' : ℝ → ℝ}
    (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g) (hg' : Measurable g')
    (hbf : ∀ x, |f x| ≤ 1) (hbf' : ∀ x, |f' x| ≤ 1)
    (hbg : ∀ x, |g x| ≤ 1) (hbg' : ∀ x, |g' x| ≤ 1) :
    |∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ -
        ∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂correlatedGaussian ρ| ≤
      ∫ x, |f x - f' x| ∂gaussianReal 0 1 + ∫ x, |g x - g' x| ∂gaussianReal 0 1 := by
  have hi := (bm_quadrant_comp hρ hf hg).integrable (correlatedGaussian ρ)
  have hi' := (bm_quadrant_comp hρ hf' hg').integrable (correlatedGaussian ρ)
  have hcoord {pr : ℝ × ℝ → ℝ} {u u' : ℝ → ℝ} (hpr : Measurable pr)
      (hmap : (correlatedGaussian ρ).map pr = gaussianReal 0 1)
      (hu : Measurable u) (hu' : Measurable u') (hbu : ∀ x, |u x| ≤ 1) (hbu' : ∀ x, |u' x| ≤ 1) :
      Integrable (fun p : ℝ × ℝ => |u (pr p) - u' (pr p)|) (correlatedGaussian ρ) ∧
        ∫ x, |u x - u' x| ∂gaussianReal 0 1 =
          ∫ p, |u (pr p) - u' (pr p)| ∂correlatedGaussian ρ := by
    refine ⟨Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 2
      (ae_of_all _ fun p => by
        rw [norm_eq_abs, abs_abs]
        linarith [abs_sub (u (pr p)) (u' (pr p)), hbu (pr p), hbu' (pr p)]), ?_⟩
    rw [← hmap, integral_map hpr.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable]
  obtain ⟨hFi, e1⟩ := hcoord measurable_fst (correlatedGaussian_map_fst ρ) hf hf' hbf hbf'
  obtain ⟨hGi, e2⟩ := hcoord measurable_snd (correlatedGaussian_map_snd hρ) hg hg' hbg hbg'
  rw [e1, e2, ← integral_sub hi hi', ← integral_add hFi hGi]
  exact abs_integral_le_integral_abs.trans (integral_mono (hi.sub hi').abs (hFi.add hGi)
    fun _ => abs_gaussianQuadrant_sub_le hρ _ _ _ _)

/-- **Step B1.** The two-function inequality on the line for measurable functions with values in
`[ε, 1 - ε]`: smooth with `U_r`, apply Step A, and let `r → 1⁻`. -/
private theorem borell_of_mem_Icc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε : 0 < ε)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hfm : ∀ x, f x ∈ Icc ε (1 - ε))
    (hgm : ∀ x, g x ∈ Icc ε (1 - ε)) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := (abs_lt.2 ⟨by linarith, hρ1⟩).le
  have hbf : ∀ x, |f x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hfm x).1], by linarith [(hfm x).2]⟩
  have hbg : ∀ x, |g x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hgm x).1], by linarith [(hgm x).2]⟩
  refine ge_of_tendsto (by
    simpa using tendsto_const_nhds.add
      ((tendsto_integral_abs_ouAvg_sub hf hbf).add (tendsto_integral_abs_ouAvg_sub hg hbg))) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨C₁, hN1⟩ := nice_ouAvg hf hε hfm hr1
  obtain ⟨C₂, hN2⟩ := nice_ouAvg hg hε hgm hr1
  have hA := borell_of_nice hρ0 hρ1 hε (hN1.mono (le_max_left C₁ C₂))
    (hN2.mono (le_max_right C₁ C₂))
  rw [integral_ouAvg hf hbf hr1.le, integral_ouAvg hg hbg hr1.le] at hA
  have hL := abs_integral_quadrant_sub_le hρ (measurable_ouAvg hf r) hf (measurable_ouAvg hg r) hg
    (abs_ouAvg_le hbf r) hbf (abs_ouAvg_le hbg r) hbg
  linarith [(abs_le.1 hL).1]

private theorem shrink_facts {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {u : ℝ → ℝ}
    (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    Measurable (fun x => ε + (1 - 2 * ε) * u x) ∧
      (∀ x, ε + (1 - 2 * ε) * u x ∈ Icc ε (1 - ε)) ∧
      ∫ x, |ε + (1 - 2 * ε) * u x - u x| ∂gaussianReal 0 1 ≤ ε ∧
      |∫ x, (ε + (1 - 2 * ε) * u x) ∂gaussianReal 0 1 - ∫ x, u x ∂gaussianReal 0 1| ≤ ε := by
  have hpt (x : ℝ) : |ε + (1 - 2 * ε) * u x - u x| ≤ ε := abs_le.2
    ⟨by nlinarith [(hu01 x).2], by nlinarith [(hu01 x).1]⟩
  have hbu : Integrable u (gaussianReal 0 1) :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun x =>
      abs_le.2 ⟨by linarith [(hu01 x).1], (hu01 x).2⟩)
  have hbe : Integrable (fun x => ε + (1 - 2 * ε) * u x) (gaussianReal 0 1) :=
    (integrable_const ε).add (hbu.const_mul _)
  have h1 : ∫ x, |ε + (1 - 2 * ε) * u x - u x| ∂gaussianReal 0 1 ≤ ε :=
    (integral_mono (hbe.sub hbu).abs (integrable_const ε) hpt).trans_eq (by simp)
  refine ⟨by fun_prop, fun x => ⟨by nlinarith [(hu01 x).1], by nlinarith [(hu01 x).2]⟩, h1, ?_⟩
  rw [← integral_sub hbe hbu]
  exact abs_integral_le_integral_abs.trans h1

/-- **The Two-Function Borell inequality on the line** for `0 < ρ < 1`: for measurable
`f, g : ℝ → [0, 1]` and a `ρ`-correlated Gaussian pair `(x, y)`,
`E[Λ_ρ(f x, g y)] ≤ Λ_ρ(E f, E g)`. -/
private theorem borell_real {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian ρ ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ x, g x ∂gaussianReal 0 1) := by
  have hρ : |ρ| ≤ 1 := (abs_lt.2 ⟨by linarith, hρ1⟩).le
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min (δ / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hε4 : 4 * ε ≤ δ := by linarith [min_le_left (δ / 4) (1 / 2 : ℝ)]
  obtain ⟨hfm, hfI, hfd, hfe⟩ := shrink_facts hε hε2 hf hf01
  obtain ⟨hgm, hgI, hgd, hge⟩ := shrink_facts hε hε2 hg hg01
  have hB := borell_of_mem_Icc hρ0 hρ1 hε hfm hgm hfI hgI
  have hL := abs_integral_quadrant_sub_le hρ hfm hf hgm hg
    (fun x => abs_le.2 ⟨by linarith [(hfI x).1], by linarith [(hfI x).2]⟩)
    (fun x => abs_le.2 ⟨by linarith [(hf01 x).1], (hf01 x).2⟩)
    (fun x => abs_le.2 ⟨by linarith [(hgI x).1], by linarith [(hgI x).2]⟩)
    (fun x => abs_le.2 ⟨by linarith [(hg01 x).1], (hg01 x).2⟩)
  have hΛ := abs_gaussianQuadrant_sub_le hρ (∫ x, (ε + (1 - 2 * ε) * f x) ∂gaussianReal 0 1)
    (∫ x, (ε + (1 - 2 * ε) * g x) ∂gaussianReal 0 1) (∫ x, f x ∂gaussianReal 0 1)
    (∫ x, g x ∂gaussianReal 0 1)
  linarith [(abs_le.1 hL).1, (abs_le.1 hΛ).2]

/-! ### The unconditional theorems -/

/-- **The Two-Function Borell inequality in dimension one** (Mossel–Neeman
[MosselNeeman2015]): for `0 ≤ ρ ≤ 1`, measurable `f, g : ℝ → [0, 1]` and a `ρ`-correlated
Gaussian pair `(z, z')`, `E[Λ_ρ(f z, g z')] ≤ Λ_ρ(E f, E g)`. This is the hypothesis that the
reductions of `Borell.lean` take as an assumption. -/
theorem twoFunctionBorellInequality_fin_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rcases hρ0.eq_or_lt with rfl | hρ0'
  · exact twoFunctionBorellInequality_zero _
  rcases hρ1.eq_or_lt with rfl | hρ1'
  · exact twoFunctionBorellInequality_one _
  exact twoFunctionBorellInequality_fin_one_of_real fun _ _ hf hg hf01 hg01 =>
    borell_real hρ0' hρ1' hf hg hf01 hg01

variable {ι : Type*} [Fintype ι]

/-- **The Two-Function Borell Isoperimetric Theorem** [MosselNeeman2015] in every finite
dimension: for `0 ≤ ρ ≤ 1`, measurable `f, g : ℝ^n → [0, 1]` and `ρ`-correlated `n`-dimensional
Gaussians `(z, z')`, `E[Λ_ρ(f z, g z')] ≤ Λ_ρ(E f, E g)`. -/
theorem twoFunctionBorellInequality_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ι : Type*) [Fintype ι] : TwoFunctionBorellInequality ρ ι :=
  (twoFunctionBorellInequality_fin_one hρ0 hρ1).of_fin_one (abs_le.2 ⟨by linarith, hρ1⟩) ι

/-- **The Two-Set Borell inequality** in every finite dimension: for `0 ≤ ρ ≤ 1`, measurable
`A, B ⊆ ℝ^n` and `ρ`-correlated Gaussians `(z, z')`,
`P[z ∈ A, z' ∈ B] ≤ Λ_ρ(vol_γ A, vol_γ B)`. -/
theorem twoSetBorellInequality_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ι : Type*)
    [Fintype ι] : TwoSetBorellInequality ρ ι :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).twoSetBorellInequality
    (abs_le.2 ⟨by linarith, hρ1⟩)

/-- **Borell's Isoperimetric Theorem**, by the proof of [MosselNeeman2015]: for `0 ≤ ρ ≤ 1` and
measurable `f : ℝ^n → [0, 1]`, `Stab_ρ[f] ≤ Λ_ρ(E f, E f)`. The right side is the Gaussian noise
stability of a halfspace of Gaussian volume `E f`, so halfspaces maximize noise stability among
functions of a given mean. -/
theorem gaussianNoiseStability_le_gaussianQuadrant {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).gaussianNoiseStability_le hρ0 hρ1 hf hf01

/-- **Borell's Isoperimetric Theorem** for almost everywhere `[0, 1]`-valued,
almost everywhere strongly measurable `f`. -/
theorem gaussianNoiseStability_le_gaussianQuadrant_of_ae {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : ι => gaussianReal 0 1))
    (hf01 : ∀ᵐ z ∂(Measure.pi fun _ : ι => gaussianReal 0 1), f z ∈ Icc 0 1) :
    gaussianNoiseStability ρ f ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).gaussianNoiseStability_le_of_ae hρ0 hρ1 hf
    hf01

/-- **Borell's Isoperimetric Theorem at mean `1/2`** (Sheppard's formula on the right): for
`0 ≤ ρ ≤ 1` and measurable `f : ℝ^n → [0, 1]` with `E f = 1/2`,
`Stab_ρ[f] ≤ 1/2 - arccos ρ / (2π)`. -/
theorem gaussianNoiseStability_le_of_integral_eq_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Icc 0 1)
    (hmean : ∫ z, f z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 / 2) :
    gaussianNoiseStability ρ f ≤ 1 / 2 - arccos ρ / (2 * π) :=
  (twoFunctionBorellInequality_of_nonneg hρ0 hρ1 ι).gaussianNoiseStability_le_of_integral_eq_half
    hρ0 hρ1 hf hf01 hmean

end Cslib.ForMathlib.ProbabilityTheory
