/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Newton Step for exp-concave losses

An `α`-exp-concave function `f` on a convex set `K` (`IsExpConcaveOn K α f`, `α > 0`) satisfies
`ConcaveOn ℝ K (fun x => Real.exp (-α * f x))` [Hazan2022, HazanAgarwalKale2007]. Exp-concave
functions are convex (`IsExpConcaveOn.convexOn`), monotone in `α` (`IsExpConcaveOn.mono`), and
admit a directional quadratic lower bound (`IsExpConcaveOn.quadratic_lower_bound`,
`IsExpConcaveOn.quadratic_lower_bound_of_bounds`): for `0 < β ≤ (1 / 2) * min (1 / (4 * G * D)) α`,
diameter `D`, and gradients of norm at most `G`,

  `f x + ⟪g, y - x⟫ + (β / 2) * ⟪g, y - x⟫ ^ 2 ≤ f y`.

*Online Newton Step* (`ons`) [HazanAgarwalKale2007, Hazan2022] on a nonempty closed convex set
`K ⊆ EuclideanSpace ℝ (Fin d)` maintains the regularized gradient outer-product matrix
`A 0 = ε • 1`, `A (t + 1) = A t + vecMulVec g_t g_t` (with `g_t = grad t (x t)`), takes the
preconditioned Newton step `x t - (1 / β) • A (t + 1)⁻¹ g_t`, and projects back onto `K` under the
Mahalanobis norm induced by `A (t + 1)` (`mahalanobisProj`). Because `A (t + 1)` is positive
definite (`onsGram_posDef`), conjugating `Cslib.metricProjection` by the symmetric square root
`CFC.sqrt A` constructs `mahalanobisProj` directly with existence, uniqueness
(`mahalanobisProj_eq_iff_isMinOn`), the generalized Pythagorean inequality
(`mahalanobisProj_pythagorean`), and the adaptive OMD optimality condition
(`isAdaptiveOMDStep_mahalanobisProj`).

Applying the master adaptive local-norm OMD inequality with directional curvature
(`omd_adaptive_regret_le`) to `ψ t z = (β / 2) * mahalanobisSq (A (t + 1)) z` and
`μ t u x = (β / 2) * ⟪g t, u - x⟫ ^ 2` cancels the inter-round potential drift identically against
the exp-concavity curvature term. Combining the resulting dual-norm sum with the **elliptical
potential / log-determinant lemma**
(`elliptical_potential_le`: `∑ t < T, g_tᵀ A_{t+1}⁻¹ g_t ≤ d * log (1 + T * G ^ 2 / (d * ε))`,
proved via the matrix determinant lemma `det_sub_vecMulVec_self` and the eigenvalue AM–GM bound
`log_det_le_card_mul_log_trace_div`) yields:
* `ons_regret_le`: exact closed-form regret bound
  `(β * ε / 2) * D ^ 2 + (d / (2 * β)) * log (1 + T * G ^ 2 / (d * ε))` for all `d, T : ℕ`.
* `ons_regret_le_log`: for `β = (1 / 2) * min (1 / (4 * G * D)) α` and `ε = 1 / (β ^ 2 * D ^ 2)`,
  regret at most `5 * (1 / α + G * D) * d * log (T + 1)` for all `d, T : ℕ`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.IsExpConcaveOn`: `α`-exp-concavity on `K`.
* `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisSq`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj`: Mahalanobis squared norm and
  generalized projection onto `K`.
* `Cslib.MachineLearning.OnlineLearning.OCO.ONSState`,
  `Cslib.MachineLearning.OnlineLearning.OCO.onsState`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ons`,
  `Cslib.MachineLearning.OnlineLearning.OCO.onsGram`: Online Newton Step algorithm.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.IsExpConcaveOn.convexOn`, `.mono`,
  `.quadratic_lower_bound`, `.quadratic_lower_bound_of_bounds`,
  `Cslib.MachineLearning.OnlineLearning.OCO.isExpConcaveOn_sq_norm_sub`: properties and quadratic
  lower bound for exp-concave functions.
* `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_mem`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_isMinOn`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_eq_iff_isMinOn`,
  `Cslib.MachineLearning.OnlineLearning.OCO.mahalanobisProj_pythagorean`,
  `Cslib.MachineLearning.OnlineLearning.OCO.isAdaptiveOMDStep_mahalanobisProj`: existence,
  uniqueness, Pythagorean inequality, and adaptive OMD optimality for Mahalanobis projections.
* `Cslib.MachineLearning.OnlineLearning.OCO.elliptical_potential_le`: elliptical potential /
  log-determinant bound.
* `Cslib.MachineLearning.OnlineLearning.OCO.ons_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ons_regret_le_log`: logarithmic `O((d / α) log T)`
  regret bounds for Online Newton Step.

## References

Exact section, lemma, and theorem numbers in the sources below are unverified against primary PDFs.

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022] (locators unverified)
* [E. Hazan, A. Agarwal, S. Kale, *Logarithmic Regret Algorithms for Online Convex
  Optimization*][HazanAgarwalKale2007] (locators unverified)
-/

public section

open Finset Matrix Real Set
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

/-! ### Exp-concave functions and quadratic lower bound -/

section ExpConcave

/-- A function `f : E → ℝ` is `α`-exp-concave on `K` if `α > 0` and `x ↦ exp (-α * f x)` is concave
on `K` [Hazan2022, HazanAgarwalKale2007]. -/
@[expose] def IsExpConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) (α : ℝ) (f : E → ℝ) : Prop :=
  0 < α ∧ ConcaveOn ℝ K (fun x => Real.exp (-α * f x))

/-- Every `α`-exp-concave function is convex on `K`. -/
theorem IsExpConcaveOn.convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {α : ℝ} {f : E → ℝ} (hf : IsExpConcaveOn K α f) :
    ConvexOn ℝ K f := by
  refine ⟨hf.2.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hconc := hf.2.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (-α * f x)) (mem_univ (-α * f y)) ha hb hab
  simp only [smul_eq_mul] at hconc hexp ⊢
  have hle : Real.exp (a * (-α * f x) + b * (-α * f y)) ≤ Real.exp (-α * f (a • x + b • y)) :=
    hexp.trans hconc
  have harg := Real.exp_le_exp.mp hle
  nlinarith [hf.1]

/-- Monotonicity of exp-concavity in `α`: if `f` is `α`-exp-concave and `0 < α' ≤ α`, then `f` is
`α'`-exp-concave. -/
theorem IsExpConcaveOn.mono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {α α' : ℝ} {f : E → ℝ} (hf : IsExpConcaveOn K α f)
    (hα' : 0 < α') (hle : α' ≤ α) : IsExpConcaveOn K α' f := by
  refine ⟨hα', hf.2.1, fun x hx y hy a b ha hb hab => ?_⟩
  set r := α' / α
  have hr0 : 0 ≤ r := div_nonneg hα'.le hf.1.le
  have hr1 : r ≤ 1 := (div_le_one hf.1).mpr hle
  have hpow (z : E) : Real.exp (-α' * f z) = (Real.exp (-α * f z)) ^ r := by
    rw [← Real.exp_mul]
    congr 1
    have hα0 := hf.1.ne'
    dsimp only [r]
    field_simp
  simp only [smul_eq_mul, hpow]
  have hconc := hf.2.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  have h1 : (a * Real.exp (-α * f x) + b * Real.exp (-α * f y)) ^ r ≤
      (Real.exp (-α * f (a • x + b • y))) ^ r :=
    Real.rpow_le_rpow (by positivity) hconc hr0
  have h2 := (Real.concaveOn_rpow hr0 hr1).2 (Real.exp_pos (-α * f x)).le
    (Real.exp_pos (-α * f y)).le ha hb hab
  simp only [smul_eq_mul] at h2
  exact h2.trans h1

/-- Elementary exponential bound: `1 - u ≤ exp (-u - u ^ 2 / 4)` for all `u ≥ -3 / 4`. -/
private theorem one_sub_le_exp_neg_sub_sq_div_four {u : ℝ} (hu : -(3 / 4 : ℝ) ≤ u) :
    1 - u ≤ Real.exp (-u - u ^ 2 / 4) := by
  rcases le_or_gt 0 u with h0 | hneg
  · -- For `u ≥ 0`, `g t = (1 - t) * exp (t + t ^ 2 / 2)` has derivative `-t ^ 2 * exp (...) ≤ 0`.
    let g : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
    have hderiv : ∀ t : ℝ, HasDerivAt g (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1
          ring
        exact (hasDerivAt_id' t).add hsq
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (s + s ^ 2 / 2))
          (Real.exp (t + t ^ 2 / 2) * (1 + t)) t := h2.exp
      convert h1.mul h3 using 1
      ring
    have hanti : Antitone g := antitone_of_deriv_nonpos
      (fun t => (hderiv t).differentiableAt)
      (fun t => by
        rw [(hderiv t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (Real.exp_pos _).le)
    have hgu : g u ≤ g 0 := hanti h0
    simp only [g, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, Real.exp_zero, mul_one] at hgu
    have hle1 : 1 - u ≤ Real.exp (-u - u ^ 2 / 2) := by
      have hpos := Real.exp_pos (u + u ^ 2 / 2)
      rw [show -u - u ^ 2 / 2 = -(u + u ^ 2 / 2) by ring, Real.exp_neg]
      calc 1 - u = (1 - u) * Real.exp (u + u ^ 2 / 2) * (Real.exp (u + u ^ 2 / 2))⁻¹ :=
            (mul_inv_cancel_right₀ hpos.ne' (1 - u)).symm
        _ ≤ 1 * (Real.exp (u + u ^ 2 / 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hgu (inv_nonneg.mpr hpos.le)
        _ = (Real.exp (u + u ^ 2 / 2))⁻¹ := one_mul _
    exact hle1.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u]))
  · set v := -u
    have hv0 : 0 ≤ v := by linarith
    have hv34 : v ≤ 3 / 4 := by linarith
    have h1 := Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three hv0
    have h2 : v - v ^ 2 / 2 + v ^ 3 / 3 ≤ v - v ^ 2 / 4 := by
      nlinarith [sq_nonneg v]
    have h3 : 1 + v ≤ Real.exp (v - v ^ 2 / 4) := h1.trans (Real.exp_le_exp.mpr h2)
    calc 1 - u = 1 + v := by dsimp only [v]; ring
      _ ≤ Real.exp (v - v ^ 2 / 4) := h3
      _ = Real.exp (-u - u ^ 2 / 4) := by congr 1; dsimp only [v]; ring

/-- **Quadratic lower bound for exp-concave functions** (compare [Hazan2022],
[HazanAgarwalKale2007]): if `f` is `α`-exp-concave on `K`, `f` has gradient `g` at `x ∈ K` within
`K`, `0 < β`, `2 * β ≤ α`, and `-(3 / 4) ≤ 2 * β * ⟪g, y - x⟫`, then
`f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y`. -/
theorem IsExpConcaveOn.quadratic_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} {α β : ℝ} {f : E → ℝ}
    (hf : IsExpConcaveOn K α f) (hβ : 0 < β) (h2β : 2 * β ≤ α) {x y g : E}
    (hx : x ∈ K) (hy : y ∈ K) (hg : HasGradientWithinAt f g K x)
    (hbound : -(3 / 4 : ℝ) ≤ 2 * β * ⟪g, y - x⟫) :
    f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y := by
  have h2β_ec := hf.mono (by positivity : 0 < 2 * β) h2β
  have hneg_conv : ConvexOn ℝ K (fun z => -Real.exp (-(2 * β) * f z)) := h2β_ec.2.neg
  have hfd_f : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ E g) K x := hg.hasFDerivWithinAt
  have hfd_arg : HasFDerivWithinAt (fun z => -(2 * β) * f z)
      (-(2 * β) • InnerProductSpace.toDual ℝ E g) K x := hfd_f.const_mul (-(2 * β))
  have hfd_exp : HasFDerivWithinAt (fun z => Real.exp (-(2 * β) * f z))
      (Real.exp (-(2 * β) * f x) • (-(2 * β) • InnerProductSpace.toDual ℝ E g)) K x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (-(2 * β) * f x)).comp_hasFDerivWithinAt x hfd_arg
  have htan := hneg_conv.add_le_of_hasFDerivWithinAt hx hy hfd_exp.neg
  simp only [neg_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at htan
  have hexp_pos : 0 < Real.exp (-(2 * β) * f x) := Real.exp_pos _
  have hdiv : Real.exp (-(2 * β) * (f y - f x)) ≤ 1 - 2 * β * ⟪g, y - x⟫ := by
    have hmul : Real.exp (-(2 * β) * f y) ≤
        Real.exp (-(2 * β) * f x) * (1 - 2 * β * ⟪g, y - x⟫) := by linarith
    have heq : Real.exp (-(2 * β) * (f y - f x)) =
        Real.exp (-(2 * β) * f y) / Real.exp (-(2 * β) * f x) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [heq, div_le_iff₀ hexp_pos]
    linarith
  have hquad := hdiv.trans (one_sub_le_exp_neg_sub_sq_div_four hbound)
  have harg := Real.exp_le_exp.mp hquad
  nlinarith

/-- **Quadratic lower bound under diameter and gradient bounds** [Hazan2022, HazanAgarwalKale2007]:
for `0 < β` with `2 * β ≤ α` and `β * G * D ≤ 3 / 8` (covering the standard choice
`β ≤ (1 / 2) * min (1 / (4 * G * D)) α`), `‖g‖ ≤ G`, and `‖y - x‖ ≤ D`,
`f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y`. -/
theorem IsExpConcaveOn.quadratic_lower_bound_of_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} {α β G D : ℝ} {f : E → ℝ}
    (hf : IsExpConcaveOn K α f) (hβ : 0 < β) (h2β : 2 * β ≤ α) (hβGD : β * G * D ≤ 3 / 8)
    {x y g : E} (hx : x ∈ K) (hy : y ∈ K) (hg : HasGradientWithinAt f g K x)
    (hG : ‖g‖ ≤ G) (hD : ‖y - x‖ ≤ D) :
    f x + ⟪g, y - x⟫ + β / 2 * ⟪g, y - x⟫ ^ 2 ≤ f y := by
  refine hf.quadratic_lower_bound hβ h2β hx hy hg ?_
  have habs : |⟪g, y - x⟫| ≤ G * D :=
    (abs_real_inner_le_norm g (y - x)).trans
      (mul_le_mul hG hD (norm_nonneg _) ((norm_nonneg g).trans hG))
  have hlo : -(G * D) ≤ ⟪g, y - x⟫ := (abs_le.mp habs).1
  nlinarith

/-- Squared Euclidean distance `x ↦ ‖x - c‖ ^ 2` is `1 / (2 * B ^ 2)`-exp-concave on any convex
set `K` contained in the closed ball of radius `B > 0` around `c`. -/
theorem isExpConcaveOn_sq_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (c : E) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ x ∈ K, ‖x - c‖ ≤ B) :
    IsExpConcaveOn K (1 / (2 * B ^ 2)) (fun x => ‖x - c‖ ^ 2) := by
  set α := 1 / (2 * B ^ 2)
  have hα : 0 < α := by positivity
  refine ⟨hα, hK, fun x hx y hy a b ha hb hab => ?_⟩
  -- Restrict to the 1D segment `φ t = (1 - t) • x + t • y` for `t ∈ [0, 1]`.
  let φ : ℝ → E := fun t => x + t • (y - x)
  have hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ K := fun t ht => by
    have heq : φ t = (1 - t) • x + t • y := by
      dsimp only [φ]; module
    rw [heq]
    exact hK hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  set v := y - x
  set u := x - c
  let q : ℝ → ℝ := fun t => ‖u + t • v‖ ^ 2
  let ψ : ℝ → ℝ := fun t => Real.exp (-α * q t)
  have hq_eq (t : ℝ) : q t = ‖u‖ ^ 2 + 2 * ⟪u, v⟫ * t + ‖v‖ ^ 2 * t ^ 2 := by
    dsimp only [q]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hq1 (t : ℝ) : HasDerivAt q (2 * ⟪u + t • v, v⟫) t := by
    have hpoly : HasDerivAt (fun s => ‖u‖ ^ 2 + 2 * ⟪u, v⟫ * s + ‖v‖ ^ 2 * s ^ 2)
        (0 + 2 * ⟪u, v⟫ * 1 + ‖v‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
      ((hasDerivAt_const t _).add ((hasDerivAt_id' t).const_mul _)).add
        ((hasDerivAt_pow 2 t).const_mul _)
    convert hpoly using 1
    · funext s; exact hq_eq s
    · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hψ1 (t : ℝ) : HasDerivAt ψ (-α * (2 * ⟪u + t • v, v⟫) * ψ t) t := by
    convert ((hq1 t).const_mul (-α)).exp using 1
    dsimp only [ψ]; ring
  have hψ2 (t : ℝ) : HasDerivAt (fun s => -α * (2 * ⟪u + s • v, v⟫) * ψ s)
      (2 * α * ψ t * (2 * α * ⟪u + t • v, v⟫ ^ 2 - ‖v‖ ^ 2)) t := by
    have hlin : HasDerivAt (fun s => -α * (2 * (⟪u, v⟫ + s * ‖v‖ ^ 2)))
        (-α * (2 * (0 + 1 * ‖v‖ ^ 2))) t :=
      (((hasDerivAt_const t _).add ((hasDerivAt_id' t).mul_const _)).const_mul 2).const_mul (-α)
    have hlin' : HasDerivAt (fun s => -α * (2 * ⟪u + s • v, v⟫)) (-2 * α * ‖v‖ ^ 2) t := by
      convert hlin using 1
      · funext s; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      · ring
    convert hlin'.mul (hψ1 t) using 1
    ring
  have hanti : AntitoneOn (deriv ψ) (Icc 0 1) := by
    have heq : deriv ψ = fun s => -α * (2 * ⟪u + s • v, v⟫) * ψ s :=
      funext fun s => (hψ1 s).deriv
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · rw [heq]
      exact (continuous_iff_continuousAt.mpr fun s =>
        (hψ2 s).differentiableAt.continuousAt).continuousOn
    · rw [heq]
      exact fun t _ => (hψ2 t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [heq, (hψ2 t).deriv]
      have ht_mem : φ t ∈ K := hφ_mem t (interior_subset ht)
      have hnorm : ‖u + t • v‖ ≤ B := by
        have hEq : u + t • v = φ t - c := by dsimp only [u, v, φ]; abel
        rw [hEq]
        exact hbound _ ht_mem
      have hcs : ⟪u + t • v, v⟫ ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2 := by
        have h1 : |⟪u + t • v, v⟫| ≤ B * ‖v‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
        calc ⟪u + t • v, v⟫ ^ 2 = |⟪u + t • v, v⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (B * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = B ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      have hnonpos : 2 * α * ⟪u + t • v, v⟫ ^ 2 - ‖v‖ ^ 2 ≤ 0 := by
        have h2α : 2 * α * B ^ 2 = 1 := by dsimp only [α]; field_simp
        have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * α)
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ :=
    AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hψ1 t).differentiableAt.continuousAt).continuousOn)
      (fun t _ => (hψ1 t).differentiableAt.differentiableWithinAt)
      (hanti.mono interior_subset)
  have hval := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have h0 : ψ 0 = Real.exp (-α * ‖x - c‖ ^ 2) := by simp [ψ, q, u]
  have h1 : ψ 1 = Real.exp (-α * ‖y - c‖ ^ 2) := by
    have hvec : u + (1 : ℝ) • v = y - c := by dsimp only [u, v]; module
    simp only [ψ, q, hvec]
  have hmid : ψ (a • (0 : ℝ) + b • (1 : ℝ)) = Real.exp (-α * ‖a • x + b • y - c‖ ^ 2) := by
    have hvec : u + (a • (0 : ℝ) + b • (1 : ℝ)) • v = a • x + b • y - c := by
      dsimp only [u, v]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
      rw [show a = 1 - b by linarith]
      module
    simp only [ψ, q, hvec]
  rw [h0, h1, hmid] at hval
  exact hval

end ExpConcave

/-! ### Mahalanobis quadratic form and generalized projection -/

section Mahalanobis

variable {d : ℕ}

/-- The Mahalanobis squared norm `vᵀ A v` on `EuclideanSpace ℝ (Fin d)` induced by a matrix
`A : Matrix (Fin d) (Fin d) ℝ`. -/
@[expose] def mahalanobisSq (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)

theorem mahalanobisSq_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ mahalanobisSq A v := by
  simpa only [mahalanobisSq, star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp

theorem mahalanobisSq_smul_one (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) v = ε * ‖v‖ ^ 2 := by
  simp only [mahalanobisSq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

theorem mahalanobisSq_add (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (A + B) v = mahalanobisSq A v + mahalanobisSq B v := by
  simp only [mahalanobisSq, add_mulVec, dotProduct_add]

theorem mahalanobisSq_vecMulVec (g v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (vecMulVec g.ofLp g.ofLp) v = ⟪g, v⟫ ^ 2 := by
  simp only [mahalanobisSq, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm g.ofLp v.ofLp, sq]

open scoped MatrixOrder in
/-- The symmetric positive-definite square root `CFC.sqrt A` as a continuous linear equivalence on
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def sqrtEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := by
  set S := CFC.sqrt A
  have hSdet : S.det = √A.det := by simpa using hA.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hA.det_pos).ne'
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet0)
  have hS'S : S⁻¹ * S = 1 := nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet0)
  refine LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := S.toEuclideanLin
      invFun := S⁻¹.toEuclideanLin
      left_inv := fun v => by
        apply PiLp.ext
        intro i
        change (S⁻¹ *ᵥ (S *ᵥ v.ofLp)) i = v.ofLp i
        rw [mulVec_mulVec, hS'S, one_mulVec]
      right_inv := fun v => by
        apply PiLp.ext
        intro i
        change (S *ᵥ (S⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
        rw [mulVec_mulVec, hSS, one_mulVec] }

open scoped MatrixOrder in
private theorem sqrt_symm_mul_det {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A ∧ CFC.sqrt A * CFC.sqrt A = A ∧ (CFC.sqrt A).det ≠ 0 := by
  refine ⟨(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm.eq,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, ?_⟩
  have hdet : (CFC.sqrt A).det = √A.det := by simpa using hA.posSemidef.det_sqrt
  rw [hdet]
  exact (Real.sqrt_pos.mpr hA.det_pos).ne'

open scoped MatrixOrder in
private theorem inner_sqrtEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪sqrtEquiv hA u, sqrtEquiv hA v⟫ := by
  obtain ⟨hST, hSS, _⟩ := sqrt_symm_mul_det hA
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (CFC.sqrt A *ᵥ v.ofLp) ⬝ᵥ (CFC.sqrt A *ᵥ u.ofLp)
  symm
  rw [dotProduct_mulVec, ← mulVec_transpose, hST, mulVec_mulVec, hSS, dotProduct_comm,
    hA.isHermitian.isSymm.dotProduct_mulVec_comm]

open scoped MatrixOrder in
private theorem norm_sq_sqrtEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖sqrtEquiv hA v‖ ^ 2 = mahalanobisSq A v := by
  rw [← real_inner_self_eq_norm_sq, ← inner_sqrtEquiv hA,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

open scoped MatrixOrder in
private theorem norm_sq_sqrtEquiv_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (a : EuclideanSpace ℝ (Fin d)) :
    ‖(sqrtEquiv hA).symm a‖ ^ 2 = a.ofLp ⬝ᵥ (A⁻¹ *ᵥ a.ofLp) := by
  obtain ⟨hST, hSS, _⟩ := sqrt_symm_mul_det hA
  have hinv_T : (CFC.sqrt A)⁻¹ᵀ = (CFC.sqrt A)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hST]
  have hAinv : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ :=
    (Matrix.mul_inv_rev (CFC.sqrt A) (CFC.sqrt A)).symm.trans (congrArg Inv.inv hSS)
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change ((CFC.sqrt A)⁻¹ *ᵥ a.ofLp) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ a.ofLp) = a.ofLp ⬝ᵥ (A⁻¹ *ᵥ a.ofLp)
  rw [dotProduct_mulVec, ← mulVec_transpose, hinv_T, mulVec_mulVec, hAinv, dotProduct_comm]

open scoped MatrixOrder in
private theorem inner_sqrtEquiv_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫ = ⟪(sqrtEquiv hA).symm a, sqrtEquiv hA b⟫ := by
  obtain ⟨hST, _, hSdet⟩ := sqrt_symm_mul_det hA
  have hinv_T : (CFC.sqrt A)⁻¹ᵀ = (CFC.sqrt A)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hST]
  have hSinvS : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change b.ofLp ⬝ᵥ a.ofLp = (CFC.sqrt A *ᵥ b.ofLp) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ a.ofLp)
  rw [dotProduct_mulVec, ← mulVec_transpose, hinv_T, mulVec_mulVec, hSinvS, one_mulVec]

private theorem bregmanDiv_mahalanobis {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (β : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (fun z => β / 2 * mahalanobisSq A z) (fun z => β • A.toEuclideanLin z) u v =
      β / 2 * mahalanobisSq A (u - v) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) => β / 2 * mahalanobisSq A z) =
      fun z => β * (‖sqrtEquiv hA z‖ ^ 2 / 2) := by
    funext z
    rw [norm_sq_sqrtEquiv hA z]
    ring
  have hb := bregmanDiv_sq_norm_comp_half (sqrtEquiv hA).toLinearMap A.toEuclideanLin
    (inner_sqrtEquiv hA) u v
  change bregmanDiv (fun z => ‖sqrtEquiv hA z‖ ^ 2 / 2) A.toEuclideanLin u v =
    ‖sqrtEquiv hA (u - v)‖ ^ 2 / 2 at hb
  rw [hfun, bregmanDiv_smul, hb, norm_sq_sqrtEquiv hA]
  ring

/-- **Mahalanobis projection** onto `K ⊆ EuclideanSpace ℝ (Fin d)` with respect to a matrix `A`:
when `A` is positive definite and `K` is nonempty, closed, and convex, this is the unique minimizer
of `z ↦ (z - y)ᵀ A (z - y)` over `K`, obtained by conjugating `Cslib.metricProjection` by
`CFC.sqrt A`. -/
noncomputable def mahalanobisProj (K : Set (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  open Classical in
  if hA : A.PosDef then
    (sqrtEquiv hA).symm (Cslib.metricProjection ((sqrtEquiv hA) '' K) (sqrtEquiv hA y))
  else y

private theorem image_sqrtEquiv_props {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ((sqrtEquiv hA) '' K).Nonempty ∧ IsComplete ((sqrtEquiv hA) '' K) ∧
      Convex ℝ ((sqrtEquiv hA) '' K) := by
  have himg : (sqrtEquiv hA) '' K = (sqrtEquiv hA).symm ⁻¹' K :=
    (sqrtEquiv hA).toEquiv.image_eq_preimage_symm K
  refine ⟨hne.image _, ?_, hK.linear_image (sqrtEquiv hA).toLinearMap⟩
  rw [himg]
  exact (hcl.preimage (sqrtEquiv hA).symm.continuous).isComplete

theorem mahalanobisProj_mem {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    mahalanobisProj K A y ∈ K := by
  obtain ⟨hne', hc', hK'⟩ := image_sqrtEquiv_props hne hcl hK hA
  simp only [mahalanobisProj, hA, ↓reduceDIte]
  obtain ⟨z, hzK, hz⟩ := Cslib.metricProjection_mem hne' hc' hK' (sqrtEquiv hA y)
  simpa only [← hz, ContinuousLinearEquiv.symm_apply_apply] using hzK

/-- **Existence and uniqueness of the Mahalanobis projection**: for positive definite `A` and
nonempty closed convex `K`, a point `x ∈ K` equals `mahalanobisProj K A y` iff it minimizes
`z ↦ mahalanobisSq A (z - y)` over `K`. -/
theorem mahalanobisProj_eq_iff_isMinOn {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed K) (hK : Convex ℝ K) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {y x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    mahalanobisProj K A y = x ↔ IsMinOn (fun z => mahalanobisSq A (z - y)) K x := by
  obtain ⟨_, hc', hK'⟩ := image_sqrtEquiv_props ⟨x, hx⟩ hcl hK hA
  simp only [mahalanobisProj, hA, ↓reduceDIte]
  rw [ContinuousLinearEquiv.symm_apply_eq,
    Cslib.metricProjection_eq_iff_forall_norm_le hc' hK' (Set.mem_image_of_mem _ hx)]
  have hneg (v : EuclideanSpace ℝ (Fin d)) :
      mahalanobisSq A (y - v) = mahalanobisSq A (v - y) := by
    simp only [mahalanobisSq]
    have : (y - v).ofLp = -(v - y).ofLp := by ext i; simp
    rw [this, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  constructor
  · intro h z hz
    have hle := h (sqrtEquiv hA z) (Set.mem_image_of_mem _ hz)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [← map_sub, norm_sq_sqrtEquiv hA, ← map_sub, norm_sq_sqrtEquiv hA, hneg x, hneg z] at hsq
    exact hsq
  · rintro h w ⟨z, hz, rfl⟩
    have hmin : mahalanobisSq A (x - y) ≤ mahalanobisSq A (z - y) := h hz
    have hsq : ‖sqrtEquiv hA y - sqrtEquiv hA x‖ ^ 2 ≤ ‖sqrtEquiv hA y - sqrtEquiv hA z‖ ^ 2 := by
      rw [← map_sub, norm_sq_sqrtEquiv hA, ← map_sub, norm_sq_sqrtEquiv hA, hneg x, hneg z]
      exact hmin
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- `mahalanobisProj K A y` minimizes `z ↦ (z - y)ᵀ A (z - y)` over `K`. -/
theorem mahalanobisProj_isMinOn {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun z => mahalanobisSq A (z - y)) K (mahalanobisProj K A y) :=
  (mahalanobisProj_eq_iff_isMinOn hcl hK hA (mahalanobisProj_mem hne hcl hK hA y)).mp rfl

/-- **Generalized Pythagorean inequality for Mahalanobis projection**: for positive definite `A`
and `u ∈ K`, `(mahalanobisProj K A y - u)ᵀ A (mahalanobisProj K A y - u) ≤ (y - u)ᵀ A (y - u)`. -/
theorem mahalanobisProj_pythagorean {K : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed K) (hK : Convex ℝ K) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    mahalanobisSq A (mahalanobisProj K A y - u) ≤ mahalanobisSq A (y - u) := by
  obtain ⟨_, hc', hK'⟩ := image_sqrtEquiv_props ⟨u, hu⟩ hcl hK hA
  have hpyth := Cslib.norm_metricProjection_sub_le hc' hK' (sqrtEquiv hA y)
    (Set.mem_image_of_mem _ hu)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hpyth 2
  have hp : sqrtEquiv hA (mahalanobisProj K A y) =
      Cslib.metricProjection ((sqrtEquiv hA) '' K) (sqrtEquiv hA y) := by
    simp only [mahalanobisProj, hA, ↓reduceDIte, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hp, ← map_sub, norm_sq_sqrtEquiv hA, ← map_sub, norm_sq_sqrtEquiv hA] at hsq
  exact hsq

/-- **Adaptive OMD optimality for Mahalanobis projection**: for positive definite `A`, `β > 0`,
and nonempty closed convex `K`, the Mahalanobis-projected Newton step satisfies
`IsAdaptiveOMDStep` for the mirror gradient `z ↦ β • A z`. -/
theorem isAdaptiveOMDStep_mahalanobisProj {K : Set (EuclideanSpace ℝ (Fin d))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β)
    (g x : EuclideanSpace ℝ (Fin d)) :
    IsAdaptiveOMDStep K (fun z => β • A.toEuclideanLin z) g x
      (mahalanobisProj K A (x - (1 / β) • A⁻¹.toEuclideanLin g)) := by
  have hAA : A * A⁻¹ = 1 := mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hstep1 :
      IsOMDStep K A.toEuclideanLin (1 / β) g x
        (mahalanobisProj K A (x - (1 / β) • A⁻¹.toEuclideanLin g)) := by
    simp only [mahalanobisProj, hA, ↓reduceDIte]
    exact isAdaptiveOMDStep_conjMetricProjection hne hcl.isComplete hK (sqrtEquiv hA)
      A.toEuclideanLin (inner_sqrtEquiv hA) (g := (1 / β) • g) (x := x)
      (y := x - (1 / β) • A⁻¹.toEuclideanLin g) (by
        apply PiLp.ext
        intro i
        change (A *ᵥ (x.ofLp - (1 / β) • (A⁻¹ *ᵥ g.ofLp))) i =
          (A *ᵥ x.ofLp - (1 / β) • g.ofLp) i
        rw [mulVec_sub, mulVec_smul, mulVec_mulVec, hAA, one_mulVec])
  simpa only [one_div_one_div] using hstep1.toAdaptive (div_pos one_pos hβ)

end Mahalanobis

/-! ### Elliptical potential / log-determinant lemma -/

section EllipticalPotential

variable {d : ℕ}

/-- Rank-one downdate determinant identity (matrix determinant lemma): for positive definite `M`
and any `v : Fin d → ℝ`, `(M - vecMulVec v v).det = (1 - v ⬝ᵥ (M⁻¹ *ᵥ v)) * M.det`. -/
theorem det_sub_vecMulVec_self {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (v : Fin d → ℝ) :
    (M - vecMulVec v v).det = (1 - v ⬝ᵥ (M⁻¹ *ᵥ v)) * M.det := by
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hMT : Mᵀ = M := hM.isHermitian.isSymm.eq
  have hU : vecMulVec (-v) (M⁻¹ *ᵥ v) * M = -vecMulVec v v := by
    rw [vecMulVec_mul, ← mulVec_transpose, hMT, mulVec_mulVec, hMM, one_mulVec, neg_vecMulVec]
  have hfac : M - vecMulVec v v = (1 + vecMulVec (-v) (M⁻¹ *ᵥ v)) * M := by
    rw [Matrix.add_mul, Matrix.one_mul, hU, sub_eq_add_neg]
  rw [hfac, Matrix.det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_neg, dotProduct_comm]
  ring

/-- Eigenvalue AM–GM inequality in logarithmic form: for a positive definite `d × d` matrix `A`
with `0 < d`, `Real.log A.det ≤ d * Real.log (A.trace / d)`. -/
theorem log_det_le_card_mul_log_trace_div {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hd : 0 < d) :
    Real.log A.det ≤ (d : ℝ) * Real.log (A.trace / d) := by
  have hdet_eq : A.det = ∏ i : Fin d, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  have htr_eq : A.trace = ∑ i : Fin d, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues
  have heig_pos : ∀ i : Fin d, 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htr_pos : 0 < A.trace := by
    rw [htr_eq]
    exact Finset.sum_pos (fun i _ => heig_pos i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  set μ := A.trace / d
  have hμ_pos : 0 < μ := div_pos htr_pos hd_pos
  have hlog_det : Real.log A.det = ∑ i : Fin d, Real.log (hA.isHermitian.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ => (heig_pos i).ne']
  have hsum_le : ∑ i : Fin d, (Real.log (hA.isHermitian.eigenvalues i) - Real.log μ) ≤ 0 := by
    calc ∑ i : Fin d, (Real.log (hA.isHermitian.eigenvalues i) - Real.log μ)
        = ∑ i : Fin d, Real.log (hA.isHermitian.eigenvalues i / μ) :=
          Finset.sum_congr rfl fun i _ => (Real.log_div (heig_pos i).ne' hμ_pos.ne').symm
      _ ≤ ∑ i : Fin d, (hA.isHermitian.eigenvalues i / μ - 1) :=
          Finset.sum_le_sum fun i _ =>
            Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hμ_pos)
      _ = (∑ i : Fin d, hA.isHermitian.eigenvalues i) / μ - (d : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = 0 := by
          rw [← htr_eq]
          dsimp only [μ]
          field_simp
          ring
  rw [hlog_det]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  linarith

/-- **Elliptical potential / log-determinant lemma** [Hazan2022, HazanAgarwalKale2007]: for
`A t = ε • 1 + ∑ s < t, vecMulVec (g s) (g s)` with `ε > 0`, `0 < d`, and `‖g t‖ ≤ G` for `t < T`,
`∑ t < T, g tᵀ A (t + 1)⁻¹ g t ≤ d * log (1 + T * G ^ 2 / (d * ε))`. -/
theorem elliptical_potential_le {ε G : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hG : ∀ t < T, ‖g t‖ ≤ G) :
    let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      fun t => ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ range t, vecMulVec (g s).ofLp (g s).ofLp
    ∑ t ∈ range T, (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
  intro A
  have hA_psd_sum (t : ℕ) : (∑ s ∈ range t, vecMulVec (g s).ofLp (g s).ofLp).PosSemidef := by
    induction t with
    | zero => simpa only [range_zero, sum_empty] using Matrix.PosSemidef.zero
    | succ t ih =>
      rw [sum_range_succ]
      exact ih.add (by simpa only [star_trivial] using posSemidef_vecMulVec_self_star (g t).ofLp)
  have hA_pd (t : ℕ) : (A t).PosDef := (Matrix.PosDef.one.smul hε).add_posSemidef (hA_psd_sum t)
  have hstep : ∀ t ∈ range T,
      (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) ≤
        Real.log (A (t + 1)).det - Real.log (A t).det := fun t _ => by
    have hdiff : A (t + 1) - vecMulVec (g t).ofLp (g t).ofLp = A t := by
      simp only [A, sum_range_succ]
      abel
    have hdet := det_sub_vecMulVec_self (hA_pd (t + 1)) (g t).ofLp
    rw [hdiff] at hdet
    have hdet1_pos : 0 < (A (t + 1)).det := (hA_pd (t + 1)).det_pos
    have hdet0_pos : 0 < (A t).det := (hA_pd t).det_pos
    have hratio : 1 - (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) =
        (A t).det / (A (t + 1)).det := by
      rw [eq_div_iff hdet1_pos.ne']
      exact hdet.symm
    have hpos : 0 < 1 - (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) :=
      hratio ▸ div_pos hdet0_pos hdet1_pos
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [hratio, Real.log_div hdet0_pos.ne' hdet1_pos.ne'] at hlog
    linarith
  have htele : ∑ t ∈ range T, (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) ≤
      Real.log (A T).det - Real.log (A 0).det := by
    calc ∑ t ∈ range T, (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp)
        ≤ ∑ t ∈ range T, (Real.log (A (t + 1)).det - Real.log (A t).det) := sum_le_sum hstep
      _ = Real.log (A T).det - Real.log (A 0).det := sum_range_sub (fun t => Real.log (A t).det) T
  have hA0_det : Real.log (A 0).det = (d : ℝ) * Real.log ε := by
    simp only [A, range_zero, sum_empty, add_zero, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, Real.log_pow]
  have htr : (A T).trace ≤ (d : ℝ) * ε + (T : ℝ) * G ^ 2 := by
    have htr_eq : (A T).trace = (d : ℝ) * ε + ∑ s ∈ range T, ‖g s‖ ^ 2 := by
      simp only [A, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, mul_comm ε (d : ℝ), Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
    rw [htr_eq]
    have hgs : ∑ s ∈ range T, ‖g s‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
      calc ∑ s ∈ range T, ‖g s‖ ^ 2
          ≤ ∑ _s ∈ range T, G ^ 2 := sum_le_sum fun s hs =>
            pow_le_pow_left₀ (norm_nonneg _) (hG s (mem_range.mp hs)) 2
        _ = (T : ℝ) * G ^ 2 := by simp [sum_const, card_range, nsmul_eq_mul]
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htr_pos : 0 < (A T).trace := by
    have htr_eq := (hA_pd T).isHermitian.trace_eq_sum_eigenvalues
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      htr_eq.symm ▸ Finset.sum_pos (fun i _ => (hA_pd T).eigenvalues_pos i)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  have hamgm := log_det_le_card_mul_log_trace_div (hA_pd T) hd
  have hlog_mono : Real.log ((A T).trace / (d : ℝ)) - Real.log ε ≤
      Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
    rw [← Real.log_div (div_pos htr_pos hd_pos).ne' hε.ne', div_div]
    refine Real.log_le_log (div_pos htr_pos (mul_pos hd_pos hε)) ?_
    have heq : 1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε) =
        ((d : ℝ) * ε + (T : ℝ) * G ^ 2) / ((d : ℝ) * ε) := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right htr (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hlog_mono hd_pos.le
  linarith [htele, hA0_det, hamgm, hmul]

end EllipticalPotential

/-! ### Online Newton Step algorithm and logarithmic regret bounds -/

section ONS

variable {d : ℕ}

/-- State of Online Newton Step: current iterate `point` and accumulated regularized outer-product
matrix `gram = ε • 1 + ∑ s < t, g_s g_sᵀ`. -/
structure ONSState (d : ℕ) where
  /-- Current decision point in `EuclideanSpace ℝ (Fin d)`. -/
  point : EuclideanSpace ℝ (Fin d)
  /-- Regularized gradient outer-product matrix `A t`. -/
  gram : Matrix (Fin d) (Fin d) ℝ

/-- Causal state sequence of **Online Newton Step** (ONS) [HazanAgarwalKale2007, Hazan2022] on
`K ⊆ EuclideanSpace ℝ (Fin d)` with subgradient oracle `grad`, curvature parameter `β`,
regularization `ε`, and starting point `x₀`. -/
noncomputable def onsState (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → ONSState d
  | 0 => ⟨x₀, ε • (1 : Matrix (Fin d) (Fin d) ℝ)⟩
  | t + 1 =>
    let st := onsState K grad β ε x₀ t
    let g := grad t st.point
    let A' := st.gram + vecMulVec g.ofLp g.ofLp
    let y := st.point - (1 / β) • A'⁻¹.toEuclideanLin g
    ⟨mahalanobisProj K A' y, A'⟩

/-- Iterate sequence of Online Newton Step. -/
noncomputable def ons (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (onsState K grad β ε x₀ t).point

/-- Accumulated matrix `A t = ε • 1 + ∑ s < t, g_s g_sᵀ` of Online Newton Step. -/
noncomputable def onsGram (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (onsState K grad β ε x₀ t).gram

@[simp] theorem ons_zero (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ons K grad β ε x₀ 0 = x₀ := by rfl

@[simp] theorem onsGram_zero (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    onsGram K grad β ε x₀ 0 = ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

theorem onsGram_succ (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    onsGram K grad β ε x₀ (t + 1) =
      onsGram K grad β ε x₀ t +
        vecMulVec (grad t (ons K grad β ε x₀ t)).ofLp (grad t (ons K grad β ε x₀ t)).ofLp := by
  rfl

theorem ons_succ (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ons K grad β ε x₀ (t + 1) =
      mahalanobisProj K (onsGram K grad β ε x₀ (t + 1))
        (ons K grad β ε x₀ t -
          (1 / β) • (onsGram K grad β ε x₀ (t + 1))⁻¹.toEuclideanLin
            (grad t (ons K grad β ε x₀ t))) := by
  rfl

theorem onsGram_eq (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    onsGram K grad β ε x₀ t =
      ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ range t,
          vecMulVec (grad s (ons K grad β ε x₀ s)).ofLp (grad s (ons K grad β ε x₀ s)).ofLp := by
  induction t with
  | zero => simp
  | succ t ih => rw [onsGram_succ, ih, sum_range_succ, add_assoc]

theorem onsGram_posDef (K : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (onsGram K grad β ε x₀ t).PosDef := by
  induction t with
  | zero => exact Matrix.PosDef.one.smul hε
  | succ t ih =>
    rw [onsGram_succ]
    have hstar : star (grad t (ons K grad β ε x₀ t)).ofLp =
        (grad t (ons K grad β ε x₀ t)).ofLp := by
      ext i
      simp
    exact ih.add_posSemidef (hstar ▸ posSemidef_vecMulVec_self_star _)

theorem ons_mem {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K) (hK : Convex ℝ K)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (t : ℕ) :
    ons K grad β ε x₀ t ∈ K := by
  cases t with
  | zero => exact hx₀
  | succ t =>
    rw [ons_succ]
    exact mahalanobisProj_mem ⟨x₀, hx₀⟩ hcl hK (onsGram_posDef K grad β hε x₀ (t + 1)) _

/-- **Closed-form regret bound for Online Newton Step** [Hazan2022, HazanAgarwalKale2007]: for
`α`-exp-concave differentiable losses on a nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)`
of diameter at most `D`, gradients of norm at most `G`, and parameters `β, ε > 0` satisfying
`2 * β ≤ α` and `β * G * D ≤ 3 / 8`, the regret after `T` rounds against every `u ∈ K` is at most
`(β * ε / 2) * D ^ 2 + (d / (2 * β)) * Real.log (1 + T * G ^ 2 / (d * ε))`. -/
theorem ons_regret_le {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K) (hK : Convex ℝ K)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α β ε D G : ℝ} (hβ : 0 < β) (hε : 0 < ε) (h2β : 2 * β ≤ α) (hβGD : β * G * D ≤ 3 / 8)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hEC : ∀ t, IsExpConcaveOn K α (f t))
    (hgrad : ∀ t, ∀ x ∈ K, HasGradientWithinAt (f t) (grad t x) K x)
    {x₀ u : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (ons K grad β ε x₀ t) - f t u) ≤
      β * ε / 2 * D ^ 2 +
        (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
  set x := ons K grad β ε x₀
  set A := onsGram K grad β ε x₀
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ t, x t = u := fun t => Subsingleton.elim _ _
    simp only [hsub, sub_self, sum_const_zero, Nat.cast_zero, zero_div, zero_mul, add_zero]
    positivity
  cases T with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul, zero_div, add_zero, Real.log_one,
      mul_zero]
    positivity
  | succ m =>
    have hpd (t : ℕ) : (A t).PosDef := onsGram_posDef K grad β hε x₀ t
    let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t z => β / 2 * mahalanobisSq (A (t + 1)) z
    let gradψ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t z => β • (A (t + 1)).toEuclideanLin z
    let primal : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t v => √β * ‖sqrtEquiv (hpd (t + 1)) v‖
    let dual : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t a => ‖(sqrtEquiv (hpd (t + 1))).symm a‖ / √β
    let μ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t v y => β / 2 * ⟪grad t (x t), v - y⟫ ^ 2
    have hB (t : ℕ) (v y : EuclideanSpace ℝ (Fin d)) :
        bregmanDiv (ψ t) (gradψ t) v y = β / 2 * mahalanobisSq (A (t + 1)) (v - y) :=
      bregmanDiv_mahalanobis (hpd (t + 1)) β v y
    have hbase := omd_adaptive_regret_le (K := K) (ψ := ψ) (gradψ := gradψ)
      (primal := primal) (dual := dual) (μ := μ) (f := f) (g := fun t => grad t (x t))
      (x := x) (u := fun _ => u) (m + 1) (fun _ _ => hu)
      (fun h => absurd h (Nat.succ_ne_zero m))
      (fun _ => by
        rw [hB]
        exact mul_nonneg (by positivity) (mahalanobisSq_nonneg (hpd _).posSemidef _))
      (fun t _ => by
        have hβrt : √β ≠ 0 := (sqrt_pos.mpr hβ).ne'
        have hcancel : dual t (grad t (x t)) * primal t (x t - x (t + 1)) =
            ‖(sqrtEquiv (hpd (t + 1))).symm (grad t (x t))‖ *
              ‖sqrtEquiv (hpd (t + 1)) (x t - x (t + 1))‖ := by
          dsimp only [primal, dual]
          field_simp
        rw [hcancel, inner_sqrtEquiv_symm (hpd (t + 1))]
        exact real_inner_le_norm _ _)
      (fun t _ => by
        dsimp only [primal]
        rw [hB, mul_pow, sq_sqrt hβ.le, map_sub, norm_sub_rev, ← map_sub, norm_sq_sqrtEquiv]
        linarith)
      (fun t _ => isAdaptiveOMDStep_mahalanobisProj ⟨x₀, hx₀⟩ hcl hK (hpd (t + 1)) hβ
        (grad t (x t)) (x t))
      (fun t _ => by
        have hxt : x t ∈ K := ons_mem hcl hK grad β hε hx₀ t
        have hql := (hEC t).quadratic_lower_bound_of_bounds hβ h2β hβGD hxt hu
          (hgrad t (x t) hxt) (hG t (x t) hxt) (hD u hu (x t) hxt)
        have hinner : ⟪grad t (x t), u - x t⟫ = -⟪grad t (x t), x t - u⟫ := by
          rw [← neg_sub (x t) u, inner_neg_right]
        dsimp only [μ]
        linarith)
    simp only [Nat.add_sub_cancel, hB] at hbase
    have hcancel :
        β / 2 * mahalanobisSq (A 1) (u - x 0) +
          ∑ t ∈ range m,
            (β / 2 * mahalanobisSq (A (t + 2)) (u - x (t + 1)) -
              β / 2 * mahalanobisSq (A (t + 1)) (u - x (t + 1))) -
          ∑ t ∈ range (m + 1), μ t u (x t) =
        β / 2 * mahalanobisSq (A 0) (u - x 0) := by
      have hsplit (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
          mahalanobisSq (A (t + 1)) v = mahalanobisSq (A t) v + ⟪grad t (x t), v⟫ ^ 2 := by
        dsimp only [A]
        rw [onsGram_succ, mahalanobisSq_add, mahalanobisSq_vecMulVec]
      rw [sum_range_succ' (fun t => μ t u (x t)) m, hsplit 0]
      have hmid :
          ∑ t ∈ range m,
            (β / 2 * mahalanobisSq (A (t + 2)) (u - x (t + 1)) -
              β / 2 * mahalanobisSq (A (t + 1)) (u - x (t + 1))) =
          ∑ t ∈ range m, μ (t + 1) u (x (t + 1)) := by
        refine sum_congr rfl fun t _ => ?_
        rw [hsplit (t + 1)]
        dsimp only [μ]
        ring
      rw [hmid]
      dsimp only [μ]
      ring
    have h0 : β / 2 * mahalanobisSq (A 0) (u - x 0) ≤ β * ε / 2 * D ^ 2 := by
      rw [show A 0 = ε • (1 : Matrix (Fin d) (Fin d) ℝ) from onsGram_zero ..,
        mahalanobisSq_smul_one, show x 0 = x₀ from ons_zero ..]
      have hsq : ‖u - x₀‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hD u hu x₀ hx₀) 2
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hε.le)
        (by positivity : 0 ≤ β / 2)
      linarith
    have hdual : (1 / 2) * ∑ t ∈ range (m + 1), (dual t (grad t (x t))) ^ 2 =
        1 / (2 * β) *
          ∑ t ∈ range (m + 1), (grad t (x t)).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (grad t (x t)).ofLp) := by
      have hterm (t : ℕ) : (dual t (grad t (x t))) ^ 2 =
          1 / β * ((grad t (x t)).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (grad t (x t)).ofLp)) := by
        dsimp only [dual]
        rw [div_pow, sq_sqrt hβ.le, norm_sq_sqrtEquiv_symm]
        ring
      simp only [hterm, ← mul_sum]
      ring
    have hpot := elliptical_potential_le hε hd (fun t => grad t (x t)) (T := m + 1)
      (fun t _ => hG t (x t) (ons_mem hcl hK grad β hε hx₀ t))
    have hA_eq (t : ℕ) : A t = ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ range t, vecMulVec (grad s (x s)).ofLp (grad s (x s)).ofLp := onsGram_eq ..
    simp only [← hA_eq] at hpot
    have hterm2 : 1 / (2 * β) *
        ∑ t ∈ range (m + 1), (grad t (x t)).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (grad t (x t)).ofLp) ≤
        (d : ℝ) / (2 * β) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
      have hmul := mul_le_mul_of_nonneg_left hpot (by positivity : 0 ≤ 1 / (2 * β))
      linarith [show 1 / (2 * β) *
        ((d : ℝ) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * G ^ 2 / ((d : ℝ) * ε))) =
        (d : ℝ) / (2 * β) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * G ^ 2 / ((d : ℝ) * ε)) by ring]
    linarith

/-- Elementary logarithmic estimate for `T ≥ 2`: `4 * (1 + log (1 + T / 64)) ≤ 5 * log (T + 1)`. -/
private theorem four_mul_one_add_log_le_five_mul_log {T : ℕ} (hT : 2 ≤ T) :
    4 * (1 + Real.log (1 + (T : ℝ) / 64)) ≤ 5 * Real.log ((T : ℝ) + 1) := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by linarith
  have h64 : (0 : ℝ) < 1 + (T : ℝ) / 64 := by linarith
  have hratio : (96 / 33 : ℝ) ≤ ((T : ℝ) + 1) / (1 + (T : ℝ) / 64) := by
    rw [le_div_iff₀ h64]
    linarith
  have hexp4 : Real.exp 4 ≤ ((T : ℝ) + 1) ^ 5 / (1 + (T : ℝ) / 64) ^ 4 := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he4 : Real.exp 4 ≤ 81 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
      calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
        _ = 81 := by norm_num
    have hpow : (96 / 33 : ℝ) ^ 4 ≤ (((T : ℝ) + 1) / (1 + (T : ℝ) / 64)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hratio 4
    have hprod : (81 : ℝ) ≤ ((T : ℝ) + 1) * (((T : ℝ) + 1) / (1 + (T : ℝ) / 64)) ^ 4 := by
      have hnum : (81 : ℝ) ≤ 3 * (96 / 33 : ℝ) ^ 4 := by norm_num
      have hmul := mul_le_mul (show (3 : ℝ) ≤ (T : ℝ) + 1 by linarith) hpow (by positivity)
        (by linarith)
      linarith
    have hrew : ((T : ℝ) + 1) * (((T : ℝ) + 1) / (1 + (T : ℝ) / 64)) ^ 4 =
        ((T : ℝ) + 1) ^ 5 / (1 + (T : ℝ) / 64) ^ 4 := by
      rw [div_pow, ← mul_div_assoc, ← pow_succ']
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 4) hexp4
  rw [Real.log_exp, Real.log_div (pow_pos hT1 5).ne' (pow_pos h64 4).ne',
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Logarithmic regret of Online Newton Step** [HazanAgarwalKale2007, Hazan2022]: for
`α`-exp-concave differentiable losses on a nonempty closed convex set `K ⊆ EuclideanSpace ℝ (Fin d)`
of diameter at most `D > 0` and gradients of norm at most `G > 0`, tuning
`β = (1 / 2) * min (1 / (4 * G * D)) α` and `ε = 1 / (β ^ 2 * D ^ 2)` guarantees regret at most
`5 * (1 / α + G * D) * d * Real.log (T + 1)` against every `u ∈ K` and for every `d, T : ℕ`. -/
theorem ons_regret_le_log {K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed K) (hK : Convex ℝ K)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α D G : ℝ} (hα : 0 < α) (hD0 : 0 < D) (hG0 : 0 < G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hEC : ∀ t, IsExpConcaveOn K α (f t))
    (hgrad : ∀ t, ∀ x ∈ K, HasGradientWithinAt (f t) (grad t x) K x)
    {x₀ u : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hu : u ∈ K) (T : ℕ) :
    let β := (1 / 2 : ℝ) * min (1 / (4 * G * D)) α
    let ε := 1 / (β ^ 2 * D ^ 2)
    ∑ t ∈ range T, (f t (ons K grad β ε x₀ t) - f t u) ≤
      5 * (1 / α + G * D) * (d : ℝ) * Real.log ((T : ℝ) + 1) := by
  intro β ε
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ t, ons K grad β ε x₀ t = u := fun t => Subsingleton.elim _ _
    simp [hsub]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β := mul_pos (by norm_num) (lt_min (by positivity) hα)
  have hε : 0 < ε := by positivity
  have h2β : 2 * β ≤ α := by
    dsimp only [β]
    linarith [min_le_right (1 / (4 * G * D)) α]
  have hβ_le_GD : β ≤ 1 / (8 * G * D) := by
    have h1 := min_le_left (1 / (4 * G * D)) α
    dsimp only [β]
    have : 1 / 2 * (1 / (4 * G * D)) = 1 / (8 * G * D) := by ring
    linarith
  have hβGD : β * G * D ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hβ_le_GD (by positivity : 0 ≤ G * D)
    have heq : 1 / (8 * G * D) * (G * D) = 1 / 8 := by field_simp
    linarith
  rcases Nat.lt_or_ge T 2 with hTlt | hTge
  · interval_cases T
    · simp
    · -- `T = 1`: convexity gives `f 0 x₀ - f 0 u ≤ G * D ≤ 5 * (1 / α + G * D) * d * log 2`.
      simp only [range_one, sum_singleton, ons_zero, Nat.cast_one]
      have hconv := (hEC 0).convexOn.add_inner_le_of_hasGradientWithinAt hx₀ hu (hgrad 0 x₀ hx₀)
      have h1 : f 0 x₀ - f 0 u ≤ G * D := by
        have hcs : |⟪grad 0 x₀, u - x₀⟫| ≤ G * D :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hG 0 x₀ hx₀) (hD u hu x₀ hx₀) (norm_nonneg _) hG0.le)
        linarith [(abs_le.mp hcs).1]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((1 : ℝ) + 1) := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num, le_log_iff_exp_le (by norm_num)]
        have he1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
        have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have hpos : 0 < 1 / α + G * D := by positivity
      have hGD_le : G * D ≤ (1 / α + G * D) * (d : ℝ) :=
        (by linarith [div_pos one_pos hα] : G * D ≤ 1 / α + G * D).trans
          (le_mul_of_one_le_right hpos.le hd1)
      calc f 0 x₀ - f 0 u ≤ G * D := h1
        _ ≤ (1 / α + G * D) * (d : ℝ) := hGD_le
        _ ≤ 5 * ((1 / α + G * D) * (d : ℝ)) * (1 / 2) := by nlinarith
        _ ≤ 5 * ((1 / α + G * D) * (d : ℝ)) * Real.log ((1 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = 5 * (1 / α + G * D) * (d : ℝ) * Real.log ((1 : ℝ) + 1) := by ring
  · have hb := ons_regret_le hcl hK hβ hε h2β (hβGD.trans (by norm_num)) hD hG hEC hgrad hx₀ hu T
    have hterm1 : β * ε / 2 * D ^ 2 = 1 / (2 * β) := by
      dsimp only [ε]
      field_simp
    have harg : 1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε) ≤ 1 + (T : ℝ) / 64 := by
      have heq : (T : ℝ) * G ^ 2 / ((d : ℝ) * ε) =
          (T : ℝ) / (d : ℝ) * (β * G * D) ^ 2 := by
        dsimp only [ε]
        field_simp
      rw [heq]
      have hsq : (β * G * D) ^ 2 ≤ 1 / 64 := by
        have h := pow_le_pow_left₀ (by positivity) hβGD 2
        linarith [show ((1 / 8 : ℝ) ^ 2) = 1 / 64 by norm_num]
      have hTd : (T : ℝ) / (d : ℝ) ≤ (T : ℝ) := div_le_self (Nat.cast_nonneg T) hd1
      have hmul : (T : ℝ) / (d : ℝ) * (β * G * D) ^ 2 ≤ (T : ℝ) * (1 / 64) :=
        mul_le_mul hTd hsq (by positivity) (Nat.cast_nonneg T)
      linarith
    have hlog_le : Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) ≤
        Real.log (1 + (T : ℝ) / 64) :=
      Real.log_le_log (by positivity) harg
    have hinv_le : 1 / (2 * β) ≤ 4 * (1 / α + G * D) := by
      have hmin : min (1 / (4 * G * D)) α = 2 * β := by dsimp only [β]; ring
      rw [← hmin]
      rcases le_total (1 / (4 * G * D)) α with hle | hle
      · rw [min_eq_left hle]
        have heq : 1 / (1 / (4 * G * D)) = 4 * G * D := by field_simp
        rw [heq]
        have : 0 < 1 / α := by positivity
        linarith
      · rw [min_eq_right hle]
        have h1 : 0 < 1 / α := by positivity
        have h2 : 0 < G * D := by positivity
        linarith
    have hlog_nn : 0 ≤ Real.log (1 + (T : ℝ) / 64) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have hcomb1 : 1 / (2 * β) + (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) / 64) ≤
        (d : ℝ) * (1 / (2 * β)) * (1 + Real.log (1 + (T : ℝ) / 64)) := by
      have hβpos : 0 < 1 / (2 * β) := by positivity
      rw [div_eq_mul_one_div (d : ℝ) (2 * β)]
      nlinarith
    have hcomb2 : (d : ℝ) * (1 / (2 * β)) * (1 + Real.log (1 + (T : ℝ) / 64)) ≤
        (d : ℝ) * (4 * (1 / α + G * D)) * (1 + Real.log (1 + (T : ℝ) / 64)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by linarith)
    have hcomb3 := mul_le_mul_of_nonneg_left (four_mul_one_add_log_le_five_mul_log hTge)
      (show 0 ≤ (1 / α + G * D) * (d : ℝ) by positivity)
    rw [hterm1] at hb
    have hstep2 : (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) ≤
        (d : ℝ) / (2 * β) * Real.log (1 + (T : ℝ) / 64) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith

end ONS

end Cslib.MachineLearning.OnlineLearning.OCO
