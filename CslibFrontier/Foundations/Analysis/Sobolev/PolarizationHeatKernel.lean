/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth nonnegative truncation, two-point polarization, and heat-kernel monotonicity

Intermediate infrastructure toward Krahn's Faber–Krahn Dirichlet eigenvalue inequality (proved in
the stacked downstream PR #18752) via two-point polarization and Gaussian heat-kernel monotonicity
(following the Brock–Solynin polarization approach):

1. Smooth nonnegative approximation `√(f x ^ 2 + delta ^ 2) - delta`, preserving `C_c^∞`, not
   increasing gradient norms, and converging in `L²` as `delta → 0+` (`exists_nonneg_rayleigh_lt`).
2. Closed affine half-spaces `halfSpace u c = {z | c ≤ ⟪z, u⟫}`, hyperplane reflections
   `halfSpaceReflect u c`, and two-point polarization `polarize u c g`, preserving `[a, b]` range,
   `Metric.ball 0 R₀` support (`c ≤ 0`), `LipschitzWith L`, superlevel-set volume, and `L²` norm.
3. Gaussian heat kernel `heatKernel t` and energy `heatEnergy t g`, with polarization monotonicity
   `heatEnergy t g ≤ heatEnergy t (polarize u c g)` (`heatEnergy_le_polarize`) and uniform-norm
   Lipschitz continuity (`abs_heatEnergy_sub_heatEnergy_le`).

## Main definitions

* `Cslib.ForMathlib.Analysis.halfSpace`: closed affine half-space `{z | c ≤ ⟪z, u⟫}`.
* `Cslib.ForMathlib.Analysis.halfSpaceReflect`: reflection across the boundary hyperplane.
* `Cslib.ForMathlib.Analysis.polarize`: two-point polarization across `halfSpace u c`.
* `Cslib.ForMathlib.Analysis.heatKernel`: Euclidean Gaussian heat kernel
  `(4πt)^(-n/2) exp(-‖z‖²/(4t))`.
* `Cslib.ForMathlib.Analysis.heatEnergy`: quadratic heat-kernel energy
  `∫ x, ∫ y, g x * p_t(x - y) * g y`.

## Main results

* `Cslib.ForMathlib.Analysis.exists_nonneg_rayleigh_lt`: nonnegative `C_c^∞` Rayleigh-quotient
  approximation within `eps > 0`.
* `Cslib.ForMathlib.Analysis.polarize_lipschitzWith`: polarization preserves `LipschitzWith L`.
* `Cslib.ForMathlib.Analysis.volume_polarize_gt`: polarization preserves superlevel-set volumes.
* `Cslib.ForMathlib.Analysis.integral_polarize_sq`: polarization preserves `L²` energy.
* `Cslib.ForMathlib.Analysis.heatEnergy_le_polarize`: two-point polarization increases heat energy.
* `Cslib.ForMathlib.Analysis.abs_heatEnergy_sub_heatEnergy_le`: uniform-norm stability of
  `heatEnergy t` on functions supported in `Metric.ball 0 R₀`.
-/

public section

open scoped BigOperators Real RealInnerProductSpace ENNReal
open MeasureTheory

namespace Cslib.ForMathlib.Analysis

/-! ## Section 1: Smooth nonnegative truncation -/

section NonnegTrunc

/-- Smooth nonnegative approximation `f_delta(x) = √(f x ^ 2 + delta ^ 2) - delta`. -/
private noncomputable def nonnegTrunc {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (delta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((f x) ^ 2 + delta ^ 2) - delta

/-- `nonnegTrunc f delta` is everywhere nonnegative. -/
private theorem nonnegTrunc_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (delta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ nonnegTrunc f delta x :=
  sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

private theorem tsupport_nonnegTrunc {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {delta : ℝ}
    (hdelta : 0 < delta) :
    tsupport (nonnegTrunc f delta) = tsupport f := by
  rw [tsupport, tsupport]
  congr 1
  ext x
  simp only [Function.mem_support, ne_eq, nonnegTrunc, sub_eq_zero]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) hdelta.le, add_eq_right, sq_eq_zero_iff]

/-- For `0 < delta`, `nonnegTrunc f delta` inherits compact support from `f`. -/
private theorem nonnegTrunc_hasCompactSupport {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hf : HasCompactSupport f) :
    HasCompactSupport (nonnegTrunc f delta) := by
  simpa [HasCompactSupport, tsupport_nonnegTrunc hdelta] using hf

/-- For `0 < delta`, `nonnegTrunc f delta` preserves `C^∞` regularity. -/
private theorem nonnegTrunc_contDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {delta : ℝ}
    (hdelta : 0 < delta) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (nonnegTrunc f delta) :=
  (((hf.pow 2).add contDiff_const).sqrt fun _ => by positivity).sub contDiff_const

private theorem nonnegTrunc_fderiv_norm_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {delta : ℝ}
    (hdelta : 0 < delta) {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (nonnegTrunc f delta) x‖ ≤ ‖fderiv ℝ f x‖ := by
  have hpos : 0 < (f x) ^ 2 + delta ^ 2 := by positivity
  have hfd : fderiv ℝ (nonnegTrunc f delta) x =
      (f x / Real.sqrt ((f x) ^ 2 + delta ^ 2)) • fderiv ℝ f x := by
    have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => (f y) ^ 2 + delta ^ 2) x :=
      (hf.pow 2).add_const _
    change fderiv ℝ (fun y => Real.sqrt ((f y) ^ 2 + delta ^ 2) - delta) x = _
    rw [fderiv_sub_const, fderiv_sqrt hsq hpos.ne', fderiv_add_const,
      (hf.hasFDerivAt.pow 2).fderiv, smul_smul]
    congr 1
    simp only [Nat.add_one_sub_one, pow_one, two_smul, ← two_mul]
    field_simp [Real.sqrt_ne_zero'.mpr hpos]
  rw [hfd, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos)]
  have h1 : |f x| / Real.sqrt ((f x) ^ 2 + delta ^ 2) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hpos)).mpr
      (Real.le_sqrt_of_sq_le (sq_abs (f x) ▸ le_add_of_nonneg_right (sq_nonneg _)))
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Smooth nonnegative truncation does not increase the Dirichlet gradient `L²` integral. -/
private theorem nonnegTrunc_grad_l2_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {delta : ℝ}
    (hdelta : 0 < delta) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (nonnegTrunc f delta) x‖ ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ^ 2 := by
  have hint {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
      (hg_cs : HasCompactSupport g) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ g x‖ ^ 2) :=
    ((((hg_cd.of_le (by simp)).continuous_fderiv one_ne_zero).norm).pow 2
      ).integrable_of_hasCompactSupport
      (((hg_cs.fderiv ℝ).comp_left norm_zero).comp_left (zero_pow two_ne_zero))
  exact integral_mono
    (hint (nonnegTrunc_contDiff hdelta hf_cd) (nonnegTrunc_hasCompactSupport hdelta hf_cs))
    (hint hf_cd hf_cs) fun x => pow_le_pow_left₀ (norm_nonneg _)
      (nonnegTrunc_fderiv_norm_le hdelta (hf_cd.differentiable (by simp)).differentiableAt) 2

/-- As `delta → 0+`, `nonnegTrunc f delta` converges to `f` in `L²` norm. -/
private theorem nonnegTrunc_tendsto_l2 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    Filter.Tendsto (fun delta : ℝ => ∫ x : EuclideanSpace ℝ (Fin n), (nonnegTrunc f delta x) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (f x) ^ 2)
    (Filter.Eventually.of_forall fun _ => (((Real.continuous_sqrt.comp
      ((hf_cont.pow 2).add continuous_const)).sub continuous_const).pow 2).aestronglyMeasurable)
    ?_ ((hf_cont.pow 2).integrable_of_hasCompactSupport (hf_cs.comp_left (zero_pow two_ne_zero)))
    (Filter.Eventually.of_forall fun x => by
      have hcont_d : Continuous (fun d : ℝ => (nonnegTrunc f d x) ^ 2) :=
        ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).sub
          continuous_id).pow 2
      simpa [nonnegTrunc, Real.sqrt_sq_eq_abs, sq_abs] using
        (hcont_d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [eventually_mem_nhdsWithin] with delta hdelta
  have h0 : 0 ≤ delta := le_of_lt hdelta
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : nonnegTrunc f delta x ≤ |f x| :=
    sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [abs_nonneg (f x), sq_abs (f x)]⟩)
  nlinarith [nonnegTrunc_nonneg (f := f) delta x, sq_abs (f x)]

/-- Given `f ∈ C_c^∞` with positive `L²` norm, produce a nonnegative `g ∈ C_c^∞` supported
inside `tsupport f` with strictly positive `L²` norm and Rayleigh quotient ≤ that of `f` + `eps`. -/
theorem exists_nonneg_rayleigh_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2) {eps : ℝ} (heps : 0 < eps) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      (∀ x, 0 ≤ g x) ∧ (0 < ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2) ∧
      (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ g x‖ ^ 2) /
          (∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2) <
        (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ^ 2) /
          (∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2) + eps := by
  have hlim := nonnegTrunc_tendsto_l2 hf_cd.continuous hf_cs
  have hev := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((hlim.eventually (lt_mem_nhds hf_pos)).and
      (((tendsto_const_nhds (x := ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ^ 2)).div hlim
        hf_pos.ne').eventually (gt_mem_nhds (lt_add_of_pos_right _ heps))))
  rcases hev.exists with ⟨delta, hdelta, hden_d, hquot_d⟩
  exact ⟨nonnegTrunc f delta, nonnegTrunc_contDiff hdelta hf_cd,
    nonnegTrunc_hasCompactSupport hdelta hf_cs, (tsupport_nonnegTrunc hdelta).subset,
    nonnegTrunc_nonneg delta, hden_d,
    (div_le_div_of_nonneg_right (nonnegTrunc_grad_l2_le hdelta hf_cd hf_cs)
      hden_d.le).trans_lt hquot_d⟩

end NonnegTrunc

/-! ## Section 2: Closed affine half-spaces and reflections -/

section HalfSpace

/-- Closed affine half-space `H = {z | c ≤ ⟪z, u⟫}`. -/
@[expose] def halfSpace {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z : EuclideanSpace ℝ (Fin n) | c ≤ ⟪z, u⟫}

/-- Reflection across the boundary hyperplane `{z | ⟪z, u⟫ = c}` of `halfSpace u c`. -/
@[expose] noncomputable def halfSpaceReflect {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  z - (2 * (⟪z, u⟫ - c)) • u

private theorem inner_halfSpaceReflect {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪halfSpaceReflect u c z, u⟫ = 2 * c - ⟪z, u⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [halfSpaceReflect, inner_sub_left, real_inner_smul_left, huu, mul_one]
  ring

/-- `halfSpaceReflect u c` is involutive when `‖u‖ = 1`. -/
theorem halfSpaceReflect_involutive {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) : Function.Involutive (halfSpaceReflect u c) := fun z => by
  simp only [halfSpaceReflect, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one]
  module

/-- A point is fixed by `halfSpaceReflect u c` iff it lies on the boundary hyperplane. -/
theorem halfSpaceReflect_eq_self_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    {c : ℝ} {z : EuclideanSpace ℝ (Fin n)} : halfSpaceReflect u c z = z ↔ ⟪z, u⟫ = c := by
  simp only [halfSpaceReflect, sub_eq_self, smul_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or, sub_eq_zero, hu, or_false]

private theorem reflection_affine_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanGeometry.reflection (AffineSubspace.mk' (c • u) (ℝ ∙ u)ᗮ) z =
      halfSpaceReflect u c z := by
  rw [EuclideanGeometry.reflection_apply_of_mem _ _ (AffineSubspace.self_mem_mk' _ _)]
  simp only [AffineSubspace.direction_mk', vsub_eq_sub, vadd_eq_add,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [halfSpaceReflect, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, real_inner_comm u, RCLike.ofReal_real_eq_id, id_eq,
    one_pow, div_one, mul_one]
  module

private theorem dist_halfSpaceReflect_comm {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (halfSpaceReflect u c x) y = dist x (halfSpaceReflect u c y) := by
  simp only [← reflection_affine_eq hu c]
  exact (EuclideanGeometry.dist_reflection _ x y).symm

/-- `halfSpaceReflect u c` is an isometry when `‖u‖ = 1`. -/
theorem halfSpaceReflect_isometry {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) : Isometry (halfSpaceReflect u c) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [← reflection_affine_eq hu c]
  exact (EuclideanGeometry.reflection (AffineSubspace.mk' (c • u) (ℝ ∙ u)ᗮ)).dist_map x y

/-- `halfSpaceReflect u c` is continuous. -/
theorem halfSpaceReflect_continuous {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Continuous (halfSpaceReflect u c) := by
  unfold halfSpaceReflect
  fun_prop

/-- Reflection `halfSpaceReflect u c` packaged as a measurable equivalence. -/
private noncomputable def halfSpaceReflectEquiv {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (c : ℝ) : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun := halfSpaceReflect u c
  invFun := halfSpaceReflect u c
  left_inv := halfSpaceReflect_involutive hu c
  right_inv := halfSpaceReflect_involutive hu c
  measurable_toFun := (halfSpaceReflect_continuous u c).measurable
  measurable_invFun := (halfSpaceReflect_continuous u c).measurable

@[simp]
private theorem coe_halfSpaceReflectEquiv {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (c : ℝ) : ⇑(halfSpaceReflectEquiv hu c) = halfSpaceReflect u c := by
  unfold halfSpaceReflectEquiv
  rfl

/-- `halfSpaceReflect u c` preserves Lebesgue volume when `‖u‖ = 1`. -/
theorem halfSpaceReflect_measurePreserving {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) : MeasurePreserving (halfSpaceReflect u c) volume volume := by
  have heq : halfSpaceReflect u c =
      fun x => (ℝ ∙ u)ᗮ.reflection (x + -(c • u)) + c • u := by
    ext x
    rw [← sub_eq_add_neg, ← reflection_affine_eq hu c,
      EuclideanGeometry.reflection_apply_of_mem _ _ (AffineSubspace.self_mem_mk' _ _)]
    simp only [AffineSubspace.direction_mk', vsub_eq_sub, vadd_eq_add]
  rw [heq]
  exact (measurePreserving_add_right volume (c • u)).comp
    (((ℝ ∙ u)ᗮ.reflection.measurePreserving).comp
      (measurePreserving_add_right volume (-(c • u))))

private theorem norm_sq_halfSpaceReflect_sub_norm_sq {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖halfSpaceReflect u c x‖ ^ 2 - ‖x‖ ^ 2 = -4 * c * (⟪x, u⟫ - c) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [← real_inner_self_eq_norm_sq, halfSpaceReflect, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u, huu, mul_one]
  ring

private theorem norm_le_norm_halfSpaceReflect {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {c : ℝ} (hc : c ≤ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfSpace u c) : ‖x‖ ≤ ‖halfSpaceReflect u c x‖ := by
  have hid := norm_sq_halfSpaceReflect_sub_norm_sq hu c x
  have : 0 ≤ ⟪x, u⟫ - c := sub_nonneg.mpr hx
  nlinarith [norm_nonneg x, norm_nonneg (halfSpaceReflect u c x)]

/-- Strict norm increase under reflection for points strictly inside `halfSpace u c` (`c < 0`). -/
theorem norm_sq_lt_norm_sq_halfSpaceReflect {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {c : ℝ} (hc : c < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : c < ⟪x, u⟫) :
    ‖x‖ ^ 2 < ‖halfSpaceReflect u c x‖ ^ 2 := by
  have hid := norm_sq_halfSpaceReflect_sub_norm_sq hu c x
  have : 0 < ⟪x, u⟫ - c := sub_pos.mpr hx
  nlinarith

private theorem norm_sq_sub_halfSpaceReflect_sub_norm_sq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - halfSpaceReflect u c y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (⟪x, u⟫ - c) * (⟪y, u⟫ - c) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [← real_inner_self_eq_norm_sq, halfSpaceReflect, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u, real_inner_comm y x, huu,
    mul_one]
  ring

private theorem norm_sub_halfSpaceReflect_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {c : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace u c)
    (hy : y ∉ halfSpace u c) : ‖x - halfSpaceReflect u c y‖ ≤ ‖x - y‖ := by
  have hid := norm_sq_sub_halfSpaceReflect_sub_norm_sq hu c x y
  have hx0 : 0 ≤ ⟪x, u⟫ - c := sub_nonneg.mpr hx
  have hy0 : ⟪y, u⟫ - c < 0 := sub_neg.mpr (not_le.mp hy)
  nlinarith [norm_nonneg (x - halfSpaceReflect u c y), norm_nonneg (x - y)]

private theorem norm_le_norm_sub_halfSpaceReflect {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {c : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace u c)
    (hy : y ∈ halfSpace u c) : ‖x - y‖ ≤ ‖x - halfSpaceReflect u c y‖ := by
  have hid := norm_sq_sub_halfSpaceReflect_sub_norm_sq hu c x y
  have hx0 : 0 ≤ ⟪x, u⟫ - c := sub_nonneg.mpr hx
  have hy0 : 0 ≤ ⟪y, u⟫ - c := sub_nonneg.mpr hy
  nlinarith [norm_nonneg (x - halfSpaceReflect u c y), norm_nonneg (x - y)]

private theorem ae_mem_openHalfSpaces {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, z ∈ {w | c < ⟪w, u⟫} ∪ {w | ⟪w, u⟫ < c} := by
  have hcompl : {x : EuclideanSpace ℝ (Fin n) |
      ¬ x ∈ {w | c < ⟪w, u⟫} ∪ {w | ⟪w, u⟫ < c}} =
      (AffineSubspace.mk' (c • u) (ℝ ∙ u)ᗮ : Set _) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_lt, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      sub_eq_zero, ← le_antisymm_iff]
  rw [ae_iff, hcompl]
  refine Measure.addHaar_affineSubspace volume _ fun htop => ?_
  have hmem : u ∈ (ℝ ∙ u)ᗮ :=
    (by simpa using congrArg AffineSubspace.direction htop : (ℝ ∙ u)ᗮ = ⊤) ▸ trivial
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left, hu] at hmem

private theorem integral_eq_setIntegral_openHalfSpace_add {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Integrable F) :
    ∫ x : EuclideanSpace ℝ (Fin n), F x =
      ∫ x in {z : EuclideanSpace ℝ (Fin n) | c < ⟪z, u⟫}, (F x + F (halfSpaceReflect u c x)) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {z | c < ⟪z, u⟫}
  let V : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪z, u⟫ < c}
  have hmp := halfSpaceReflect_measurePreserving hu c
  have hpre : halfSpaceReflectEquiv hu c ⁻¹' V = U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, coe_halfSpaceReflectEquiv,
      inner_halfSpaceReflect hu, U, V]
    constructor <;> intro h <;> linarith
  have hV_eq : ∫ x in V, F x = ∫ x in U, F (halfSpaceReflect u c x) :=
    hpre ▸ (hmp.setIntegral_preimage_emb (halfSpaceReflectEquiv hu c).measurableEmbedding F V).symm
  have hF_refl : Integrable (fun x => F (halfSpaceReflect u c x)) :=
    (hmp.integrable_comp_emb (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr hF
  have hV_meas : MeasurableSet V :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_openHalfSpaces hu c)]
  change ∫ x in U ∪ V, F x = _
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : c < ⟪_, u⟫) (h2 : ⟪_, u⟫ < c) =>
    lt_asymm h1 h2) hV_meas hF.integrableOn hF.integrableOn, hV_eq,
    ← integral_add hF.integrableOn hF_refl.integrableOn]

/-- Perpendicular-bisector half-space reflecting `x` onto `y` when `‖x‖ < ‖y‖`, with `0` strictly
in the interior of the half-space (`c < 0`). -/
theorem exists_halfSpace_reflect_eq_of_norm_lt {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x‖ < ‖y‖) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖u‖ = 1 ∧ c < 0 ∧ x ∈ halfSpace u c ∧
      halfSpaceReflect u c x = y := by
  have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hxy.ne (h ▸ rfl))
  let u : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
  let c : ℝ := (‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x - y‖)
  have hgap : ⟪x, u⟫ - c = ‖x - y‖ / 2 := by
    have hnsq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm y x]
      ring
    simp only [u, c, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    field_simp [hd_pos.ne']
    linarith
  refine ⟨u, c, ?_, div_neg_of_neg_of_pos (sub_neg.mpr (by nlinarith [norm_nonneg x]))
    (by positivity), sub_nonneg.mp (hgap.symm ▸ by positivity), ?_⟩
  · simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  · rw [halfSpaceReflect, hgap, show 2 * (‖x - y‖ / 2) = ‖x - y‖ by ring]
    simp only [u, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    abel

end HalfSpace

/-! ## Section 3: Two-point polarization -/

section Polarize

/-- Two-point polarization of `g` across the closed affine half-space `halfSpace u c`. -/
noncomputable def polarize {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  open Classical in
  if x ∈ halfSpace u c then max (g x) (g (halfSpaceReflect u c x))
  else min (g x) (g (halfSpaceReflect u c x))

/-- Value of `polarize u c g` inside `halfSpace u c`. -/
@[simp]
theorem polarize_mem_halfSpace {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace u c) :
    polarize u c g x = max (g x) (g (halfSpaceReflect u c x)) := by
  classical
  simp [polarize, hx]

/-- Value of `polarize u c g` outside `halfSpace u c`. -/
@[simp]
theorem polarize_not_mem_halfSpace {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ halfSpace u c) :
    polarize u c g x = min (g x) (g (halfSpaceReflect u c x)) := by
  classical
  simp [polarize, hx]

private theorem polarize_reflect_of_inner_gt {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {c : ℝ} (g : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : c < ⟪x, u⟫) :
    polarize u c g (halfSpaceReflect u c x) = min (g x) (g (halfSpaceReflect u c x)) := by
  have hsxH : halfSpaceReflect u c x ∉ halfSpace u c := by
    rw [halfSpace, Set.mem_ofPred_eq, inner_halfSpaceReflect hu]
    linarith
  rw [polarize_not_mem_halfSpace hsxH, halfSpaceReflect_involutive hu, min_comm]

private theorem polarize_eq_or_eq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polarize u c g x = g x ∨ polarize u c g x = g (halfSpaceReflect u c x) := by
  by_cases hx : x ∈ halfSpace u c
  · rw [polarize_mem_halfSpace hx]
    exact max_choice _ _
  · rw [polarize_not_mem_halfSpace hx]
    exact min_choice _ _

/-- Polarization preserves nonnegativity. -/
theorem polarize_nonneg {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ polarize u c g x :=
  (polarize_eq_or_eq u c g x).elim (· ▸ hg x) (· ▸ hg _)

/-- Polarization preserves range containment in `Set.Icc a b`. -/
theorem polarize_mem_Icc {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} {c a b : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ x, g x ∈ Set.Icc a b)
    (x : EuclideanSpace ℝ (Fin n)) : polarize u c g x ∈ Set.Icc a b :=
  (polarize_eq_or_eq u c g x).elim (· ▸ hg x) (· ▸ hg _)

/-- When `c ≤ 0` and `g ≥ 0` vanishes outside `Metric.ball 0 R₀`, so does `polarize u c g`. -/
theorem polarize_eq_zero_of_notMem_ball {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {c R0 : ℝ} (hc : c ≤ 0) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_supp : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, g x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx_out : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0) :
    polarize u c g x = 0 := by
  by_cases hx : x ∈ halfSpace u c
  · have hrefl_out : halfSpaceReflect u c x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0 := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx_out ⊢
      exact hx_out.trans (norm_le_norm_halfSpaceReflect hu hc hx)
    rw [polarize_mem_halfSpace hx, hg_supp x hx_out, hg_supp _ hrefl_out, max_self]
  · rw [polarize_not_mem_halfSpace hx, hg_supp x hx_out, min_eq_left (hg_nn _)]

/-- Two-point polarization preserves `LipschitzWith L`. -/
theorem polarize_lipschitzWith {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ)
    {L : NNReal} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LipschitzWith L g) :
    LipschitzWith L (polarize u c g) := by
  rw [lipschitzWith_iff_dist_le_mul] at hg ⊢
  let σ := halfSpaceReflect u c
  have hbound (x y : EuclideanSpace ℝ (Fin n)) :
      |g x - g y| ≤ L * dist x y ∧ |g (σ x) - g (σ y)| ≤ L * dist x y :=
    ⟨by simpa [Real.dist_eq] using hg x y, by
      simpa [σ, Real.dist_eq, (halfSpaceReflect_isometry hu c).dist_eq] using hg (σ x) (σ y)⟩
  have hL (x y : EuclideanSpace ℝ (Fin n)) (hx : x ∈ halfSpace u c) :
      |polarize u c g x - polarize u c g y| ≤ (L : ℝ) * dist x y := by
    obtain ⟨hxy, hsxy⟩ := hbound x y
    by_cases hy : y ∈ halfSpace u c
    · rw [polarize_mem_halfSpace hx, polarize_mem_halfSpace hy]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hxy hsxy)
    · rw [polarize_mem_halfSpace hx, polarize_not_mem_halfSpace hy]
      have hcross : dist x (σ y) ≤ dist x y := by
        simpa only [dist_eq_norm] using norm_sub_halfSpaceReflect_le hu hx hy
      have h1 : |g x - g (σ y)| ≤ L * dist x y :=
        (Real.dist_eq _ _ ▸ hg x (σ y)).trans (mul_le_mul_of_nonneg_left hcross L.coe_nonneg)
      have h2 : |g (σ x) - g y| ≤ L * dist x y :=
        (Real.dist_eq _ _ ▸ hg (σ x) y).trans
          (mul_le_mul_of_nonneg_left (dist_halfSpaceReflect_comm hu c x y ▸ hcross) L.coe_nonneg)
      rcases max_choice (g x) (g (σ x)) with hm | hm <;>
        rcases min_choice (g y) (g (σ y)) with hn | hn <;> rw [hm, hn]
      exacts [hxy, h1, h2, hsxy]
  intro x y
  rw [Real.dist_eq]
  by_cases hx : x ∈ halfSpace u c
  · exact hL x y hx
  · by_cases hy : y ∈ halfSpace u c
    · rw [abs_sub_comm, dist_comm]
      exact hL y x hy
    · rw [polarize_not_mem_halfSpace hx, polarize_not_mem_halfSpace hy]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hbound x y).1 (hbound x y).2)

/-- Polarization preserves continuity. -/
theorem polarize_continuous {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) : Continuous (polarize u c g) := by
  classical
  have heq : polarize u c g = fun x =>
      if c ≤ ⟪x, u⟫ then max (g x) (g (halfSpaceReflect u c x))
      else min (g x) (g (halfSpaceReflect u c x)) := rfl
  rw [heq]
  refine Continuous.if_le (hg.max (hg.comp (halfSpaceReflect_continuous u c)))
    (hg.min (hg.comp (halfSpaceReflect_continuous u c))) continuous_const
    (continuous_id.inner continuous_const) fun x hx => ?_
  simp [halfSpaceReflect, ← hx]

/-- Polarization preserves measurability. -/
theorem polarize_measurable {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) : Measurable (polarize u c g) := by
  classical
  have hmeas := (halfSpaceReflect_continuous u c).measurable
  have hset : MeasurableSet (halfSpace u c) :=
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  exact Measurable.ite hset (hg.max (hg.comp hmeas)) (hg.min (hg.comp hmeas))

/-- Polarization preserves integrability. -/
theorem polarize_integrable {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : Integrable g) :
    Integrable (polarize u c g) := by
  classical
  have hg_refl : Integrable (fun x => g (halfSpaceReflect u c x)) :=
    ((halfSpaceReflect_measurePreserving hu c).integrable_comp_emb
      (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr hg_int
  have hhs : NullMeasurableSet (halfSpace u c) volume :=
    (isClosed_le continuous_const
      (continuous_id.inner continuous_const)).measurableSet.nullMeasurableSet
  have hae : AEStronglyMeasurable (polarize u c g) volume := by
    refine (AEStronglyMeasurable.piecewise hhs
      ((hg_int.aestronglyMeasurable.sup hg_refl.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self)
      ((hg_int.aestronglyMeasurable.inf hg_refl.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self)).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ halfSpace u c <;> simp [polarize, hx]
  refine (hg_int.norm.add hg_refl.norm).mono' hae (Filter.Eventually.of_forall fun x => ?_)
  rcases polarize_eq_or_eq u c g x with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Polarization preserves Lebesgue superlevel-set volume `{x | s < g x}`. -/
theorem volume_polarize_gt {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (s : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | s < polarize u c g x} =
      volume {x : EuclideanSpace ℝ (Fin n) | s < g x} := by
  let σ := halfSpaceReflect u c
  let U : Set (EuclideanSpace ℝ (Fin n)) := {z | c < ⟪z, u⟫}
  let V : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪z, u⟫ < c}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hV_meas : MeasurableSet V :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hpart {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
      volume S = volume (S ∩ U) + volume (S ∩ V) := by
    rw [measure_congr (s := S) (t := S ∩ U ∪ S ∩ V) (by
      filter_upwards [ae_mem_openHalfSpaces hu c] with z hz
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, U, V] at hz ⊢
      tauto),
      measure_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S ∩ U) (h2 : _ ∈ S ∩ V) =>
        lt_asymm (show c < ⟪_, u⟫ from h1.2) (show ⟪_, u⟫ < c from h2.2)) (hS.inter hV_meas)]
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | s < g x} ∩ U
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | s < g (σ x)}
  have hB_meas : MeasurableSet B :=
    hU_meas.inter ((hg.comp (halfSpaceReflect_continuous u c).measurable) measurableSet_Ioi)
  have hmp := halfSpaceReflect_measurePreserving hu c
  have hV_iff (z : EuclideanSpace ℝ (Fin n)) : ⟪σ z, u⟫ < c ↔ c < ⟪z, u⟫ := by
    rw [inner_halfSpaceReflect hu]
    constructor <;> intro h <;> linarith
  have hPU : {x | s < polarize u c g x} ∩ U = A ∪ B := by
    ext x
    by_cases hx : c < ⟪x, u⟫
    · simp [A, B, U, σ, hx, polarize_mem_halfSpace hx.le, lt_max_iff]
    · simp [A, B, U, hx]
  have hPV : volume ({x | s < polarize u c g x} ∩ V) = volume (A ∩ B) := by
    rw [← hmp.measure_preimage_equiv (f := halfSpaceReflectEquiv hu c)]
    congr 1
    ext x
    by_cases hx : c < ⟪x, u⟫
    · simp [U, V, A, B, σ, hV_iff, hx, polarize_reflect_of_inner_gt hu g hx]
    · simp [U, V, A, B, σ, hV_iff, hx]
  have hBV : volume B = volume ({x | s < g x} ∩ V) := by
    conv_rhs => rw [← hmp.measure_preimage_equiv (f := halfSpaceReflectEquiv hu c)]
    congr 1
    ext x
    simp [U, V, B, σ, hV_iff, and_comm]
  rw [hpart (measurableSet_lt measurable_const (polarize_measurable c hg)),
    hpart (measurableSet_lt measurable_const hg), hPU, hPV,
    measure_union_add_inter A hB_meas, ← hBV]

/-- Polarization preserves `L²` integral. -/
theorem integral_polarize_sq {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun x => (g x) ^ 2)) :
    ∫ x : EuclideanSpace ℝ (Fin n), (polarize u c g x) ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2 := by
  have hg_refl_int : Integrable (fun x => (g (halfSpaceReflect u c x)) ^ 2) :=
    ((halfSpaceReflect_measurePreserving hu c).integrable_comp_emb
      (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr hg_int
  have hpg_int : Integrable (fun x => (polarize u c g x) ^ 2) :=
    (hg_int.add hg_refl_int).mono'
      ((polarize_measurable c hg_meas).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rcases polarize_eq_or_eq u c g x with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _))
  rw [integral_eq_setIntegral_openHalfSpace_add hu c hpg_int,
    integral_eq_setIntegral_openHalfSpace_add hu c hg_int]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet fun x hx => ?_
  have hx' : c < ⟪x, u⟫ := hx
  rw [polarize_mem_halfSpace hx'.le, polarize_reflect_of_inner_gt hu g hx']
  rcases le_total (g x) (g (halfSpaceReflect u c x)) with h | h <;>
    simp [h, add_comm]

/-- Weighted integral difference `(polarize u c g - g)` against `w`, folded onto
`{z | c < ⟪z, u⟫}`. -/
theorem polarize_weighted_integral_sub {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (c : ℝ) {g w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgw : Integrable (fun x => g x * w x))
    (hpgw : Integrable (fun x => polarize u c g x * w x)) :
    (∫ x : EuclideanSpace ℝ (Fin n), polarize u c g x * w x) -
        (∫ x : EuclideanSpace ℝ (Fin n), g x * w x) =
      ∫ x in {z : EuclideanSpace ℝ (Fin n) | c < ⟪z, u⟫},
        (polarize u c g x - g x) * (w x - w (halfSpaceReflect u c x)) := by
  have hmp := halfSpaceReflect_measurePreserving hu c
  have hpgw_refl : Integrable (fun x => polarize u c g (halfSpaceReflect u c x) *
      w (halfSpaceReflect u c x)) :=
    (hmp.integrable_comp_emb (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr hpgw
  have hgw_refl : Integrable (fun x => g (halfSpaceReflect u c x) * w (halfSpaceReflect u c x)) :=
    (hmp.integrable_comp_emb (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr hgw
  have h1_int : IntegrableOn (fun x => polarize u c g x * w x +
      polarize u c g (halfSpaceReflect u c x) * w (halfSpaceReflect u c x))
      {z : EuclideanSpace ℝ (Fin n) | c < ⟪z, u⟫} := (hpgw.add hpgw_refl).integrableOn
  have h2_int : IntegrableOn (fun x => g x * w x +
      g (halfSpaceReflect u c x) * w (halfSpaceReflect u c x))
      {z : EuclideanSpace ℝ (Fin n) | c < ⟪z, u⟫} := (hgw.add hgw_refl).integrableOn
  rw [integral_eq_setIntegral_openHalfSpace_add (F := fun x => polarize u c g x * w x) hu c hpgw,
    integral_eq_setIntegral_openHalfSpace_add (F := fun x => g x * w x) hu c hgw,
    ← integral_sub h1_int h2_int]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet fun x hx => ?_
  have hx' : c < ⟪x, u⟫ := hx
  rw [polarize_mem_halfSpace hx'.le, polarize_reflect_of_inner_gt hu g hx']
  rcases le_total (g x) (g (halfSpaceReflect u c x)) with h | h <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h] <;> ring

end Polarize

/-! ## Section 4: Gaussian heat kernel and polarization monotonicity -/

section HeatKernel

/-- Gaussian heat kernel `p_t(z) = (4 π t)^(-n/2) exp(-‖z‖^2 / (4 t))`. -/
@[expose] noncomputable def heatKernel {n : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- Heat-kernel quadratic form `J_t(g) = ∫ x, ∫ y, g x * p_t(x - y) * g y`. -/
@[expose] noncomputable def heatEnergy {n : ℕ} (t : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ∫ y : EuclideanSpace ℝ (Fin n), g x * heatKernel t (x - y) * g y

/-- Nonnegativity of `heatKernel t z` for `0 < t`. -/
theorem heatKernel_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel t z :=
  mul_nonneg (by positivity [Real.pi_pos]) (Real.exp_pos _).le

private theorem heatKernel_le {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernel t z ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) :=
  mul_le_of_le_one_right (by positivity [Real.pi_pos])
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by linarith)))

/-- Continuity of `heatKernel t`. -/
theorem heatKernel_continuous {n : ℕ} (t : ℝ) : Continuous (heatKernel (n := n) t) :=
  continuous_const.mul (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const (4 * t)))

private theorem heatKernel_sub_halfSpaceReflect_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {c t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfSpace u c) (hy : y ∈ halfSpace u c) :
    heatKernel t (x - halfSpaceReflect u c y) ≤ heatKernel t (x - y) := by
  have hnorm := norm_le_norm_sub_halfSpaceReflect hu hx hy
  have hbase : 0 ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by positivity [Real.pi_pos]
  unfold heatKernel
  gcongr

private theorem heatEnergy_integrable_prod {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g p.1 * heatKernel t (p.1 - p.2) * g p.2) := by
  refine ((hg.norm.mul_prod hg.norm).const_mul ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))).mono'
    ((hg.aestronglyMeasurable.comp_fst.mul
      ((heatKernel_continuous t).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable.comp_snd)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (heatKernel_nonneg ht _)]
  have := heatKernel_le (n := n) ht (p.1 - p.2)
  calc ‖g p.1‖ * heatKernel t (p.1 - p.2) * ‖g p.2‖
      ≤ ‖g p.1‖ * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ‖g p.2‖ := by gcongr
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * (‖g p.1‖ * ‖g p.2‖) := by ring

/-- Product-integral representation of `heatEnergy t g` for `g ∈ L¹`. -/
theorem heatEnergy_eq_integral_prod {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g) :
    heatEnergy t g =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        g p.1 * heatKernel t (p.1 - p.2) * g p.2 :=
  (integral_prod _ (heatEnergy_integrable_prod ht hg)).symm

private theorem heatKernel_inner_integrable {n : ℕ} {t : ℝ} (ht : 0 < t)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_int : Integrable h)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => h x * heatKernel t (x - y) * h y) :=
  (hh_int.norm.const_mul (‖h x‖ * (4 * Real.pi * t) ^ (-(n : ℝ) / 2))).mono'
    (((continuous_const.mul ((heatKernel_continuous t).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hh_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (heatKernel_nonneg ht _)]
      have := heatKernel_le (n := n) ht (x - y)
      gcongr)

private theorem orbit_rearrangement_le {a b c d K1 K2 : ℝ} (hK : K2 ≤ K1) :
    a * K1 * c + a * K2 * d + b * K2 * c + b * K1 * d ≤
      max a b * K1 * max c d + max a b * K2 * min c d +
        min a b * K2 * max c d + min a b * K1 * min c d := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hab, hcd] <;>
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
      (sub_nonneg.mpr hK)]

private theorem heatEnergy_eq_setIntegral_orbit {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (c : ℝ) {t : ℝ} (ht : 0 < t) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_int : Integrable h) :
    let σ := halfSpaceReflect u c
    let U : Set (EuclideanSpace ℝ (Fin n)) := {z | c < ⟪z, u⟫}
    let orbitSum := fun x y : EuclideanSpace ℝ (Fin n) =>
      h x * heatKernel t (x - y) * h y + h x * heatKernel t (x - σ y) * h (σ y) +
        h (σ x) * heatKernel t (σ x - y) * h y + h (σ x) * heatKernel t (σ x - σ y) * h (σ y)
    heatEnergy t h = ∫ x in U, ∫ y in U, orbitSum x y ∧
      IntegrableOn (fun x => ∫ y in U, orbitSum x y) U ∧
      ∀ x, IntegrableOn (fun y => orbitSum x y) U := by
  intro σ U orbitSum
  have hU_meas : MeasurableSet U :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmp := halfSpaceReflect_measurePreserving hu c
  have hinner (x : EuclideanSpace ℝ (Fin n)) :
      (∫ y, h x * heatKernel t (x - y) * h y) +
        (∫ y, h (σ x) * heatKernel t (σ x - y) * h y) =
          ∫ y in U, orbitSum x y ∧ IntegrableOn (fun y => orbitSum x y) U := by
    have h1 := heatKernel_inner_integrable ht hh_int x
    have h2 := heatKernel_inner_integrable ht hh_int (σ x)
    have h1r : Integrable (fun y => h x * heatKernel t (x - σ y) * h (σ y)) :=
      (hmp.integrable_comp_emb (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr h1
    have h2r : Integrable (fun y => h (σ x) * heatKernel t (σ x - σ y) * h (σ y)) :=
      (hmp.integrable_comp_emb (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr h2
    refine ⟨?_, (((h1.add h1r).add (h2.add h2r)).congr (Filter.Eventually.of_forall fun y => by
      simp only [orbitSum, Pi.add_apply]
      ring)).integrableOn⟩
    have h1_int : IntegrableOn (fun y => h x * heatKernel t (x - y) * h y +
        h x * heatKernel t (x - σ y) * h (σ y)) U := (h1.add h1r).integrableOn
    have h2_int : IntegrableOn (fun y => h (σ x) * heatKernel t (σ x - y) * h y +
        h (σ x) * heatKernel t (σ x - σ y) * h (σ y)) U := (h2.add h2r).integrableOn
    rw [integral_eq_setIntegral_openHalfSpace_add hu c h1,
      integral_eq_setIntegral_openHalfSpace_add hu c h2, ← integral_add h1_int h2_int]
    refine setIntegral_congr_fun hU_meas fun y _ => ?_
    simp only [orbitSum]
    ring
  have houter := (heatEnergy_integrable_prod ht hh_int).integral_prod_left
  have houter_r :=
    (hmp.integrable_comp_emb (halfSpaceReflectEquiv hu c).measurableEmbedding).mpr houter
  refine ⟨?_, (houter.add houter_r).integrableOn.congr_fun (fun x _ => (hinner x).1)
    hU_meas, fun x => (hinner x).2⟩
  rw [heatEnergy, integral_eq_setIntegral_openHalfSpace_add hu c houter]
  exact setIntegral_congr_fun hU_meas fun x _ => (hinner x).1

/-- Two-point polarization does not decrease the Gaussian heat energy `heatEnergy t`. -/
theorem heatEnergy_le_polarize {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (c : ℝ)
    {t : ℝ} (ht : 0 < t) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : Integrable g) :
    heatEnergy t g ≤ heatEnergy t (polarize u c g) := by
  have hU_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | c < ⟪z, u⟫} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  obtain ⟨hg_eq, hg_out, hg_in⟩ := heatEnergy_eq_setIntegral_orbit hu c ht hg_int
  obtain ⟨hpg_eq, hpg_out, hpg_in⟩ :=
    heatEnergy_eq_setIntegral_orbit hu c ht (polarize_integrable hu c hg_int)
  rw [hg_eq, hpg_eq]
  refine setIntegral_mono_on hg_out hpg_out hU_meas fun x hx =>
    setIntegral_mono_on (hg_in x) (hpg_in x) hU_meas fun y hy => ?_
  have hx' : c < ⟪x, u⟫ := hx
  have hy' : c < ⟪y, u⟫ := hy
  have hK_same : heatKernel t (halfSpaceReflect u c x - halfSpaceReflect u c y) =
      heatKernel t (x - y) := by
    simp only [heatKernel, ← dist_eq_norm, (halfSpaceReflect_isometry hu c).dist_eq]
  have hK_opp : heatKernel t (halfSpaceReflect u c x - y) =
      heatKernel t (x - halfSpaceReflect u c y) := by
    simp only [heatKernel, ← dist_eq_norm, dist_halfSpaceReflect_comm hu c x y]
  dsimp only
  rw [hK_same, hK_opp, polarize_mem_halfSpace hx'.le, polarize_reflect_of_inner_gt hu g hx',
    polarize_mem_halfSpace hy'.le, polarize_reflect_of_inner_gt hu g hy']
  exact orbit_rearrangement_le (heatKernel_sub_halfSpaceReflect_le hu ht hx'.le hy'.le)

/-- Uniform-norm Lipschitz bound for `heatEnergy t` for functions supported in
`Metric.ball 0 R0`. -/
theorem abs_heatEnergy_sub_heatEnergy_le {n : ℕ} {t M R0 eps : ℝ} (ht : 0 < t)
    {g1 g2 : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2)
    (hg1_bdd : ∀ x, ‖g1 x‖ ≤ M) (hg2_bdd : ∀ x, ‖g2 x‖ ≤ M)
    (hg1_supp : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, g1 x = 0)
    (hg2_supp : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, g2 x = 0)
    (hdiff : ∀ x, |g1 x - g2 x| ≤ eps) :
    |heatEnergy t g1 - heatEnergy t g2| ≤
      2 * M * eps * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0)) ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg1_bdd 0)
  have heps : 0 ≤ eps := (abs_nonneg _).trans (hdiff 0)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R0
  have int_ball {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_m : Measurable g) (hg_b : ∀ x, ‖g x‖ ≤ M)
      (hg_s : ∀ x ∉ B, g x = 0) : Integrable g :=
    ((integrable_indicator_iff (s := B) measurableSet_ball
      (f := fun _ : EuclideanSpace ℝ (Fin n) => M)).mpr
      (integrableOn_const (s := B) (hs := measure_ball_lt_top.ne))).mono'
      hg_m.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ B
        · simpa [hx] using hg_b x
        · simp [hx, hg_s x hx])
  have hi1 := int_ball hg1_meas hg1_bdd hg1_supp
  have hi2 := int_ball hg2_meas hg2_bdd hg2_supp
  rw [heatEnergy_eq_integral_prod ht hi1, heatEnergy_eq_integral_prod ht hi2,
    ← integral_sub (heatEnergy_integrable_prod ht hi1) (heatEnergy_integrable_prod ht hi2),
    ← Real.norm_eq_abs]
  let C : ℝ := 2 * M * eps * (4 * Real.pi * t) ^ (-(n : ℝ) / 2)
  have hbound_int : Integrable ((B ×ˢ B).indicator fun _ => C) (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_ball.prod measurableSet_ball)).mpr
      (integrableOn_const (hs := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne))
  refine (norm_integral_le_of_norm_le hbound_int (Filter.Eventually.of_forall fun p => ?_)).trans_eq
    ?_
  · by_cases hp : p ∈ B ×ˢ B
    · simp only [Set.indicator_of_mem hp, Real.norm_eq_abs]
      have hsplit : g1 p.1 * heatKernel t (p.1 - p.2) * g1 p.2 -
          g2 p.1 * heatKernel t (p.1 - p.2) * g2 p.2 =
          (g1 p.1 - g2 p.1) * heatKernel t (p.1 - p.2) * g1 p.2 +
            g2 p.1 * heatKernel t (p.1 - p.2) * (g1 p.2 - g2 p.2) := by ring
      have hk_nn := heatKernel_nonneg (n := n) ht (p.1 - p.2)
      have hk_le := heatKernel_le (n := n) ht (p.1 - p.2)
      have h1 := hdiff p.1
      have h2 := hg1_bdd p.2
      have h3 := hg2_bdd p.1
      have h4 := hdiff p.2
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg hk_nn, ← Real.norm_eq_abs] at h1 h4 ⊢
      calc ‖g1 p.1 - g2 p.1‖ * heatKernel t (p.1 - p.2) * ‖g1 p.2‖ +
            ‖g2 p.1‖ * heatKernel t (p.1 - p.2) * ‖g1 p.2 - g2 p.2‖
          ≤ eps * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * M +
            M * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * eps := by gcongr
        _ = C := by
            dsimp only [C]
            ring
    · simp only [Set.indicator_of_notMem hp, Real.norm_eq_abs]
      rw [Set.mem_prod, not_and_or] at hp
      rcases hp with h | h <;> simp [hg1_supp _ h, hg2_supp _ h]
  · rw [integral_indicator (measurableSet_ball.prod measurableSet_ball), setIntegral_const,
      smul_eq_mul, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [C, Measure.real, pow_two]
    ring

end HeatKernel

section Examples

-- Non-vacuity witness for `exists_nonneg_rayleigh_lt`: a sign-changing bump function `b x * x 0`
-- yields a nonnegative `C_c^∞` function with positive `L²` norm and bounded Rayleigh quotient.
private example :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (0 < ∫ x : EuclideanSpace ℝ (Fin 1), (g x) ^ 2) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => b x * x 0
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    b.contDiff.mul ((EuclideanSpace.proj (0 : Fin 1)).contDiff (𝕜 := ℝ))
  have hf_cs : HasCompactSupport f := b.hasCompactSupport.mul_right
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => (f x) ^ 2) :=
    hf_cd.continuous.pow 2
  have hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), (f x) ^ 2 :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hf_cs.comp_left (zero_pow two_ne_zero)) (fun _ => sq_nonneg _)
      (x := EuclideanSpace.single 0 (1 / 2)) (by
        have hmem : EuclideanSpace.single 0 (1 / 2 : ℝ) ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
          simp [Metric.mem_closedBall, dist_zero_right]
          norm_num
        have hb1 : b (EuclideanSpace.single 0 (1 / 2)) = 1 := b.one_of_mem_closedBall hmem
        norm_num [f, hb1])
  obtain ⟨g, hg_cd, hg_cs, _, hg_nn, hg_pos, _⟩ :=
    exists_nonneg_rayleigh_lt hf_cd hf_cs hf_pos zero_lt_one
  exact ⟨g, hg_cd, hg_cs, hg_nn, hg_pos⟩

-- Non-vacuity witness for `polarize` and `heatEnergy_le_polarize` on an asymmetric bump function.
private example :
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let b : ContDiffBump (-u) := ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩
    polarize u 0 b u ≠ b u ∧
      ∫ x : EuclideanSpace ℝ (Fin 1), (polarize u 0 b x) ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin 1), (b x) ^ 2 ∧
      heatEnergy 1 b ≤ heatEnergy 1 (polarize u 0 b) := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let b : ContDiffBump (-u) := ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩
  have hu : ‖u‖ = 1 := by simp [u]
  have hb_int : Integrable (b : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) => (b x) ^ 2) :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left (zero_pow two_ne_zero))
  have hneq : polarize u 0 b u ≠ b u := by
    have hmem : u ∈ halfSpace u 0 := by simp [halfSpace, hu]
    have href : halfSpaceReflect u 0 u = -u := by simp [halfSpaceReflect, hu, two_smul]
    have hbu : b u = 0 := by
      by_contra hne
      have hball : u ∈ Metric.ball (-u) b.rOut := by
        rw [← b.support_eq]
        exact hne
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu] at hball
      norm_num [b] at hball
    have hb_neg : b (-u) = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [polarize_mem_halfSpace hmem, href, hbu, hb_neg]
    norm_num
  exact ⟨hneq, integral_polarize_sq hu 0 b.continuous.measurable hb2_int,
    heatEnergy_le_polarize hu 0 one_pos hb_int⟩

end Examples

end Cslib.ForMathlib.Analysis
