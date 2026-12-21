/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/Distributions/Gaussian/`
-- `Sheppard.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Euclidean.Angle.Unoriented.Basic
public import CslibFrontier.Foundations.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Polar
import CslibFrontier.Foundations.Probability.Gaussian.Real

/-!
# Sheppard's bound and formula for threshold crossings of correlated Gaussians

Let `X` be a standard Gaussian vector of a finite-dimensional real inner product space, and let
`u`, `v` be vectors of equal norm at angle `θ`. When the common norm is positive, `⟪u, X⟫` and
`⟪v, X⟫` are Gaussians of equal variance with correlation `cos θ`. **Sheppard's bound**
(`measureReal_stdGaussian_mem_uIoc_le_angle`): a threshold `t` lies between `⟪u, X⟫` and
`⟪v, X⟫` with probability at most `θ / π`. For vectors of positive norm the bound is attained at
`t = 0`: that is **Sheppard's formula** [Sheppard1899] [O'Donnell, Example 11.19][ODonnell2014]
for the probability that two correlated Gaussians differ in sign
(`measureReal_stdGaussian_zero_mem_uIoc_eq_angle`, which needs only `u ≠ 0` and `v ≠ 0`, since
the signs are unchanged by rescaling). For `u = v = 0` the crossing event is empty while
Mathlib's `angle 0 0` is `π / 2`, so the bound is then strict.

The proof has four steps.

1. *Change of variables.* The vectors `u + v` and `v - u` are orthogonal, so `U = ⟪u + v, X⟫` and
   `V = ⟪v - u, X⟫` are independent centered Gaussians, and a crossing at `t` forces
   `|U - 2 t| ≤ |V|`.
2. *Anderson's inequality on the line* (`ProbabilityTheory.gaussianReal_Icc_le`). Conditioning on
   `V`, the shift `2 t` only decreases the probability.
3. *The planar angle law* (`gaussianReal_prod_setOf_abs_le_mul_abs`). For independent standard
   Gaussians `Z₁`, `Z₂`, the event `|Z₁| ≤ k |Z₂|` constrains only the angle of `(Z₁, Z₂)` in
   polar coordinates, to two arcs of total length `4 arctan k`, so it has probability
   `(2 / π) arctan k`. Rescaling, `|U| ≤ |V|` has probability `(2 / π) arctan (‖v - u‖ / ‖u + v‖)`
   (`measureReal_stdGaussian_mem_uIoc_le_arctan`).
4. *The half-angle formula* (`Cslib.ForMathlib.InnerProductGeometry.angle_eq_two_mul_arctan`). For
   vectors of equal norm at angle `θ < π`, the ratio `‖v - u‖ / ‖u + v‖` is `tan (θ / 2)`.

For Sheppard's formula, outside the null event `⟪v, X⟫ = 0`, `⟪u, X⟫` and `⟪v, X⟫` have the same
sign exactly when `⟪u, X⟫` and `⟪-v, X⟫` differ in sign, so Sheppard's bound at angle
`angle u (-v) = π - θ` gives the matching lower bound.

The event that `t` lies between `x` and `y`, the lower one strictly below `t`, is
`t ∈ Set.uIoc x y`.

## Main results

* `ProbabilityTheory.gaussianReal_prod_setOf_abs_le_mul_abs`: the planar angle law.
* `ProbabilityTheory.gaussianReal_prod_setOf_abs_le_mul_abs_of_ne_zero`: the planar angle law for
  centered Gaussians of any variances.
* `ProbabilityTheory.measureReal_stdGaussian_mem_uIoc_le_arctan`,
  `ProbabilityTheory.measureReal_stdGaussian_mem_uIoc_le_angle`: Sheppard's bound.
* `ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_angle`,
  `ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`: Sheppard's formula.

## References

* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory Real Set
open Cslib.ForMathlib.InnerProductGeometry (angle_eq_two_mul_arctan)
open Cslib.ForMathlib.ProbabilityTheory
  (integral_Ioi_planarGaussianRadialWeight measureReal_prod_gaussianReal_polar
    planarGaussianRadialWeight)
open scoped NNReal ENNReal RealInnerProductSpace Interval

namespace ProbabilityTheory

/-! ### The planar angle law -/

/-- The angles with `|cos θ| ≤ k |sin θ|` are those with `|cos θ| ≤ sin (arctan k)`. -/
private theorem abs_cos_le_mul_abs_sin_iff {k : ℝ} (hk : 0 ≤ k) (θ : ℝ) :
    |cos θ| ≤ k * |sin θ| ↔ |cos θ| ≤ sin (arctan k) := by
  have hs : 0 ≤ sin (arctan k) := sin_arctan_nonneg.2 hk
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), ← sq_le_sq₀ (abs_nonneg _) hs, mul_pow,
    sq_abs, sq_abs, sin_arctan, div_pow, sq_sqrt (by positivity), sin_sq,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The angles in `(-π, π)` with `|cos θ| ≤ k |sin θ|` form two arcs of half-width `arctan k`,
centered at `±π / 2`. -/
private theorem angle_set_eq {k : ℝ} (hk : 0 ≤ k) :
    {θ : ℝ | |cos θ| ≤ k * |sin θ|} ∩ Ioo (-π) π =
      Icc (π / 2 - arctan k) (π / 2 + arctan k) ∪
        Icc (-(π / 2 + arctan k)) (-(π / 2 - arctan k)) := by
  set a := arctan k with ha
  have ha0 : 0 ≤ a := arctan_nonneg.2 hk
  have ha1 : a < π / 2 := arctan_lt_pi_div_two k
  have hmem : ∀ ψ ∈ Icc (0 : ℝ) π, |cos ψ| ≤ sin a ↔ π / 2 - a ≤ ψ ∧ ψ ≤ π / 2 + a := by
    intro ψ hψ
    rw [abs_le, show -sin a = cos (π / 2 + a) by rw [add_comm, cos_add_pi_div_two],
      ← cos_pi_div_two_sub, strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ hψ,
      strictAntiOn_cos.le_iff_ge hψ ⟨by linarith, by linarith⟩, and_comm]
  ext θ
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, mem_Icc]
  rw [abs_cos_le_mul_abs_sin_iff hk, ← ha]
  refine ⟨fun ⟨h, h1, h2⟩ => ?_, fun h => ?_⟩
  · have := (hmem |θ| ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩).1 (by rwa [cos_abs])
    rcases abs_cases θ with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at this
    exacts [Or.inl this, Or.inr ⟨by linarith, by linarith⟩]
  · have hθ : π / 2 - a ≤ |θ| ∧ |θ| ≤ π / 2 + a :=
      h.elim (fun ⟨h1, h2⟩ => ⟨le_abs.2 (Or.inl h1), abs_le.2 ⟨by linarith, h2⟩⟩)
        fun ⟨h1, h2⟩ => ⟨le_abs.2 (Or.inr (le_neg.1 h2)), abs_le.2 ⟨h1, by linarith⟩⟩
    have hb := abs_lt.1 (show |θ| < π by linarith)
    exact ⟨cos_abs θ ▸ (hmem |θ| ⟨abs_nonneg _, by linarith⟩).2 hθ, by linarith, by linarith⟩

/-- The angles in `(-π, π)` with `|cos θ| ≤ k |sin θ|` have total length `4 arctan k`. -/
private theorem volume_angle_set {k : ℝ} (hk : 0 ≤ k) :
    volume ({θ : ℝ | |cos θ| ≤ k * |sin θ|} ∩ Ioo (-π) π) = ENNReal.ofReal (4 * arctan k) := by
  have ha0 : 0 ≤ arctan k := arctan_nonneg.2 hk
  have ha1 : arctan k < π / 2 := arctan_lt_pi_div_two k
  rw [angle_set_eq hk,
    measure_union (Set.disjoint_left.2 fun _ h1 h2 => by linarith [h1.1, h2.2]) measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact congrArg ENNReal.ofReal (by ring)

/-- **The planar angle law.** For independent standard Gaussians `Z₁` and `Z₂`, the event
`|Z₁| ≤ k |Z₂|` has probability `(2 / π) arctan k`. -/
theorem gaussianReal_prod_setOf_abs_le_mul_abs {k : ℝ} (hk : 0 ≤ k) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | |p.1| ≤ k * |p.2|} =
      ENNReal.ofReal (2 / π * arctan k) := by
  set A : Set (ℝ × ℝ) := {p | |p.1| ≤ k * |p.2|} with hA
  have hAm : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  set B : Set ℝ := {θ | |cos θ| ≤ k * |sin θ|} with hB
  have hBm : MeasurableSet B := measurableSet_le (by fun_prop) (by fun_prop)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (arctan_nonneg.2 hk)), ← measureReal_def,
    measureReal_prod_gaussianReal_polar hAm]
  have hangular {r : ℝ} (hr : 0 < r) :
      ∫ φ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) (r * cos φ, r * sin φ) =
        4 * arctan k := by
    have hmem (φ : ℝ) : (r * cos φ, r * sin φ) ∈ A ↔ φ ∈ B := by
      simp only [hA, hB, mem_ofPred_eq, abs_mul, abs_of_pos hr]
      rw [mul_left_comm, mul_le_mul_iff_right₀ hr]
    calc
      _ = ∫ φ in Ioo (-π) π, B.indicator 1 φ :=
        setIntegral_congr_fun measurableSet_Ioo fun φ _ => by simp only [indicator_apply, hmem,
          Pi.one_apply]
      _ = _ := by
        rw [integral_indicator_one hBm, Measure.real, Measure.restrict_apply hBm,
          volume_angle_set hk,
          ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (arctan_nonneg.2 hk))]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => congrArg (planarGaussianRadialWeight r * ·) (hangular hr)),
    integral_mul_const, integral_Ioi_planarGaussianRadialWeight]
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
  field_simp [pi_ne_zero]
  ring

/-- `gaussianReal 0 s` is the image of the standard Gaussian under `x ↦ √s x`. -/
private theorem gaussianReal_map_sqrt_mul (s : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => √(s : ℝ) * x) = gaussianReal 0 s := by
  rw [gaussianReal_map_const_mul, mul_zero]
  exact congrArg (gaussianReal 0) (NNReal.eq (by simp))

/-- **The planar angle law for any variances.** For independent centered Gaussians `X` and `Y`
of variances `s ≠ 0` and `r`, the event `|X| ≤ k |Y|` has probability
`(2 / π) arctan (k √r / √s)`. -/
theorem gaussianReal_prod_setOf_abs_le_mul_abs_of_ne_zero {s r : ℝ≥0} (hs : s ≠ 0) {k : ℝ}
    (hk : 0 ≤ k) :
    ((gaussianReal 0 s).prod (gaussianReal 0 r)) {p : ℝ × ℝ | |p.1| ≤ k * |p.2|} =
      ENNReal.ofReal (2 / π * arctan (k * √(r : ℝ) / √(s : ℝ))) := by
  have hs' : 0 < √(s : ℝ) := sqrt_pos.2 (by positivity)
  rw [← gaussianReal_map_sqrt_mul s, ← gaussianReal_map_sqrt_mul r,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  have hpre : Prod.map (fun x => √(s : ℝ) * x) (fun x => √(r : ℝ) * x) ⁻¹'
      {p : ℝ × ℝ | |p.1| ≤ k * |p.2|} =
        {p : ℝ × ℝ | |p.1| ≤ k * √(r : ℝ) / √(s : ℝ) * |p.2|} :=
    Set.ext fun p => by
      simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, abs_mul,
        abs_of_nonneg (sqrt_nonneg _), div_mul_eq_mul_div, le_div_iff₀ hs', mul_comm √(s : ℝ),
        mul_assoc]
  rw [hpre, gaussianReal_prod_setOf_abs_le_mul_abs (by positivity)]

/-! ### Sheppard's bound -/

/-- A threshold between two values lies within half their gap of their midpoint. -/
private theorem abs_add_sub_two_mul_le_of_mem_uIoc {t x y : ℝ} (h : t ∈ Ι x y) :
    |x + y - 2 * t| ≤ |y - x| := by
  rw [mem_uIoc] at h
  refine abs_le.2 ⟨?_, ?_⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (y - x) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith

/-- **Anderson's inequality, conditioned.** If `X` is a centered Gaussian independent of `Y`,
shifting `X` by `c` does not increase the probability of `|X| ≤ |Y|`. -/
private theorem gaussianReal_prod_setOf_abs_sub_le_abs_le (s : ℝ≥0) (ν : Measure ℝ) [SFinite ν]
    (c : ℝ) :
    ((gaussianReal 0 s).prod ν) {p : ℝ × ℝ | |p.1 - c| ≤ |p.2|} ≤
      ((gaussianReal 0 s).prod ν) {p : ℝ × ℝ | |p.1| ≤ |p.2|} := by
  have e (a y : ℝ) :
      (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | |p.1 - a| ≤ |p.2|} = Icc (a - |y|) (a + |y|) :=
    Set.ext fun x => by
      simp only [mem_preimage, mem_ofPred_eq, mem_Icc, abs_le, le_sub_iff_add_le, neg_add_eq_sub,
        sub_le_iff_le_add']
  rw [Measure.prod_apply_symm (measurableSet_le (by fun_prop) (by fun_prop)),
    Measure.prod_apply_symm (measurableSet_le (by fun_prop) (by fun_prop))]
  exact lintegral_mono fun y => by
    rw [e c y]
    simpa only [← e 0 y, sub_zero] using gaussianReal_Icc_le 0 s c |y|

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sheppard's bound, `arctan` form.** If `u` and `v` have equal norms and nonzero sum, a
threshold lies between `⟪u, X⟫` and `⟪v, X⟫`, for a standard Gaussian vector `X`, with
probability at most `(2 / π) arctan (‖v - u‖ / ‖u + v‖)`. -/
theorem measureReal_stdGaussian_mem_uIoc_le_arctan {u v : E} (huv : ‖u‖ = ‖v‖)
    (hne : u + v ≠ 0) (t : ℝ) :
    (stdGaussian E).real {x | t ∈ Ι ⟪u, x⟫ ⟪v, x⟫} ≤ 2 / π * arctan (‖v - u‖ / ‖u + v‖) := by
  have hba : ⟪u + v, v - u⟫ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm u v, huv]
    ring
  set S : Set (ℝ × ℝ) := {p | |p.1 - 2 * t| ≤ |p.2|} with hS
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have hsub : {x | t ∈ Ι ⟪u, x⟫ ⟪v, x⟫} ⊆ (fun x => (⟪u + v, x⟫, ⟪v - u, x⟫)) ⁻¹' S := fun x hx =>
    by simpa only [mem_preimage, hS, mem_ofPred_eq, inner_add_left, inner_sub_left] using
      abs_add_sub_two_mul_le_of_mem_uIoc hx
  have hpair : Measurable fun x : E => (⟪u + v, x⟫, ⟪v - u, x⟫) := by fun_prop
  have hs0 : ‖u + v‖₊ ^ 2 ≠ 0 := pow_ne_zero 2 (nnNorm_ne_zero_iff.2 hne)
  have hsqrt : ∀ w : E, √((‖w‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖w‖ := fun w => by
    rw [NNReal.coe_pow, coe_nnNorm, sqrt_sq (norm_nonneg w)]
  calc (stdGaussian E).real {x | t ∈ Ι ⟪u, x⟫ ⟪v, x⟫}
      ≤ (stdGaussian E).real ((fun x => (⟪u + v, x⟫, ⟪v - u, x⟫)) ⁻¹' S) := measureReal_mono hsub
    _ = ((gaussianReal 0 (‖u + v‖₊ ^ 2)).prod (gaussianReal 0 (‖v - u‖₊ ^ 2))).real S := by
        rw [← map_measureReal_apply hpair hSm, stdGaussian_map_inner_prod hba]
    _ ≤ ((gaussianReal 0 (‖u + v‖₊ ^ 2)).prod (gaussianReal 0 (‖v - u‖₊ ^ 2))).real
          {p : ℝ × ℝ | |p.1| ≤ 1 * |p.2|} := by
        simpa only [measureReal_def, hS, one_mul] using ENNReal.toReal_mono (measure_ne_top _ _)
          (gaussianReal_prod_setOf_abs_sub_le_abs_le _ _ _)
    _ = 2 / π * arctan (‖v - u‖ / ‖u + v‖) := by
        rw [measureReal_def, gaussianReal_prod_setOf_abs_le_mul_abs_of_ne_zero hs0 zero_le_one,
          hsqrt, hsqrt, one_mul, ENNReal.toReal_ofReal]
        exact mul_nonneg (by positivity) (arctan_nonneg.2 (by positivity))

/-- **Sheppard's bound.** If `u` and `v` have equal norms, a threshold lies between `⟪u, X⟫` and
`⟪v, X⟫`, for a standard Gaussian vector `X`, with probability at most `angle u v / π`. -/
theorem measureReal_stdGaussian_mem_uIoc_le_angle {u v : E} (huv : ‖u‖ = ‖v‖) (t : ℝ) :
    (stdGaussian E).real {x | t ∈ Ι ⟪u, x⟫ ⟪v, x⟫} ≤ InnerProductGeometry.angle u v / π := by
  by_cases hne : u + v = 0
  · by_cases hu : u = 0
    · have hv : v = 0 := norm_eq_zero.1 (by rw [← huv, hu, norm_zero])
      simp only [hu, hv, inner_zero_left, uIoc_of_le le_rfl, Ioc_self, mem_empty_iff_false,
        ofPred_false, measureReal_empty]
      exact div_nonneg (InnerProductGeometry.angle_nonneg _ _) pi_pos.le
    · simp [eq_neg_of_add_eq_zero_right hne, InnerProductGeometry.angle_self_neg_of_ne_zero hu]
  · rw [angle_eq_two_mul_arctan huv hne]
    exact (measureReal_stdGaussian_mem_uIoc_le_arctan huv hne t).trans_eq (by ring)

/-- If `0` does not lie between `x` and `y ≠ 0`, it lies between `x` and `-y`. -/
private theorem zero_mem_uIoc_neg_of_notMem {x y : ℝ} (h : (0 : ℝ) ∉ Ι x y) (hy : y ≠ 0) :
    (0 : ℝ) ∈ Ι x (-y) := by
  simp only [mem_uIoc, not_or, not_and, not_le] at h ⊢
  rcases hy.lt_or_gt with hy | hy
  · exact Or.inl ⟨h.2 hy, by linarith⟩
  · exact Or.inr ⟨by linarith, not_lt.1 fun hx => (h.1 hx).not_gt hy⟩

/-- Positive rescaling does not change whether `0` lies between two values. -/
private theorem zero_mem_uIoc_mul_iff {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℝ) ∈ Ι (a * x) (b * y) ↔ (0 : ℝ) ∈ Ι x y := by
  simp only [mem_uIoc, ← smul_eq_mul, smul_neg_iff_of_pos_left ha, smul_neg_iff_of_pos_left hb,
    smul_nonneg_iff_pos_imp_nonneg, ha, hb, ha.le, hb.le, implies_true, and_true, forall_const]

/-- Sheppard's formula for vectors of equal norm. -/
private theorem measureReal_stdGaussian_zero_mem_uIoc_eq_angle_of_norm_eq {u v : E}
    (huv : ‖u‖ = ‖v‖) (hv : v ≠ 0) :
    (stdGaussian E).real {x | (0 : ℝ) ∈ Ι ⟪u, x⟫ ⟪v, x⟫} = InnerProductGeometry.angle u v / π := by
  refine le_antisymm (measureReal_stdGaussian_mem_uIoc_le_angle huv 0) ?_
  have hmeas := measurableSet_setOf_mem_uIoc (Ω := E) (f := fun x => ⟪u, x⟫)
    (g := fun x => ⟪v, x⟫) (by fun_prop) (by fun_prop) 0
  have hnull : (stdGaussian E).real {x | ⟪v, x⟫ ∈ ({0} : Set ℝ)} = 0 := by
    rw [measureReal_def, nonpos_iff_eq_zero.1 ((stdGaussian_inner_mem_le hv
      (measurableSet_singleton 0)).trans (by simp)), ENNReal.toReal_zero]
  have hcompl : {x : E | (0 : ℝ) ∈ Ι ⟪u, x⟫ ⟪v, x⟫}ᶜ ⊆
      {x | (0 : ℝ) ∈ Ι ⟪u, x⟫ ⟪-v, x⟫} ∪ {x | ⟪v, x⟫ ∈ ({0} : Set ℝ)} := fun x hx =>
    (eq_or_ne ⟪v, x⟫ 0).symm.imp
      (fun h0 => by simpa [inner_neg_left] using zero_mem_uIoc_neg_of_notMem hx h0) id
  have h := (measureReal_mono (μ := stdGaussian E) hcompl).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hmeas, hnull, add_zero] at h
  have hneg := measureReal_stdGaussian_mem_uIoc_le_angle (huv.trans (norm_neg v).symm) 0
  rw [InnerProductGeometry.angle_neg_right, sub_div, div_self pi_ne_zero] at hneg; linarith

/-- **Sheppard's formula** [Sheppard1899] [O'Donnell, Example 11.19][ODonnell2014]: for nonzero
`u` and `v` at angle `θ` and a standard Gaussian vector `X`, `⟪u, X⟫` and `⟪v, X⟫` differ in sign
(`0` lies between them) with probability exactly `θ / π`. Rescaling reduces to `‖u‖ = ‖v‖`; there
the upper bound is `measureReal_stdGaussian_mem_uIoc_le_angle`, and outside a null set the
complementary event is the crossing event for `u` and `-v`, at angle `π - θ`. -/
theorem measureReal_stdGaussian_zero_mem_uIoc_eq_angle {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGaussian E).real {x | (0 : ℝ) ∈ Ι ⟪u, x⟫ ⟪v, x⟫} = InnerProductGeometry.angle u v / π := by
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have hev : {x : E | (0 : ℝ) ∈ Ι ⟪u, x⟫ ⟪v, x⟫} =
      {x | (0 : ℝ) ∈ Ι ⟪‖v‖ • u, x⟫ ⟪‖u‖ • v, x⟫} := by
    ext x
    simp only [mem_ofPred_eq, real_inner_smul_left, zero_mem_uIoc_mul_iff hv' hu']
  rw [hev, ← InnerProductGeometry.angle_smul_left_of_pos u v hv',
    ← InnerProductGeometry.angle_smul_right_of_pos _ v hu']
  exact measureReal_stdGaussian_zero_mem_uIoc_eq_angle_of_norm_eq
    (by simp only [norm_smul, norm_norm, mul_comm]) (smul_ne_zero hu'.ne' hv)

/-- **Sheppard's formula, correlation form.** For unit vectors `u`, `v` with `⟪u, v⟫ = ρ`, the
correlated standard Gaussians `⟪u, X⟫` and `⟪v, X⟫` differ in sign with probability
`arccos ρ / π`. -/
theorem measureReal_stdGaussian_zero_mem_uIoc_eq_arccos {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    (stdGaussian E).real {x | (0 : ℝ) ∈ Ι ⟪u, x⟫ ⟪v, x⟫} = arccos ⟪u, v⟫ / π := by
  rw [measureReal_stdGaussian_zero_mem_uIoc_eq_angle (norm_ne_zero_iff.1 (by simp [hu]))
    (norm_ne_zero_iff.1 (by simp [hv])), InnerProductGeometry.angle, hu, hv, mul_one, div_one]

end ProbabilityTheory
