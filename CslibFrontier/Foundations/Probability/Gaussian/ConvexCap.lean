/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/Multivariate.lean`)

public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Polar
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Planar Gaussian projections of three vectors in a spherical cap

Let `x` and `y₀, y₁, y₂ : E` be vectors of norm at most `1` in a finite-dimensional real inner
product space `E`, with `y₀, y₁, y₂` lying in the spherical cap `κ ≤ ⟪yᵢ, x⟫` for any `κ : ℝ`
(when `0 < κ`, `κ ≤ 1` follows by Cauchy–Schwarz; when `κ ≤ 0`, `1 - κ ≥ 1`). Draw two independent
standard Gaussian vectors `(X₁, X₂)` from
`(stdGaussian E).prod (stdGaussian E)` and form the three planar projections
`zᵢ = (⟪yᵢ, X₁⟫, ⟪yᵢ, X₂⟫) ∈ ℝ²`. What is the probability that `(0, 0)` lies in the triangle
`conv(z₀, z₁, z₂)`?

1. **Orthonormal coordinates in `ℝ³`.** Taking an orthonormal basis of `S = span {y₀, y₁, y₂}`
   (which has dimension `k ≤ 3`) and zero-padding its coordinates into `ℝ³` represents `y₀, y₁, y₂`
   and the orthogonal projection of `x` as vectors in `ℝ³`. Under `stdGaussian`, the projections
   onto any finite orthonormal family are independent `N(0, 1)` variables
   (`ProbabilityTheory.stdGaussian_map_inner_pi`), matching the first `k` coordinates of `N(0, I₃)`.
2. **Cross-product cap inequality.** In the `(e₀, e₁, e₂)` coordinates, any convex combination
   `c = w₀ c₀ + w₁ c₁ + w₂ c₂` (`wᵢ ≥ 0`, `∑ wᵢ = 1`) has norm at most `1` and inner product at
   least `κ` with the normalized projection `v ∈ S²` of `x`. If `c · g₁ = c · g₂ = 0` for the two
   `N(0, I₃)` coordinate samples `g₁, g₂`, the vector triple product identity
   `c × (g₁ × g₂) = (c · g₂) g₁ - (c · g₁) g₂ = 0` forces `g₁ × g₂` to be parallel to `c`, so
   `κ ^ 2 * ‖g₁ × g₂‖ ^ 2 ≤ (v · (g₁ × g₂)) ^ 2`.
3. **Householder–Fubini evaluation (`1 - κ`).** A Householder reflection preserves `N(0, I₃)` and
   negates cross products up to reflection (`(H a) × (H b) = -H (a × b)`). Introducing an
   independent `X ~ N(0, I₃)` and swapping expectations via Fubini equates
   `Pr[κ ^ 2 ‖g₁ × g₂‖ ^ 2 ≤ (v · (g₁ × g₂)) ^ 2]` with the single-Gaussian double-cone
   probability `Pr[κ ^ 2 (X₀ ^ 2 + X₁ ^ 2 + X₂ ^ 2) ≤ X₀ ^ 2]`, which evaluates in cylindrical
   polar coordinates to `1 - κ`.

## Main results

* `ProbabilityTheory.stdGaussian_map_inner_pi`: projections of `stdGaussian E` onto a finite
  orthonormal family have law `Measure.pi (fun _ => gaussianReal 0 1)`.
* `ProbabilityTheory.measurableSet_convex_zero_three`: measurability of the event that `(0, 0)` is
  a convex combination of three continuous planar functions.
* `ProbabilityTheory.measureReal_stdGaussian_prod_convex_zero_le`: the planar origin-in-triangle
  probability is at most `1 - κ` under `(stdGaussian E).prod (stdGaussian E)`.
* `ProbabilityTheory.measureReal_pi_prod_convex_zero_le`: coordinatewise `Measure.pi`
  specialization.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open Cslib.ForMathlib.ProbabilityTheory
  (integrable_planarGaussianRadialWeight integral_Ioi_planarGaussianRadialWeight
    measureReal_prod_gaussianReal_polar planarGaussianRadialWeight)
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Finite orthonormal families under `stdGaussian` -/

/-- **Projections onto a finite orthonormal family.** Under `stdGaussian E`, the inner products
with a family of pairwise orthogonal unit vectors `u : ι → E` are independent standard Gaussian
random variables. -/
theorem stdGaussian_map_inner_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {u : ι → E} (hu_norm : ∀ i, ‖u i‖ = 1) (hu_orth : Pairwise fun i j => ⟪u i, u j⟫ = 0) :
    (stdGaussian E).map (fun x i => ⟪u i, x⟫) = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have hlaw : HasGaussianLaw (fun x => fun i : ι => innerSL ℝ (u i) x) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map_fun (ContinuousLinearMap.pi fun i => innerSL ℝ (u i))
  have hind : iIndepFun (fun i x => ⟪u i, x⟫) (stdGaussian E) := by
    refine hlaw.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    have h := covarianceBilin_apply_eq_cov (μ := stdGaussian E) IsGaussian.memLp_two_id (u i) (u j)
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] at h
    exact h.symm.trans (hu_orth hij)
  rw [hind.map_fun_eq_pi_map fun _ => by fun_prop]
  congr 1
  funext i
  exact stdGaussian_map_inner_unit (hu_norm i)

/-! ### Closedness and measurability of the planar origin-in-triangle event -/

private abbrev convexZeroSet {Z : Type*} (f₀ f₁ f₂ : Z → ℝ × ℝ) : Set Z :=
  {z : Z | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
    w₀ * (f₀ z).1 + w₁ * (f₁ z).1 + w₂ * (f₂ z).1 = 0 ∧
    w₀ * (f₀ z).2 + w₁ * (f₁ z).2 + w₂ * (f₂ z).2 = 0}

/-- On any topological space `Z`, the set of `z` for which `(0, 0)` is a convex combination of
three continuous planar points `(f₀ z, f₁ z, f₂ z)` is closed, hence measurable. -/
theorem measurableSet_convex_zero_three {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {f₀ f₁ f₂ : Z → ℝ × ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) :
    MeasurableSet {z : Z | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      w₀ * (f₀ z).1 + w₁ * (f₁ z).1 + w₂ * (f₂ z).1 = 0 ∧
      w₀ * (f₀ z).2 + w₁ * (f₁ z).2 + w₂ * (f₂ z).2 = 0} := by
  let K3 := Fin 3 → Icc (0 : ℝ) 1
  let closedRel : Set (Z × K3) :=
    {zw | (zw.2 0 : ℝ) + (zw.2 1 : ℝ) + (zw.2 2 : ℝ) = 1 ∧
      (zw.2 0 : ℝ) * (f₀ zw.1).1 + (zw.2 1 : ℝ) * (f₁ zw.1).1 + (zw.2 2 : ℝ) * (f₂ zw.1).1 = 0 ∧
      (zw.2 0 : ℝ) * (f₀ zw.1).2 + (zw.2 1 : ℝ) * (f₁ zw.1).2 + (zw.2 2 : ℝ) * (f₂ zw.1).2 = 0}
  have hclosedRel : IsClosed closedRel :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  have himg : convexZeroSet f₀ f₁ f₂ = Prod.fst '' closedRel := by
    ext z
    dsimp only [convexZeroSet, closedRel]
    simp only [mem_ofPred_eq, mem_image, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hx, hy⟩
      exact ⟨z, ![⟨w₀, hw₀, by linarith⟩, ⟨w₁, hw₁, by linarith⟩, ⟨w₂, hw₂, by linarith⟩],
        ⟨hsum, hx, hy⟩, rfl⟩
    · rintro ⟨_, w, ⟨hsum, hx, hy⟩, rfl⟩
      exact ⟨(w 0 : ℝ), (w 1 : ℝ), (w 2 : ℝ), (w 0).property.1, (w 1).property.1, (w 2).property.1,
          hsum, hx, hy⟩
  change MeasurableSet (convexZeroSet f₀ f₁ f₂)
  rw [himg]
  exact (isClosedMap_fst_of_compactSpace _ hclosedRel).measurableSet

/-! ### `ℝ³` cross products, Householder reflections, and Gaussian cones -/

section R3

private local instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

private noncomputable abbrev P3Measure : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 3 => gaussianReal 0 1

private def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def normSq3 (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private noncomputable def unitVec3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (√(normSq3 x))⁻¹ * x i

private theorem dot3_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  dsimp [dot3]; ring

private theorem normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  dsimp [normSq3]; positivity

private theorem normSq3_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < normSq3 x := by
  by_contra! hle
  apply hx
  dsimp [normSq3] at hle
  ext i
  fin_cases i <;>
    (dsimp; exact sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]))

private theorem normSq3_unitVec3 {x : Fin 3 → ℝ} (hx : 0 < normSq3 x) :
    normSq3 (unitVec3 x) = 1 := by
  have hsq : (√(normSq3 x)) ^ 2 = normSq3 x := sq_sqrt hx.le
  dsimp [unitVec3, normSq3] at hsq hx ⊢
  have hne : √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := (sqrt_pos.mpr hx).ne'
  field_simp [hne]
  linarith only [hsq]

@[local fun_prop]
private theorem continuous_normSq3_comp {X : Type*} [TopologicalSpace X] {f : X → Fin 3 → ℝ}
    (hf : Continuous f) : Continuous fun x => normSq3 (f x) := by
  unfold normSq3
  fun_prop

@[local fun_prop]
private theorem continuous_cross3_comp {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => cross3 (f x) (g x) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;>
    (dsimp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; fun_prop)

private theorem cross3_cross3 (a b c : Fin 3 → ℝ) (i : Fin 3) :
    cross3 a (cross3 b c) i = dot3 a c * b i - dot3 a b * c i := by
  fin_cases i <;> (dsimp [cross3, dot3]; ring)

/-- Vector triple product consequence: if `c · a = 0` and `c · b = 0`, then
`‖c‖ ^ 2 * (v · (a × b)) ^ 2 = (c · v) ^ 2 * ‖a × b‖ ^ 2`. -/
private theorem mul_sq_dot3_cross3_eq {c v a b : Fin 3 → ℝ} (hca : dot3 c a = 0)
    (hcb : dot3 c b = 0) :
    normSq3 c * (dot3 v (cross3 a b)) ^ 2 = (dot3 c v) ^ 2 * normSq3 (cross3 a b) := by
  have hc0 (i : Fin 3) : cross3 c (cross3 a b) i = 0 := by
    rw [cross3_cross3, hcb, hca]; ring
  have hv (i : Fin 3) : dot3 v (cross3 a b) * c i = dot3 c v * cross3 a b i := by
    have h := cross3_cross3 v c (cross3 a b) i
    rw [show cross3 c (cross3 a b) = 0 from funext hc0,
      show cross3 v 0 i = 0 by fin_cases i <;> simp [cross3]] at h
    dsimp [dot3] at h ⊢; linarith
  calc normSq3 c * (dot3 v (cross3 a b)) ^ 2
      = ∑ i : Fin 3, (dot3 v (cross3 a b) * c i) ^ 2 := by
        rw [Fin.sum_univ_three]; dsimp [normSq3]; ring
    _ = ∑ i : Fin 3, (dot3 c v * cross3 a b i) ^ 2 := by simp_rw [hv]
    _ = (dot3 c v) ^ 2 * normSq3 (cross3 a b) := by
        rw [Fin.sum_univ_three]; dsimp [normSq3]; ring

/-- Denominator-free Householder vector mapping a unit vector `u` to `(±1, 0, 0)`. -/
private noncomputable def householderVec (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if u 0 ≤ 0 then ![u 0 - 1, u 1, u 2] else ![u 0 + 1, u 1, u 2]

private theorem two_le_normSq3_householderVec {u : Fin 3 → ℝ} (hu : normSq3 u = 1) :
    2 ≤ normSq3 (householderVec u) := by
  dsimp [householderVec, normSq3] at hu ⊢
  split_ifs <;> (dsimp; linarith)

/-- Householder reflection across `householderVec u`. -/
private noncomputable def householder (u x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let w := householderVec u
  fun i => x i - 2 / normSq3 w * dot3 w x * w i

private theorem dot3_householder {u : Fin 3 → ℝ} (hu : normSq3 u = 1) (x y : Fin 3 → ℝ) :
    dot3 (householder u x) (householder u y) = dot3 x y := by
  have hw : normSq3 (householderVec u) ≠ 0 := by linarith [two_le_normSq3_householderVec hu]
  dsimp [householder, normSq3, dot3] at hw ⊢
  field_simp [hw]
  ring

private theorem normSq3_householder {u : Fin 3 → ℝ} (hu : normSq3 u = 1) (y : Fin 3 → ℝ) :
    normSq3 (householder u y) = normSq3 y := by
  simpa [normSq3, dot3, sq] using dot3_householder hu y y

private theorem householder_involutive {u : Fin 3 → ℝ} (hu : normSq3 u = 1) (x : Fin 3 → ℝ) :
    householder u (householder u x) = x := by
  have hw : normSq3 (householderVec u) ≠ 0 := by linarith [two_le_normSq3_householderVec hu]
  ext i
  fin_cases i <;>
    (dsimp [householder, normSq3, dot3] at hw ⊢; field_simp [hw]; ring)

private theorem householder_eq_zero_iff {u : Fin 3 → ℝ} (hu : normSq3 u = 1) (y : Fin 3 → ℝ) :
    householder u y = 0 ↔ y = 0 := by
  have hz : householder u 0 = 0 := by ext i; fin_cases i <;> simp [householder, dot3]
  refine ⟨fun h => ?_, fun h => h ▸ hz⟩
  rw [← householder_involutive hu y, h, hz]

private theorem sq_householder_zero_eq_sq_dot3 {u : Fin 3 → ℝ} (hu : normSq3 u = 1)
    (y : Fin 3 → ℝ) : (householder u y 0) ^ 2 = (dot3 u y) ^ 2 := by
  dsimp [householder, householderVec]
  split_ifs with h0
  · have hN : normSq3 ![u 0 - 1, u 1, u 2] = 2 * (1 - u 0) := by
      dsimp [normSq3] at hu ⊢; linarith
    have h1 : 1 - u 0 ≠ 0 := by linarith
    rw [hN]; dsimp [dot3]; field_simp [h1]; ring
  · have hN : normSq3 ![u 0 + 1, u 1, u 2] = 2 * (1 + u 0) := by
      dsimp [normSq3] at hu ⊢; linarith
    have h1 : 1 + u 0 ≠ 0 := by linarith
    rw [hN]; dsimp [dot3]; field_simp [h1]; ring

private theorem cross3_householder {u : Fin 3 → ℝ} (hu : normSq3 u = 1) (a b : Fin 3 → ℝ) :
    cross3 (householder u a) (householder u b) = -householder u (cross3 a b) := by
  have hw : normSq3 (householderVec u) ≠ 0 := by linarith [two_le_normSq3_householderVec hu]
  ext i
  fin_cases i <;>
    (dsimp [cross3, householder, normSq3, dot3, Pi.neg_apply] at hw ⊢; field_simp [hw]; ring)

private theorem cone_iff_householder_unitVec3 {x : Fin 3 → ℝ} (hx : x ≠ 0) (y : Fin 3 → ℝ)
    (κ : ℝ) :
    κ ^ 2 * normSq3 x * normSq3 y ≤ (dot3 x y) ^ 2 ↔
      κ ^ 2 * normSq3 (householder (unitVec3 x) y) ≤ (householder (unitVec3 x) y 0) ^ 2 := by
  have hnx : 0 < normSq3 x := normSq3_pos_of_ne_zero hx
  have hux : normSq3 (unitVec3 x) = 1 := normSq3_unitVec3 hnx
  rw [normSq3_householder hux, sq_householder_zero_eq_sq_dot3 hux]
  have hdot : (dot3 (unitVec3 x) y) ^ 2 = (normSq3 x)⁻¹ * (dot3 x y) ^ 2 := by
    calc (dot3 (unitVec3 x) y) ^ 2
        = ((√(normSq3 x))⁻¹) ^ 2 * (dot3 x y) ^ 2 := by dsimp [unitVec3, dot3]; ring
      _ = (normSq3 x)⁻¹ * (dot3 x y) ^ 2 := by rw [inv_pow, sq_sqrt hnx.le]
  rw [hdot, inv_mul_eq_div, le_div_iff₀ hnx]
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

private theorem measurePreserving_householder {u : Fin 3 → ℝ} (hu : normSq3 u = 1) :
    MeasurePreserving (householder u) P3Measure P3Measure := by
  let e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
  let r (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (householder u (e i))
  have hinner_lp (a b : Fin 3 → ℝ) : ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫ = dot3 a b := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, dot3]
    ring
  have hr_norm (i : Fin 3) : ‖r i‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hinner_lp, dot3_householder hu]
    fin_cases i <;> simp [dot3, e]
  have hr_orth : Pairwise fun i j => ⟪r i, r j⟫ = 0 := fun i j hij => by
    dsimp only
    rw [hinner_lp, dot3_householder hu]
    fin_cases i <;> fin_cases j <;> simp_all [dot3, e]
  have hcomp : householder u = (fun y i => ⟪r i, y⟫) ∘ WithLp.toLp 2 := by
    funext x i
    have he1 : dot3 (e i) (householder u x) = householder u x i := by
      fin_cases i <;> simp [dot3, e]
    simpa [hinner_lp, householder_involutive hu, he1] using
      (dot3_householder hu (e i) (householder u x)).symm
  refine ⟨by unfold householder householderVec normSq3 dot3; fun_prop, ?_⟩
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_toLp_pi_gaussianReal (Fin 3)).map_eq]
  exact stdGaussian_map_inner_pi hr_norm hr_orth

private theorem p3Measure_prod_cross3_eq_zero :
    (P3Measure.prod P3Measure) {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) | cross3 ab.1 ab.2 = 0} = 0 := by
  refine measure_mono_null (t := {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
      ab.1 0 * ab.2 1 - ab.1 1 * ab.2 0 = 0})
    (fun ab hab => by simpa [cross3] using congrFun hab 2) ?_
  rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Measure.ae_eval_ne _ (0 : Fin 3) 0] with a ha0
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-a 1, a 0, 0]
  have hw : w ≠ 0 := fun hzero => ha0 (by simpa [w] using congrArg (fun v => v.ofLp 1) hzero)
  have hSw : MeasurableSet {y : EuclideanSpace ℝ (Fin 3) | ⟪w, y⟫ ∈ ({0} : Set ℝ)} :=
    (measurableSet_singleton 0).preimage (by fun_prop)
  have hset : {b : Fin 3 → ℝ | a 0 * b 1 - a 1 * b 0 = 0} =
      WithLp.toLp 2 ⁻¹' {y : EuclideanSpace ℝ (Fin 3) | ⟪w, y⟫ ∈ ({0} : Set ℝ)} := by
    ext b
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct, Fin.sum_univ_three, w]
    dsimp
    constructor <;> intro h <;> linarith
  change P3Measure {b | a 0 * b 1 - a 1 * b 0 = 0} = 0
  rw [hset, ← Measure.map_apply (by fun_prop) hSw,
    (measurePreserving_toLp_pi_gaussianReal (Fin 3)).map_eq]
  exact le_antisymm ((stdGaussian_inner_mem_le hw (measurableSet_singleton 0)).trans (by simp))
    bot_le

/-- Planar standard Gaussian probability of the closed disk `{z | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2}`
(`0 < a`). -/
private theorem measureReal_prod_gaussianReal_disk {a : ℝ} (ha : 0 < a) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2} = 1 - exp (-(a ^ 2) / 2) := by
  rw [measureReal_prod_gaussianReal_polar (measurableSet_le (by fun_prop) measurable_const)]
  have hD_iff (r φ : ℝ) (hr : 0 < r) :
      (r * cos φ, r * sin φ) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2} ↔ r ≤ a := by
    change (r * cos φ) ^ 2 + (r * sin φ) ^ 2 ≤ a ^ 2 ↔ r ≤ a
    rw [mul_pow, mul_pow, ← mul_add, add_comm (cos φ ^ 2), sin_sq_add_cos_sq, mul_one]
    exact sq_le_sq₀ hr.le ha.le
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic a).indicator
        (fun r => planarGaussianRadialWeight r * (2 * π)) r :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr => by
        simp only [indicator_apply, hD_iff r _ hr, mem_Iic]
        by_cases h : r ≤ a
        · simp only [h, ite_true, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
            Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos] : 0 ≤ π - -π)]
          ring
        · simp [h]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_Ioi_sub_Ioi
          integrable_planarGaussianRadialWeight.integrableOn ha.le,
        integral_Ioi_planarGaussianRadialWeight, integral_Ioi_planarGaussianRadialWeight]
      simp only [zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
      field_simp

/-- Single 3D standard Gaussian double-cone probability:
`P3Measure.real {x | x ≠ 0 ∧ κ ^ 2 * normSq3 x ≤ (x 0) ^ 2} = 1 - κ` for `0 < κ ≤ 1`. -/
private theorem p3Measure_cone_eq {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    P3Measure.real {x : Fin 3 → ℝ | x ≠ 0 ∧ κ ^ 2 * normSq3 x ≤ (x 0) ^ 2} = 1 - κ := by
  let split3 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ) := fun x => (x 0, (x 1, x 2))
  have hmp : MeasurePreserving split3 P3Measure
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    have h := ((MeasurePreserving.id (gaussianReal 0 1)).prod
      (measurePreserving_finTwoArrow (gaussianReal 0 1))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) 0)
    exact ⟨by fun_prop, by simpa [split3, Function.comp_def, Fin.tail] using h.map_eq⟩
  rcases eq_or_lt_of_le hκ1 with rfl | hκ_lt
  · have hsub : {x : Fin 3 → ℝ | x ≠ 0 ∧ (1 : ℝ) ^ 2 * normSq3 x ≤ (x 0) ^ 2} ⊆
        {x | x 1 = 0} := fun x ⟨_, hx⟩ => by
      dsimp [normSq3] at hx
      exact sq_eq_zero_iff.mp (by nlinarith)
    rw [Measure.real, measure_mono_null hsub (Measure.pi_hyperplane _ 1 0)]
    simp
  · set c : ℝ := √(1 - κ ^ 2) / κ
    have h1_sub_pos : 0 < 1 - κ ^ 2 := by nlinarith
    have hc_pos : 0 < c := by positivity
    have hc_sq : c ^ 2 = (1 - κ ^ 2) / κ ^ 2 := by
      simp only [c, div_pow, sq_sqrt h1_sub_pos.le]
    let ConeP : Set (ℝ × (ℝ × ℝ)) :=
      {p | p.1 ≠ 0} ∩ {p | (Prod.snd p).1 ^ 2 + (Prod.snd p).2 ^ 2 ≤ (c * |p.1|) ^ 2}
    have hConePm : MeasurableSet ConeP :=
      ((measurableSet_singleton 0).compl.preimage measurable_fst).inter
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    have hpre : {x : Fin 3 → ℝ | x ≠ 0 ∧ κ ^ 2 * normSq3 x ≤ (x 0) ^ 2} = split3 ⁻¹' ConeP := by
      ext x
      have hκ2_pos : 0 < κ ^ 2 := by positivity
      simp only [mem_ofPred_eq, mem_preimage, ConeP, mem_inter_iff, split3,
        mul_pow, sq_abs, hc_sq, div_mul_eq_mul_div, le_div_iff₀ hκ2_pos]
      refine ⟨fun ⟨hx, hle⟩ => ?_, fun ⟨hx0, hle⟩ => ⟨fun h => hx0 (by simp [h]), ?_⟩⟩
      · have hpos := mul_pos hκ2_pos (normSq3_pos_of_ne_zero hx)
        dsimp only [normSq3] at hle hpos
        exact ⟨fun h0 => by nlinarith, by linarith⟩
      · dsimp only [normSq3]
        linarith
    rw [hpre, hmp.measureReal_preimage hConePm.nullMeasurableSet, measureReal_def,
      Measure.prod_apply hConePm]
    have hslice : ∀ᵐ x₀ ∂gaussianReal 0 1,
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) (Prod.mk x₀ ⁻¹' ConeP) =
          ENNReal.ofReal (1 - exp (-((c * |x₀|) ^ 2) / 2)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x₀ hx₀
      change x₀ ≠ 0 at hx₀
      rw [show Prod.mk x₀ ⁻¹' ConeP = {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (c * |x₀|) ^ 2} by
          ext z
          simp [ConeP, hx₀],
        ← ofReal_measureReal, measureReal_prod_gaussianReal_disk (mul_pos hc_pos (abs_pos.mpr hx₀))]
    have hexp_le (x₀ : ℝ) : exp (-((c * |x₀|) ^ 2) / 2) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith [sq_nonneg (c * |x₀|)])
    have hexp_int : Integrable (fun x₀ => exp (-((c * |x₀|) ^ 2) / 2)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x₀ => by
        simpa [abs_of_pos (exp_pos _)] using hexp_le x₀)
    rw [lintegral_congr_ae hslice, ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x₀ => sub_nonneg.mpr (hexp_le x₀)) (by fun_prop),
      integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul]
    congr 1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hpdf_eq (x₀ : ℝ) :
        gaussianPDFReal 0 1 x₀ • exp (-((c * |x₀|) ^ 2) / 2) =
          (√(2 * π))⁻¹ * exp (-(2 * κ ^ 2)⁻¹ * x₀ ^ 2) := by
      simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
        mul_pow, sq_abs, mul_assoc, ← exp_add]
      congr 2
      rw [hc_sq]
      field_simp [hκ0.ne']
      ring
    simp_rw [hpdf_eq]
    rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
      show π * (2 * κ ^ 2) = 2 * π * κ ^ 2 by ring,
      sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_sq hκ0.le,
      inv_mul_cancel_left₀ (by positivity)]

/-- **Cross-product cap probability in `ℝ³` via Householder–Fubini.** -/
private theorem p3Measure_prod_cross3_cone_eq {v : Fin 3 → ℝ} (hv : normSq3 v = 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (P3Measure.prod P3Measure).real
      {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 v (cross3 ab.1 ab.2)) ^ 2} = 1 - κ := by
  set M2 := P3Measure.prod P3Measure
  let A0 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {ab | cross3 ab.1 ab.2 ≠ 0} ∩
      {ab | κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (cross3 ab.1 ab.2 0) ^ 2}
  have hA0_m : MeasurableSet A0 :=
    (isClosed_singleton.preimage (by fun_prop)).measurableSet.compl.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hcone_eq {u : Fin 3 → ℝ} (hu : normSq3 u = 1) :
      M2 {ab | cross3 ab.1 ab.2 ≠ 0 ∧
          κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 u (cross3 ab.1 ab.2)) ^ 2} = M2 A0 := by
    have hpre : Prod.map (householder u) (householder u) ⁻¹' A0 =
        {ab | cross3 ab.1 ab.2 ≠ 0 ∧
          κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 u (cross3 ab.1 ab.2)) ^ 2} := by
      ext ⟨a, b⟩
      have hnorm_neg (y : Fin 3 → ℝ) : normSq3 (-y) = normSq3 y := by
        dsimp [normSq3, Pi.neg_apply]
        ring
      simp only [mem_preimage, A0, mem_inter_iff, Prod.map_apply, mem_ofPred_eq,
        cross3_householder hu, hnorm_neg, Pi.neg_apply, neg_sq, ne_eq, neg_eq_zero,
        householder_eq_zero_iff hu, normSq3_householder hu, sq_householder_zero_eq_sq_dot3 hu]
    rw [← hpre, ((measurePreserving_householder hu).prod
      (measurePreserving_householder hu)).measure_preimage hA0_m.nullMeasurableSet]
  have hfull_eq_A0 : M2 {ab | κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤
      (dot3 v (cross3 ab.1 ab.2)) ^ 2} = M2 A0 := by
    rw [← hcone_eq hv, ← measure_sdiff_null p3Measure_prod_cross3_eq_zero]
    congr 1
    ext ab
    simp only [mem_ofPred_eq, mem_sdiff, ne_eq]
    tauto
  let Joint : Set (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ)) :=
    {p | cross3 p.1.1 p.1.2 ≠ 0} ∩ ({p | p.2 ≠ 0} ∩
      {p | κ ^ 2 * normSq3 p.2 * normSq3 (cross3 p.1.1 p.1.2) ≤
        (dot3 p.2 (cross3 p.1.1 p.1.2)) ^ 2})
  have hJoint_m : MeasurableSet Joint :=
    (isClosed_singleton.preimage (by fun_prop)).measurableSet.compl.inter <|
      (isClosed_singleton.preimage continuous_snd).measurableSet.compl.inter
        (isClosed_le (by fun_prop) (by
          unfold dot3
          fun_prop)).measurableSet
  -- Slice 1: integrate over `(a, b)` first for fixed `x ≠ 0`.
  have hslice_x : ∀ᵐ x ∂P3Measure, M2 ((fun ab => (ab, x)) ⁻¹' Joint) = M2 A0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Fin 3 → ℝ))] with x hx0
    change x ≠ 0 at hx0
    have hux : normSq3 (unitVec3 x) = 1 := normSq3_unitVec3 (normSq3_pos_of_ne_zero hx0)
    rw [show (fun ab => (ab, x)) ⁻¹' Joint = {ab | cross3 ab.1 ab.2 ≠ 0 ∧
        κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 (unitVec3 x) (cross3 ab.1 ab.2)) ^ 2} by
      ext ⟨a, b⟩
      simp [Joint, cone_iff_householder_unitVec3 hx0, normSq3_householder hux,
        sq_householder_zero_eq_sq_dot3 hux, hx0],
      hcone_eq hux]
  -- Slice 2: integrate over `x` first for fixed `(a, b)` with `cross3 a b ≠ 0`.
  let ConeX : Set (Fin 3 → ℝ) := {x | x ≠ 0} ∩ {x | κ ^ 2 * normSq3 x ≤ (x 0) ^ 2}
  have hConeXm : MeasurableSet ConeX :=
    isClosed_singleton.measurableSet.compl.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hslice_ab : ∀ᵐ ab ∂M2, P3Measure (Prod.mk ab ⁻¹' Joint) = ENNReal.ofReal (1 - κ) := by
    filter_upwards [compl_mem_ae_iff.mpr p3Measure_prod_cross3_eq_zero] with ⟨a, b⟩ hc
    change cross3 a b ≠ 0 at hc
    set C := cross3 a b
    have huC : normSq3 (unitVec3 C) = 1 := normSq3_unitVec3 (normSq3_pos_of_ne_zero hc)
    rw [show Prod.mk (a, b) ⁻¹' Joint = householder (unitVec3 C) ⁻¹' ConeX by
        ext x
        simp only [mem_preimage, Joint, ConeX, mem_inter_iff, mem_ofPred_eq, ne_eq,
          householder_eq_zero_iff huC]
        rw [dot3_comm x C, mul_right_comm (κ ^ 2), cone_iff_householder_unitVec3 hc]
        simp [C, hc],
      (measurePreserving_householder huC).measure_preimage hConeXm.nullMeasurableSet,
      ← ofReal_measureReal, show ConeX = _ from Set.ofPred_and.symm, p3Measure_cone_eq hκ0 hκ1]
  have hA0_eq : M2 A0 = ENNReal.ofReal (1 - κ) := calc
    M2 A0 = ∫⁻ _x, M2 A0 ∂P3Measure := by simp
    _ = (M2.prod P3Measure) Joint := by
        rw [Measure.prod_apply_symm hJoint_m, lintegral_congr_ae hslice_x]
    _ = ENNReal.ofReal (1 - κ) := by
        rw [Measure.prod_apply hJoint_m, lintegral_congr_ae hslice_ab]
        simp
  rw [measureReal_def, hfull_eq_A0, hA0_eq, ENNReal.toReal_ofReal (sub_nonneg.mpr hκ1)]

/-- Pure `ℝ³` geometric reduction: if `c₀, c₁, c₂` lie in the unit ball and in the spherical cap
`κ ≤ cᵢ · vx` (`0 < κ`, `‖vx‖ ≤ 1`), then any pair `(a, b)` for which `(0, 0)` lies in
`conv((cᵢ · a, cᵢ · b))` has `a × b` inside the double cone around `unitVec3 vx`. -/
private theorem convexZeroSet_subset_cross3_cone {vx c₀ c₁ c₂ : Fin 3 → ℝ} {κ : ℝ}
    (hκ0 : 0 < κ) (hvx : normSq3 vx ≤ 1) (hvx_pos : 0 < normSq3 vx)
    (hdot₀ : κ ≤ dot3 c₀ vx) (hdot₁ : κ ≤ dot3 c₁ vx) (hdot₂ : κ ≤ dot3 c₂ vx)
    (hc₀ : normSq3 c₀ ≤ 1) (hc₁ : normSq3 c₁ ≤ 1) (hc₂ : normSq3 c₂ ≤ 1) :
    convexZeroSet (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (dot3 c₀ p.1, dot3 c₀ p.2))
      (fun p => (dot3 c₁ p.1, dot3 c₁ p.2)) (fun p => (dot3 c₂ p.1, dot3 c₂ p.2)) ⊆
      {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 (unitVec3 vx) (cross3 ab.1 ab.2)) ^ 2} := by
  rintro ⟨a, b⟩ ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, ha, hb⟩
  let c : Fin 3 → ℝ := fun k => w₀ * c₀ k + w₁ * c₁ k + w₂ * c₂ k
  have hdot_c (u : Fin 3 → ℝ) :
      dot3 c u = w₀ * dot3 c₀ u + w₁ * dot3 c₁ u + w₂ * dot3 c₂ u := by
    dsimp [c, dot3]
    ring
  have hca : dot3 c a = 0 := (hdot_c a).trans ha
  have hcb : dot3 c b = 0 := (hdot_c b).trans hb
  have hinv_ge_one : 1 ≤ (√(normSq3 vx))⁻¹ :=
    one_le_inv_iff₀.mpr ⟨sqrt_pos.mpr hvx_pos, sqrt_one ▸ sqrt_le_sqrt hvx⟩
  have hcvx : κ ≤ dot3 c vx := by
    rw [hdot_c]
    nlinarith
  have hc_v : κ ≤ dot3 c (unitVec3 vx) := by
    have : dot3 c (unitVec3 vx) = (√(normSq3 vx))⁻¹ * dot3 c vx := by
      dsimp [unitVec3, dot3]
      ring
    nlinarith
  have hc_norm : normSq3 c ≤ 1 := by
    have hdiff : (w₀ + w₁ + w₂) * (w₀ * normSq3 c₀ + w₁ * normSq3 c₁ + w₂ * normSq3 c₂) -
        normSq3 c = w₀ * w₁ * normSq3 (fun k => c₀ k - c₁ k) +
          w₁ * w₂ * normSq3 (fun k => c₁ k - c₂ k) +
          w₂ * w₀ * normSq3 (fun k => c₂ k - c₀ k) := by
      dsimp [c, normSq3]
      ring
    have hnn : 0 ≤ w₀ * w₁ * normSq3 (fun k => c₀ k - c₁ k) +
        w₁ * w₂ * normSq3 (fun k => c₁ k - c₂ k) +
        w₂ * w₀ * normSq3 (fun k => c₂ k - c₀ k) := by
      dsimp only [normSq3]
      positivity
    rw [hsum, one_mul] at hdiff
    nlinarith
  have h1 : κ ^ 2 * normSq3 (cross3 a b) ≤ (dot3 c (unitVec3 vx)) ^ 2 * normSq3 (cross3 a b) := by
    have := normSq3_nonneg (cross3 a b)
    gcongr
  rw [← mul_sq_dot3_cross3_eq (v := unitVec3 vx) hca hcb] at h1
  exact h1.trans (mul_le_of_le_one_left (sq_nonneg _) hc_norm)

end R3

/-! ### Main planar Gaussian convex-hull theorem -/

private theorem measurePreserving_castLE_p3Measure {k : ℕ} (hk : k ≤ 3) :
    MeasurePreserving (fun (g : Fin 3 → ℝ) (i : Fin k) => g (Fin.castLE hk i))
      P3Measure (Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
  let u (i : Fin k) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.castLE hk i) 1
  have hmp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 3) => fun i => ⟪u i, v⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin 3))) (Measure.pi fun _ : Fin k => gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_pi (fun i => by simp [u])
      (fun i j hij => by
        simp [u, EuclideanSpace.inner_single_left, (Fin.castLE_injective hk).ne hij.symm])⟩
  convert hmp.comp (measurePreserving_toLp_pi_gaussianReal (Fin 3)) using 1
  funext g i
  simp [u, EuclideanSpace.inner_single_left]

/-- **Planar Gaussian projections of three vectors in a spherical cap.** Let `x` and
`y₀, y₁, y₂ : E` have norm at most `1`, with inner product at least `κ` (`κ ≤ ⟪yᵢ, x⟫`) with `x`.
Under two independent draws `(X₁, X₂) ~ (stdGaussian E).prod (stdGaussian E)`, `(0, 0)` lies in
the triangle `conv((⟪y₀, X₁⟫, ⟪y₀, X₂⟫), (⟪y₁, X₁⟫, ⟪y₁, X₂⟫), (⟪y₂, X₁⟫, ⟪y₂, X₂⟫))` with
probability at most `1 - κ` (trivially `≤ 1 ≤ 1 - κ` when `κ ≤ 0`, while `κ ≤ 1` follows by
Cauchy–Schwarz). -/
theorem measureReal_stdGaussian_prod_convex_zero_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {x y₀ y₁ y₂ : E} (hx : ‖x‖ ≤ 1)
    {κ : ℝ}
    (hy₀ : κ ≤ ⟪y₀, x⟫) (hy₁ : κ ≤ ⟪y₁, x⟫) (hy₂ : κ ≤ ⟪y₂, x⟫)
    (hnorm₀ : ‖y₀‖ ≤ 1) (hnorm₁ : ‖y₁‖ ≤ 1) (hnorm₂ : ‖y₂‖ ≤ 1) :
    ((stdGaussian E).prod (stdGaussian E)).real
      {p : E × E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ * ⟪y₀, p.1⟫ + w₁ * ⟪y₁, p.1⟫ + w₂ * ⟪y₂, p.1⟫ = 0 ∧
        w₀ * ⟪y₀, p.2⟫ + w₁ * ⟪y₁, p.2⟫ + w₂ * ⟪y₂, p.2⟫ = 0} ≤ 1 - κ := by
  classical
  by_cases hκ0 : 0 < κ
  · have hκ1 : κ ≤ 1 :=
      hy₀.trans ((real_inner_le_norm y₀ x).trans
        ((mul_le_of_le_one_left (norm_nonneg x) hnorm₀).trans hx))
    let S : Submodule ℝ E := Submodule.span ℝ ({y₀, y₁, y₂} : Set E)
    let k := Module.finrank ℝ S
    have hk : k ≤ 3 := (finrank_span_le_card ({y₀, y₁, y₂} : Set E)).trans <| by
      finset_card [Set.toFinset_insert, Set.toFinset_singleton]
    let bS := stdOrthonormalBasis ℝ S
    let pad (w : E) : Fin 3 → ℝ := fun j => if h : j.val < k then ⟪(bS ⟨j.val, h⟩ : E), w⟫ else 0
    let coordS (z : E) : Fin k → ℝ := fun i => ⟪(bS i : E), z⟫
    let projK (g : Fin 3 → ℝ) : Fin k → ℝ := fun i => g (Fin.castLE hk i)
    have hdot_pad (w : E) (g : Fin 3 → ℝ) :
        dot3 (pad w) g = ∑ i : Fin k, ⟪(bS i : E), w⟫ * projK g i := by
      rw [show dot3 (pad w) g = ∑ j : Fin 3, pad w j * g j from
            (Fin.sum_univ_three fun j => pad w j * g j).symm,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk))),
        Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective hk h]
      · exact Finset.sum_congr rfl fun i _ => by simp [pad, projK, i.isLt]
      · intro j _ hj
        simp [pad, show ¬ j.val < k from fun h =>
          hj (Finset.mem_image.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, rfl⟩)]
    have hinner_S {y : E} (hy : y ∈ S) (z : E) :
        ⟪y, z⟫ = ∑ i : Fin k, ⟪(bS i : E), y⟫ * coordS z i := by
      conv_lhs => rw [(by simpa using (congrArg Subtype.val (bS.sum_repr' ⟨y, hy⟩)).symm :
        y = ∑ i : Fin k, ⟪(bS i : E), y⟫ • (bS i : E))]
      simp [coordS, sum_inner, real_inner_smul_left]
    have hdot_S {y : E} (hy : y ∈ S) (z : E) : dot3 (pad y) (pad z) = ⟪y, z⟫ := by
      rw [hdot_pad, hinner_S hy]
      exact Finset.sum_congr rfl fun i _ => by simp [projK, pad, coordS, i.isLt]
    have hnormSq_pad (w : E) (hw : ‖w‖ ≤ 1) : normSq3 (pad w) ≤ 1 := by
      have hbessel := (S.subtypeₗᵢ.orthonormal_comp_iff.mpr bS.orthonormal).sum_inner_products_le
        w (s := Finset.univ)
      have hsq : normSq3 (pad w) = ∑ i : Fin k, ⟪(bS i : E), w⟫ ^ 2 := by
        rw [show normSq3 (pad w) = dot3 (pad w) (pad w) by simp [normSq3, dot3, sq], hdot_pad]
        exact Finset.sum_congr rfl fun i _ => by simp [projK, pad, i.isLt, sq]
      simp only [Real.norm_eq_abs, sq_abs, Function.comp_apply, Submodule.coe_subtypeₗᵢ] at hbessel
      exact hsq.trans_le (hbessel.trans (pow_le_one₀ (norm_nonneg w) hw))
    have hmem₀ : y₀ ∈ S := Submodule.subset_span (by simp)
    have hmem₁ : y₁ ∈ S := Submodule.subset_span (by simp)
    have hmem₂ : y₂ ∈ S := Submodule.subset_span (by simp)
    have hvx_pos : 0 < normSq3 (pad x) := normSq3_pos_of_ne_zero fun h0 => by
      have hle : κ ≤ dot3 (pad y₀) (pad x) := (hdot_S hmem₀ x).symm ▸ hy₀
      simp only [h0, dot3, Pi.zero_apply, mul_zero, add_zero] at hle
      linarith
    let fK (y : E) (ξ : (Fin k → ℝ) × (Fin k → ℝ)) : ℝ × ℝ :=
      (∑ i, ⟪(bS i : E), y⟫ * ξ.1 i, ∑ i, ⟪(bS i : E), y⟫ * ξ.2 i)
    let ConvK : Set ((Fin k → ℝ) × (Fin k → ℝ)) := convexZeroSet (fK y₀) (fK y₁) (fK y₂)
    have hConvKm : MeasurableSet ConvK :=
      measurableSet_convex_zero_three (f₀ := fK y₀) (f₁ := fK y₁) (f₂ := fK y₂)
        (by fun_prop) (by fun_prop) (by fun_prop)
    have hmpS : MeasurePreserving coordS (stdGaussian E)
        (Measure.pi fun _ : Fin k => gaussianReal 0 1) :=
      ⟨by fun_prop, stdGaussian_map_inner_pi (fun i => bS.orthonormal.1 i)
        (fun i j hij => bS.orthonormal.2 hij)⟩
    have hpreS : {p : E × E | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ * ⟪y₀, p.1⟫ + w₁ * ⟪y₁, p.1⟫ + w₂ * ⟪y₂, p.1⟫ = 0 ∧
        w₀ * ⟪y₀, p.2⟫ + w₁ * ⟪y₁, p.2⟫ + w₂ * ⟪y₂, p.2⟫ = 0} =
        Prod.map coordS coordS ⁻¹' ConvK := by
      ext ⟨p₁, p₂⟩
      simp only [mem_preimage, Prod.map_apply, ConvK, convexZeroSet, mem_ofPred_eq, fK,
        hinner_S hmem₀, hinner_S hmem₁, hinner_S hmem₂]
      rfl
    have hpreK : Prod.map projK projK ⁻¹' ConvK ⊆
        {ab | κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤
          (dot3 (unitVec3 (pad x)) (cross3 ab.1 ab.2)) ^ 2} := fun ⟨g₁, g₂⟩ h =>
      convexZeroSet_subset_cross3_cone hκ0 (hnormSq_pad x hx) hvx_pos
        ((hdot_S hmem₀ x).symm ▸ hy₀) ((hdot_S hmem₁ x).symm ▸ hy₁) ((hdot_S hmem₂ x).symm ▸ hy₂)
        (hnormSq_pad y₀ hnorm₀) (hnormSq_pad y₁ hnorm₁) (hnormSq_pad y₂ hnorm₂) (by
          simp only [mem_preimage, Prod.map_apply, ConvK, convexZeroSet, mem_ofPred_eq, fK] at h ⊢
          simp_rw [hdot_pad]
          exact h)
    rw [hpreS, (hmpS.prod hmpS).measureReal_preimage hConvKm.nullMeasurableSet,
      ← ((measurePreserving_castLE_p3Measure hk).prod
        (measurePreserving_castLE_p3Measure hk)).measureReal_preimage hConvKm.nullMeasurableSet]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpreK)).trans_eq
      (p3Measure_prod_cross3_cone_eq (normSq3_unitVec3 hvx_pos) hκ0 hκ1)
  · exact measureReal_le_one.trans (by linarith)

/-- Coordinatewise `Measure.pi` specialization of `measureReal_stdGaussian_prod_convex_zero_le`. -/
theorem measureReal_pi_prod_convex_zero_le {ι : Type*} [Fintype ι]
    {x y₀ y₁ y₂ : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ 1)
    {κ : ℝ}
    (hy₀ : κ ≤ ⟪y₀, x⟫) (hy₁ : κ ≤ ⟪y₁, x⟫) (hy₂ : κ ≤ ⟪y₂, x⟫)
    (hnorm₀ : ‖y₀‖ ≤ 1) (hnorm₁ : ‖y₁‖ ≤ 1) (hnorm₂ : ‖y₂‖ ≤ 1) :
    ((Measure.pi fun _ : ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : ι => gaussianReal 0 1)).real
      {ω : (ι → ℝ) × (ι → ℝ) | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ * ⟪y₀, WithLp.toLp 2 ω.1⟫ + w₁ * ⟪y₁, WithLp.toLp 2 ω.1⟫ +
          w₂ * ⟪y₂, WithLp.toLp 2 ω.1⟫ = 0 ∧
        w₀ * ⟪y₀, WithLp.toLp 2 ω.2⟫ + w₁ * ⟪y₁, WithLp.toLp 2 ω.2⟫ +
          w₂ * ⟪y₂, WithLp.toLp 2 ω.2⟫ = 0} ≤ 1 - κ := by
  let fLp (y : EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ × ℝ :=
    (⟪y, p.1⟫, ⟪y, p.2⟫)
  have hSm : MeasurableSet (convexZeroSet (fLp y₀) (fLp y₁) (fLp y₂)) :=
    measurableSet_convex_zero_three (f₀ := fLp y₀) (f₁ := fLp y₁) (f₂ := fLp y₂)
      (by unfold fLp; fun_prop) (by unfold fLp; fun_prop) (by unfold fLp; fun_prop)
  have hmp := (measurePreserving_toLp_pi_gaussianReal ι).prod
    (measurePreserving_toLp_pi_gaussianReal ι)
  exact (hmp.measureReal_preimage hSm.nullMeasurableSet).trans_le
    (measureReal_stdGaussian_prod_convex_zero_le hx hy₀ hy₁ hy₂ hnorm₀ hnorm₁ hnorm₂)

end ProbabilityTheory
