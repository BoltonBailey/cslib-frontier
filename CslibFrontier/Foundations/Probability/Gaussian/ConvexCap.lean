/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/Multivariate.lean`)

public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Polar
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Planar Gaussian projections of three vectors in a spherical cap

Let `x` and `y₀, y₁, y₂ : E` be vectors of norm at most `1` in a finite-dimensional real inner
product space `E`, with `y₀, y₁, y₂` lying in the spherical cap `κ ≤ ⟪yᵢ, x⟫` for any `κ : ℝ`
(when `0 < κ`, `κ ≤ 1` follows by Cauchy–Schwarz; when `κ ≤ 0`, `1 - κ ≥ 1`). Draw two independent
standard Gaussian vectors `(X₁, X₂)` from
`(stdGaussian E).prod (stdGaussian E)` and form the three planar projections
`zᵢ = (⟪yᵢ, X₁⟫, ⟪yᵢ, X₂⟫) ∈ ℝ²`. What is the probability that `(0, 0)` lies in the triangle
`conv(z₀, z₁, z₂)`?

1. **Orthonormal coordinates in `ℝ³`.** Embedding `E` isometrically into an ambient space with
   three spare orthogonal directions and extending an orthonormal basis of `span {y₀, y₁, y₂}`
   from its orthogonal complement produces an orthonormal triple `(e₀, e₁, e₂)` whose span contains
   `y₀, y₁, y₂`. Under `stdGaussian`, the projections onto any finite orthonormal family are
   independent `N(0, 1)` variables (`ProbabilityTheory.stdGaussian_map_inner_pi`).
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
  congr with i
  have hn : ‖u i‖₊ = 1 := NNReal.eq (hu_norm i)
  rw [stdGaussian_map_inner, hn, one_pow]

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

private theorem continuous_normSq3 : Continuous normSq3 := by
  unfold normSq3; fun_prop

private theorem continuous_cross3 :
    Continuous fun ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) => cross3 ab.1 ab.2 := by
  unfold cross3
  refine continuous_pi fun i => ?_
  fin_cases i <;> (dsimp; fun_prop)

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
  have hsymm (i : Fin 3) (x : Fin 3 → ℝ) : householder u x i = ⟪r i, WithLp.toLp 2 x⟫ := by
    have he1 : dot3 (e i) (householder u x) = householder u x i := by
      fin_cases i <;> simp [dot3, e]
    rw [hinner_lp]
    have hdot' := dot3_householder hu (e i) (householder u x)
    rw [householder_involutive hu x, he1] at hdot'
    exact hdot'.symm
  have hr_norm (i : Fin 3) : ‖r i‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hinner_lp, dot3_householder hu (e i) (e i)]
    have he : dot3 (e i) (e i) = 1 := by fin_cases i <;> simp [dot3, e]
    simp [he]
  have hr_orth : Pairwise fun i j => ⟪r i, r j⟫ = 0 := by
    intro i j hij
    rw [hinner_lp, dot3_householder hu (e i) (e j)]
    fin_cases i <;> fin_cases j <;> simp_all [dot3, e]
  have hcomp : householder u = (fun y i => ⟪r i, y⟫) ∘ WithLp.toLp 2 := by
    funext x i; exact hsymm i x
  refine ⟨by unfold householder householderVec normSq3 dot3; fun_prop, ?_⟩
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_toLp_pi_gaussianReal (Fin 3)).map_eq]
  exact stdGaussian_map_inner_pi hr_norm hr_orth

private theorem p3Measure_prod_cross3_eq_zero :
    (P3Measure.prod P3Measure) {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) | cross3 ab.1 ab.2 = 0} = 0 := by
  have hsub : {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) | cross3 ab.1 ab.2 = 0} ⊆
      {ab | ab.1 0 * ab.2 1 - ab.1 1 * ab.2 0 = 0} := fun ab hab => by
    simpa [cross3] using congrFun hab 2
  refine measure_mono_null hsub ?_
  rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Measure.ae_eval_ne _ (0 : Fin 3) 0] with a ha0
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-a 1, a 0, 0]
  have hw : w ≠ 0 := fun hzero => ha0 (by simpa [w] using congrArg (fun v => v.ofLp 1) hzero)
  let Sw : Set (EuclideanSpace ℝ (Fin 3)) := {y | ⟪w, y⟫ ∈ ({0} : Set ℝ)}
  have hSw : MeasurableSet Sw := (measurableSet_singleton 0).preimage (by fun_prop)
  have hset : {b : Fin 3 → ℝ | a 0 * b 1 - a 1 * b 0 = 0} = WithLp.toLp 2 ⁻¹' Sw := by
    ext b
    simp only [mem_ofPred_eq, mem_preimage, Sw, mem_singleton_iff,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Fin.sum_univ_three, w]
    dsimp
    exact ⟨fun h => by linarith, fun h => by linarith⟩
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
  let D : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2}
  have hDm : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_prod_gaussianReal_polar hDm]
  have hD_iff (r φ : ℝ) (hr : 0 < r) :
      (r * cos φ, r * sin φ) ∈ D ↔ r ≤ a := by
    change (r * cos φ) ^ 2 + (r * sin φ) ^ 2 ≤ a ^ 2 ↔ r ≤ a
    rw [mul_pow, mul_pow, ← mul_add, add_comm (cos φ ^ 2), sin_sq_add_cos_sq, mul_one]
    exact sq_le_sq₀ hr.le ha.le
  have hangular (r : ℝ) (hr : 0 < r) :
      ∫ φ in Ioo (-π) π, D.indicator (fun _ => (1 : ℝ)) (r * cos φ, r * sin φ) =
        if r ≤ a then 2 * π else 0 := by
    simp only [indicator_apply, hD_iff r _ hr]
    by_cases h : r ≤ a
    · simp only [h, ite_true, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos] : 0 ≤ π - -π)]
      rw [sub_neg_eq_add, two_mul]
    · simp [h]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic a).indicator
        (fun r => planarGaussianRadialWeight r * (2 * π)) r :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr => by
        rw [hangular r hr]
        simp only [indicator_apply, mem_Iic, mul_ite, mul_zero]
    _ = _ := by
      have htail := intervalIntegral.integral_Ioi_sub_Ioi
        integrable_planarGaussianRadialWeight.integrableOn ha.le
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_mul_const, ← htail,
        integral_Ioi_planarGaussianRadialWeight, integral_Ioi_planarGaussianRadialWeight]
      simp only [zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
      rw [sub_mul, mul_right_comm (2 * π)⁻¹, inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0),
        one_mul]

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
    exact ⟨by unfold split3; fun_prop,
      by simpa [split3, Function.comp_def, Fin.tail] using h.map_eq⟩
  rcases eq_or_lt_of_le hκ1 with rfl | hκ_lt
  · have hsub : {x : Fin 3 → ℝ | x ≠ 0 ∧ (1 : ℝ) ^ 2 * normSq3 x ≤ (x 0) ^ 2} ⊆
        {x | x 1 = 0} := fun x ⟨_, hx⟩ => by
      dsimp [normSq3] at hx
      exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    rw [Measure.real, measure_mono_null hsub (Measure.pi_hyperplane _ 1 0)]; simp
  · set c : ℝ := √(1 - κ ^ 2) / κ
    have h1_sub_pos : 0 < 1 - κ ^ 2 := by nlinarith
    have hc_pos : 0 < c := div_pos (sqrt_pos.mpr h1_sub_pos) hκ0
    have hc_sq : c ^ 2 = (1 - κ ^ 2) / κ ^ 2 := by dsimp [c]; rw [div_pow, sq_sqrt h1_sub_pos.le]
    let ConeP : Set (ℝ × (ℝ × ℝ)) :=
      {p | p.1 ≠ 0 ∧ (Prod.snd p).1 ^ 2 + (Prod.snd p).2 ^ 2 ≤ (c * |p.1|) ^ 2}
    have hConePm : MeasurableSet ConeP :=
      ((measurableSet_singleton 0).compl.preimage measurable_fst).inter
        (measurableSet_le (f := fun p : ℝ × (ℝ × ℝ) => (Prod.snd p).1 ^ 2 + (Prod.snd p).2 ^ 2)
          (g := fun p : ℝ × (ℝ × ℝ) => (c * |p.1|) ^ 2) (by fun_prop) (by fun_prop))
    have hpre : {x : Fin 3 → ℝ | x ≠ 0 ∧ κ ^ 2 * normSq3 x ≤ (x 0) ^ 2} = split3 ⁻¹' ConeP := by
      ext x
      have hκ2_pos : 0 < κ ^ 2 := pow_pos hκ0 2
      have hx0_of : x ≠ 0 → κ ^ 2 * normSq3 x ≤ (x 0) ^ 2 → x 0 ≠ 0 := fun hx hle h0 => by
        linarith [mul_pos hκ2_pos (normSq3_pos_of_ne_zero hx), show (x 0) ^ 2 = 0 by simp [h0]]
      simp only [mem_ofPred_eq, mem_preimage, ConeP, split3]
      rw [mul_pow, sq_abs, hc_sq, div_mul_eq_mul_div, le_div_iff₀ hκ2_pos]
      exact ⟨fun ⟨hx, hle⟩ => ⟨hx0_of hx hle, by dsimp [normSq3] at hle; linarith only [hle]⟩,
        fun ⟨hx0, hle⟩ => ⟨fun h => hx0 (by simp [h]), by dsimp [normSq3]; linarith only [hle]⟩⟩
    rw [hpre, hmp.measureReal_preimage hConePm.nullMeasurableSet, measureReal_def,
      Measure.prod_apply hConePm]
    set μ2 := (gaussianReal 0 1).prod (gaussianReal 0 1)
    have hslice : ∀ᵐ x₀ ∂gaussianReal 0 1,
        μ2 (Prod.mk x₀ ⁻¹' ConeP) = ENNReal.ofReal (1 - exp (-((c * |x₀|) ^ 2) / 2)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x₀ hx₀
      change x₀ ≠ 0 at hx₀
      have hpre_x : Prod.mk x₀ ⁻¹' ConeP = {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (c * |x₀|) ^ 2} := by
        ext z; simp [ConeP, hx₀]
      rw [hpre_x, ← ofReal_measureReal,
        measureReal_prod_gaussianReal_disk (mul_pos hc_pos (abs_pos.mpr hx₀))]
    have hexp_le (x₀ : ℝ) : exp (-((c * |x₀|) ^ 2) / 2) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith [sq_nonneg (c * |x₀|)])
    have hexp_int : Integrable (fun x₀ => exp (-((c * |x₀|) ^ 2) / 2)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x₀ => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hexp_le x₀)
    rw [lintegral_congr_ae hslice, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x₀ => sub_nonneg.mpr (hexp_le x₀)) (by fun_prop),
      integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul]
    congr 1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hpdf_eq (x₀ : ℝ) :
        gaussianPDFReal 0 1 x₀ • exp (-((c * |x₀|) ^ 2) / 2) =
          (√(2 * π))⁻¹ * exp (-(2 * κ ^ 2)⁻¹ * x₀ ^ 2) := by
      rw [smul_eq_mul, gaussianPDFReal_def, mul_pow, sq_abs]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [mul_assoc, ← exp_add]
      congr 2
      rw [hc_sq]; field_simp [hκ0.ne']; ring
    simp_rw [hpdf_eq]
    rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
      show π * (2 * κ ^ 2) = 2 * π * κ ^ 2 by ring,
      sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_sq hκ0.le,
      inv_mul_cancel_left₀ (sqrt_pos.mpr (by positivity)).ne']

/-- **Cross-product cap probability in `ℝ³` via Householder–Fubini.** -/
private theorem p3Measure_prod_cross3_cone_eq {v : Fin 3 → ℝ} (hv : normSq3 v = 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (P3Measure.prod P3Measure).real
      {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 v (cross3 ab.1 ab.2)) ^ 2} = 1 - κ := by
  set M2 := P3Measure.prod P3Measure
  let A0 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {ab | cross3 ab.1 ab.2 ≠ 0 ∧
      κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (cross3 ab.1 ab.2 0) ^ 2}
  have hA0_m : MeasurableSet A0 :=
    (isClosed_singleton.preimage continuous_cross3).measurableSet.compl.inter
      (isClosed_le (continuous_const.mul (continuous_normSq3.comp continuous_cross3))
        (((continuous_apply 0).comp continuous_cross3).pow 2)).measurableSet
  have hpre_hh {u : Fin 3 → ℝ} (hu : normSq3 u = 1) :
      Prod.map (householder u) (householder u) ⁻¹' A0 =
        {ab | cross3 ab.1 ab.2 ≠ 0 ∧
          κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 u (cross3 ab.1 ab.2)) ^ 2} := by
    ext ⟨a, b⟩
    have hnorm_neg (y : Fin 3 → ℝ) : normSq3 (-y) = normSq3 y := by
      dsimp [normSq3, Pi.neg_apply]; ring
    simp only [mem_preimage, A0, Prod.map_apply, mem_ofPred_eq, cross3_householder hu, hnorm_neg,
      Pi.neg_apply, neg_sq, ne_eq, neg_eq_zero, householder_eq_zero_iff hu, normSq3_householder hu,
      sq_householder_zero_eq_sq_dot3 hu]
  have hcone_eq {u : Fin 3 → ℝ} (hu : normSq3 u = 1) :
      M2 {ab | cross3 ab.1 ab.2 ≠ 0 ∧
          κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 u (cross3 ab.1 ab.2)) ^ 2} = M2 A0 := by
    rw [← hpre_hh hu, ((measurePreserving_householder hu).prod
      (measurePreserving_householder hu)).measure_preimage hA0_m.nullMeasurableSet]
  have hfull_eq_A0 : M2 {ab | κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤
      (dot3 v (cross3 ab.1 ab.2)) ^ 2} = M2 A0 := by
    rw [← hcone_eq hv]
    have hdiff : {ab : (Fin 3 → ℝ) × (Fin 3 → ℝ) | cross3 ab.1 ab.2 ≠ 0 ∧
        κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 v (cross3 ab.1 ab.2)) ^ 2} =
        {ab | κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 v (cross3 ab.1 ab.2)) ^ 2} \
          {ab | cross3 ab.1 ab.2 = 0} := by ext ab; simp; tauto
    rw [hdiff, measure_sdiff_null p3Measure_prod_cross3_eq_zero]
  let Joint : Set (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ)) :=
    {p | let ((a, b), x) := p
      cross3 a b ≠ 0 ∧ x ≠ 0 ∧
        κ ^ 2 * normSq3 x * normSq3 (cross3 a b) ≤ (dot3 x (cross3 a b)) ^ 2}
  have hJoint_m : MeasurableSet Joint := by
    have hc1 : Continuous fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ) =>
        cross3 (Prod.fst p).1 (Prod.fst p).2 := continuous_cross3.comp continuous_fst
    have hdot2 : Continuous fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 3 → ℝ) =>
        dot3 p.2 (cross3 (Prod.fst p).1 (Prod.fst p).2) := by unfold dot3; fun_prop
    exact (isClosed_singleton.preimage hc1).measurableSet.compl.inter
      ((isClosed_singleton.preimage continuous_snd).measurableSet.compl.inter
        (isClosed_le ((continuous_const.mul (continuous_normSq3.comp continuous_snd)).mul
          (continuous_normSq3.comp hc1)) (hdot2.pow 2)).measurableSet)
  -- Slice 1: integrate over `(a, b)` first for fixed `x ≠ 0`.
  have hslice_x : ∀ᵐ x ∂P3Measure, M2 ((fun ab => (ab, x)) ⁻¹' Joint) = M2 A0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Fin 3 → ℝ))] with x hx0
    change x ≠ 0 at hx0
    have hux : normSq3 (unitVec3 x) = 1 := normSq3_unitVec3 (normSq3_pos_of_ne_zero hx0)
    have hpre_x : (fun ab => (ab, x)) ⁻¹' Joint =
        {ab | cross3 ab.1 ab.2 ≠ 0 ∧
          κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 (unitVec3 x) (cross3 ab.1 ab.2)) ^ 2} := by
      ext ⟨a, b⟩
      simp only [mem_preimage, Joint, mem_ofPred_eq, cone_iff_householder_unitVec3 hx0,
        normSq3_householder hux, sq_householder_zero_eq_sq_dot3 hux]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hx0, h2⟩⟩
    rw [hpre_x, hcone_eq hux]
  -- Slice 2: integrate over `x` first for fixed `(a, b)` with `cross3 a b ≠ 0`.
  let ConeX : Set (Fin 3 → ℝ) := {x | x ≠ 0 ∧ κ ^ 2 * normSq3 x ≤ (x 0) ^ 2}
  have hConeXm : MeasurableSet ConeX :=
    isClosed_singleton.measurableSet.compl.inter
      (isClosed_le (continuous_const.mul continuous_normSq3)
        ((continuous_apply 0).pow 2)).measurableSet
  have hslice_ab : ∀ᵐ ab ∂M2, P3Measure (Prod.mk ab ⁻¹' Joint) = ENNReal.ofReal (1 - κ) := by
    filter_upwards [compl_mem_ae_iff.mpr p3Measure_prod_cross3_eq_zero] with ⟨a, b⟩ hc
    change cross3 a b ≠ 0 at hc
    set C := cross3 a b
    have huC : normSq3 (unitVec3 C) = 1 := normSq3_unitVec3 (normSq3_pos_of_ne_zero hc)
    have hpre_ab : Prod.mk (a, b) ⁻¹' Joint = householder (unitVec3 C) ⁻¹' ConeX := by
      ext x
      have hiff : κ ^ 2 * normSq3 x * normSq3 C ≤ (dot3 x C) ^ 2 ↔
          κ ^ 2 * normSq3 (householder (unitVec3 C) x) ≤ (householder (unitVec3 C) x 0) ^ 2 := by
        rw [dot3_comm, mul_right_comm, cone_iff_householder_unitVec3 hc]
      simp only [mem_preimage, Joint, ConeX, mem_ofPred_eq, ne_eq, householder_eq_zero_iff huC]
      change (C ≠ 0 ∧ x ≠ 0 ∧ κ ^ 2 * normSq3 x * normSq3 C ≤ (dot3 x C) ^ 2) ↔ _
      rw [hiff]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hc, h1, h2⟩⟩
    rw [hpre_ab, (measurePreserving_householder huC).measure_preimage hConeXm.nullMeasurableSet,
      ← ofReal_measureReal, p3Measure_cone_eq hκ0 hκ1]
  have hA0_eq : M2 A0 = ENNReal.ofReal (1 - κ) := by
    calc M2 A0 = ∫⁻ _x, M2 A0 ∂P3Measure := by simp
      _ = (M2.prod P3Measure) Joint := by
          rw [Measure.prod_apply_symm hJoint_m, lintegral_congr_ae hslice_x]
      _ = ∫⁻ _ab, ENNReal.ofReal (1 - κ) ∂M2 := by
          rw [Measure.prod_apply hJoint_m, lintegral_congr_ae hslice_ab]
      _ = ENNReal.ofReal (1 - κ) := by simp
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
    dsimp [c, dot3]; ring
  have hca : dot3 c a = 0 := by rw [hdot_c]; exact ha
  have hcb : dot3 c b = 0 := by rw [hdot_c]; exact hb
  have hinv_ge_one : 1 ≤ (√(normSq3 vx))⁻¹ :=
    one_le_inv_iff₀.mpr ⟨sqrt_pos.mpr hvx_pos, sqrt_one ▸ sqrt_le_sqrt hvx⟩
  have hcvx : κ ≤ dot3 c vx := by
    calc κ = (w₀ + w₁ + w₂) * κ := by rw [hsum, one_mul]
      _ = w₀ * κ + w₁ * κ + w₂ * κ := by ring
      _ ≤ dot3 c vx := by rw [hdot_c]; gcongr
  have hc_v : κ ≤ dot3 c (unitVec3 vx) := by
    have hcu : dot3 c (unitVec3 vx) = (√(normSq3 vx))⁻¹ * dot3 c vx := by
      dsimp [unitVec3, dot3]; ring
    rw [hcu]
    exact (le_mul_of_one_le_left hκ0.le hinv_ge_one).trans
      (mul_le_mul_of_nonneg_left hcvx (by positivity))
  have hc_norm : normSq3 c ≤ 1 := by
    have hdiff : (w₀ + w₁ + w₂) * (w₀ * normSq3 c₀ + w₁ * normSq3 c₁ + w₂ * normSq3 c₂) -
        normSq3 c = w₀ * w₁ * normSq3 (fun k => c₀ k - c₁ k) +
          w₁ * w₂ * normSq3 (fun k => c₁ k - c₂ k) +
          w₂ * w₀ * normSq3 (fun k => c₂ k - c₀ k) := by dsimp [c, normSq3]; ring
    rw [hsum, one_mul] at hdiff
    linarith [mul_nonneg (mul_nonneg hw₀ hw₁) (normSq3_nonneg (fun k => c₀ k - c₁ k)),
      mul_nonneg (mul_nonneg hw₁ hw₂) (normSq3_nonneg (fun k => c₁ k - c₂ k)),
      mul_nonneg (mul_nonneg hw₂ hw₀) (normSq3_nonneg (fun k => c₂ k - c₀ k)),
      mul_le_mul_of_nonneg_left hc₀ hw₀, mul_le_mul_of_nonneg_left hc₁ hw₁,
      mul_le_mul_of_nonneg_left hc₂ hw₂]
  have h1 := mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hc_v) (normSq3_nonneg (cross3 a b))
  rw [← mul_sq_dot3_cross3_eq (v := unitVec3 vx) hca hcb] at h1
  exact h1.trans (mul_le_of_le_one_left (sq_nonneg _) hc_norm)

end R3

/-! ### Orthonormal `ℝ³` coordinates and isometric invariance -/

section Coordinates

/-- Any three vectors in a real inner product space of dimension at least `3` lie in the span of
an orthonormal triple. -/
private theorem exists_orthonormal_fin3_span {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hdim : 3 ≤ Module.finrank ℝ F)
    (v₀ v₁ v₂ : F) :
    ∃ e : Fin 3 → F,
      Orthonormal ℝ e ∧
        (v₀ = ∑ k : Fin 3, ⟪e k, v₀⟫ • e k) ∧
        (v₁ = ∑ k : Fin 3, ⟪e k, v₁⟫ • e k) ∧
        (v₂ = ∑ k : Fin 3, ⟪e k, v₂⟫ • e k) := by
  classical
  let S : Submodule ℝ F := Submodule.span ℝ ({v₀, v₁, v₂} : Set F)
  have hk_le : Module.finrank ℝ S ≤ 3 := by
    have hcard : ({v₀, v₁, v₂} : Set F).toFinset.card ≤ 3 := by
      finset_card [Set.toFinset_insert, Set.toFinset_singleton]
    exact (finrank_span_le_card ({v₀, v₁, v₂} : Set F)).trans hcard
  have horth_dim : 3 - Module.finrank ℝ S ≤ Module.finrank ℝ Sᗮ := by
    have := S.finrank_add_finrank_orthogonal; omega
  let bS := stdOrthonormalBasis ℝ S
  let bP := stdOrthonormalBasis ℝ Sᗮ
  let eSum : Fin (Module.finrank ℝ S) ⊕ Fin (3 - Module.finrank ℝ S) → F :=
    Sum.elim (fun i => (bS i : F)) (fun j => (bP (Fin.castLE horth_dim j) : F))
  let eqv : Fin 3 ≃ Fin (Module.finrank ℝ S) ⊕ Fin (3 - Module.finrank ℝ S) :=
    (finCongr (by omega)).trans finSumFinEquiv.symm
  have heSum : Orthonormal ℝ eSum := by
    refine ⟨?_, ?_⟩
    · rintro (i | j)
      · exact bS.orthonormal.1 i
      · exact bP.orthonormal.1 _
    · rintro (i | j) (i' | j') hne
      · exact bS.orthonormal.2 (fun h => hne (congrArg Sum.inl h))
      · exact Submodule.inner_right_of_mem_orthogonal (bS i).property (bP _).property
      · exact Submodule.inner_left_of_mem_orthogonal (bS i').property (bP _).property
      · exact bP.orthonormal.2 (fun h => hne (congrArg Sum.inr (Fin.castLE_injective _ h)))
  have hrepr {v : F} (hv : v ∈ S) : v = ∑ k : Fin 3, ⟪eSum (eqv k), v⟫ • eSum (eqv k) := by
    rw [eqv.sum_comp (fun x => ⟪eSum x, v⟫ • eSum x), Fintype.sum_sum_type]
    have hP0 : ∑ j : Fin (3 - Module.finrank ℝ S),
        ⟪eSum (Sum.inr j), v⟫ • eSum (Sum.inr j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [show ⟪eSum (Sum.inr j), v⟫ = 0 from
          Submodule.inner_left_of_mem_orthogonal hv (bP _).property, zero_smul]
    rw [hP0, add_zero]
    exact (congrArg Subtype.val (bS.sum_repr' ⟨v, hv⟩)).symm.trans (by simp [eSum])
  exact ⟨eSum ∘ eqv, heSum.comp eqv eqv.injective,
    hrepr (Submodule.subset_span (by simp)),
    hrepr (Submodule.subset_span (by simp)),
    hrepr (Submodule.subset_span (by simp))⟩

/-- The planar origin-in-triangle Gaussian probability is invariant under any linear isometry
`f : E →ₗᵢ[ℝ] F`. -/
private theorem measureReal_stdGaussian_prod_convexZeroSet_isometry
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : E →ₗᵢ[ℝ] F) (y₀ y₁ y₂ : E) :
    ((stdGaussian E).prod (stdGaussian E)).real
      (convexZeroSet (fun p => (⟪y₀, p.1⟫, ⟪y₀, p.2⟫))
        (fun p => (⟪y₁, p.1⟫, ⟪y₁, p.2⟫)) (fun p => (⟪y₂, p.1⟫, ⟪y₂, p.2⟫))) =
    ((stdGaussian F).prod (stdGaussian F)).real
      (convexZeroSet (fun q => (⟪f y₀, q.1⟫, ⟪f y₀, q.2⟫))
        (fun q => (⟪f y₁, q.1⟫, ⟪f y₁, q.2⟫)) (fun q => (⟪f y₂, q.1⟫, ⟪f y₂, q.2⟫))) := by
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let coordE (z : E) : Fin d → ℝ := fun i => ⟪b i, z⟫
  let coordF (w : F) : Fin d → ℝ := fun i => ⟪f (b i), w⟫
  have hmpE : MeasurePreserving coordE (stdGaussian E)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_pi b.orthonormal.1 b.orthonormal.2⟩
  have hfb_orth : Orthonormal ℝ (fun i => f (b i)) :=
    ⟨fun i => (f.norm_map (b i)).trans (b.orthonormal.1 i),
      fun i j hij => (f.inner_map_map (b i) (b j)).trans (b.orthonormal.2 hij)⟩
  have hmpF : MeasurePreserving coordF (stdGaussian F)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_pi hfb_orth.1 hfb_orth.2⟩
  let fR (y : E) (ξ : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ × ℝ :=
    (∑ i, ⟪b i, y⟫ * ξ.1 i, ∑ i, ⟪b i, y⟫ * ξ.2 i)
  let ConvR : Set ((Fin d → ℝ) × (Fin d → ℝ)) := convexZeroSet (fR y₀) (fR y₁) (fR y₂)
  have hcont_fR (y : E) : Continuous (fR y) := by
    unfold fR
    fun_prop
  have hConvRm : MeasurableSet ConvR :=
    measurableSet_convex_zero_three (hcont_fR y₀) (hcont_fR y₁) (hcont_fR y₂)
  have hinner_E (y z : E) : ⟪y, z⟫ = ∑ i : Fin d, ⟪b i, y⟫ * coordE z i := by
    simpa [coordE, real_inner_comm (b _)] using (b.sum_inner_mul_inner y z).symm
  have hinner_F (y : E) (w : F) : ⟪f y, w⟫ = ∑ i : Fin d, ⟪b i, y⟫ * coordF w i := by
    conv_lhs => rw [← b.sum_repr' y, map_sum]
    simp [coordF, sum_inner, real_inner_smul_left]
  have hpreE : Prod.map coordE coordE ⁻¹' ConvR =
      convexZeroSet (fun p => (⟪y₀, p.1⟫, ⟪y₀, p.2⟫))
        (fun p => (⟪y₁, p.1⟫, ⟪y₁, p.2⟫)) (fun p => (⟪y₂, p.1⟫, ⟪y₂, p.2⟫)) := by
    ext ⟨p₁, p₂⟩
    simp only [mem_preimage, Prod.map_apply, ConvR, convexZeroSet, mem_ofPred_eq, fR, ← hinner_E]
  have hpreF : Prod.map coordF coordF ⁻¹' ConvR =
      convexZeroSet (fun q => (⟪f y₀, q.1⟫, ⟪f y₀, q.2⟫))
        (fun q => (⟪f y₁, q.1⟫, ⟪f y₁, q.2⟫)) (fun q => (⟪f y₂, q.1⟫, ⟪f y₂, q.2⟫)) := by
    ext ⟨q₁, q₂⟩
    simp only [mem_preimage, Prod.map_apply, ConvR, convexZeroSet, mem_ofPred_eq, fR, ← hinner_F]
  rw [← hpreE, ← hpreF, (hmpE.prod hmpE).measureReal_preimage hConvRm.nullMeasurableSet,
    (hmpF.prod hmpF).measureReal_preimage hConvRm.nullMeasurableSet]

end Coordinates

/-! ### Main planar Gaussian convex-hull theorem -/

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
  by_cases hκ0 : 0 < κ
  · have hκ1 : κ ≤ 1 :=
      hy₀.trans ((real_inner_le_norm y₀ x).trans
        ((mul_le_of_le_one_left (norm_nonneg x) hnorm₀).trans hx))
    let d := Module.finrank ℝ E
    let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
    let emb : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin 3) :=
      { toFun := fun z => WithLp.toLp 2 (Sum.elim (fun i => ⟪b i, z⟫) 0)
        map_add' := fun z₁ z₂ => by
          ext (i | j) <;> simp [inner_add_right]
        map_smul' := fun r z => by
          ext (i | j) <;> simp [inner_smul_right]
        norm_map' := fun z => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [EuclideanSpace.norm_eq]
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
            zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, Real.norm_eq_abs, sq_abs]
          have hsum : ∑ i : Fin d, ⟪b i, z⟫ ^ 2 = ‖z‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
            exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) z, sq]
          rw [hsum, sqrt_sq (norm_nonneg z)] }
    change ((stdGaussian E).prod (stdGaussian E)).real
      (convexZeroSet (fun p => (⟪y₀, p.1⟫, ⟪y₀, p.2⟫))
        (fun p => (⟪y₁, p.1⟫, ⟪y₁, p.2⟫)) (fun p => (⟪y₂, p.1⟫, ⟪y₂, p.2⟫))) ≤ 1 - κ
    rw [measureReal_stdGaussian_prod_convexZeroSet_isometry emb y₀ y₁ y₂]
    have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d ⊕ Fin 3)) := by
      rw [finrank_euclideanSpace]; simp
    obtain ⟨e, he, hspan₀, hspan₁, hspan₂⟩ :=
      exists_orthonormal_fin3_span hdim (emb y₀) (emb y₁) (emb y₂)
    let proj3 (w : EuclideanSpace ℝ (Fin d ⊕ Fin 3)) : Fin 3 → ℝ := fun k => ⟪e k, w⟫
    have hnormSq_proj_le (z : E) (hz : ‖z‖ ≤ 1) : normSq3 (proj3 (emb z)) ≤ 1 := by
      have hbessel := he.sum_inner_products_le (emb z) (s := Finset.univ)
      rw [Fin.sum_univ_three] at hbessel
      simp only [Real.norm_eq_abs, sq_abs, emb.norm_map] at hbessel
      have hz_sq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      dsimp [normSq3, proj3]; linarith only [hbessel, hz_sq]
    have hinner_proj (y : E) (hsp : emb y = ∑ k : Fin 3, ⟪e k, emb y⟫ • e k)
        (q : EuclideanSpace ℝ (Fin d ⊕ Fin 3)) :
        ⟪emb y, q⟫ = dot3 (proj3 (emb y)) (proj3 q) := by
      conv_lhs => rw [hsp, Fin.sum_univ_three]
      simp [inner_add_left, real_inner_smul_left, dot3, proj3]
    let vx : Fin 3 → ℝ := proj3 (emb x)
    have hdot_vx (y : E) (hsp : emb y = ∑ k : Fin 3, ⟪e k, emb y⟫ • e k) :
        dot3 (proj3 (emb y)) vx = ⟪y, x⟫ := by
      rw [← emb.inner_map_map y x, hinner_proj y hsp (emb x)]
    have hvx_pos : 0 < normSq3 vx := by
      have hid : normSq3 (proj3 (emb y₀)) * normSq3 vx - (dot3 (proj3 (emb y₀)) vx) ^ 2 =
          normSq3 (cross3 (proj3 (emb y₀)) vx) := by dsimp [dot3, normSq3, cross3]; ring
      have h0 := hnormSq_proj_le y₀ hnorm₀
      have hdot0 : κ ≤ dot3 (proj3 (emb y₀)) vx := by rw [hdot_vx y₀ hspan₀]; exact hy₀
      linarith [normSq3_nonneg (cross3 (proj3 (emb y₀)) vx), pow_pos hκ0 2,
        sq_le_sq' (by linarith) hdot0, mul_le_mul_of_nonneg_right h0 (normSq3_nonneg vx)]
    have hmp3_single : MeasurePreserving proj3
        (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin 3))) P3Measure :=
      ⟨by unfold proj3; fun_prop, stdGaussian_map_inner_pi he.1 he.2⟩
    let Cone3 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      {ab | κ ^ 2 * normSq3 (cross3 ab.1 ab.2) ≤ (dot3 (unitVec3 vx) (cross3 ab.1 ab.2)) ^ 2}
    have hCone3m : MeasurableSet Cone3 :=
      (isClosed_le (continuous_const.mul (continuous_normSq3.comp continuous_cross3))
        (((by unfold dot3; fun_prop : Continuous (dot3 (unitVec3 vx))).comp continuous_cross3).pow
          2)).measurableSet
    have hsub : convexZeroSet (fun q => (⟪emb y₀, q.1⟫, ⟪emb y₀, q.2⟫))
        (fun q => (⟪emb y₁, q.1⟫, ⟪emb y₁, q.2⟫)) (fun q => (⟪emb y₂, q.1⟫, ⟪emb y₂, q.2⟫)) ⊆
        Prod.map proj3 proj3 ⁻¹' Cone3 := by
      intro ⟨q₁, q₂⟩ hq
      refine convexZeroSet_subset_cross3_cone hκ0 (hnormSq_proj_le x hx) hvx_pos
        (hdot_vx y₀ hspan₀ ▸ hy₀) (hdot_vx y₁ hspan₁ ▸ hy₁) (hdot_vx y₂ hspan₂ ▸ hy₂)
        (hnormSq_proj_le y₀ hnorm₀) (hnormSq_proj_le y₁ hnorm₁) (hnormSq_proj_le y₂ hnorm₂) ?_
      simpa only [convexZeroSet, mem_ofPred_eq, Prod.map_apply, hinner_proj y₀ hspan₀,
        hinner_proj y₁ hspan₁, hinner_proj y₂ hspan₂] using hq
    calc ((stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin 3))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin 3)))).real _
        ≤ ((stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin 3))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin 3)))).real
            (Prod.map proj3 proj3 ⁻¹' Cone3) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (P3Measure.prod P3Measure).real Cone3 :=
          (hmp3_single.prod hmp3_single).measureReal_preimage hCone3m.nullMeasurableSet
      _ = 1 - κ := p3Measure_prod_cross3_cone_eq (normSq3_unitVec3 hvx_pos) hκ0 hκ1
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
