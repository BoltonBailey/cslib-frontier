/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap
import CslibFrontier.Foundations.Probability.Gaussian.OrnsteinUhlenbeck
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Boundary and counterexample tests for Gaussian analysis

* Borell's two-set inequality fails at negative correlation `ρ = -1 / 2`.
* The Gaussian noise operator fails smoothness at `ρ = 1` (`|ρ| < 1` is necessary).
* Ornstein–Uhlenbeck domain boundary: `∑ n, (n + 1)⁻¹ h_n ∈ L²(γ) \ Dom L`, so
  `ρ ↦ U_ρ f` has no left derivative at `ρ = 1`.
* Standard Gaussian degenerate boundaries: zero-vector projection and dimension zero.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GaussianBorell

open MeasureTheory ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory Real Set Filter Topology
  Module
open scoped ContDiff RealInnerProductSpace

/-- `arccos (1 / 2) = π / 3`. -/
private theorem arccos_one_half : arccos (1 / 2) = π / 3 := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- The predicate fails for negative `ρ`: at `ρ = -1 / 2` on the line, the half-lines
`A = {z ≤ 0}` and `B = {z ≥ 0}` have `P[z ∈ A, z' ∈ B] = 1 / 3`, more than
`Λ_ρ(1 / 2, 1 / 2) = 1 / 6`. -/
theorem not_twoSetBorellInequality_neg_half : ¬ TwoSetBorellInequality (-(1 / 2)) (Fin 1) := by
  intro h
  set A : Set (Fin 1 → ℝ) := {z | z 0 ≤ 0}
  set B : Set (Fin 1 → ℝ) := {z | 0 ≤ z 0}
  have hA : MeasurableSet A := measurableSet_le (measurable_pi_apply 0) measurable_const
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_pi_apply 0)
  have he : Measurable fun z : Fin 1 → ℝ => z 0 := measurable_pi_apply 0
  have hΦ : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    rw [cdf_gaussianReal_zero_zero one_ne_zero, one_div]
  have hvolA : (Measure.pi fun _ : Fin 1 => gaussianReal 0 1).real A = 1 / 2 := by
    rw [show A = (fun z : Fin 1 → ℝ => z 0) ⁻¹' Iic 0 from rfl,
      ← map_measureReal_apply he measurableSet_Iic, (measurePreserving_eval _ 0).map_eq,
      ← cdf_eq_real, hΦ]
  have hvolB : (Measure.pi fun _ : Fin 1 => gaussianReal 0 1).real B = 1 / 2 := by
    have hneg : (fun x : ℝ => -x) ⁻¹' Ici 0 = Iic 0 := by
      ext x
      simp only [mem_preimage, mem_Ici, mem_Iic, Left.nonneg_neg_iff]
    rw [show B = (fun z : Fin 1 → ℝ => z 0) ⁻¹' Ici 0 from rfl,
      ← map_measureReal_apply he measurableSet_Ici, (measurePreserving_eval _ 0).map_eq,
      ← gaussianReal_zero_map_neg, map_measureReal_apply measurable_neg measurableSet_Ici, hneg,
      ← cdf_eq_real, hΦ]
  have hQ : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 0 ∧ 0 ≤ q.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)
  have hneg : (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' {q : ℝ × ℝ | q.1 ≤ 0 ∧ 0 ≤ q.2} =
      {p | p.1 ≤ 0 ∧ p.2 ≤ 0} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, Left.nonneg_neg_iff]
  have hP : (correlatedGaussianPi (Fin 1) (-(1 / 2))).real (A ×ˢ B) = 1 / 3 := by
    rw [show A ×ˢ B = (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (p.1 0, p.2 0)) ⁻¹'
        {q : ℝ × ℝ | q.1 ≤ 0 ∧ 0 ≤ q.2} from rfl,
      ← map_measureReal_apply (by fun_prop) hQ, correlatedGaussianPi_map_eval,
      ← correlatedGaussian_map_neg_snd, map_measureReal_apply (by fun_prop) hQ, hneg,
      ← gaussianQuadrant_cdf_cdf, hΦ, gaussianQuadrant_half_half (by norm_num [abs_of_pos]),
      arccos_one_half]
    field_simp
    ring
  have hΛ : gaussianQuadrant (-(1 / 2)) (1 / 2) (1 / 2) = 1 / 6 := by
    rw [gaussianQuadrant_half_half (by norm_num [abs_of_pos]), arccos_neg, arccos_one_half]
    field_simp
    ring
  have := twoSetBorellInequality_iff.1 h A B hA hB
  rw [hP, hvolA, hvolB, hΛ] at this
  norm_num at this

/-! ### Smoothness failure at `ρ = 1` -/

private noncomputable abbrev halfspace : (Fin 2 → ℝ) → ℝ := {x : Fin 2 → ℝ | x 0 ≤ 0}.indicator 1

/-- The hypothesis `|ρ| < 1` is needed: `U_1` is the identity and the halfspace indicator is not
continuous, as `{x | x₀ ≤ 0}` would otherwise be clopen in the connected space `ℝ²`. -/
example : ¬ ContDiff ℝ ∞ (gaussianNoiseOp 1 halfspace) := by
  intro h
  rw [gaussianNoiseOp_one] at h
  have hopen : IsOpen {x : Fin 2 → ℝ | x 0 ≤ 0} := by
    have : {x : Fin 2 → ℝ | x 0 ≤ 0} = halfspace ⁻¹' Set.Ioi (1 / 2) := by
      ext x
      by_cases hx : x 0 ≤ 0 <;> norm_num [halfspace, Set.indicator, hx]
    rw [this]
    exact isOpen_Ioi.preimage h.continuous
  rcases isClopen_iff.1 ⟨isClosed_le (by fun_prop) continuous_const, hopen⟩ with h0 | h1
  · exact (Set.eq_empty_iff_forall_notMem.1 h0) 0 (by simp)
  · have : (fun _ => 1 : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | x 0 ≤ 0} := h1 ▸ Set.mem_univ _
    norm_num at this

/-! ### Ornstein–Uhlenbeck domain boundary (`f ∈ L²(γ) \ Dom L`) -/

private noncomputable def slowCoeff (α : Unit → ℕ) : ℝ := ((α () : ℝ) + 1)⁻¹

private theorem summable_unit_iff {g : ℕ → ℝ} :
    Summable (fun α : Unit → ℕ => g (α ())) ↔ Summable g :=
  (Equiv.funUnique Unit ℕ).summable_iff

private theorem memℓp_slowCoeff : Memℓp slowCoeff 2 := by
  have h : Summable fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2 := by
    refine ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).congr fun n => ?_
    push_cast
    rw [inv_pow]
  refine (memℓp_gen_iff (by norm_num)).2 ((summable_unit_iff.2 h).congr fun α => ?_)
  simp only [slowCoeff, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private noncomputable def slowVec : Lp ℝ 2 (Measure.pi fun _ : Unit => gaussianReal 0 1) :=
  ∑' α, slowCoeff α • hermiteBasis Unit α

private theorem not_summable_slowCoeff :
    ¬ Summable fun α : Unit → ℕ => ((∑ i, α i : ℕ) : ℝ) ^ 2 * slowCoeff α ^ 2 := by
  intro h
  simp only [Finset.univ_unique, Finset.sum_singleton, slowCoeff] at h
  obtain ⟨n, hn, hn1⟩ := ((summable_unit_iff (g := fun n : ℕ => (n : ℝ) ^ 2 *
    ((n : ℝ) + 1)⁻¹ ^ 2)).1 h |>.tendsto_atTop_zero.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 4)) |>.and (eventually_ge_atTop 1)).exists
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 : (0 : ℝ) < n + 1 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at hn
  nlinarith

/-- Failing direction: `slowVec ∉ Dom L`, so `ρ ↦ U_ρ slowVec` has no left derivative at `1`. -/
example {u : ℝ → Lp ℝ 2 (Measure.pi fun _ : Unit => gaussianReal 0 1)}
    (hu : ∀ ρ, |ρ| ≤ 1 → u ρ =ᵐ[Measure.pi fun _ : Unit => gaussianReal 0 1]
      gaussianNoiseOp ρ ⇑slowVec) :
    ¬ ∃ g, HasDerivWithinAt u g (Set.Iic 1) 1 := by
  rw [exists_hasDerivWithinAt_gaussianNoiseOp_iff (Lp.memLp _) hu, memOrnsteinUhlenbeckDomain_iff]
  rintro ⟨-, h⟩
  simp only [hermiteCoeff_coeFn, slowVec, hermiteBasis_repr_tsum_smul memℓp_slowCoeff] at h
  exact not_summable_slowCoeff h

/-! ### Standard Gaussian degenerate boundaries -/

/-- The zero projection is a point mass, without a nonzero-vector premise. -/
example (s : ℝ) (hs : 0 < s) :
    (volume.withDensity (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (gaussianWeight s x / s ^ 2))).map
        (fun x ↦ ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫) = Measure.dirac 0 := by
  simpa using gaussianWeight_withDensity_map_inner (E := EuclideanSpace ℝ (Fin 2)) s hs 0

/-- In dimension zero the full density measure is a point mass. -/
example (s : ℝ) (hs : 0 < s) :
    volume.withDensity (fun x : EuclideanSpace ℝ (Fin 0) ↦
      ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ (EuclideanSpace ℝ (Fin 0)))) =
      Measure.dirac 0 := by
  rw [gaussianWeight_withDensity_eq_map_stdGaussian s hs]
  have h : (fun x : EuclideanSpace ℝ (Fin 0) ↦ (s / Real.sqrt (2 * Real.pi)) • x) =
      (fun _ ↦ 0) := funext fun _ ↦ Subsingleton.elim _ _
  rw [h]
  simp

/-- Nonpositive `κ` and sub-unit `‖x‖ ≤ 1` boundary for `measureReal_pi_prod_convex_zero_le`. -/
example :
    ((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)).real
      {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧
        w₀ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 p.1⟫ +
          w₁ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 p.1⟫ +
          w₂ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 p.1⟫ = 0 ∧
        w₀ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 p.2⟫ +
          w₁ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 p.2⟫ +
          w₂ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 p.2⟫ = 0} ≤ 1 - (-(1 / 2)) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hx : ‖x‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [x]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact measureReal_pi_prod_convex_zero_le hx (x := x) (y₀ := 0) (y₁ := 0) (y₂ := 0)
    (κ := -(1 / 2)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Positive-`κ` and sub-unit `‖x‖ < 1` boundary for `measureReal_stdGaussian_prod_convex_zero_le`,
exercising internal Cauchy–Schwarz `κ ≤ 1` derivation. -/
example :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))).real
      {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          w₀ * ⟪e₀, p.1⟫ + w₁ * ⟪e₀, p.1⟫ + w₂ * ⟪e₀, p.1⟫ = 0 ∧
          w₀ * ⟪e₀, p.2⟫ + w₁ * ⟪e₀, p.2⟫ + w₂ * ⟪e₀, p.2⟫ = 0} ≤ 1 - (1 / 2 : ℝ) := by
  intro e₀
  let x : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [e₀]
  have hx : ‖x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀]
    norm_num
  have hinner : (1 / 2 : ℝ) ≤ ⟪e₀, x⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]
    norm_num
  exact measureReal_stdGaussian_prod_convex_zero_le hx hinner hinner hinner he₀.le he₀.le he₀.le

end CslibFrontierTests.GaussianBorell
