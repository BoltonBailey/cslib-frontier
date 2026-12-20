/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart

import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.Probability.Gaussian.PeikertCoupling
import CslibFrontier.Foundations.Probability.Gaussian.Periodization
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted discrete-Gaussian commutation and ellipsoid covariance splitting

This module builds on `CslibFrontier.Foundations.Probability.Gaussian.PeikertCoupling` to
provide the remaining discrete-Gaussian measure commutation and ellipsoid covariance-splitting tools
used by the stacked `CslibFrontier.Crypto.Computational.LWE.ExtendedLWE` reduction
(`EllipsoidTiling`, `RealReduction`, and `UnifReduction`):

1. **Shifted discrete-Gaussian commutation (`measurable_discreteGaussian_map`,
   `measurable_discreteGaussian_map_const`, `bind_prod_discreteGaussian_map_eq`):** measurability
   and `bind`-pushforward commutation for `ZLattice.discreteGaussian` maps.
2. **Ellipsoid covariance decomposition (`gaussianVec_ellipsoid_add_eq_gaussianWeight`):** splitting
   an isotropic Gaussian `ν_{ξ α}` into `U' *ᵥ g' + f` where `g'` is i.i.d. `ν_α` and `f` has
   covariance `(α ^ 2 / (2 * π)) • (ξ ^ 2 • 1 - U' * U'ᵀ)`, together with pushforward weight
   integration and convolution (`gaussianWeight_mulVec_integral`, `gaussianWeight_mulVec_conv`).

## Attribution

Adapted from `anthropics/formal-math` (`QL.Cited.BLPRS13.Extended`, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`) to `cslib-frontier`'s `ZLattice.discreteGaussian`,
`ProbabilityTheory.gaussianVec`, and Mathlib's full-`L¹` `MeasureTheory.tvDist`.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 2 (Lemma 2.10, p. 7 of
  arXiv:1306.0281v1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped _root_.Matrix ENNReal RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

/-- Measurability of pushing a discrete Gaussian sample through a function of countable base
data and the lattice point. -/
theorem measurable_discreteGaussian_map {γ α β E : Type*} [MeasurableSpace γ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (a_of : γ → α) (ha : Measurable a_of) (c : γ → E) (hc : Measurable c)
    (F : α × ↥L → β) :
    Measurable fun g : γ =>
      ((ZLattice.discreteGaussian L s hs (c g)).toMeasure).map (fun y => F (a_of g, y)) := by
  classical
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun g : γ =>
      ((ZLattice.discreteGaussian L s hs (c g)).toMeasure).map (fun y => F (a_of g, y)) S) =
      fun g => ∑' y : ↥L, if F (a_of g, y) ∈ S then (ZLattice.discreteGaussian L s hs (c g)) y
        else 0 := funext fun g => by
    rw [Measure.map_apply (measurable_of_countable _) hS,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.tsum fun y => Measurable.ite
    (((measurable_of_countable fun a => F (a, y)).comp ha) hS) ?_ measurable_const
  have hd := (Measure.measurable_coe (measurableSet_singleton y)).comp
    ((ZLattice.measurable_discreteGaussian_toMeasure L s hs).comp hc)
  simpa only [Function.comp_def, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
    using hd

/-- Product-form measurability of mapping a discrete Gaussian over `(a, x) : α × E`. -/
theorem measurable_discreteGaussian_map_const {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (F : α × ↥L → β) :
    Measurable fun p : α × E =>
      ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map (fun y => F (p.fst, y)) :=
  measurable_discreteGaussian_map L s hs Prod.fst measurable_fst Prod.snd measurable_snd F

/-- Commutes `Measure.map F` into a `bind` over a randomized discrete Gaussian center. -/
theorem bind_prod_discreteGaussian_map_eq {α β E : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology ↥L] (s : ℝ) (hs : 0 < s)
    (μ : Measure α) (ν : Measure E) [IsProbabilityMeasure ν] (F : α × ↥L → β) :
    (μ.prod (ν.bind fun x => (ZLattice.discreteGaussian L s hs x).toMeasure)).map F =
      (μ.prod ν).bind fun p =>
        ((ZLattice.discreteGaussian L s hs p.snd).toMeasure).map fun y => F (p.fst, y) := by
  have _ : Countable ↥L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hmG := ZLattice.measurable_discreteGaussian_toMeasure L s hs
  have hmK := measurable_discreteGaussian_map_const L s hs F
  have _ : IsProbabilityMeasure
      (ν.bind fun x => (ZLattice.discreteGaussian L s hs x).toMeasure) :=
    isProbabilityMeasure_bind hmG.aemeasurable (.of_forall fun _ => inferInstance)
  ext S hS
  rw [Measure.map_apply (measurable_of_countable F) hS, Measure.bind_apply hS hmK.aemeasurable,
    Measure.prod_apply ((measurable_of_countable F) hS),
    lintegral_prod (fun p => ((ZLattice.discreteGaussian L s hs p.snd).toMeasure.map
      fun y => F (p.fst, y)) S) ((Measure.measurable_coe hS).comp hmK).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.bind_apply (((measurable_of_countable F) hS).preimage measurable_prodMk_left)
    hmG.aemeasurable]
  exact lintegral_congr fun x => by rw [Measure.map_apply (measurable_of_countable _) hS]; rfl

end Cslib.ForMathlib.ZLattice

namespace Cslib.ForMathlib.ProbabilityTheory

open Cslib.ForMathlib.ProbabilityTheory (lintegral_gaussianWeight_mul_gaussianWeight)

/-- `Measure.pi` of i.i.d. centered Gaussians of parameter `α` coincides with `gaussianVec` of
covariance `(α ^ 2 / (2 * π)) • 1`. -/
private theorem pi_gaussianReal_eq_gaussianVec (k : ℕ) (α : ℝ) :
    (Measure.pi fun _ : Fin k => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal) =
      gaussianVec ((α ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  let σ : ℝ := α / √(2 * Real.pi)
  have hscale : Measure.map (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x)
      (gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ)) =
      gaussianVec ((α ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [ProbabilityTheory.gaussianVec_map Matrix.PosSemidef.one]
    congr 1
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 1
    dsimp only [σ]
    rw [← sq, div_pow, Real.sq_sqrt (by positivity)]
  have hpi : Measure.map (fun x : Fin k → ℝ => (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x)
      (gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ)) =
      Measure.pi fun _ : Fin k => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal := by
    rw [ProbabilityTheory.gaussianVec_one, show (fun x : Fin k → ℝ =>
        (σ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x) = fun x i => σ * x i from funext fun x => by
        ext i; simp [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul],
      Measure.pi_map_pi fun _ => (measurable_const_mul σ).aemeasurable]
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    dsimp only [σ]
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal', div_pow,
      Real.sq_sqrt (by positivity), mul_one, max_eq_left (by positivity)]
  exact hpi.symm.trans hscale

/-- Splitting isotropic continuous Gaussian noise of parameter `ξ * α` on
`EuclideanSpace ℝ (Fin m)` into `U' *ᵥ g' + f` where `g'` is i.i.d. `ν_α` on `Fin d` and `f`
has covariance `(α ^ 2 / (2 * π)) • (ξ ^ 2 • 1 - U' * U'ᵀ)`. -/
theorem gaussianVec_ellipsoid_add_eq_gaussianWeight {m d : ℕ}
    (U' : Matrix (Fin m) (Fin d) ℝ) {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hsv : ∀ k : Fin (Fintype.card (Fin d)),
      Cslib.ForMathlib.Matrix.singularValues U' k ≤ ξ) :
    ((Measure.pi fun _ : Fin d =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal).prod
        (gaussianVec ((α ^ 2 / (2 * Real.pi)) •
          (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
        (fun p : (Fin d → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ p.fst + p.snd)) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
  let c : ℝ := α ^ 2 / (2 * Real.pi)
  have hc : 0 ≤ c := by positivity
  have hS1 : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc
  have hS2 : (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)).PosSemidef :=
    (Cslib.ForMathlib.Matrix.posSemidef_sub_mul_transpose_of_singularValues_le U' hsv).smul hc
  have hpsd_u : (U' * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * U'ᵀ).PosSemidef := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact (Matrix.posSemidef_self_mul_conjTranspose U').smul hc
  have hstep1 :
      ((Measure.pi fun _ : Fin d =>
          gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal).prod
        (gaussianVec (c • (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - U' * U'ᵀ)))).map
        (fun p => U' *ᵥ p.fst + p.snd) =
      gaussianVec (((ξ * α) ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [pi_gaussianReal_eq_gaussianVec d α,
      show (fun p : (Fin d → ℝ) × (Fin m → ℝ) => U' *ᵥ p.fst + p.snd) =
        (fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.fst + q.snd) ∘
          Prod.map (fun x : Fin d → ℝ => U' *ᵥ x) id from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map (μa := gaussianVec _) (μc := gaussianVec _)
        (f := fun x : Fin d → ℝ => U' *ᵥ x) (g := id) (hf := by fun_prop)
        (hg := measurable_id),
      ProbabilityTheory.gaussianVec_map hS1 U', Measure.map_id,
      ProbabilityTheory.gaussianVec_add hpsd_u hS2]
    congr 1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← smul_add, add_sub_cancel, smul_smul]
    congr 1
    simp only [c]
    ring
  have hstep2 : Measure.map (WithLp.toLp 2)
        (gaussianVec (((ξ * α) ^ 2 / (2 * Real.pi)) • (1 : Matrix (Fin m) (Fin m) ℝ))) =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (gaussianWeight (ξ * α) x /
          (ξ * α) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
    rw [← pi_gaussianReal_eq_gaussianVec m (ξ * α),
      ← Cslib.ForMathlib.ProbabilityTheory.continuousGaussianMeasure_eq_map_toLp m (mul_pos hξ hα),
      Cslib.ForMathlib.ProbabilityTheory.continuousGaussianMeasure]
  rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) => WithLp.toLp 2 (U' *ᵥ p.fst + p.snd)) =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        (fun p => U' *ᵥ p.fst + p.snd) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), hstep1, hstep2]

private lemma norm_sq_mulVec_eq_dotProduct_transpose {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = dotProduct v ((Aᵀ * A) *ᵥ v) := by
  have hdot : ∑ i : Fin m, ‖(WithLp.toLp 2 (A *ᵥ v)) i‖ ^ 2 = dotProduct (A *ᵥ v) (A *ᵥ v) := by
    simp [dotProduct, sq]
  rw [EuclideanSpace.norm_sq_eq, hdot]
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma eigenvectorUnitary_transpose_mul_self {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    let Q : Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    Qᵀ * Q = 1 := by
  intro Q
  have hu := Unitary.coe_star_mul_self
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at hu
  exact (Matrix.conjTranspose_eq_transpose_of_trivial Q) ▸ hu

private lemma gaussianWeight_mulVec_prod {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hpos : ∀ k : Fin d, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)
    {t : ℝ} (ht : 0 < t) (w' : Fin d → ℝ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self A
    let Q : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary
    gaussianWeight t (WithLp.toLp 2 (A *ᵥ (Q *ᵥ w'))) =
      ∏ k : Fin d, gaussianWeight (t / √(hG.eigenvalues k)) (w' k) := by
  intro hG Q
  have hconj := hG.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hconj
  have hQ_conj : Qᵀ * (Aᵀ * A) * Q = Matrix.diagonal hG.eigenvalues := by
    change Qᴴ * (Aᵀ * A) * Q = Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) at hconj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial Q] at hconj
  have hnorm :
      ‖WithLp.toLp 2 (A *ᵥ (Q *ᵥ w'))‖ ^ 2 = ∑ k : Fin d, hG.eigenvalues k * w' k ^ 2 := by
    rw [Matrix.mulVec_mulVec, norm_sq_mulVec_eq_dotProduct_transpose,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A Q,
      ← Matrix.mul_assoc Qᵀ (Aᵀ * A) Q, hQ_conj]
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  simp_rw [ProbabilityTheory.gaussianWeight]
  rw [hnorm, ← Real.exp_sum]
  congr 1
  have heq : (Real.pi * ∑ k, hG.eigenvalues k * w' k ^ 2) / t ^ 2 =
      ∑ k, Real.pi * w' k ^ 2 / (t / √(hG.eigenvalues k)) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, Real.sq_sqrt (hpos k).le]
    field_simp [(hpos k).ne', ht.ne']
  simpa [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_neg_distrib] using congrArg Neg.neg heq

private lemma map_eigenvectorUnitary_volume {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    let Q : Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    Measure.map Q.mulVecLin volume = (volume : Measure (Fin d → ℝ)) := by
  intro Q
  have hdet_sq : Q.det ^ 2 = 1 := by
    have := congrArg Matrix.det (eigenvectorUnitary_transpose_mul_self A)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
    exact this
  have hdet_ne : Q.det ≠ 0 := fun h0 => by simp [h0] at hdet_sq
  have habs : |Q.det| = 1 := by rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, abs_inv, habs, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Gaussian weight integral along an injective linear embedding `w' ↦ A *ᵥ w'`. -/
theorem gaussianWeight_mulVec_integral {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hpos : ∀ k : Fin d, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ w' : Fin d → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))) ∂volume =
      ENNReal.ofReal (∏ k : Fin d,
        t / √((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)) := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self A
  let Q : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary
  let σ : Fin d → ℝ := fun k => t / √(hG.eigenvalues k)
  have hσ_pos (k : Fin d) : 0 < σ k := div_pos ht (Real.sqrt_pos.mpr (hpos k))
  have hQ_meas : Measurable (Q.mulVecLin : (Fin d → ℝ) → Fin d → ℝ) :=
    (LinearMap.continuous_on_pi Q.mulVecLin).measurable
  have hfm : Measurable fun w' : Fin d → ℝ =>
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))) :=
    ENNReal.measurable_ofReal.comp ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (LinearMap.continuous_on_pi A.mulVecLin).measurable))
  calc ∫⁻ w' : Fin d → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))) ∂volume
      = ∫⁻ w' : Fin d → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w')))
          ∂(Measure.map Q.mulVecLin volume) := by rw [map_eigenvectorUnitary_volume A]
    _ = ∫⁻ w' : Fin d → ℝ,
          ∏ k : Fin d, ENNReal.ofReal (gaussianWeight (σ k) (w' k)) ∂volume := by
          rw [lintegral_map hfm hQ_meas]
          refine lintegral_congr fun w' => ?_
          change ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ (Q *ᵥ w')))) = _
          rw [gaussianWeight_mulVec_prod A hpos ht w', ENNReal.ofReal_prod_of_nonneg fun k _ =>
            (ProbabilityTheory.gaussianWeight_pos (σ k) _).le]
    _ = ∏ k : Fin d, ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight (σ k) x) ∂volume :=
          MeasureTheory.lintegral_fintype_prod_eq_prod fun k =>
            ENNReal.measurable_ofReal.comp
              (ProbabilityTheory.continuous_gaussianWeight _).measurable
    _ = ∏ k : Fin d, ENNReal.ofReal (σ k) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← ofReal_integral_eq_lintegral_ofReal
              (ProbabilityTheory.integrable_gaussianWeight_real (σ k) (hσ_pos k))
              (.of_forall fun _ => (ProbabilityTheory.gaussianWeight_pos _ _).le),
            ProbabilityTheory.integral_gaussianWeight (σ k) (hσ_pos k), Module.finrank_self,
            pow_one]
    _ = ENNReal.ofReal (∏ k : Fin d, σ k) :=
          (ENNReal.ofReal_prod_of_nonneg fun k _ => (hσ_pos k).le).symm

private lemma lintegral_normalized_gaussianWeight_conv {s α t : ℝ} (hs : 0 < s) (hα : 0 < α)
    (ht : 0 < t) (hsq : t ^ 2 = s ^ 2 + α ^ 2) (z : ℝ) :
    ENNReal.ofReal (gaussianWeight t z / t) =
      ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight α (z - x) / α) ∂
        (volume.withDensity fun x : ℝ => ENNReal.ofReal (gaussianWeight s x / s)) := by
  have hm_s : Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight s x / s) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight s).measurable.div_const _)
  have hm_α : Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight α (z - x) / α) :=
    ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
        (measurable_const.sub measurable_id)).div_const _)
  have hm_prod : Measurable fun x : ℝ =>
      ENNReal.ofReal (gaussianWeight α (z - x) * gaussianWeight s x) :=
    ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
        (measurable_const.sub measurable_id)).mul
          (ProbabilityTheory.continuous_gaussianWeight s).measurable)
  have heq_int (x : ℝ) :
      ENNReal.ofReal (gaussianWeight s x / s) * ENNReal.ofReal (gaussianWeight α (z - x) / α) =
        ENNReal.ofReal (s * α)⁻¹ *
          ENNReal.ofReal (gaussianWeight α (z - x) * gaussianWeight s x) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (ProbabilityTheory.gaussianWeight_pos s x).le hs.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hs hα).le)]
    congr 1
    ring
  have h1d := lintegral_gaussianWeight_mul_gaussianWeight hs hα ht hsq z
  rw [Module.finrank_self, pow_one] at h1d
  rw [lintegral_withDensity_eq_lintegral_mul volume hm_s hm_α]
  simp_rw [Pi.mul_apply, heq_int]
  rw [lintegral_const_mul _ hm_prod, h1d, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hs hα).le)]
  congr 1
  field_simp [hs.ne', hα.ne']

/-- Convolution representation of `gaussianWeight t (WithLp.toLp 2 (A *ᵥ w'))` by an
isotropic Gaussian of parameter `α` when every singular value of `A` is at most `ξ` and
`ξ * α < t`. -/
theorem gaussianWeight_mulVec_conv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hpos : ∀ k : Fin d, 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k)
    {ξ α t : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (ht_gt : ξ * α < t)
    (hsv : ∀ k : Fin (Fintype.card (Fin d)),
      Cslib.ForMathlib.Matrix.singularValues A k ≤ ξ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self A
    let I₀ : ℝ := ∏ k : Fin d, t / √(hG.eigenvalues k)
    ∃ μ_Q : Measure (Fin d → ℝ), IsProbabilityMeasure μ_Q ∧
      ∀ w' : Fin d → ℝ,
        ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (A *ᵥ w')) / I₀) =
          ∫⁻ δ : Fin d → ℝ,
            ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - δ)) / α ^ d) ∂μ_Q := by
  intro hG I₀
  let Q : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary
  have hQ_mul : Q * Qᵀ = 1 := mul_eq_one_comm.mpr (eigenvectorUnitary_transpose_mul_self A)
  have ht : 0 < t := lt_trans (mul_pos hξ hα) ht_gt
  let t_k : Fin d → ℝ := fun k => t / √(hG.eigenvalues k)
  let s_k : Fin d → ℝ := fun k => √(t_k k ^ 2 - α ^ 2)
  have ht_k_gt (k : Fin d) : α < t_k k := by
    have _ : Nonempty (Fin d) := ⟨k⟩
    have heig : hG.eigenvalues k ≤ ξ ^ 2 := (hG.eigenvalues₀_antitone (Nat.zero_le _)).trans
      ((Cslib.ForMathlib.Matrix.singularValues_sq A ⟨0, Fintype.card_pos⟩).symm ▸
        pow_le_pow_left₀ (Cslib.ForMathlib.Matrix.singularValues_nonneg A _) (hsv _) 2)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (hpos k)), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hξ.le, heig⟩) hα.le).trans_lt ht_gt
  have hsub (k : Fin d) : 0 < t_k k ^ 2 - α ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hα.le (lt_trans hα (ht_k_gt k)).le).mpr (ht_k_gt k))
  have hs_k_pos (k : Fin d) : 0 < s_k k := Real.sqrt_pos.mpr (hsub k)
  let μ_prod : Measure (Fin d → ℝ) := Measure.pi fun k =>
    volume.withDensity fun x : ℝ => ENNReal.ofReal (gaussianWeight (s_k k) x / s_k k)
  have (k : Fin d) : IsProbabilityMeasure
      (volume.withDensity fun x : ℝ => ENNReal.ofReal (gaussianWeight (s_k k) x / s_k k)) := by
    simpa only [Module.finrank_self, pow_one] using
      ProbabilityTheory.isProbabilityMeasure_gaussianWeight (E := ℝ) (s_k k) (hs_k_pos k)
  have hQ_meas : Measurable (Q.mulVecLin : (Fin d → ℝ) → Fin d → ℝ) :=
    (LinearMap.continuous_on_pi Q.mulVecLin).measurable
  refine ⟨μ_prod.map Q.mulVecLin,
    (Measure.isProbabilityMeasure_map_iff hQ_meas.aemeasurable).mpr inferInstance, fun w' => ?_⟩
  let z : Fin d → ℝ := Qᵀ *ᵥ w'
  have hz : Q *ᵥ z = w' := by rw [Matrix.mulVec_mulVec, hQ_mul, Matrix.one_mulVec]
  have hm_int : Measurable fun y : Fin d → ℝ => ENNReal.ofReal
      (gaussianWeight α (WithLp.toLp 2 (w' - y)) / α ^ d) := ENNReal.measurable_ofReal.comp
    (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp ((PiLp.continuous_toLp 2
      _).measurable.comp (measurable_const.sub measurable_id))).div_const _)
  have hR (δ : Fin d → ℝ) :
      ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - Q.mulVecLin δ)) / α ^ d) =
        ∏ k : Fin d, ENNReal.ofReal (gaussianWeight α (z k - δ k) / α) := by
    have hnorm : ‖WithLp.toLp 2 (w' - Q.mulVecLin δ)‖ ^ 2 = ∑ k : Fin d, (z k - δ k) ^ 2 := by
      rw [show w' - Q.mulVecLin δ = Q *ᵥ (z - δ) by simp [Matrix.mulVec_sub, hz],
        norm_sq_mulVec_eq_dotProduct_transpose, eigenvectorUnitary_transpose_mul_self A,
        Matrix.one_mulVec]
      simp [dotProduct, sq]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ =>
        div_nonneg (ProbabilityTheory.gaussianWeight_pos α _).le hα.le,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    simp only [ProbabilityTheory.gaussianWeight, hnorm, Real.norm_eq_abs, sq_abs, ← Real.exp_sum,
      Finset.mul_sum, Finset.sum_div]
  rw [lintegral_map hm_int hQ_meas, funext hR,
    MeasureTheory.lintegral_fintype_prod_eq_prod
      (f := fun k x => ENNReal.ofReal (gaussianWeight α (z k - x) / α)) fun k =>
        ENNReal.measurable_ofReal.comp
          (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
            (measurable_const.sub measurable_id)).div_const _),
    show gaussianWeight t (WithLp.toLp 2 (A *ᵥ w')) / I₀ =
      ∏ k : Fin d, gaussianWeight (t_k k) (z k) / t_k k from by
      rw [← hz, gaussianWeight_mulVec_prod A hpos ht z, Finset.prod_div_distrib],
    ENNReal.ofReal_prod_of_nonneg fun k _ =>
      div_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le (lt_trans hα (ht_k_gt k)).le]
  refine Finset.prod_congr rfl fun k _ =>
    lintegral_normalized_gaussianWeight_conv (hs_k_pos k) hα (lt_trans hα (ht_k_gt k)) ?_ (z k)
  simpa only [s_k, Real.sq_sqrt (hsub k).le] using (sub_add_cancel (t_k k ^ 2) (α ^ 2)).symm

end Cslib.ForMathlib.ProbabilityTheory
