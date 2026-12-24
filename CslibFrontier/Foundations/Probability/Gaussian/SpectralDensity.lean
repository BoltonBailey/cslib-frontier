/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.ProcessIntegral
public import Mathlib.Analysis.Fourier.FourierTransform
import CslibFrontier.Foundations.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration

/-!
# Power spectral densities

A power spectral density of a process on the real line is a nonnegative, even and integrable
function whose inverse Fourier transform is the autocovariance function of the process. This file
expresses the covariance of two integrals of a process in terms of its power spectral
density, and shows that every such function is the power spectral density of a jointly measurable
Gaussian process.

For the existence proof, let `S` be the function. The inner products of the functions
`√(S f) * (cos (2 π f t) + sin (2 π f t))` of `f`, for two times `t`, are the values of the inverse
Fourier transform of `S`. The Hilbert space of these functions embeds isometrically in the closed
span of independent Gaussian variables, which gives the process. The process is uniformly
continuous in `L²`, so it is the limit of processes that are constant on short intervals, and the
limit superior of these is jointly measurable.

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.HasPowerSpectralDensity`: a function is a power spectral
  density of a process.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.HasPowerSpectralDensity.covariance_integral`: the covariance
  of two integrals of a process in terms of its power spectral density.
* `Cslib.ForMathlib.ProbabilityTheory.exists_hasPowerSpectralDensity`: every nonnegative, even and
  integrable function is the power spectral density of a jointly measurable centered Gaussian
  process.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Section 25.7, pp. 571-572: Definition 25.7.2 (power spectral density) and Proposition 25.7.3
  (existence); Section 25.12, Theorem 25.12.2,
  pp. 593-594 (covariance); Section 25.9, p. 577 (measurability).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped FourierTransform ComplexConjugate ENNReal Topology

namespace Cslib.ForMathlib.ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ → Ω → ℝ} {S s₁ s₂ : ℝ → ℝ}

/-- `S` is a power spectral density of the process `X`. The process is wide-sense stationary: its
values are square integrable, its mean is constant, and its autocovariance function depends only on
the time difference. The function `S` is nonnegative, even and integrable, and its inverse Fourier
transform is the autocovariance function. -/
structure HasPowerSpectralDensity (X : ℝ → Ω → ℝ) (S : ℝ → ℝ) (P : Measure Ω) : Prop where
  /-- The values of the process are square integrable. -/
  memLp : ∀ t, MemLp (X t) 2 P
  /-- The mean is constant. -/
  integral_eq : ∀ t u, ∫ ω, X t ω ∂P = ∫ ω, X u ω ∂P
  /-- The density is nonnegative. -/
  nonneg : ∀ f, 0 ≤ S f
  /-- The density is even. -/
  even : S.Even
  /-- The density is integrable. -/
  integrable : Integrable S
  /-- The autocovariance function is the inverse Fourier transform of the density. -/
  covariance_eq : ∀ t u, (cov[X t, X u; P] : ℂ) = 𝓕⁻ (fun f => (S f : ℂ)) (t - u)

private theorem fourierInv_ofReal (s : ℝ → ℝ) (f : ℝ) :
    𝓕⁻ (fun t => (s t : ℂ)) f = conj (𝓕 (fun t => (s t : ℂ)) f) := by
  rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
  congr 1 with t
  simp [Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_conj, Complex.conj_ofNat]

/-- The second moment of a process with a power spectral density does not depend on the time. -/
theorem HasPowerSpectralDensity.integral_sq_eq [IsProbabilityMeasure P]
    (hS : HasPowerSpectralDensity X S P) (t u : ℝ) :
    ∫ ω, X t ω ^ 2 ∂P = ∫ ω, X u ω ^ 2 ∂P := by
  have h : cov[X t, X t; P] = cov[X u, X u; P] := by
    apply Complex.ofReal_injective
    rw [hS.covariance_eq, hS.covariance_eq, sub_self, sub_self]
  rw [covariance_eq_sub (hS.memLp t) (hS.memLp t), covariance_eq_sub (hS.memLp u) (hS.memLp u),
    hS.integral_eq t u] at h
  simpa [sq] using h

/-- The covariance of two integrals of a jointly measurable process with a power spectral
density. -/
theorem HasPowerSpectralDensity.covariance_integral [IsProbabilityMeasure P]
    (hS : HasPowerSpectralDensity X S P) (hm : Measurable (uncurry X))
    (hs₁ : Integrable s₁) (hs₂ : Integrable s₂) :
    (cov[fun ω => ∫ t, s₁ t * X t ω, fun ω => ∫ t, s₂ t * X t ω; P] : ℂ) =
      ∫ f, S f * 𝓕 (fun t => (s₁ t : ℂ)) f * conj (𝓕 (fun t => (s₂ t : ℂ)) f) := by
  rw [covariance_integral_process hS.memLp hm (fun t => (hS.integral_sq_eq t 0).le) hs₁ hs₂,
    ← Complex.conj_ofReal, ← integral_complex_ofReal]
  have hint : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      ((s₁ p.1.1 : ℂ) * s₂ p.1.2) * (S p.2 : ℂ) * (𝐞 (p.2 * (p.1.1 - p.1.2)) : ℂ))
      ((volume.prod volume).prod volume) := by
    refine ((hs₁.ofReal (𝕜 := ℂ)).mul_prod (hs₂.ofReal (𝕜 := ℂ)) |>.mul_prod
      (hS.integrable.ofReal (𝕜 := ℂ))).mul_bdd (c := 1) ?_ (.of_forall fun p => by simp)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  calc
    _ = conj (∫ p : ℝ × ℝ, ∫ f, ((s₁ p.1 : ℂ) * s₂ p.2) * (S f : ℂ) *
          (𝐞 (f * (p.1 - p.2)) : ℂ)) := by
      congr 2 with p
      push_cast
      rw [hS.covariance_eq, Real.fourierInv_eq, ← integral_const_mul]
      congr 1 with f
      simp only [Circle.smul_def, smul_eq_mul]
      rw [show inner ℝ f (p.1 - p.2) = f * (p.1 - p.2) by simp [mul_comm]]
      ring
    _ = conj (∫ f, (S f : ℂ) * (𝓕⁻ (fun t => (s₁ t : ℂ)) f * 𝓕 (fun t => (s₂ t : ℂ)) f)) := by
      rw [integral_integral_swap hint]
      congr 2 with f
      rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_prod_mul, ← integral_const_mul]
      congr 1 with p
      simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      rw [show (2 * Real.pi * (f * (p.1 - p.2)) : ℝ) = 2 * Real.pi * (p.1 * f) +
        2 * Real.pi * -(p.2 * f) by ring]
      push_cast
      rw [add_mul, Complex.exp_add]
      simp [mul_comm]
      ring
    _ = _ := by
      rw [← integral_conj]
      congr 1 with f
      simp [fourierInv_ofReal, mul_assoc]

/-! ### Existence -/

/-- Every real Hilbert space embeds isometrically in a space of centered Gaussian variables. -/
private theorem exists_gaussian_isometry (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (J : H →ₗᵢ[ℝ] Lp ℝ 2 P),
      IsGaussianProcess (fun v => J v) P ∧ ∀ v, ∫ ω, J v ω ∂P = 0 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨Ω, _, P, ξ, -, hξ, hind, _⟩ := exists_iid w (gaussianReal 0 1)
  have hg (i : w) : HasGaussianLaw (ξ i) P := (hξ i).hasGaussianLaw
  have h₂ (i : w) : MemLp (ξ i) 2 P := (hg i).memLp_two
  have hmean (i : w) : ∫ ω, ξ i ω ∂P = 0 := by
    rw [(hξ i).integral_eq, integral_id_gaussianReal]
  have hproc : IsGaussianProcess ξ P :=
    ⟨fun I => iIndepFun.hasGaussianLaw (fun i : I => hg i) (hind.precomp Subtype.coe_injective)⟩
  have hinner (i j : w) :
      inner ℝ ((h₂ i).toLp : Lp ℝ 2 P) (h₂ j).toLp = ∫ ω, ξ i ω * ξ j ω ∂P := by
    simpa only [conj_trivial] using MeasureTheory.L2.inner_toLp_toLp (h₂ i) (h₂ j)
  have ho : Orthonormal ℝ fun i => ((h₂ i).toLp : Lp ℝ 2 P) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    split_ifs with hij
    · subst hij
      have h := (hξ i).variance_eq
      rw [variance_eq_sub (h₂ i), hmean, variance_id_gaussianReal] at h
      simpa [sq] using h
    · rw [IndepFun.integral_fun_mul_eq_mul_integral (hind.indepFun hij)
        (h₂ i).aestronglyMeasurable (h₂ j).aestronglyMeasurable, hmean, zero_mul]
  let J : H →ₗᵢ[ℝ] Lp ℝ 2 P :=
    ho.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hJ (v : H) : J v ∈
      (Submodule.span ℝ (range fun i => ((h₂ i).toLp : Lp ℝ 2 P))).topologicalClosure := by
    have h : J v ∈ LinearMap.range ho.orthogonalFamily.linearIsometry.toLinearMap := ⟨b.repr v, rfl⟩
    rw [ho.orthogonalFamily.range_linearIsometry] at h
    refine Submodule.topologicalClosure_mono (iSup_le fun i => ?_) h
    rintro _ ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Ω, _, P, J, IsGaussianProcess.of_mem_closure_span hproc (fun v => Lp.memLp (J v))
    (by simpa using hJ), fun v => ?_⟩
  have hone : (memLp_const (1 : ℝ)).toLp _ ∈
      (Submodule.span ℝ (range fun i => ((h₂ i).toLp : Lp ℝ 2 P))).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      refine (MeasureTheory.L2.inner_toLp_toLp (h₂ i) (memLp_const 1)).trans ?_
      simpa only [conj_trivial, mul_one] using hmean i
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  have h := MeasureTheory.L2.inner_toLp_toLp (Lp.memLp (J v)) (memLp_const (1 : ℝ))
  rw [Lp.toLp_coeFn, Submodule.inner_right_of_mem_orthogonal (hJ v) hone] at h
  simpa only [conj_trivial, mul_one] using h.symm

/-- A uniformly continuous path in `L²` has a jointly measurable version. -/
private theorem exists_measurable_version {Y : ℝ → Lp ℝ 2 P} (hY : UniformContinuous Y) :
    ∃ X : ℝ → Ω → ℝ, Measurable (uncurry X) ∧ ∀ t, X t =ᵐ[P] Y t := by
  have hδ (n : ℕ) : ∃ δ > 0, ∀ t u, dist t u < δ → dist (Y t) (Y u) < (1 / 2) ^ n :=
    let ⟨δ, h₀, h⟩ := Metric.uniformContinuous_iff.1 hY ((1 / 2) ^ n) (by positivity)
    ⟨δ, h₀, fun _ _ ht => h ht⟩
  choose δ hδ₀ hδ using hδ
  let g (n : ℕ) (t : ℝ) : ℝ := ⌊t / (δ n / 2)⌋ * (δ n / 2)
  have hg (n : ℕ) (t : ℝ) : dist (Y (g n t)) (Y t) < (1 / 2) ^ n := by
    have h₀ := hδ₀ n
    have h₁ := Int.floor_le (t / (δ n / 2))
    have h₂ := Int.lt_floor_add_one (t / (δ n / 2))
    rw [le_div_iff₀ (by positivity)] at h₁
    rw [div_lt_iff₀ (by positivity)] at h₂
    refine hδ n _ _ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> simp only [g] <;> linarith
  refine ⟨fun t ω => limsup (fun n => Y (g n t) ω) atTop, ?_, fun t => ?_⟩
  · refine Measurable.limsup fun n => ?_
    have h : Measurable fun p : ℤ × Ω => Y (p.1 * (δ n / 2)) p.2 :=
      measurable_from_prod_countable_right fun k =>
        (Lp.stronglyMeasurable (Y (k * (δ n / 2)))).measurable
    exact h.comp ((Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk measurable_snd)
  · have hsum : ∑' n, ∫⁻ ω, ‖Y (g n t) ω - Y t ω‖ₑ ^ 2 ∂P ≠ ∞ := by
      have hn (n : ℕ) : ∫⁻ ω, ‖Y (g n t) ω - Y t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((1 / 4) ^ n) := by
        have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2)
          (f := ⇑(Y (g n t)) - ⇑(Y t)) (by simp)
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
        simp only [Pi.sub_apply, NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
        rw [← h, ← Lp.edist_def, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ dist_nonneg (hg n t).le 2).trans_eq ?_)
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hn)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    rw [← lintegral_tsum fun n => by fun_prop] at hsum
    filter_upwards [ae_lt_top' (by fun_prop) hsum] with ω hω
    refine Tendsto.limsup_eq ?_
    have h := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h'.sqrt

private theorem integrable_mul_cos (hi : Integrable S) (t : ℝ) :
    Integrable fun f => S f * Real.cos (2 * Real.pi * f * t) :=
  hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun f => Real.abs_cos_le_one _)

private theorem integrable_mul_sin (hi : Integrable S) (t : ℝ) :
    Integrable fun f => S f * Real.sin (2 * Real.pi * f * t) :=
  hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun f => Real.abs_sin_le_one _)

private theorem integral_mul_sin (he : S.Even) (t : ℝ) :
    ∫ f, S f * Real.sin (2 * Real.pi * f * t) = 0 := by
  have h := integral_neg_eq_self (fun f => S f * Real.sin (2 * Real.pi * f * t)) volume
  simp only [he _, mul_neg, neg_mul, Real.sin_neg, integral_neg] at h
  linarith

private theorem fourierInv_eq_integral_cos (he : S.Even) (hi : Integrable S) (t : ℝ) :
    𝓕⁻ (fun f => (S f : ℂ)) t = ((∫ f, S f * Real.cos (2 * Real.pi * f * t) : ℝ) : ℂ) := by
  have h : 𝓕⁻ (fun f => (S f : ℂ)) t = ∫ f, (((S f * Real.cos (2 * Real.pi * f * t) : ℝ) : ℂ) +
      ((S f * Real.sin (2 * Real.pi * f * t) : ℝ) : ℂ) * Complex.I) := by
    rw [Real.fourierInv_eq]
    congr 1 with f
    rw [Circle.smul_def, Real.fourierChar_apply, Complex.exp_mul_I, smul_eq_mul]
    rw [show 2 * Real.pi * inner ℝ f t = 2 * Real.pi * f * t by simp; ring]
    push_cast
    ring
  rw [h, integral_add (integrable_mul_cos hi t).ofReal
    ((integrable_mul_sin hi t).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_mul_sin he]
  simp

/-- The process is the image of `√(S f) * (cos (2 π f t) + sin (2 π f t))`, as a path in `L²`. -/
private theorem exists_path (h₀ : ∀ f, 0 ≤ S f) (he : S.Even) (hi : Integrable S) :
    ∃ v : ℝ → Lp ℝ 2 (volume : Measure ℝ), UniformContinuous v ∧
      ∀ t u, inner ℝ (v t) (v u) = ∫ f, S f * Real.cos (2 * Real.pi * f * (t - u)) := by
  let g (t f : ℝ) : ℝ := √(S f) * (Real.cos (2 * Real.pi * f * t) + Real.sin (2 * Real.pi * f * t))
  have hprod (t u f : ℝ) : g t f * g u f = S f * Real.cos (2 * Real.pi * f * (t - u)) +
      S f * Real.sin (2 * Real.pi * f * (t + u)) := by
    simp only [g]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (h₀ f), mul_sub, mul_add _ t, Real.cos_sub,
      Real.sin_add]
    ring
  have hg (t : ℝ) : MemLp (g t) 2 := by
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · refine ((integrable_mul_cos hi (t - t)).add (integrable_mul_sin hi (t + t))).congr
        (.of_forall fun f => ?_)
      change _ + _ = g t f ^ 2
      rw [sq, hprod]
  have hinner (t u : ℝ) : inner ℝ ((hg t).toLp : Lp ℝ 2 (volume : Measure ℝ)) (hg u).toLp =
      ∫ f, S f * Real.cos (2 * Real.pi * f * (t - u)) := by
    rw [MeasureTheory.L2.inner_toLp_toLp]
    simp only [conj_trivial, hprod]
    rw [integral_add (integrable_mul_cos hi _) (integrable_mul_sin hi _), integral_mul_sin he,
      add_zero]
  refine ⟨fun t => (hg t).toLp, ?_, hinner⟩
  let R (τ : ℝ) : ℝ := ∫ f, S f * Real.cos (2 * Real.pi * f * τ)
  have hR : Continuous R := by
    refine continuous_of_dominated (bound := fun f => |S f|)
      (fun τ => (integrable_mul_cos hi τ).aestronglyMeasurable)
      (fun τ => .of_forall fun f => ?_) hi.abs (.of_forall fun f => by fun_prop)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hR 0 (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ, fun t u htu => ?_⟩
  have h' := h (t - u) (by simpa [Real.dist_eq] using htu)
  rw [Real.dist_eq, abs_lt] at h'
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hinner, hinner, hinner, sub_self, sub_self]
  change R 0 - 2 * R (t - u) + R 0 < _
  linarith

/-- **Existence of Gaussian processes with a given power spectral density.** Every nonnegative, even
and integrable function is the power spectral density of a jointly measurable centered Gaussian
process. Such a process is stationary in law, which is not stated here. -/
theorem exists_hasPowerSpectralDensity (h₀ : ∀ f, 0 ≤ S f) (he : S.Even) (hi : Integrable S) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsGaussianProcess X P ∧ Measurable (uncurry X) ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧
        HasPowerSpectralDensity X S P := by
  obtain ⟨v, hv, hinner⟩ := exists_path h₀ he hi
  obtain ⟨Ω, _, P, J, hJ, hmean⟩ := exists_gaussian_isometry (Lp ℝ 2 (volume : Measure ℝ))
  obtain ⟨X, hX, hXJ⟩ := exists_measurable_version (J.isometry.uniformContinuous.comp hv)
  have hm (t : ℝ) : ∫ ω, X t ω ∂P = 0 := (integral_congr_ae (hXJ t)).trans (hmean _)
  have hG : IsGaussianProcess X P := (hJ.comp_right v).congr fun t => (hXJ t).symm
  have h₂ (t : ℝ) : MemLp (X t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  have hL (t : ℝ) : (h₂ t).toLp = J (v t) := Lp.ext ((h₂ t).coeFn_toLp.trans (hXJ t))
  refine ⟨Ω, _, P, X, hG, hX, hm, h₂, fun t u => by rw [hm, hm], h₀, he, hi, fun t u => ?_⟩
  rw [fourierInv_eq_integral_cos he hi, ← hinner, ← J.inner_map_map, ← hL, ← hL,
    MeasureTheory.L2.inner_toLp_toLp, covariance]
  simp [hm]

end Cslib.ForMathlib.ProbabilityTheory
