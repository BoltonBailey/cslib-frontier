/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
import CslibFrontier.Foundations.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Integrals of Gaussian processes

Let `X` be a jointly measurable Gaussian process with bounded second moments, and let `s` be an
integrable weight. The integral of `s t * X t` over `t` is a random variable. This file shows that
such integrals are jointly Gaussian, also together with the values of the process. It also computes
their means and covariances, for processes that need not be Gaussian. The index `t` ranges over any
space with an s-finite measure.

The proof is about the closed span of the process in `L²`. The integral is orthogonal to everything
that is orthogonal to the process, so it is in the closed span. All elements of the closed span are
Gaussian, because the Gaussian random variables form a closed subset of `L²`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.IsGaussianProcess.of_mem_closure_span`: random variables in
  the closed span of a Gaussian process in `L²` form a Gaussian process.
* `Cslib.ForMathlib.ProbabilityTheory.IsGaussianProcess.sumElim_integral`: the values and the
  integrals of a Gaussian process form a Gaussian process.
* `Cslib.ForMathlib.ProbabilityTheory.ae_integrable_mul_process`: the integrals exist almost
  surely.
* `Cslib.ForMathlib.ProbabilityTheory.integral_integral_process`: the mean of an integral.
* `Cslib.ForMathlib.ProbabilityTheory.covariance_integral_process`: the covariance of two
  integrals.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Theorem 25.12.1, p. 591, for stationary processes on the real line.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace Cslib.ForMathlib.ProbabilityTheory

variable {Ω T ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}

private theorem charFun_map_eq_integral {Y : Ω → ℝ} (hY : AEMeasurable Y P) (t : ℝ) :
    charFun (P.map Y) t = ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map hY (by fun_prop)]

/-- The Gaussian random variables form a closed subset of `L²`. -/
private theorem isClosed_hasGaussianLaw [IsProbabilityMeasure P] :
    IsClosed {f : Lp ℝ 2 P | HasGaussianLaw f P} := by
  have key (f : Lp ℝ 2 P) : HasGaussianLaw f P ↔ ∀ t : ℝ,
      ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P =
        Complex.exp (((t * ∫ ω, f ω ∂P : ℝ) : ℂ) * Complex.I -
          ((t ^ 2 * (‖f‖ ^ 2 - (∫ ω, f ω ∂P) ^ 2) : ℝ) : ℂ) / 2) := by
    have hf := (Lp.memLp f)
    have hv : Var[f; P] = ‖f‖ ^ 2 - (∫ ω, f ω ∂P) ^ 2 := by
      rw [variance_eq_sub hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp [sq]
    rw [hasGaussianLaw_iff_charFun_map_eq hf.aestronglyMeasurable.aemeasurable]
    refine forall_congr' fun t => ?_
    rw [charFun_map_eq_integral hf.aestronglyMeasurable.aemeasurable, ← hv]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm _ t]
    rw [variance_const_mul, integral_const_mul]
  have hmean : Continuous fun f : Lp ℝ 2 P => ∫ ω, f ω ∂P := by
    have h (f : Lp ℝ 2 P) : ∫ ω, f ω ∂P = inner ℝ ((memLp_const (1 : ℝ)).toLp _ : Lp ℝ 2 P) f := by
      simpa only [Lp.toLp_coeFn, map_one, one_mul] using
        (MeasureTheory.L2.inner_toLp_toLp (memLp_const (1 : ℝ)) (Lp.memLp f)).symm
    simp only [h]
    fun_prop
  have hchar (t : ℝ) : Continuous fun f : Lp ℝ 2 P =>
      ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P := by
    refine continuous_iff_seqContinuous.2 fun u f hu => ?_
    have h := TendstoInMeasure.tendstoInDistribution (tendstoInMeasure_of_tendsto_Lp hu)
      fun n => (Lp.aestronglyMeasurable (u n)).aemeasurable
    simpa only [charFun_map_eq_integral (Lp.aestronglyMeasurable _).aemeasurable,
      Function.comp_def] using h.tendsto_charFun t
  simp only [key, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq (hchar t) (by fun_prop)

private theorem coeFn_sum_smul_toLp {κ : Type*} {Z : κ → Ω → ℝ} (hZ : ∀ k, MemLp (Z k) 2 P)
    (J : Finset κ) (c : κ → ℝ) :
    (∑ k ∈ J, c k • (hZ k).toLp : Lp ℝ 2 P) =ᵐ[P] fun ω => ∑ k ∈ J, c k * Z k ω := by
  filter_upwards [Lp.coeFn_fun_finsetSum J fun k => c k • (hZ k).toLp,
    (Finset.eventually_all J).2 fun k _ => (Lp.coeFn_smul (c k) (hZ k).toLp).and (hZ k).coeFn_toLp]
    with ω h h'
  rw [h]
  exact Finset.sum_congr rfl fun k hk => by simp [(h' k hk).1, (h' k hk).2]

/-- Random variables in the closed linear span of a Gaussian process in `L²` form a Gaussian
process. -/
theorem IsGaussianProcess.of_mem_closure_span (hX : IsGaussianProcess X P)
    {Y : ι → Ω → ℝ} (hY₂ : ∀ i, MemLp (Y i) 2 P)
    (hY : ∀ i, (hY₂ i).toLp ∈ (Submodule.span ℝ
      (range fun t => (hX.hasGaussianLaw_eval t).memLp_two.toLp)).topologicalClosure) :
    IsGaussianProcess Y P where
  hasGaussianLaw I := by
    classical
    have := hX.isProbabilityMeasure
    have hG : ∀ f ∈ (Submodule.span ℝ
        (range fun t => (hX.hasGaussianLaw_eval t).memLp_two.toLp)).topologicalClosure,
        HasGaussianLaw f P := by
      refine fun f hf => closure_minimal (fun g hg => ?_) isClosed_hasGaussianLaw hf
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
      refine ((hX.comp_left fun t => c t • ContinuousLinearMap.id ℝ ℝ).hasGaussianLaw_fun_sum
        (I := c.support)).congr ?_
      refine .trans (.of_forall fun ω => ?_) (coeFn_sum_smul_toLp _ c.support c).symm
      simp
    have hm : AEMeasurable (fun ω => I.restrict (Y · ω)) P :=
      .of_eval fun i => (hY₂ i).aestronglyMeasurable.aemeasurable
    refine ⟨hm, ⟨fun L => ?_⟩⟩
    have hL : HasGaussianLaw (fun ω => L (I.restrict (Y · ω))) P := by
      refine (hG _ (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
        Submodule.smul_mem _ (L fun j => if i = j then 1 else 0) (hY i))).congr ?_
      refine (coeFn_sum_smul_toLp (fun i : I => hY₂ i) _ _).trans (.of_forall fun ω => ?_)
      refine Eq.trans ?_ (L.toLinearMap.pi_apply_eq_sum_univ _).symm
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm,
      integral_map hm (by fun_prop), variance_map (by fun_prop) hm]
    exact hL.map_eq_gaussianReal

variable [MeasurableSpace T] {μ : Measure T}

private theorem integrable_mul_uncurry {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite P] {w : α → ℝ} {F : α → Ω → ℝ} {C : ℝ} (hw : Integrable w ν)
    (hF : AEStronglyMeasurable (uncurry F) (ν.prod P)) (hi : ∀ a, Integrable (F a) P)
    (hC : ∀ a, ∫ ω, |F a ω| ∂P ≤ C) :
    Integrable (fun p : α × Ω => w p.1 * F p.1 p.2) (ν.prod P) := by
  have hm : AEStronglyMeasurable (fun p : α × Ω => w p.1 * F p.1 p.2) (ν.prod P) :=
    hw.aestronglyMeasurable.comp_fst.mul hF
  refine (integrable_prod_iff hm).2 ⟨.of_forall fun a => (hi a).const_mul (w a), ?_⟩
  refine (hw.norm.mul_const C).mono' hm.norm.integral_prod_right' (.of_forall fun a => ?_)
  simp only [norm_mul, integral_const_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (a := ∫ ω, |F a ω| ∂P) (integral_nonneg fun ω => abs_nonneg _), abs_abs]
  exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg _)

variable {C : ℝ} {s s₁ s₂ : T → ℝ}

/-- The integral of a process with bounded first absolute moments against an integrable weight
exists almost surely. -/
theorem ae_integrable_mul_process [SFinite P] [SFinite μ]
    (hm : AEStronglyMeasurable (uncurry X) (μ.prod P)) (hX : ∀ t, Integrable (X t) P)
    (hC : ∀ t, ∫ ω, |X t ω| ∂P ≤ C) (hs : Integrable s μ) :
    ∀ᵐ ω ∂P, Integrable (fun t => s t * X t ω) μ :=
  (integrable_mul_uncurry hs hm hX hC).prod_left_ae

private theorem integral_abs_mul_le {Y Z : Ω → ℝ} (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) {A B : ℝ}
    (hA : ∫ ω, Y ω ^ 2 ∂P ≤ A) (hB : ∫ ω, Z ω ^ 2 ∂P ≤ B) :
    ∫ ω, |Y ω * Z ω| ∂P ≤ (A + B) / 2 := by
  calc
    _ ≤ ∫ ω, (Y ω ^ 2 + Z ω ^ 2) / 2 ∂P := by
      refine integral_mono (hY.integrable_mul hZ).abs
        ((hY.integrable_sq.add hZ.integrable_sq).div_const 2) fun ω => ?_
      change |Y ω * Z ω| ≤ (Y ω ^ 2 + Z ω ^ 2) / 2
      rw [abs_mul, ← sq_abs (Y ω), ← sq_abs (Z ω)]
      nlinarith [sq_nonneg (|Y ω| - |Z ω|)]
    _ ≤ _ := by
      rw [integral_div, integral_add hY.integrable_sq hZ.integrable_sq]
      linarith

section

variable [IsFiniteMeasure P] (hm : Measurable (uncurry X))
  (hX₂ : ∀ t, MemLp (X t) 2 P) (hC : ∀ t, ∫ ω, X t ω ^ 2 ∂P ≤ C)

include hm hX₂ hC

private theorem integrable_weight_mul (hs : Integrable s μ) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun p : T × Ω => s p.1 * (X p.1 p.2 * Z p.2)) (μ.prod P) :=
  integrable_mul_uncurry (F := fun t ω => X t ω * Z ω) hs
    (hm.aestronglyMeasurable.mul hZ.aestronglyMeasurable.comp_snd)
    (fun t => (hX₂ t).integrable_mul hZ) fun t => integral_abs_mul_le (hX₂ t) hZ (hC t) le_rfl

private theorem integrable_weight_mul_mul (hs₁ : Integrable s₁ μ) (hs₂ : Integrable s₂ μ) :
    Integrable (fun p : (T × T) × Ω => s₁ p.1.1 * s₂ p.1.2 * (X p.1.1 p.2 * X p.1.2 p.2))
      ((μ.prod μ).prod P) := by
  refine integrable_mul_uncurry (w := fun p : T × T => s₁ p.1 * s₂ p.2)
    (F := fun p ω => X p.1 ω * X p.2 ω) (hs₁.mul_prod hs₂) (Measurable.aestronglyMeasurable ?_)
    (fun p => (hX₂ p.1).integrable_mul (hX₂ p.2))
    fun p => integral_abs_mul_le (hX₂ p.1) (hX₂ p.2) (hC p.1) (hC p.2)
  exact (hm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hm.comp (measurable_fst.snd.prodMk measurable_snd))

variable [SFinite μ]

private theorem memLp_integral (hs : Integrable s μ) :
    MemLp (fun ω => ∫ t, s t * X t ω ∂μ) 2 P := by
  have h₁ := (integrable_weight_mul hm hX₂ hC hs (memLp_const 1)).integral_prod_right
  have h₂ := (integrable_weight_mul_mul hm hX₂ hC hs hs).integral_prod_right
  refine (memLp_two_iff_integrable_sq (by simpa using h₁.aestronglyMeasurable)).2 ?_
  refine h₂.congr (.of_forall fun ω => ?_)
  simp only [mul_mul_mul_comm, sq]
  exact integral_prod_mul (fun t => s t * X t ω) fun t => s t * X t ω

private theorem integral_integral_mul (hs : Integrable s μ) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (∫ t, s t * X t ω ∂μ) * Z ω ∂P = ∫ t, s t * ∫ ω, X t ω * Z ω ∂P ∂μ := by
  simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
  exact (integral_integral_swap (integrable_weight_mul hm hX₂ hC hs hZ)).symm

end

/-- **Integrals of a Gaussian process are jointly Gaussian.** The values of a jointly measurable
Gaussian process with bounded second moments, together with its integrals against integrable
weights, form a Gaussian process. The bound is a sufficient condition for the integrals to be square
integrable. -/
theorem IsGaussianProcess.sumElim_integral [SFinite μ] (hX : IsGaussianProcess X P)
    (hm : Measurable (uncurry X)) (hC : ∀ t, ∫ ω, X t ω ^ 2 ∂P ≤ C) {s : ι → T → ℝ}
    (hs : ∀ i, Integrable (s i) μ) :
    IsGaussianProcess (Sum.elim X fun i ω => ∫ t, s i t * X t ω ∂μ) P := by
  have := hX.isProbabilityMeasure
  have hX₂ (t : T) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  refine IsGaussianProcess.of_mem_closure_span hX
    (Sum.rec hX₂ fun i => memLp_integral hm hX₂ hC (hs i)) ?_
  rintro (t | i)
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, rfl⟩)
  · rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro z hz
    have hz' (t : T) : ∫ ω, X t ω * z ω ∂P = 0 := by
      have h := MeasureTheory.L2.inner_toLp_toLp (Lp.memLp z) (hX₂ t)
      rw [Lp.toLp_coeFn,
        (Submodule.mem_orthogonal' _ _).1 hz _ (Submodule.subset_span ⟨t, rfl⟩)] at h
      simpa only [conj_trivial, mul_comm] using h.symm
    have h := MeasureTheory.L2.inner_toLp_toLp (Lp.memLp z) (memLp_integral hm hX₂ hC (hs i))
    rw [Lp.toLp_coeFn] at h
    refine h.trans ?_
    simp only [conj_trivial, mul_comm (z _), integral_integral_mul hm hX₂ hC (hs i) (Lp.memLp z),
      hz', mul_zero, integral_zero]

/-- The mean of an integral of a process. -/
theorem integral_integral_process [SFinite μ] [IsFiniteMeasure P]
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hm : Measurable (uncurry X))
    (hC : ∀ t, ∫ ω, X t ω ^ 2 ∂P ≤ C) (hs : Integrable s μ) :
    ∫ ω, ∫ t, s t * X t ω ∂μ ∂P = ∫ t, s t * ∫ ω, X t ω ∂P ∂μ := by
  simpa using integral_integral_mul hm hX₂ hC hs (memLp_const 1)

/-- The covariance of two integrals of a process. -/
theorem covariance_integral_process [SFinite μ] [IsProbabilityMeasure P]
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hm : Measurable (uncurry X))
    (hC : ∀ t, ∫ ω, X t ω ^ 2 ∂P ≤ C) (hs₁ : Integrable s₁ μ)
    (hs₂ : Integrable s₂ μ) :
    cov[fun ω => ∫ t, s₁ t * X t ω ∂μ, fun ω => ∫ t, s₂ t * X t ω ∂μ; P] =
      ∫ p : T × T, s₁ p.1 * s₂ p.2 * cov[X p.1, X p.2; P] ∂μ.prod μ := by
  have h₂ := integrable_weight_mul_mul hm hX₂ hC hs₁ hs₂
  have hmean {s : T → ℝ} (hs : Integrable s μ) : Integrable (fun t => s t * ∫ ω, X t ω ∂P) μ := by
    simpa [integral_const_mul] using
      (integrable_weight_mul hm hX₂ hC hs (memLp_const 1)).integral_prod_left
  rw [covariance_eq_sub (memLp_integral hm hX₂ hC hs₁) (memLp_integral hm hX₂ hC hs₂),
    integral_integral_process hX₂ hm hC hs₁, integral_integral_process hX₂ hm hC hs₂,
    ← integral_prod_mul]
  have hprod : ∫ ω, (∫ t, s₁ t * X t ω ∂μ) * ∫ t, s₂ t * X t ω ∂μ ∂P =
      ∫ p : T × T, s₁ p.1 * s₂ p.2 * ∫ ω, X p.1 ω * X p.2 ω ∂P ∂μ.prod μ := by
    simp only [← integral_const_mul]
    have swap := integral_integral_swap (μ := μ.prod μ) (ν := P)
      (f := fun (p : T × T) ω => s₁ p.1 * s₂ p.2 * (X p.1 ω * X p.2 ω)) h₂
    refine Eq.trans ?_ swap.symm
    congr 1 with ω
    simp only [mul_mul_mul_comm (s₁ _)]
    rw [integral_const_mul]
    exact (integral_prod_mul (fun t => s₁ t * X t ω) fun t => s₂ t * X t ω).symm
  have hi : Integrable (fun p : T × T => s₁ p.1 * s₂ p.2 * ∫ ω, X p.1 ω * X p.2 ω ∂P)
      (μ.prod μ) := by
    simpa [integral_const_mul] using h₂.integral_prod_left
  change ∫ ω, (∫ t, s₁ t * X t ω ∂μ) * ∫ t, s₂ t * X t ω ∂μ ∂P - _ = _
  rw [hprod, ← integral_sub hi ((hmean hs₁).mul_prod (hmean hs₂))]
  congr 1 with p
  rw [covariance_eq_sub (hX₂ p.1) (hX₂ p.2)]
  simp only [Pi.mul_apply]
  ring

end Cslib.ForMathlib.ProbabilityTheory
