/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Quality
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch.Core
public import CslibFrontier.Foundations.MeasureTheory.Group.UnitAddCircle
public import CslibFrontier.Foundations.Probability.Gaussian.Wishart

import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Extended LWE Reduction Kernel

Defines the idealized (`noncomputable`) reduction Markov kernel `extLWERedKernel` toward `#16720`
(after [BrakerskiLangloisPeikertRegevStehle2013], Section 4.2, Lemma 4.7, pp. 15–16) together
with its measurability and probability-measure interface (`sigmaF`, `extLWERedBtilde`,
`extLWERedOut`, `extLWERedStep`, `extLWERedKernel`), separated from internal proof helpers.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.sigmaF`: covariance matrix for the continuous Gaussian
  perturbation `f`.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWERedBtilde`: lifted lattice target `U * b' + f`.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWERedOut`: reduction output map `(a, b mod q, hint)`.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWERedStep`,
  `Cslib.Crypto.LWE.ExtendedLWE.extLWERedKernel`: conditional discrete-Gaussian step and full
  reduction Markov kernel.

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.measurable_extLWERedStep`,
  `Cslib.Crypto.LWE.ExtendedLWE.measurable_extLWERedKernel`: measurability of the reduction step
  and kernel.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWERedKernel_bind_eq`: product-bind decomposition of
  `extLWERedKernel ∘ₘ μ`.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Lemma 4.7,
  pp. 15–16 of arXiv:1306.0281v1).
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.MeasureTheory
open Cslib.ForMathlib.ProbabilityTheory (gaussianVec)

namespace Cslib.Crypto.LWE.ExtendedLWE

public section

/-- Covariance matrix `(α ^ 2 / (2 * π)) • (ξ ^ 2 • I - U' * U'ᵀ)` for the continuous Gaussian
perturbation `f`. -/
@[expose] noncomputable def sigmaF {m : ℕ} (ξ α : ℝ)
    (U : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  (α ^ 2 / (2 * Real.pi)) •
    (ξ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) -
      ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) * ((dropFirstCol U).map (Int.cast : ℤ → ℝ))ᵀ)

/-- Shifted lattice target `U * b' + f` lifted into `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def extLWERedBtilde {m n q : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) (f : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i =>
    liftCircle ((∑ j : Fin m, (U i j) • (x_fe j).snd) + (f i : UnitAddCircle))

/-- Output map producing `(a, b mod q, hint)` from a sampled lattice point `y_shift`. -/
@[expose] noncomputable def extLWERedOut {m n : ℕ} (q : ℕ) (U : Matrix (Fin m) (Fin m) ℤ)
    (z : Fin m → ℤ) (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) (f : Fin m → ℝ)
    (y_shift : ↥(gridLattice m q)) :
    (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ :=
  (fun i => (∑ j : Fin m, (U i j : ZMod q) • (x_fe j).fst, gridMod q y_shift.val i),
    round ((q : ℝ) * ∑ i : Fin m,
      (y_shift.val i - (extLWERedBtilde U x_fe f) i + f i) * (z i : ℝ)))

private lemma measurable_extLWERedBtilde {m n q : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) :
    Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedBtilde U p.fst p.snd := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => liftCircle_measurable.comp (Measurable.add ?_ ?_))
  · exact Finset.measurable_sum Finset.univ fun j _ => (continuous_zsmul (U i j)).measurable.comp
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
  · exact QuotientAddGroup.continuous_mk.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_extLWERedOut_joint {m n : ℕ} (q : ℕ) [NeZero q]
    (U : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) (y : ↥(gridLattice m q)) :
    Measurable fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedOut q U z p.fst p.snd y := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable (fun a : Fin m → Fin n → ZMod q =>
        fun i => (∑ j, (U i j : ZMod q) • a j, gridMod q y.val i))).comp
      (measurable_pi_iff.mpr fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
  · refine measurable_round.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ => Measurable.mul
        (Measurable.add (Measurable.sub measurable_const
          ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable.comp
            (measurable_extLWERedBtilde U)))
          ((measurable_pi_apply i).comp measurable_snd)) measurable_const))

/-- Single-step discrete-Gaussian rounding kernel conditioned on perturbation `f`. -/
@[expose] noncomputable def extLWERedStep {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ)) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
      (extLWERedBtilde U p.fst p.snd)).toMeasure).map
    (extLWERedOut q U z p.fst p.snd)

/-- Measurability of `extLWERedStep` in the sample-perturbation pair `(x_fe, f)`. -/
lemma measurable_extLWERedStep {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable (extLWERedStep (n := n) q z U hs_p) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ) =>
      extLWERedStep q z U hs_p p S) =
      fun p => ∑' y : ↥(gridLattice m q),
        if extLWERedOut q U z p.fst p.snd y ∈ S then
          (ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
            (extLWERedBtilde U p.fst p.snd)) y else 0 := funext fun p => by
    rw [extLWERedStep, Measure.map_apply (measurable_of_countable _) hS,
      PMF.toMeasure_apply _ ((measurable_of_countable _) hS)]
    exact tsum_congr fun y => by simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.tsum fun y => Measurable.ite ((measurable_extLWERedOut_joint q U z y) hS) ?_
    measurable_const
  exact (Cslib.ForMathlib.ZLattice.measurable_discreteGaussian_apply (gridLattice m q) s_p
    hs_p y).comp (measurable_extLWERedBtilde U)

private instance isProbabilityMeasure_extLWERedStep {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (p : (Fin m → (Fin n → ZMod q) × UnitAddCircle) × (Fin m → ℝ)) :
    IsProbabilityMeasure (extLWERedStep q z U hs_p p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

/-- Reduction Markov kernel mapping first-is-errorless LWE samples `(a'_j, b'_j)_{j < m}` to
`extLWE` samples `(a_i, b_i)_{i < m}, hint` using quality-`ξ` unimodular basis `U` and hint `z`. -/
@[expose] noncomputable def extLWERedKernel {m n : ℕ} (q : ℕ) (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (gaussianVec (sigmaF ξ α U)).bind fun f => extLWERedStep q z U hs_p (x_fe, f)

/-- Measurability of `extLWERedKernel` in its input sample tuple `x_fe`. -/
lemma measurable_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p) :
    Measurable (extLWERedKernel (n := n) q z ξ α U hs_p) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hm := measurable_extLWERedStep (n := n) q z U hs_p
  have hcur : ∀ x_fe, extLWERedKernel q z ξ α U hs_p x_fe S =
      ∫⁻ f, extLWERedStep q z U hs_p (x_fe, f) S ∂gaussianVec (sigmaF ξ α U) := fun x_fe => by
    have hmf : Measurable fun f : Fin m → ℝ => extLWERedStep q z U hs_p (x_fe, f) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [extLWERedKernel, Measure.bind_apply hS hmf.aemeasurable]
  simp_rw [hcur]
  exact Measurable.lintegral_prod_right ((Measure.measurable_coe hS).comp hm)

instance instIsProbabilityMeasure_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (x_fe : Fin m → (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (extLWERedKernel q z ξ α U hs_p x_fe) := by
  refine ⟨?_⟩
  have hm : Measurable fun f : Fin m → ℝ => extLWERedStep q z U hs_p (x_fe, f) :=
    (measurable_extLWERedStep (n := n) q z U hs_p).comp (measurable_const.prodMk measurable_id)
  rw [extLWERedKernel, Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  simp

/-- Pushing any probability measure through `extLWERedKernel` yields a probability measure. -/
instance instIsProbabilityMeasure_bind_extLWERedKernel {m n : ℕ} (q : ℕ) [NeZero q]
    (z : Fin m → ℤ) (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (μ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure ((extLWERedKernel q z ξ α U hs_p) ∘ₘ μ) :=
  isProbabilityMeasure_bind (measurable_extLWERedKernel q z ξ α U hs_p).aemeasurable
    (.of_forall fun _ => inferInstance)

/-- Rewrites kernel composition `extLWERedKernel ∘ₘ μ` as a `bind` over `μ × gaussianVec`. -/
lemma extLWERedKernel_bind_eq {m n : ℕ} (q : ℕ) [NeZero q] (z : Fin m → ℤ)
    (ξ α : ℝ) {s_p : ℝ} (U : Matrix (Fin m) (Fin m) ℤ) (hs_p : 0 < s_p)
    (μ : Measure (Fin m → (Fin n → ZMod q) × UnitAddCircle)) :
    (extLWERedKernel q z ξ α U hs_p) ∘ₘ μ =
      (μ.prod (gaussianVec (sigmaF ξ α U))).bind (extLWERedStep q z U hs_p) := by
  ext S hS
  have hm_step := measurable_extLWERedStep (n := n) q z U hs_p
  rw [Measure.bind_apply hS (measurable_extLWERedKernel q z ξ α U hs_p).aemeasurable,
    Measure.bind_apply hS hm_step.aemeasurable,
    lintegral_prod (fun p => extLWERedStep q z U hs_p p S)
      ((Measure.measurable_coe hS).comp hm_step).aemeasurable]
  refine lintegral_congr fun x_fe => ?_
  have hmf : Measurable fun f : Fin m → ℝ => extLWERedStep q z U hs_p (x_fe, f) :=
    hm_step.comp (measurable_const.prodMk measurable_id)
  rw [extLWERedKernel, Measure.bind_apply hS hmf.aemeasurable]

end

end Cslib.Crypto.LWE.ExtendedLWE
