/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of Laplace transforms and transfer functions)

import CslibFrontier.Foundations.Analysis.LaplaceTransform.Uniqueness
import CslibFrontier.Foundations.Analysis.ODE.LaplaceImpulseResponse
import CslibFrontierTests.TransferFunction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # Tests for Laplace transforms of LTI responses

Checks structural boundary cases via public statements:
* Repeated pole at `-1` (`meromorphicOrderAt < 0` despite junk inverse value `0`).
* Hidden unstable mode (`hidden`): eigenvalue `1` is not a pole, and the impulse-response
  transform converges on `re s > -1` despite `exp t` state growth.
* Unit step `StieltjesFunction`: its measure is `δ₀`, counting the atom at `0` (`ℒ[δ₀] = 1`).
* Pure gain `y = 2 u`: measure transform is `2` while function kernel transform is `0 = H - D`.
* Lerch uniqueness: `exp (-t) ∗ exp (-t) = t exp (-t)` a.e., and two distinct RC realizations
  with identical transfer functions share identical impulse and zero-state responses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LaplaceTransform

open Set Matrix NormedSpace LTISystem CslibFrontierTests.TransferFunction Filter Topology
  MeasureTheory Cslib.ForMathlib.LaplaceTransform

private theorem laplace_exp_neg {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t : ℝ => Complex.exp (-t)) s = 1 / (s + 1) := by
  have h := laplace_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul, sub_neg_eq_add] at h
  exact h

private theorem laplaceConvergent_exp_neg {s : ℂ} (hs : -1 < s.re) :
    LaplaceConvergent (fun t : ℝ => Complex.exp (-t)) s := by
  have h := laplaceConvergent_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul] at h
  exact h

private theorem laplace_mul_exp_neg {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t : ℝ => (t : ℂ) * Complex.exp (-t)) s = 1 / (s + 1) ^ 2 := by
  have h := laplace_mul_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul, sub_neg_eq_add] at h
  exact h

private theorem laplaceConvergent_mul_exp_neg {s : ℂ} (hs : -1 < s.re) :
    LaplaceConvergent (fun t : ℝ => (t : ℂ) * Complex.exp (-t)) s := by
  have h := laplaceConvergent_mul_cexp (a := -1) (s := s) (by simpa using hs)
  simp only [neg_one_mul] at h
  exact h

/-! ### Repeated pole at `-1` despite junk matrix-inverse value -/

private abbrev repeatedPole : LTISystem (Fin 2) (Fin 1) (Fin 1) :=
  ⟨!![-1, 1; 0, -1], !![0; 1], !![1, 0], 0⟩

private theorem transferFunction_repeatedPole {s : ℂ} (hs : s + 1 ≠ 0) :
    repeatedPole.transferFunction s 0 0 = 1 / (s + 1) ^ 2 := by
  have hA : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - repeatedPole.A.map (algebraMap ℝ ℂ) =
      !![s + 1, -1; 0, s + 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : (!![s + 1, -1; 0, s + 1])⁻¹ = !![(s + 1)⁻¹, ((s + 1) ^ 2)⁻¹; 0, (s + 1)⁻¹] := by
    refine inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    ring
  unfold LTISystem.transferFunction
  rw [hA, hinv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

example : meromorphicOrderAt (fun s => repeatedPole.transferFunction s 0 0) (-1) < 0 := by
  have h : (fun s => repeatedPole.transferFunction s 0 0) =ᶠ[𝓝[≠] (-1 : ℂ)]
      (· - (-1)) ^ (-2 : ℤ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ -1)
    rw [transferFunction_repeatedPole fun h => hs (eq_neg_of_add_eq_zero_left h)]
    simp [_root_.zpow_neg]
  rw [meromorphicOrderAt_congr h, meromorphicOrderAt_zpow_id_sub_const]
  decide

/-! ### Hidden unstable mode: eigenvalue `1` is not a pole, transform converges on `re s > -1` -/

example : 0 ≤ meromorphicOrderAt (fun s => hidden.transferFunction s 0 0) 1 := by
  have hopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (differentiableOn_transferFunction_hidden.analyticAt
    (hopen.mem_nhds (by norm_num))).meromorphicOrderAt_nonneg

private theorem responseKernel_hidden (t : ℝ) :
    hidden.responseKernel t 0 0 = Real.exp (-t) - 2 * Real.exp (-3 * t) := by
  have hA : hidden.A = diagonal d := rfl
  rw [responseKernel_eq, hA, ← diagonal_smul, exp_diagonal, Pi.exp_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply, ← Real.exp_eq_exp_ℝ]
  simp [TransferFunction.hidden, d]
  ring_nf

example {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t => (hidden.responseKernel t 0 0 : ℂ)) s = hidden.transferFunction s 0 0 := by
  have h1 := laplaceConvergent_cexp (a := -1) (s := s) (by simpa using hs)
  have h3 := (laplaceConvergent_cexp (a := -3) (s := s) (by simp; linarith)).const_mul 2
  rw [laplace_congr (g := fun t : ℝ => Complex.exp (-1 * t) - 2 * Complex.exp (-3 * t))
    fun t _ => by simp [responseKernel_hidden], laplace_sub h1 h3, laplace_const_mul,
    laplace_cexp (by simpa using hs), laplace_cexp (by simp; linarith),
    transferFunction_hidden (ne_zero_of_re hs).1 (ne_zero_of_re hs).2, g]
  obtain ⟨n1, n3⟩ := ne_zero_of_re hs
  rw [sub_neg_eq_add, sub_neg_eq_add]
  field_simp
  ring

/-! ### Unit step Stieltjes measure (`δ₀` atom at `0`) and pure gain (`H` vs `H - D`) -/

private noncomputable def unitStep : StieltjesFunction ℝ where
  toFun t := if 0 ≤ t then 1 else 0
  mono' a b hab := by
    by_cases ha : 0 ≤ a
    · simp [ha, ha.trans hab]
    · by_cases hb : 0 ≤ b <;> simp [ha, hb]
  right_continuous' x := by
    by_cases hx : 0 ≤ x
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun y (hy : x ≤ y) => by simp [hx.trans hy]) (by simp [hx])
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hx)))
          fun y (hy : y < 0) => by simpa using hy) (by simp [hx])

private theorem measure_unitStep : unitStep.measure = Measure.dirac 0 := by
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [StieltjesFunction.measure_Ioc, Measure.dirac_apply' _ measurableSet_Ioc]
  change ENNReal.ofReal ((if 0 ≤ b then 1 else 0) - (if 0 ≤ a then 1 else 0)) = _
  by_cases ha : 0 ≤ a
  · simp [ha, ha.trans hab.le]
  · by_cases hb : 0 ≤ b
    · simp [ha, hb, indicator_of_mem (show (0 : ℝ) ∈ Ioc a b from ⟨not_le.1 ha, hb⟩)]
    · simp [ha, hb]

example (s : ℂ) :
    Cslib.ForMathlib.MeasureTheory.Measure.laplace unitStep.measure (1 : ℝ → ℂ) s = 1 ∧
    Tendsto (fun R : ℝ => ∫ t in Icc 0 R, Complex.exp (-s * t) • (1 : ℝ → ℂ) t
      ∂unitStep.measure) atTop (𝓝 1) := by
  have e : Cslib.ForMathlib.MeasureTheory.Measure.laplace unitStep.measure (1 : ℝ → ℂ) s = 1 := by
    rw [measure_unitStep, Cslib.ForMathlib.MeasureTheory.Measure.laplace_dirac_zero]; rfl
  refine ⟨e, ?_⟩
  have h := (measure_unitStep ▸
      Cslib.ForMathlib.MeasureTheory.Measure.laplaceConvergent_dirac 0 (1 : ℝ → ℂ) s :
    Cslib.ForMathlib.MeasureTheory.Measure.LaplaceConvergent unitStep.measure (1 : ℝ → ℂ) s
      ).tendsto_setIntegral_Icc
  rwa [e] at h

private noncomputable abbrev gain : LTISystem (Fin 1) (Fin 1) (Fin 1) := ⟨0, 0, 0, !![2]⟩

private theorem abs_exp_smul_gain_le : ∀ t ∈ Ioi (0 : ℝ), ∀ i j,
    |exp (t • gain.A) i j| ≤ 1 * Real.exp (0 * t) := by
  intro t _ i j; fin_cases i; fin_cases j; simp

-- Measure transform captures `D = 2` while function kernel transform misses the impulse (`0`).
example {s : ℂ} (hs : 0 < s.re) :
    Cslib.ForMathlib.MeasureTheory.Measure.laplace (Measure.dirac (0 : ℝ) + volume)
      (fun t => (Cslib.ForMathlib.LTISystem.impulseResponse gain t 0 0 : ℂ)) s = 2 ∧
    laplace (fun t => (gain.responseKernel t 0 0 : ℂ)) s = 0 :=
  ⟨by rw [Cslib.ForMathlib.LTISystem.laplace_impulseResponse gain abs_exp_smul_gain_le hs]
      simp [transferFunction],
   by rw [Cslib.ForMathlib.LTISystem.laplace_responseKernel_eq_transferFunction_sub gain
        abs_exp_smul_gain_le hs]
      simp [transferFunction]⟩

/-! ### Uniqueness (Lerch's theorem) and distinct RC realizations -/

example : causalConvolution (ContinuousLinearMap.mul ℂ ℂ) (fun t : ℝ => Complex.exp (-t))
      (fun t : ℝ => Complex.exp (-t)) =ᵐ[volume.restrict (Ioi 0)]
    fun t : ℝ => (t : ℂ) * Complex.exp (-t) := by
  have h : -1 < ((-1 / 2 : ℝ) : ℂ).re := by simp; norm_num
  refine ae_eq_of_laplace_eq (σ := -1 / 2) (laplaceConvergent_causalConvolution _
    (laplaceConvergent_exp_neg h) (laplaceConvergent_exp_neg h)) (laplaceConvergent_mul_exp_neg h)
    fun s hs => ?_
  have hs' : -1 < (s : ℂ).re := by simp; linarith
  rw [laplace_causalConvolution _ (laplaceConvergent_exp_neg hs') (laplaceConvergent_exp_neg hs'),
    ContinuousLinearMap.mul_apply', laplace_exp_neg hs', div_mul_div_comm, one_mul, ← sq,
    laplace_mul_exp_neg hs']

private noncomputable abbrev rc (τ : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![-τ⁻¹], !![τ⁻¹], !![1], !![0]⟩

private noncomputable abbrev rc' (τ : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![-τ⁻¹], !![1], !![τ⁻¹], !![0]⟩

private theorem transferFunction_rc' (τ : ℝ) (s : ℂ) :
    (rc' τ).transferFunction s = (rc τ).transferFunction s := by
  unfold LTISystem.transferFunction
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring

example (τ : ℝ) {u x x' : ℝ → Fin 1 → ℝ}
    (hx : (rc τ).IsSolutionOn u x (Ici 0)) (hx₀ : x 0 = 0)
    (hx' : (rc' τ).IsSolutionOn u x' (Ici 0)) (hx'₀ : x' 0 = 0) (hu : ContinuousOn u (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (rc τ).responseKernel t = (rc' τ).responseKernel t ∧
    (rc τ).C *ᵥ x t + (rc τ).D *ᵥ u t = (rc' τ).C *ᵥ x' t + (rc' τ).D *ᵥ u t :=
  ⟨Cslib.ForMathlib.LTISystem.responseKernel_eq_of_transferFunction_eq (ω := 0)
      (fun s _ => (transferFunction_rc' τ s).symm) ht,
   Cslib.ForMathlib.LTISystem.IsSolutionOn.output_eq_of_transferFunction_eq (ω := 0)
      (fun s _ => (transferFunction_rc' τ s).symm) hx hx₀ hx' hx'₀ hu ht⟩

end CslibFrontierTests.LaplaceTransform
