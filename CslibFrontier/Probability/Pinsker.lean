/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/InformationTheory/KullbackLeibler/Pinsker.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Pinsker's inequality

For probability measures `μ` and `ν` and a measurable event `s`,
`2 (μ s - ν s)² ≤ klDiv μ ν`, the Kullback–Leibler divergence in nats
(`Cslib.Probability.ofReal_two_mul_sq_measureReal_sub_le_klDiv`). The proof is the variational
one: the change-of-measure inequality
(`Cslib.Probability.integral_le_toReal_klDiv_add_log_integral_exp`) and Hoeffding's lemma for the
indicator of the event. A Hahn decomposition then gives the form with Mathlib's total variation
distance, `tvDist μ ν ^ 2 / 2 ≤ klDiv μ ν` (`Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv`).
The finite-distribution forms, in terms of statistical distance, are in `Probability/Divergence`.

## Main results

* `Cslib.Probability.ofReal_two_mul_sq_measureReal_sub_le_klDiv`: Pinsker for an event.
* `Cslib.Probability.ofReal_tvDist_sq_div_two_le_klDiv`: Pinsker with Mathlib's `tvDist`.
* `Cslib.Probability.abs_measureReal_sub_le_sqrt_of_klDiv_le`: the advantage of a test, that is
  of a measurable event, is at most `√(K / 2)` when `klDiv μ ν ≤ K`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Lemma 11.6.1.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory

variable {α : Type*}

/-- **Pinsker's inequality** for a single event: `2 (μ s - ν s)² ≤ klDiv μ ν`, the divergence in
nats, for probability measures and a measurable event `s`. The statement holds unconditionally
since `klDiv μ ν = ∞` when `μ` is not absolutely continuous with respect to `ν` or the
log-likelihood ratio is not integrable. -/
theorem ofReal_two_mul_sq_measureReal_sub_le_klDiv {mα : MeasurableSpace α}
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal (2 * (μ.real s - ν.real s) ^ 2) ≤ klDiv μ ν := by
  by_cases hkl : klDiv μ ν = ⊤
  · simp [hkl]
  rw [ENNReal.ofReal_le_iff_le_toReal hkl]
  set δ := μ.real s - ν.real s
  let X : α → ℝ := s.indicator fun _ => 1
  have hY : HasSubgaussianMGF (fun x => X x - ν.real s) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) ν := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := X) (a := 0) (b := 1)
      (measurable_const.indicator hs).aemeasurable
      (ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [X, hx])
    rwa [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] at h
  have hgibbs := integral_le_toReal_klDiv_add_log_integral_exp hkl
    (f := fun x => 4 * δ * (X x - ν.real s))
    ((((integrable_const 1).indicator hs).sub (integrable_const _)).const_mul (4 * δ))
    (hY.integrable_exp_mul (4 * δ))
  have hcgf := hY.cgf_le (4 * δ)
  norm_num [cgf, mgf] at hcgf
  rw [integral_const_mul, integral_sub ((integrable_const 1).indicator hs) (integrable_const _),
    integral_indicator_const (1 : ℝ) hs, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
    mul_one, one_mul] at hgibbs
  nlinarith

/-- **Pinsker's inequality** with Mathlib's total variation distance `tvDist`, which takes values
in `[0, 2]` for probability measures: `tvDist μ ν ^ 2 / 2 ≤ klDiv μ ν`, the divergence in nats. It
follows from the event form applied to a Hahn decomposition. -/
theorem ofReal_tvDist_sq_div_two_le_klDiv {mα : MeasurableSpace α}
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (tvDist μ ν ^ 2 / 2) ≤ klDiv μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.tvDist_eq, probReal_compl_eq_one_sub hs.measurableSet,
    probReal_compl_eq_one_sub (μ := ν) hs.measurableSet]
  convert ofReal_two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs.measurableSet using 2
  ring

/-- **Pinsker's inequality**, advantage form: if `klDiv μ ν ≤ K` (in nats), then every measurable
event `s`, viewed as a test between `μ` and `ν`, has advantage `|μ s - ν s| ≤ √(K / 2)`. -/
theorem abs_measureReal_sub_le_sqrt_of_klDiv_le {mα : MeasurableSpace α} {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) {K : ℝ}
    (hK : klDiv μ ν ≤ ENNReal.ofReal K) : |μ.real s - ν.real s| ≤ √(K / 2) := by
  have h := (ofReal_two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs).trans hK
  rcases le_or_gt K 0 with hK0 | hK0
  · rw [ENNReal.ofReal_of_nonpos hK0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    exact (abs_eq_zero.2 (by nlinarith)).trans_le (by positivity)
  · rw [ENNReal.ofReal_le_ofReal_iff hK0.le] at h
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

end Cslib.Probability
