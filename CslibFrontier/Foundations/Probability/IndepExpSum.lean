/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Moments/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

/-!
# Exponential integrability of independent `AEMeasurable` sums

`AEMeasurable` variant of `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum`, without a redundant
`IsFiniteMeasure` hypothesis (derived automatically from `iIndepFun.isProbabilityMeasure`).

## Main results

* `Cslib.ForMathlib.Probability.integrable_exp_mul_sum_of_aemeasurable`: if `Y : ι → Ω → ℝ`
  are `AEMeasurable` and mutually independent under `μ`, and each `fun ω => Real.exp (t * Y i ω)`
  for `i ∈ u` is integrable, then `fun ω => Real.exp (t * (∑ i ∈ u, Y i) ω)` is integrable.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Cslib.ForMathlib.Probability

/-- `AEMeasurable` generalization of `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum` via
`AEMeasurable.mk` representatives. -/
theorem integrable_exp_mul_sum_of_aemeasurable {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ι → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ) {u : Finset ι} {t : ℝ}
    (hint : ∀ i ∈ u, Integrable (fun ω => Real.exp (t * Y i ω)) μ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ u, Y i) ω)) μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let Y' : ι → Ω → ℝ := fun i => (hmeas i).mk (Y i)
  have hY'_ae : ∀ i, Y i =ᵐ[μ] Y' i := fun i => (hmeas i).ae_eq_mk
  have hint' : Integrable (fun ω => Real.exp (t * (∑ i ∈ u, Y' i) ω)) μ :=
    (hindep.congr hY'_ae).integrable_exp_mul_sum (fun i => (hmeas i).measurable_mk)
      fun i hi => (hint i hi).congr ((hY'_ae i).mono fun _ h => by simp only [h])
  exact hint'.congr ((eventuallyEq_sum fun i _ => (hY'_ae i).symm).mono fun ω h => by
    dsimp only
    exact congrArg (fun r => Real.exp (t * r)) h)

end Cslib.ForMathlib.Probability
