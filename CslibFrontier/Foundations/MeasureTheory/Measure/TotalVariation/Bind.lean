/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.Linarith

/-!
# Data-processing inequality for `Measure.bind` under total variation

## Main results

* `Cslib.ForMathlib.MeasureTheory.tvDist_bind_left_le`: pushing two probability measures through a
  measurable Markov kernel `κ` cannot increase their full-L¹ total variation distance.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

/-- Data-processing inequality for `Measure.bind`: pushing two probability measures through a
common measurable Markov kernel `κ` cannot increase their full-L¹ total variation distance. -/
theorem tvDist_bind_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ : α → Measure β) (hκ : Measurable κ) [∀ x, IsProbabilityMeasure (κ x)] :
    tvDist (μ₁.bind κ) (μ₂.bind κ) ≤ tvDist μ₁ μ₂ := by
  have _ : IsProbabilityMeasure (μ₁.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (.of_forall fun _ ↦ inferInstance)
  have _ : IsProbabilityMeasure (μ₂.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (.of_forall fun _ ↦ inferInstance)
  obtain ⟨t, ht⟩ := exists_isHahnDecomposition (μ₁.bind κ) (μ₂.bind κ)
  have hsub (s : Set β) (hs : MeasurableSet s) :
      |(μ₁.bind κ).real s - (μ₂.bind κ).real s| ≤ tvDist μ₁ μ₂ / 2 := by
    have hr (μ : Measure α) : (μ.bind κ).real s = ∫ x, (κ x).real s ∂μ := by
      rw [Measure.real, Measure.bind_apply hs hκ.aemeasurable]
      exact (integral_toReal ((Measure.measurable_coe hs).comp hκ).aemeasurable
        (ae_of_all μ fun x ↦ measure_lt_top (κ x) s)).symm
    rw [hr μ₁, hr μ₂]
    simpa only [one_mul, sub_zero, Function.comp_def, Measure.real_def] using
      abs_integral_sub_le_tvDist_div_two μ₁ μ₂
        ((Measure.measurable_coe hs).comp hκ).ennreal_toReal
        fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [ht.tvDist_eq]
  have h1 := (abs_le.mp (hsub t ht.measurableSet)).1
  have h2 := (abs_le.mp (hsub tᶜ ht.measurableSet.compl)).2
  linarith

end Cslib.ForMathlib.MeasureTheory
