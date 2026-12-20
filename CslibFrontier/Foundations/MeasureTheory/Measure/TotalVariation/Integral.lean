/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, bounded expectation difference under total variation)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounded expectation differences under total variation

## Main results

* `Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two`: for probability measures
  `μ, ν` and a measurable `[a, b]`-valued function `f`,
  `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (b - a) * (tvDist μ ν / 2)` (in Mathlib's full-L1 convention
  `tvDist ∈ [0, 2]`).
* `Cslib.ForMathlib.MeasureTheory.integral_mem_Icc`: expectation of a `[0, 1]`-valued function
  under a probability measure lies in `[0, 1]`.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

private theorem setIntegral_sub_bounds_of_le {X : Type*} [MeasurableSpace X]
    {ρ₁ ρ₂ : Measure X} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    {t : Set X} (hle : ρ₁.restrict t ≤ ρ₂.restrict t)
    {M : ℝ} {g : X → ℝ} (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) :
    0 ≤ (∫ x in t, g x ∂ρ₂) - (∫ x in t, g x ∂ρ₁) ∧
      (∫ x in t, g x ∂ρ₂) - (∫ x in t, g x ∂ρ₁) ≤ M * (ρ₂.real t - ρ₁.real t) := by
  have hint (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      exact hgM x)
  have h1 : ∫ x in t, g x ∂ρ₁ ≤ ∫ x in t, g x ∂ρ₂ :=
    integral_mono_measure hle (.of_forall hg0) (hint ρ₂).integrableOn
  have h2 : ∫ x in t, (M - g x) ∂ρ₁ ≤ ∫ x in t, (M - g x) ∂ρ₂ :=
    integral_mono_measure hle (.of_forall fun x => sub_nonneg.mpr (hgM x))
      ((integrable_const M).sub (hint ρ₂)).integrableOn
  rw [integral_sub (integrable_const M).integrableOn (hint ρ₁).integrableOn,
    integral_sub (integrable_const M).integrableOn (hint ρ₂).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h2
  exact ⟨sub_nonneg.mpr h1, by linarith⟩

/-- For probability measures `μ` and `ν` and a measurable `[a, b]`-valued function `f`, the
expectations differ by at most `(b - a) * (tvDist μ ν / 2)` (in Mathlib's full-L1 convention
`tvDist ∈ [0, 2]`). -/
theorem abs_integral_sub_le_tvDist_div_two {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} {f : X → ℝ} (hf : Measurable f) (hmem : ∀ x, f x ∈ Set.Icc a b) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (b - a) * (tvDist μ ν / 2) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hms : MeasurableSet s := hs.measurableSet
  let g : X → ℝ := fun x => f x - a
  have hg_meas : Measurable g := hf.sub measurable_const
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.mpr (hmem x).1
  have hgM : ∀ x, g x ≤ b - a := fun x => sub_le_sub_right (hmem x).2 a
  have hg_int (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (b - a) (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      exact hgM x)
  have hshift : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, g x ∂μ - ∫ x, g x ∂ν := by
    have hμ : Integrable f μ := ((hg_int μ).add (integrable_const a)).congr
      (.of_forall fun x => sub_add_cancel (f x) a)
    have hν : Integrable f ν := ((hg_int ν).add (integrable_const a)).congr
      (.of_forall fun x => sub_add_cancel (f x) a)
    rw [integral_sub hμ (integrable_const a), integral_sub hν (integrable_const a)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  obtain ⟨h1_lo, h1_hi⟩ := setIntegral_sub_bounds_of_le hs.le_on hg_meas hg0 hgM
  obtain ⟨h2_lo, h2_hi⟩ := setIntegral_sub_bounds_of_le hs.ge_on_compl hg_meas hg0 hgM
  have hμs := measureReal_add_measureReal_compl (μ := μ) hms
  have hνs := measureReal_add_measureReal_compl (μ := ν) hms
  rw [probReal_univ] at hμs hνs
  have hteq := hs.tvDist_eq
  rw [hshift, ← integral_add_compl hms (hg_int μ), ← integral_add_compl hms (hg_int ν), abs_le]
  have htv1 : ν.real s - μ.real s = tvDist μ ν / 2 := by linarith
  have htv2 : μ.real sᶜ - ν.real sᶜ = tvDist μ ν / 2 := by linarith
  rw [htv1] at h1_hi
  rw [htv2] at h2_hi
  constructor <;> linarith

/-- The expectation of a `[0, 1]`-valued function under a probability measure lies in `[0, 1]`. -/
theorem integral_mem_Icc {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {f : α → ℝ} (hf_bd : ∀ a, f a ∈ Set.Icc 0 1) :
    (∫ a, f a ∂ρ) ∈ Set.Icc 0 1 :=
  ⟨integral_nonneg fun a => (hf_bd a).1, (integral_mono_of_nonneg (.of_forall fun a => (hf_bd a).1)
    (integrable_const 1) (.of_forall fun a => (hf_bd a).2)).trans_eq (by simp)⟩

end Cslib.ForMathlib.MeasureTheory
