/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, full-L1 total variation of product measures)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation subadditivity for product measures

Subadditivity of Mathlib's full-L1 total variation distance `MeasureTheory.tvDist` under binary
and finite products of probability measures.

## Main results

* `Cslib.ForMathlib.MeasureTheory.tvDist_prod_le`:
  `tvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvDist μ₁ μ₂ + tvDist ν₁ ν₂`.
* `Cslib.ForMathlib.MeasureTheory.tvDist_pi_le`:
  `tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)`.
-/

public section

namespace Cslib.ForMathlib.MeasureTheory

open _root_.MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem etvDist_prod_right (μ : Measure α) [IsProbabilityMeasure μ]
    (ν₁ ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    etvDist (μ.prod ν₁) (μ.prod ν₂) = etvDist ν₁ ν₂ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν₁ ν₂
  have hcompl : ((Set.univ : Set α) ×ˢ s)ᶜ = (Set.univ : Set α) ×ˢ sᶜ := by
    ext ⟨a, b⟩
    simp
  have hprod : IsHahnDecomposition (μ.prod ν₁) (μ.prod ν₂) ((Set.univ : Set α) ×ˢ s) := by
    refine ⟨MeasurableSet.univ.prod hs.measurableSet, ?_, ?_⟩
    · rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
        Measure.restrict_univ]
      exact Measure.prod_mono le_rfl hs.le_on
    · rw [hcompl, ← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
        Measure.restrict_univ]
      exact Measure.prod_mono le_rfl hs.ge_on_compl
  rw [hprod.etvDist_eq, hs.etvDist_eq, hcompl, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul, one_mul, one_mul]

/-- Subadditivity of `tvDist` for binary products of probability measures. -/
theorem tvDist_prod_le (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvDist μ₁ μ₂ + tvDist ν₁ ν₂ := by
  have hleft : tvDist (μ₁.prod ν₁) (μ₂.prod ν₁) ≤ tvDist μ₁ μ₂ := by
    rw [← Measure.prod_swap (μ := ν₁) (ν := μ₁), ← Measure.prod_swap (μ := ν₁) (ν := μ₂)]
    exact (tvDist_map_le _ _ measurable_swap).trans_eq (by simp [tvDist, etvDist_prod_right])
  have hright : tvDist (μ₂.prod ν₁) (μ₂.prod ν₂) = tvDist ν₁ ν₂ := by
    simp [tvDist, etvDist_prod_right]
  exact (tvDist_triangle _ (μ₂.prod ν₁) _).trans (hright ▸ add_le_add hleft le_rfl)

private theorem tvDist_pi_fin_le : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
    have heq : Measure.pi μ = Measure.pi ν := by
      congr 1
      exact funext fun i => i.elim0
    rw [heq, tvDist_self, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, _, _, μ, ν, _, _ => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq, Fin.sum_univ_succ]
    refine (tvDist_map_le _ _ (MeasurableEquiv.measurable _)).trans ?_
    exact (tvDist_prod_le _ _ _ _).trans
      (add_le_add le_rfl (tvDist_pi_fin_le (fun i => μ i.succ) (fun i => ν i.succ)))

/-- Subadditivity of `tvDist` for finite products of probability measures. -/
theorem tvDist_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).map_eq,
    ← (measurePreserving_piCongrLeft ν e).map_eq]
  refine (tvDist_map_le _ _ (MeasurableEquiv.measurable _)).trans ?_
  simpa only [← e.sum_comp] using tvDist_pi_fin_le (fun i => μ (e i)) (fun i => ν (e i))

end Cslib.ForMathlib.MeasureTheory
