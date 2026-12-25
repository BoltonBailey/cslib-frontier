/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (addition to `CslibFrontier/Probability/StatisticalDistance/CloseTo.lean`)

public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Statistical-distance pushforward invariance on a support superset

Pushing two probability mass functions forward along a map `f` that is injective on a set
`S` containing both supports preserves their positive-part mass sum `∑' a, (μ a - ν a)`.

## Main results

* `Cslib.Probability.PMF.tsum_tsub_map_of_injOn`: `PMF.map` preserves the positive-part mass
  sum under `Set.InjOn` on a shared superset of both supports.
-/

public section

namespace Cslib.Probability

/-- Pushing two PMFs forward along a map that is injective on a set containing both supports
preserves their positive-part mass sum `∑' a, (μ a - ν a)`. -/
theorem PMF.tsum_tsub_map_of_injOn {α β : Type*} {μ ν : PMF α} {S : Set α} {f : α → β}
    (hμ : μ.support ⊆ S) (hν : ν.support ⊆ S) (hinj : Set.InjOn f S) :
    ∑' b, (μ.map f b - ν.map f b) = ∑' a, (μ a - ν a) := by
  apply le_antisymm
  · exact closeTo_iff_tsum_tsub_le.mp ((closeTo_iff_tsum_tsub_le.mpr le_rfl).map f)
  · refine closeTo_iff_tsum_tsub_le.mp fun E => ?_
    have hpre (ρ : PMF α) (hρ : ρ.support ⊆ S) :
        (ρ.map f).toOuterMeasure (f '' (E ∩ S)) = ρ.toOuterMeasure E := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ ρ.support
      · have haS : a ∈ S := hρ ha
        have hiff : a ∈ f ⁻¹' (f '' (E ∩ S)) ↔ a ∈ E :=
          ⟨fun ⟨a', ⟨ha'E, ha'S⟩, hfa⟩ => hinj ha'S haS hfa ▸ ha'E,
            fun haE => ⟨a, ⟨haE, haS⟩, rfl⟩⟩
        by_cases haE : a ∈ E
        · rw [Set.indicator_of_mem (hiff.mpr haE), Set.indicator_of_mem haE]
        · rw [Set.indicator_of_notMem (mt hiff.mp haE), Set.indicator_of_notMem haE]
      · have h0 : ρ a = 0 := (PMF.apply_eq_zero_iff ρ a).mpr ha
        rw [Set.indicator_apply_eq_zero.mpr fun _ => h0,
          Set.indicator_apply_eq_zero.mpr fun _ => h0]
    have h := (closeTo_iff_tsum_tsub_le.mpr (le_refl (∑' b, (μ.map f b - ν.map f b))))
      (f '' (E ∩ S))
    rwa [hpre μ hμ, hpre ν hν] at h

end Cslib.Probability
