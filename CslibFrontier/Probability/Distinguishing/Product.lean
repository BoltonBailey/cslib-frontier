/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Advantage bounds for every event and for independent coordinates

An advantage bound `|μ(A) - ν(A)| ≤ c` is often proved for measurable events `A` only. It then
holds for every event: a measurable hull of `A` for both measures has the same measures as `A`
(`Cslib.Probability.abs_measureReal_sub_le_of_measurableSet`).

Total variation adds up over independent coordinates: if the coordinate laws `μ i` and `ν i`
differ by at most `ε i` on every measurable event, the product laws differ by at most `Σ ε i` on
every event (`Cslib.Probability.abs_measureReal_pi_sub_le`). The proof changes one coordinate at a
time; each step integrates the coordinate bound over the sections of the event.

## Main results

* `Cslib.Probability.abs_measureReal_sub_le_of_measurableSet`: an advantage bound on measurable
  events holds for every event.
* `Cslib.Probability.abs_measureReal_pi_sub_le`: total variation is subadditive over products.
-/

public section

namespace Cslib.Probability

open MeasureTheory Set
open scoped ENNReal

/-- **Advantage bounds extend to every event.** If every measurable event separates the measures
`μ` and `ν` by at most `c`, so does every event. -/
theorem abs_measureReal_sub_le_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {c : ℝ} (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c)
    (A : Set Ω) : |μ.real A - ν.real A| ≤ c := by
  -- A common measurable hull of `A` has the measures of `A` under both `μ` and `ν`.
  set M := toMeasurable μ A ∩ toMeasurable ν A
  have hM : ∀ ρ : Measure Ω, M ⊆ toMeasurable ρ A → ρ M = ρ A := fun ρ hρ =>
    le_antisymm ((measure_mono hρ).trans_eq (measure_toMeasurable A))
      (measure_mono fun x hx => ⟨subset_toMeasurable _ _ hx, subset_toMeasurable _ _ hx⟩)
  rw [measureReal_def, measureReal_def, ← hM μ inter_subset_left, ← hM ν inter_subset_right]
  exact h M ((measurableSet_toMeasurable _ _).inter (measurableSet_toMeasurable _ _))

/-- Changing the second factor of a product, for a measurable event: if `μ₀` and `μ₁` differ by
at most `ε` on every measurable event, so do `τ × μ₀` and `τ × μ₁`. -/
private theorem abs_measureReal_prod_sub_le {T R : Type*} [MeasurableSpace T]
    [MeasurableSpace R] (τ : Measure T) [IsProbabilityMeasure τ] (μ₀ μ₁ : Measure R)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {ε : ℝ}
    (hε : ∀ A, MeasurableSet A → |μ₀.real A - μ₁.real A| ≤ ε) {B : Set (T × R)}
    (hB : MeasurableSet B) : |(τ.prod μ₀).real B - (τ.prod μ₁).real B| ≤ ε := by
  have hε0 : 0 ≤ ε := by simpa using hε ∅ MeasurableSet.empty
  -- One side: integrate `μ (B_x) ≤ ν (B_x) + ε` over the sections `B_x` of `B`.
  have side : ∀ (μ ν : Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ A, MeasurableSet A → μ.real A ≤ ν.real A + ε) →
        (τ.prod μ).real B ≤ (τ.prod ν).real B + ε := fun μ ν _ _ h => by
    have : (τ.prod μ) B ≤ (τ.prod ν) B + ENNReal.ofReal ε := by
      rw [Measure.prod_apply hB, Measure.prod_apply hB]
      calc _ ≤ ∫⁻ x, (ν (Prod.mk x ⁻¹' B) + ENNReal.ofReal ε) ∂τ := lintegral_mono fun x => by
            have := h (Prod.mk x ⁻¹' B) (measurable_prodMk_left hB)
            ennreal_to_real using this
        _ = _ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    ennreal_to_real using this
  rw [abs_sub_le_iff]
  exact ⟨by linarith [side μ₀ μ₁ fun A hA => by linarith [(abs_sub_le_iff.1 (hε A hA)).1]],
    by linarith [side μ₁ μ₀ fun A hA => by linarith [(abs_sub_le_iff.1 (hε A hA)).2]]⟩

/-- Total variation is subadditive over independent coordinates, for a measurable event. -/
private theorem abs_measureReal_pi_sub_le_of_measurableSet : ∀ {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {ε : Fin n → ℝ},
    (∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε i) →
    ∀ {A : Set (∀ i, α i)}, MeasurableSet A →
      |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ ∑ i, ε i
  | 0, _, _, μ, ν, _, _, _, _, _, _ => by
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, α, _, μ, ν, _, _, ε, hε, A, hA => by
    set e := MeasurableEquiv.piFinSuccAbove α 0
    set P := Measure.pi fun j => μ (Fin.succAbove 0 j)
    set Q := Measure.pi fun j => ν (Fin.succAbove 0 j)
    have hB : MeasurableSet (e.symm ⁻¹' A) := hA.preimage e.symm.measurable
    have hμ := ((measurePreserving_piFinSuccAbove μ 0).symm e).measure_preimage hA.nullMeasurableSet
    have hν := ((measurePreserving_piFinSuccAbove ν 0).symm e).measure_preimage hA.nullMeasurableSet
    rw [measureReal_def, measureReal_def, ← hμ, ← hν]
    -- Change the first coordinate, then the others.
    have h₀ : |((μ 0).prod P).real (e.symm ⁻¹' A) - ((ν 0).prod P).real (e.symm ⁻¹' A)| ≤ ε 0 := by
      rw [← Measure.prod_swap (μ := P), ← Measure.prod_swap (μ := P), map_measureReal_apply
        measurable_swap hB, map_measureReal_apply measurable_swap hB]
      exact abs_measureReal_prod_sub_le P (μ 0) (ν 0) (hε 0) (hB.preimage measurable_swap)
    have h₁ : |((ν 0).prod P).real (e.symm ⁻¹' A) - ((ν 0).prod Q).real (e.symm ⁻¹' A)| ≤
        ∑ j : Fin n, ε j.succ := by
      simpa using abs_measureReal_prod_sub_le (ν 0) P Q
        (fun B hB' => abs_measureReal_pi_sub_le_of_measurableSet (fun j => μ (Fin.succAbove 0 j))
          (fun j => ν (Fin.succAbove 0 j)) (fun j => hε _) hB') hB
    rw [Fin.sum_univ_succ, ← measureReal_def, ← measureReal_def]
    exact (abs_sub_le _ _ _).trans (add_le_add h₀ h₁)

/-- **Total variation is subadditive over independent coordinates.** If the coordinate laws
`μ i` and `ν i` differ by at most `ε i` on every measurable event, the product laws differ by at
most `Σ ε i` on every event. -/
theorem abs_measureReal_pi_sub_le {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {ε : Fin n → ℝ}
    (hε : ∀ i A, MeasurableSet A → |(μ i).real A - (ν i).real A| ≤ ε i) (A : Set (∀ i, α i)) :
    |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ ∑ i, ε i :=
  abs_measureReal_sub_le_of_measurableSet
    (fun _ hB => abs_measureReal_pi_sub_le_of_measurableSet μ ν hε hB) A

end Cslib.Probability
