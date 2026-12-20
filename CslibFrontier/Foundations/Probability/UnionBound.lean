/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-!
# Union bounds for real-valued measures

The probabilistic method finds an outcome that avoids a family of bad events by checking that
their probabilities sum to less than one. Under a probability measure, an event of probability
below one misses some outcome (`MeasureTheory.exists_notMem_of_measureReal_lt_one`), so the union
bound gives an outcome outside every event `A i`, `i ∈ s`, once `∑ i ∈ s, P(A i) < 1`
(`MeasureTheory.exists_forall_notMem_of_sum_le`). For quantitative tail bounds under any finite
measure, `MeasureTheory.measureReal_le_card_mul` bounds `μ.real E` by `J.card * c` whenever every
outcome in `E` belongs to some `B i` (`i ∈ J`) of measure at most `c`. None of these union-bound
statements needs measurability. For asymptotic `1`-statements,
`Cslib.ForMathlib.ProbabilityTheory.tendsto_probReal_one_of_compl_zero` transfers a limit
`P_i(Q_i) → 0` for measurable complement events to `P_i(P_i) → 1`.

## Main results

* `MeasureTheory.exists_notMem_of_measureReal_lt_one`: an event of probability below one misses
  some outcome.
* `MeasureTheory.exists_forall_notMem_of_sum_le`: the union bound, as the existence of an outcome
  that avoids every event.
* `MeasureTheory.measureReal_le_card_mul`: uniform finite union bound for `μ.real`.
* `Cslib.ForMathlib.ProbabilityTheory.tendsto_probReal_one_of_compl_zero`: if complement events
  have real probability tending to `0` along a filter, the events have real probability tending
  to `1`.
-/

public section

open Set

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under a probability measure, an event of probability below one misses some outcome. -/
theorem exists_notMem_of_measureReal_lt_one {s : Set Ω} (h : P.real s < 1) : ∃ ω, ω ∉ s := by
  by_contra! hall
  simp [eq_univ_of_forall hall] at h

/-- **The union bound.** Under a probability measure, if the events `A i`, `i ∈ s`, have
probabilities at most `b i` and `∑ i ∈ s, b i < 1`, some outcome avoids all of them. -/
theorem exists_forall_notMem_of_sum_le {s : Finset ι} {A : ι → Set Ω} {b : ι → ℝ}
    (hA : ∀ i ∈ s, P.real (A i) ≤ b i) (hb : ∑ i ∈ s, b i < 1) : ∃ ω, ∀ i ∈ s, ω ∉ A i := by
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one
    (((measureReal_biUnion_finset_le s A).trans (Finset.sum_le_sum hA)).trans_lt hb)
  exact ⟨ω, fun i hi h => hω (mem_biUnion hi h)⟩

/-- **Uniform finite union bound for `μ.real`**: if every outcome in `E` belongs to some bad event
`B i` (`i ∈ J`) and each `B i` has measure at most `c`, then `μ.real E ≤ J.card * c`. -/
theorem measureReal_le_card_mul (μ : Measure Ω) [IsFiniteMeasure μ] (J : Finset ι)
    (B : ι → Set Ω) {E : Set Ω} {c : ℝ}
    (hsub : ∀ x ∈ E, ∃ i ∈ J, x ∈ B i) (hB : ∀ i ∈ J, μ.real (B i) ≤ c) :
    μ.real E ≤ J.card * c :=
  ((measureReal_mono (fun x hx => let ⟨_, hi, hxi⟩ := hsub x hx; Set.mem_biUnion hi hxi)
    (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le J B)).trans <|
    (Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _)

end MeasureTheory

namespace Cslib.ForMathlib.ProbabilityTheory

open Filter MeasureTheory
open scoped Topology

/-- If the complements of events have real probabilities tending to `0` along a filter `l`, then
the events have real probabilities tending to `1` along `l`. -/
theorem tendsto_probReal_one_of_compl_zero {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {P Q : ∀ i, Ω i → Prop} (hPQ : ∀ i x, P i x ↔ ¬Q i x)
    (hQ : ∀ i, MeasurableSet {x | Q i x})
    (h0 : Tendsto (fun i => (μ i).real {x | Q i x}) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x | P i x}) l (𝓝 1) := by
  simpa only [sub_zero] using (h0.const_sub 1).congr fun i => by
    rw [show {x | P i x} = {x | Q i x}ᶜ from Set.ext fun x => hPQ i x,
      probReal_compl_eq_one_sub (hQ i)]

end Cslib.ForMathlib.ProbabilityTheory
