/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Statistical distance (`CloseTo`) on probability mass functions

Two probability mass functions `μ, ν : PMF α` are within statistical distance `ε` (`CloseTo μ ν ε`)
if for every event `E ⊆ α`, `μ.toOuterMeasure E ≤ ν.toOuterMeasure E + ε`. This definition operates
directly on `PMF`s with error in `ℝ≥0∞` without requiring `Fintype α` or metric spaces.

Quantifying over all events makes this notion symmetric, and it coincides with total variation
distance.

## Main definitions

* `Cslib.Probability.CloseTo`: `μ` and `ν` are within statistical distance `ε`.

## Main results

* `Cslib.Probability.closeTo_iff_tsum_tsub_le`: closeness is the positive-part sum
  `∑' a, (μ a - ν a)` being at most `ε`.
* `Cslib.Probability.PMF.tsum_tsub_ne_top`, `Cslib.Probability.PMF.tsum_tsub_pure`: finiteness and
  point-mass identity for the positive-part sum `∑' a, (μ a - ν a)`.
* `Cslib.Probability.PMF.tsum_tsub_comm`: the two positive-part sums of a pair of PMFs agree.
* `Cslib.Probability.PMF.toOuterMeasure_eq_add_tsum_tsub`: the positive-part sum is the excess
  probability of an event separating where `μ` and `ν` dominate.
* `Cslib.Probability.CloseTo.of_le_off_event` bounds distance by the mass of an event when
  the first distribution has no excess mass outside it.
* `Cslib.Probability.CloseTo.refl`: every distribution is `0`-close to itself.
* `Cslib.Probability.CloseTo.mono`: enlarging the error preserves closeness.
* `Cslib.Probability.CloseTo.symm`: statistical closeness is symmetric on any type.
* `Cslib.Probability.CloseTo.map`: statistical closeness is preserved by postprocessing.
* `Cslib.Probability.CloseTo.trans`: statistical closeness errors add along a chain.
* `Cslib.Probability.CloseTo.bind_left`: data processing under a shared continuation.
* `Cslib.Probability.CloseTo.bind_right`: pointwise closeness of continuations is preserved across
  `PMF.bind`.
* `Cslib.Probability.CloseTo.bind`: combined first-stage and continuation error addition.
* `Cslib.Probability.CloseTo.abs_toReal_sub_le`: closeness bounds the real probability difference
  on every event by `ε`.
* `Cslib.Probability.CloseTo.of_one_sub_mul_le`,
  `Cslib.Probability.CloseTo.of_le_apply`: a distribution pointwise dominating `(1 - ε) * ν` is
  `ε`-close to `ν`.
* `Cslib.Probability.closeTo_pure_iff`: `CloseTo μ (PMF.pure b) ε` holds iff
  `μ.toOuterMeasure {b}ᶜ ≤ ε`.
* `Cslib.Probability.CloseTo.toReal_apply_le_of_uniformOfFintype`: a distribution `δ`-close to
  `PMF.uniformOfFintype α` assigns mass at most `1 / Fintype.card α + δ` to every atom.
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Probability

/-- `μ` is within statistical distance `ε` of `ν`: no event is more likely under `μ` than under
`ν` by more than `ε`. Quantifying over all events makes this symmetric, and it is the total
variation distance on any type, finite or not. -/
@[expose] def CloseTo {α : Type*} (μ ν : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ event : Set α, μ.toOuterMeasure event ≤ ν.toOuterMeasure event + ε

/-- Every distribution is `0`-close to itself. -/
@[simp] theorem CloseTo.refl {α : Type*} (μ : PMF α) : CloseTo μ μ 0 :=
  fun _ => by rw [add_zero]

/-- Enlarging the error bound preserves statistical closeness. -/
theorem CloseTo.mono {α : Type*} {μ ν : PMF α} {ε δ : ℝ≥0∞} (h : CloseTo μ ν ε)
    (hle : ε ≤ δ) : CloseTo μ ν δ :=
  fun event => (h event).trans (add_le_add le_rfl hle)

/-- The positive-part sum `∑' a, (μ a - ν a)` of two PMFs is at most `1`. -/
private theorem PMF.tsum_tsub_le_one {α : Type*} (μ ν : PMF α) : ∑' a, (μ a - ν a) ≤ 1 :=
  (tsum_le_tsum fun _ => tsub_le_self).trans_eq μ.tsum_coe

/-- The positive-part sum `∑' a, (μ a - ν a)` of two PMFs is finite. -/
theorem PMF.tsum_tsub_ne_top {α : Type*} (μ ν : PMF α) : ∑' a, (μ a - ν a) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.tsum_tsub_le_one μ ν)

/-- The positive-part excess of `μ` over a point mass `PMF.pure b` is the mass `μ` places outside
`{b}`. -/
theorem PMF.tsum_tsub_pure {α : Type*} (μ : PMF α) (b : α) :
    ∑' a, (μ a - PMF.pure b a) = μ.toOuterMeasure {b}ᶜ := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a = b
  · subst ha
    simp [tsub_eq_zero_of_le (μ.coe_le_one _)]
  · simp [ha, PMF.pure_apply_of_ne _ _ ha]

/-- For any `[0, 1]`-valued weight `w : α → ℝ≥0∞`, the weighted expectation under `μ` exceeds
that under `ν` by at most the positive-part sum `∑' a, (μ a - ν a)`. -/
private theorem PMF.tsum_mul_le_tsum_mul_add_tsum_tsub {α : Type*} (μ ν : PMF α) {w : α → ℝ≥0∞}
    (hw : ∀ a, w a ≤ 1) :
    ∑' a, μ a * w a ≤ (∑' a, ν a * w a) + ∑' a, (μ a - ν a) := by
  rw [← tsum_add]
  refine tsum_le_tsum fun a => ?_
  calc μ a * w a ≤ (ν a + (μ a - ν a)) * w a := by gcongr; exact le_add_tsub
    _ = ν a * w a + (μ a - ν a) * w a := add_mul ..
    _ ≤ ν a * w a + (μ a - ν a) := by gcongr; exact mul_le_of_le_one_right zero_le (hw a)

/-- An event containing every point where `μ` is larger and none where it is smaller has
`μ`-probability equal to its `ν`-probability plus the positive-part sum `∑' a, (μ a - ν a)`. -/
theorem PMF.toOuterMeasure_eq_add_tsum_tsub {α : Type*} (μ ν : PMF α) {s : Set α}
    (h₁ : ∀ a ∈ s, ν a ≤ μ a) (h₂ : ∀ a ∉ s, μ a ≤ ν a) :
    μ.toOuterMeasure s = ν.toOuterMeasure s + ∑' a, (μ a - ν a) := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s
  · simp only [Set.indicator_of_mem ha, add_tsub_cancel_of_le (h₁ a ha)]
  · simp only [Set.indicator_of_notMem ha, tsub_eq_zero_of_le (h₂ a ha), add_zero]

/-- Statistical closeness is the positive-part sum `∑' a, (μ a - ν a)` (truncated subtraction in
`ℝ≥0∞`) being at most `ε`: the event `{a | ν a < μ a}` is the worst case. -/
theorem closeTo_iff_tsum_tsub_le {α : Type*} {μ ν : PMF α} {ε : ℝ≥0∞} :
    CloseTo μ ν ε ↔ ∑' a, (μ a - ν a) ≤ ε := by
  refine ⟨fun h => ?_, fun h event => ?_⟩
  · have h := h {a | ν a < μ a}
    rw [PMF.toOuterMeasure_eq_add_tsum_tsub μ ν (fun _ ha => le_of_lt ha)
      fun _ ha => not_lt.1 ha] at h
    exact (ENNReal.add_le_add_iff_left (PMF.toOuterMeasure_ne_top ν _)).1 h
  · rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.toOuterMeasure_eq_tsum_mul_indicator]
    exact (PMF.tsum_mul_le_tsum_mul_add_tsum_tsub μ ν (w := event.indicator 1) fun _ =>
      Set.indicator_apply_le fun _ => le_rfl).trans (add_le_add_right h _)

/-- If the mass of `μ` is at most that of `ν` outside `bad`, their statistical distance is
bounded by the `μ`-probability of `bad`. -/
theorem CloseTo.of_le_off_event {α : Type*} {μ ν : PMF α} (bad : Set α)
    (h : ∀ a ∉ bad, μ a ≤ ν a) : CloseTo μ ν (μ.toOuterMeasure bad) := by
  rw [closeTo_iff_tsum_tsub_le, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ bad
  · simpa only [Set.indicator_of_mem ha] using (tsub_le_self : μ a - ν a ≤ μ a)
  · simp [ha, tsub_eq_zero_of_le (h a ha)]

/-- The two positive-part sums of a pair of PMFs agree. -/
theorem PMF.tsum_tsub_comm {α : Type*} (μ ν : PMF α) : ∑' a, (μ a - ν a) = ∑' a, (ν a - μ a) := by
  have h (ρ σ : PMF α) : ∑' a, (ρ a - σ a) + 1 = ∑' a, max (ρ a) (σ a) := by
    rw [← σ.tsum_coe, ← tsum_add]
    simp only [tsub_add_eq_max]
  refine (ENNReal.add_left_inj ENNReal.one_ne_top).1 ?_
  simp only [h, max_comm]

/-- Statistical closeness is symmetric, on any type. -/
theorem CloseTo.symm {α : Type*} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) :
    CloseTo ν μ ε :=
  closeTo_iff_tsum_tsub_le.2 <| (PMF.tsum_tsub_comm ν μ).trans_le (closeTo_iff_tsum_tsub_le.1 h)

/-- Statistical closeness is preserved by postprocessing. -/
theorem CloseTo.map {α : Type*} {β : Type*} {μ ν : PMF α} {ε : ℝ≥0∞}
    (h : CloseTo μ ν ε) (f : α → β) :
    CloseTo (μ.map f) (ν.map f) ε := fun event => by
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' event)

/-- Statistical closeness errors add along a chain. -/
theorem CloseTo.trans {α : Type*} {μ ν ρ : PMF α} {ε δ : ℝ≥0∞} (h₁ : CloseTo μ ν ε)
    (h₂ : CloseTo ν ρ δ) : CloseTo μ ρ (ε + δ) := fun event =>
  (h₁ event).trans <| by
    rw [add_comm ε δ, ← add_assoc]
    exact add_le_add (h₂ event) le_rfl

/-- Data processing in the first stage: replacing `μ` by an `ε`-close `ν` before a common
randomized continuation `f` preserves `ε`-closeness, without finiteness assumptions. -/
theorem CloseTo.bind_left {α : Type*} {β : Type*} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε)
    (f : α → PMF β) : CloseTo (μ.bind f) (ν.bind f) ε := fun event => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact (PMF.tsum_mul_le_tsum_mul_add_tsum_tsub μ ν fun a =>
    PMF.toOuterMeasure_le_one (f a) event).trans (add_le_add_right (closeTo_iff_tsum_tsub_le.1 h) _)

/-- Pointwise statistical closeness of continuations on `μ.support` is preserved across
`PMF.bind`. -/
theorem CloseTo.bind_right {α : Type*} {β : Type*} (μ : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, CloseTo (f a) (g a) ε) :
    CloseTo (μ.bind f) (μ.bind g) ε := fun event => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact (PMF.tsum_mul_mono_support μ fun a ha => h a ha event).trans_eq (by
    simpa only [one_mul] using PMF.tsum_mul_affine μ (fun a => (g a).toOuterMeasure event) 1 ε)

/-- Combining `CloseTo.bind_left` and `CloseTo.bind_right` adds the first-stage and continuation
errors. -/
theorem CloseTo.bind {α : Type*} {β : Type*} {μ ν : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (h₁ : CloseTo μ ν ε) (h₂ : ∀ a ∈ ν.support, CloseTo (f a) (g a) δ) :
    CloseTo (μ.bind f) (ν.bind g) (ε + δ) :=
  (h₁.bind_left f).trans (CloseTo.bind_right ν h₂)

/-- Closeness within a real tolerance `ε ≥ 0` bounds the real difference of the probabilities of
every event by `ε`. -/
theorem CloseTo.abs_toReal_sub_le {β : Type*} {μ ν : PMF β} {ε : ℝ} (hε : 0 ≤ ε)
    (h : CloseTo μ ν (ENNReal.ofReal ε)) (E : Set β) :
    |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤ ε := by
  have h₁ := h E
  have h₂ := h.symm E
  ennreal_to_real at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A law dominating `(1 - ε) * ν` pointwise in `ℝ≥0∞` is within statistical distance `ε` of `ν`. -/
theorem CloseTo.of_one_sub_mul_le {β : Type*} {μ ν : PMF β} {ε : ℝ≥0∞}
    (h : ∀ b, (1 - ε) * ν b ≤ μ b) :
    CloseTo μ ν ε := by
  refine CloseTo.symm <| closeTo_iff_tsum_tsub_le.2 ?_
  rcases le_total 1 ε with hε | hε
  · exact (PMF.tsum_tsub_le_one ν μ).trans hε
  · calc ∑' b, (ν b - μ b)
        ≤ ∑' b, ε * ν b := tsum_le_tsum fun b => tsub_le_iff_left.2 <|
          (by rw [← add_mul, tsub_add_cancel_of_le hε, one_mul] :
            ν b = (1 - ε) * ν b + ε * ν b).trans_le (add_le_add_left (h b) _)
      _ = ε := by rw [ENNReal.tsum_mul_left, ν.tsum_coe, mul_one]

/-- A law dominating `(1 - ε) ν` pointwise is within statistical distance `ε` of `ν`. -/
theorem CloseTo.of_le_apply {β : Type*} {μ ν : PMF β} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ b, ENNReal.ofReal (1 - ε) * ν b ≤ μ b) :
    CloseTo μ ν (ENNReal.ofReal ε) := by
  refine CloseTo.of_one_sub_mul_le fun b => ?_
  simpa only [ENNReal.ofReal_sub 1 hε, ENNReal.ofReal_one] using h b

/-- `μ` is within statistical distance `ε` of `PMF.pure b` if and only if `{b}ᶜ` has `μ`-measure at
most `ε`. -/
theorem closeTo_pure_iff {β : Type*} {μ : PMF β} {b : β} {ε : ℝ≥0∞} :
    CloseTo μ (PMF.pure b) ε ↔ μ.toOuterMeasure {b}ᶜ ≤ ε := by
  rw [closeTo_iff_tsum_tsub_le, PMF.tsum_tsub_pure]

/-- If `ν` is within statistical distance `δ` of the uniform distribution on a finite nonempty
type `α`, every atom of `ν` has real probability at most `1 / Fintype.card α + δ`. -/
theorem CloseTo.toReal_apply_le_of_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    {ν : PMF α} {δ : ℝ≥0} (h : CloseTo (PMF.uniformOfFintype α) ν δ) (a : α) :
    (ν a).toReal ≤ 1 / Fintype.card α + δ := by
  have ha := h.symm {a}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply] at ha
  ennreal_to_real at ha
  linarith [one_div (Fintype.card α : ℝ)]

end Cslib.Probability
