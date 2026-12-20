/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToReal

/-!
# The coupling inequality and approximate couplings

Two functions of one sample are at statistical distance at most the probability that they differ
(`Cslib.Probability.PMF.dist_map_map_le`). The sample space may be infinite; only the common
codomain is finite.

This module also defines `Cslib.Probability.PMF.CoupledWithin μ ν ε`, stating that two discrete
distributions `μ, ν : PMF α` admit a joint coupling `ω : PMF (α × α)` whose disagreement
probability `ω.toOuterMeasure {p | p.1 ≠ p.2}` is at most `ε`. Every pair admits a maximal
coupling: its disagreement probability is exactly `∑' a, (μ a - ν a)`, so `CoupledWithin` and the
all-event relation `CloseTo` coincide, including on infinite types. The composition
combinators (`refl`, `symm`, `mono`, `zero_iff`, `map`, `map₂`, `bind_of_eq_on`) accompany event,
statistical-distance (`dist_le`, `dist_bind_of_good`), and total-variation-distance (`tvDist_le`)
bounds.

## Main definitions

* `Cslib.Probability.PMF.CoupledWithin`: coupling of two `PMF`s within disagreement probability
  `ε : ℝ≥0∞`.

## Main results

* `Cslib.Probability.PMF.exists_coupling_toOuterMeasure_eq_tsum_tsub`: maximal couplings of
  arbitrary probability mass functions.
* `Cslib.Probability.PMF.coupledWithin_iff_closeTo`: approximate couplings are exactly all-event
  statistical closeness.
* `Cslib.Probability.PMF.CoupledWithin.closeTo`, `Cslib.Probability.CloseTo.coupledWithin`:
  transport bounds between the coupling and all-event formulations.
* `Cslib.Probability.PMF.dist_map_map_le`: the coupling inequality for two maps of a single sample.
* `Cslib.Probability.PMF.dist_bind_of_good`: mixture statistical-distance bound conditioned on a
  good event `good : Set α`.
* `Cslib.Probability.PMF.CoupledWithin.toOuterMeasure_le`,
  `Cslib.Probability.PMF.CoupledWithin.dist_le`,
  `Cslib.Probability.PMF.CoupledWithin.tvDist_le`: event-probability, statistical-distance, and
  total-variation-distance bounds from a coupling.
-/

public section

open MeasureTheory
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.PMF

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

private theorem closeTo_bind_of_good (p : PMF α) {f : α → PMF β} {q : PMF β}
    (good : Set α) {ε : ℝ≥0∞} (hgood : ∀ a ∈ p.support, a ∈ good → CloseTo (f a) q ε) :
    CloseTo (p.bind f) q (p.toOuterMeasure goodᶜ + ε) := fun event => by
  simpa only [add_left_comm] using PMF.toOuterMeasure_bind_failure_le p f good event
    (q.toOuterMeasure event + ε) fun a ha hmem => hgood a ha hmem event

/-- Bounding `dist (p.bind f) q` by splitting `p` across a good event `good : Set α` on which
`dist (f a) q ≤ b` (`0 ≤ b`) and bounding `dist (f a) q ≤ 1` outside `good`. -/
theorem dist_bind_of_good [Finite α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (q : PMF β) (good : Set α) {b : ℝ} (hb : 0 ≤ b)
    (hgood : ∀ a ∈ good, dist (f a) q ≤ b) :
    dist (p.bind f) q ≤ (p.toOuterMeasure goodᶜ).toReal + b := by
  cases nonempty_fintype α
  ennreal_to_real using closeTo_iff_ofReal_dist_le.mp <|
    closeTo_bind_of_good p good fun a _ ha => closeTo_of_dist_le_ofReal (hgood a ha)

/-- Two discrete distributions `μ, ν : PMF α` are *coupled within* `ε : ℝ≥0∞` if there exists a
joint distribution `ω : PMF (α × α)` with marginals `μ` and `ν` whose disagreement probability
`ω.toOuterMeasure {p | p.1 ≠ p.2}` is at most `ε`. -/
@[expose] def CoupledWithin (μ ν : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∃ ω : PMF (α × α),
    ω.map Prod.fst = μ ∧
    ω.map Prod.snd = ν ∧
    ω.toOuterMeasure {p : α × α | p.1 ≠ p.2} ≤ ε

/-- Two probability mass functions on an arbitrary type admit a coupling whose disagreement
probability is exactly their positive-part mass `∑' a, (μ a - ν a)`. The coupling puts
`min (μ a) (ν a)` on the diagonal and independently pairs the two residual masses. -/
theorem exists_coupling_toOuterMeasure_eq_tsum_tsub (μ ν : PMF α) :
    ∃ ω : PMF (α × α), ω.map Prod.fst = μ ∧ ω.map Prod.snd = ν ∧
      ω.toOuterMeasure {p | p.1 ≠ p.2} = ∑' a, (μ a - ν a) := by
  classical
  let δ : ℝ≥0∞ := ∑' a, (μ a - ν a)
  have hδf : ∑' a, (ν a - μ a) = δ := tsum_tsub_comm ν μ
  have hcancel (x : ℝ≥0∞) (hx : δ = 0 → x = 0) : x * δ * δ⁻¹ = x := by
    by_cases hδ : δ = 0
    · simp [hx hδ]
    · rw [mul_assoc, ENNReal.mul_inv_cancel hδ (tsum_tsub_ne_top μ ν), mul_one]
  let w : α × α → ℝ≥0∞ := fun p =>
    (if p.1 = p.2 then min (μ p.1) (ν p.1) else 0) + (μ p.1 - ν p.1) * (ν p.2 - μ p.2) * δ⁻¹
  have hrow (a : α) : ∑' b, w (a, b) = μ a := by
    simp only [w, tsum_add, tsum_ite_eq', ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hδf]
    rw [hcancel _ fun h => (tsum_eq_zero_iff.mp h) a, add_comm, tsub_add_min]
  have hcol (b : α) : ∑' a, w (a, b) = ν b := by
    simp only [w, tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right]
    change min (μ b) (ν b) + (δ * (ν b - μ b)) * δ⁻¹ = ν b
    rw [mul_comm δ, hcancel _ fun h => (tsum_eq_zero_iff.mp (hδf.trans h)) b, add_comm, min_comm,
      tsub_add_min]
  let ω : PMF (α × α) :=
    ⟨w, CompleteLattice.summable.hasSum_iff.mpr (by rw [tsum_prod', tsum_congr hrow, μ.tsum_coe])⟩
  refine ⟨ω, PMF.ext fun a => ?_, PMF.ext fun b => ?_, ?_⟩
  · rw [PMF.map_apply, tsum_prod', tsum_comm]
    simp only [ω, tsum_ite_eq']
    exact hrow a
  · rw [PMF.map_apply, tsum_prod']
    simp only [ω, tsum_ite_eq']
    exact hcol b
  · have hind (p : α × α) :
        Set.indicator {p : α × α | p.1 ≠ p.2} ω p = (μ p.1 - ν p.1) * (ν p.2 - μ p.2) * δ⁻¹ := by
      by_cases hp : p.1 = p.2
      · rw [Set.indicator_of_notMem (by simpa using hp), hp]
        rcases le_total (μ p.2) (ν p.2) with h | h <;> simp [tsub_eq_zero_of_le h]
      · rw [Set.indicator_of_mem hp]
        change w p = _
        simp only [w, hp, ite_false, zero_add]
    rw [PMF.toOuterMeasure_apply, tsum_congr hind, tsum_prod']
    simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hδf]
    exact hcancel δ id

namespace CoupledWithin

/-- Coupling inequality for events: if `CoupledWithin μ ν ε`, then for every event `S : Set α`,
`μ.toOuterMeasure S ≤ ν.toOuterMeasure S + ε`. -/
theorem toOuterMeasure_le {μ ν : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin μ ν ε) (S : Set α) :
    μ.toOuterMeasure S ≤ ν.toOuterMeasure S + ε := by
  obtain ⟨ω, rfl, rfl, hω⟩ := h
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  have hsub : Prod.fst ⁻¹' S ⊆ Prod.snd ⁻¹' S ∪ {p : α × α | p.1 ≠ p.2} := fun p hp =>
    (em (p.1 = p.2)).imp (fun heq : p.1 = p.2 => show p.2 ∈ S from heq ▸ hp) id
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hω))

/-- A coupling with disagreement probability at most `ε` witnesses all-events statistical
closeness with the same error. -/
theorem closeTo {μ ν : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin μ ν ε) : CloseTo μ ν ε :=
  h.toOuterMeasure_le

end CoupledWithin

/-- Approximate coupling and all-events statistical closeness coincide for arbitrary probability
mass functions, including distributions with infinite support. -/
theorem coupledWithin_iff_closeTo {μ ν : PMF α} {ε : ℝ≥0∞} :
    CoupledWithin μ ν ε ↔ CloseTo μ ν ε := by
  refine ⟨CoupledWithin.closeTo, fun h => ?_⟩
  obtain ⟨ω, hfst, hsnd, hω⟩ := exists_coupling_toOuterMeasure_eq_tsum_tsub μ ν
  exact ⟨ω, hfst, hsnd, hω.trans_le (closeTo_iff_tsum_tsub_le.mp h)⟩

end Cslib.Probability.PMF

namespace Cslib.Probability

/-- All-events statistical closeness supplies a joint coupling with the same disagreement bound. -/
theorem CloseTo.coupledWithin {α : Type*} {μ ν : PMF α} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) :
    PMF.CoupledWithin μ ν ε :=
  PMF.coupledWithin_iff_closeTo.mpr h

end Cslib.Probability

namespace Cslib.Probability.PMF.CoupledWithin

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Every distribution is coupled with itself within `0`. -/
theorem refl (μ : PMF α) : CoupledWithin μ μ 0 :=
  (CloseTo.refl μ).coupledWithin

/-- Symmetry of `CoupledWithin`. -/
theorem symm {μ ν : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin μ ν ε) :
    CoupledWithin ν μ ε :=
  h.closeTo.symm.coupledWithin

/-- Monotonicity of `CoupledWithin` in the error bound `ε`. -/
theorem mono {μ ν : PMF α} {ε₁ ε₂ : ℝ≥0∞} (h : CoupledWithin μ ν ε₁) (hε : ε₁ ≤ ε₂) :
    CoupledWithin μ ν ε₂ :=
  Exists.imp (fun _ ⟨h₁, h₂, hω⟩ => ⟨h₁, h₂, hω.trans hε⟩) h

/-- `CoupledWithin μ ν 0` holds if and only if `μ = ν`. -/
@[simp]
theorem zero_iff {μ ν : PMF α} : CoupledWithin μ ν 0 ↔ μ = ν := by
  refine ⟨?_, fun h => h ▸ refl μ⟩
  rintro ⟨ω, rfl, rfl, hω⟩
  have hdisj := (PMF.toOuterMeasure_apply_eq_zero_iff ω _).mp (nonpos_iff_eq_zero.mp hω)
  exact map_congr_on_support ω Prod.fst Prod.snd fun p hp =>
    of_not_not (Set.disjoint_left.mp hdisj hp)

/-- Deterministic postprocessing preserves `CoupledWithin` with the same error bound. -/
theorem map {μ ν : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin μ ν ε) (f : α → β) :
    CoupledWithin (μ.map f) (ν.map f) ε :=
  (h.closeTo.map f).coupledWithin

/-- Composing two independent couplings via `g : α → β → γ` adds their disagreement bounds. -/
theorem map₂ {μ₁ ν₁ : PMF α} {μ₂ ν₂ : PMF β} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : CoupledWithin μ₁ ν₁ ε₁) (h₂ : CoupledWithin μ₂ ν₂ ε₂)
    (g : α → β → γ) :
    CoupledWithin
      (μ₁.bind fun a => μ₂.map (g a))
      (ν₁.bind fun a => ν₂.map (g a))
      (ε₁ + ε₂) :=
  (h₁.closeTo.bind fun a _ => h₂.closeTo.map (g a)).coupledWithin

/-- If a mixture `p.bind f` agrees with `q` on every `a ∈ p.support` belonging to a good event
`good : Set α`, then `p.bind f` is coupled with `q` within `p.toOuterMeasure goodᶜ`. -/
theorem bind_of_eq_on {p : PMF α} {f : α → PMF β} {q : PMF β} (good : Set α)
    (hgood : ∀ a ∈ p.support, a ∈ good → f a = q) :
    CoupledWithin (p.bind f) q (p.toOuterMeasure goodᶜ) :=
  CloseTo.coupledWithin <| by
    simpa only [add_zero] using closeTo_bind_of_good p (f := f) (q := q) good (ε := 0)
      fun a ha h => by simp [hgood a ha h]

/-- On a finite type, `CoupledWithin μ ν ε` (with `ε ≠ ⊤`) bounds the statistical distance
`dist μ ν ≤ ε.toReal`. -/
theorem dist_le [Fintype α] {μ ν : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin μ ν ε) (hε : ε ≠ ⊤) :
    dist μ ν ≤ ε.toReal := by
  ennreal_to_real using closeTo_iff_ofReal_dist_le.mp h.closeTo

/-- On a measurable singleton space, `CoupledWithin μ ν ε` (with `ε ≠ ⊤`) bounds the
total variation distance `tvDist μ.toMeasure ν.toMeasure ≤ 2 * ε.toReal`. -/
theorem tvDist_le [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : PMF α} {ε : ℝ≥0∞} (h : CoupledWithin μ ν ε) (hε : ε ≠ ⊤) :
    tvDist μ.toMeasure ν.toMeasure ≤ 2 * ε.toReal := by
  rw [tvDist]
  ennreal_to_real using closeTo_iff_etvDist_le.mp h.closeTo

end Cslib.Probability.PMF.CoupledWithin

namespace Cslib.Probability.PMF

/-- **Coupling inequality.** Two functions of the same sample are at statistical distance at most
the probability that they differ. -/
theorem dist_map_map_le {α : Type*} {β : Type*} [Fintype β] (p : PMF α) (f g : α → β) :
    dist (p.map f) (p.map g) ≤ (p.toOuterMeasure {a | f a ≠ g a}).toReal :=
  CoupledWithin.dist_le
    ⟨p.map fun a => (f a, g a), by simp only [PMF.map_comp, Function.comp_def],
      by simp only [PMF.map_comp, Function.comp_def], (PMF.toOuterMeasure_map_apply _ _ _).le⟩
    (toOuterMeasure_ne_top _ _)

end Cslib.Probability.PMF
