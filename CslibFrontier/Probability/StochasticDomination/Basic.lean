/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.CDF
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# First-order stochastic domination

First-order stochastic domination on preordered measurable spaces and on probability mass
functions, with characterizations via upper sets, intervals, `ProbabilityTheory.cdf`, monotone
Lebesgue integrals, and monotone Bochner integrals, plus pushforward, monadic bind, addition,
and coupling closure properties.

## Main definitions

* `Cslib.Probability.StochasticallyDominates`: first-order stochastic order on `Measure α`,
  requiring `ν U ≤ μ U` for every measurable upper set `U`.
* `Cslib.Probability.PMF.StochasticallyDominates`: first-order stochastic order on `PMF α`,
  requiring `q.toOuterMeasure U ≤ p.toOuterMeasure U` for every upper set `U`.

## Main results

* `Cslib.Probability.StochasticallyDominates.lintegral_le`,
  `Cslib.Probability.stochasticallyDominates_iff_lintegral`: characterization by monotone
  Lebesgue integrals.
* `Cslib.Probability.StochasticallyDominates.integral_le`,
  `Cslib.Probability.stochasticallyDominates_iff_integral`: characterization by integrable
  monotone real functions on probability measures.
* `Cslib.Probability.stochasticallyDominates_nat_iff_Ici`,
  `Cslib.Probability.stochasticallyDominates_nat_iff_Iio`,
  `Cslib.Probability.stochasticallyDominates_real_iff_cdf`: specializations to `ℕ` and `ℝ`.
* `Cslib.Probability.StochasticallyDominates.map`,
  `Cslib.Probability.StochasticallyDominates.bind`,
  `Cslib.Probability.StochasticallyDominates.add_prod`,
  `Cslib.Probability.StochasticallyDominates.of_ae_le`: functorial, monadic, additive, and
  coupling closure.
-/

public section

namespace Cslib.Probability

open MeasureTheory
open scoped BigOperators ENNReal

section MeasureOrder

/-- First-order stochastic domination on `Measure α`: `μ` stochastically dominates `ν` when every
measurable upper set has at least as much `μ`-measure as `ν`-measure. -/
@[expose]
def StochasticallyDominates {α : Type*} [MeasurableSpace α] [Preorder α]
    (μ ν : Measure α) : Prop :=
  ∀ U : Set α, MeasurableSet U → IsUpperSet U → ν U ≤ μ U

namespace StochasticallyDominates

section Preorder

variable {α : Type*} [MeasurableSpace α] [Preorder α] {μ ν ρ : Measure α}

/-- Unfold stochastic domination on a measurable upper set. -/
theorem measure_le (h : StochasticallyDominates μ ν) {U : Set α}
    (hUm : MeasurableSet U) (hU : IsUpperSet U) : ν U ≤ μ U :=
  h U hUm hU

/-- Reflexivity of stochastic domination. -/
@[refl]
theorem refl (μ : Measure α) : StochasticallyDominates μ μ :=
  fun _ _ _ => le_rfl

/-- Transitivity of stochastic domination. -/
theorem trans (h₁ : StochasticallyDominates μ ν) (h₂ : StochasticallyDominates ν ρ) :
    StochasticallyDominates μ ρ :=
  fun U hUm hU => (h₂ U hUm hU).trans (h₁ U hUm hU)

instance : Trans (StochasticallyDominates (α := α)) (StochasticallyDominates (α := α))
    (StochasticallyDominates (α := α)) where
  trans h₁ h₂ := h₁.trans h₂

/-- Closed upper rays `Set.Ici a` have larger measure under a dominating measure. -/
theorem Ici_le [TopologicalSpace α] [OrderClosedTopology α] [OpensMeasurableSpace α]
    (h : StochasticallyDominates μ ν) (a : α) :
    ν (Set.Ici a) ≤ μ (Set.Ici a) :=
  h _ measurableSet_Ici (IsUpperSet.Ici a)

/-- Open upper rays `Set.Ioi a` have larger measure under a dominating measure. -/
theorem Ioi_le {α : Type*} [MeasurableSpace α] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [OpensMeasurableSpace α] {μ ν : Measure α}
    (h : StochasticallyDominates μ ν) (a : α) :
    ν (Set.Ioi a) ≤ μ (Set.Ioi a) :=
  h _ measurableSet_Ioi (IsUpperSet.Ioi a)

/-- Finite-measure `.real` inequality on any measurable upper set. -/
theorem real_le [IsFiniteMeasure μ] (h : StochasticallyDominates μ ν) {U : Set α}
    (hUm : MeasurableSet U) (hU : IsUpperSet U) :
    ν.real U ≤ μ.real U := by
  ennreal_to_real using h U hUm hU

/-- Finite-measure `.real` inequality on `Set.Ici a`. -/
theorem real_Ici_le [TopologicalSpace α] [OrderClosedTopology α] [OpensMeasurableSpace α]
    [IsFiniteMeasure μ] (h : StochasticallyDominates μ ν) (a : α) :
    ν.real (Set.Ici a) ≤ μ.real (Set.Ici a) :=
  h.real_le measurableSet_Ici (IsUpperSet.Ici a)

/-- Finite-measure `.real` inequality on `Set.Ioi a`. -/
theorem real_Ioi_le {α : Type*} [MeasurableSpace α] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [OpensMeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] (h : StochasticallyDominates μ ν) (a : α) :
    ν.real (Set.Ioi a) ≤ μ.real (Set.Ioi a) :=
  h.real_le measurableSet_Ioi (IsUpperSet.Ioi a)

private theorem measure_compl_le_of_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (huniv : μ Set.univ = ν Set.univ)
    {s : Set α} (hs : MeasurableSet s) (h : ν s ≤ μ s) : μ sᶜ ≤ ν sᶜ := by
  rw [measure_compl hs (measure_ne_top _ _), measure_compl hs (measure_ne_top _ _), huniv]
  exact tsub_le_tsub_left h _

private theorem forall_Ioi_le_iff_Iic_le {α : Type*} [MeasurableSpace α] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [OpensMeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ x : α, ν (Set.Ioi x) ≤ μ (Set.Ioi x)) ↔ ∀ x : α, μ (Set.Iic x) ≤ ν (Set.Iic x) :=
  ⟨fun h x => Set.compl_Ioi (a := x) ▸ measure_compl_le_of_le (by simp) measurableSet_Ioi (h x),
    fun h x => Set.compl_Iic (a := x) ▸ measure_compl_le_of_le (by simp) measurableSet_Iic (h x)⟩

/-- A dominating probability measure assigns no more mass to `Set.Iic a` than the dominated
probability measure. -/
theorem le_Iic {α : Type*} [MeasurableSpace α] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [OpensMeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochasticallyDominates μ ν)
    (a : α) :
    μ (Set.Iic a) ≤ ν (Set.Iic a) :=
  Set.compl_Ioi (a := a) ▸ measure_compl_le_of_le (by simp) measurableSet_Ioi (h.Ioi_le a)

/-- Real-valued version of `StochasticallyDominates.le_Iic`. -/
theorem le_real_Iic {α : Type*} [MeasurableSpace α] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [OpensMeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochasticallyDominates μ ν)
    (a : α) :
    μ.real (Set.Iic a) ≤ ν.real (Set.Iic a) := by
  ennreal_to_real using h.le_Iic a

/-- A dominating probability measure assigns no more mass to `Set.Iio a` than the dominated
probability measure. -/
theorem le_Iio {α : Type*} [MeasurableSpace α] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [OpensMeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochasticallyDominates μ ν)
    (a : α) :
    μ (Set.Iio a) ≤ ν (Set.Iio a) :=
  Set.compl_Ici (a := a) ▸ measure_compl_le_of_le (by simp) measurableSet_Ici (h.Ici_le a)

/-- Real-valued version of `StochasticallyDominates.le_Iio`. -/
theorem le_real_Iio {α : Type*} [MeasurableSpace α] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [OpensMeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochasticallyDominates μ ν)
    (a : α) :
    μ.real (Set.Iio a) ≤ ν.real (Set.Iio a) := by
  ennreal_to_real using h.le_Iio a

/-- First-order stochastic domination implies `∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ` for every
measurable monotone function `f : α → ℝ≥0∞`. -/
theorem lintegral_le (h : StochasticallyDominates μ ν)
    {f : α → ℝ≥0∞} (hf : Measurable f) (hf_mono : Monotone f) :
    ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ := by
  rw [lintegral_eq_lintegral_measure_ofReal_le ν hf.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le μ hf.aemeasurable]
  exact lintegral_mono fun t => h _ (measurableSet_le measurable_const hf) fun _ _ hxy hx =>
    hx.trans (hf_mono hxy)

/-- Reverse inequality for measurable antitone functions `g : α → ℝ≥0∞` when `μ` and `ν` have
equal finite total mass (for instance, probability measures). -/
theorem lintegral_le_of_antitone [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : StochasticallyDominates μ ν) (huniv : μ Set.univ = ν Set.univ)
    {g : α → ℝ≥0∞} (hg : Measurable g) (hg_anti : Antitone g) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂ν := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hg.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le ν hg.aemeasurable]
  refine lintegral_mono fun t => ?_
  have hLm : MeasurableSet {x | ENNReal.ofReal t ≤ g x} := measurableSet_le measurable_const hg
  simpa only [compl_compl] using measure_compl_le_of_le huniv hLm.compl
    (h _ hLm.compl fun _ _ hxy hx hy => hx (hy.trans (hg_anti hxy)))

/-- First-order stochastic domination on probability measures implies `∫ x, f x ∂ν ≤ ∫ x, f x ∂μ`
for every integrable measurable monotone function `f : α → ℝ`. -/
theorem integral_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StochasticallyDominates μ ν) {f : α → ℝ} (hf : Measurable f) (hf_mono : Monotone f)
    (hfiμ : Integrable f μ) (hfiν : Integrable f ν) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfiν,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfiμ]
  exact sub_le_sub
    (ENNReal.toReal_mono hfiμ.lintegral_lt_top.ne <|
      h.lintegral_le (by fun_prop) fun _ _ hxy => ENNReal.ofReal_le_ofReal (hf_mono hxy))
    (ENNReal.toReal_mono hfiν.neg.lintegral_lt_top.ne <|
      h.lintegral_le_of_antitone (by simp) (by fun_prop) fun _ _ hxy =>
        ENNReal.ofReal_le_ofReal (neg_le_neg (hf_mono hxy)))

/-- Nonnegative measurable monotone functions satisfy `∫ x, f x ∂ν ≤ ∫ x, f x ∂μ` without requiring
`μ univ = ν univ` or `Integrable f ν`. -/
theorem integral_le_of_nonneg (h : StochasticallyDominates μ ν)
    {f : α → ℝ} (hf : Measurable f) (hf_mono : Monotone f) (hf0 : ∀ x, 0 ≤ f x)
    (hfiμ : Integrable f μ) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfiμ.lintegral_lt_top.ne <|
    h.lintegral_le (by fun_prop) fun _ _ hxy => ENNReal.ofReal_le_ofReal (hf_mono hxy)

/-- Pointwise a.e. ordering `Y ≤ᵐ[π] X` induces stochastic domination of pushforward laws. -/
theorem of_ae_le {γ : Type*} [MeasurableSpace γ] {π : Measure γ} {X Y : γ → α}
    (hX : Measurable X) (hY : Measurable Y) (hle : ∀ᵐ ω ∂π, Y ω ≤ X ω) :
    StochasticallyDominates (π.map X) (π.map Y) := by
  intro U hUm hU
  rw [Measure.map_apply hY hUm, Measure.map_apply hX hUm]
  exact measure_mono_ae (hle.mono fun ω hω hmem => hU hω hmem)

/-- A monotone coupling `π` on `α × α` (`p.2 ≤ p.1` a.e.) induces stochastic domination of the
first marginal over the second marginal. -/
theorem of_coupling {π : Measure (α × α)} (hle : ∀ᵐ p ∂π, p.2 ≤ p.1) :
    StochasticallyDominates (π.map Prod.fst) (π.map Prod.snd) :=
  of_ae_le measurable_fst measurable_snd hle

/-- Monotone pushforward preserves stochastic domination. -/
theorem map {β : Type*} [MeasurableSpace β] [Preorder β] (h : StochasticallyDominates μ ν)
    {f : α → β} (hf : Measurable f) (hf_mono : Monotone f) :
    StochasticallyDominates (μ.map f) (ν.map f) := by
  intro U hUm hU
  rw [Measure.map_apply hf hUm, Measure.map_apply hf hUm]
  exact h (f ⁻¹' U) (hf hUm) (fun _ _ hxy hx => hU (hf_mono hxy) hx)

/-- Pushing forward along `Nat.cast : ℕ → ℝ` preserves stochastic domination. -/
theorem map_natCast {μ ν : Measure ℕ} (h : StochasticallyDominates μ ν) :
    StochasticallyDominates (μ.map (Nat.cast : ℕ → ℝ)) (ν.map Nat.cast) :=
  h.map measurable_from_top Nat.mono_cast

/-- Monadic bind preserves stochastic domination when the dominating kernel is pointwise larger and
monotone in the conditioning state. -/
theorem bind {β : Type*} [MeasurableSpace β] [Preorder β]
    (hμν : StochasticallyDominates μ ν) {κ η : α → Measure β}
    (hκ : Measurable κ) (hη : Measurable η)
    (hpt : ∀ a, StochasticallyDominates (κ a) (η a))
    (hmono : ∀ ⦃a₁ a₂ : α⦄, a₁ ≤ a₂ → StochasticallyDominates (κ a₂) (κ a₁)) :
    StochasticallyDominates (μ.bind κ) (ν.bind η) := by
  intro U hUm hU
  rw [Measure.bind_apply hUm hη.aemeasurable, Measure.bind_apply hUm hκ.aemeasurable]
  exact (lintegral_mono fun a => hpt a U hUm hU).trans <|
    hμν.lintegral_le ((Measure.measurable_coe hUm).comp hκ) fun _ _ hle => hmono hle U hUm hU

/-- Variant of `StochasticallyDominates.bind` where the dominated kernel `η` is monotone in the
conditioning state. -/
theorem bind_of_snd_monotone {β : Type*} [MeasurableSpace β] [Preorder β]
    (hμν : StochasticallyDominates μ ν) {κ η : α → Measure β}
    (hκ : Measurable κ) (hη : Measurable η)
    (hpt : ∀ a, StochasticallyDominates (κ a) (η a))
    (hmono : ∀ ⦃a₁ a₂ : α⦄, a₁ ≤ a₂ → StochasticallyDominates (η a₂) (η a₁)) :
    StochasticallyDominates (μ.bind κ) (ν.bind η) := by
  intro U hUm hU
  rw [Measure.bind_apply hUm hη.aemeasurable, Measure.bind_apply hUm hκ.aemeasurable]
  exact (hμν.lintegral_le ((Measure.measurable_coe hUm).comp hη)
      fun _ _ hle => hmono hle U hUm hU).trans <|
    lintegral_mono fun a => hpt a U hUm hU

/-- Independent addition preserves stochastic domination on ordered additive monoids. -/
theorem add_prod {α : Type*} [MeasurableSpace α] [Preorder α] [AddCommMonoid α]
    [AddLeftMono α] [AddRightMono α] [MeasurableAdd₂ α]
    {μ₁ μ₂ ν₁ ν₂ : Measure α} [SFinite μ₂] [SFinite ν₂]
    (h₁ : StochasticallyDominates μ₁ ν₁) (h₂ : StochasticallyDominates μ₂ ν₂) :
    StochasticallyDominates ((μ₁.prod μ₂).map fun p => p.1 + p.2)
      ((ν₁.prod ν₂).map fun p => p.1 + p.2) := by
  intro U hUm hU
  have hpre : MeasurableSet ((fun p : α × α => p.1 + p.2) ⁻¹' U) := measurable_add hUm
  rw [Measure.map_apply measurable_add hUm, Measure.map_apply measurable_add hUm,
    Measure.prod_apply hpre, Measure.prod_apply hpre]
  exact (lintegral_mono fun _ => h₂ _ (measurable_prodMk_left hpre) fun _ _ hy =>
      hU (add_le_add_right hy _)).trans <|
    h₁.lintegral_le (measurable_measure_prodMk_left hpre) fun _ _ hx =>
      measure_mono fun _ => hU (add_le_add_left hx _)

end Preorder

end StochasticallyDominates

section Characterizations

/-- Stochastic domination of measures is equivalent to domination of all measurable
monotone Lebesgue integrals. -/
theorem stochasticallyDominates_iff_lintegral {α : Type*} [MeasurableSpace α] [Preorder α]
    {μ ν : Measure α} :
    StochasticallyDominates μ ν ↔
      ∀ f : α → ℝ≥0∞, Measurable f → Monotone f → ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ := by
  refine ⟨fun h _ hf hf_mono => h.lintegral_le hf hf_mono, fun h U hUm hU => ?_⟩
  have hind_mono : Monotone (U.indicator (1 : α → ℝ≥0∞)) := fun x y hxy => by
    by_cases hx : x ∈ U <;> simp [hx, hU hxy]
  simpa [lintegral_indicator hUm] using h (U.indicator 1) (measurable_one.indicator hUm) hind_mono

/-- Stochastic domination of probability measures is equivalent to domination of all integrable
measurable monotone real expectations. -/
theorem stochasticallyDominates_iff_integral {α : Type*} [MeasurableSpace α] [Preorder α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔
      ∀ f : α → ℝ, Measurable f → Monotone f → Integrable f μ → Integrable f ν →
        ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  refine ⟨fun h _ hf hf_mono hfiμ hfiν => h.integral_le hf hf_mono hfiμ hfiν, fun h U hUm hU => ?_⟩
  have hind_mono : Monotone (U.indicator (1 : α → ℝ)) := fun x y hxy => by
    by_cases hx : x ∈ U
    · simp [hx, hU hxy hx]
    · by_cases hy : y ∈ U <;> simp [hx, hy]
  have hreal : ν.real U ≤ μ.real U := by
    simpa [integral_indicator_one hUm] using h (U.indicator 1) (measurable_one.indicator hUm)
      hind_mono ((integrable_const 1).indicator hUm) ((integrable_const 1).indicator hUm)
  ennreal_to_real using hreal

/-- Stochastic domination on `ℕ` is equivalent to upper-tail comparison on `Set.Ici n`. -/
theorem stochasticallyDominates_nat_iff_Ici {μ ν : Measure ℕ} :
    StochasticallyDominates μ ν ↔ ∀ n : ℕ, ν (Set.Ici n) ≤ μ (Set.Ici n) := by
  refine ⟨fun h n => h.Ici_le n, fun h U _ hU => ?_⟩
  rcases hU.eq_empty_or_Ici with rfl | ⟨n, rfl⟩
  · simp
  · exact h n

/-- Stochastic domination of probability measures on `ℕ` is equivalent to strict upper-tail
comparison on `Set.Ioi n`. -/
theorem stochasticallyDominates_nat_iff_Ioi {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔ ∀ n : ℕ, ν (Set.Ioi n) ≤ μ (Set.Ioi n) := by
  rw [stochasticallyDominates_nat_iff_Ici]
  have hIoi (n : ℕ) : Set.Ioi n = Set.Ici (n + 1) := Set.ext fun _ => Iff.rfl
  exact ⟨fun h n => hIoi n ▸ h (n + 1),
    fun h => Nat.rec (by simp [Set.Ici]) fun n _ => hIoi n ▸ h n⟩

/-- Stochastic domination of probability measures on `ℕ` is equivalent to lower-tail comparison on
`Set.Iic n`. -/
theorem stochasticallyDominates_nat_iff_Iic {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔ ∀ n : ℕ, μ (Set.Iic n) ≤ ν (Set.Iic n) :=
  stochasticallyDominates_nat_iff_Ioi.trans StochasticallyDominates.forall_Ioi_le_iff_Iic_le

/-- Stochastic domination of probability measures on `ℕ` is equivalent to strict lower-tail
comparison on `Set.Iio n`. -/
theorem stochasticallyDominates_nat_iff_Iio {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔ ∀ n : ℕ, μ (Set.Iio n) ≤ ν (Set.Iio n) := by
  rw [stochasticallyDominates_nat_iff_Ici]
  exact ⟨fun h n => Set.compl_Ici (a := n) ▸
      StochasticallyDominates.measure_compl_le_of_le (by simp) measurableSet_Ici (h n),
    fun h n => Set.compl_Iio (a := n) ▸
      StochasticallyDominates.measure_compl_le_of_le (by simp) measurableSet_Iio (h n)⟩

/-- Mutual stochastic domination of finite measures on `ℕ` implies equality. -/
theorem StochasticallyDominates.antisymm_nat {μ ν : Measure ℕ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : StochasticallyDominates μ ν) (h₂ : StochasticallyDominates ν μ) :
    μ = ν := by
  refine Measure.ext_of_singleton fun n => ?_
  have hIci (m : ℕ) : μ (Set.Ici m) = ν (Set.Ici m) := le_antisymm (h₂.Ici_le m) (h₁.Ici_le m)
  have hset : ({n} : Set ℕ) = Set.Ici n \ Set.Ici (n + 1) := Set.ext fun _ => by simp; omega
  have hsub : Set.Ici (n + 1) ⊆ Set.Ici n := Set.Ici_subset_Ici.mpr (Nat.le_succ n)
  rw [hset, measure_sdiff hsub measurableSet_Ici.nullMeasurableSet (measure_ne_top μ _),
    measure_sdiff hsub measurableSet_Ici.nullMeasurableSet (measure_ne_top ν _),
    hIci n, hIci (n + 1)]

private theorem isUpperSet_real_eq {U : Set ℝ} (hU : IsUpperSet U) :
    U = ∅ ∨ U = Set.univ ∨ ∃ a : ℝ, U = Set.Ici a ∨ U = Set.Ioi a := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  rcases eq_or_ne U Set.univ with rfl | huniv
  · exact Or.inr (Or.inl rfl)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem U).mp huniv
  have hbb : BddBelow U := ⟨b, fun _ hx => not_lt.1 fun hlt => hb (hU hlt.le hx)⟩
  have hIoi : Set.Ioi (sInf U) ⊆ U := fun _ hx =>
    ((csInf_lt_iff hbb hne).mp hx).elim fun _ ⟨hu, hux⟩ => hU hux.le hu
  have hIci : U ⊆ Set.Ici (sInf U) := fun _ hx => csInf_le hbb hx
  by_cases ha : sInf U ∈ U
  · exact Or.inr (Or.inr ⟨sInf U, Or.inl (le_antisymm hIci fun _ hx =>
      (eq_or_lt_of_le hx).elim (· ▸ ha) (hIoi ·))⟩)
  · exact Or.inr (Or.inr ⟨sInf U, Or.inr (le_antisymm (fun _ hx =>
      lt_of_le_of_ne (hIci hx) fun hEq => ha (hEq ▸ hx)) hIoi)⟩)

/-- Stochastic domination of probability measures on `ℝ` is equivalent to upper-tail comparison on
`Set.Ici x`. -/
theorem stochasticallyDominates_real_iff_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔ ∀ x : ℝ, ν (Set.Ici x) ≤ μ (Set.Ici x) := by
  refine ⟨fun h x => h.Ici_le x, fun h U _ hU => ?_⟩
  rcases isUpperSet_real_eq hU with rfl | rfl | ⟨a, rfl | rfl⟩
  · simp
  · simp
  · exact h a
  · obtain ⟨u, hanti, hlt, hlim⟩ := exists_seq_strictAnti_tendsto a
    have hmono : Monotone fun n => Set.Ici (u n) :=
      fun _ _ hij => Set.Ici_subset_Ici.mpr (hanti.antitone hij)
    rw [← iUnion_Ici_eq_Ioi_of_lt_of_tendsto hlt hlim, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_mono fun n => h _

/-- Stochastic domination of probability measures on `ℝ` is equivalent to strict upper-tail
comparison on `Set.Ioi x`. -/
theorem stochasticallyDominates_real_iff_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔ ∀ x : ℝ, ν (Set.Ioi x) ≤ μ (Set.Ioi x) := by
  refine ⟨fun h x => h.Ioi_le x, fun h => stochasticallyDominates_real_iff_Ici.mpr fun a => ?_⟩
  obtain ⟨u, hmono, hlt, hlim⟩ := exists_seq_strictMono_tendsto a
  have hIeq : Set.Ici a = ⋂ n, Set.Ioi (u n) := Set.ext fun _ => by
    simp only [Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
    exact ⟨fun hy n => (hlt n).trans_le hy, fun hy => le_of_tendsto' hlim fun n => (hy n).le⟩
  have hanti : Antitone fun n => Set.Ioi (u n) :=
    fun _ _ hij => Set.Ioi_subset_Ioi (hmono.monotone hij)
  rw [hIeq,
    hanti.measure_iInter (fun _ => measurableSet_Ioi.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
    hanti.measure_iInter (fun _ => measurableSet_Ioi.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact iInf_mono fun n => h _

/-- Stochastic domination of probability measures on `ℝ` is equivalent to lower-tail comparison on
`Set.Iic x`. -/
theorem stochasticallyDominates_real_iff_Iic {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔ ∀ x : ℝ, μ (Set.Iic x) ≤ ν (Set.Iic x) :=
  stochasticallyDominates_real_iff_Ioi.trans StochasticallyDominates.forall_Ioi_le_iff_Iic_le

/-- Stochastic domination of probability measures on `ℝ` is equivalent to pointwise comparison of
cumulative distribution functions. -/
theorem stochasticallyDominates_real_iff_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticallyDominates μ ν ↔
      ∀ x : ℝ, ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf ν x := by
  rw [stochasticallyDominates_real_iff_Iic]
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
    ennreal_to_real using h x
  · simpa only [ProbabilityTheory.ofReal_cdf] using ENNReal.ofReal_le_ofReal (h x)

/-- Mutual stochastic domination of probability measures on `ℝ` implies equality. -/
theorem StochasticallyDominates.antisymm_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : StochasticallyDominates μ ν) (h₂ : StochasticallyDominates ν μ) :
    μ = ν :=
  Measure.eq_of_cdf μ ν (StieltjesFunction.ext fun x => le_antisymm
    (stochasticallyDominates_real_iff_cdf.mp h₁ x) (stochasticallyDominates_real_iff_cdf.mp h₂ x))

end Characterizations

end MeasureOrder

end Cslib.Probability

namespace Cslib.Probability.PMF

open MeasureTheory
open scoped BigOperators ENNReal

/-- First-order stochastic domination on `PMF α`: `p` stochastically dominates `q` when every
upper set `U` satisfies `q.toOuterMeasure U ≤ p.toOuterMeasure U`. -/
@[expose]
def StochasticallyDominates {α : Type*} [Preorder α] (p q : PMF α) : Prop :=
  ∀ U : Set α, IsUpperSet U → q.toOuterMeasure U ≤ p.toOuterMeasure U

private theorem integrable_toMeasure_of_summable {α : Type*} [MeasurableSpace α]
    (p : PMF α) {f : α → ℝ} (hf_meas : Measurable f)
    (hf : Summable fun x => (p x).toReal * |f x|) :
    Integrable f p.toMeasure := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, PMF.lintegral_toMeasure p (by fun_prop)]
  have heq (x : α) : p x * ENNReal.ofReal ‖f x‖ =
      (Real.toNNReal ((p x).toReal * |f x|) : ℝ≥0∞) := by
    conv_lhs => rw [Real.norm_eq_abs, ← ENNReal.ofReal_toReal (PMF.apply_ne_top p x),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rfl
  simpa only [heq, ← ENNReal.coe_tsum hf.toNNReal] using ENNReal.coe_lt_top

namespace StochasticallyDominates

section Preorder

variable {α : Type*} [Preorder α] {p q r : PMF α}

/-- Unfold `PMF.StochasticallyDominates` on an upper set. -/
theorem toOuterMeasure_le (h : StochasticallyDominates p q) {U : Set α} (hU : IsUpperSet U) :
    q.toOuterMeasure U ≤ p.toOuterMeasure U :=
  h U hU

/-- Reflexivity of stochastic domination on `PMF α`. -/
@[refl]
theorem refl (p : PMF α) : StochasticallyDominates p p :=
  fun _ _ => le_rfl

/-- Transitivity of stochastic domination on `PMF α`. -/
theorem trans (h₁ : StochasticallyDominates p q) (h₂ : StochasticallyDominates q r) :
    StochasticallyDominates p r :=
  fun U hU => (h₂ U hU).trans (h₁ U hU)

instance : Trans (StochasticallyDominates (α := α)) (StochasticallyDominates (α := α))
    (StochasticallyDominates (α := α)) where
  trans h₁ h₂ := h₁.trans h₂

/-- Upper-ray inequality `q.toOuterMeasure (Set.Ici a) ≤ p.toOuterMeasure (Set.Ici a)`. -/
theorem Ici_le (h : StochasticallyDominates p q) (a : α) :
    q.toOuterMeasure (Set.Ici a) ≤ p.toOuterMeasure (Set.Ici a) :=
  h _ (IsUpperSet.Ici a)

/-- Strict upper-ray inequality `q.toOuterMeasure (Set.Ioi a) ≤ p.toOuterMeasure (Set.Ioi a)`. -/
theorem Ioi_le (h : StochasticallyDominates p q) (a : α) :
    q.toOuterMeasure (Set.Ioi a) ≤ p.toOuterMeasure (Set.Ioi a) :=
  h _ (IsUpperSet.Ioi a)

private theorem compl_le_of_le {α : Type*} {p q : PMF α} {U : Set α}
    (hU : q.toOuterMeasure U ≤ p.toOuterMeasure U) :
    p.toOuterMeasure Uᶜ ≤ q.toOuterMeasure Uᶜ := by
  rw [toOuterMeasure_compl, toOuterMeasure_compl]
  exact tsub_le_tsub_left hU 1

/-- Lower-ray inequality `p.toOuterMeasure (Set.Iic a) ≤ q.toOuterMeasure (Set.Iic a)` on a
linear order. -/
theorem le_Iic {α : Type*} [LinearOrder α] {p q : PMF α} (h : StochasticallyDominates p q)
    (a : α) :
    p.toOuterMeasure (Set.Iic a) ≤ q.toOuterMeasure (Set.Iic a) :=
  Set.compl_Ioi (a := a) ▸ compl_le_of_le (h.Ioi_le a)

/-- Strict lower-ray inequality `p.toOuterMeasure (Set.Iio a) ≤ q.toOuterMeasure (Set.Iio a)` on
a linear order. -/
theorem le_Iio {α : Type*} [LinearOrder α] {p q : PMF α} (h : StochasticallyDominates p q)
    (a : α) :
    p.toOuterMeasure (Set.Iio a) ≤ q.toOuterMeasure (Set.Iio a) :=
  Set.compl_Ici (a := a) ▸ compl_le_of_le (h.Ici_le a)

/-- Bridge from `PMF.StochasticallyDominates` to `Measure`-level stochastic domination. -/
theorem toMeasure [MeasurableSpace α] (h : StochasticallyDominates p q) :
    Cslib.Probability.StochasticallyDominates p.toMeasure q.toMeasure := by
  intro U hUm hU
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply p hUm,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply q hUm]
  exact h U hU

/-- `ℝ≥0∞`-weighted monotone series inequality for stochastically ordered `PMF`s. -/
theorem tsum_mul_le (h : StochasticallyDominates p q) {f : α → ℝ≥0∞} (hf : Monotone f) :
    ∑' x, q x * f x ≤ ∑' x, p x * f x := by
  let _ : MeasurableSpace α := ⊤
  simpa only [PMF.lintegral_toMeasure _ measurable_from_top] using
    h.toMeasure.lintegral_le measurable_from_top hf

/-- Real-valued expectation inequality for stochastically ordered `PMF`s and integrable monotone
functions. -/
theorem tsum_toReal_mul_le (h : StochasticallyDominates p q) {f : α → ℝ} (hf : Monotone f)
    (hp : Summable fun x => (p x).toReal * |f x|)
    (hq : Summable fun x => (q x).toReal * |f x|) :
    ∑' x, (q x).toReal * f x ≤ ∑' x, (p x).toReal * f x := by
  let _ : MeasurableSpace α := ⊤
  have hintp := integrable_toMeasure_of_summable p measurable_from_top hp
  have hintq := integrable_toMeasure_of_summable q measurable_from_top hq
  simpa [PMF.integral_eq_tsum _ _ hintp, PMF.integral_eq_tsum _ _ hintq, smul_eq_mul] using
    h.toMeasure.integral_le measurable_from_top hf hintp hintq

/-- Real-valued expectation inequality for bounded monotone functions under stochastically ordered
`PMF`s. -/
theorem tsum_toReal_mul_le_of_bdd (h : StochasticallyDominates p q) {f : α → ℝ} (hf : Monotone f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∑' x, (q x).toReal * f x ≤ ∑' x, (p x).toReal * f x := by
  have hsum (r : PMF α) : Summable fun x => (r x).toReal * |f x| :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => mul_le_mul_of_nonneg_left (hC x) ENNReal.toReal_nonneg)
      ((PMF.summable_toReal r).mul_right C)
  exact h.tsum_toReal_mul_le hf (hsum p) (hsum q)

/-- Finite-sum expectation inequality for monotone functions on `[Fintype α]`. -/
theorem sum_toReal_mul_le [Fintype α] (h : StochasticallyDominates p q) {f : α → ℝ}
    (hf : Monotone f) :
    ∑ x, (q x).toReal * f x ≤ ∑ x, (p x).toReal * f x := by
  simpa [tsum_fintype] using
    h.tsum_toReal_mul_le hf (Summable.of_finite) (Summable.of_finite)

/-- Monotone map preserves `PMF.StochasticallyDominates`. -/
theorem map {β : Type*} [Preorder β] (h : StochasticallyDominates p q) {f : α → β}
    (hf : Monotone f) :
    StochasticallyDominates (p.map f) (q.map f) := by
  intro U hU
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h (f ⁻¹' U) (fun _ _ hxy hx => hU (hf hxy) hx)

/-- Monadic bind preserves `PMF.StochasticallyDominates` when the dominating kernel is pointwise
larger and monotone in its parameter. -/
theorem bind {β : Type*} [Preorder β] (hpq : StochasticallyDominates p q) {κ η : α → PMF β}
    (hpt : ∀ a, StochasticallyDominates (κ a) (η a))
    (hmono : ∀ ⦃a₁ a₂ : α⦄, a₁ ≤ a₂ → StochasticallyDominates (κ a₂) (κ a₁)) :
    StochasticallyDominates (p.bind κ) (q.bind η) := by
  intro U hU
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact (tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hpt a U hU) zero_le).trans <|
    hpq.tsum_mul_le fun _ _ hle => hmono hle U hU

/-- Variant of `PMF.StochasticallyDominates.bind` where the dominated kernel `η` is monotone. -/
theorem bind_of_snd_monotone {β : Type*} [Preorder β] (hpq : StochasticallyDominates p q)
    {κ η : α → PMF β} (hpt : ∀ a, StochasticallyDominates (κ a) (η a))
    (hmono : ∀ ⦃a₁ a₂ : α⦄, a₁ ≤ a₂ → StochasticallyDominates (η a₂) (η a₁)) :
    StochasticallyDominates (p.bind κ) (q.bind η) := by
  intro U hU
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact (hpq.tsum_mul_le fun _ _ hle => hmono hle U hU).trans <|
    tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hpt a U hU) zero_le

/-- Addition convolution of `PMF`s preserves stochastic domination. -/
theorem bind_add {α : Type*} [Preorder α] [AddCommMonoid α] [AddLeftMono α] [AddRightMono α]
    {p₁ p₂ q₁ q₂ : PMF α} (h₁ : StochasticallyDominates p₁ q₁)
    (h₂ : StochasticallyDominates p₂ q₂) :
    StochasticallyDominates (p₁.bind fun a => p₂.map (a + ·))
      (q₁.bind fun a => q₂.map (a + ·)) := by
  refine h₁.bind (fun a => h₂.map fun _ _ hy => by gcongr) ?_
  intro a₁ a₂ ha U hU
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact OuterMeasure.mono _ fun b hb => hU (by gcongr : a₁ + b ≤ a₂ + b) hb

end Preorder

end StochasticallyDominates

/-- Equivalence between `PMF.StochasticallyDominates` and `Measure`-level stochastic domination
whenever every upper set is measurable. -/
theorem stochasticallyDominates_iff_toMeasure {α : Type*} [Preorder α] [MeasurableSpace α]
    (hupper : ∀ U : Set α, IsUpperSet U → MeasurableSet U) {p q : PMF α} :
    StochasticallyDominates p q ↔
      Cslib.Probability.StochasticallyDominates p.toMeasure q.toMeasure := by
  refine ⟨StochasticallyDominates.toMeasure, fun h U hU => ?_⟩
  simpa only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hupper U hU)] using
    h U (hupper U hU) hU

/-- Equivalence between `PMF.StochasticallyDominates` on `ℕ` and `Measure`-level stochastic
domination on `p.toMeasure`. -/
theorem stochasticallyDominates_iff_toMeasure_nat {p q : PMF ℕ} :
    StochasticallyDominates p q ↔
      Cslib.Probability.StochasticallyDominates p.toMeasure q.toMeasure :=
  stochasticallyDominates_iff_toMeasure (fun _ _ => MeasurableSet.of_discrete)

/-- Equivalence between `PMF.StochasticallyDominates` on `ℝ` and `Measure`-level stochastic
domination on `p.toMeasure`. -/
theorem stochasticallyDominates_iff_toMeasure_real {p q : PMF ℝ} :
    StochasticallyDominates p q ↔
      Cslib.Probability.StochasticallyDominates p.toMeasure q.toMeasure :=
  stochasticallyDominates_iff_toMeasure fun _ hU => hU.ordConnected.measurableSet

/-- Characterization of `PMF.StochasticallyDominates` on `ℕ` via `Set.Ici n`. -/
theorem stochasticallyDominates_nat_iff_Ici {p q : PMF ℕ} :
    StochasticallyDominates p q ↔
      ∀ n : ℕ, q.toOuterMeasure (Set.Ici n) ≤ p.toOuterMeasure (Set.Ici n) := by
  rw [stochasticallyDominates_iff_toMeasure_nat,
    Cslib.Probability.stochasticallyDominates_nat_iff_Ici]
  simp [PMF.toMeasure_apply_eq_toOuterMeasure]

/-- Characterization of `PMF.StochasticallyDominates` on `ℕ` via `Set.Iio n`. -/
theorem stochasticallyDominates_nat_iff_Iio {p q : PMF ℕ} :
    StochasticallyDominates p q ↔
      ∀ n : ℕ, p.toOuterMeasure (Set.Iio n) ≤ q.toOuterMeasure (Set.Iio n) := by
  rw [stochasticallyDominates_iff_toMeasure_nat,
    Cslib.Probability.stochasticallyDominates_nat_iff_Iio]
  simp [PMF.toMeasure_apply_eq_toOuterMeasure]

/-- Mutual stochastic domination of `PMF ℕ`s implies equality. -/
theorem StochasticallyDominates.antisymm_nat {p q : PMF ℕ}
    (h₁ : StochasticallyDominates p q) (h₂ : StochasticallyDominates q p) :
    p = q :=
  PMF.toMeasure_injective <| (stochasticallyDominates_iff_toMeasure_nat.mp h₁).antisymm_nat
    (stochasticallyDominates_iff_toMeasure_nat.mp h₂)

/-- Stochastic domination on `Bool` (with `false < true`) is equivalent to `q true ≤ p true`. -/
theorem stochasticallyDominates_bool_iff {p q : PMF Bool} :
    StochasticallyDominates p q ↔ q true ≤ p true := by
  refine ⟨fun h => ?_, fun h U hU => ?_⟩
  · have hIci : Set.Ici true = ({true} : Set Bool) := Set.ext fun b => by cases b <;> simp
    simpa [hIci, PMF.toOuterMeasure_apply_singleton] using h (Set.Ici true) (IsUpperSet.Ici true)
  · by_cases ht : true ∈ U
    · by_cases hf : false ∈ U
      · have huniv : U = Set.univ := Set.ext fun b => by cases b <;> simp [ht, hf]
        rw [huniv, ← Set.compl_empty, toOuterMeasure_compl, toOuterMeasure_compl]
        simp
      · have hUs : U = {true} := Set.ext fun b => by cases b <;> simp [ht, hf]
        simpa [hUs, PMF.toOuterMeasure_apply_singleton] using h
    · simp [Set.eq_empty_iff_forall_notMem.mpr fun b => mt (hU (Bool.le_true b)) ht]

end Cslib.Probability.PMF
