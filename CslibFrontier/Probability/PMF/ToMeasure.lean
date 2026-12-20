/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Canonical `PMF` to `Measure`, `ProbabilityMeasure`, and integral bridges

Provides the canonical bridge between discrete probability mass functions (`PMF α`) and Mathlib's
measure-theoretic probability (`Measure α`, `ProbabilityMeasure α`, Lebesgue integrals, and Bochner
integrals):

* Expresses `PMF.toMeasure` as a countable sum of weighted Dirac measures (`PMF.toMeasure_eq_sum`),
  computes its Lebesgue integral (`PMF.lintegral_toMeasure`,
  `Cslib.Probability.PMF.lintegral_toMeasure_fintype`) and monadic bind
  (`Cslib.Probability.PMF.toMeasure_bind`) on arbitrary measurable spaces without requiring
  `[MeasurableSingletonClass α]` or `[Countable α]`.
* Packages `Cslib.Probability.PMF.toProbabilityMeasure` with `@[simp, scoped grind =]` normal forms
  for coercions, point masses, pushforwards, and injectivity.
* Exposes singleton, `Measure.real`, support-a.e., restriction-monotonicity, and real Bochner
  expectation bridges (`Cslib.Probability.PMF.integral_toMeasure_eq_tsum`,
  `Cslib.Probability.PMF.integral_toMeasure_fintype`,
  `Cslib.Probability.PMF.integral_toMeasure_of_finite_support`,
  `Cslib.Probability.PMF.integral_toMeasure_finset`) returning ordinary real multiplication
  `(p x).toReal * f x` directly.

## Main definitions

* `Cslib.Probability.PMF.toProbabilityMeasure`: view `p : PMF α` as a
  `MeasureTheory.ProbabilityMeasure α`.

## Main results

* `PMF.toMeasure_eq_sum`: `p.toMeasure = Measure.sum fun y => p y • Measure.dirac y`.
* `PMF.lintegral_toMeasure`, `Cslib.Probability.PMF.lintegral_toMeasure_fintype`: Lebesgue
  integration against `p.toMeasure` on arbitrary measurable spaces.
* `Cslib.Probability.PMF.toMeasure_bind`:
  `p.toMeasure.bind (fun a => (f a).toMeasure) = (p.bind f).toMeasure`.
* `Cslib.Probability.PMF.toProbabilityMeasure_toMeasure`,
  `Cslib.Probability.PMF.toProbabilityMeasure_pure`,
  `Cslib.Probability.PMF.toProbabilityMeasure_map`,
  `Cslib.Probability.PMF.toProbabilityMeasure_inj`: `ProbabilityMeasure` bridges.
* `Cslib.Probability.PMF.toMeasure_singleton`,
  `Cslib.Probability.PMF.measureReal_toMeasure_apply`,
  `Cslib.Probability.PMF.measureReal_toMeasure_singleton`,
  `Cslib.Probability.PMF.ae_mem_support`,
  `Cslib.Probability.PMF.toMeasure_restrict_le_restrict`: event, singleton, support, and
  restriction bridges.
* `Cslib.Probability.PMF.integrable_toMeasure_of_finite`,
  `Cslib.Probability.PMF.integrable_toMeasure_of_finite_support`,
  `Cslib.Probability.PMF.integral_toMeasure_eq_tsum`,
  `Cslib.Probability.PMF.integral_toMeasure_fintype`,
  `Cslib.Probability.PMF.integral_toMeasure_of_finite_support`,
  `Cslib.Probability.PMF.integral_toMeasure_finset`: real Bochner expectation bridges.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PMF

/-- Every `PMF` induces the sum of weighted Dirac measures on any measurable space. -/
theorem toMeasure_eq_sum {α : Type*} [MeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum fun y : α => p y • Measure.dirac y := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [p.toMeasure_apply hs, Measure.sum_apply _ hs]
  refine tsum_congr fun y => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply]
  split_ifs with hy <;> simp [hy]

/-- Lebesgue integration against `p.toMeasure` equals `∑' y, p y * f y` on any measurable space,
without requiring `MeasurableSingletonClass` or `Countable`. -/
theorem lintegral_toMeasure {α : Type*} [MeasurableSpace α] (p : PMF α) {f : α → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂p.toMeasure = ∑' y, p y * f y := by
  rw [p.toMeasure_eq_sum, lintegral_sum_measure]
  exact tsum_congr fun y => by rw [lintegral_smul_measure, lintegral_dirac' y hf, smul_eq_mul]

end PMF

namespace Cslib.Probability.PMF

attribute [scoped grind =] _root_.PMF.toMeasure_pure _root_.PMF.toMeasure_map
  _root_.PMF.toMeasure_bind_apply _root_.PMF.toMeasure_apply_eq_toOuterMeasure
  _root_.PMF.toMeasure_apply_finset _root_.PMF.toMeasure_apply_fintype

/-- Lebesgue integration against `p.toMeasure` on a `Fintype` equals `∑ y, p y * f y`, without
requiring `MeasurableSingletonClass`. -/
@[simp, scoped grind =]
theorem lintegral_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α] (p : _root_.PMF α)
    {f : α → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂p.toMeasure = ∑ y, p y * f y :=
  (p.lintegral_toMeasure hf).trans (tsum_fintype _)

/-- Measure-level monadic bind agrees with `PMF.bind` whenever the kernel is measurable. -/
theorem toMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (p : _root_.PMF α)
    (f : α → _root_.PMF β) (hf : Measurable fun a => (f a).toMeasure) :
    p.toMeasure.bind (fun a => (f a).toMeasure) = (p.bind f).toMeasure := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.bind_apply hs hf.aemeasurable,
    p.lintegral_toMeasure (f := fun a => (f a).toMeasure s) ((Measure.measurable_coe hs).comp hf),
    p.toMeasure_bind_apply f s hs]

/-! ### `ProbabilityMeasure` bridge -/

/-- View a `PMF` as a `MeasureTheory.ProbabilityMeasure` via `PMF.toMeasure`. -/
@[expose] noncomputable def toProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (p : _root_.PMF α) : ProbabilityMeasure α :=
  p.toMeasure.toProbabilityMeasure

/-- Coercing `toProbabilityMeasure p` to `Measure α` recovers `p.toMeasure`. -/
@[simp, scoped grind =]
theorem toProbabilityMeasure_toMeasure {α : Type*} [MeasurableSpace α] (p : _root_.PMF α) :
    (toProbabilityMeasure p : Measure α) = p.toMeasure := rfl

/-- Evaluating `toProbabilityMeasure p` on a set yields `(p.toMeasure s).toNNReal`. -/
@[simp, scoped grind =]
theorem toProbabilityMeasure_apply {α : Type*} [MeasurableSpace α] (p : _root_.PMF α) (s : Set α) :
    toProbabilityMeasure p s = (p.toMeasure s).toNNReal := rfl

/-- A point-mass `PMF` converts to the Dirac `ProbabilityMeasure`. -/
@[simp, scoped grind =]
theorem toProbabilityMeasure_pure {α : Type*} [MeasurableSpace α] (a : α) :
    toProbabilityMeasure (_root_.PMF.pure a) = (Measure.dirac a).toProbabilityMeasure :=
  ProbabilityMeasure.toMeasure_injective (_root_.PMF.toMeasure_pure a)

/-- Pushing forward `toProbabilityMeasure p` along a measurable map matches `p.map f`. -/
@[simp, scoped grind =]
theorem toProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : _root_.PMF α) {f : α → β} (hf : Measurable f) :
    (toProbabilityMeasure p).map f = toProbabilityMeasure (p.map f) :=
  ProbabilityMeasure.toMeasure_injective (_root_.PMF.toMeasure_map f p hf)

/-- `toProbabilityMeasure` is injective when singletons are measurable. -/
theorem toProbabilityMeasure_injective {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    Function.Injective (toProbabilityMeasure : _root_.PMF α → ProbabilityMeasure α) :=
  fun _ _ h => _root_.PMF.toMeasure_injective (congrArg ProbabilityMeasure.toMeasure h)

/-- Two `PMF`s have equal `ProbabilityMeasure`s iff they are equal (with measurable singletons). -/
@[simp, scoped grind =]
theorem toProbabilityMeasure_inj {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : _root_.PMF α} : toProbabilityMeasure p = toProbabilityMeasure q ↔ p = q :=
  toProbabilityMeasure_injective.eq_iff

/-! ### Event, singleton, support, and finiteness bridges -/

/-- The measure of a singleton `{a}` under `p.toMeasure` is `p a`. -/
@[simp, scoped grind =]
theorem toMeasure_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : _root_.PMF α) (a : α) : p.toMeasure {a} = p a :=
  p.toMeasure_apply_singleton a (measurableSet_singleton a)

/-- Real-valued measure of a measurable set under `p.toMeasure` equals
`(p.toOuterMeasure s).toReal`. -/
@[scoped grind =]
theorem measureReal_toMeasure_apply {α : Type*} [MeasurableSpace α] (p : _root_.PMF α)
    {s : Set α} (hs : MeasurableSet s) : p.toMeasure.real s = (p.toOuterMeasure s).toReal := by
  rw [Measure.real, p.toMeasure_apply_eq_toOuterMeasure_apply hs]

/-- Real-valued measure of any set under `p.toMeasure` equals `(p.toOuterMeasure s).toReal` when
singletons are measurable. -/
@[scoped grind =]
theorem measureReal_toMeasure_eq_toOuterMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : _root_.PMF α) (s : Set α) :
    p.toMeasure.real s = (p.toOuterMeasure s).toReal := by
  rw [Measure.real, p.toMeasure_apply_eq_toOuterMeasure]

/-- Real-valued measure of a singleton `{a}` under `p.toMeasure` is `(p a).toReal`. -/
@[simp, scoped grind =]
theorem measureReal_toMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : _root_.PMF α) (a : α) :
    p.toMeasure.real {a} = (p a).toReal := by
  rw [Measure.real, toMeasure_singleton]

/-- Every `p.toMeasure` is supported almost everywhere on `p.support`. -/
theorem ae_mem_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : _root_.PMF α) : ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
  rw [ae_iff]
  exact (p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl).mpr
    disjoint_compl_right

/-- Pointwise mass domination on a measurable set `t` implies measure domination restricted to
`t`. -/
theorem toMeasure_restrict_le_restrict {α : Type*} [MeasurableSpace α] {p q : _root_.PMF α}
    {t : Set α} (ht : MeasurableSet t) (h : ∀ a ∈ t, p a ≤ q a) :
    p.toMeasure.restrict t ≤ q.toMeasure.restrict t :=
  Measure.le_iff.2 fun s hs => by
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      p.toMeasure_apply_eq_toOuterMeasure_apply (hs.inter ht),
      q.toMeasure_apply_eq_toOuterMeasure_apply (hs.inter ht),
      _root_.PMF.toOuterMeasure_apply, _root_.PMF.toOuterMeasure_apply]
    exact tsum_le_tsum fun a => Set.indicator_le_indicator' fun ha => h a ha.2

/-- Every set has finite measure under `p.toMeasure`. -/
theorem toMeasure_apply_ne_top {α : Type*} [MeasurableSpace α] (p : _root_.PMF α) (s : Set α) :
    p.toMeasure s ≠ ⊤ :=
  measure_ne_top p.toMeasure s

scoped grind_pattern toMeasure_apply_ne_top => p.toMeasure s

/-- Every set has measure at most `1` under `p.toMeasure`. -/
theorem toMeasure_apply_le_one {α : Type*} [MeasurableSpace α] (p : _root_.PMF α) (s : Set α) :
    p.toMeasure s ≤ 1 :=
  prob_le_one

scoped grind_pattern toMeasure_apply_le_one => p.toMeasure s

/-- Every set has nonnegative real-valued measure under `p.toMeasure`. -/
theorem measureReal_toMeasure_nonneg {α : Type*} [MeasurableSpace α] (p : _root_.PMF α)
    (s : Set α) : 0 ≤ p.toMeasure.real s :=
  measureReal_nonneg

scoped grind_pattern measureReal_toMeasure_nonneg => p.toMeasure.real s

/-- Every set has real-valued measure at most `1` under `p.toMeasure`. -/
theorem measureReal_toMeasure_le_one {α : Type*} [MeasurableSpace α] (p : _root_.PMF α)
    (s : Set α) : p.toMeasure.real s ≤ 1 :=
  measureReal_le_one

scoped grind_pattern measureReal_toMeasure_le_one => p.toMeasure.real s

/-! ### Bochner integral and real expectation bridges -/

/-- Every function on a `Finite` space with measurable singletons is integrable against
`p.toMeasure`. -/
theorem integrable_toMeasure_of_finite {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (p : _root_.PMF α) (f : α → E) :
    Integrable f p.toMeasure :=
  .of_finite

/-- Every function is integrable against `p.toMeasure` when `p.support` is finite and singletons
are measurable. -/
theorem integrable_toMeasure_of_finite_support {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (p : _root_.PMF α) (hp : p.support.Finite)
    (f : α → E) : Integrable f p.toMeasure := by
  rw [← p.restrict_toMeasure_support]
  exact IntegrableOn.of_finite hp

/-- Real Bochner integration against `p.toMeasure` equals `∑' x, (p x).toReal * f x`. -/
@[scoped grind =]
theorem integral_toMeasure_eq_tsum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : _root_.PMF α) {f : α → ℝ} (hf : Integrable f p.toMeasure) :
    ∫ x, f x ∂p.toMeasure = ∑' x, (p x).toReal * f x := by
  simpa only [smul_eq_mul] using p.integral_eq_tsum f hf

/-- Real Bochner integration against `p.toMeasure` on a `Fintype` equals
`∑ x, (p x).toReal * f x`. -/
@[simp, scoped grind =]
theorem integral_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : _root_.PMF α) (f : α → ℝ) :
    ∫ x, f x ∂p.toMeasure = ∑ x, (p x).toReal * f x := by
  simpa only [smul_eq_mul] using p.integral_eq_sum f

/-- Real Bochner integration against a finitely supported `p.toMeasure` equals
`∑' x, (p x).toReal * f x` without an explicit integrability hypothesis. -/
theorem integral_toMeasure_of_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : _root_.PMF α) (hp : p.support.Finite) (f : α → ℝ) :
    ∫ x, f x ∂p.toMeasure = ∑' x, (p x).toReal * f x :=
  integral_toMeasure_eq_tsum p (integrable_toMeasure_of_finite_support p hp f)

/-- Real Bochner integration against `p.toMeasure` supported on a `Finset` `s` equals
`∑ x ∈ s, (p x).toReal * f x`. -/
theorem integral_toMeasure_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : _root_.PMF α) {s : Finset α} (hs : ∀ x, x ∉ s → p x = 0) (f : α → ℝ) :
    ∫ x, f x ∂p.toMeasure = ∑ x ∈ s, (p x).toReal * f x := by
  have hfin : p.support.Finite :=
    s.finite_toSet.subset fun x hx => by_contra fun hxs => hx (hs x hxs)
  rw [integral_toMeasure_of_finite_support p hfin,
    tsum_eq_sum fun x hxs => by rw [hs x hxs, ENNReal.toReal_zero, zero_mul]]

end Cslib.Probability.PMF
