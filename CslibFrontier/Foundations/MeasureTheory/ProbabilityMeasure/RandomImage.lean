/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite mixtures of pushforwards of a probability measure

## Main definitions

* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.weightedImage` mixes the pushforwards under a
  finite family of maps.
* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.randomImage` bundles this operation as a
  continuous map when every map is continuous.

## Main results

* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.weightedImage_apply` computes event
  probabilities for almost everywhere measurable maps.
* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.weightedImage_toMeasure` and
  `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.randomImage_toMeasure` give the sum of
  pushforward measures.
* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.integral_weightedImage` averages continuous
  observables under measurable maps.
* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.randomImage_apply` computes the probability of
  a measurable event.
* `Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure.integral_randomImage` averages continuous
  observables on a compact target.
-/

public noncomputable section

open MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped NNReal BigOperators

namespace Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {I : Type*} [Fintype I]

/-- A finite weighted mixture of pushforwards. As with `ProbabilityMeasure.map`,
almost everywhere measurability suffices for the event formula. -/
def weightedImage (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  let m : FiniteMeasure Y := ∑ i, w i • (μ.map (f i)).toFiniteMeasure
  ⟨m, isProbabilityMeasure_iff_real.2 (by
    have h : m.mass = 1 := by simpa [m, FiniteMeasure.mass, sum_apply] using hw
    simpa using! h)⟩

/-- On measurable events, a mixture of almost everywhere measurable maps averages
preimage probabilities. -/
theorem weightedImage_apply (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y)
    (μ : ProbabilityMeasure X) (hf : ∀ i, AEMeasurable (f i) μ)
    {s : Set Y} (hs : MeasurableSet s) :
    weightedImage w hw f μ s = ∑ i, w i * μ (f i ⁻¹' s) := by
  change (∑ i, w i • (μ.map (f i)).toFiniteMeasure) s = _
  simp [sum_apply, ProbabilityMeasure.map_apply _ (hf _) hs]

/-- The underlying measure of a mixture is the weighted sum of the pushforwards. -/
theorem weightedImage_toMeasure (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y)
    (μ : ProbabilityMeasure X) :
    (weightedImage w hw f μ : Measure Y) = ∑ i, w i • (μ : Measure X).map (f i) := by
  change ((∑ i, w i • (μ.map (f i)).toFiniteMeasure : FiniteMeasure Y) : Measure Y) = _
  simp [FiniteMeasure.toMeasure_smul]

/-- Integrate a continuous observable against a finite mixture of measurable maps. -/
theorem integral_weightedImage [TopologicalSpace Y] [BorelSpace Y] [CompactSpace Y]
    (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → X → Y) (hf : ∀ i, Measurable (f i))
    (μ : ProbabilityMeasure X) (g : C(Y, ℝ)) :
    ∫ y, g y ∂(weightedImage w hw f μ : Measure Y) =
      ∑ i, (w i : ℝ) * ∫ x, g (f i x) ∂(μ : Measure X) := by
  rw [weightedImage_toMeasure, integral_finsetSum_measure (s := Finset.univ)
    (μ := fun i => w i • (μ : Measure X).map (f i)) (fun i _ =>
    (g.continuous.integrable_of_hasCompactSupport (μ := (μ : Measure X).map (f i))
      (HasCompactSupport.of_compactSpace _)).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure,
    integral_map_of_stronglyMeasurable (hf _) g.continuous.stronglyMeasurable,
    NNReal.smul_def, smul_eq_mul]

variable [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]

/-- Push forward under a finite random choice of continuous map, with fixed probabilities. -/
@[expose] def randomImage (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y)) :
    C(ProbabilityMeasure X, ProbabilityMeasure Y) where
  toFun := weightedImage w hw (fun i => f i)
  continuous_toFun := by
    apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).continuous_iff.mpr
    change Continuous (fun μ : ProbabilityMeasure X =>
      ∑ i, w i • (μ.map (f i)).toFiniteMeasure)
    exact continuous_finsetSum _ fun i _ => (continuous_const (y := w i)).smul
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp (ProbabilityMeasure.continuous_map
        (f i).continuous))

/-- The underlying measure of a finite random image. -/
theorem randomImage_toMeasure (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y))
    (μ : ProbabilityMeasure X) :
    (randomImage w hw f μ : Measure Y) = ∑ i, w i • (μ : Measure X).map (f i) :=
  weightedImage_toMeasure w hw (fun i => f i) μ

/-- On measurable events the random image is the weighted sum of the preimage probabilities. -/
theorem randomImage_apply (w : I → ℝ≥0) (hw : ∑ i, w i = 1) (f : I → C(X, Y))
    (μ : ProbabilityMeasure X) {s : Set Y} (hs : MeasurableSet s) :
    randomImage w hw f μ s = ∑ i, w i * μ (f i ⁻¹' s) :=
  weightedImage_apply w hw _ μ (fun i => (f i).continuous.measurable.aemeasurable) hs

/-- Integrate a continuous observable against a finite random image of continuous maps. -/
theorem integral_randomImage [CompactSpace Y] (w : I → ℝ≥0) (hw : ∑ i, w i = 1)
    (f : I → C(X, Y)) (μ : ProbabilityMeasure X) (g : C(Y, ℝ)) :
    ∫ y, g y ∂(randomImage w hw f μ : Measure Y) =
      ∑ i, (w i : ℝ) * ∫ x, g (f i x) ∂(μ : Measure X) :=
  integral_weightedImage w hw (fun i => f i) (fun i => (f i).continuous.measurable) μ g

end Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure
