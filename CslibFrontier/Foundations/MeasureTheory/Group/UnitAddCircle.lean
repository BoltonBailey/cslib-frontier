/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Group.AddCircle

/-!
# `UnitAddCircle` probability measure and `(0, 1]` lift

General Haar probability-measure instance and canonical `(0, 1]` representative `liftCircle`
on `UnitAddCircle := AddCircle (1 : ℝ)`, shared across `RegevSample`, `ModulusSwitch`, and
`ExtendedLWE`.

## Main definitions

* `Cslib.ForMathlib.MeasureTheory.liftCircle`: canonical measurable representative in `(0, 1]`.

## Main results

* `Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle`: `volume` on
  `UnitAddCircle` is a probability measure.
* `Cslib.ForMathlib.MeasureTheory.liftCircle_measurable`, `coe_liftCircle`,
  `liftCircle_map_volume`: measurability, section property, and pushforward of `volume` to
  `volume.restrict (Set.Ioc 0 1)`.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

/-- The canonical Haar measure `volume` on `UnitAddCircle` is a probability measure. -/
theorem isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ⟨by simp [AddCircle.measure_univ]⟩

/-- Canonical representative of a `UnitAddCircle` element in `(0, 1]`. -/
@[expose] noncomputable def liftCircle (c : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIoc 1 0 c : ℝ)

/-- `liftCircle` is measurable. -/
theorem liftCircle_measurable : Measurable liftCircle :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable

/-- Coercing `liftCircle c` back into `UnitAddCircle` recovers `c`. -/
theorem coe_liftCircle (c : UnitAddCircle) : ((liftCircle c : ℝ) : UnitAddCircle) = c :=
  AddCircle.coe_equivIoc

/-- Pushing `volume` on `UnitAddCircle` forward along `liftCircle` gives `volume` restricted to
`Set.Ioc 0 1`. -/
theorem liftCircle_map_volume :
    Measure.map liftCircle (volume : Measure UnitAddCircle) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have he : Measure.map (AddCircle.measurableEquivIoc (1 : ℝ) 0)
      (volume : Measure UnitAddCircle) = Measure.comap Subtype.val volume :=
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)).map_eq
  have hcomp : liftCircle = Subtype.val ∘ ⇑(AddCircle.measurableEquivIoc (1 : ℝ) 0) := rfl
  rw [hcomp, ← Measure.map_map measurable_subtypeVal
      (AddCircle.measurableEquivIoc 1 0).measurable,
    he, (MeasurableEmbedding.subtypeVal measurableSet_Ioc).map_comap volume,
    Subtype.range_coe, zero_add]

end Cslib.ForMathlib.MeasureTheory
