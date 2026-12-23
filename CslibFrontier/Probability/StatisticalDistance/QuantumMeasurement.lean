/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Statistical distance (`CloseTo`) for quantum measurements

This module bridges Euclidean distance `‖ψ - φ‖` between unit quantum states `ψ, φ` to the
total-variation statistical distance (`Cslib.Probability.CloseTo`) between their computational-basis
measurement distributions (`Cslib.Quantum.measure`) and classical readouts
(`Cslib.Quantum.measureOut`).

## Main results

* `Cslib.Probability.closeTo_measure_norm_sub`: computational-basis measurement distributions of
  unit states `ψ, φ` are `CloseTo` within `ENNReal.ofReal ‖ψ - φ‖`.
* `Cslib.Probability.closeTo_measureOut_of_norm_sub_le`: `L²`-to-total-variation transfer for any
  classical readout `out` whenever `‖ψ - φ‖ ≤ δ`.
-/

public section

namespace Cslib.Probability

open Cslib.Quantum

/-- Computational-basis measurement distributions of two unit states are within `CloseTo` distance
`‖ψ - φ‖`. -/
theorem closeTo_measure_norm_sub {ι : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    CloseTo (measure ψ hψ) (measure φ hφ) (ENNReal.ofReal ‖ψ - φ‖) := by
  classical
  intro E
  rw [← Set.coe_toFinset E, measure_toOuterMeasure_apply, measure_toOuterMeasure_apply,
    ← ENNReal.ofReal_add (measureProb_nonneg φ _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal <| sub_le_iff_le_add'.mp
    (abs_sub_le_iff.mp (abs_measureProb_sub_le_norm_sub hψ hφ E.toFinset)).1

/-- **`L²`-to-total-variation transfer for classical readouts**: measuring two unit states in the
computational basis and applying the same readout `out` gives distributions within `CloseTo`
distance `δ` whenever `‖ψ - φ‖ ≤ δ`. -/
theorem closeTo_measureOut_of_norm_sub_le {ι β : Type*} [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (out : ι → β) {δ : ℝ}
    (h : ‖ψ - φ‖ ≤ δ) :
    CloseTo (measureOut ψ hψ out) (measureOut φ hφ out) (ENNReal.ofReal δ) :=
  ((closeTo_measure_norm_sub hψ hφ).mono (ENNReal.ofReal_le_ofReal h)).map out

end Cslib.Probability
