/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.StateSequence
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Potential

/-!
# Unconditional `FiniteScale` and `CapLemma`

Closes the driver-compilation, geometric-layer, and probabilistic-board pipeline of
[OpenAI2026Hirsch] to prove `Cslib.Polyhedra.Hirsch.finiteScale` and
`Cslib.Polyhedra.Hirsch.capped` (`CapLemma`) unconditionally on top of `Cslib.Polyhedra`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.numericalLayers`: the unconditional numerical layers driving the
  clock construction.
* `Cslib.Polyhedra.Hirsch.scheduler`: the unconditional scheduler supplying clock and slack
  requests.
* `Cslib.Polyhedra.Hirsch.finiteScale`: simultaneous lower bounds for full and prescribed local
  crossings (`FiniteScale`).
* `Cslib.Polyhedra.Hirsch.capped`: the crossing construction after capping, perturbation, and
  rationalization (`CapLemma`).

## Implementation notes

Ported from the top section of `OAI.Geometry.Hirsch.Main` of [OpenAI2026Hirsch] (source revision
`3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch

/-- The numerical layers used to drive the clock construction. -/
theorem Layer.numericalLayers : Layer.NumericalLayers :=
  Layer.numerical_of_primary Layer.primary

/-- The scheduler that supplies the clock and slack requests. -/
theorem scheduler : SchedulerTheorem :=
  Layer.scheduler_of_layers (Layer.layers_of_numerical Layer.numericalLayers)

/-- Simultaneous lower bounds for full and prescribed local crossings. -/
theorem finiteScale : FiniteScale :=
  finiteScale_of_scheduler scheduler

/-- The crossing construction after capping, perturbation, and rationalization. -/
theorem capped : CapLemma :=
  cap_of_crossing finiteScale

end Cslib.Polyhedra.Hirsch
