/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives

/-!
# Polynomial-time finite tables

Public interface module re-exporting the plain polynomial-time finite-table combinators from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives` for tables
encoded under `Turing.MultiTapeTM.encPi` (and fixed-length lists via `List.ofFn`). Construction,
lookup and update require no default inhabitant on the index or value types.

## Main declarations

* `Turing.MultiTapeTM.ComputableInPolyTime.ofFn`: construct a fixed-length list of computed
  entries.
* `Turing.MultiTapeTM.ComputableInPolyTime.pi`: construct a finite table under `encPi`, retaining
  the captured input in each entry computation.
* `Turing.MultiTapeTM.ComputableInPolyTime.pi_apply`,
  `Turing.MultiTapeTM.ComputableInPolyTime.pi_apply'`: read a fixed or computed entry of a finite
  table.
* `Turing.MultiTapeTM.ComputableInPolyTime.pi_update`,
  `Turing.MultiTapeTM.ComputableInPolyTime.pi_update'`: update a fixed or computed entry of a
  finite table.
-/
