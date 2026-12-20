/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Polynomial-time option operations

Public interface module re-exporting the plain polynomial-time option combinators from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives` for
values encoded under `Turing.MultiTapeTM.encSilentOption`. All operations preserve captured inputs
and require no `Inhabited` instance on the payload type.

## Main declarations

* `Turing.MultiTapeTM.ComputableInPolyTime.optionSome`: construct an optional value.
* `Turing.MultiTapeTM.ComputableInPolyTime.optionIsSome`,
  `Turing.MultiTapeTM.ComputableInPolyTime.optionIsNone`: test whether an option holds a value.
* `Turing.MultiTapeTM.ComputableInPolyTime.optionGetD`,
  `Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput`: eliminate an option with a
  runtime fallback, with or without captured inputs.
* `Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput`,
  `Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput`: branch on or map a computed option
  while retaining the captured input.
-/
