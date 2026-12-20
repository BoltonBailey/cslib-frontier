/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives

/-!
# Polynomial-time finite dispatch

Public interface module re-exporting the plain finite-tag dispatch combinator from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives`. A
computed tag in any `Finite` type selects among certified branches while retaining the full
captured input, with arbitrary tag and output encodings and no default inhabitant requirement.

## Main declarations

* `Turing.MultiTapeTM.ComputableInPolyTime.finite_cases`: polynomial-time dispatch on a computed
  finite tag, retaining the captured input in each branch.
-/
