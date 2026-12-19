/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Native rational padded dot products

One compositional certificate computes Mathlib's public list dot product `ListMatrix.dotProduct`
for a unary cutoff and two framed binary-encoded rational lists (`encRat`). Padding and truncation
follow `ListMatrix.dotProduct` directly.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.ratListDotProduct`: compositional polynomial-time
  implementation of `ListMatrix.dotProduct` over `ℚ`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Mathlib.Tactic.Matrix

/-- Compositional polynomial-time certificate for Mathlib's padded list dot product
`ListMatrix.dotProduct` with unary cutoff and binary-encoded rational lists (`encRat`). -/
@[fun_prop]
theorem ratListDotProduct {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {v w : α → List ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encRat))
    (hw : ComputableInPolyTime w encIn (encList encRat)) :
    ComputableInPolyTime (fun x => ListMatrix.dotProduct (m x) (v x) (w x)) encIn encRat := by
  simp only [ListMatrix.dotProduct_eq_sum_map_range]
  polytime

end Turing.MultiTapeTM.ComputableInPolyTime
