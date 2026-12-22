/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEnumeration

/-!
# Endpoint roles from physical slot records

Surviving supply columns have the same pattern of source and target roles in both layouts.
The theorem `retainedEndpoint` identifies the endpoint from the column via `retainedRole`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString (zmodEquivFin)
open Geometry SixPartyLayout

/-- The roles of a surviving supply column repeat with period four in the physical table. -/
def retainedRole (outgoing : Bool) (col : ℕ) : Site :=
  let k := col % 4
  if outgoing then
    if k < 2 then .opposite else if k = 2 then .merged else .remote
  else if k = 0 ∨ k = 3 then .merged else .remote

private theorem roles :
    ∀ (first outgoing : Bool) (c : Fin 8),
      firstGroup (supplyOrder c) ≠ first →
        retainedRole outgoing c.val = SixPartyLayout.site first
          ((if outgoing then supplySrc else supplyTgt) (supplyOrder c)) := by decide

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The endpoint of each retained physical subdivision is exactly the role obtained by
reading its supply column, with a common rule for both layouts. -/
theorem retainedEndpoint (outgoing : Bool) (c : Fin 8) (m : step.geometry.Motif)
    (s : Fin (cutCounts (2 ^ j) out step.layout c)) :
    let e := supplyOrder c
    step.geometry.paddedEnd (cyclicTag (zmodEquivFin (tagBits (2 ^ j)))) step.layout outgoing
      (Sum.inl ⟨e, m, s⟩) = step.geometry.roleSite step.layout m (retainedRole outgoing c.val) := by
  have h := roles step.layout outgoing c (retained s)
  cases outgoing <;> exact congrArg (step.geometry.roleSite step.layout m) h.symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
