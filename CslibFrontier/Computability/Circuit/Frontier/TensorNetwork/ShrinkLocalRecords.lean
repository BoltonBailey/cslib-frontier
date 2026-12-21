/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement

/-!
# Record counts in one numbered shrinking step

Index a map entry once for all its hidden assignments. The entry has one exterior
argument and a field for each incident supply edge. Assign each absorbed supply
field to its source party so that its summation is recorded once at its own site.
A packed vertex also reads the half-wires of each old tensor it owns and the
incoming and outgoing slots of its numbered graph.

## Main results

* `ShrinkVertexStep.card_records` counts the immediate records exactly.
* `ShrinkVertexStep.record_sum_le` includes the cost of all preceding vertices placed here.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout Finset

/-- One map operation, one exterior argument, incident supply arguments, and the
private fields summed at the source party of an absorbed edge. -/
abbrev PartyRecord (first : Bool) (p : Party) :=
  Unit ⊕ Unit ⊕ Incident p ⊕ {e : Supply // supplySrc e = p ∧ firstGroup e = first}

private theorem card_partyRecords (first : Bool) : (∑ p : Party, Nat.card (PartyRecord first p)) =
    32 := by
  cases first <;> simp only [Nat.card_eq_fintype_card] <;> decide

/-- Common record bound for the two layouts at fixed input and output degrees. -/
def shrinkRecordBound (d out : ℕ) : ℕ :=
  let ratio := 2 ^ (2 * d + 1) * d
  2 * out + ratio * (2 * d) + (d * (3 * (ratio / 4))) * 32

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Addresses of immediate fields and map operations at a packed position.
Its old vertex operations are counted recursively through the fiber of the placement. -/
abbrev Records (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :=
  (Fin out ⊕ Fin out) ⊕
  ({u // step.place u = v} × (Fin (2 ^ j) ⊕ Fin (2 ^ j))) ⊕
  {a : (p : Party) × step.geometry.Motif × PartyRecord step.layout p //
    step.geometry.recordSite step.layout (SixPartyLayout.site step.layout) a =
      step.outputNumbering.nodes.symm v}

/-- The record bound is independent of the layout, widths, suffix and graph size. -/
theorem card_records (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    Nat.card (step.Records v) = shrinkRecordBound (2 ^ j) out := by
  have hm := step.geometry.card_roleRecords (PartyRecord step.layout)
    step.layout (SixPartyLayout.site step.layout) (step.outputNumbering.nodes.symm v)
  rw [card_partyRecords] at hm
  simp only [Records, Nat.card_sum, Nat.card_prod, hm, step.card_fiber, Nat.card_fin, ← two_mul,
    shrinkRecordBound, Nat.add_assoc]

/-- Counting the local records once and the preceding contributions at their
actual owners bounds the complete recursive expansion of this packed vertex. -/
theorem record_sum_le (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (cost : Fin n × BitString (shrinkBits j r) → ℕ) (a : ℕ) (h : ∀ u, cost u ≤ a) :
    Nat.card (step.Records v) + (∑ u : {u // step.place u = v}, cost u.val) ≤
      shrinkRecordBound (2 ^ j) out + (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) * a := by
  classical
  rw [step.card_records]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : {u // step.place u = v}, a := sum_le_sum fun u _ => h u.val
    _ = _ := by simp [← Nat.card_eq_fintype_card, step.card_fiber]

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
