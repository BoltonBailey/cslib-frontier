/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGroupedRanks

/-!
# Numbered child routing and widths from ranked endpoint rows

Both orientations use the same scratch ordinal. Inverting its outgoing numbering recovers
the width record for any numbered child dart. Its incoming numbering at that same ordinal
gives the full routed dart, including its incoming slot. See `slotDart_word`,
`route_from_sourceRow` and `width_from_sourceRow`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "U" => n * 2 ^ tagBits (2 ^ j)
local notation "pad" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))
local notation "S" => bundleCount n j r * (3 * quarter (2 ^ j)) *
  (∑ c, cutCounts (2 ^ j) out step.layout c) +
  (U * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout)

/-- Scratch ordinal to the outgoing numbered dart, the destination of the width scatter. -/
def sourceDart : Fin S ≃ Arc U out r := step.slotRow.trans step.outputNumbering.edges

/-- The native position word and the relative rank in its fiber suffice to number the dart. -/
theorem slotDart_word (outgoing : Bool) (i : Fin S) :
    (arcNumber _ _ _ (step.slotDart outgoing (step.slotRow i))).val =
      let pos := (step.slotGroup outgoing (step.slotRow i)).val
      let rank := (step.rankedEndpoint outgoing (step.slotRow i)).2.val
      pos % 2 ^ r + 2 ^ r * (rank + out * (pos / 2 ^ r)) := by
  let a := step.slotRow i
  let b := step.rankedEndpoint outgoing a
  change (arcNumber _ _ _ ((packedNumbers n _ (b.1.1, b.1.2.1), b.2), b.1.2.2)).val =
    (compactPosition b.1).val % 2 ^ r +
      2 ^ r * (b.2.val + out * ((compactPosition b.1).val / 2 ^ r))
  rw [compactPosition_val]
  have h := (BitString.equivFin r b.1.2.2).isLt
  simp [arcNumber, packedNumbers, finProdFinEquiv,
    Nat.add_mul_div_left, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

/-- Following the source scatter backwards and the target scatter forwards recovers routing. -/
theorem route_from_sourceRow (a : Arc U out r) :
    B.route a = step.slotDart false (step.slotRow (step.sourceDart.symm a)) := by
  have route := step.slotDart_route (step.slotRow (step.sourceDart.symm a))
  change B.route (step.sourceDart (step.sourceDart.symm a)) = _ at route
  rwa [Equiv.apply_symm_apply] at route

/-- Inverting the outgoing enumeration scatters the stored width onto its numbered child arc. -/
theorem width_from_sourceRow {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (a : Arc U out r) :
    NativeSlotRecord.fields step term.width (step.slotRow (step.sourceDart.symm a)) 5 =
      (step.outputNumbering.network term.network).width a := by
  rw [NativeSlotRecord.fields_width step N term]
  exact congrArg _ (step.sourceDart.apply_symm_apply a)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
