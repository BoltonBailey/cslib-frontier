/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClockWindow
public import CslibFrontier.Computability.WordRAM.Trace.EventClock

/-!
# Register and event checks for packed ticks on the butterfly

The register, slot and event projections recover the three packed fields.
The theorem `native_iff` expresses the physical windows as the chronological
register checks and one formatting condition per event.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers PublicWiring RowAdjacency BinaryChoice Jobs Circuits Circuits.Boolean
variable {h low t r k w : ℕ}

/-- Chronological field containing the state after the tick, the public guess
and the raw probe and command emitted at that tick. -/
abbrev tickWidth (r k w : ℕ) := ((r + 2) * k + (w + 1)) + EventOutput.outputWidth w

/-- Serialize a native tick for the stationary fields of the sorter. -/
def pack (y : Row r k) (x : BinaryChoice.Slot w) (e : BitString (EventOutput.outputWidth w)) :
    BitString (tickWidth r k w) :=
  Fin.append (Fin.append (packedRow y) (Fin.append ((BitString.equivFin w).symm x.2)
    (fun _ => x.1))) e

/-- Decode the guessed register columns of a stationary tick. -/
def rowPart (v : BitString (tickWidth r k w)) : Row r k := fun c =>
  let i : Fin (r + 2) := match c with
    | .status => 0
    | .value => (0 : Fin (r + 1)).succ
    | .reg j => j.succ.succ
  BitString.equivFin k (BitString.block
    (v ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) i)

/-- Read the fixed binary-choice slot attached to the tick. -/
def slotPart (v : BitString (tickWidth r k w)) : BinaryChoice.Slot w :=
  let bits := v ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.natAdd ((r + 2) * k)
  (bits (Fin.last w), BitString.equivFin w (bits ∘ Fin.castAdd 1))

/-- The emitted event and command exposed directly at the source bucket. -/
def eventPart (v : BitString (tickWidth r k w)) : BitString (EventOutput.outputWidth w) :=
  v ∘ Fin.natAdd ((r + 2) * k + (w + 1))

/-- The register decoder recovers the packed register row. -/
theorem row_pack (y : Row r k) (x : BinaryChoice.Slot w)
    (e : BitString (EventOutput.outputWidth w)) : rowPart (pack y x e) = y := by
  funext c
  cases c <;> simp [rowPart, pack, Function.comp_def, block_packedRow, columnAt]
  rfl

/-- The choice decoder recovers the packed public slot. -/
theorem slot_pack (y : Row r k) (x : BinaryChoice.Slot w)
    (e : BitString (EventOutput.outputWidth w)) : slotPart (pack y x e) = x := by
  apply Prod.ext
  · change Fin.append _ _ (Fin.castAdd _ (Fin.natAdd _ (Fin.natAdd w (0 : Fin 1)))) = _
    simp only [Fin.append_left, Fin.append_right]
  · simp only [slotPart, pack, Function.comp_def, Fin.append_left, Fin.append_right,
      Equiv.apply_symm_apply]

/-- The event decoder recovers the packed physical probe and command word. -/
theorem event_pack (y : Row r k) (x : BinaryChoice.Slot w)
    (e : BitString (EventOutput.outputWidth w)) : eventPart (pack y x e) = e := by
  simp [eventPart, pack, Function.comp_def]

/-- Check the real successor comparator bits and the emitted event using the
instruction selected by the previous state and the current public slot. -/
def native (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) (p : List (Instruction .exact r))
    (u v : BitString (tickWidth r k w)) : Prop :=
  let y := rowPart u
  let z := clockSignals family alu w p (readRow y) (slotPart v)
  RowAdjacency.Checks cmp k z (rowPart v) ∧
    List.ofFn (eventPart v) = EventOutput.format w (y .status).val z.action

/-- The native checks at the physical bucket boundaries are equivalent to the complete
register bank and the specified probe and command at every actual clock tick. Prefix
and padding fields may be arbitrary. -/
theorem native_iff (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (ys : Fin t → Row r k)
    (xs : Fin t → BinaryChoice.Slot w) (es : Fin t → BitString (EventOutput.outputWidth w))
    (v : Fin (2 ^ (h + low)) → BitString (tickWidth r k w))
    (hv : ∀ j, v (position pre cap j) = pack (ys j) (xs j) (es j)) :
    let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    (∀ l, checks pre first (fun (_ : Fin t) => native cmp family alu p) l
      (fun o => v (Batcher.row l o)) (if 0 < l.val then
       some (v (Batcher.row (Neighbors.previous l) (Neighbors.last low))) else none)) ↔
      BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys ∧
        ∀ j, let y := PublicBuses.previous start ys j
          List.ofFn (es j) = EventOutput.format w (y .status).val
            (clockSignals family alu w p (readRow y) (xs j)).action := by
  intro first
  rw [checks_iff pre cap, bankAccepts_iff, PublicClock.checksPath_previous_iff, ← forall_and]
  apply forall_congr'
  intro j
  by_cases hz : j.val = 0 <;>
    simp only [hz, hv, ↓reduceDIte, ↓reduceIte, native, first, row_pack, slot_pack, event_pack,
      PublicBuses.previous]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
