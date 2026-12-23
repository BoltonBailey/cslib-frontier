/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryGeometry
import CslibFrontier.Computability.WordRAM.Trace.ButterflyPacketBounds

/-!
# Packet bounds for the chronological and sorted readers

## Main results

* `Chronological.address_bounds` covers the fixed input row, local predecessor and carry.
* `SortedMemoryGeometry.address_room` supplies the active range and payload bounds for
  two adjacent reads. Both results allow the time index to occupy the full word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

open Layers Clock

namespace Chronological

private theorem current_end {h low r k w base m : ℕ} (v : Position h) (fixedAt pre ticks : ℕ) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (base + 4 * P.slots) → ∀ o : Offset low, Fits m (L.current o.val + L.stride) := by
  intro L P room o
  exact room.of_le (RelayScan.terminal_end_le v.1 false o L.stride base)

private theorem edge_end {h low r k w base m : ℕ} (v : Position h) (fixedAt pre ticks : ℕ)
    (lane : 0 < v.2.val) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (base + 4 * P.slots) → Fits m (L.edge + L.stride) := by
  intro L P room
  let j := Neighbors.carry v.2 lane
  let side := decide (((finRotate _).symm v.1).val ≤ j.val)
  have he : L.edge = P.incBase side + (SlotDirection.cells h low + j.val) * L.stride := by
    simp only [L, physical, lane, dite_eq_left, P, side, j]
  rw [he]
  exact room.of_le (RelayScan.carry_end_le v.1 side j low L.stride base)

private theorem absolute {h low m : ℕ} (v : Position h) (o : Offset low) (time : h + low ≤ m) :
    Fits m (2 ^ low * v.2.val + o.val) := by
  rw [Nat.add_comm]
  exact Fits.mono (show Fits (h + low) _ from (Batcher.row v.2 o).isLt) time

/-- One packet bound and the fixed input extent supply the address and counter fits at
every chronological offset. -/
theorem address_bounds {h low r k w base m : ℕ} (v : Position h) (fixedAt pre ticks : ℕ) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    h + low ≤ m → Fits m (base + 4 * P.slots) → Fits m (fixedAt + (r + 2) * k) →
    Fits m (2 ^ low) ∧ ∀ o : Offset low,
      Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w) := by
  intro L P hTime hPacket hStart
  have hRow : (r + 2) * k ≤ tickWidth r k w := by rw [tickWidth]; omega
  have hStride : tickWidth r k w ≤ L.stride := by
    change tickWidth r k w ≤ tickWidth r k w + memoryWidth h low w
    omega
  have hEdge : Fits m (L.edge + (r + 2) * k) := by
    by_cases hLane : 0 < v.2.val
    · exact (edge_end (low := low) (r := r) (k := k) (w := w) (base := base) v fixedAt pre ticks
        hLane hPacket).of_le (Nat.add_le_add_left (hRow.trans hStride) _)
    · have he : L.edge = fixedAt := by simp only [L, physical, hLane, ↓reduceDIte]
      rwa [he]
  have hl : low < m := by have := v.1.isLt; omega
  refine ⟨Nat.pow_lt_pow_right (by decide : 1 < 2) hl, ?_⟩
  intro o
  have hCur : Fits m (L.current o.val + tickWidth r k w) :=
    (current_end (r := r) (k := k) (w := w) (base := base) v fixedAt pre ticks hPacket o).of_le
      (Nat.add_le_add_left hStride _)
  refine ⟨absolute v o hTime, ?_, hCur⟩
  rw [Layout.previous]
  split
  · exact hStart
  · split
    · exact hEdge
    · exact hCur.of_le (Nat.add_le_add (Nat.sub_le ..) hRow)

end Chronological

namespace SortedMemoryGeometry

/-- Sorted order uses every offset. Both payload fields fit, including the fallback
read on the first global row where the previous address is the terminal base. -/
theorem address_room {h low r k w base m : ℕ} (v : Position h) (o : Offset low) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    h + low ≤ m → Fits m (base + 4 * P.slots) →
    (L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ∧
      Fits m (L.origin + o.val) ∧
      Fits m (L.current o.val + skip h low r k w + Memory.fields (w + 1) w) ∧
      Fits m (L.previous o.val + skip h low r k w + Memory.fields (w + 1) w) := by
  intro L P hTime hPacket
  have hAbs : L.origin + o.val = (Batcher.row v.2 o).val := Nat.add_comm ..
  have hWidth : skip h low r k w + Memory.fields (w + 1) w = L.stride :=
    Nat.add_assoc ..
  have hCurrent : Fits m (L.current o.val + L.stride) :=
    Chronological.current_end (r := r) (k := k) (w := w) (base := base) v 0 0 0 hPacket o
  have hPrevious : Fits m (L.previous o.val + L.stride) := by
    rw [Chronological.Layout.previous]
    split
    · exact hCurrent.of_le (by
        change L.terminal + L.stride ≤ L.current o.val + L.stride
        rw [Chronological.Layout.current]
        omega)
    · rename_i hNZ
      split
      · rename_i ho
        have hLane : 0 < v.2.val := Nat.pos_of_ne_zero fun hl =>
          hNZ (show 2 ^ low * v.2.val + o.val = 0 by rw [hl, ho, Nat.mul_zero, Nat.add_zero])
        exact Chronological.edge_end (low := low) (r := r) (k := k) (w := w) (base := base)
          v 0 0 0 hLane hPacket
      · exact hCurrent.of_le (Nat.add_le_add_right (Nat.sub_le ..) _)
  refine ⟨⟨Nat.zero_le _, hAbs ▸ (Batcher.row v.2 o).isLt⟩,
    Chronological.absolute v o hTime, ?_, ?_⟩
  · rwa [Nat.add_assoc (L.current o.val), hWidth]
  · rwa [Nat.add_assoc (L.previous o.val), hWidth]

end SortedMemoryGeometry

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
