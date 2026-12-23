/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan

/-!
# Whole rows in the physical butterfly packet

The chronological check reads a prefix and the sorted-memory check reads
a suffix of the same row. A bound on the exclusive end covers both,
including zero-width fields.

## Main results

* `RelayScan.terminal_end_le` locates the final layer on either outgoing port.
* `RelayScan.carry_end_le` bounds the incoming row for every carry index.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan

open Layers SlotDirection

variable {h low width base : ℕ}

/-- A row within a single port ends inside the packet if the entire port does. -/
theorem row_end_le (k : Fin h) {start i : ℕ}
    (hi : i < cells h low + h)
    (hs : start + (physical k low width base).slots ≤
      base + 4 * (physical k low width base).slots) :
    start + i * width + width ≤ base + 4 * (physical k low width base).slots := by
  apply le_trans _ hs
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right width hi) _

/-- Bound the end of a complete terminal row in the outgoing
portion of the packet. The formula uses a layer base followed by a row offset. -/
theorem terminal_end_le (k : Fin h) (side : Bool) (o : Offset low) (width base : ℕ) :
    let P := physical k low width base
    P.outBase side + ((h + low) * (h + low) * 2 ^ low) * width + o.val * width + width ≤
      base + 4 * P.slots := by
  intro P
  have ho : (h + low) * (h + low) * 2 ^ low + o.val < cells h low := by
    rw [cells, Nat.succ_mul]
    exact Nat.add_lt_add_left o.isLt _
  rw [Nat.add_assoc (P.outBase side), ← Nat.add_mul]
  apply row_end_le k (ho.trans_le (Nat.le_add_right _ _))
  change base + side.toNat * P.slots + P.slots ≤ base + 4 * P.slots
  cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The carry array starts after the ordinary cells. Either incoming port
has room for the entire carry word, independently of the routing decision. -/
theorem carry_end_le (k : Fin h) (side : Bool) (j : Fin h) (low width base : ℕ) :
    let P := physical k low width base
    P.incBase side + (cells h low + j.val) * width + width ≤ base + 4 * P.slots := by
  intro P
  apply row_end_le k (Nat.add_lt_add_left j.isLt (cells h low))
  change base + (2 + side.toNat) * P.slots + P.slots ≤ base + 4 * P.slots
  cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.RelayScan
