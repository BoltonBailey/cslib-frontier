/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGuardedRefresh

/-!
# The terminal shrinking tapes as inputs to refresh admission

The scan writes its maxima immediately after the last route. The original
refresh choices remain below the initial workspace throughout shrinking.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open RefreshNumbering NativeGraphAdmission NativeIndexedPayload
open PortRefresh.BundlePlan.NativeRegionAdmission

/-- Start refresh scratch space at the first address past the two terminal tapes. -/
@[expose] def Arena.refreshArrays (a : Arena) : NativeRegionScan.Arrays :=
  ⟨a.widths, a.routes, a.routes + a.count⟩

namespace TerminalArena

/-- The terminal graph fits before the maxima, which also start above the initial base. -/
theorem refresh_layout (p r : ℕ) (js : List ℕ) (n j base : ℕ) :
    let a := finalArena p r js n j base
    NativeRegionScan.Layout a.refreshArrays (beforeRefresh (j :: js) n * 2 ^ p * 2 ^ (p + r)) ∧
      base ≤ a.refreshArrays.maxima := by
  intro a
  obtain ⟨count, sep, lower⟩ := final_layout p r js n j base
  rw [← count]
  have first : a.widths + a.count ≤ a.routes + a.count := sep.le.trans (Nat.le_add_right ..)
  exact ⟨⟨first, le_rfl⟩, lower.trans ((Nat.le_add_right ..).trans first)⟩

end TerminalArena

/-- Shrinking preserves the complete candidate array when its frame covers the raw input. -/
theorem rawWords_of_frame {D : Type} [Fintype D] {n p r raw base : ℕ}
    (e : D ≃ Fin (Fintype.card D)) {old newMem : ℕ → ℕ}
    (payload : raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D) ≤ base)
    (frame : ∀ addr < base, newMem addr = old addr) :
    rawWords n p r e raw newMem = rawWords n p r e raw old := by
  funext x j
  apply frame
  rw [Nat.add_assoc, Nat.mul_comm (regionNumber x.1 x.2).val]
  exact (Nat.add_lt_add_left (Nat.mul_add_lt_mul_of_lt_of_lt
    (regionNumber x.1 x.2).isLt (arcOrder e j).isLt) raw).trans_le payload

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
