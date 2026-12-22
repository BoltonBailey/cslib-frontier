/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Static half-arc entries

For a fixed base and incident side, evaluate the half-arc at the zero
lane once. Its block offset and lane mask suffice for every other lane.
The entire block lies in the level's numbered arc range.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open ShrinkVertexStep

/-- Static 2-word entry `(arcBase, xorMask)` for half-arc `side` at base `b` of level `L`. -/
@[expose] def levelArcEntry {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (side : Fin (deg + deg)) : ℕ × ℕ :=
  let e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  ((finProdFinEquiv e0.1).val * 2 ^ r, (BitString.equivFin r e0.2).val)

theorem arcNumber_halfArc_eq_xor {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (s : BitString r) (side : Fin (deg + deg)) :
    let entry := levelArcEntry L b side
    (arcNumber outB deg r (L.halfArc (b, s) (finSumFinEquiv.symm side))).val =
      entry.1 + (entry.2 ^^^ (BitString.equivFin r s).val) := by
  dsimp only [levelArcEntry]
  have hsh : (b, s) = shiftNum s (b, 0) := Prod.ext rfl (zero_add s).symm
  rw [hsh, L.halfArc_shiftNum]
  set e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  change (BitString.equivFin r (e0.2 + s)).val + 2 ^ r * (finProdFinEquiv e0.1).val = _
  rw [BitString.val_equivFin_add, Nat.add_comm, Nat.mul_comm]

theorem levelArcEntry_bounds {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (side : Fin (deg + deg)) :
    let entry := levelArcEntry L b side
    entry.1 + 2 ^ r ≤ outB * deg * 2 ^ r ∧ entry.2 < 2 ^ r := by
  dsimp only [levelArcEntry]
  set e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  refine ⟨?_, (BitString.equivFin r e0.2).isLt⟩
  simpa only [Nat.succ_mul] using
    Nat.mul_le_mul_right (2 ^ r) (Nat.succ_le_of_lt (finProdFinEquiv e0.1).isLt)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
