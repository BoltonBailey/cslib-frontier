/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords

/-!
# Received pieces at a numbered position

The same recipe piece reads an oriented half-wire after shrinking or refresh.
A second read extracts an interval within that wire, as needed for segments
of a received bundle. Neither read depends on the hidden tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe

variable {n d r : ℕ} (L : Level n d r) (u : NumberedPosition n r) {w : Arc n d r → ℕ}

/-- The direct received piece for a departing or arriving half-wire. -/
def recvPiece (w : Arc n d r → ℕ) (s : Fin d ⊕ Fin d) : Piece :=
  .recv (Packing.offset (levelRecWidth L u w) id (finSumFinEquiv s))
    (levelRecWidth L u w (finSumFinEquiv s))

variable (hidden : List Bool) (bits : (e : Arc n d r) → BitString (w e)) (s : Fin d ⊕ Fin d)

/-- The direct read returns all bits of the selected half-wire in order. -/
theorem readAll_recvPiece :
    Src.readAll (hidden, levelRec L u bits) (recvPiece L u w s).direct =
      List.ofFn (bits (L.halfArc u s)) := by
  rw [recvPiece, Piece.readAll_recv _ (levelRec_end L u bits s), read_levelRec]

/-- A received piece starting inside a half-wire reads the corresponding sublist. -/
theorem readAll_recvSegment {a b : ℕ} (h : a + b ≤ w (L.halfArc u s)) :
    Src.readAll (hidden, levelRec L u bits)
      (Piece.recv (Packing.offset (levelRecWidth L u w) id (finSumFinEquiv s) + a) b).direct =
      ((List.ofFn (bits (L.halfArc u s))).drop a).take b := by
  have hw : a + b ≤ levelRecWidth L u w (finSumFinEquiv s) := by
    rwa [levelRecWidth, Equiv.symm_apply_apply]
  have bound := levelRec_end L u bits s
  rw [Piece.readAll_recv _ (by dsimp; omega), ← read_levelRec L u bits s,
    List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
