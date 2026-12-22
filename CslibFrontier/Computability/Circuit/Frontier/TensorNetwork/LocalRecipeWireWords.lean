/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexTensors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists

/-!
# Half-wire words at a shrinking step

`Geometry.oldArgsWordEquiv` packs one old tensor and `BinaryLane.levelRec` lists the
received bits of a numbered position. Both put departing half-wires before arriving
ones. The read lemmas recover each slot, including slots of width zero.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Recipe SixPartyLayout

namespace Geometry

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) (w : Dart X T L d → ℕ)
  (u : OldPosition X T L d)

/-- The width of each oriented half-wire of an old tensor: departures, then arrivals. -/
def slotWidth : Fin d ⊕ Fin d → ℕ :=
  Sum.elim (fun i => w (incidentDart u i)) (fun i => w (G.move.symm (incidentDart u i)))

/-- The half-wire words of an old tensor, indexed by oriented slot. -/
def oldSlot (x : G.OldArgs w u) : (s : Fin d ⊕ Fin d) → BitString (G.slotWidth w u s) :=
  (Equiv.sumPiEquivProdPi fun s => BitString (G.slotWidth w u s)).symm x

/-- The half-wires of an old tensor as one word: departures, then arrivals. -/
def oldArgsWordEquiv :
    G.OldArgs w u ≃ BitString (∑ i : Fin (d + d), G.slotWidth w u (finSumFinEquiv.symm i)) :=
  (Equiv.sumPiEquivProdPi fun s => BitString (G.slotWidth w u s)).symm.trans
    ((Equiv.piCongrLeft (fun s => BitString (G.slotWidth w u s)) finSumFinEquiv.symm).symm.trans
      (sliceFields fun i => G.slotWidth w u (finSumFinEquiv.symm i)).symm)

/-- Packing follows the order of the two summands. -/
private theorem oldArgsWordEquiv_apply (x : G.OldArgs w u) :
    G.oldArgsWordEquiv w u x = (sliceFields fun i => G.slotWidth w u (finSumFinEquiv.symm i)).symm
      (fun i => G.oldSlot w u x (finSumFinEquiv.symm i)) :=
  rfl

/-- One oriented half-wire inside the word of its old tensor. -/
theorem read_oldArgsWordEquiv (x : G.OldArgs w u) (s : Fin d ⊕ Fin d) :
    ((List.ofFn (G.oldArgsWordEquiv w u x)).drop (Packing.offset
        (fun i => G.slotWidth w u (finSumFinEquiv.symm i)) id (finSumFinEquiv s))).take
      (G.slotWidth w u (finSumFinEquiv.symm (finSumFinEquiv s))) =
      List.ofFn (G.oldSlot w u x s) := by
  rw [oldArgsWordEquiv_apply]
  refine Eq.trans (drop_take_ofFn_sliceFields_symm_block
    (fun i => G.slotWidth w u (finSumFinEquiv.symm i)) _ (finSumFinEquiv s)) ?_
  rw [Equiv.symm_apply_apply]

end Geometry

namespace BinaryLane

variable {n d r : ℕ} (L : Level n d r) {w : Arc n d r → ℕ} (u : NumberedPosition n r)

/-- The width of each oriented half-wire of a numbered position: departures, then arrivals. -/
def levelRecWidth (w : Arc n d r → ℕ) (i : Fin (d + d)) : ℕ :=
  w (L.halfArc u (finSumFinEquiv.symm i))

/-- The received bits of a numbered position: its departures, then its arrivals. -/
def levelRec (bits : (e : Arc n d r) → BitString (w e)) : List Bool :=
  (List.ofFn fun i : Fin (d + d) => List.ofFn (bits (L.halfArc u (finSumFinEquiv.symm i)))).flatten

variable (bits : (e : Arc n d r) → BitString (w e))

/-- The received word has the sum of the individual slot widths. -/
theorem length_levelRec : (levelRec L u bits).length = ∑ i, levelRecWidth L u w i := by
  simp [levelRec, List.length_flatten, List.sum_ofFn, levelRecWidth]

/-- The received bits of one oriented half-wire. -/
theorem read_levelRec (s : Fin d ⊕ Fin d) :
    ((levelRec L u bits).drop (Packing.offset (levelRecWidth L u w) id (finSumFinEquiv s))).take
      (levelRecWidth L u w (finSumFinEquiv s)) = List.ofFn (bits (L.halfArc u s)) := by
  have hw : (fun i => (List.ofFn (bits (L.halfArc u (finSumFinEquiv.symm i)))).length) =
      levelRecWidth L u w := funext fun i => List.length_ofFn
  have := drop_take_flatten_ofFn_block
    (fun i => List.ofFn (bits (L.halfArc u (finSumFinEquiv.symm i)))) (finSumFinEquiv s)
  rw [hw, List.length_ofFn] at this
  unfold levelRec
  refine Eq.trans this ?_
  rw [Equiv.symm_apply_apply]

/-- The received bits of one oriented half-wire end within the received bits. -/
theorem levelRec_end (s : Fin d ⊕ Fin d) :
    Packing.offset (levelRecWidth L u w) id (finSumFinEquiv s) +
      levelRecWidth L u w (finSumFinEquiv s) ≤ (levelRec L u bits).length := by
  rw [length_levelRec]
  exact Packing.offset_add_le_sum _ id _

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
