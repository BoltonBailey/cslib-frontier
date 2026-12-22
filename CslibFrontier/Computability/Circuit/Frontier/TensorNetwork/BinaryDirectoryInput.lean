/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryBlocks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryDirectoryTape

/-!
# Incident words from a packed directory tape

`recvList` reads raw headers and slices even on malformed tapes.
`recvList_eq_cleanList` identifies the result once the directory widths
agree with a layout that fits. The unused suffix is arbitrary.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape

open BitString

variable {n d r q size : ℕ}

/-- Read a directory word and its payload for each departure and then each arrival. -/
@[expose] def recvList (L : Level n d r) (x : NumberedPosition n r)
    (rec : Rec n d r q size) : List Bool :=
  (List.ofFn fun i : Fin (d + d) =>
    let a := L.halfArc x (finSumFinEquiv.symm i)
    let start := ((layout (width rec)).slice a).start
    List.ofFn (rec.1 a) ++ ((List.ofFn rec.2).drop start).take (width rec a)).flatten

/-- Directory agreement and sufficient capacity recover the received list
of the unpacked assignment, without a padding check. -/
theorem recvList_eq_cleanList (L : Level n d r) (x : NumberedPosition n r)
    (rec : Rec n d r q size) {w : Arc n d r → ℕ} (hw : width rec = w)
    (fits : (layout w).extent ≤ size) :
    recvList L x rec = cleanList q L w x ((layout w).unpackPrefix fits rec.2) := by
  subst w
  unfold recvList cleanList
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  let a := L.halfArc x (finSumFinEquiv.symm i)
  refine congrArg₂ List.append ?_ ?_
  · rw [width, lowBits_eq_ofFn_equivFin_symm, Equiv.symm_apply_apply]
  · rw [FieldTape.unpackPrefix_eq_sliceBits]
    exact (ofFn_sliceBits_of_le rec.2 (((layout (width rec)).slice a).endpoint.trans fits)).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape
