/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces

/-!
# Hidden fields of a shrinking recipe

The owner and private orders determine the offsets in a packed hidden word.
Each direct piece reads its specified field regardless of the received bits.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe SixPartyLayout Geometry

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

/-- The hidden bits of an oriented half-wire of an old tensor of the fiber. -/
def halfPiece (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) : Piece :=
  .hid (step.halfOffset N v owners (owners u) (finSumFinEquiv s))
    (step.halfWidth N v owners (owners u) (finSumFinEquiv s))

/-- The hidden bits of a private supply word. -/
def privPiece (x : (a : step.geometry.LocalSite step.layout
    (step.outputNumbering.nodes.symm v)) × Private step.layout a.val.2) :
    Piece :=
  .hid (step.privOffset N term v owners privOrder (privOrder x))
    (step.privWidth N term v privOrder (privOrder x))

variable (z : step.PreparedHidden N term v) (recv : List Bool)

local notation "env" => (List.ofFn (step.hiddenWord N term v owners privOrder z), recv)

/-- An old half-wire is read from its owner's section of the hidden word. -/
theorem readAll_halfPiece (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    Src.readAll env (step.halfPiece N v owners u s).direct =
      List.ofFn (step.geometry.oldSlot (step.inputNetwork N).width _
        (z.1 (step.fiberEquiv v u)) s) := by
  unfold halfPiece
  rw [Piece.readAll_hid _ (by
    rw [List.length_ofFn]
    exact (step.halfOffset_end N v owners _ _).trans (Nat.le_add_right _ _))]
  refine (step.read_hiddenWord_half N term v owners privOrder z (owners u)
    (finSumFinEquiv s)).trans ?_
  unfold ownerAt
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A private word is read after the complete owner section. -/
theorem readAll_privPiece
    (x : (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) :
    Src.readAll env (step.privPiece N term v owners privOrder x).direct =
      List.ofFn (z.2 x.1 x.2) := by
  unfold privPiece
  rw [Piece.readAll_hid _ (by
    rw [List.length_ofFn]
    exact step.privOffset_end N term v owners privOrder _)]
  refine (step.read_hiddenWord_private N term v owners privOrder z (privOrder x)).trans ?_
  rw [Equiv.symm_apply_apply]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
