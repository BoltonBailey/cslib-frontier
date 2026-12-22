/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalArguments

/-!
# Reading the previous input through a shrinking step

Gather all half-wires of one owner from the hidden word. Their list
in the numbered order is the input of the previous tensor under its
original assignment, for arbitrary owner and private-field orders.
-/

public section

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
  (z : step.PreparedHidden N term v) (recv : List Bool)

local notation "env" => (List.ofFn (step.hiddenWord N term v owners privOrder z), recv)

/-- The half-wire pieces for one owner recover its whole previous input in numbered order.
Resolving these pieces does not inspect the other fields or the received tape. -/
theorem read_oldOut (u : {u // step.place u = v}) (fields : List (List Piece)) :
    levelRec A u.val (step.originalArguments N v (step.fiberEquiv v u)
      (z.1 (step.fiberEquiv v u))) =
      Src.readAll env (fieldSrc fields
        (List.ofFn fun i => step.halfPiece N v owners u (finSumFinEquiv.symm i))) := by
  rw [readAll_fieldSrc, List.flatMap_def, List.map_ofFn, levelRec]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  change _ = Src.readAll env (step.halfPiece N v owners u (finSumFinEquiv.symm i)).direct
  rw [step.readAll_halfPiece]
  cases finSumFinEquiv.symm i with
  | inl k =>
    exact congrArg (fun a : PreparedWord => List.ofFn a.2)
      (step.originalArguments_departure v N u (z.1 (step.fiberEquiv v u)) k)
  | inr k =>
    exact congrArg (fun a : PreparedWord => List.ofFn a.2)
      (step.originalArguments_arrival v N u (z.1 (step.fiberEquiv v u)) k)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
