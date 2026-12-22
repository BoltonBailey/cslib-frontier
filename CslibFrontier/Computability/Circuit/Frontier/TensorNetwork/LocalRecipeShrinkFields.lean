/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkSupply
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeReceived
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# The prepared fields of a shrinking step

`recordPieces` assigns pieces to each record kind. `shrinkFields` puts them
in address order, and `read_shrinkFields` recovers the prepared source word
at every address, including an empty map record.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)
  {count : ℕ} (order : step.Records v ≃ Fin count)

variable [CommSemiring K] (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- Resolve direct words and the two kinds of incident slices for one local record. -/
@[expose] def recordPieces : step.Records v → List Piece
  | .inl s => [recvPiece B v (step.outputNumbering.network term.network).width s]
  | .inr (.inl (u, s)) => [step.halfPiece N v owners u s]
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => []
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    step.demandPieces N term v order
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ S grid
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    step.supplyPieces N term v owners privOrder order
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inr e))⟩, owner⟩) =>
    [step.privPiece N term v owners privOrder ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩,
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩]

/-- The pieces of all prepared fields, in address order. -/
@[expose] def shrinkFields : List (List Piece) :=
  List.ofFn fun i => step.recordPieces N term v owners privOrder order S grid
    (order.symm i)

local notation "fields" => step.shrinkFields N term v owners privOrder order S grid

/-- A lookup at the assigned address gives the pieces of the original record. -/
private theorem shrinkFields_getD (key : step.Records v) :
    (fields).getD (order key).val [] =
      step.recordPieces N term v owners privOrder order S grid key := by
  rw [shrinkFields, List.getD_ofFn, Equiv.symm_apply_apply]

variable (z : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))

local notation "eval" => step.preparedTerm N term S grid
local notation "env" =>
  (List.ofFn (step.hiddenWord N term v owners privOrder z), levelRec B v bits)

/-- Every addressed field reads the corresponding word of the prepared contraction. -/
theorem read_shrinkFields (key : step.Records v) :
    Src.readAll env (fieldSrc fields ((fields).getD (order key).val [])) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  have recv (s : Fin out ⊕ Fin out) :
      Src.readAll env (baseField fields (order (.inl s)).val) =
        List.ofFn (bits (B.halfArc v s)) := by
    rw [baseField, shrinkFields_getD, recordPieces, List.flatMap_singleton, readAll_recvPiece]
  have half (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
      Src.readAll env (baseField fields (order (step.halfKey v u s)).val) =
        List.ofFn ((eval).sourceWord v z bits (step.halfKey v u s)).2 := by
    rw [baseField, shrinkFields_getD, halfKey, recordPieces, List.flatMap_singleton,
      readAll_halfPiece]
    cases s <;> rfl
  rw [shrinkFields_getD]
  match key with
  | .inl s =>
    rw [recordPieces, readAll_fieldSrc, List.flatMap_singleton]
    exact readAll_recvPiece B v _ bits s
  | .inr (.inl (u, s)) =>
    rw [recordPieces, readAll_fieldSrc, List.flatMap_singleton]
    have h := step.readAll_halfPiece N term v owners privOrder z (levelRec B v bits) u s
    cases s <;> exact h
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, mo, .inr (.inl ())⟩, owner⟩) =>
    exact step.read_demandPieces N term v order
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ S grid env z bits fields half
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inl e))⟩, owner⟩) =>
    exact step.read_supplyPieces N term v owners privOrder order S grid z bits fields recv
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inr e))⟩, owner⟩) =>
    rw [recordPieces, readAll_fieldSrc, List.flatMap_singleton]
    exact step.readAll_privPiece N term v owners privOrder z _ _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
