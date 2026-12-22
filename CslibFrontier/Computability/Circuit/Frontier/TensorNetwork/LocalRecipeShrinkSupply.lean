/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkPieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMapPieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists

/-!
# Reading an incident supply in a shrinking recipe

`supplyPieces` selects a single private word or concatenates the retained child slots.
`read_supplyPieces` recovers the prepared record in either case, assuming only that
the received addresses read the corresponding half-wires.
-/

public section

open Cslib.ForMathlib.Fin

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

local notation "here" => step.outputNumbering.nodes.symm v
local notation "next" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))

/-- An incident supply of a local map uses its private word if absorbed, else its child pieces. -/
@[expose] def supplyPieces (m : step.geometry.LocalMap step.layout here) (e : Incident m.party) :
    List Piece :=
  if absorbed : firstGroup e.val = step.layout then
    [step.privPiece N term v owners privOrder ⟨m.fst, step.absorbedArgument v m e absorbed⟩]
  else
    [.slice (List.ofFn fun i : Fin (keptCount (2 ^ j) out step.layout e.val) =>
        (order (step.incidentSlotKey v (step.geometry.mapPiece next here m e i))).val) 0
      (term.width m.motif e.val)]

variable [CommSemiring K] (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (z : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (fields : List (List Piece))

local notation "eval" => step.preparedTerm N term S grid

local notation "env" =>
  (List.ofFn (step.hiddenWord N term v owners privOrder z), levelRec B v bits)

private theorem cast_bits {w w' : Supply → ℕ} (h : w = w') {p : Party}
    (x : SourceFields w p) (e : Incident p) :
    List.ofFn (cast (congrArg (fun w => SourceFields w p) h) x e) = List.ofFn (x e) := by
  subst h
  rfl

/-- The supply slot in the field table reads the exact prepared supply word. -/
theorem read_supplyPieces
    (received : ∀ s, Src.readAll env (baseField fields (order (.inl s)).val) =
      List.ofFn (bits (B.halfArc v s)))
    (m : step.geometry.LocalMap step.layout here) (e : Incident m.party) :
    Src.readAll env (fieldSrc fields (step.supplyPieces N term v owners privOrder order m e)) =
      List.ofFn ((eval).sourceWord v z bits (step.partyKey v m (.inr (.inr (.inl e))))).2 := by
  have supply := step.prepareWord_mapSupply N term v S grid z bits m e
  change _ = List.ofFn ((step.prepareWord N term v S grid z bits
    (step.partyKey v m (.inr (.inr (.inl e))))).getD ⟨0, Fin.elim0⟩).2
  rw [supply, Option.getD_some]
  refine Eq.trans ?_ (cast_bits (grid.width_eq m.motif) _ e).symm
  rw [readAll_fieldSrc, supplyPieces]
  split
  · rename_i absorbed
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      step.preparedMapSupply_absorbed N term v z bits m e absorbed]
    exact step.readAll_privPiece N term v owners privOrder z _ _
  · rename_i shared
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Piece.readAll_slice,
      List.drop_zero, List.flatMap_def, List.map_ofFn]
    let widths := balancedBlockSize (term.width m.motif e.val)
      (keptCount (2 ^ j) out step.layout e.val)
    have hsum : ∑ i, widths i = term.width m.motif e.val :=
      sum_balancedBlockSize _ (term.kept_pos ⟨e.val, shared⟩)
    suffices packed : (List.ofFn fun i => Src.readAll env (baseField fields
        (order (step.incidentSlotKey v (step.geometry.mapPiece next here m e i))).val)).flatten =
        List.ofFn (step.preparedMapSupply N term v z bits m e) by
      exact (congrArg (List.take _) packed).trans (List.take_of_length_le (by simp))
    rw [ofFn_eq_flatten_sliceAtWidth widths hsum]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    have word := step.prepare_mapPieceChild N term S grid v z bits m e i
    have cut := step.geometry.localMapInput_mapPiece next here m e i term.width term.kept_pos
      (step.packedArguments term v bits) z.2
    refine (received _).trans ?_
    exact (congrArg (fun a : PreparedWord => List.ofFn a.2) (Option.some.inj word)).trans
      (congrArg List.ofFn cut.symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
