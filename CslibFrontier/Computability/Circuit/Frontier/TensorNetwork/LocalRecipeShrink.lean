/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkSelector
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkOwner
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeOrdered

/-!
# A local recipe for one shrinking step

Use the chosen physical orders for fields, owners and maps. The recipe can
use any numerical labels. A scalar bank supplies labels that represent
the prepared contraction.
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

local notation "pieces" => step.shrinkFields N term v owners privOrder order S grid
local notation "eval" => step.preparedTerm N term S grid

variable {mc : ℕ}
  (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
  {c : Party → ℕ} (inc : ∀ p, Fin (c p) ≃ Incident p)

local notation "outputs" => fun u => List.ofFn fun i =>
  step.halfPiece N v owners u (Equiv.symm finSumFinEquiv i)

/-- Resolve the ordered shrinking pieces, party maps and owner half-wires. -/
@[expose] noncomputable def shrinkRecipe
    (number : ∀ m, ((eval).mapParameters v m).Parameter → ℕ) : LocalRecipe :=
  let maps (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :=
    (step.shrinkMap N term v S grid (fun key => order key) m (inc m.party)
      (number m)).toSelectorMap pieces
  ⟨step.fiberWidth N v owners + step.privateWidth N term v privOrder,
    (pieces).map (fieldSrc pieces), List.ofFn fun i => maps (mapOrder.symm i),
    List.ofFn fun i => fieldSrc pieces (outputs (owners.symm i))⟩

/-- The numbered recipe realizes the prepared term at this output position. -/
noncomputable def shrinkRepresents {k : ℕ} {scalar : Fin k → K}
    (bank : (eval).ScalarBank v scalar) :
    Represents (step.shrinkRecipe N term v owners privOrder order S grid mapOrder inc
        (fun m a => (bank.number m a).val)) (eval) v bank
      (fun bits => levelRec B v bits) (fun u bits => levelRec A u.val bits)
      (order.trans (finCongr (by simp [shrinkRecipe, shrinkFields])))
      (owners.trans (finCongr (by simp [shrinkRecipe]))) := by
  let maps (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :=
    (step.shrinkMap N term v S grid (fun key => order key) m (inc m.party)
      (fun a => (bank.number m a).val)).toSelectorMap pieces
  refine Represents.ofOrderedPieces (eval) v bank pieces
    (order.trans (finCongr (by simp [shrinkFields]))) maps mapOrder outputs owners
    (step.hiddenWord N term v owners privOrder) ?_ ?_ ?_
  · exact fun z bits key =>
      step.read_shrinkFields N term v owners privOrder order S grid z bits key
  · exact fun z bits u => step.read_oldOut N term v owners privOrder z (levelRec B v bits) u pieces
  · intro z bits m
    have read := step.read_shrinkFields N term v owners privOrder order S grid z bits
    apply step.encodes_shrinkMap N term v S grid (fun key => order key) m _ _ z bits pieces
    · exact fun _ => read _
    · exact read _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
