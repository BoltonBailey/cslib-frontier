/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkMap
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Selector for a prepared shrinking map

`shrinkMap` uses the physical addresses of the demand and incident supply
records. `encodes_shrinkMap` identifies the decoded labels from the reads of
those records in a given environment.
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
  [CommSemiring K] (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (address : step.Records v → ℕ)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  {c : ℕ} (inc : Fin c ≃ Incident m.party)
  (number : S.PartyParameters (grid.direction m.motif) → ℕ)

/-- Address the incident words of the selected party in the prepared record table. -/
@[expose] def shrinkMap : MapSpec :=
  MapSpec.partyMap S (grid.direction m.motif) (grid.choice m.motif).val inc
    (fun i => address (step.partyKey v m (.inr (.inr (.inl (inc i))))))
    (address (step.partyKey v m (.inr (.inl ())))) number

local notation "eval" => step.preparedTerm N term S grid

/-- Only the incident supply words and the padded demand need to be read correctly. -/
theorem encodes_shrinkMap (z : step.PreparedHidden N term v)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width a))
    (fields : List (List Piece)) (env : Env) :
    let reads := fun key => Src.readAll env (fieldSrc fields (fields.getD (address key) [])) =
      List.ofFn ((eval).sourceWord v z bits key).2
    (∀ e, reads (step.partyKey v m (.inr (.inr (.inl e))))) →
    reads (step.partyKey v m (.inr (.inl ()))) →
    ((step.shrinkMap N term v S grid address m inc number).toSelectorMap fields).Encodes
      ((eval).selectParameters v z bits m) number env := by
  intro reads supply demand
  refine MapSpec.encodes_partyMap S (grid.direction m.motif) (grid.choice m.motif).val inc
    _ _ number fields env
    (term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m.motif)
    (step.demandWord v N term (ContractionReads.actual _ _) z.1 m)
    (cast (congrArg (fun w => SourceFields w m.party) (grid.width_eq m.motif))
      (step.preparedMapSupply N term v z bits m)) ?_ ?_
  · intro i
    refine (supply (inc i)).trans ?_
    change List.ofFn ((step.prepareWord N term v S grid z bits
      (step.partyKey v m (.inr (.inr (.inl (inc i)))))).getD ⟨0, Fin.elim0⟩).2 = _
    rw [step.prepareWord_mapSupply, Option.getD_some]
    rfl
  · refine demand.trans ?_
    change List.ofFn ((step.prepareWord N term v S grid z bits
      (step.partyKey v m (.inr (.inl ())))).getD ⟨0, Fin.elim0⟩).2 = _
    rw [step.prepareWord_demand, Option.getD_some]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
