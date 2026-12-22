/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkSelector
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality

/-!
# Shrinking selectors under lane translation

Transport the field addresses and keep the incident order and scalar numbering.
Only the local demand and the numerical payload need to agree.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout ShrinkGrid

private theorem partyMap_eq {K : Type} (S : ShrinkGrid K) {u u' : ℕ}
    {z z' : Demand → Fin (S.resolution + 1)}
    {x : PayloadVector u (S.shape z).bound} {x' : PayloadVector u' (S.shape z').bound}
    (copies : u' = u) (dir : z' = z) (pay : ∀ e, (x' e).val = (x e).val)
    {p : Party} {c : ℕ} (inc : Fin c ≃ Incident p) (supply : Fin c → ℕ)
    (demand : ℕ) (number : K → ℕ) :
    MapSpec.partyMap S z' x' inc supply demand (number ∘ S.scalar z') =
      MapSpec.partyMap S z x inc supply demand (number ∘ S.scalar z) := by
  subst u' z'
  rw [show x' = x from funext fun e => Fin.ext (pay e)]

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

/-- Translating a map preserves its whole selector specification, including the check and
label tables, whenever demand and payload agree at the two motifs. -/
theorem shrinkMap_shift (t : BitString r) (N' : A.Network K)
    (term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (grid' : S.SelectedGridTerm (step.inputNetwork N') term') (number : K → ℕ)
    (hd : term'.order.demandAt (step.inputNetwork N').width (step.localMapShift t v m).motif =
      term.order.demandAt (step.inputNetwork N).width m.motif)
    (hp : ∀ e, ((grid'.choice (step.localMapShift t v m).motif).val e).val =
      ((grid.choice m.motif).val e).val) :
    step.shrinkMap N' term' (shiftNum t v) S grid' (address ∘ (step.recordsShift t v).symm)
        (step.localMapShift t v m) inc
        (number ∘ S.scalar (grid'.direction (step.localMapShift t v m).motif)) =
      step.shrinkMap N term v S grid address m inc
        (number ∘ S.scalar (grid.direction m.motif)) := by
  have key (a : PartyRecord step.layout m.party) :
      (step.recordsShift t v).symm
        (step.partyKey (shiftNum t v) (step.localMapShift t v m) a) = step.partyKey v m a :=
    (step.recordsShift t v).symm_apply_eq.mpr (step.partyKey_shiftNum t v m a)
  unfold shrinkMap
  refine Eq.trans ?_ (partyMap_eq S (congrArg (fun old => gridCopies old S.resolution S.power) hd)
    (grid.direction_eq_of_demand S grid' hd) hp inc
    (fun i => address (step.partyKey v m (.inr (.inr (.inl (inc i))))))
    (address (step.partyKey v m (.inr (.inl ())))) number)
  congr 1
  · exact funext fun i => congrArg address (key _)
  · exact congrArg address (key _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
