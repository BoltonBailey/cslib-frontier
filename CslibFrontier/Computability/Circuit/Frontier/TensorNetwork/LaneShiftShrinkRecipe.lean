/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrink
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftShrinkFields
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftShrinkSelector
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkExteriorPlacement
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOwnerPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPrivatePieces

/-!
# Translating a complete local shrinking recipe

The numerical payload at a local map determines its private widths as well as
its scalar selector. The source party of a private wire supplies such a map.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {K : Type} [CommSemiring K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {S : ShrinkGrid K} (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (grid' : S.SelectedGridTerm (step.inputNetwork N') term')
  (t : BitString r) (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
  {count : ℕ} (order : step.Records v ≃ Fin count)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "rel" => relativeBundleOrder step.geometry

open Cslib.ForMathlib.Fin

private theorem demand_of_endpoint {X T L : Type} [AddGroup T] {d : ℕ}
    {G : Geometry X T L d} (O : G.BundleOrder) (first : Bool) (v : Position X T L)
    (e : Dart X T L d) (touch : G.place first e = v ∨ G.place first (G.move e) = v) :
    ∃ m : G.LocalMap first v, O.DemandDart m.motif e := by
  by_cases both : G.thick e = true ∧ G.thick (G.move e) = true
  · let a : G.Heavy := ⟨e, both⟩
    let b := G.heavyBundle a
    obtain ⟨i, hi⟩ := (O.heavy b).surjective ⟨a, rfl⟩
    have dart : O.abArc b i = e := congrArg (fun x => x.val.val) hi
    let k : Fin (3 * quarter d) := ⟨i.val, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, G.roleSite first (O.motifOrder (b, k))
        (SixPartyLayout.site first p) = v := by
      rw [← dart] at touch
      exact touch.elim (fun h => ⟨.a, (O.place_abArc_eq_roleSite first true b k i).symm.trans h⟩)
        (fun h => ⟨.b, (O.place_abArc_eq_roleSite first false b k i).symm.trans h⟩)
    refine ⟨⟨⟨(O.motifOrder (b, k), _), hp⟩, p, rfl⟩, .inl ⟨i, ?_⟩⟩
    change e = O.abArc (O.motifOrder.symm (O.motifOrder (b, k))).1 i
    rw [Equiv.symm_apply_apply, dart]
  · let m : G.Motif := ⟨e, by cases h : G.thick e <;> simp_all⟩
    have cover : G.place first (G.thinEnd m) = v ∨ G.place first (G.otherEnd m) = v := by
      unfold thinEnd otherEnd
      split <;> first | exact touch.symm | exact touch
    obtain ⟨p, hp⟩ : ∃ p, G.roleSite first m (SixPartyLayout.site first p) = v :=
      cover.elim (fun h => ⟨.c, (G.place_thinEnd first m).symm.trans h⟩) fun h => ⟨.d, h⟩
    refine ⟨⟨⟨(m, _), hp⟩, p, rfl⟩, .inr ?_⟩
    exact (congrArg Subtype.val (O.motifOrder.apply_symm_apply m)).symm

private theorem received_of_local_widths
    (width : ∀ m : step.geometry.LocalMap step.layout here,
      term'.width (step.geometry.shiftMotif t m.motif) = term.width m.motif) :
    levelRecWidth B (shiftNum t v) (step.outputNumbering.network term'.network).width =
      levelRecWidth B v (step.outputNumbering.network term.network).width := by
  apply levelRecWidth_shiftNum
  intro s
  let num := step.outputNumbering (out := out)
  let a := num.edges.symm (B.halfArc v s)
  have incident : step.geometry.paddedEnd (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))
        step.layout true a = here ∨
      step.geometry.paddedEnd (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))
        step.layout false a = here := by
    cases s with
    | inl i =>
      left
      apply num.nodes.eq_symm_apply.mpr
      unfold a
      rw [← num.source_eq, Equiv.apply_symm_apply, Level.site_halfArc_inl]
    | inr i =>
      right
      apply num.nodes.eq_symm_apply.mpr
      unfold a
      rw [← num.target_eq, Equiv.apply_symm_apply, Function.comp_apply,
        Level.site_route_halfArc_inr]
  change step.geometry.paddedWidth term'.width (num.edges.symm (shiftNum t (B.halfArc v s))) =
    step.geometry.paddedWidth term.width a
  rw [show num.edges.symm (shiftNum t (B.halfArc v s)) = step.geometry.shiftSlot t a from
    num.edges.injective (by unfold a num; rw [Equiv.apply_symm_apply, outputEdges_shiftSlot,
      Equiv.apply_symm_apply])]
  clear_value a
  rcases a with ⟨e, mo, i⟩ | ⟨p, i⟩
  · obtain ⟨p, hp⟩ : ∃ p, step.geometry.roleSite step.layout mo
        (SixPartyLayout.site step.layout p) = here :=
      incident.elim (fun h => ⟨supplySrc e, h⟩) (fun h => ⟨supplyTgt e, h⟩)
    let m : step.geometry.LocalMap step.layout here := ⟨⟨(mo, _), hp⟩, p, rfl⟩
    change balancedBlockSize (term'.width (step.geometry.shiftMotif t m.motif) e) _ i =
      balancedBlockSize (term.width m.motif e) _ i
    rw [width m]
  · rfl

/-- Transporting the four orders preserves the field sources, selectors and owner outputs.
Only local input and payload reads need to agree. -/
theorem shrinkRecipe_shift {mc : ℕ}
    (maps : step.geometry.LocalMap step.layout here ≃ Fin mc)
    {c : Party → ℕ} (inc : ∀ p, Fin (c p) ≃ Incident p) (number : K → ℕ)
    (ho : term.order = rel) (ho' : term'.order = rel)
    (demand : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      (rel).DemandDart m.motif e →
        (step.inputNetwork N').width (shiftDart t e) = (step.inputNetwork N).width e)
    (payload : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      ((grid'.choice (step.localMapShift t v m).motif).val e).val =
        ((grid.choice m.motif).val e).val) :
    step.shrinkRecipe N' term' (shiftNum t v) ((step.fiberShift t v).symm.trans owners)
        ((step.privShift t v).symm.trans privOrder) ((step.recordsShift t v).symm.trans order)
        S grid' ((step.localMapShift t v).symm.trans maps) inc
        (fun m => number ∘ S.scalar (grid'.direction m.motif)) =
      step.shrinkRecipe N term v owners privOrder order S grid maps inc
        (fun m => number ∘ S.scalar (grid.direction m.motif)) := by
  have slot (u : {u // step.geometry.relocate step.layout u = here}) :
      step.geometry.slotWidth (step.inputNetwork N').width (shiftOld t u.val) =
        step.geometry.slotWidth (step.inputNetwork N).width u.val := by
    funext s
    cases s with
    | inl i =>
      obtain ⟨m, hm⟩ := demand_of_endpoint rel step.layout here (incidentDart u.val i)
        (.inl u.property)
      change (step.inputNetwork N').width (incidentDart (shiftOld t u.val) i) = _
      rw [incidentDart_laneShift]
      exact demand m _ hm
    | inr i =>
      obtain ⟨m, hm⟩ := demand_of_endpoint rel step.layout here
        (step.geometry.move.symm (incidentDart u.val i))
        (.inr (by rw [Equiv.apply_symm_apply]; exact u.property))
      change (step.inputNetwork N').width
        (step.geometry.move.symm (incidentDart (shiftOld t u.val) i)) = _
      rw [incidentDart_laneShift, move_symm_laneShift _ step.commute]
      exact demand m _ hm
  have dem (m : step.geometry.LocalMap step.layout here) :
      term'.order.demandAt (step.inputNetwork N').width (step.localMapShift t v m).motif =
        term.order.demandAt (step.inputNetwork N).width m.motif := by
    rw [ho', ho, localMapShift_motif, demandAt_laneShift _ step.commute t m.motif (demand m)]
  have width (m : step.geometry.LocalMap step.layout here) :
      term'.width (step.geometry.shiftMotif t m.motif) = term.width m.motif := by
    rw [← localMapShift_motif]
    exact ShrinkGrid.SelectedGridTerm.width_eq_of_demand S grid grid' (dem m) (payload m)
  have received := step.received_of_local_widths t v width
  have widths (a : step.geometry.LocalSite step.layout here) (e : Private step.layout a.val.2) :
      term'.width (step.geometry.shiftMotif t a.val.1) e.val = term.width a.val.1 e.val := by
    exact congrFun (width ⟨a, supplySrc e.val, e.property.2⟩) e.val
  unfold shrinkRecipe
  rw [step.fiberWidth_shift t v owners slot, step.privateWidth_shift t v privOrder widths,
    step.shrinkFields_shift grid grid' t v order owners privOrder ho ho' received
      slot widths demand]
  dsimp only
  congr 1
  · apply congrArg List.ofFn
    funext i
    let m := maps.symm i
    exact congrArg (MapSpec.toSelectorMap
      (step.shrinkFields N term v owners privOrder order S grid))
      (step.shrinkMap_shift N term v S grid (fun key => order key) m (inc m.party)
        t N' term' grid' number (dem m) (payload m))
  · apply congrArg List.ofFn
    funext i
    exact congrArg (fieldSrc _) (congrArg List.ofFn (funext fun k =>
      step.halfPiece_shift t v owners slot (owners.symm i) (Equiv.symm finSumFinEquiv k)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
