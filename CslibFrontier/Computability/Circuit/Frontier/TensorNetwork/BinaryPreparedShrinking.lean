/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalArguments

/-!
# Prepare a selected shrinking summand from its fixed hidden assignment

The same independent old half-wires and absorbed supply fields supply the
original factors and maps. Assemble the native padded demand and the exact
selector and payload words at the actual addresses of the selected grid.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString (zmodEquivFin)
open Finset Geometry SixPartyLayout Compressor

variable {K : Type} [CommSemiring K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- The exact pair of hidden choices summed at this selected packed tensor. -/
abbrev PreparedHidden :=
  step.geometry.FiberArgs (step.inputNetwork N).width step.layout
    (step.outputNumbering.nodes.symm v) ×
  step.geometry.LocalPrivateFields step.layout term.width (step.outputNumbering.nodes.symm v)

/-- The actual supply tuple of a party map on the fixed hidden and shared words. -/
def preparedMapSupply (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    SourceFields (term.width m.motif) m.party :=
  step.geometry.localMapInput term.width term.kept_pos (cyclicTag (zmodEquivFin (tagBits (2 ^ j))))
    _ (step.packedArguments term v bits) h.2 m

section Absorbed

variable (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width a))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (e : Incident m.party)

/-- The actual private argument of an incident absorbed wire at this party. -/
abbrev absorbedArgument (absorbed : firstGroup e.val = step.layout) :
    Private step.layout (Prod.snd (Subtype.val (Sigma.fst m))) :=
  ⟨e.val, absorbed, (internal_at e absorbed).trans (Sigma.snd m).property⟩

/-- The full supply tuple reads the same hidden word, regardless of the incident end. -/
theorem preparedMapSupply_absorbed (absorbed : firstGroup e.val = step.layout) :
    step.preparedMapSupply N term v h bits m e =
      h.2 m.fst (step.absorbedArgument v m e absorbed) := by
  obtain ⟨⟨⟨motif, atSite⟩, owner⟩, ⟨p, here⟩⟩ := m
  change SixPartyLayout.site step.layout p = atSite at here
  subst atSite
  simp only [preparedMapSupply, localMapInput, readFields]
  rw [dite_eq_left absorbed]

end Absorbed

variable (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- Produce the source word at the actual immediate record of the selected packed position. -/
def prepareWord (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    step.Records v → Option PreparedWord
  | .inl slot => some ⟨_, bits (B.halfArc v slot)⟩
  | .inr (.inl (u, .inl slot)) => some ⟨_, (h.1 (step.fiberEquiv v u)).1 slot⟩
  | .inr (.inl (u, .inr slot)) => some ⟨_, (h.1 (step.fiberEquiv v u)).2 slot⟩
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => none
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    let x := step.demandWord v N term (ContractionReads.actual _ _) h.1 map
    let old := term.order.demandAt (step.inputNetwork N).width m
    some ⟨gridCopies old S.resolution S.power *
      targetWidth (fun e => S.power * (grid.direction m e).val) p, BitString.zeroExtend x⟩
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    let words : SourceFields (grid.choice m).width p :=
      cast (congrArg (fun w => SourceFields w p) (grid.width_eq m))
        (step.preparedMapSupply N term v h bits map)
    some ⟨_, words e⟩
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inr e))⟩, owner⟩) =>
    some ⟨_, h.2 ⟨(m, SixPartyLayout.site step.layout p), owner⟩
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩

/-- The prepared demand record carries precisely the selected native padded word. -/
theorem prepareWord_demand (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    step.prepareWord N term v S grid h bits (step.partyKey v m (.inr (.inl ()))) =
      some ⟨gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
        S.resolution S.power * targetWidth (fun e => S.power * (grid.direction m.motif e).val)
          m.party, BitString.zeroExtend
        (step.demandWord v N term (ContractionReads.actual _ _) h.1 m)⟩ := by
  obtain ⟨⟨⟨motif, site⟩, hs⟩, ⟨p, hp⟩⟩ := m
  change SixPartyLayout.site step.layout p = site at hp
  subst site
  rfl

/-- A prepared supply record carries the selected header and payload at its actual width. -/
theorem prepareWord_mapSupply (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (e : Incident m.party) :
    let words : SourceFields (grid.choice m.motif).width m.party :=
      cast (congrArg (fun w => SourceFields w m.party) (grid.width_eq m.motif))
        (step.preparedMapSupply N term v h bits m)
    step.prepareWord N term v S grid h bits (step.partyKey v m (.inr (.inr (.inl e)))) =
      some ⟨_, words e⟩ := by
  obtain ⟨⟨⟨motif, site⟩, hs⟩, ⟨p, hp⟩⟩ := m
  change SixPartyLayout.site step.layout p = site at hp
  subst site
  rfl

/-- The original factor for the actual numbered vertex in the selected fiber. -/
private def preparedOldFactor
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v)) (u : {u // step.place u = v}) : K :=
  let q := step.fiberEquiv v u
  N.tensor u.val (step.originalArguments N v q (a q))

/-- The installed party map evaluated on the fixed prepared choice. -/
def preparedMapFactor (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) : K :=
  step.addressedMap v N term (ContractionReads.actual _ _) h.1 m
    (step.preparedMapSupply N term v h bits m)

/-- The scalar table of the actual admitted party map. -/
def preparedMapParameters
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    LocalMapParameters K :=
  ⟨gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif) S.resolution S.power,
    S.PartyParameters (grid.direction m.motif), S.scalar (grid.direction m.motif)⟩

/-- Decode parameters using the same demand and supply words as the selected party map. -/
def preparedMapLabels (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    Option (Fin (step.preparedMapParameters N term v S grid m).copies →
      (step.preparedMapParameters N term v S grid m).Parameter) :=
  S.partyEntryLabels (term.order.demandAt (step.inputNetwork N).width m.motif)
    (grid.direction m.motif) (grid.choice m.motif).val m.party
    (step.demandWord v N term (ContractionReads.actual _ _) h.1 m)
    (cast (congrArg (fun w => SourceFields w m.party) (grid.width_eq m.motif))
      (step.preparedMapSupply N term v h bits m))

/-- The addressed map evaluates exactly the scalar list decoded from its own arguments. -/
private theorem preparedMapLabels_correct (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    step.preparedMapFactor N term v h bits m =
      (step.preparedMapParameters N term v S grid m).value
        (step.preparedMapLabels N term v S grid h bits m) := by
  unfold preparedMapFactor addressedMap
  change term.entry m.motif m.party _ (step.preparedMapSupply N term v h bits m) = _
  rw [grid.entry_eq]
  rfl

/-- The genuine packed tensor sums the products from these fixed choices. -/
private theorem tensor_eq_preparedChoices
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    letI := Fintype.ofFinite (step.PreparedHidden N term v)
    letI := Fintype.ofFinite {u // step.place u = v}
    letI := Fintype.ofFinite
      (step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (step.outputNumbering.network term.network).tensor v bits =
      ∑ h : step.PreparedHidden N term v,
        (∏ u : {u // step.place u = v}, step.preparedOldFactor N v h.1 u) *
          ∏ m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v),
            step.preparedMapFactor N term v h bits m := by
  classical
  let physical := step.outputNumbering.nodes.symm v
  let First := step.geometry.FiberArgs (step.inputNetwork N).width step.layout physical
  let Second := step.geometry.LocalPrivateFields step.layout term.width physical
  let w := (step.inputNetwork N).width
  let Fiber := {u // step.geometry.relocate step.layout u = physical}
  let prior (a : First) (q : Fiber) :=
    N.tensor ((step.fiberEquiv v).symm q).val (step.originalArguments N v q (a q))
  let := fiberEnumeration (G := step.geometry) (w := w) step.layout physical
  let : Fintype Second := Fintype.ofFinite _
  let : Fintype {u // step.place u = v} := Fintype.ofFinite _
  let : Fintype (step.geometry.LocalMap step.layout physical) := Fintype.ofFinite _
  let coeff (h : First × Second) := (∏ u, step.preparedOldFactor N v h.1 u) *
    ∏ m, step.preparedMapFactor N term v h bits m
  refine (step.termEvaluation_eq N term v bits).symm.trans ?_
  refine Eq.trans ?_ ((Fintype.sum_prod_type coeff).symm.trans
    (sum_congr (by ext a; simp only [mem_univ]) fun _ _ => rfl))
  refine sum_congr (by ext a; simp only [mem_univ]) fun a _ =>
    sum_congr (by ext y; simp only [mem_univ]) fun y _ => ?_
  refine congrArg₂ (· * ·) ?_ (prod_congr (by ext m; simp only [mem_univ]) fun _ _ => rfl)
  exact Fintype.prod_equiv (step.fiberEquiv v).symm (prior a)
    (step.preparedOldFactor N v a) fun q =>
      congrArg (fun u => N.tensor ((step.fiberEquiv v).symm q).val
        (step.originalArguments N v u (a u))) ((step.fiberEquiv v).apply_symm_apply q).symm

/-- Fixing the hidden choice prepares exactly the selected map and original-factor values. -/
noncomputable def preparedTerm :
    PreparedContraction N (step.outputNumbering.network term.network) step.place step.Records where
  Hidden := step.PreparedHidden N term
  hiddenFinite _ := inferInstance
  Map v := step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)
  mapFinite _ := inferInstance
  mapAddress v m := step.partyKey v m (.inl ())
  oldAssignment v h _ u :=
    let phys := step.fiberEquiv v u
    step.originalArguments N v phys (h.1 phys)
  mapValue v h bits m := step.preparedMapFactor N term v h bits m
  mapParameters v := step.preparedMapParameters N term v S grid
  selectParameters v := step.preparedMapLabels N term v S grid
  mapValue_eq v := by exact preparedMapLabels_correct step N term v S grid
  prepare v := step.prepareWord N term v S grid
  correct v := by exact step.tensor_eq_preparedChoices N term v

/-- Each old tensor in the ownership fiber keeps both kinds of original port records.
The selected entry reads the full word of the callback, including its dependent width. -/
noncomputable def originalPorts : OriginalPortRecords (step.preparedTerm N term S grid) where
  key := step.halfKey
  read_at v h _ u s := by
    let args := h.1 (step.fiberEquiv v u)
    cases s with
    | inl i => exact congrArg some (step.originalArguments_departure v N u args i).symm
    | inr i => exact congrArg some (step.originalArguments_arrival v N u args i).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
