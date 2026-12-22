/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Refresh arguments as numbered incident half-wires

Identify the outgoing bundle, incoming bundle and each incident expander arc
in the half-wire order of the refreshed level. The prepared word identities keep
the width together with the bits when transporting along the dart numbering.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

/-- Every dart is the outgoing half-wire of its source at its own slot. -/
private theorem level_halfArc_inl_of_site {n d r : ℕ} (L : Level n d r) {a : Arc n d r}
    {u : NumberedPosition n r} (h : site a = u) : L.halfArc u (.inl a.slot) = a := by
  subst h
  rfl

/-- Every dart is the incoming half-wire of its target at its arrival slot. -/
private theorem level_halfArc_inr_of_route {n d r : ℕ} (L : Level n d r) {a : Arc n d r}
    {u : NumberedPosition n r} (h : site (L.route a) = u) :
    L.halfArc u (.inr (Arc.slot (L.route a))) = a := by
  subst h
  exact L.route.symm_apply_apply a

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "outNum" => output L ports hn nl slots
local notation "next" => L.refresh ports hn nl slots

/-- The numbered slot of an incident arc. At the source use the departing slot.
At the target use the return slot of the rotated dart. -/
def arcSide {j : Fin (2 ^ p)} (e : ports.PortArcs j) : Fin d₀ ⊕ Fin d₀ :=
  if e.val.1 = j then .inl (slots (.inr (.inl e.val.2)))
  else .inr (slots (.inr (.inl (ports.rot e.val).2)))

private theorem arrival_slot (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Slot D pad) :
    Arc.slot ((next).route ((outNum).edges a)) =
      slots ((PortRefresh.route (base L) ports (finRotate _) pad a).2) := by
  obtain ⟨⟨⟨x, g⟩, j⟩, s⟩ := a
  change Arc.slot ((next).route
    (((finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl _)) (((x, j), s), g))) = _
  rw [L.refresh_route]
  rcases s with _ | i | t <;> rfl

/-- The outgoing external bundle is an oriented half-wire of the position. -/
private theorem halfArc_outSide :
    (next).halfArc v (.inl (slots (.inl ()))) = (outNum).edges (here, .inl ()) :=
  level_halfArc_inl_of_site (next) (a := (outNum).edges (here, .inl ())) (u := v)
    (((outNum).source_eq _).trans ((outNum).nodes.apply_symm_apply v))

/-- The incoming external bundle is an oriented half-wire of the position. -/
private theorem halfArc_incSide :
    (next).halfArc v (.inr (slots (.inl ()))) =
      (outNum).edges ((base L).symm (here), .inl ()) := by
  have slot := arrival_slot L ports hn nl slots ((base L).symm (here), .inl ())
  change _ = slots (.inl ()) at slot
  rw [← slot]
  refine level_halfArc_inr_of_route (next) ?_
  refine ((outNum).target_eq _).trans ?_
  change (outNum).nodes ((base L) ((base L).symm (here))) = v
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An incident expander arc is an oriented half-wire of the position. -/
private theorem halfArc_arcSide (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) :
    (next).halfArc v (arcSide ports slots e) =
      (outNum).edges (BundlePlan.internalArc (pad := pad) (here).1 e.val) := by
  unfold arcSide
  by_cases he : e.val.1 = (finProdFinEquiv.symm v.1).2
  · rw [ite_eq_left he]
    exact level_halfArc_inl_of_site (next) (u := v)
      (a := (outNum).edges (BundlePlan.internalArc (pad := pad) (here).1 e.val))
      (((outNum).source_eq _).trans
      (by change (outNum).nodes ((here).1, e.val.1) = v
          rw [he]
          exact (outNum).nodes.apply_symm_apply v))
  · rw [ite_eq_right he]
    have slot := arrival_slot L ports hn nl slots (BundlePlan.internalArc (here).1 e.val)
    change _ = slots (.inr (.inl (ports.rot e.val).2)) at slot
    rw [← slot]
    exact level_halfArc_inr_of_route (next) (((outNum).target_eq _).trans
      (by change (outNum).nodes ((here).1, (ports.rot e.val).1) = v
          rw [e.property.resolve_left he]
          exact (outNum).nodes.apply_symm_apply v))

variable [CommSemiring K] (term : (plan L N).PortTerm (G := ports) (K := K))

local notation "args" => incidentArguments L N hn nl slots term v

variable (bits : (e : Arc (n * 2 ^ p) d₀ r) →
  BitString (WidthNetwork.width (termNetwork L N hn nl slots term) e))

/-- A physical slot read through the numbering is the word of its numbered dart. -/
private theorem word_physical (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Slot D pad) :
    (⟨_, ((Equiv.piCongrLeft' (fun a => BitString ((P).slotWidth term.width a))
      (outNum).edges).symm bits) a⟩ : PreparedWord) =
      ⟨_, bits ((outNum).edges a)⟩ :=
  PreparedWord.reindex_eq (outNum).edges (fun a => (P).slotWidth term.width a) bits a

/-- The outgoing bundle is the word at the departing external slot. -/
theorem word_out :
    (⟨_, (args bits).out⟩ : PreparedWord) =
      ⟨_, bits ((next).halfArc v (.inl (slots (.inl ()))))⟩ :=
  (word_physical L N ports hn nl slots term bits _).trans
    (congrArg (fun a => (⟨_, bits a⟩ : PreparedWord))
      (halfArc_outSide L ports hn nl slots v).symm)

/-- The incoming bundle is the word at the arriving external slot. -/
theorem word_inc :
    (⟨_, (args bits).inc⟩ : PreparedWord) =
      ⟨_, bits ((next).halfArc v (.inr (slots (.inl ()))))⟩ :=
  (word_physical L N ports hn nl slots term bits _).trans
    (congrArg (fun a => (⟨_, bits a⟩ : PreparedWord))
      (halfArc_incSide L ports hn nl slots v).symm)

/-- Either end of an internal arc reads the same numbered dart. -/
theorem word_internal (e : ports.PortArcs (finProdFinEquiv.symm v.1).2) :
    (⟨_, (args bits).internal e⟩ : PreparedWord) =
      ⟨_, bits ((next).halfArc v (arcSide ports slots e))⟩ :=
  (word_physical L N ports hn nl slots term bits _).trans
    (congrArg (fun a => (⟨_, bits a⟩ : PreparedWord))
      (halfArc_arcSide L ports hn nl slots v e).symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
