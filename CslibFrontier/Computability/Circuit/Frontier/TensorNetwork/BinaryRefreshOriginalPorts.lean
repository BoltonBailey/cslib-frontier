/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords

/-!
# The refresh handoff for oriented original child half-edges

The original callback reads separate outgoing and incoming fields. The equations
compare the packed words, including their widths.

## Main results

* `original_departure` reads the outgoing field of the original slot.
* `original_arrival` uses looplessness to distinguish the incoming field.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Geometry SixPartyLayout PortRefresh RotationMap

variable {K D : Type} {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}

local notation "P" => plan L N
local notation "Old" => Arc n (2 ^ p) (p + r)
local notation "Restored" => NumberedPosition (n * 2 ^ p) r
local notation "num" => input L
local notation "outNum" => output L ports hn nl slots

private theorem departure_value
    (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Fin (2 ^ p))
    (v : (Fin n × BitString r) × Fin (2 ^ p)) (h : (P).Half v)
    (hit : oldSite a = v) :
    letI := Classical.decEq (Fin n × BitString r)
    (⟨(P).width a.fst a.snd, (P).oldAssignment v h a⟩ : PreparedWord) =
      ⟨_, h.fst (Prod.snd a.fst)⟩ := by
  subst v
  obtain ⟨⟨x, k⟩, port⟩ := a
  simp only [BundlePlan.oldAssignment, dite_true]

private theorem arrival_value
    (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Fin (2 ^ p))
    (v : (Fin n × BitString r) × Fin (2 ^ p)) (h : (P).Half v)
    (hit : oldTarget (P).base (P).arrival a = v) (noLoop : v ≠ oldSite a) :
    letI := Classical.decEq (Fin n × BitString r)
    (⟨(P).width a.fst a.snd, (P).oldAssignment v h a⟩ : PreparedWord) =
      ⟨_, h.snd ((P).base a.fst).snd⟩ := by
  subst v
  obtain ⟨⟨x, k⟩, port⟩ := a
  let e := (x, k)
  simp only [BundlePlan.oldAssignment, dite_eq_right noLoop, dite_true]
  have old : ((P).base).symm (((P).base e).fst, ((P).base e).snd) = e :=
    ((P).base).symm_apply_apply e
  apply Sigma.ext
  · change (P).width e port = (P).width _ _
    rw [old, Equiv.symm_apply_apply]
  · exact (cast_heq _ _).trans (cast_heq _ _)

private theorem numbered_argument (v : Restored)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) (e : Old) :
    letI := Classical.decEq (Fin n × BitString r)
    (⟨N.width e, originalArguments L N hn nl slots v h e⟩ : PreparedWord) =
      ⟨((num).network N).width ((num).edges e),
        (P).oldAssignment ((outNum).nodes.symm v) h ((num).edges e)⟩ := by
  let _ : DecidableEq (Fin n × BitString r) := Classical.decEq _
  let transported (b) : BitString (N.width ((num).edges.symm b)) :=
    (P).oldAssignment ((outNum).nodes.symm v) h b
  exact PreparedWord.reindex_eq (num).edges N.width transported e

private theorem input_site (u : NumberedPosition n (p + r)) :
    (outNum).nodes.symm (vertices n p r u) = (num).nodes u := by
  rw [← nodes_trans L ports hn nl slots, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem routed_slot (a : Old) :
    ((P).base ((num).edges a).fst).snd = Prod.snd (L.route a).fst := by
  rcases a with ⟨⟨x, k⟩, lane⟩
  rfl

/-- The original outgoing child incidence reads the outgoing word of its restored port. -/
theorem original_departure (u : NumberedPosition n (p + r)) (k : Fin (2 ^ p))
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots)
      (vertices n p r u)) :
    let e := L.halfArc u (Sum.inl k)
    (⟨N.width e, originalArguments L N hn nl slots (vertices n p r u) h e⟩ :
        PreparedWord) = ⟨_, h.fst k⟩ := by
  intro e
  have hit : oldSite ((num).edges e) = (outNum).nodes.symm (vertices n p r u) :=
    ((num).source_eq e).trans (input_site u).symm
  exact (numbered_argument (vertices n p r u) h e).trans
    (departure_value ((num).edges e) _ h hit)

/-- The original incoming child incidence reads the independently chosen incoming word. -/
theorem original_arrival (u : NumberedPosition n (p + r)) (k : Fin (2 ^ p))
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots)
      (vertices n p r u)) :
    let e := L.halfArc u (Sum.inr k)
    (⟨N.width e, originalArguments L N hn nl slots (vertices n p r u) h e⟩ :
        PreparedWord) = ⟨_, h.snd k⟩ := by
  intro e
  let v := vertices n p r u
  let dart : Old := ((u.fst, k), u.snd)
  have arrives : L.route e = dart := L.route.apply_symm_apply dart
  have dest : site (L.route e) = u := L.site_route_halfArc_inr u k
  have target : oldTarget (P).base (P).arrival ((num).edges e) = (outNum).nodes.symm v :=
    ((num).target_eq e).trans ((congrArg (num).nodes dest).trans (input_site u).symm)
  have noLoop : (outNum).nodes.symm v ≠ oldSite ((num).edges e) := by
    intro eq
    have oldEq : u = site e := (num).nodes.injective
      ((input_site u).symm.trans (eq.trans ((num).source_eq e)))
    have wrong : (L.base e.fst).fst = Prod.fst e.fst :=
      (congrArg Prod.fst dest).trans (congrArg Prod.fst oldEq)
    exact L.loopless e.fst wrong
  have slot : ((P).base ((num).edges e).fst).snd = k :=
    (routed_slot e).trans (congrArg (fun e : Old => Prod.snd e.fst) arrives)
  have word := arrival_value ((num).edges e) _ h target noLoop
  rw [slot] at word
  exact (numbered_argument v h e).trans word

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
