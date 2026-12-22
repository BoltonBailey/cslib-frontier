/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefresh
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRegionWidths

/-!
# Received widths at a translated refresh port

`levelRecWidth_shift_of_region` compares the complete received word using
only the bundle widths of the chosen region and the internal widths there.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : NumberedPosition (n * 2 ^ p) r)

local notation "outNum" => output L ports hn nl slots
local notation "next" => L.refresh ports hn nl slots
local notation "here" => Equiv.symm (Numbering.nodes (outNum)) v

private theorem halfArc_incident (s : Fin d₀ ⊕ Fin d₀) :
    let a := (outNum).edges.symm ((next).halfArc v s)
    a.1 = here ∨ (PortRefresh.route (base L) ports (finRotate _) pad a).1 = here := by
  intro a
  rcases s with i | i
  · left
    apply (outNum).nodes.eq_symm_apply.mpr
    have eq := (outNum).source_eq a
    rw [Equiv.apply_symm_apply, Level.site_halfArc_inl] at eq
    exact eq.symm
  · right
    apply (outNum).nodes.eq_symm_apply.mpr
    have eq := (outNum).target_eq a
    simp only [Function.comp_apply, a, Equiv.apply_symm_apply, Level.site_route_halfArc_inr] at eq
    exact eq.symm

/-- Local agreement of incoming and outgoing bundles and internal arc widths
suffices for all offsets and lengths in the received word. -/
theorem levelRecWidth_shift_of_region (t : BitString r)
    (w w' : Fin n × BitString r → Fin (2 ^ p) × D → ℕ)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (internal : w' (shiftNum t (here).1) = w (here).1) :
    levelRecWidth (next) (shiftNum t v)
        (fun a => (plan L N').slotWidth w' ((outNum).edges.symm a)) =
      levelRecWidth (next) v (fun a => (plan L N).slotWidth w ((outNum).edges.symm a)) := by
  let moved := { plan L N' with width := fun a => (plan L N').width (shiftNum t a.1, a.2) }
  have agree : moved.RegionWidthsAgree (plan L N) (here).1 := by
    intro k j
    have pair := region k j
    rw [base_symm_shiftNum L t ((here).1, k)] at pair
    exact pair
  apply levelRecWidth_shiftNum
  intro s
  let a := (outNum).edges.symm ((next).halfArc v s)
  have slot := BundlePlan.slotWidth_eq_of_incident (G := ports) (y := here)
    (w := fun x => w' (shiftNum t x)) (w' := w) agree internal a
    (halfArc_incident L ports hn nl slots v s)
  refine Eq.trans ?_ slot
  change (plan L N').slotWidth w' ((shiftNum t a.1.1, a.1.2), a.2) = moved.slotWidth _ a
  rcases a with ⟨⟨x, i⟩, _ | _ | _⟩ <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
