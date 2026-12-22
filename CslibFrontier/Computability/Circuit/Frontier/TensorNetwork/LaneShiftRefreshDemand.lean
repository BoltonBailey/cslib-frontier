/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftReceivedWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshRecords

/-!
# Refresh fields and demand chunks under lane translation

`refreshFields_demand_shift` uses only the old widths at the chosen
region, its internal widths and the base widths at the listed tie ends.
It compares the pieces of every copy before the selector reads them.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r) (t : BitString r)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v

local notation "here'" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) (shiftNum t v)

variable {term : (plan L N).PortTerm (G := ports) (K := K)}
  {term' : (plan L N').PortTerm (G := ports) (K := K)}

/-- The translated region has the same prepared fields and per-copy demand pieces. -/
theorem refreshFields_demand_shift {count tc : ℕ}
    (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
    (ties : Fin tc → RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (internal : term'.width (shiftNum t (here).1) = term.width (here).1)
    (tie : ∀ q, (term'.template (here').1).base (ties q).1 =
      (term.template (here).1).base (ties q).1) :
    refreshFields L N' ports hn nl slots (shiftNum t v) term' order =
        refreshFields L N ports hn nl slots v term order ∧
      ∀ i, demandPieces L N' ports hn nl slots (shiftNum t v) term' order ties i =
        demandPieces L N ports hn nl slots v term order ties i := by
  have hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1 :=
    blockWidth_shift_of_region L t (here).1 region
  refine ⟨refreshFields_shift L ports hn nl slots v t hw
    (levelRecWidth_shift_of_region L ports hn nl slots v t term.width term'.width region internal)
    order, ?_⟩
  intro i
  unfold demandPieces
  refine congrArg List.flatten (congrArg List.ofFn (funext fun q => ?_))
  rw [congrFun hw (ties q).1, tie q]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
