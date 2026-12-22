/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefresh

/-!
# Translating addressed refresh fields

`refreshFields_shift` transports the complete list in any fixed address order.
The block widths in the local region and the widths of the received word
determine all offsets, including those of the incoming bundle.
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

local notation "next" => Level.refresh L ports hn nl slots
local notation "outNum" => output L ports hn nl slots
local notation "wide" => fun a => BundlePlan.slotWidth (plan L N)
  (BundlePlan.PortTerm.width term) (Equiv.symm (Numbering.edges (outNum)) a)
local notation "wide'" => fun a => BundlePlan.slotWidth (plan L N')
  (BundlePlan.PortTerm.width term') (Equiv.symm (Numbering.edges (outNum)) a)

private theorem tiePiece_shift
    (hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1)
    (received : levelRecWidth (next) (shiftNum t v) (wide') = levelRecWidth (next) v (wide))
    (e : RefreshTie (Fin (2 ^ p)))
    (l : {a : Fin 2 // ![tieSrc e, tieDst e] a = (finProdFinEquiv.symm v.1).2}) :
    tiePiece L N' ports hn nl slots (shiftNum t v) term' e l =
      tiePiece L N ports hn nl slots v term e l := by
  have outgoing : (plan L N').width (here') = (plan L N).width (here) :=
    funext fun j => congrFun hw (0, j, (here).2)
  have perm : (plan L N').arrival ((plan L N').base.symm (here')) =
      (plan L N).arrival ((plan L N).base.symm (here)) :=
    (congrArg (arrival L) (base_symm_shiftNum L t (here))).trans
      (arrival_shiftNum L t ((base L).symm (here)))
  have incoming : (plan L N').width ((plan L N').base.symm (here')) =
      (plan L N).width ((plan L N).base.symm (here)) := by
    funext j
    have width := congrFun hw (1, (plan L N).arrival ((plan L N).base.symm (here)) j, (here).2)
    simp only [BundlePlan.blockWidth, one_ne_zero, ↓reduceIte] at width
    erw [perm, Equiv.symm_apply_apply] at width
    exact width
  obtain ⟨s, j, k⟩ := e
  unfold tiePiece
  simp only [halfPiece_shift L ports hn nl slots v t hw, received, outgoing,
    perm, incoming]

/-- Translation preserves every field in address order, including the empty local map. -/
theorem refreshFields_shift {count : ℕ}
    (hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1)
    (received : levelRecWidth (next) (shiftNum t v) (wide') = levelRecWidth (next) v (wide))
    (order : Records (ports := ports) (pad := pad) v ≃ Fin count) :
    refreshFields L N' ports hn nl slots (shiftNum t v) term' order =
      refreshFields L N ports hn nl slots v term order := by
  suffices same : ∀ key : Records (ports := ports) (pad := pad) v,
      recordPieces L N' ports hn nl slots (shiftNum t v) term' key =
        recordPieces L N ports hn nl slots v term key from
    congrArg List.ofFn (funext fun i => same (order.symm i))
  intro key
  cases key <;>
    simp only [recordPieces, recvPiece, received, halfPiece_shift L ports hn nl slots v t hw,
      tiePiece_shift L ports hn nl slots v t hw received]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
