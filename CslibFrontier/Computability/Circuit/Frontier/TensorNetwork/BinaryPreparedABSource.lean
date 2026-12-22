/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# Old half-wire records of a thick bundle

At the A endpoint read the old outgoing half-wire. At the B endpoint
read the incoming half-wire at the routed dart. In both cases the
prepared record has the original width and the bits in bundle order.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (outgoing : Bool)

local notation "d" => 2 ^ j
local notation "wires" => quarter d

variable (O : step.geometry.BundleOrder)

/-- Each thick component of the AB bundle has an actual canonical old-half record. -/
def abHalfKey (partyEq : m.party = abParty outgoing) (i : Fin wires) : step.Records v :=
  step.orientedHalfKey v (O.abDart m.motif outgoing i) (!outgoing)
    (by rw [O.abDart_owner, ← partyEq, m.roleSite_eq])

variable {K : Type} [CommSemiring K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (partyEq : m.party = abParty outgoing)

local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "eval" => step.preparedTerm N term S grid
local notation "size" => term.order.abWidths wide m.motif
local notation "oldWords" => term.order.abWords wide (extendArgs (Prod.fst h)) m.motif outgoing

/-- The ordered canonical old-half record has the exact bits and width of its thick word. -/
theorem sourceWord_abHalf (i : Fin wires) :
    (eval).sourceWord v h bits (step.abHalfKey v m outgoing term.order partyEq i) =
      ⟨size i, oldWords i⟩ := by
  have read := step.sourceWord_orientedHalf v (term.order.abDart m.motif outgoing i)
    N term S grid h bits (!outgoing)
      (by rw [term.order.abDart_owner, ← partyEq, m.roleSite_eq])
  refine read.trans ?_
  let a := term.order.abArc (term.order.motifOrder.symm m.motif).fst i
  cases outgoing
  · rw [ite_eq_left (show (!false) = true from rfl)]
    exact (PreparedWord.reindex_eq step.geometry.move wide (dstField (extendArgs h.1)) a).symm
  · rw [ite_eq_right (by decide : ¬ (!true) = true)]
    rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
