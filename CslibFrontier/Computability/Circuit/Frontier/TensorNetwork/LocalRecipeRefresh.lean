/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshSelector
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshOwner

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeOrdered
/-!
# A local recipe for one port refresh

The prepared term has one local map and a single previous owner.
Both use the same ordered refresh fields and hidden half-wire word.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K))

variable {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)

variable {m tc b : ℕ}
  (inc : Fin m ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2)
  (ties : Fin tc ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2)
  (dirs : D ≃ Fin b)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "pieces" => refreshFields L N ports hn nl slots v term order

/-- Resolve one port selector and return the entire hidden interval to the previous owner. -/
@[expose] def refreshRecipe (number : (T).table.PortParameter → ℕ) :
    LocalRecipe where
  hidden := hiddenWidth L N ports hn nl slots v
  fields := (pieces).map (fieldSrc pieces)
  maps := [refreshSelector L N ports hn nl slots v term order inc ties dirs number]
  oldOut := [fieldSrc pieces [.hid 0 (hiddenWidth L N ports hn nl slots v)]]

variable [CommSemiring K]
local notation "eval" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term

/-- The refresh recipe represents the prepared term for the given scalar bank. -/
noncomputable def refreshRepresents {k : ℕ} {scalar : Fin k → K}
    (bank : (eval).ScalarBank v scalar) (owner : {u // vertices n p r u = v} ≃ Fin 1) :
    Represents (refreshRecipe L N ports hn nl slots v term order inc ties dirs
        (fun x => (bank.number () x).val)) (eval) v bank
      (fun bits => levelRec (L.refresh ports hn nl slots) v bits)
      (fun u bits => levelRec L u.val bits)
      (order.trans (finCongr (by simp [refreshRecipe, refreshFields]))) owner :=
  let maps := fun _ : Unit => refreshSelector L N ports hn nl slots v term order inc ties dirs
    (fun x => (bank.number () x).val)
  Represents.ofOrderedPieces (eval) v bank pieces
    (order.trans (finCongr (by simp [refreshFields]))) maps (Equiv.ofUnique Unit (Fin 1))
    (fun _ => [.hid 0 (hiddenWidth L N ports hn nl slots v)]) owner
    (hiddenWord L N ports hn nl slots v)
    (fun z bits key => read_refreshFields L N ports hn nl slots v term order bits z key)
    (fun z bits u => read_oldOut L N ports hn nl slots v z u pieces _)
    (fun z bits _ =>
      encodes_refreshSelector L N ports hn nl slots v term order inc ties dirs bits z _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
