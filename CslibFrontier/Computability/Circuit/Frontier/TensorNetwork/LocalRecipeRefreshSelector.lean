/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshMap
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Reading the selector of a refresh stage

`refreshSelector` resolves the supply addresses and the pieces of each
output copy. `encodes_refreshSelector` verifies the resulting selector
against the grouped port map of the prepared contraction.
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

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "args" => incidentArguments L N hn nl slots term v
local notation "fields" => refreshFields L N ports hn nl slots v term order

/-- Resolve the incident records and padded per-copy chunks of a refresh port. -/
@[expose] def refreshSelector (number : (T).table.PortParameter → ℕ) : SelectorMap :=
  SelectorMap.tabulatedPort (T) (here).2 number inc ties dirs
    (List.ofFn fun i => fieldSrc fields ((fields).getD (order (.arc (inc i))) []))
    (List.ofFn fun i : Fin (T).copies =>
      fieldSrc fields (demandPieces L N ports hn nl slots v term order ties i))

local notation "next" => L.refresh ports hn nl slots

variable [CommSemiring K]
  (bits : (a : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) a))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

local notation "env" =>
  (List.ofFn (hiddenWord L N ports hn nl slots v z), levelRec (next) v bits)

/-- The resolved map gives exactly the admission decision and ordered labels of the port. -/
theorem encodes_refreshSelector (number : (T).table.PortParameter → ℕ) :
    (refreshSelector L N ports hn nl slots v term order inc ties dirs number).Encodes
      ((preparedTerm (hn := hn) (nl := nl) (slots := slots) term).selectParameters v z bits ())
      number env := by
  unfold refreshSelector
  refine SelectorMap.encodes_tabulatedPort (T) (here).2
    ((P).localEnds (here) z (args bits).out (args bits).inc) (args bits).internal
    number inc ties dirs _ _ _ ?_ ?_
  · simp only [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    exact read_refreshFields L N ports hn nl slots v term order bits z (.arc (inc i))
  · intro i
    simp only [List.getD_ofFn]
    exact read_demandPieces L N ports hn nl slots v term order ties bits z i

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
