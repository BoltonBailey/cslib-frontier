/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortKey
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PaddedSliceLists

/-!
# Demand chunks of a refresh recipe

`read_demandPieces` recovers one copy of every incident tie end in the order
used by the port key. A slice extending beyond its input is padded with zeros.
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

variable {tc : ℕ} (ties : Fin tc → RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2)

local notation "P" => plan L N
local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "args" => incidentArguments L N hn nl slots term v
local notation "fields" => refreshFields L N ports hn nl slots v term order

/-- The output chunk of copy `i` gives the `i`-th slice of every padded tie end, in tie order. -/
@[expose] def demandPieces (i : ℕ) : List Piece :=
  (List.ofFn fun q : Fin tc =>
    [.slice [(order (.tie (ties q).1 (ties q).2)).val] (i * (T).base (ties q).1)
        ((T).base (ties q).1),
      .zero ((T).base (ties q).1 - ((P).blockWidth (here).1 (ties q).1 -
        i * (T).base (ties q).1))]).flatten

local notation "next" => L.refresh ports hn nl slots

variable [CommSemiring K]
  (bits : (a : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) a))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

local notation "env" =>
  (List.ofFn (hiddenWord L N ports hn nl slots v z), levelRec (next) v bits)

/-- Each copy reads its own slice of the padded tie words, in tie order. -/
theorem read_demandPieces (i : Fin (T).copies) :
    Src.readAll env (fieldSrc fields (demandPieces L N ports hn nl slots v term order ties i)) =
      RefreshTable.demandBits (base := (T).base) ties fun a j =>
        sliceFields (fun _ : Fin (T).copies => (T).base a)
          (BitString.zeroExtend
            ((P).localEnds (here) z (args bits).out (args bits).inc a j)) i := by
  rw [readAll_fieldSrc, demandPieces, List.flatMap_def, List.map_flatten,
    List.flatten_flatten, List.map_ofFn, List.map_ofFn, RefreshTable.demandBits]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun q => ?_))
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [Piece.readAll_slice, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    baseField_refreshFields_tie, readAll_tiePiece,
    show ∀ w, (Piece.zero w).resolve fields = (Piece.zero w).direct from fun _ => rfl,
    Piece.readAll_zero]
  exact (ofFn_sliceFields_zeroExtend _ i).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
