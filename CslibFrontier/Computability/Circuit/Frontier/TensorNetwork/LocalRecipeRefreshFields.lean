/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshRecords
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Addressed fields of a refresh recipe

`refreshFields_getD` recovers a record at its numerical address.
`baseField_refreshFields_tie` identifies the source of a demand slice
and `read_refreshFields` recovers the word at any record address.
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

/-- List the pieces of the prepared fields in the chosen address order. -/
@[expose] def refreshFields : List (List Piece) :=
  List.ofFn fun i => recordPieces L N ports hn nl slots v term (order.symm i)

local notation "fields" => refreshFields L N ports hn nl slots v term order

/-- Looking up a record by address recovers its pieces. -/
theorem refreshFields_getD (key : Records (ports := ports) (pad := pad) v) :
    (fields).getD (order key).val [] = recordPieces L N ports hn nl slots v term key := by
  rw [refreshFields, List.getD_ofFn, Equiv.symm_apply_apply]

/-- Demand slices at a tie address read the direct sources of the corresponding tie end. -/
theorem baseField_refreshFields_tie (e : RefreshTie (Fin (2 ^ p)))
    (l : {a : Fin 2 // ![tieSrc e, tieDst e] a = (finProdFinEquiv.symm v.1).2}) :
    baseField fields (order (.tie e l)).val =
      (tiePiece L N ports hn nl slots v term e l).direct := by
  rw [baseField, refreshFields_getD, recordPieces]
  exact List.append_nil _

local notation "next" => L.refresh ports hn nl slots

variable [CommSemiring K]
  (bits : (a : Arc (n * 2 ^ p) d₀ r) →
    BitString (WidthNetwork.width (termNetwork L N hn nl slots term) a))
  (z : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)

local notation "env" =>
  (List.ofFn (hiddenWord L N ports hn nl slots v z), levelRec (next) v bits)

local notation "eval" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term

/-- The addressed field reads exactly the source word of the prepared contraction. -/
theorem read_refreshFields (key : Records (ports := ports) (pad := pad) v) :
    Src.readAll env (fieldSrc fields ((fields).getD (order key).val [])) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  rw [refreshFields_getD, read_recordPieces]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
