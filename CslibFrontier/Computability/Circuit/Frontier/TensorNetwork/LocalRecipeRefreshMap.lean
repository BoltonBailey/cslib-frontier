/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeSelectors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortKey
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Tabulating the selector map of a refresh port

`encodes_tabulatedPort` verifies the width rows, deduplicated payload
checks and scalar table of a port map. Only the physical supply and
per-copy demand reads depend on the placement of the source fields.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe.SelectorMap

open RotationMap PartyTensor PortRefresh SixPartyLayout

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D} {old : RefreshTie (Fin n) → ℕ}
  {announced : Fin n × D → ℕ} (T : G.PortTemplate old announced K) (v : Fin n)
  (demand : WireEnds tieSrc tieDst old v) (bits : (e : G.PortArcs v) → BitString (announced e.val))

variable (number : T.table.PortParameter → ℕ) {m t b : ℕ} (inc : Fin m ≃ G.PortArcs v)
  (ties : Fin t ≃ RefreshTable.TieEnd v) (dirs : D ≃ Fin b)
  (supply chunks : List (List Src))

/-- Tabulate the template with the resolved incident sources and per-copy chunks. -/
@[expose] def tabulatedPort : SelectorMap where
  copies := T.copies
  headerBits := T.headerWidth
  selectors := T.table.count
  anchor := inc.symm ⟨(v, T.anchor), Or.inl rfl⟩
  supply := supply
  widths := List.ofFn fun k => List.ofFn fun sel => T.table.width sel (inc k).val
  checks := ((List.finRange n).flatMap fun a => List.ofFn fun x : Fin b =>
    (List.ofFn fun sel => T.table.width sel (a, dirs.symm x), T.payload (a, dirs.symm x))).dedup
  demand := chunks
  table := List.ofFn fun sel => List.ofFn fun x =>
    number (T.table.decodePortKey inc ties sel x)

/-- The tabulated port map decodes the template when the supplied fields and the
zero-padded chunks of each copy read the prescribed bits. -/
theorem encodes_tabulatedPort (env : Env)
    (hsupply : supply.map (Src.readAll env) = List.ofFn fun k => List.ofFn (bits (inc k)))
    (hdemand : ∀ i : Fin T.copies, Src.readAll env (chunks.getD i []) =
      RefreshTable.demandBits (base := T.base) ties fun a j =>
        sliceFields (fun _ : Fin T.copies => T.base a) (BitString.zeroExtend (demand a j)) i) :
    (tabulatedPort T v number inc ties dirs supply chunks).Encodes
      (T.select v demand bits) number env := by
  refine encodes_portTemplateSelect T v demand bits _ env
    (RefreshTable.demandBits ties)
    number inc rfl rfl rfl hsupply rfl ?_ ?_ hdemand ?_
  · intro k sel
    simp only [tabulatedPort, List.getD_ofFn]
  · intro c
    simp only [tabulatedPort, List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_ofFn]
    constructor
    · rintro ⟨a, x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨a, x⟩, rfl⟩
      exact ⟨a, dirs x, by simp⟩
  · intro sel src o
    simp only [tabulatedPort, List.getD_ofFn]
    exact T.table.getD_portKey inc ties sel number 0 src o

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe.SelectorMap
