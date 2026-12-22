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

/-- The tabulated port map decodes the template when the supplied fields and the
zero-padded chunks of each copy read the prescribed bits. -/
theorem encodes_tabulatedPort (d : SelectorMap) (env : Env)
    (number : T.table.PortParameter → ℕ) {m t b : ℕ} (inc : Fin m ≃ G.PortArcs v)
    (ties : Fin t ≃ RefreshTable.TieEnd v) (dirs : D ≃ Fin b)
    (hcopies : d.copies = T.copies) (hheader : d.headerBits = T.headerWidth)
    (hselectors : d.selectors = T.table.count)
    (hsupply : d.supplyBits env = List.ofFn fun k => List.ofFn (bits (inc k)))
    (hanchor : d.anchor = inc.symm ⟨(v, T.anchor), Or.inl rfl⟩)
    (hwidths : d.widths = List.ofFn fun k => List.ofFn fun sel => T.table.width sel (inc k).val)
    (hchecks : d.checks = ((List.finRange n).flatMap fun a => List.ofFn fun x : Fin b =>
      (List.ofFn fun sel => T.table.width sel (a, dirs.symm x), T.payload (a, dirs.symm x))).dedup)
    (hdemand : ∀ i : Fin T.copies, Src.readAll env (d.demand.getD i []) =
      (List.ofFn fun q => List.ofFn
        (sliceFields (fun _ : Fin T.copies => T.base (ties q).1)
          (BitString.zeroExtend (demand (ties q).1 (ties q).2)) i)).flatten)
    (htable : d.table = List.ofFn fun sel => List.ofFn fun x =>
      number (T.table.decodePortKey inc ties sel x)) :
    d.Encodes (T.select v demand bits) number env := by
  refine encodes_portTemplateSelect T v demand bits d env
    (fun o => (List.ofFn fun q => List.ofFn (o (ties q).1 (ties q).2)).flatten)
    number inc hcopies hheader hselectors hsupply hanchor ?_ ?_ hdemand ?_
  · intro k sel
    rw [hwidths, List.getD_ofFn, List.getD_ofFn]
  · intro c
    simp only [hchecks, List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_ofFn]
    constructor
    · rintro ⟨a, x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨a, x⟩, rfl⟩
      exact ⟨a, dirs x, by simp⟩
  · intro sel src o
    rw [htable, List.getD_ofFn]
    exact T.table.getD_portKey inc ties sel number 0 src o

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe.SelectorMap
