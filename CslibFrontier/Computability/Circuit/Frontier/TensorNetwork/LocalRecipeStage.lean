/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces

/-!
# From field indices to a local recipe (definitions only)

`MapSpec.toSelectorMap` turns a `MapSpec` into a selector map. `StageData.recipe` converts
the full `StageData` into a local recipe. Both use the same convention.
Resolve each supply reference against the prepared fields and split each demand
field into consecutive output chunks. Missing fields give empty lists and short
demands give truncated chunks. The same fields resolve the preceding stage’s outputs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- One selector map, with its supply fields and its padded demand field given by indices. The
`i`-th output chunk is the `i`-th block of `chunk` bits of the demand field. -/
structure MapSpec where
  /-- The number of selected copies. -/
  copies : ℕ
  /-- The bits of one selector. -/
  headerBits : ℕ
  /-- The number of admitted selectors. -/
  selectors : ℕ
  /-- The incident field whose header is decoded. -/
  anchor : ℕ
  /-- The field index of each incident supply field, in incident order. -/
  supply : List ℕ
  /-- `widths[e][sel]`: the slice width of selector `sel` on incident field `e`. -/
  widths : List (List ℕ)
  /-- Width rows over selectors with their announced payload totals. -/
  checks : List (List ℕ × ℕ)
  /-- The field index of the padded demand field. -/
  demand : ℕ
  /-- The width of one output chunk. -/
  chunk : ℕ
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)

/-- The selector map of a map specification. -/
def MapSpec.toSelectorMap (fields : List (List Piece)) (d : MapSpec) : SelectorMap where
  copies := d.copies
  headerBits := d.headerBits
  selectors := d.selectors
  anchor := d.anchor
  supply := d.supply.map fun k => fieldSrc fields (fields.getD k [])
  widths := d.widths
  checks := d.checks
  demand := (List.range d.copies).map fun i =>
    ((fieldSrc fields (fields.getD d.demand [])).drop (i * d.chunk)).take d.chunk
  table := d.table

/-- The data of one stage at one position: the hidden width, the pieces of every prepared
field in address order, the selector maps, and the pieces of every old output. -/
structure StageData where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The pieces of each prepared field, in address order. -/
  fields : List (List Piece)
  /-- The selector maps. -/
  maps : List MapSpec
  /-- The pieces of the received bits of each owner of the preceding stage. -/
  oldOut : List (List Piece)

/-- The recipe of a stage: resolve every field reference. -/
def StageData.recipe (D : StageData) : LocalRecipe where
  hidden := D.hidden
  fields := D.fields.map (fieldSrc D.fields)
  maps := D.maps.map (MapSpec.toSelectorMap D.fields)
  oldOut := D.oldOut.map (fieldSrc D.fields)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
