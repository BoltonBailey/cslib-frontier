/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipePiecePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSelectorPolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Selector maps with separately specified demand pieces

`CopyMapSpec` gives a list of pieces for each demand chunk. Unlike a shrinking map
with a single demand index and chunk width, a refresh map can draw each copy from
different fields. `CopyMapSpec.toSelectorMap_polyTime` resolves those references.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- One selector map whose supply fields are given by field indices and whose output chunks are
given by pieces, one list for each copy. -/
structure CopyMapSpec where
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
  /-- The pieces of the output chunk of each copy. -/
  demand : List (List Piece)
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)

/-- The selector map of a map specification with output chunks given by pieces. -/
def CopyMapSpec.toSelectorMap (fields : List (List Piece)) (d : CopyMapSpec) : SelectorMap where
  copies := d.copies
  headerBits := d.headerBits
  selectors := d.selectors
  anchor := d.anchor
  supply := d.supply.map fun k => fieldSrc fields (fields.getD k [])
  widths := d.widths
  checks := d.checks
  demand := d.demand.map (fieldSrc fields)
  table := d.table

/-- Encoding of a map specification with output chunks given by pieces: every number in unary,
every list framed. -/
enc_structure eCopyMapSpec : CopyMapSpec where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList encUnary), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : eFieldPieces,
  table : (encList (encList encUnary))

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The selector map of a computed map specification with output chunks given by pieces. -/
@[fun_prop]
theorem CopyMapSpec.toSelectorMap_polyTime {fields : γ → List (List Piece)}
    {d : γ → CopyMapSpec}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hd : ComputableInPolyTime d encIn eCopyMapSpec) :
    ComputableInPolyTime (fun x => (d x).toSelectorMap (fields x)) encIn eSelectorMap := by
  polytime [CopyMapSpec.toSelectorMap]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
