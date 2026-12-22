/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipePiecePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSelectorPolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStage
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time resolution of selector map specifications

`eMapSpec` encodes the data of a selector map before field resolution.
`MapSpec.toSelectorMap_polyTime` resolves the supply indices and splits the demand
field into output chunks using the computed list of field pieces.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a map specification: every number in unary, every list framed. -/
enc_structure eMapSpec : MapSpec where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList encUnary), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : encUnary, chunk : encUnary,
  table : (encList (encList encUnary))

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The selector map of a computed map specification. -/
@[fun_prop]
theorem MapSpec.toSelectorMap_polyTime {fields : γ → List (List Piece)} {d : γ → MapSpec}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hd : ComputableInPolyTime d encIn eMapSpec) :
    ComputableInPolyTime (fun x => (d x).toSelectorMap (fields x)) encIn eSelectorMap := by
  polytime [MapSpec.toSelectorMap]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
