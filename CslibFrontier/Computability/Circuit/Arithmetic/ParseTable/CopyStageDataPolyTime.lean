/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CopyMapSpecPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalRecipePolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Resolving a refresh stage in polynomial time

A refresh stage lists the demand pieces separately for each copy.
Resolve each copy map, prepared field and preceding output against the
same table of pieces to obtain the encoded local recipe.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The data of one stage whose maps list the pieces of their output chunks. -/
structure CopyStageData where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The pieces of each prepared field, in address order. -/
  pieces : List (List Piece)
  /-- The selector maps. -/
  maps : List CopyMapSpec
  /-- The pieces of the received bits of each owner of the preceding stage. -/
  oldOut : List (List Piece)

/-- The recipe of a stage: resolve every field reference. -/
def CopyStageData.recipe (D : CopyStageData) : LocalRecipe where
  hidden := D.hidden
  fields := D.pieces.map (fieldSrc D.pieces)
  maps := D.maps.map (CopyMapSpec.toSelectorMap D.pieces)
  oldOut := D.oldOut.map (fieldSrc D.pieces)

/-- Frame the width, prepared pieces, copy maps and old outputs as one stage. -/
enc_structure eCopyStageData : CopyStageData where
  hidden : encUnary, pieces : eFieldPieces, maps : (encList eCopyMapSpec), oldOut : eFieldPieces

/-- Resolving a computed refresh stage is polynomial in the encoded input length. -/
@[fun_prop]
theorem CopyStageData.recipe_polyTime {γ : Type} {encIn : γ ↪ List Bool} {D : γ → CopyStageData}
    (hD : ComputableInPolyTime D encIn eCopyStageData) :
    ComputableInPolyTime (fun x => (D x).recipe) encIn eLocalRecipe := by
  polytime [CopyStageData.recipe]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
