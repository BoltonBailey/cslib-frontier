/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeStagePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalRecipePolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Resolving a shrinking stage in polynomial time

`eStageData` frames the field pieces, map specifications and old outputs.
`StageData.recipe_polyTime` resolves all three lists against the same fields.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

-- As for eLocalRecipe, the fields projection collides with the generated tuple rule.
/-- The tuple of the fields of stage data. -/
abbrev StageData.tuple (D : StageData) :
    ℕ × List (List Piece) × List MapSpec × List (List Piece) :=
  (D.hidden, D.fields, D.maps, D.oldOut)

/-- Encoding of the tuple of the fields of stage data: the hidden width in unary, the field
pieces, the map specifications and the old output pieces, each part but the last framed. -/
abbrev eStageDataFields :
    (ℕ × List (List Piece) × List MapSpec × List (List Piece)) ↪ List Bool :=
  encProd encUnary (encProd eFieldPieces (encProd (encList eMapSpec) eFieldPieces))

/-- Encoding of stage data: the hidden width in unary, then its field pieces, map
specifications and old output pieces as framed lists. -/
def eStageData : StageData ↪ List Bool :=
  ⟨fun D => eStageDataFields D.tuple, fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (eStageDataFields.injective h); rfl⟩

variable {γ : Type} {encIn : γ ↪ List Bool}

namespace StageData

variable {D : γ → StageData}

private theorem tuple_polyTime : ComputableInPolyTime StageData.tuple eStageData eStageDataFields :=
  of_eq fun _ => rfl

private theorem hidden_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).hidden) encIn encUnary :=
  ((fst _ _).comp tuple_polyTime).comp hD

private theorem fields_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).fields) encIn eFieldPieces :=
  ((fst _ _).comp ((snd _ _).comp tuple_polyTime)).comp hD

private theorem maps_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).maps) encIn (encList eMapSpec) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hD

private theorem oldOut_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).oldOut) encIn eFieldPieces :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hD

end StageData

attribute [local fun_prop] StageData.hidden_polyTime StageData.fields_polyTime
  StageData.maps_polyTime StageData.oldOut_polyTime

/-- The recipe of computed stage data. -/
@[fun_prop]
theorem StageData.recipe_polyTime {D : γ → StageData}
    (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).recipe) encIn eLocalRecipe := by
  polytime [StageData.recipe]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
