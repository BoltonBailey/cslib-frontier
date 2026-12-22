/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSelectorPolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Admission and labels for local recipes in polynomial time

`eLocalRecipe` encodes the maps in their evaluation order. Admission tests every map
and the output concatenates the label lists in that same order.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

-- With a projection named `fields`, `enc_structure` assigns the same declaration
-- name to the tuple rule and the projection rule. Use the same framing explicitly.
/-- The tuple of the fields of a local recipe. -/
abbrev LocalRecipe.tuple (R : LocalRecipe) :
    ℕ × List (List Src) × List SelectorMap × List (List Src) :=
  (R.hidden, R.fields, R.maps, R.oldOut)

/-- Encoding of a list of source lists (such as recipe fields or old outputs). -/
abbrev eSrcLists : List (List Src) ↪ List Bool :=
  encList (encList eSrc)

/-- Encoding of the tuple of the fields of a local recipe. -/
abbrev eLocalRecipeFields :
    (ℕ × List (List Src) × List SelectorMap × List (List Src)) ↪ List Bool :=
  encProd encUnary (encProd (encList (encList eSrc)) (encProd (encList eSelectorMap)
    (encList (encList eSrc))))

/-- Encoding of a local recipe: the hidden width in unary, then its fields, its maps and its
old outputs as framed lists. -/
def eLocalRecipe : LocalRecipe ↪ List Bool :=
  ⟨fun R => eLocalRecipeFields R.tuple, fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (eLocalRecipeFields.injective h); rfl⟩

/-- A recipe is encoded as the tuple of its fields. -/
theorem eLocalRecipe_apply (R : LocalRecipe) : eLocalRecipe R = eLocalRecipeFields R.tuple :=
  rfl

namespace LocalRecipe

variable {γ : Type} {encIn : γ ↪ List Bool} {R : γ → LocalRecipe} {env : γ → Env}

/-- Reading the tuple of the fields of a recipe. -/
private theorem tuple_polyTime :
    ComputableInPolyTime LocalRecipe.tuple eLocalRecipe eLocalRecipeFields :=
  of_eq fun _ => rfl

/-- Reading the hidden width of a computed recipe. -/
@[fun_prop]
theorem hidden_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).hidden) encIn encUnary :=
  ((fst _ _).comp tuple_polyTime).comp hR

/-- Reading the fields of a computed recipe. -/
@[fun_prop]
theorem fields_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).fields) encIn eSrcLists :=
  ((fst _ _).comp ((snd _ _).comp tuple_polyTime)).comp hR

/-- Reading the maps of a computed recipe. -/
@[fun_prop]
theorem maps_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).maps) encIn (encList eSelectorMap) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hR

/-- Reading the old outputs of a computed recipe. -/
@[fun_prop]
theorem oldOut_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).oldOut) encIn eSrcLists :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hR

/-- Building a recipe from computed parts. -/
@[fun_prop]
theorem mk_polyTime {hidden : γ → ℕ} {fields oldOut : γ → List (List Src)}
    {maps : γ → List SelectorMap}
    (hhidden : ComputableInPolyTime hidden encIn encUnary)
    (hfields : ComputableInPolyTime fields encIn eSrcLists)
    (hmaps : ComputableInPolyTime maps encIn (encList eSelectorMap))
    (holdOut : ComputableInPolyTime oldOut encIn eSrcLists) :
    ComputableInPolyTime (fun x => LocalRecipe.mk (hidden x) (fields x) (maps x) (oldOut x))
      encIn eLocalRecipe :=
  (of_eq (encIn := eLocalRecipeFields) (encOut := eLocalRecipe)
    (f := fun ⟨h, f, m, o⟩ => LocalRecipe.mk h f m o) fun _ => rfl).comp
    (hhidden.prod (hfields.prod (hmaps.prod holdOut)))

/-- The admission check of a computed recipe. -/
@[fun_prop]
theorem admit_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (R x).admit (env x)) encIn encBool := by
  polytime [admit]

/-- The labels of a computed recipe, in unary. -/
@[fun_prop]
theorem labels_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (R x).labels (env x)) encIn (encList encUnary) := by
  polytime [labels]

end LocalRecipe

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
