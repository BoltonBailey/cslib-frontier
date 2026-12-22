/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalRecipePolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRekey
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time field routing for local recipes

`identity_polyTime` handles a fresh stage with no hidden data.
`rekey_polyTime` remaps the prepared fields of an existing recipe by optional indices.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe.LocalRecipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool} {R : γ → LocalRecipe}

/-- A rekeyed computed recipe. -/
@[fun_prop]
theorem rekey_polyTime {route : γ → List (Option ℕ)}
    (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (hroute : ComputableInPolyTime route encIn (encList (encOption encUnary))) :
    ComputableInPolyTime (fun x => (R x).rekey (route x)) encIn eLocalRecipe := by
  polytime [rekey]

/-- The identity recipe of computed sizes. -/
@[fun_prop]
theorem identity_polyTime {fields width : γ → ℕ}
    (hf : ComputableInPolyTime fields encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => identity (fields x) (width x)) encIn eLocalRecipe := by
  polytime [identity]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe.LocalRecipe
