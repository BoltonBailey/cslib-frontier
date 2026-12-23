/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCompose
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCopyStage
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRekey
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStage

/-!
# Decoding local recipes from postfix programs

A local decoder builds a local recipe from a postfix program of recipe operations
(`Recipe.PostfixOp`), which `Recipe.evalOps` runs on a stack of recipes:

* a leaf pushes the recipe of a shrinking stage, the recipe of a refresh stage, or an identity
  recipe;
* `rekey` reorders the fields of the top recipe;
* `append lower route` composes the top recipe with the `lower` recipes below it.

A program thus spells out a tree of compositions and rekeyings over stage leaves, in postfix
order. `ParseTable/LocalDecodePolyTime` shows that `Recipe.evalOps` is polynomial-time.

## Main definitions

* `Recipe.PostfixOp`, `Recipe.PostfixOp.step`, `Recipe.evalOps`: postfix recipe programs and
  their evaluation on a stack.
* `Recipe.PostfixOp.Yields`: an operation that pushes a given recipe on every stack.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- One operation of a postfix recipe program. -/
inductive PostfixOp
  /-- Push the recipe of a shrinking stage. -/
  | shrink (D : StageData)
  /-- Push the recipe of a refresh stage. -/
  | refresh (D : CopyStageData)
  /-- Push the identity recipe with `fields` addresses and received width `width`. -/
  | identity (fields width : ℕ)
  /-- Rekey the top recipe. -/
  | rekey (route : List (Option ℕ))
  /-- Compose the top recipe with the `lower` recipes below it (the deepest is lower recipe
  `0`). -/
  | append (lower : ℕ) (route : LocalRecipe.Route)

/-- One step of a postfix recipe program on a stack (top first). `rekey` and `append` read the
empty recipe for a missing top, and `append` takes the recipes that are there when fewer than
`lower` lie below the top. -/
def PostfixOp.step (stack : List LocalRecipe) : PostfixOp → List LocalRecipe
  | .shrink D => D.recipe :: stack
  | .refresh D => D.recipe :: stack
  | .identity fields width => LocalRecipe.identity fields width :: stack
  | .rekey route => (stack.headD .empty).rekey route :: stack.tail
  | .append lower route =>
    (stack.headD .empty).compose (stack.tail.take lower).reverse route :: stack.tail.drop lower

/-- Run a postfix recipe program: the recipe on top of the final stack. -/
def evalOps (ops : List PostfixOp) : LocalRecipe :=
  (ops.foldl PostfixOp.step []).headD .empty

/-- An operation yields a recipe: it pushes the recipe on every stack. -/
def PostfixOp.Yields (o : PostfixOp) (R : LocalRecipe) : Prop :=
  ∀ stack, o.step stack = R :: stack

/-- Leaves are pushed in order, so `append 1` composes the second leaf (on top) with the
first. -/
private example (route : LocalRecipe.Route) :
    evalOps [.identity 1 2, .identity 1 3, .append 1 route] =
      (LocalRecipe.identity 1 3).compose [LocalRecipe.identity 1 2] route :=
  rfl

/-- A refresh leaf yields the recipe of its stage. -/
private example (D : CopyStageData) : (PostfixOp.refresh D).Yields D.recipe :=
  fun _ => rfl

/-- A one-leaf program evaluates to the recipe of its leaf. -/
private example (D : StageData) : evalOps [.shrink D] = D.recipe := rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
