/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRecipeCount
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalRecipePolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time verification of a local recipe

`recipeVerdict_polyTime` compares unary label counts with binary claims.
The old predicate only needs to be computable on the hidden prefix and received word.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool} {R : γ → LocalRecipe} {cap : γ → ℕ}
  {claim : γ → List ℕ} {rec word : γ → List Bool}

/-- **The recipe verdict is polynomial-time.** Let the recipe (`eLocalRecipe`), the padded
width (unary), the claim words (binary), the received word and the guess be computed in
polynomial time, and let the old factors be polynomial-time on the hidden word of the guess.
Then the verdict is polynomial-time. -/
theorem recipeVerdict_polyTime {old : γ → Env → Bool}
    (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hclaim : ComputableInPolyTime claim encIn (encList encNat))
    (hrec : ComputableInPolyTime rec encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits)
    (hold : ComputableInPolyTime (fun x => old x ((word x).take (R x).hidden, rec x)) encIn
      encBool) :
    ComputableInPolyTime
      (fun x => recipeVerdict (R x) (old x) (cap x) (claim x) (rec x) (word x))
      encIn encBool := by
  unfold recipeVerdict
  have hcounts : ComputableInPolyTime (fun x => (List.range (claim x).length).all fun j =>
      ((R x).labels ((word x).take (R x).hidden, rec x)).count j == (claim x).getD j 0)
      encIn encBool :=
    allWithInput (by fun_prop)
      (beq (unary_to_binary.comp (countWithInput (by polytime) (snd encIn encUnary))) (by polytime))
  polytime

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
