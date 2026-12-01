/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/StateTransition.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.StateTransition

/-!
# Step-exact transport for `StateTransition`

When a map `tr : σ₁ → σ₂` commutes with step functions `f₁ : σ₁ → Option σ₁` and
`f₂ : σ₂ → Option σ₂`, i.e., `(f₁ a).map tr = f₂ (tr a)` for every `a`, `tr` is a
`StateTransition.Respects` refinement (`StateTransition.respects_of_map_step`) and commutes with
running to completion (`StateTransition.eval_of_map_step`).

## Main results

* `StateTransition.respects_of_map_step`: a map commuting with step functions is a refinement.
* `StateTransition.eval_of_map_step`: a map commuting with step functions commutes with
  `StateTransition.eval`.
-/

public section

namespace StateTransition

universe u

/-- A map `tr` commuting with step functions (`(f₁ a).map tr = f₂ (tr a)`) is a step-exact
refinement (`StateTransition.Respects`). -/
theorem respects_of_map_step {σ₁ σ₂ : Type*} {f₁ : σ₁ → Option σ₁} {f₂ : σ₂ → Option σ₂}
    {tr : σ₁ → σ₂} (h : ∀ a, (f₁ a).map tr = f₂ (tr a)) :
    Respects f₁ f₂ fun a b => tr a = b := by
  refine fun_respects.2 fun a => ?_
  have ha := h a
  rcases hs : f₁ a with _ | b <;> rw [hs] at ha
  exacts [ha.symm, Relation.TransGen.single ha.symm]

/-- A map `tr` commuting with step functions (`(f₁ a).map tr = f₂ (tr a)`) commutes with
running to completion (`StateTransition.eval`). -/
theorem eval_of_map_step {σ₁ σ₂ : Type u} {f₁ : σ₁ → Option σ₁} {f₂ : σ₂ → Option σ₂}
    {tr : σ₁ → σ₂} (h : ∀ a, (f₁ a).map tr = f₂ (tr a)) (a : σ₁) :
    eval f₂ (tr a) = tr <$> eval f₁ a :=
  tr_eval' f₁ f₂ tr (respects_of_map_step h) a

end StateTransition
