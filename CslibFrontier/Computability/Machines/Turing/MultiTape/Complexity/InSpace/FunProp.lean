/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import Mathlib.Tactic.FunProp

/-!
# Composing computations within a fixed workspace budget

The `fun_prop` rules registered in this module preserve the budget `S` in
`Turing.MultiTapeTM.ComputableInSpaceWithOutput`, registering the fixed-budget arithmetic, list,
and option certificates from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib` on top of the
lightweight composition, pair, projection, conditional, and constant rules re-exported from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Basic`. Composition uses
a routine whose workspace is linear in its own encoded argument; the caller's certificate pays for
that argument. No rule infers a bound on the states of an iteration.

A constant fits every budget. The identity requires the input encoding length to fit the
requested budget; that side condition is explicit, including when the budget is not the input
length.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_id`: copying an encoded input when its
  length fits the workspace budget.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_natMin`: minimum of two binary naturals
  within a shared workspace budget.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

attribute [fun_prop] budget_natSucc budget_natPred budget_natIsZero budget_natEq
  budget_natAdd budget_natMul budget_natDiv budget_natSub budget_natMod budget_natLt budget_natPow
attribute [fun_prop] budget_cons budget_snoc budget_headD budget_tail budget_isEmpty budget_length
  budget_getD budget_set budget_optionSome budget_optionGetD budget_optionIsSome

/-- The minimum of two binary naturals, within the budget. -/
@[fun_prop]
theorem budget_natMin {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {a b : α → ℕ}
    (ha : ComputableInSpaceWithOutput a enc encNat S)
      (hb : ComputableInSpaceWithOutput b enc encNat S) :
    ComputableInSpaceWithOutput (fun x => min (a x) (b x)) enc encNat S :=
  (budget_ite (budget_natLt ha hb) ha hb).of_enc_eq fun x => by
    simp only [min_def_lt, decide_eq_true_eq]

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
