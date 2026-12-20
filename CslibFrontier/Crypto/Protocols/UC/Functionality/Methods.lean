/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic

/-!
# Typed methods for ideal functionalities

An ideal functionality can describe its individual stateful operations before wiring them into
its party and backdoor ports. Use the caller supplied to `IdealFunctionality.onInput` to invoke
a party method. Wire control methods into `IdealFunctionality.onBackdoor`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PartyAction`: an action owned by a particular party.
* `Cslib.Crypto.Protocols.UC.PartyAction.invoke`: run an action for its owner and map its reply
  to the party port's optional output.
* `Cslib.Crypto.Protocols.UC.RoutedAction`: an action accepting the router's party index.
* `Cslib.Crypto.Protocols.UC.ControlAction`: a stateful action for the backdoor port.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- An action for a single party of an `n`-party ideal functionality. -/
structure PartyAction (n : ℕ) (S R : Type) where
  /-- The party authorized to run the action. -/
  owner : Fin n
  /-- The stateful computation to run after checking the caller. -/
  run : StateT S ProbComp R

/-- A party-port action whose computation receives the router's caller index. -/
abbrev RoutedAction (n : ℕ) (S R : Type) := Fin n → StateT S ProbComp R

/-- An action to wire into the functionality's backdoor port. -/
abbrev ControlAction (S R : Type) := StateT S ProbComp R

variable {n : ℕ} {S R Out : Type}

/-- Run the action only on a request from its owner. A wrong-party request returns `none`
and leaves the state unchanged. The caller index comes from the party port. -/
@[expose] def PartyAction.invoke (action : PartyAction n S R) (caller : Fin n)
    (reply : R → Option Out) : StateT S ProbComp (Option Out) :=
  if caller = action.owner then reply <$> action.run else pure none

/-- An invocation by a different party leaves the state unchanged and returns no output. -/
@[simp] theorem PartyAction.invoke_of_ne (action : PartyAction n S R) (caller : Fin n)
    (reply : R → Option Out) (h : caller ≠ action.owner) :
    action.invoke caller reply = pure none :=
  ite_eq_right h

/-- The owner runs the action and returns the mapped reply. -/
@[simp] theorem PartyAction.invoke_owner (action : PartyAction n S R)
    (reply : R → Option Out) :
    action.invoke action.owner reply = reply <$> action.run :=
  ite_eq_left rfl

end Cslib.Crypto.Protocols.UC
