/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: local-only (functionality notation tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.Functionality.MethodSyntax
import Mathlib.Tactic.FinCases

/-!
# Tests for ideal functionality method notation

The commitment example generates handlers for existing ports and proves equality with `fcomVal`.
The `Generated` tests also derive the message types. The `Roles` tests check ordinary Lean
expansions and role resolution.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCFunctionalityMethods

open Cslib Cslib.Crypto.Protocols.UC
open scoped Cslib.Crypto.Protocols.UC.MethodSyntax

namespace Commitment

private def receiver (committer : Fin 2) : Fin 2 :=
  if committer = 0 then 1 else 0

functionality Box (committer : Fin 2) (Value : Type) where
  parties indexed by 2
  state ValComState Value
  party (ValComInput Value) → Option (ValComOutput Value)
  backdoor CommitmentBackdoor → (Option (ValComOutput Value))
  initial := fun _ _ => pure .idle
  | commit (value : Value) from (committer) : Unit := do
    if let .idle := ← get then set (ValComState.committed value false)
  | openCommitment as .openCom from (committer) : Unit :=
    modify ValComState.applyOpen
  | poll as .query from (receiver committer) : Option (ValComOutput Value) := do
    return (← get).receiverView
  | query from adversary : Option (ValComOutput Value) := do
    return (← get).backdoorView
  | deliverCommit from adversary : Option (ValComOutput Value) := do
    modify ValComState.applyDeliverCommit
    return none
  | deliverOpen from adversary : Option (ValComOutput Value) := do
    if let some opened := (← get).applyDeliverOpen then set opened
    return none

open Box (ideal)

/-- The full ideal functionality agrees with `fcomVal` for every initial configuration and
state, including unauthorized party inputs and premature backdoor deliveries. -/
private theorem ideal_eq_fcomVal (committer : Fin 2) (Value : Type) :
    ideal committer Value = fcomVal committer Value := by
  unfold ideal fcomVal
  congr 1
  · funext caller request state
    fin_cases committer <;> fin_cases caller <;> cases request <;> cases state <;> rfl
  · funext request state
    cases request with
    | query | deliverCommit => rfl
    | deliverOpen =>
      change (Box.deliverOpen committer Value).run state =
        pure (state.stepBackdoor .deliverOpen)
      cases h : state.applyDeliverOpen <;>
        simp [Box.deliverOpen, ValComState.stepBackdoor, h]

-- A corrupted receiver can reach its own party port but cannot commit as the sender.
private example (value : Nat) :
    ideal 0 Nat = fcomVal 0 Nat ∧
      (let corrupt : Finset (Fin 2) := {1}
       let F := (ideal 0 Nat).toProtocol 0 corrupt
       ((corruptRouter corrupt F).handle (.inr (.inl (1, .commit value)))).run .idle =
         pure (.inl none, .idle)) :=
  ⟨ideal_eq_fcomVal 0 Nat, rfl⟩

end Commitment

namespace Generated

functionality Mailbox (M : Type) where
  parties [Sender, Receiver]
  state Option M
  generate ports
  initial := fun _ _ => pure none
  | send (callerIndex : M) (replace : Bool) from Sender : Unit := do
    if replace || (← get).isNone then set (some callerIndex)
  | poll from Receiver : Option M := get
  | ready from party caller : Bool := do
    return caller = Receiver && (← get).isSome
  | occupied from adversary : Bool := do return (← get).isSome
  | reset from adversary : Unit := set (none : Option M)

-- Even a payload called callerIndex cannot supply the caller. A pending poll gives no output.
private example {M : Type} (x : M) :
    let F := Mailbox.ideal M
    (do
      let _ ← F.onInput Mailbox.Receiver (.send x true)
      let before ← F.onInput Mailbox.Receiver .poll
      let _ ← F.onInput Mailbox.Sender (.send x false)
      let after ← F.onInput Mailbox.Receiver .poll
      let ready ← F.onInput Mailbox.Receiver .ready
      let occupied ← F.onBackdoor .occupied
      let ack ← F.onBackdoor .reset
      pure (before, after, ready, occupied, ack)).run none =
    pure ((none, some (.poll x), some (.ready true), .occupied true, .reset), none) := rfl

functionality Sink where
  parties [Writer]
  state Nat
  generate ports
  initial := fun _ _ => pure 0
  | write (x : Nat) from Writer : Unit := set x

private example (x : Nat) :
    (Sink.ideal.onInput Sink.Writer (.write x)).run (0 : Nat) = pure (none, x) := rfl

/-- error: dispatch requires an initializer without extra arguments -/
#guard_msgs in
functionality MissingInit where
  parties [Reader]
  state Nat
  generate ports
  | read from Reader : Nat := get

/-- error: expected one named payload per binder, e.g. (x : Bool) -/
#guard_msgs in
functionality Grouped where
  parties [Writer]
  state Nat
  generate ports
  initial := fun _ _ => pure 0
  | write (x y : Nat) from Writer : Unit := set (x + y)

end Generated

namespace Roles

functionality Example where
  parties [Alice, Bob, Carol]
  state Nat
  /-- Store a payload and echo it to the caller. -/
  | echo (Bob : Fin 3) from Bob : Fin 3 := do
    set Bob.val
    pure Bob
  | callerIndex from party caller : Fin 3 := pure caller
  | status from adversary : Nat := get

-- The payload named Bob supplies the result and state update. The named role fixes authorization.
private example (initial : Nat) :
    (Example.echo 2).invoke Example.Alice some = pure none ∧
      ((Example.echo 2).invoke Example.Bob some).run initial = pure (some 2, 2) :=
  ⟨PartyAction.invoke_of_ne _ _ _ (by decide), rfl⟩

-- The same operations can be written as plain Lean definitions.
private example :
    Example.echo = (fun payload => { owner := 1, run := do set payload.val; pure payload }) ∧
      Example.callerIndex = (fun caller : Fin 3 => pure caller) ∧
      Example.status = (get : ControlAction Nat Nat) :=
  ⟨rfl, rfl, rfl⟩

section

variable (n : Nat) (Value : Type) (owner : Fin n) (seed : Value)

functionality Indexed where
  parties indexed by n
  state Value
  initial (n : Nat) (Value : Type) (_ : Fin n × Option Value) := fun _ _ => pure seed
  | echo (n : Nat) (Value : Type) (owner : Fin n × Value) from (owner) : Fin n × Value := pure owner
  | count (n : Nat) from party caller : Nat := pure (n + caller.val)

end

-- The owner, party count and state type resolve before the method and initializer arguments.
private example :
    (Indexed.echo 3 Nat 1 2 Bool (0, true)).owner = (1 : Fin 3) ∧
    (Indexed.echo 3 Nat 1 2 Bool (0, true)).run.run 0 = pure ((0, true), 0) ∧
    (Indexed.count 3 Nat 2 (1 : Fin 3)).run 0 = pure (3, 0) ∧
    Indexed.init 3 Nat 17 2 Bool (0, none) 0 {} = pure 17 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- error: caller is not a declared party -/
#guard_msgs in
functionality UnknownCaller where
  parties [Alice, Bob]
  state Nat
  | readState (Carol : Fin 2) from Carol : Nat := pure Carol.val

/-- error: duplicate party -/
#guard_msgs in
functionality RepeatedRole where
  parties [Alice, Alice]
  state Nat
  | readState from Alice : Nat := get

/-- error: adversary is reserved for the control port -/
#guard_msgs in
functionality ReservedRole where
  parties [Alice, adversary]
  state Nat
  | readState from Alice : Nat := get

-- The count can depend on configuration even without an initializer or a party method.
functionality Counter (n : ℕ) where
  parties indexed by n
  state Nat
  | remaining from adversary : Nat := do return n - (← get)

private example : (Counter.remaining 3).run 1 = pure (2, 1) := rfl

/-- error: Type mismatch
  true
has type
  Bool
but is expected to have type
  ℕ -/
#guard_msgs in
functionality BadCount where
  parties indexed by true
  state Nat
  | status from adversary : Nat := get

end Roles

end CslibFrontierTests.Crypto.UCFunctionalityMethods
