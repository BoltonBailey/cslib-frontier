/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: local-only (functionality notation tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.Functionality.MethodSyntax
import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import Mathlib.Tactic.FinCases

/-!
# Tests for ideal functionality method notation

The `Commitment`, `ObliviousTransfer`, and `CoinTossing` examples generate handlers for the
native UC ports. Their full equality proofs compare the method-based definitions to `fcomVal`,
`fot`, and `fcoin`. The `Generated` tests also derive the message types. The `Roles` tests
check ordinary Lean expansions and role resolution.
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

/-! ## One-out-of-two oblivious transfer -/

namespace ObliviousTransfer

functionality Box (M : Type) where
  parties [Sender, Receiver]
  state OTState M
  party (OTInput M) → Option (OTOutput M)
  backdoor OTBackdoor → OTBackdoorReply
  initial := fun _ _ => pure {}
  | send (messages : OTMessages M) from Sender : Unit := do
    let s ← get
    if s.senderMsgs.isNone then set { s with senderMsgs := some messages }
  | choose (choice : Bool) from Receiver : Unit := do
    let s ← get
    if s.receiverChoice.isNone then set { s with receiverChoice := some choice }
  | poll as .query from Receiver : Option (OTOutput M) := do
    return (← get).receiverOutput
  | query from adversary : OTBackdoorReply := do
    return .status (← get).status
  | deliver from adversary : OTBackdoorReply := do
    let s ← get
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      set { s with delivered := true }
    return .ack
  | abort from adversary : OTBackdoorReply := do
    let s ← get
    if !s.delivered then set { s with aborted := true }
    return .ack

open Box (ideal)

/-- The typed methods agree with the native specification on every request and state. -/
private theorem ideal_eq_fot (M : Type) : ideal M = fot M := by
  unfold ideal fot
  congr 1
  · funext caller request state
    fin_cases caller <;> cases request <;> try rfl
    · rcases state with ⟨messages, _, _, _⟩
      cases messages <;> rfl
    · rcases state with ⟨_, choice, _, _⟩
      cases choice <;> rfl
  · funext request state
    rcases state with ⟨messages, choice, delivered, aborted⟩
    cases request with
    | query => rfl
    | deliver => cases messages <;> cases choice <;> cases aborted <;> rfl
    | abort => cases delivered <;> rfl

-- A choice can arrive first. Only the first inputs from the right parties count,
-- and the receiver sees its selected message after release.
private example {M : Type} (messages replacement : OTMessages M) :
    ideal M = fot M ∧
      (let F := ideal M
       (do
         let _ ← F.onInput Box.Receiver (.send replacement)
         let _ ← F.onInput Box.Receiver (.choose true)
         let _ ← F.onBackdoor .deliver
         let _ ← F.onInput Box.Sender (.send messages)
         let _ ← F.onInput Box.Sender (.send replacement)
         let _ ← F.onInput Box.Receiver (.choose false)
         let waiting ← F.onInput Box.Receiver .query
         let status ← F.onBackdoor .query
         let _ ← F.onBackdoor .deliver
         let _ ← F.onBackdoor .abort
         let released ← F.onInput Box.Receiver .query
         pure (waiting, status, released) :
           StateT (OTState M) ProbComp
             (Option (OTOutput M) × OTBackdoorReply × Option (OTOutput M))).run {} =
       pure ((none, .status ⟨true, true, false, false⟩, some (.delivered messages.m₁)),
         { senderMsgs := some messages, receiverChoice := some true, delivered := true })) :=
  ⟨ideal_eq_fot M, rfl⟩

-- An abort before release remains observable even after both inputs arrive.
private example {M : Type} (messages : OTMessages M) :
    let F := ideal M
    (do
      let _ ← F.onBackdoor .abort
      let _ ← F.onInput Box.Sender (.send messages)
      let _ ← F.onInput Box.Receiver (.choose false)
      let _ ← F.onBackdoor .deliver
      F.onInput Box.Receiver .query :
        StateT (OTState M) ProbComp (Option (OTOutput M))).run {} =
    pure (some .aborted,
      { senderMsgs := some messages, receiverChoice := some false, aborted := true }) := rfl

end ObliviousTransfer

/-! ## Single-bit coin tossing -/

namespace CoinTossing

functionality Box where
  parties [Committer, Receiver]
  state CoinTossState
  party CoinTossInput → Option CoinTossOutput
  backdoor CoinTossBackdoor → (Option CoinTossStatus)
  initial := fun _ corrupt =>
    pure { corrupt0 := decide (Committer ∈ corrupt), corrupt1 := decide (Receiver ∈ corrupt) }
  | join as .toss from party caller : Unit := do
    let s ← get
    let (alreadyJoined, otherJoined, afterJoining) :=
      if caller = Committer then (s.started0, s.started1, { s with started0 := true })
      else (s.started1, s.started0, { s with started1 := true })
    unless alreadyJoined do
      if otherJoined && s.coin.isNone then
        let bit ← unifBool
        set { afterJoining with coin := some bit }
      else set afterJoining
  | poll as .query from party caller : Option CoinTossOutput := do
    let s ← get
    let (joined, aborted, delivered) :=
      if caller = Committer then (s.started0, s.aborted0, s.deliv0)
      else (s.started1, s.aborted1, s.deliv1)
    return if !joined then none else if aborted then some .abort
      else if delivered then s.coin.map .coin else none
  | query from adversary : Option CoinTossStatus := do
    let s ← get
    return some {
      started0 := s.started0
      started1 := s.started1
      coin := if s.corrupt0 || s.deliv0 then s.coin else none }
  | releaseCommitter as .deliver0 from adversary : Option CoinTossStatus := do
    let s ← get
    if s.started0 && s.started1 && !s.aborted0 then set { s with deliv0 := true }
    return none
  | releaseReceiver as .deliver1 from adversary : Option CoinTossStatus := do
    let s ← get
    if !s.aborted1 && ((s.corrupt0 && s.started0) || (!s.corrupt0 && s.deliv0)) then
      set { s with deliv1 := true }
    return none
  | abortCommitter as .abort0 from adversary : Option CoinTossStatus := do
    let s ← get
    if s.corrupt1 && !s.deliv0 then set { s with aborted0 := true }
    return none
  | abortReceiver as .abort1 from adversary : Option CoinTossStatus := do
    let s ← get
    if s.corrupt0 && !s.deliv1 then set { s with aborted1 := true }
    return none

open Box (ideal)

/-- The typed methods preserve both the draw program and every native delivery or abort. -/
private theorem ideal_eq_fcoin : ideal = fcoin := by
  unfold ideal fcoin
  congr 1
  · funext caller request state
    fin_cases caller <;> cases request <;> try rfl
    all_goals
      rcases state with ⟨_, _, started0, started1, coin, _, _, _, _⟩
      cases started0 <;> cases started1 <;> cases coin <;> rfl
  · funext request state
    rcases state with
      ⟨corrupt0, corrupt1, started0, started1, _, deliv0, deliv1, aborted0, aborted1⟩
    cases request with
    | query => rfl
    | deliver0 => cases started0 <;> cases started1 <;> cases aborted0 <;> rfl
    | deliver1 => cases corrupt0 <;> cases started0 <;> cases deliv0 <;> cases aborted1 <;> rfl
    | abort0 => cases corrupt1 <;> cases deliv0 <;> rfl
    | abort1 => cases corrupt0 <;> cases deliv1 <;> rfl

-- The first join is deterministic. The second draws once, and a repeated join preserves the bit.
private example :
    ideal = fcoin ∧
      (ideal.onInput Box.Committer .toss).run {} = pure (none, { started0 := true }) ∧
      (ideal.onInput Box.Receiver .toss).run { started0 := true } =
        (do
          let bit ← unifBool
          pure (none, { started0 := true, started1 := true, coin := some bit })) ∧
      ∀ bit : Bool,
        let s : CoinTossState := { started0 := true, started1 := true, coin := some bit }
        (ideal.onInput Box.Receiver .toss).run s = pure (none, s) :=
  ⟨ideal_eq_fcoin, rfl, rfl, fun _ => rfl⟩

-- With an honest committer, the early receiver release is ineffective. Releasing the
-- committer and then the receiver makes the same coin available at both ports.
private example (bit : Bool) :
    let s : CoinTossState := { started0 := true, started1 := true, coin := some bit }
    (do
      let _ ← ideal.onBackdoor .deliver1
      let waiting ← ideal.onInput Box.Receiver .query
      let _ ← ideal.onBackdoor .deliver0
      let _ ← ideal.onBackdoor .deliver1
      let committer ← ideal.onInput Box.Committer .query
      let receiver ← ideal.onInput Box.Receiver .query
      pure (waiting, committer, receiver) :
        StateT CoinTossState ProbComp
          (Option CoinTossOutput × Option CoinTossOutput × Option CoinTossOutput)).run s =
    pure ((none, some (.coin bit), some (.coin bit)),
      { s with deliv0 := true, deliv1 := true }) := rfl

-- A corrupt committer can see the bit before either release and abort the receiver.
private example (bit : Bool) :
    let s : CoinTossState :=
      { corrupt0 := true, started0 := true, started1 := true, coin := some bit }
    (do
      let status ← ideal.onBackdoor .query
      let _ ← ideal.onBackdoor .abort1
      let _ ← ideal.onBackdoor .deliver1
      let receiver ← ideal.onInput Box.Receiver .query
      pure (status, receiver) :
        StateT CoinTossState ProbComp (Option CoinTossStatus × Option CoinTossOutput)).run s =
    pure ((some ⟨true, true, some bit⟩, some .abort), { s with aborted1 := true }) := rfl

end CoinTossing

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
