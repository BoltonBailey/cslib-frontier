/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Functionality.MethodSyntax
public import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Receiver-output Boolean AND from ideal bit OT

Two parties supply bits and only the receiver obtains their conjunction. This specializes the
output-wire recipient lists of [BonehShoup2023], v0.6, §23.5.3, printed pp. 1043–1044, to
one recipient. Delivery and explicit abort use the library's pull convention for ideal OT
(§23.5.7, printed p. 1056, for the source OT). The one-call reduction and simulation below are
direct constructions. In particular, a receiver with choice zero masks even a malformed sender
table whose first entry is one.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

@[expose] public section

section
open scoped Cslib.Crypto.Protocols.UC.MethodSyntax

functionality Gate where
  parties [Sender, Receiver]
  state SFEState 2 Bool
  initial := fun _ _ => pure {}
  /-- Record the caller's first input using the AND gate's write-once input rule. -/
  | submit (bit : Bool) from party caller : Option (SFEOutput Bool) :=
    (fsfe (fun x _ => x Sender && x Receiver)).onInput caller (.input bit)
  /-- Only the receiver learns the output or observes an abort. -/
  | poll from Receiver : Option (SFEOutput Bool) :=
    (fsfe (fun x _ => x Sender && x Receiver)).onInput Receiver .query
  /-- Reveal input availability, delivery and abort flags to the scheduler. -/
  | status from adversary : OTBackdoorReply := do
    let s ← get
    return .status ⟨(s.inputs Sender).isSome, (s.inputs Receiver).isSome,
      s.delivered Receiver, s.aborted⟩
  /-- Release the receiver's output under the ordinary SFE delivery rule. -/
  | deliver from adversary : OTBackdoorReply := fun s => do
    let (_, s') ← (fsfe (fun x _ => x Sender && x Receiver)).onBackdoor (.deliver Receiver) s
    return (.ack, s')
  /-- Abort is effective only before delivery. -/
  | abort from adversary : OTBackdoorReply := fun s =>
    if s.delivered Receiver then pure (.ack, s) else do
      let (_, s') ← (fsfe (fun x _ => x Sender && x Receiver)).onBackdoor .abort s
      return (.ack, s')

end

/-- One receiver-output AND gate with write-once inputs and adversarial delivery. Only party 1
polls an output or observes abort. An abort after delivery cannot retract the answer. -/
def functionality :
    IdealFunctionality 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply where
  State := SFEState 2 Bool
  init := Gate.init
  onInput caller
    | .input bit => Gate.submit bit caller
    | .query => Gate.poll.invoke caller id
  onBackdoor
    | .query => Gate.status
    | .deliver => Gate.deliver
    | .abort => Gate.abort

end

/-- Local honest code. The sender transfers the table `(false, a)`; the receiver remembers
its first choice and gates the delivered bit by that choice. -/
@[expose] def inOT :
    HybridProtocol 2 (SFEInput Bool) (SFEOutput Bool) Unit Unit (OTInput Bool) (OTOutput Bool) :=
  fun _ _ => {
    State := Option Bool
    init := pure none
    handle q first := match q with
      | .inl (0, .input a) => do
        let _ ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (0, .send ⟨false, a⟩)
        return (none, first)
      | .inl (1, .input b) => do
        let _ ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (1, .choose b)
        return (none, first.or (some b))
      | .inl (1, .query) => do
        let o ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (1, .query)
        let answer := o.map fun
          | .delivered bit => SFEOutput.output (first.getD false && bit)
          | .aborted => .aborted
        return (answer, first)
      | .inl _ => pure (none, first)
      | .inr () => pure ((), first) }

/-- The two pieces of state used to replay raw OT replies when both roles are corrupted.
Each is written only on its first submission. -/
structure SimState where
  /-- First entry of the corrupted sender's OT table. -/
  firstEntry : Option Bool := none
  /-- Choice submitted on the corrupted receiver's OT port. -/
  choice : Option Bool := none
  deriving DecidableEq, Repr

/-- Network commands available to the dummy adversary in the compiled OT hybrid. -/
abbrev NetQ := RoutedNetQ 2 (SFEInput Bool)
  (Unit ⊕ RoutedNetQ 2 (OTInput Bool) OTBackdoor)

/-- Network replies visible to the dummy adversary in the compiled OT hybrid. -/
abbrev NetR := RoutedNetR (SFEOutput Bool)
  (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Extract the second OT table entry as the sender's AND input. A corrupted receiver obtains
the ideal AND output on choice one; on choice zero, it obtains the first table entry when the
sender is also corrupt and zero otherwise. Each activation issues at most one ideal call. -/
@[expose] def simulator : Adversary 2 NetQ NetR
    (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
    (RoutedNetR (SFEOutput Bool) OTBackdoorReply) := fun _ C => {
  State := SimState
  init := pure {}
  handle q st := match q with
    | .inl _ => pure (.inl none, st)
    | .inr (.inl ()) => pure (.inr (.inl ()), st)
    | .inr (.inr (.inr cmd)) => do
      let r ← queryNet (.inr cmd)
      return (.inr (.inr (.inr (match r with | .inr reply => reply | _ => .ack))), st)
    | .inr (.inr (.inl (i, x))) =>
      if i ∈ C then
        match i, x with
        | 0, .send msgs => do
          let _ ← queryNet (.inl (0, .input msgs.m₁))
          return (.inr (.inr (.inl none)), {st with firstEntry := st.firstEntry.or (some msgs.m₀)})
        | 1, .choose b => do
          let _ ← queryNet (.inl (1, .input b))
          return (.inr (.inr (.inl none)), {st with choice := st.choice.or (some b)})
        | 1, .query => do
          let r ← queryNet (.inl (1, .query))
          let answer := match r with
            | .inl (some (.output y)) =>
              some (.delivered (if st.choice = some false then st.firstEntry.getD false else y))
            | .inl (some .aborted) => some OTOutput.aborted
            | _ => none
          return (.inr (.inr (.inl answer)), st)
        | _, _ => pure (.inr (.inr (.inl none)), st)
      else pure (.inr (.inr (.inl none)), st) }

/-- Honest activations make at most one OT call. -/
theorem inOT_polyBounded : inOT.PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · fin_cases i <;> cases x <;> first
      | exact OracleComp.IsCostBounded.pure _ 1
      | exact (OracleComp.IsCostBounded.query _).bind_pure
  · exact OracleComp.IsCostBounded.pure _ 1

/-- The straight-line simulator makes at most one oracle call per activation, including
malformed requests and direct calls to a corrupted party's OT port. -/
theorem simulator_polyBounded : simulator.PolyBounded 1 := fun _ C => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | cmd⟩⟩
  · exact OracleComp.IsCostBounded.pure _ 1
  · exact OracleComp.IsCostBounded.pure _ 1
  · fin_cases i <;> cases x <;> simp only [simulator, StateT.run] <;> split_ifs <;> first
      | exact OracleComp.IsCostBounded.pure _ 1
      | exact (OracleComp.IsCostBounded.query _).bind_pure
  · exact (OracleComp.IsCostBounded.query _).bind_pure

end Cslib.Crypto.Protocols.UC.ReceiverAnd
