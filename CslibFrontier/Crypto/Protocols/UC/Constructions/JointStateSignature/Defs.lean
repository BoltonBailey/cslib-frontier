/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature.Routed
public import CslibFrontier.Crypto.Protocols.UC.JointState

/-!
# Joint-state signatures: protocol, simulator and their activations

Several sessions of a protocol may each use a copy of the ideal signature functionality `fsig`.
After [CanettiRabin2003], the sessions can share one copy, and hence one signing key: session `j`
signs and verifies the message `tagSession j msg` in place of `msg`, so that a signature issued in
one session is not accepted in another. This module defines that protocol for `m` sessions in the
hybrid model of one copy of `fsig` (`jucSigProtocol`), and the simulator `jucSigSim` that turns an
attack on it into an attack on the multi-session extension `fsig.multiSession (Fin m)` of
`CslibFrontier/Crypto/Protocols/UC/JointState.lean`, in which every session has a copy of its own.

Messages are pulled in this library's execution model, and `fsig` answers one request of a kind at
a time. Each party of the protocol therefore keeps the request and result slots of `fsig`
(`SigSlots`) for every session, and the adversary schedules, through the network port `JucNetQ`,
when the unanswered request of a session is passed on to the shared copy. Every activation of a
party first collects a result that the shared copy delivered (`JucSide.collect`).

The simulator runs the shared copy itself (`sigRoutedCall`, `sigRoutedNet`). It learns the request
of a session by polling the copy of that session, and when the adversary delivers a signature or
a verdict on the shared copy, it delivers the same to the copy of the session named by the tag of
the message (`jucForward`).

The functions `jucRealParty`, `jucRealNet`, `jucMultiInput` and `jucIdealNet` describe one
activation of the two executions as functions of the state; the proof that the executions agree,
in `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean`, compares them.

## Scope

The number `m` of sessions is fixed in advance, corruptions are static and the same in all
sessions, and the network port carries scheduling queries only; adaptive corruption and pushed
notifications are not modelled (#8377). The protocol runs over the ideal functionality `fsig`:
replacing `fsig` by a signature scheme that is existentially unforgeable under chosen-message
attacks needs the computational notion of emulation and is not done here (#6043).

## Main definitions

* `Cslib.Crypto.Protocols.UC.tagSession`, `Cslib.Crypto.Protocols.UC.untagSession`: the tag of a
  session on a message, and its inverse.
* `Cslib.Crypto.Protocols.UC.jucSigHybrid`, `Cslib.Crypto.Protocols.UC.jucSigProtocol`: the
  joint-state protocol, in the hybrid model of `fsig` and over `fsig`.
* `Cslib.Crypto.Protocols.UC.jucSigSim`: the simulator.
* `Cslib.Crypto.Protocols.UC.jucRealParty`, `Cslib.Crypto.Protocols.UC.jucRealNet`,
  `Cslib.Crypto.Protocols.UC.jucMultiInput`, `Cslib.Crypto.Protocols.UC.jucIdealNet`: one
  activation of each execution as a function of the state.

## Main results

* `Cslib.Crypto.Protocols.UC.untagSession_tagSession`,
  `Cslib.Crypto.Protocols.UC.tagSession_injective`: a tag can be read back, so tagging is
  injective in the session and the message.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: the multi-session extension of a functionality and signatures with joint state.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Tagging messages with sessions -/

/-- The message `msg` of session `j` as a message for the shared signature functionality: the
session index in unary, the separator `false`, and `msg`. -/
def tagSession {m : ℕ} (j : Fin m) (msg : List Bool) : List Bool :=
  List.replicate j.val true ++ false :: msg

/-- The number of leading `true`s of a word and the rest after the first `false`, if there is
one. -/
def splitSessionTag : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: msg => some (0, msg)
  | true :: w => (splitSessionTag w).map fun p => (p.1 + 1, p.2)

/-- The session and the message of a tagged message, for `m` sessions; `none` on a word that is
not the tag of one of the `m` sessions on a message. -/
def untagSession {m : ℕ} (w : List Bool) : Option (Fin m × List Bool) :=
  (splitSessionTag w).bind fun p => if h : p.1 < m then some (⟨p.1, h⟩, p.2) else none

private theorem splitSessionTag_replicate (k : ℕ) (msg : List Bool) :
    splitSessionTag (List.replicate k true ++ false :: msg) = some (k, msg) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Option.map fun p : ℕ × List Bool => (p.1 + 1, p.2)) ih

/-- Library construction (no cited result): untagging a tagged message recovers the session and
the message. -/
@[simp, scoped grind =]
theorem untagSession_tagSession {m : ℕ} (j : Fin m) (msg : List Bool) :
    untagSession (tagSession j msg) = some (j, msg) := by
  unfold untagSession tagSession
  rw [splitSessionTag_replicate]
  simp [j.isLt]

/-- Untagging the empty word returns `none`. -/
@[simp, scoped grind =]
theorem untagSession_nil {m : ℕ} : untagSession (m := m) [] = none := rfl

/-- Library construction (no cited result): tagging is injective in the session and the message,
so the tagged messages of different sessions differ. -/
theorem tagSession_injective {m : ℕ} {j j' : Fin m} {msg msg' : List Bool}
    (h : tagSession j msg = tagSession j' msg') : j = j' ∧ msg = msg' := by
  have h' := congrArg (untagSession (m := m)) h
  simp only [untagSession_tagSession, Option.some.injEq, Prod.mk.injEq] at h'
  exact h'

/-- Equality of session-tagged messages is equivalent to equality of both sessions and payloads. -/
@[simp, scoped grind =]
theorem tagSession_inj {m : ℕ} {j j' : Fin m} {msg msg' : List Bool} :
    tagSession j msg = tagSession j' msg' ↔ j = j' ∧ msg = msg' :=
  ⟨tagSession_injective, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Length of a session-tagged message: unary session prefix, separator bit, and payload. -/
@[simp, scoped grind =]
theorem length_tagSession {m : ℕ} (j : Fin m) (msg : List Bool) :
    (tagSession j msg).length = j.val + 1 + msg.length := by
  simp only [tagSession, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Length upper bound for a session-tagged message in terms of the session count `m`. -/
theorem length_tagSession_le {m : ℕ} (j : Fin m) (msg : List Bool) :
    (tagSession j msg).length ≤ m + msg.length := by
  have := j.isLt
  simp only [length_tagSession]
  omega

scoped grind_pattern length_tagSession_le => (tagSession j msg).length

/-- The input with its message tagged by session `j`: a signing or verification request of
session `j` as a request to the shared signature functionality. Other inputs are unchanged. -/
def tagInput {m : ℕ} (j : Fin m) : SigInput → SigInput
  | .sign msg => .sign (tagSession j msg)
  | .verify pk msg sig => .verify pk (tagSession j msg) sig
  | x => x

/-- Session tagging on a signing input prefixes the message with session `j`. -/
@[simp, scoped grind =]
theorem tagInput_sign {m : ℕ} (j : Fin m) (msg : List Bool) :
    tagInput j (.sign msg) = .sign (tagSession j msg) := rfl

/-- Session tagging on a verification input prefixes the message with session `j`. -/
@[simp, scoped grind =]
theorem tagInput_verify {m : ℕ} (j : Fin m) (pk msg sig : List Bool) :
    tagInput j (.verify pk msg sig) = .verify pk (tagSession j msg) sig := rfl

/-! ### Session polls -/

/-- The poll of party `i` for the result of its exchange with `fsig`: the signer polls for a
signature and the verifier for a verdict. -/
def sigPoll (i : Fin 2) : SigInput := if i = 0 then .pollSign else .pollVerify

/-- The signer's poll input is `SigInput.pollSign`. -/
@[simp, scoped grind =]
theorem sigPoll_zero : sigPoll 0 = .pollSign := rfl

/-- The verifier's poll input is `SigInput.pollVerify`. -/
@[simp, scoped grind =]
theorem sigPoll_one : sigPoll 1 = .pollVerify := rfl

/-- The result that party `i` polls from the shared copy of `fsig` in the state `e`, behind
static-corruption routing for `C`. -/
def sigPolled (C : Finset (Fin 2)) (i : Fin 2) (e : SigState) : Option SigOutput :=
  (sigRoutedCall C i (sigPoll i) e).1

/-- A corrupted party polls `none` from the shared copy of `fsig`. -/
@[scoped grind =]
theorem sigPolled_of_mem {C : Finset (Fin 2)} {i : Fin 2} (h : i ∈ C) (e : SigState) :
    sigPolled C i e = none := by
  simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]

/-- The result that the signer polls: the delivered signature, unless the signer is corrupted. -/
@[scoped grind =]
theorem sigPolled_zero (C : Finset (Fin 2)) (e : SigState) :
    sigPolled C 0 e = if (0 : Fin 2) ∈ C then none else e.sigOut.map SigOutput.signature := by
  by_cases h : (0 : Fin 2) ∈ C <;> simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]
  rfl

/-- The result that the verifier polls: the verdict, unless the verifier is corrupted. -/
@[scoped grind =]
theorem sigPolled_one (C : Finset (Fin 2)) (e : SigState) :
    sigPolled C 1 e = if (1 : Fin 2) ∈ C then none else e.verifyOut.map SigOutput.verified := by
  by_cases h : (1 : Fin 2) ∈ C <;> simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]
  rfl

/-! ### State of the protocol -/

/-- The unanswered request of party `i` in the slots, as the input that made it: a signing request
of the signer `0`, a verification request of the verifier `1`. -/
def SigSlots.unanswered (p : SigSlots) (i : Fin 2) : Option SigInput :=
  if i = 0 then p.pendingSign.map SigInput.sign
  else p.pendingVerify.map fun (pk, msg, sig) => SigInput.verify pk msg sig

/-- The signer's unanswered request is the pending signing message wrapped in `SigInput.sign`. -/
@[simp, scoped grind =]
theorem SigSlots.unanswered_zero (p : SigSlots) :
    p.unanswered 0 = p.pendingSign.map SigInput.sign := rfl

/-- The verifier's unanswered request is the pending verification triple wrapped in
`SigInput.verify`. -/
@[simp, scoped grind =]
theorem SigSlots.unanswered_one (p : SigSlots) :
    p.unanswered 1 = p.pendingVerify.map fun (pk, msg, sig) => SigInput.verify pk msg sig := rfl

/-- A result delivered by the shared functionality, entered in the slots of the exchange that it
answers. -/
def SigSlots.deliver (p : SigSlots) : SigOutput → SigSlots
  | .signature sig => { p with pendingSign := none, sigOut := some sig }
  | .verified ok => { p with pendingVerify := none, verifyOut := some ok }
  | .key _ => p

/-- Delivering a signature clears `pendingSign` and records `sigOut`. -/
@[simp, scoped grind =]
theorem SigSlots.deliver_signature (p : SigSlots) (sig : List Bool) :
    p.deliver (.signature sig) = { p with pendingSign := none, sigOut := some sig } := rfl

/-- Delivering a verification verdict clears `pendingVerify` and records `verifyOut`. -/
@[simp, scoped grind =]
theorem SigSlots.deliver_verified (p : SigSlots) (ok : Bool) :
    p.deliver (.verified ok) = { p with pendingVerify := none, verifyOut := some ok } := rfl

/-- Delivering a key output leaves the exchange slots unchanged. -/
@[simp, scoped grind =]
theorem SigSlots.deliver_key (p : SigSlots) (pk : List Bool) :
    p.deliver (.key pk) = p := rfl

/-- The local state of one party of the joint-state protocol. -/
structure JucSide (m : ℕ) : Type where
  /-- The request and result slots of the party's exchanges, for every session. -/
  slots : Fin m → SigSlots := fun _ => {}
  /-- The session whose request the shared functionality is answering for the party, if any. -/
  active : Option (Fin m) := none

/-- The party collects the result `r` that it polled from the shared functionality: the result
enters the slots of the session whose request was being answered. -/
def JucSide.collect {m : ℕ} (d : JucSide m) : Option SigOutput → JucSide m
  | some out =>
    match d.active with
    | some a => { slots := Function.update d.slots a ((d.slots a).deliver out), active := none }
    | none => d
  | none => d

/-- Collecting `none` leaves a party's local state unchanged. -/
@[simp, scoped grind =]
theorem JucSide.collect_none {m : ℕ} (d : JucSide m) : d.collect none = d := rfl

/-- Collecting any polled output leaves an idle party's local state unchanged. -/
@[simp, scoped grind =]
theorem JucSide.collect_of_idle {m : ℕ} {d : JucSide m} (h : d.active = none)
    (r : Option SigOutput) : d.collect r = d := by
  cases r <;> simp [JucSide.collect, h]

/-- Collecting `some out` when session `a` is active delivers `out` to session `a` and clears
`active`. -/
@[simp]
theorem JucSide.collect_some {m : ℕ} {d : JucSide m} {a : Fin m} (h : d.active = some a)
    (out : SigOutput) :
    d.collect (some out) =
      { slots := Function.update d.slots a ((d.slots a).deliver out), active := none } := by
  simp [JucSide.collect, h]

/-- Collecting `some out` always leaves `active = none`. -/
@[simp, scoped grind =]
theorem JucSide.active_collect_some {m : ℕ} (d : JucSide m) (out : SigOutput) :
    (d.collect (some out)).active = none := by
  cases h : d.active <;> simp [h]

/-- The request of session `j` that party `i` passes on to the shared functionality: the
unanswered request of the session with its message tagged, unless the shared functionality is
answering a request for the party already. -/
def JucSide.next {m : ℕ} (d : JucSide m) (i : Fin 2) (j : Fin m) : Option SigInput :=
  if d.active.isNone then ((d.slots j).unanswered i).map (tagInput j) else none

/-- An idle party forwards the tagged unanswered request of session `j`. -/
@[simp]
theorem JucSide.next_of_active_none {m : ℕ} {d : JucSide m} (h : d.active = none) (i : Fin 2)
    (j : Fin m) : d.next i j = ((d.slots j).unanswered i).map (tagInput j) := by
  simp [JucSide.next, h]

/-- A busy party does not submit another session's request. -/
@[simp]
theorem JucSide.next_of_active_some {m : ℕ} {d : JucSide m} {a : Fin m} (h : d.active = some a)
    (i : Fin 2) (j : Fin m) : d.next i j = none := by
  simp [JucSide.next, h]

/-- The state of the joint-state protocol: the local states of the two parties and the signer's
record of the shared public key. -/
structure JucState (m : ℕ) : Type where
  /-- The local states of the signer `0` and of the verifier `1`. -/
  side : Fin 2 → JucSide m := fun _ => {}
  /-- The shared public key as fetched by the signer, for every session that fetched it. -/
  keys : Fin m → Option (List Bool) := fun _ => none

/-- An activation of party `i` on the input `req` of a session, given the result `r` that the
party polled from the shared functionality: the party collects `r`, and the slots of the session
take the input as the slots of `fsig` do (`SigSlots.onInput`). -/
def JucState.onParty {m : ℕ} (s : JucState m) (r : Option SigOutput) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) : Option SigOutput × JucState m :=
  let d := (s.side i).collect r
  let res := (d.slots req.ssid).onInput (s.keys req.ssid) i req.input
  (res.1,
    { s with
      side := Function.update s.side i
        { d with slots := Function.update d.slots req.ssid res.2 } })

/-- The key in the reply to a poll for the key, if there is one. -/
def sigKeyOf : Option SigOutput → Option (List Bool)
  | some (.key pk) => some pk
  | _ => none

/-- `sigKeyOf` on `none` is `none`. -/
@[simp, scoped grind =]
theorem sigKeyOf_none : sigKeyOf none = none := rfl

/-- `sigKeyOf` extracts `pk` from `some (.key pk)`. -/
@[simp, scoped grind =]
theorem sigKeyOf_some_key (pk : List Bool) : sigKeyOf (some (.key pk)) = some pk := rfl

/-- `sigKeyOf` is left-inverse to `Option.map SigOutput.key`. -/
@[simp, scoped grind =]
theorem sigKeyOf_map_key (o : Option (List Bool)) : sigKeyOf (o.map SigOutput.key) = o := by
  cases o <;> rfl

/-- The state after the signer fetched the shared key for session `j`, given the result `r` that
it polled first and the key `k` that the shared functionality reported, if any: a key is recorded
for the session and closes the session's request. -/
def JucState.fetchKey {m : ℕ} (s : JucState m) (r : Option SigOutput) (j : Fin m) :
    Option (List Bool) → JucState m
  | some pk =>
    let d := (s.side 0).collect r
    { side := Function.update s.side 0
        { d with slots := Function.update d.slots j { d.slots j with keyGenPending := false } }
      keys := Function.update s.keys j (some pk) }
  | none => { s with side := Function.update s.side 0 ((s.side 0).collect r) }

/-- When no key is reported, `fetchKey` only updates the signer's collected side state. -/
@[simp, scoped grind =]
theorem JucState.fetchKey_none {m : ℕ} (s : JucState m) (r : Option SigOutput) (j : Fin m) :
    s.fetchKey r j none = { s with side := Function.update s.side 0 ((s.side 0).collect r) } := rfl

/-- When `some pk` is reported, `fetchKey` clears `keyGenPending` and records `pk` for
session `j`. -/
@[simp, scoped grind =]
theorem JucState.fetchKey_some {m : ℕ} (s : JucState m) (r : Option SigOutput) (j : Fin m)
    (pk : List Bool) :
    s.fetchKey r j (some pk) =
      let d := (s.side 0).collect r
      { side := Function.update s.side 0
          { d with slots := Function.update d.slots j { d.slots j with keyGenPending := false } }
        keys := Function.update s.keys j (some pk) } := rfl

/-! ### The protocol -/

/-- The network queries of the joint-state protocol; they schedule and carry no payload.
`key j` lets the signer pass the key-generation request of session `j` on to the shared
functionality and fetch the shared key; `submit i j` lets party `i` pass the unanswered signing
(`i = 0`) or verification (`i = 1`) request of session `j` on. The reply is `()`. -/
inductive JucNetQ (m : ℕ) : Type
  | key (session : Fin m)
  | submit (party : Fin 2) (session : Fin m)
  deriving DecidableEq

/-- The joint-state signature protocol for `m` sessions, in the hybrid model of one copy of
`fsig`, after [CanettiRabin2003]. Every activation of a party first polls the shared copy and
collects a delivered result (`JucSide.collect`). An input of session `j` is then handled on the
slots of the session as `fsig` handles it (`JucState.onParty`). On `JucNetQ.key j` the signer, if
session `j` requested a key, requests the shared key and fetches it (`JucState.fetchKey`); on
`JucNetQ.submit i j` party `i` passes the unanswered request of session `j` on with its message
tagged (`JucSide.next`). Library construction; pull-based, with adversarial scheduling. -/
def jucSigHybrid (m : ℕ) :
    HybridProtocol 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucNetQ m) Unit SigInput
      SigOutput :=
  fun _ _ =>
    { State := JucState m
      init := pure {}
      handle
        | .inl (i, req) => fun s => do
          let r ← ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, sigPoll i)
          return s.onParty r i req
        | .inr (.key j) => fun s => do
          let r ← ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput)
            ((0 : Fin 2), sigPoll 0)
          let d := (s.side 0).collect r
          if (d.slots j).keyGenPending then
            let _ ← ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput)
              ((0 : Fin 2), SigInput.keyGen)
            let k ← ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput)
              ((0 : Fin 2), SigInput.pollKey)
            return ((), s.fetchKey r j (sigKeyOf k))
          else
            return ((), { s with side := Function.update s.side 0 d })
        | .inr (.submit i j) => fun s => do
          let r ← ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, sigPoll i)
          let d := (s.side i).collect r
          match d.next i j with
          | some x =>
            let _ ← ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, x)
            return ((), { s with side := Function.update s.side i { d with active := some j } })
          | none =>
            return ((), { s with side := Function.update s.side i d }) }

/-- The joint-state signature protocol over one copy of the ideal signature functionality: all
`m` sessions use the same copy of `fsig`, and hence the same key. -/
abbrev jucSigProtocol (m : ℕ) :
    Protocol 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) :=
  compose (jucSigHybrid m) fsig.toProtocol

/-- The network queries of `jucSigProtocol` behind static-corruption routing: an input of a
corrupted party, a scheduling query, or a routed network query of the shared functionality. -/
abbrev JucRoutedQ (m : ℕ) : Type :=
  RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ)

/-- The replies to `JucRoutedQ`. -/
abbrev JucRoutedR : Type := RoutedNetR SigOutput (Unit ⊕ RoutedNetR SigOutput SigBackR)

/-- The network queries of the multi-session signature functionality behind static-corruption
routing: an input of a corrupted party to a session, or a backdoor query to the copy of a
session. The replies are `RoutedNetR SigOutput SigBackR`. -/
abbrev JucIdealQ (m : ℕ) : Type :=
  RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) (SubSessionBackdoor (Fin m) SigBackQ)

/-! ### The simulator -/

/-- The backdoor poll for the unanswered request of party `i`. -/
def sigBackPoll (i : Fin 2) : SigBackQ := if i = 0 then .pollSign else .pollVerify

/-- The unanswered request that a backdoor poll of a copy reports, as the input that made it. -/
def jucReported : RoutedNetR SigOutput SigBackR → Option SigInput
  | .inr (.signPending p) => p.map SigInput.sign
  | .inr (.verifyPending p) => p.map fun (pk, msg, sig) => SigInput.verify pk msg sig
  | _ => none

/-- The delivery to the copy of a session that accompanies a network query `q` to the shared
functionality in the state `e`. When the query delivers a signature that the shared functionality
accepts for an honest signer, the same signature goes to the copy of the session named by the tag
of the signed message; when it answers a verification request of an honest verifier, the verdict
of the shared functionality goes to the copy of the session named by the tag of the message. -/
def jucForward {m : ℕ} (C : Finset (Fin 2)) (e : SigState) :
    RoutedNetQ 2 SigInput SigBackQ → Option (SubSessionBackdoor (Fin m) SigBackQ)
  | .inr (.deliverSign sig) =>
    if (0 : Fin 2) ∈ C then none else
      match e.pendingSign with
      | some w =>
        if e.acceptsSig w sig then
          (untagSession w).map fun p =>
            (⟨p.1, .deliverSign sig⟩ : SubSessionBackdoor (Fin m) SigBackQ)
        else none
      | none => none
  | .inr (.deliverVerify ok) =>
    if (1 : Fin 2) ∈ C then none else
      match e.pendingVerify with
      | some (pk, w, sig) =>
        (untagSession w).map fun p =>
          (⟨p.1, .deliverVerify (e.verdict pk w sig ok).1⟩ : SubSessionBackdoor (Fin m) SigBackQ)
      | none => none
  | _ => none

/-- The simulator for `jucSigProtocol` against the multi-session signature functionality. Its
state is the state of the shared copy of `fsig`, which it runs itself behind the routing for the
corrupted parties. An input of a corrupted party of the protocol goes to the multi-session
functionality. On a scheduling query it polls the copy of the session for the request that the
protocol would pass on, and passes it on to the shared copy; on `JucNetQ.key j` it also delivers
the shared key, once there is one, to the copy of session `j`. A network query to the shared copy
is answered by the shared copy, and a delivery is forwarded to the copy of the session
(`jucForward`). Library construction. -/
def jucSigSim (m : ℕ) :
    Adversary 2 (JucRoutedQ m) JucRoutedR (JucIdealQ m) (RoutedNetR SigOutput SigBackR) :=
  fun _ C =>
    { State := SigState
      init := pure { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
      handle
        | .inl p => fun e => do
          let r : RoutedNetR SigOutput SigBackR ← queryNet (NetQ := JucIdealQ m) (.inl p)
          return ((.inl (Sum.elim id (fun _ => none) r) : JucRoutedR), e)
        | .inr (.inl (.key j)) => fun e => do
          let r : RoutedNetR SigOutput SigBackR ←
            queryNet (NetQ := JucIdealQ m) (.inr ⟨j, .pollKeyGen⟩)
          if r = .inr (.keyGenPending true) then
            let e' := (sigRoutedCall C 0 .keyGen e).2
            (match sigKeyOf (sigRoutedCall C 0 .pollKey e').1 with
              | some pk =>
                queryNet (NetQ := JucIdealQ m) (.inr ⟨j, .deliverKeyGen pk⟩) >>= fun _ => pure ()
              | none => pure ()) >>= fun _ => pure ((.inr (.inl ()) : JucRoutedR), e')
          else pure ((.inr (.inl ()) : JucRoutedR), e)
        | .inr (.inl (.submit i j)) => fun e =>
          if (e.unanswered i).isSome then pure ((.inr (.inl ()) : JucRoutedR), e)
          else do
            let r : RoutedNetR SigOutput SigBackR ←
              queryNet (NetQ := JucIdealQ m) (.inr ⟨j, sigBackPoll i⟩)
            return ((.inr (.inl ()) : JucRoutedR),
              ((jucReported r).map (tagInput j)).elim e fun x => (sigRoutedCall C i x e).2)
        | .inr (.inr q) => fun e =>
          let res := sigRoutedNet C q e
          (match jucForward (m := m) C e q with
            | some d => queryNet (NetQ := JucIdealQ m) (.inr d) >>= fun _ => pure ()
            | none => pure ()) >>= fun _ => pure ((.inr (.inr res.1) : JucRoutedR), res.2) }

/-! ### One activation of the protocol over the shared functionality -/

/-- An activation of party `i` of `jucSigProtocol` on the input `req`, for corrupted parties `C`,
as a function of the state of the protocol and of the shared functionality: the reply and the
next state. The shared functionality is only polled, and its state is unchanged. -/
def jucRealParty {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) :
    JucState m × SigState → Option SigOutput × (JucState m × SigState)
  | (s, e) =>
    let res := s.onParty (sigPolled C i e) i req
    (res.1, (res.2, e))

/-- A network activation of `jucSigProtocol` behind static-corruption routing for `C`, as a
function of the state of the protocol and of the shared functionality: the reply and the next
state. An input of a corrupted party runs the party's program, whose calls to the shared
functionality are not answered. -/
def jucRealNet {m : ℕ} (C : Finset (Fin 2)) (q : JucRoutedQ m) (st : JucState m × SigState) :
    JucRoutedR × (JucState m × SigState) :=
  Id.run ((routeNet (m := StateM (JucState m × SigState)) C
    (fun i req => StateT.mk fun st => pure (jucRealParty C i req st))
    (fun b => StateT.mk fun (s, e) => pure <| match b with
      | .inl (.key j) =>
        let r := sigPolled C 0 e
        let d := (s.side 0).collect r
        (.inl (),
          if (d.slots j).keyGenPending then
            let e' := (sigRoutedCall C 0 .keyGen e).2
            (s.fetchKey r j (sigKeyOf (sigRoutedCall C 0 .pollKey e').1), e')
          else
            ({ s with side := Function.update s.side 0 d }, e))
      | .inl (.submit i j) =>
        let d := (s.side i).collect (sigPolled C i e)
        (.inl (),
          (d.next i j).elim
            ({ s with side := Function.update s.side i d }, e)
            fun x =>
              ({ s with side := Function.update s.side i { d with active := some j } },
                (sigRoutedCall C i x e).2))
      | .inr q =>
        let res := sigRoutedNet C q e
        (.inr res.1, (s, res.2))) q).run st)

/-- A routed party activation in `jucRealNet` forwards to `jucRealParty` iff `i ∈ C`. -/
@[scoped grind =]
theorem jucRealNet_inl {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (st : JucState m × SigState) :
    jucRealNet C (.inl (i, req)) st =
      if i ∈ C then (.inl (jucRealParty C i req st).1, (jucRealParty C i req st).2)
      else (.inl none, st) := by
  by_cases hi : i ∈ C <;> simp only [jucRealNet, routeNet_inl, hi, ↓reduceIte] <;> rfl

/-- A `JucNetQ.submit` scheduling activation in `jucRealNet`. -/
@[scoped grind =]
theorem jucRealNet_submit {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (s : JucState m) (e : SigState) :
    jucRealNet C (.inr (.inl (.submit i j))) (s, e) =
      let d := (s.side i).collect (sigPolled C i e)
      (.inr (.inl ()),
        (d.next i j).elim
          ({ s with side := Function.update s.side i d }, e)
          fun x =>
            ({ s with side := Function.update s.side i { d with active := some j } },
              (sigRoutedCall C i x e).2)) := rfl

/-! ### One activation of the simulator with the multi-session functionality -/

/-- The copy of `fsig` for session `j` in a state of the multi-session functionality: a fresh copy
if none was created yet. -/
def jucCopy {m : ℕ} (t : MultiSessionState 2 (Fin m) SigState) (j : Fin m) : SigState :=
  (t.sessions j).getD { signerCorrupt := decide ((0 : Fin 2) ∈ t.corrupted) }

/-- The copies after the copy of session `j` was replaced. -/
@[simp, scoped grind =]
theorem jucCopy_update {m : ℕ} (t : MultiSessionState 2 (Fin m) SigState) (j : Fin m)
    (c : SigState) :
    jucCopy { t with sessions := Function.update t.sessions j (some c) } =
      Function.update (jucCopy t) j c := by
  funext j'
  by_cases h : j' = j <;> simp [jucCopy, h]

/-- Reading an already initialized session copy from `jucCopy`. -/
@[simp]
theorem jucCopy_of_some {m : ℕ} {t : MultiSessionState 2 (Fin m) SigState} {j : Fin m}
    {c : SigState} (h : t.sessions j = some c) : jucCopy t j = c := by
  simp [jucCopy, h]

/-- Reading an uninitialized session copy from `jucCopy` returns the default copy state. -/
@[simp]
theorem jucCopy_of_none {m : ℕ} {t : MultiSessionState 2 (Fin m) SigState} {j : Fin m}
    (h : t.sessions j = none) :
    jucCopy t j = { signerCorrupt := decide ((0 : Fin 2) ∈ t.corrupted) } := by
  simp [jucCopy, h]

/-- A party input to the multi-session signature functionality as a function of the state: the
input goes to the copy of its session. -/
def jucMultiInput {m : ℕ} (i : Fin 2) (req : SubSessionInput (Fin m) SigInput)
    (t : MultiSessionState 2 (Fin m) SigState) :
    Option SigOutput × MultiSessionState 2 (Fin m) SigState :=
  let res := fsigOnInput i req.input (jucCopy t req.ssid)
  (res.1, { t with sessions := Function.update t.sessions req.ssid (some res.2) })

/-- A query to the network port of the multi-session signature functionality behind
static-corruption routing for `C`, as a function of the state: an input of a corrupted party, or
a backdoor query to the copy of a session. -/
def jucMultiNet {m : ℕ} (C : Finset (Fin 2)) (q : JucIdealQ m)
    (t : MultiSessionState 2 (Fin m) SigState) :
    RoutedNetR SigOutput SigBackR × MultiSessionState 2 (Fin m) SigState :=
  Id.run ((routeNet (m := StateM (MultiSessionState 2 (Fin m) SigState)) C
    (fun i req => StateT.mk fun s => pure (jucMultiInput i req s))
    (fun req => StateT.mk fun s => pure <|
      let res := fsigOnBackdoor req.query (jucCopy s req.ssid)
      (res.1, { s with sessions := Function.update s.sessions req.ssid (some res.2) })) q).run t)

/-- A routed party input in `jucMultiNet` executes `jucMultiInput` iff `i ∈ C`. -/
@[scoped grind =]
theorem jucMultiNet_inl {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (t : MultiSessionState 2 (Fin m) SigState) :
    jucMultiNet C (.inl (i, req)) t =
      if i ∈ C then (.inl (jucMultiInput i req t).1, (jucMultiInput i req t).2)
      else (.inl none, t) := by
  by_cases hi : i ∈ C <;> simp only [jucMultiNet, routeNet_inl, hi, ↓reduceIte] <;> rfl

/-- A network activation of the simulator `jucSigSim` in front of the multi-session signature
functionality, for corrupted parties `C`, as a function of the simulator's state and the state of
the functionality: the reply and the next state. -/
def jucIdealNet {m : ℕ} (C : Finset (Fin 2)) :
    JucRoutedQ m → SigState × MultiSessionState 2 (Fin m) SigState →
      JucRoutedR × (SigState × MultiSessionState 2 (Fin m) SigState)
  | .inl p, (e, t) =>
    let res := jucMultiNet C (.inl p) t
    (.inl (Sum.elim id (fun _ => none) res.1), (e, res.2))
  | .inr (.inl (.key j)), (e, t) =>
    let poll := jucMultiNet C (.inr ⟨j, .pollKeyGen⟩) t
    (.inr (.inl ()),
      if poll.1 = .inr (.keyGenPending true) then
        let e' := (sigRoutedCall C 0 .keyGen e).2
        (e',
          (sigKeyOf (sigRoutedCall C 0 .pollKey e').1).elim
            poll.2 fun pk => (jucMultiNet C (.inr ⟨j, .deliverKeyGen pk⟩) poll.2).2)
      else (e, poll.2))
  | .inr (.inl (.submit i j)), (e, t) =>
    (.inr (.inl ()),
      if (e.unanswered i).isSome then (e, t)
      else
        let poll := jucMultiNet C (.inr ⟨j, sigBackPoll i⟩) t
        (((jucReported poll.1).map (tagInput j)).elim e fun x => (sigRoutedCall C i x e).2,
          poll.2))
  | .inr (.inr q), (e, t) =>
    let res := sigRoutedNet C q e
    (.inr (.inr res.1),
      (res.2, (jucForward (m := m) C e q).elim t fun d => (jucMultiNet C (.inr d) t).2))

end Cslib.Crypto.Protocols.UC

end

public meta section

/-- The domain simp set `juc_simps` collects normal-form port word-length equations for
`JointStateSignature` (and its underlying `UCSignature` word ports), for use alongside
`uc_norm` and `pmf_norm`. -/
register_simp_attr juc_simps

end
