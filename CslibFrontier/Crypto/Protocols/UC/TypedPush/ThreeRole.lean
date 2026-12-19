/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
public import Mathlib.Data.FinEnum

/-!
# Generic Three-Role Local-Port Vocabulary for `UC.TypedPush`

This module introduces the canonical three-role UC execution vocabulary (`PushRole`, six local
port enumerations, generic port signatures `pushEnvSig`, `pushAdvSig`, `pushProtoSig`,
`pushNodeSig`, static wiring `pushWiring`, and system builder `execSystem`) over
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Core.lean`, together with the generic multi-step
port-capability isolation laws on `pushWiring`.

Both the monolithic pull-to-push bridge (`PullBridge.lean`) and later subsystem-composition
developments instantiate `execSystem` directly on `PushRole`, avoiding duplicate three-role
types or type-incompatible wiring definitions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.PushRole`, `pushRoleEquivFin2`: non-environment role index
  (`.adv` and `.proto`, with `FinEnum` enumeration).
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEnvIn`, `PushEnvOut`, `PushAdvIn`, `PushAdvOut`,
  `PushProtoIn`, `PushProtoOut`: local input and output port labels for environment, adversary,
  and protocol.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEnvSig`, `pushAdvSig`, `pushProtoSig`, `pushNodeSig`:
  generic local port signatures parameterized by `(PIn, POut, AIn, AOut, NIn, NOut)`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushWiring`,
  `Cslib.Crypto.Protocols.UC.TypedPush.execSystem`: canonical static 3-role wiring and
  `TypedSystem` constructor.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.support_pushWiring_proto_netQuery_from_adv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.support_pushWiring_proto_partyQuery_from_env`: multi-step
  port-capability isolation showing `.proto`'s `.netQuery` tokens come only from `.adv` and
  `.partyQuery` tokens come only from the environment, pinpointing the exact last `wireLog` entry.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

/-- The two non-environment roles in a typed 3-role UC execution (`EnvComponent` holds `Z`). -/
inductive PushRole : Type where
  /-- The adversary or simulator role `A` / `S`. -/
  | adv
  /-- The protocol or ideal functionality role `P` / `F`. -/
  | proto
  deriving DecidableEq, Repr

/-- Explicit equivalence between `PushRole` and `Fin 2`. -/
@[expose] def pushRoleEquivFin2 : PushRole ≃ Fin 2 where
  toFun
    | .adv => 0
    | .proto => 1
  invFun
    | ⟨0, _⟩ => .adv
    | ⟨1, _⟩ => .proto
  left_inv := fun r => by cases r <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

instance : FinEnum PushRole where
  card := 2
  equiv := pushRoleEquivFin2
  decEq := inferInstance

/-- Environment local input ports: answers from the protocol (`partyReply`) and messages from
the adversary (`advReply`). -/
inductive PushEnvIn : Type where
  | partyReply
  | advReply
  deriving DecidableEq, Repr

/-- Environment local output ports: queries to the protocol (`partyQuery`) and queries to the
adversary (`advQuery`). -/
inductive PushEnvOut : Type where
  | partyQuery
  | advQuery
  deriving DecidableEq, Repr

/-- Adversary/simulator local input ports: queries from `Z` (`advQuery`) and network messages
arriving from the protocol (`netReply`). -/
inductive PushAdvIn : Type where
  | advQuery
  | netReply
  deriving DecidableEq, Repr

/-- Adversary/simulator local output ports: replies to `Z` (`advReply`) and network messages
delivered to the protocol (`netQuery`). -/
inductive PushAdvOut : Type where
  | advReply
  | netQuery
  deriving DecidableEq, Repr

/-- Protocol local input ports: party inputs from `Z` (`partyQuery`) and network inputs from the
adversary (`netQuery`). -/
inductive PushProtoIn : Type where
  | partyQuery
  | netQuery
  deriving DecidableEq, Repr

/-- Protocol local output ports: party outputs to `Z` (`partyReply`) and network outputs to the
adversary (`netReply`). -/
inductive PushProtoOut : Type where
  | partyReply
  | netReply
  deriving DecidableEq, Repr

/-- Port signature of a UC environment interacting with protocol `(PIn, POut)` and adversary
`(AIn, AOut)`. -/
abbrev pushEnvSig (PIn POut AIn AOut : Type) : PortSig where
  InPort := PushEnvIn
  inMsg
    | .partyReply => POut
    | .advReply => AOut
  OutPort := PushEnvOut
  outMsg
    | .partyQuery => PIn
    | .advQuery => AIn

/-- Port signature of an adversary/simulator between `(AIn, AOut)` (facing `Z`) and `(NIn, NOut)`
(facing the protocol network). -/
abbrev pushAdvSig (AIn AOut NIn NOut : Type) : PortSig where
  InPort := PushAdvIn
  inMsg
    | .advQuery => AIn
    | .netReply => NOut
  OutPort := PushAdvOut
  outMsg
    | .advReply => AOut
    | .netQuery => NIn

/-- Port signature of a typed push protocol with party interface `(PIn, POut)` and network
interface `(NIn, NOut)`. -/
abbrev pushProtoSig (PIn POut NIn NOut : Type) : PortSig where
  InPort := PushProtoIn
  inMsg
    | .partyQuery => PIn
    | .netQuery => NIn
  OutPort := PushProtoOut
  outMsg
    | .partyReply => POut
    | .netReply => NOut

/-- Non-environment node signature for `execSystem P A Z`. -/
abbrev pushNodeSig (PIn POut AIn AOut NIn NOut : Type) : PushRole → PortSig
  | .adv => pushAdvSig AIn AOut NIn NOut
  | .proto => pushProtoSig PIn POut NIn NOut

/-- Canonical three-role static wiring connecting `Z` (`env`), `A` (`.adv`), and `P` (`.proto`)
with zero runtime control functions or refused-write bounces in the wiring. -/
@[expose] def pushWiring (PIn POut AIn AOut NIn NOut : Type) :
    Wiring (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut) where
  fromEnv
    | .partyQuery => .toNode .proto .partyQuery
    | .advQuery => .toNode .adv .advQuery
  fromNode
    | .adv, .advReply => .toEnv .advReply
    | .adv, .netQuery => .toNode .proto .netQuery
    | .proto, .partyReply => .toEnv .partyReply
    | .proto, .netReply => .toNode .adv .netReply

/-- Standard three-role typed-push UC execution experiment for protocol `P`, adversary `A`, and
environment `Z`. -/
@[expose] def execSystem {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    TypedSystem (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut) where
  env := Z
  comp
    | .adv => A
    | .proto => P
  wiring := pushWiring PIn POut AIn AOut NIn NOut

/-- **Multi-step network-port isolation**: for *any* environment and component implementations
wired by `pushWiring`, whenever `.proto` receives a `.netQuery` token during `runFull`, the most
recent emission in `wireLog` is `.fromNode .adv .netQuery nq`. -/
theorem support_pushWiring_proto_netQuery_from_adv {PIn POut AIn AOut NIn NOut : Type}
    (S : TypedSystem (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut))
    (hw : S.wiring = pushWiring PIn POut AIn AOut NIn NOut)
    (aux : List Bool) (fuel : ℕ) (nq : NIn)
    {ts : SchedulerState (pushEnvSig PIn POut AIn AOut)
      (pushNodeSig PIn POut AIn AOut NIn NOut)}
    {st : SystemState S} (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node .proto ⟨.netQuery, nq⟩) :
    ts.wireLog.getLast? = some (.fromNode .adv .netQuery nq) := by
  obtain ⟨e, hlast, hetok, _⟩ :=
    support_runFull_wiredTo_of_token S aux fuel hmem (by simp [htok]) (by simp [htok])
  rw [hw, htok] at hetok
  rcases e with ⟨p, msg⟩ | ⟨src, p, msg⟩
  · cases p <;> cases hetok
  · cases src <;> cases p <;> cases hetok
    exact hlast

/-- **Multi-step party-port isolation**: for *any* environment and component implementations wired
by `pushWiring`, whenever `.proto` receives a `.partyQuery` token during `runFull`, the most
recent emission in `wireLog` is `.fromEnv .partyQuery pIn`. -/
theorem support_pushWiring_proto_partyQuery_from_env {PIn POut AIn AOut NIn NOut : Type}
    (S : TypedSystem (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut))
    (hw : S.wiring = pushWiring PIn POut AIn AOut NIn NOut)
    (aux : List Bool) (fuel : ℕ) (pIn : PIn)
    {ts : SchedulerState (pushEnvSig PIn POut AIn AOut)
      (pushNodeSig PIn POut AIn AOut NIn NOut)}
    {st : SystemState S} (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node .proto ⟨.partyQuery, pIn⟩) :
    ts.wireLog.getLast? = some (.fromEnv .partyQuery pIn) := by
  obtain ⟨e, hlast, hetok, _⟩ :=
    support_runFull_wiredTo_of_token S aux fuel hmem (by simp [htok]) (by simp [htok])
  rw [hw, htok] at hetok
  rcases e with ⟨p, msg⟩ | ⟨src, p, msg⟩
  · cases p <;> cases hetok
    exact hlast
  · cases src <;> cases p <;> cases hetok

end Cslib.Crypto.Protocols.UC.TypedPush
