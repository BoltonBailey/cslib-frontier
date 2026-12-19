/-
Copyright (c) 2026 Peter Rindal, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Data.Finset.Insert

/-!
# Statically Typed Local-Port Push Components and Wiring (Definitions)

This is a definitions module introducing the core interface vocabulary and pure single-token
scheduler transitions for *statically typed local-port push execution* (`UC.TypedPush`), which
**supersedes** this library's untyped `UC.Push` runtime (`PushSystem`, `TokenState`, `Push.step`,
`pushRun`, `pushExec`, and `eval_pushRun_*` in `CslibFrontier/Crypto/Protocols/UC/Reactive.lean`,
`PushExecution.lean`, and `PushProperties.lean`) for statically wired local-port execution
([Canetti2020], §3.1.2, JACM pp. 28:23–28:24).

`UC.TypedPush` replaces `PushSystem` directly rather than compiling into it because targeting
`PushSystem` hits concrete structural obstructions:
* `PushSystem` forces `κ`-indexed `Machine` / `closeProgram` / `StateT` wrapping even though
  push handlers make no imported pull-oracle calls during activation;
* `PushSystem` identifies components via a global `Fin m` index and a single shared `Msg` type,
  forcing runtime casts and default-branch fallbacks instead of dependent per-port `PortSig`
  message types;
* `PushSystem` routes via a dynamic `ControlFunction` that bounces refused writes back to `Z`,
  rather than guaranteeing statically by typing that every emission targets a well-typed port.

Retirement of the legacy `UC.Push` definitions and migration of their downstream clients
(`ucPushSystem` and `eval_pushExec_ucPushSystem*` in `PushProperties.lean`, together with
`CslibFrontierTests.Crypto.UCPushExecution`, `CslibFrontierTests.Crypto.UCPushBridgeFuel`, and
`CslibFrontierTests.Crypto.UCPushProperties`) onto `TypedSystem` is tracked in `#8377`
(deferral record:
https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7416720452,
alongside `#10521`, owner `@karnseth`; follow-up phases port `ucPushSystem` onto `TypedSystem`
before deleting `UC.Push`).

```
+-----------------------------------------------------------------------------+
|  TypedPush Architecture (Single Token, Local Typed Ports)                   |
+-----------------------------------------------------------------------------+
|                                                                             |
|    +------------------------+              +---------------------------+    |
|    | EnvComponent envSig    |   W.fromEnv  | PushComponent (nodeSig i) |    |
|    | (sole decider of Bool) |------------->| (local InPort / OutPort   |    |
|    |                        |              |  ONLY; no Fin m / no Msg) |    |
|    |  start / deliver /     |<-------------|                           |    |
|    |  resume  --> emit |    |  W.fromNode  |  PortInput --> emit |     |    |
|    |              decide b  |              |                yield |    |    |
|    +------------------------+              |                halt       |    |
|                                            +---------------------------+    |
|                                                         |                   |
|                         W.fromNode (type-checked!)      v                   |
|                                            +---------------------------+    |
|                                            | PushComponent (nodeSig j) |    |
|                                            +---------------------------+    |
+-----------------------------------------------------------------------------+
```

## Design choices and contrast with untyped `PushSystem` and `UC.Machine`

* **Local typed ports only (no global address space, no shared `Msg`)**: each component is written
  solely against its own `PortSig` (`InPort`, `inMsg`, `OutPort`, `outMsg`). It has no `Fin m`
  peer address, no global tape tag, and no access to other components' message types.
* **Direct `ProbComp` handlers instead of `UC.Machine`**: a push component makes no imported
  pull-oracle calls during an activation—all external interaction occurs by returning a typed
  `PushOutcome` or `EnvOutcome` and transferring the token. Storing `handle` directly in `ProbComp`
  therefore avoids the `ProbOracleComp OracleSpec.empty` / `Machine.closeProgram` / `StateT`
  wrapping layer needed by `ReactiveNode` (`CslibFrontier/Crypto/Protocols/UC/Reactive.lean`),
  while `PushComponent.IsBounded` and `EnvComponent.IsBounded` are the closed-`ProbComp`
  counterparts of `Machine.IsBounded` (`CslibFrontier/Crypto/Protocols/UC/Machine.lean`).
* **Static well-typed wiring (no `ControlFunction`, no disallowed-write bounce)**: a static
  `Wiring` assigns each output port to one destination input port carrying the exact same Lean
  message type, with no injectivity requirement—an input port may have zero, one, or multiple
  writers, and a receiver does not observe sender identity unless encoded in its port or payload.
  There is no runtime `ControlFunction` and no refused write. As in `Reactive.lean`, returning
  control to the environment via `EnvDelivery.resume` on `PushOutcome.yield` or `PushOutcome.halt`
  is a library convention, whereas skipping activations of halted non-environment components and
  returning `EnvDelivery.resume` at run time follows [Canetti2020] §3.3.2 ("Deleting ITIs").
* **Role separation & swappable components**: only `EnvComponent envSig` receives `start`/`resume`
  and can `decide (bit : Bool)`. `TypedSystem.replaceNode` swaps one component while keeping `env`,
  `wiring`, and every other component unchanged. Runtime execution and multi-step theorems live in
  `CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`; follow-up phases (`#8377`, `#10521`)
  port the remaining `UC.Push` bridge onto this vocabulary before retiring the legacy untyped
  `PushSystem` files.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.PortSig`, `PortSig.dual`, `PortInput`: local typed input
  and output port families and port-direction duality.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushOutcome`, `PushComponent`, `PushComponent.ofPure`,
  `PushComponent.stateless`, `PushComponent.IsBounded`: non-environment push components, pure
  constructors, and per-activation sampling-call budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.EnvDelivery`, `EnvOutcome`, `EnvComponent`,
  `EnvComponent.ofPure`, `EnvComponent.stateless`, `EnvComponent.IsBounded`: distinguished
  environment component, pure constructors, and sampling-call budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.WireDest`, `WireDest.HitsNodePort`, `WireDest.MatchesToken`,
  `Wiring`, `TypedSystem`, `TypedSystem.replaceNode`: static well-typed wiring and linked systems.
* `Cslib.Crypto.Protocols.UC.TypedPush.ActiveToken`, `ActiveToken.ofDest`, `TraceEntry`,
  `TraceEntry.sender`, `TraceEntry.toToken`, `TraceEntry.WiredTo`, `SchedulerState`,
  `SchedulerState.initial`, `SchedulerState.stepEnv`, `SchedulerState.stepNode`,
  `SchedulerState.TokenWired`: single-token scheduler state, pure transition table, and reachable
  token-wiring invariant.

## Interface lemmas

All theorems in this module are interface lemmas (budget certificates for pure constructors,
record-update equations, single-step monotonicity, and `TraceEntry.toToken` routing soundness);
multi-step execution results live in `CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`:

* `PortSig.dual_dual`: involutivity of `PortSig.dual`.
* `PushComponent.isBounded_ofPure`, `EnvComponent.isBounded_ofPure`: zero-budget certificates for
  deterministic constructors.
* `TypedSystem.replaceNode_self`, `TypedSystem.replaceNode_ne`, `SchedulerState.stepEnv_emit`,
  `SchedulerState.stepEnv_decide`, `SchedulerState.stepNode_emit`, `SchedulerState.stepNode_yield`,
  `SchedulerState.stepNode_halt`: simp equations for system updates and scheduler rows.
* `SchedulerState.halted_subset_stepEnv`, `SchedulerState.halted_subset_stepNode`,
  `SchedulerState.trace_prefix_stepEnv`, `SchedulerState.trace_prefix_stepNode`,
  `SchedulerState.wireLog_prefix_stepEnv`, `SchedulerState.wireLog_prefix_stepNode`: single-step
  monotonicity of `halted`, `trace`, and `wireLog`.
* `TraceEntry.wiredTo_of_toToken_eq`: routing soundness tying `e.toToken W` to `e`'s emitting port
  wire destination in `W`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (JACM pp. 28:23–28:24) and
  §3.3.2, "Deleting ITIs" (JACM p. 28:33): single-token push activation and halted-target skipping
  (this module replaces global addressing and runtime control functions with statically typed
  local ports).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

/-! ### Local typed port signatures -/

/-- Local typed port signature of an interactive push component: named local input ports `InPort`
and output ports `OutPort`, each carrying its own message type. A component written against
`PortSig` is oblivious to peer identities, global addressing, and external wiring. -/
structure PortSig : Type 1 where
  /-- Local input port names. -/
  InPort : Type
  /-- Message type expected on each input port. -/
  inMsg : InPort → Type
  /-- Local output port names. -/
  OutPort : Type
  /-- Message type emitted on each output port. -/
  outMsg : OutPort → Type

/-- A typed message arriving on one local input port of `sig`. -/
abbrev PortInput (sig : PortSig) : Type := Sigma sig.inMsg

/-- Dualize a port signature by swapping `InPort`/`inMsg` with `OutPort`/`outMsg`, allowing
subsystem exit wires to reuse `WireDest extSig.dual subSig`. -/
@[expose] def PortSig.dual (S : PortSig) : PortSig where
  InPort := S.OutPort
  inMsg := S.outMsg
  OutPort := S.InPort
  outMsg := S.inMsg

@[simp, scoped grind =, typed_push_simps]
theorem PortSig.dual_dual (S : PortSig) : S.dual.dual = S := rfl

/-! ### Non-environment components and environment component -/

/-- Outcome of one activation of a non-environment component with port signature `sig`:
emit a typed message on one local output port (transferring the token along the static wire),
yield control back to the environment, or halt permanently (returning control to the environment).
A non-environment component cannot decide the experiment's output bit. -/
inductive PushOutcome (sig : PortSig) : Type where
  /-- Emit `msg` on local output port `port`, routing the token to the statically wired recipient
  (if a wired peer component has halted, the runtime skips it and resumes the environment). -/
  | emit (port : sig.OutPort) (msg : sig.outMsg port)
  /-- End the activation without emitting; control returns to the environment with `resume`. -/
  | yield
  /-- Permanently halt this component and return control to the environment with `resume`. -/
  | halt

/-- A non-environment push component with local port signature `sig`: private state initialized by
a closed probabilistic program `init`, and an activation handler taking a typed `PortInput sig`
and current state to a `PushOutcome sig` and updated state. -/
structure PushComponent (sig : PortSig) : Type 1 where
  /-- Private local state of the component. -/
  State : Type
  /-- Probabilistic initializer for the private state. -/
  init : ProbComp State
  /-- Activation handler on a typed local input and current state. -/
  handle : PortInput sig → State → ProbComp (PushOutcome sig × State)

/-- Construct a deterministic stateful `PushComponent` from an initial state and pure step. -/
@[expose] def PushComponent.ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : PortInput sig → S → PushOutcome sig × S) : PushComponent sig where
  State := S
  init := pure s₀
  handle input s := pure (step input s)

/-- Construct a deterministic stateless `PushComponent` from a pure reaction function. -/
@[expose] def PushComponent.stateless {sig : PortSig}
    (step : PortInput sig → PushOutcome sig) : PushComponent sig :=
  PushComponent.ofPure Unit () fun input s => (step input, s)

/-- Sampling-call budget `t` for a `PushComponent`: `init` and every activation make at most `t`
sampling calls on every execution path (closed-`ProbComp` counterpart of `UC.Machine.IsBounded`). -/
@[expose] def PushComponent.IsBounded {sig : PortSig} (C : PushComponent sig) (t : ℕ) : Prop :=
  C.init.IsQueryBounded t ∧ ∀ input s, (C.handle input s).IsQueryBounded t

/-- Every deterministic component constructed with `PushComponent.ofPure` has call budget `0`. -/
theorem PushComponent.isBounded_ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : PortInput sig → S → PushOutcome sig × S) :
    (PushComponent.ofPure S s₀ step).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Delivery activating the distinguished environment component `Z`. -/
inductive EnvDelivery (sig : PortSig) : Type where
  /-- Initial activation carrying auxiliary input `aux`. -/
  | start (aux : List Bool)
  /-- Typed message arriving on one of the environment's local input ports. -/
  | deliver (input : PortInput sig)
  /-- Return of control after a peer yielded, halted, or was targeted while halted. -/
  | resume

/-- Outcome of one activation of the environment component `Z`: emit a typed message on one local
output port, or terminate the execution with a final output bit `decide bit`. -/
inductive EnvOutcome (sig : PortSig) : Type where
  /-- Emit `msg` on local output port `port`, routing the token to the statically wired recipient
  (if a wired peer component has halted, the runtime skips it and resumes the environment). -/
  | emit (port : sig.OutPort) (msg : sig.outMsg port)
  /-- Terminate the execution with output bit `bit`. -/
  | decide (bit : Bool)

/-- The distinguished environment component `Z` with local port signature `sig`: the sole component
that starts the execution, receives `resume`, and decides the final Boolean outcome. -/
structure EnvComponent (sig : PortSig) : Type 1 where
  /-- Private state of the environment. -/
  State : Type
  /-- Probabilistic initializer for the environment's private state. -/
  init : ProbComp State
  /-- Activation handler on an `EnvDelivery sig` and current state. -/
  handle : EnvDelivery sig → State → ProbComp (EnvOutcome sig × State)

/-- Construct a deterministic stateful `EnvComponent` from an initial state and pure step. -/
@[expose] def EnvComponent.ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : EnvDelivery sig → S → EnvOutcome sig × S) : EnvComponent sig where
  State := S
  init := pure s₀
  handle d s := pure (step d s)

/-- Construct a deterministic stateless `EnvComponent` from a pure reaction function. -/
@[expose] def EnvComponent.stateless {sig : PortSig}
    (step : EnvDelivery sig → EnvOutcome sig) : EnvComponent sig :=
  EnvComponent.ofPure Unit () fun d s => (step d, s)

/-- Sampling-call budget `t` for an `EnvComponent`: `init` and every activation make at most `t`
sampling calls on every execution path. -/
@[expose] def EnvComponent.IsBounded {sig : PortSig} (Z : EnvComponent sig) (t : ℕ) : Prop :=
  Z.init.IsQueryBounded t ∧ ∀ d s, (Z.handle d s).IsQueryBounded t

/-- Every deterministic environment constructed with `EnvComponent.ofPure` has call budget `0`. -/
theorem EnvComponent.isBounded_ofPure {sig : PortSig} (S : Type) (s₀ : S)
    (step : EnvDelivery sig → S → EnvOutcome sig × S) :
    (EnvComponent.ofPure S s₀ step).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-! ### Static well-typed wiring and systems -/

/-- A statically typed destination input port expecting messages of type `M`: either an input port
of the environment (`toEnv`) or an input port of a non-environment component `dst` (`toNode`). The
type-equality proof `h` defaults to `rfl` when the source and destination types match directly. -/
inductive WireDest {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig)
    (M : Type) : Type where
  /-- Route to the environment's input port `port`. -/
  | toEnv (port : envSig.InPort) (h : envSig.inMsg port = M := by rfl)
  /-- Route to component `dst`'s input port `port`. -/
  | toNode (dst : Node) (port : (nodeSig dst).InPort)
      (h : (nodeSig dst).inMsg port = M := by rfl)

namespace WireDest

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig} {M : Type}

/-- Predicate asserting that a destination wire targets component `dst`'s specific input port
`port`. -/
@[expose] def HitsNodePort (dst : Node) (port : (nodeSig dst).InPort) :
    WireDest envSig nodeSig M → Prop
  | .toEnv _ _ => False
  | .toNode dst' port' _ => ∃ h : dst' = dst, h ▸ port' = port

end WireDest

/-- Static, total, type-preserving wiring between the environment `envSig` and the family of
non-environment components `nodeSig`. Every local output port maps to one statically typed input
port (with no injectivity requirement: an input port may have zero, one, or multiple writers);
there is no runtime `ControlFunction` and no disallowed-write bounce. -/
structure Wiring {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- Destination of each environment output port. -/
  fromEnv : (p : envSig.OutPort) → WireDest envSig nodeSig (envSig.outMsg p)
  /-- Destination of each output port of component `i`. -/
  fromNode : (i : Node) → (p : (nodeSig i).OutPort) →
    WireDest envSig nodeSig ((nodeSig i).outMsg p)

/-- A complete typed push system: the environment component, one `PushComponent` per role `i :
Node`, and a static well-typed `Wiring` connecting their local ports. -/
structure TypedSystem {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type 1 where
  /-- The distinguished environment component `Z`. -/
  env : EnvComponent envSig
  /-- The component occupying role `i`. -/
  comp : (i : Node) → PushComponent (nodeSig i)
  /-- The static port wiring. -/
  wiring : Wiring envSig nodeSig

/-- Swap the component at a single role `target` for another component `replacement` with the
exact same local port signature, keeping the environment, wiring, and every other component
unchanged. -/
@[expose] def TypedSystem.replaceNode {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (target : Node)
    (replacement : PushComponent (nodeSig target)) : TypedSystem envSig nodeSig where
  env := S.env
  comp := Function.update S.comp target replacement
  wiring := S.wiring

@[simp, scoped grind =, typed_push_simps]
theorem TypedSystem.replaceNode_self {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (target : Node)
    (replacement : PushComponent (nodeSig target)) :
    (S.replaceNode target replacement).comp target = replacement := by
  simp only [TypedSystem.replaceNode, Function.update_self]

@[simp, scoped grind =, typed_push_simps]
theorem TypedSystem.replaceNode_ne {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) {target other : Node} (h : other ≠ target)
    (replacement : PushComponent (nodeSig target)) :
    (S.replaceNode target replacement).comp other = S.comp other := by
  simp only [TypedSystem.replaceNode, Function.update_of_ne h]

/-! ### Single-token scheduler state and pure transition rules -/

/-- The single activation token currently in flight, holding the exact typed delivery for either
the environment (`env`) or one non-environment component (`node`). Token conservation is enforced
by construction: there is always exactly one `ActiveToken`. -/
inductive ActiveToken {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- The environment holds the token with delivery `delivery`. -/
  | env (delivery : EnvDelivery envSig)
  /-- Component `target` holds the token with typed local input `input`. -/
  | node (target : Node) (input : PortInput (nodeSig target))

namespace ActiveToken

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Construct the next `ActiveToken` from a statically typed wire destination and payload `msg`. -/
@[expose] def ofDest {M : Type} (dest : WireDest envSig nodeSig M) (msg : M) :
    ActiveToken envSig nodeSig :=
  match dest with
  | .toEnv port h => .env (.deliver ⟨port, h.symm ▸ msg⟩)
  | .toNode dst port h => .node dst ⟨port, h.symm ▸ msg⟩

end ActiveToken

/-- Predicate asserting that `dest` targets the same input port as delivery token `tok`
(specifically environment input port `q` for `.env (.deliver ⟨q, _⟩)` or `(dst, q)` for
`.node dst ⟨q, _⟩`; `False` for `.env (.start _)` and `.env .resume`). -/
@[expose] def WireDest.MatchesToken {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}
    {M : Type} (tok : ActiveToken envSig nodeSig) (dest : WireDest envSig nodeSig M) : Prop :=
  match tok with
  | .env (.deliver ⟨q, _⟩) =>
    match dest with
    | .toEnv q' _ => q' = q
    | .toNode _ _ _ => False
  | .node dst ⟨q, _⟩ => dest.HitsNodePort dst q
  | .env _ => False

private theorem WireDest.matchesToken_ofDest {Node : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} {M : Type} (dest : WireDest envSig nodeSig M) (msg : M) :
    dest.MatchesToken (ActiveToken.ofDest dest msg) := by
  cases dest with
  | toEnv _ _ => rfl
  | toNode _ _ _ => exact ⟨rfl, rfl⟩

/-- One statically typed wire emission recorded in `SchedulerState.wireLog`. -/
inductive TraceEntry {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- The environment emitted `msg` on output port `port`. -/
  | fromEnv (port : envSig.OutPort) (msg : envSig.outMsg port)
  /-- Component `src` emitted `msg` on output port `port`. -/
  | fromNode (src : Node) (port : (nodeSig src).OutPort) (msg : (nodeSig src).outMsg port)

namespace TraceEntry

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- The sender of a logged wire emission (`none` for the environment, `some src` for component
`src`). -/
@[expose] def sender : TraceEntry envSig nodeSig → Option Node
  | .fromEnv _ _ => none
  | .fromNode src _ _ => some src

/-- The `ActiveToken` produced by routing a logged emission through static wiring `W`. -/
@[expose] def toToken (W : Wiring envSig nodeSig) :
    TraceEntry envSig nodeSig → ActiveToken envSig nodeSig
  | .fromEnv p msg => ActiveToken.ofDest (W.fromEnv p) msg
  | .fromNode src p msg => ActiveToken.ofDest (W.fromNode src p) msg

/-- Predicate asserting that `e` emitted from a port whose static wire in `W` (`W.fromEnv p` when
`e.sender = none`, or `W.fromNode src p` when `e.sender = some src`) terminates at the exact
destination port addressed by `tok`. -/
@[expose] def WiredTo (W : Wiring envSig nodeSig) (tok : ActiveToken envSig nodeSig) :
    TraceEntry envSig nodeSig → Prop
  | .fromEnv p _ => (W.fromEnv p).MatchesToken tok
  | .fromNode src p _ => (W.fromNode src p).MatchesToken tok

/-- Routing soundness for `TraceEntry.toToken`: whatever `e.toToken W` addresses is the exact
destination port of `e`'s static wire in `W` (and `e.sender` identifies the emitting source). -/
theorem wiredTo_of_toToken_eq (W : Wiring envSig nodeSig)
    {e : TraceEntry envSig nodeSig} {tok : ActiveToken envSig nodeSig}
    (h : e.toToken W = tok) : e.WiredTo W tok := by
  subst h
  cases e with
  | fromEnv p msg => exact WireDest.matchesToken_ofDest (W.fromEnv p) msg
  | fromNode src p msg => exact WireDest.matchesToken_ofDest (W.fromNode src p) msg

end TraceEntry

/-- Scheduler bookkeeping for a single-token typed push execution: the unique active token, the set
of halted non-environment components, the append-only activation trace (`none` = environment,
`some i` = component `i`), the append-only typed wire log, and the environment's final output bit
once it has decided. -/
structure SchedulerState {Node : Type} (envSig : PortSig) (nodeSig : Node → PortSig) : Type where
  /-- The unique activation token currently in flight. -/
  token : ActiveToken envSig nodeSig
  /-- Non-environment components that have halted. -/
  halted : Finset Node
  /-- Append-only sequence of activated roles (`none` = environment, `some i` = component `i`). -/
  trace : List (Option Node)
  /-- Append-only log of emitted typed wire events. -/
  wireLog : List (TraceEntry envSig nodeSig)
  /-- Final Boolean decision once the environment has executed `EnvOutcome.decide`. -/
  output : Option Bool

namespace SchedulerState

variable {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}

/-- Initial scheduler state with auxiliary input `aux`: the environment holds the token with
`EnvDelivery.start aux`, no component is halted, both logs are empty, and no decision exists. -/
@[expose] def initial (aux : List Bool) : SchedulerState envSig nodeSig where
  token := .env (.start aux)
  halted := ∅
  trace := []
  wireLog := []
  output := none

/-- Pure scheduler transition applying an environment outcome under wiring `W`. -/
@[expose] def stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig) :
    EnvOutcome envSig → SchedulerState envSig nodeSig
  | .emit p msg =>
    { ts with
      token := ActiveToken.ofDest (W.fromEnv p) msg
      trace := ts.trace ++ [none]
      wireLog := ts.wireLog ++ [.fromEnv p msg] }
  | .decide b =>
    { ts with
      trace := ts.trace ++ [none]
      output := some b }

/-- Pure scheduler transition applying an outcome of live component `i` under wiring `W`. -/
@[expose] def stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) :
    PushOutcome (nodeSig i) → SchedulerState envSig nodeSig
  | .emit p msg =>
    { ts with
      token := ActiveToken.ofDest (W.fromNode i p) msg
      trace := ts.trace ++ [some i]
      wireLog := ts.wireLog ++ [.fromNode i p msg] }
  | .yield =>
    { ts with
      token := .env .resume
      trace := ts.trace ++ [some i] }
  | .halt =>
    { ts with
      token := .env .resume
      halted := insert i ts.halted
      trace := ts.trace ++ [some i] }

/-- Reachable token-wiring invariant: the unique active token is either the initial `start aux`,
a `resume` returned to the environment (after `yield`, `halt`, or a halted target), or the exact
`ActiveToken` produced by routing the most recent logged emission `ts.wireLog.getLast?` through
static wiring `W`. -/
@[expose] def TokenWired (W : Wiring envSig nodeSig) (aux : List Bool)
    (ts : SchedulerState envSig nodeSig) : Prop :=
  ts.token = .env (.start aux) ∨
    ts.token = .env .resume ∨
    ∃ e, ts.wireLog.getLast? = some e ∧ ts.token = e.toToken W

@[simp, scoped grind =, typed_push_simps]
theorem stepEnv_emit (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (p : envSig.OutPort) (msg : envSig.outMsg p) :
    ts.stepEnv W (.emit p msg) =
      { ts with
        token := ActiveToken.ofDest (W.fromEnv p) msg
        trace := ts.trace ++ [none]
        wireLog := ts.wireLog ++ [.fromEnv p msg] } := rfl

@[simp, scoped grind =, typed_push_simps]
theorem stepEnv_decide (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (b : Bool) :
    ts.stepEnv W (.decide b) = { ts with trace := ts.trace ++ [none], output := some b } := rfl

@[simp, scoped grind =, typed_push_simps]
theorem stepNode_emit [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (p : (nodeSig i).OutPort)
    (msg : (nodeSig i).outMsg p) :
    ts.stepNode W i (.emit p msg) =
      { ts with
        token := ActiveToken.ofDest (W.fromNode i p) msg
        trace := ts.trace ++ [some i]
        wireLog := ts.wireLog ++ [.fromNode i p msg] } := rfl

@[simp, scoped grind =, typed_push_simps]
theorem stepNode_yield [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) :
    ts.stepNode W i .yield = { ts with token := .env .resume, trace := ts.trace ++ [some i] } :=
  rfl

@[simp, scoped grind =, typed_push_simps]
theorem stepNode_halt [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) :
    ts.stepNode W i .halt =
      { ts with
        token := .env .resume
        halted := insert i ts.halted
        trace := ts.trace ++ [some i] } := rfl

/-- `stepEnv` never modifies the set of halted components. -/
theorem halted_subset_stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (out : EnvOutcome envSig) : ts.halted ⊆ (ts.stepEnv W out).halted := by
  cases out <;> exact Finset.Subset.refl _

/-- `stepNode` never removes a component from `halted`. -/
theorem halted_subset_stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (out : PushOutcome (nodeSig i)) :
    ts.halted ⊆ (ts.stepNode W i out).halted := by
  cases out <;> first | exact Finset.Subset.refl _ | exact Finset.subset_insert i ts.halted

/-- `stepEnv` only appends to `trace`. -/
theorem trace_prefix_stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (out : EnvOutcome envSig) : ts.trace <+: (ts.stepEnv W out).trace := by
  cases out <;> exact List.prefix_append _ _

/-- `stepNode` only appends to `trace`. -/
theorem trace_prefix_stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (out : PushOutcome (nodeSig i)) :
    ts.trace <+: (ts.stepNode W i out).trace := by
  cases out <;> exact List.prefix_append _ _

/-- `stepEnv` only appends to `wireLog`. -/
theorem wireLog_prefix_stepEnv (W : Wiring envSig nodeSig) (ts : SchedulerState envSig nodeSig)
    (out : EnvOutcome envSig) : ts.wireLog <+: (ts.stepEnv W out).wireLog := by
  cases out <;> first | exact List.prefix_append _ _ | exact List.prefix_rfl

/-- `stepNode` only appends to `wireLog`. -/
theorem wireLog_prefix_stepNode [DecidableEq Node] (W : Wiring envSig nodeSig) (i : Node)
    (ts : SchedulerState envSig nodeSig) (out : PushOutcome (nodeSig i)) :
    ts.wireLog <+: (ts.stepNode W i out).wireLog := by
  cases out <;> first | exact List.prefix_append _ _ | exact List.prefix_rfl

end SchedulerState

end Cslib.Crypto.Protocols.UC.TypedPush
