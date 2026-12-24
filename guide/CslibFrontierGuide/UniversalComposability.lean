/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
import VersoManual
import CslibFrontier.Crypto.Protocols.UC.Adaptive
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGORO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.StolenVerifier
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.JointState
import CslibFrontier.Languages.Probabilistic.SupportEval

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Universal Composability" =>
%%%
tag := "universal-composability"
%%%

Standalone security definitions—such as IND-CPA or IND-CCA encryption from the previous chapter,
or EUF-CMA signatures—fix a single game against one isolated adversary. Real cryptographic
protocols do not run in isolation: they run alongside unrelated sessions, share setups, interact
with other protocols as subroutines, and see adversarial schedules interleaved between their own
steps. _Universal Composability_ (UC) models security against an arbitrary interactive environment
and guarantees that once a protocol realizes an ideal specification, substituting the protocol for
that specification inside a larger hybrid protocol preserves security.

In `cslib-frontier`, the UC stack connects the interactive machine algebra to the strict
polynomial-time Turing-machine layer through three cleanly separated formalized tiers—statistical
call-bounded UC (`Realizes` / `Emulates`), global-setup GUC (`GlobalSetup` / `GRealizes` /
`GlobalPort.AuthEmulatesWithin`), and uniform strict-PPT computational UC
(`Computational.EmulatesOn`) over explicit bit-string word interfaces—set alongside Canetti's
interactive Turing machine (ITM) model as an external reference. None of the formalized tiers is
proved equivalent to Canetti's ITM model in either direction, and neither the call-bounded
statistical/GUC layers nor the strict-PPT layer is proved to imply the other.

```
import CslibFrontier.Crypto.Protocols.UC.Adaptive
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGORO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.StolenVerifier
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.JointState
import CslibFrontier.Languages.Probabilistic.SupportEval

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.UC.APAKE Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open Turing.MultiTapeTM
open scoped NNReal
```

```lean -show
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.UC.APAKE Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open Turing.MultiTapeTM
open scoped NNReal
```

# Why Universal Composability?
%%%
tag := "uc-why"
%%%

In a stand-alone game, the challenger fixes the order of operations and exposes a fixed oracle API.
When a protocol runs as a component inside a larger system, its caller is an interactive program—an
{name}`Environment` `Z`—that feeds honest party inputs, drives network scheduling through an
{name}`Adversary` `A`, observes outputs as they arrive, and outputs a final decision bit.

UC security asks for an _ideal-world_ specification—an {name}`IdealFunctionality` `F`—that achieves
the task by definition, together with an emulation guarantee: for every real-world adversary `A`,
there exists an ideal-world simulator `S` such that no bounded environment `Z` can distinguish
interacting with `(π, A)` from interacting with `(F.toProtocol, S)` except with
{name}`Negligible` distinguishing {name}`advantage`.

```
  REAL WORLD                              IDEAL WORLD
  +----------+   party I/O   +---+        +----------+   party I/O   +---+
  |Protocol π| <===========> |   |        | Ideal F  | <===========> |   |
  +----------+               | Z |        +----------+               | Z |
       ^                     |   |             ^                     |   |
       | routed net          +---+             | routed net          +---+
       v                       ^               v                       ^
  +----------+   adv I/O       |          +----------+   adv I/O       |
  |Adversary | <---------------+          |Simulator | <---------------+
  |    A     |                            |    S     |
  +----------+                            +----------+
```

Why insist on such a demanding simulator condition? Because UC emulation is _modular_: once `π`
realizes `F`, and an outer {name}`HybridProtocol` `ρ` realizes `G` while calling `F` as an oracle,
composition replaces `F` inside `ρ` by `π` without reproving the outer protocol's security from
scratch.

That requirement is genuinely strong—stronger than stand-alone hiding and binding. A classical
example is bit commitment. In the plain model (without trusted setup such as a common reference
string or random oracle), {name}`not_realizes_fcom` and
{name}`not_realizes_fcom_of_perfectlyComplete` prove a special case of the Canetti–Fischlin
impossibility theorem for {name}`fcom`: no plain-model scheme with one commitment message, one
opening message, polynomial-call-bounded verification, and nontrivial completeness
(`acceptProb κ false + acceptProb κ true` eventually at least `1 + c` for some `c > 0`;
{name}`not_realizes_fcom_of_perfectlyComplete` specializes this to perfectly complete schemes)
realizes {name}`fcom` in the call-bounded sense of {name}`Realizes`, because a simulator that must
both extract from a corrupted committer and equivocate to a corrupted receiver could be turned
against binding (the computational UC impossibility case remains open). Seeing why `fcom` is
impossible in the plain model—and later in *Computational Strict-PPT UC* below how adding a local
random oracle (`froDyadic`) bypasses the obstruction—motivates every piece of the UC machinery.

# Interactive Machines, Protocols, and Ideal Functionalities
%%%
tag := "uc-machines-and-functionalities"
%%%

Every interactive component in `Cslib.Crypto.Protocols.UC` is built from {name}`Machine`: a
stateful probabilistic oracle transducer parameterized by an internal oracle signature `I` and an
external handler signature `E`. A machine holds a `State : Type`, an initialization program
`init : ProbComp State`, and a stateful handler
`handle : (q : ιE) → StateT State (ProbOracleComp I) (E q)`. Two machines compose vertically along
matching ports via {name}`Machine.comp`, and a machine closes against an interactive tester via
{name}`Machine.link`.

From {name}`Machine`, the UC execution layer defines the standard participant roles for an
`n`-party protocol with honest input type `In`, honest output type `Out`, network query/reply types
`NetQ`/`NetR`, and adversarial control port `AdvQ`/`AdvR`:

* {name}`Protocol`: for each security parameter `κ : ℕ` and static corruption set
  `C : Finset (Fin n)`, a closed-oracle machine implementing {name}`protocolSpec`
  `n In Out NetQ NetR` (a disjoint sum of {name}`partySpec` for `(i, x) : Fin n × In` returning
  `Option Out` and {name}`netSpec` for network queries `NetQ → NetR`).
* {name}`IdealFunctionality`: an idealized trusted party with
  `init : ℕ → Finset (Fin n) → ProbComp State`,
  `onInput : Fin n → In → StateT State ProbComp (Option Out)`, and
  `onBackdoor : BackQ → StateT State ProbComp BackR`, embedded as a protocol via
  {name}`IdealFunctionality.toProtocol`.
* {name}`Adversary` and {name}`ExecAdversary`: an {name}`Adversary` is a machine parameterized by
  generic internal network port types `NetQ`/`NetR` and external port `AdvQ → AdvR` exposed to the
  environment; {name}`ExecAdversary` specializes `NetQ`/`NetR` to the routed network
  {name}`RoutedNetQ` / {name}`RoutedNetR` (which redirects party I/O for corrupted parties `i ∈ C`
  to the adversary via {name}`corruptRouter`).
* {name}`Environment`: a finite oracle program
  `ℕ → List Bool → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool` given security parameter `κ`
  and auxiliary input `z : List Bool`, executed against the linked protocol and adversary via
  {name}`exec`.

Note an important property of static corruptions in this representation: {name}`corruptRouter` only
redirects party-port I/O for `i ∈ C`. Key exposure or Byzantine control exists only where `π κ C`
or `F.init κ C` explicitly branch on `C`. Because a monolithic {name}`Protocol` is a single
{name}`Machine`, Lean types do not prevent one party's handler from reading another party's state;
inter-party state isolation must be verified inside each `π`.

A second crucial architectural choice separates this library's execution semantics from Canetti's
textbook ITM model: *every activation here is synchronous and pull-based*. In textbook ITMs, a party
or functionality can proactively write a message to a subroutine output tape and transfer activation
directly. In {name}`exec`, only {name}`Environment` `Z` initiates steps: calling `(i, x)`
immediately runs the party handler and returns `Option Out` (often `none` while a message is still
in flight), while the adversary drives delivery and inspects permitted leakage by issuing explicit
scheduling or polling queries on `BackQ` / `NetQ`. (Separately, `TypedPush.TypedSystem` and
`TypedPush.ucTypedPushSystem` in `CslibFrontier/Crypto/Protocols/UC/TypedPush/` provide a
statically typed, local-port, fuel-bounded single-token push engine matching `exec` for the
three-role embedding of `Z`, `A`, and the monolithic protocol via `eval_exec_ucTypedPushSystem`
under suitable query and fuel bounds.) Keeping the core activation order
pull-driven makes every execution an algebraic `ProbComp Bool` tree with zero asynchronous
scheduling ambiguity, at the cost that interactive protocols must be written in polling style and
no automatic equivalence to Canetti's push ITM scheduling is claimed.

Consider the authenticated single-message channel {name}`fauth`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Channel`), which models one authenticated
transmission from party `0` to party `1` for messages satisfying a length/domain predicate
`dom : ℕ → List Bool → Bool`:

```
  +----------------------------------------------------------------------+
  | Functionality fauth(dom)                          State: AuthState   |
  |                                                                      |
  | 1. onInput 0 (.send w): if dom κ w and slot empty, store msg := w;   |
  |                         return none.                                 |
  | 2. onBackdoor .leak:    return current stored message (leakage!).    |
  | 3. onBackdoor .release: if a message is stored, set released := true |
  | 4. onInput 1 .recv:     if released, return some msg; else none.     |
  +----------------------------------------------------------------------+
```

Notice the two-phase pull rhythm in Lean: party `0` deposits `w` and gets `none`; `.release` has no
effect until a message is stored; and party `1`'s `.recv` polls `none` until the adversary calls
`.release`, after which `.recv` returns `some w`:

```lean
example (κ : ℕ) (w : List Bool) :
    ((fauth fun _ _ => true).onInput 0 (.send w)).run
        ({ secParam := κ } : AuthState) =
      pure (none,
        ({ secParam := κ, slot := { msg := some w } } : AuthState)) :=
  rfl

example (κ : ℕ) (w : List Bool) (dom : ℕ → List Bool → Bool) :
    ((fauth dom).onInput 1 .recv).run
        ({ secParam := κ, slot := { msg := some w } } : AuthState) =
      pure (none,
        ({ secParam := κ, slot := { msg := some w } } : AuthState)) ∧
    ((fauth dom).onInput 1 .recv).run
        ({ secParam := κ,
           slot := { msg := some w, released := true } } : AuthState) =
      pure (some w,
        ({ secParam := κ,
           slot := { msg := some w, released := true } } : AuthState)) :=
  ⟨rfl, rfl⟩
```

Other core functionalities in `CslibFrontier.Crypto.Protocols.UC.Functionality` follow the same
clean state-machine discipline: {name}`fsmt` (secure message transmission, hiding plaintext and
showing the adversary only the flags `submitted`, `live` and `receiverActive`), {name}`fke` (ideal
key exchange), {name}`fcom` / {name}`fcomVal` (ideal bit and value commitment), {name}`fsig` (ideal
signatures), and {name}`froDyadic` (a local programmable random oracle).

# Emulation, the Dummy Adversary, and Universal Composition
%%%
tag := "uc-emulation-and-composition"
%%%

`cslib-frontier` formalizes three UC security tiers—statistical call-bounded UC, global-setup GUC,
and uniform strict-PPT computational UC—against Canetti's textbook ITM model as the reference
baseline:

* *Call-bounded statistical UC* ({name}`EmulatesWithin`, {name}`RealizesWithin`, {name}`Emulates`,
  {name}`Realizes`): budgets ({name}`Protocol.PolyBounded`, {name}`Adversary.PolyBounded`,
  {name}`Environment.PolyBounded`) bound `IsQueryBounded` counts—where each oracle call and each
  private `ProbComp.unifFin` draw counts as `1` call (rather than raw fair coin flips)—per
  activation or globally, while leaving local computation, state size, and message lengths unbounded
  for adversaries, environments, and simulators alike. This layer gives a weaker security guarantee
  than Canetti's Section 4.4 statistical UC (because the simulator is computationally
  unbounded—i.e., more powerful—rather than PPT), and lets us prove structural theorems without
  bit-string Turing-machine encodings.
* *Global-setup GUC* ({name}`GlobalSetup`, {name}`GlobalExec`, {name}`GRealizes`,
  {name}`GlobalPort.AuthEmulatesWithin`, {name}`gRO`, {name}`ObservableRO.obsResource`): extends
  call-bounded UC with a shared non-programmable setup oracle directly queryable by all parties, the
  adversary/simulator, and the environment `Z` simultaneously (with optional authenticated/observable
  logging via `ObservableRO.obsResource` or session-authenticated global ports).
* *Uniform strict-PPT computational UC* ({name}`Computational.EmulatesOn`): the adversary, the
  simulator, and the environment carry explicit multi-tape Turing-machine certificates
  ({name}`Adversary.IsPPT`, {name}`Environment.IsPPT`) over bit-string {name}`WordPort` encodings,
  and the auxiliary input is drawn by a strict-PPT sampler. The running time of the protocol itself
  ({name}`Protocol.IsPPT`) is a separate statement and is not part of
  {name}`Computational.EmulatesOn` (developed in *Computational Strict-PPT UC* below).

## Model-Boundary Table
%%%
tag := "uc-model-boundaries"
%%%

The table below summarizes the exact assumptions, proved composition scope, and open equivalence
boundaries across all four tiers:

```
+-----------------------+------------------------+----------------------------+
| Tier / Predicate      | Participant Bounds     | Setup, Corruption & Scope  |
+-----------------------+------------------------+----------------------------+
| 1. Statistical UC     | PolyBounded call/draw  | Local setups (compose,     |
| Realizes / Emulates   | counts only; local     | composeHetFamily, multi,   |
| RealizesWithin        | compute unbounded for  | depth-1 composeDyn);       |
|                       | A, S, Z; arbitrary z   | static C (+ snapshot       |
|                       |                        | AdaptiveEmulates); dummy   |
|                       |                        | equiv & joint-state comp.  |
+-----------------------+------------------------+----------------------------+
| 2. Global-setup GUC   | PolyBounded call/draw  | Shared non-programmable    |
| GlobalSetup/GlobalExec| counts; A, S, Z, and   | GlobalSetup (gRO,          |
| GRealizes             | parties all query G    | ObservableRO.obsResource); |
| AuthEmulatesWithin    | directly               | static C; GRealizes.compose|
|                       |                        | & non-prog. separations.   |
+-----------------------+------------------------+----------------------------+
| 3. Strict-PPT UC      | Uniform multi-tape TM  | Local setups over total    |
| Computational.        | IsPPT for A, S, Z      | WordPort codecs; static C; |
| EmulatesOn            | (Protocol.IsPPT sep.); | profile reply caps         |
| (over WordInterface)  | PPT aux sampler        | (AdversaryCap/ProtocolCap) |
|                       |                        | & single-child comp.       |
+-----------------------+------------------------+----------------------------+
| 4. Canetti ITM Model  | PPT push-activated     | Unbounded dynamic ITIs,    |
| [Canetti2020]         | ITMs (A, S, Z, pi);    | push scheduling, adaptive  |
| (external reference)  | non-uniform advice z   | worktape corruptions,      |
|                       |                        | general dummy-adv equiv.   |
+-----------------------+------------------------+----------------------------+
```

Keep four open equivalence gaps in view when reading theorems across tiers:

1. *Pull vs. push scheduling:* Tiers 1–3 use synchronous pull-based activation (`exec` /
   `GlobalExec`) rather than push-activated ITMs; no equivalence to Canetti's ITM execution is
   proved in either direction.
2. *Call-bounded vs. strict-PPT:* Neither Tier 1/2 (`Realizes` / `GRealizes`) nor Tier 3
   (`Computational.EmulatesOn`) is proved to imply the other, because Tiers 1–2 give both `Z` and
   the simulator `S` unbounded local computation.
3. *Session dynamics & adaptive worktapes:* Dynamic multi-session PPT composition, arbitrary-depth
   ITI spawning, and Canetti §7.1.1 write-once PPT adaptive worktapes remain open.
4. *Uniform samplers & profile caps:* Tier 3 models uniform strict-PPT auxiliary-input samplers (not
   non-uniform advice) and currently requires explicit `AdversaryCap` / `ProtocolCap` profile
   hypotheses for simulator composition and computational reductions.

## Sanity Check: Catching a Trivial Protocol Break
%%%
tag := "uc-negative-sanity-check"
%%%

Before relying on a security definition, it is worth checking that it is non-vacuous and catches an
obvious protocol bug with maximum distinguishing advantage. Consider a two-party channel protocol
`leakyChannelProto` that stores sender `0`'s plaintext and hands it straight back on every network
query, paired with a two-query environment `leakyEnv` that feeds the auxiliary input `z` to sender
`0`, queries the dummy adversary, and outputs `true` iff `z` comes back in the clear.

In the real world with `C = ∅`, `leakyEnv` outputs `true` with probability `1`. In the ideal world
against {name}`fsmt`, every network query sees only the message-free flags of {name}`SmtStatus`
(`submitted`, `live`, `receiverActive`), so any simulator `S`'s reply distribution is independent of
`z` and has finite support as a closed `ProbComp`. Because `List Bool` is infinite, every simulator
`S` and every security parameter `κ` admit an input `z` on which `S` outputs `z` with probability
`0`, yielding *exact* distinguishing advantage `1` and proving `¬ Realizes leakyChannelProto (fsmt
(fun _ _ => true))`:

```lean -show
private def stripSmtMsg (s : SmtState) : SmtState :=
  { s with msg := s.msg.map fun _ => [] }

private def leakyReplyProg (z : List Bool) :
    ProbOracleComp
      (execSpec 2 SmtInput (List Bool)
        (RoutedNetQ 2 SmtInput Unit)
        (RoutedNetR (List Bool) (Option (List Bool))))
      (RoutedNetR (List Bool) (Option (List Bool))) := do
  let _ ← queryParty 0 (.send z)
  queryAdv (.inr ())

private theorem stripSmtMsg_net_step (κ : ℕ)
    (q : RoutedNetQ 2 SmtInput SmtBackdoor) (s : SmtState) :
    ((corruptRouter (∅ : Finset (Fin 2))
        ((fsmt (fun _ _ => true)).toProtocol κ ∅)).handle (.inr q)).run
        (stripSmtMsg s) =
      Prod.map _root_.id stripSmtMsg <$>
        ((corruptRouter (∅ : Finset (Fin 2))
          ((fsmt (fun _ _ => true)).toProtocol κ ∅)).handle (.inr q)).run s :=
  by
  rcases q with ⟨i, x⟩ | bq
  · simp only [corruptRouter, routeNet, Finset.notMem_empty, ↓reduceIte]
    erw [StateT.run_pure, StateT.run_pure, map_pure]
    rfl
  · cases bq <;> (
      dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol,
        fsmt, SmtState.backdoor, stripSmtMsg]
      rw [StateT.run_map, StateT.run_map]
      simp [StateT.run, ProbOracleComp.sample_pure]
      try split_ifs
      all_goals simp [stripSmtMsg])

private theorem ideal_leakyReply_indep (κ : ℕ) (z : List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput Unit)
      (RoutedNetR (List Bool) (Option (List Bool)))) :
    ((execMachine (fsmt (fun _ _ => true)).toProtocol S κ ∅).run
        (leakyReplyProg z)).eval =
      ((execMachine (fsmt (fun _ _ => true)).toProtocol S κ ∅).run
        (leakyReplyProg [])).eval := by
  let M := execMachine (fsmt (fun _ _ => true)).toProtocol S κ ∅
  let R := corruptRouter (∅ : Finset (Fin 2))
    ((fsmt (fun _ _ => true)).toProtocol κ ∅)
  let RNet : Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 SmtInput SmtBackdoor)
        (RoutedNetR (List Bool) SmtStatus)) :=
    { State := SmtState
      init := pure { secParam := κ }
      handle := fun q => R.handle (.inr q) }
  let mkS : (S κ ∅).State → SmtState → M.State := fun sA sP => (sA, sP)
  have hstep : ∀ w : List Bool, ∀ sA : (S κ ∅).State,
      Prod.fst <$> M.runFrom (leakyReplyProg w) (mkS sA { secParam := κ }) =
      (fun p => p.1.1) <$>
        R.runFrom (liftNet (((S κ ∅).handle (.inr ())).run sA))
          { secParam := κ, msg := some w } := by
    intro w sA
    have h1 : (M.handle (.inl (0, .send w))).run (mkS sA { secParam := κ }) =
        pure (none, mkS sA { secParam := κ, msg := some w }) := by
      have h := execMachine_handle_inl_of_notMem
        (fsmt (fun _ _ => true)).toProtocol S κ ∅ (Finset.notMem_empty 0)
        (.send w) (mkS sA { secParam := κ })
      refine h.trans ?_
      dsimp only [mkS]
      simp [IdealFunctionality.toProtocol, fsmt, SmtState.input, StateT.run,
        ProbOracleComp.sample_pure]
      rfl
    change Prod.fst <$> M.runFrom
      (queryParty 0 (.send w) >>= fun _ => queryAdv (.inr ()))
      (mkS sA { secParam := κ }) = _
    rw [Machine.runFrom_bind, Machine.runFrom_query, h1, pure_bind,
      Machine.runFrom_query]
    change Prod.fst <$> ((fun (((r, sA'), sP)) => (r, mkS sA' sP)) <$>
      R.runFrom (liftNet (((S κ ∅).handle (.inr ())).run sA))
        { secParam := κ, msg := some w }) = _
    rw [Functor.map_map]
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have hinit : M.init.eval =
      (S κ ∅).init.eval.map (fun sA => mkS sA { secParam := κ }) := by
    simp [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fsmt, mkS]
  rw [hinit, PMF.bind_map, PMF.bind_map]
  congr 1; funext sA
  dsimp only [Function.comp_def]
  rw [← Machine.closeEval_map, ← Machine.closeEval_map, hstep z sA, hstep [] sA]
  have hmap := runFrom_liftNet_map_state R RNet stripSmtMsg
    (stripSmtMsg_net_step κ) (((S κ ∅).handle (.inr ())).run sA)
    { secParam := κ, msg := some z }
  have hstrip : stripSmtMsg { secParam := κ, msg := some z } =
      { secParam := κ, msg := some [] } := rfl
  rw [hstrip] at hmap
  have hnet : RNet.runFrom (((S κ ∅).handle (.inr ())).run sA)
      { secParam := κ, msg := some z } =
      R.runFrom (liftNet (((S κ ∅).handle (.inr ())).run sA))
        { secParam := κ, msg := some z } := by
    simp only [Machine.runFrom, liftNet, Machine.liftRightProgram,
      OracleComp.interpret_interpret]
    congr 2; funext q
    rcases q with k | q <;> (
      simp [OracleComp.sumHandler, ProbOracleComp.query, Machine.handler, RNet]
      rfl)
  erw [hmap, hnet, Functor.map_map]
  rfl
```

```lean
/-- A trivially leaking channel: sender `0` stores its message, and the
network port returns the stored plaintext directly. -/
def leakyChannelProto :
    Protocol 2 SmtInput (List Bool) Unit (Option (List Bool)) :=
  fun _ _ =>
    { State := Option (List Bool)
      init := pure none
      handle
        | .inl (0, .send m) => fun s => pure (none, s.or (some m))
        | .inl _ => pure none
        | .inr () => fun s => pure (s, s) }

/-- Two-query distinguishing environment: sender `0` submits `z`, then the
environment polls the dummy adversary and checks whether `z` leaked. -/
def leakyEnv :
    Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput Unit)
      (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ z => do
    let _ ← queryParty 0 (.send z)
    let r ← queryAdv (.inr ())
    return decide (r = .inr (some z))

/-- Against `fsmt`, every simulator `S` suffers exact advantage `1` on
some input `z : List Bool` against `leakyChannelProto`. -/
theorem leakyChannelProto_advantage_eq_one
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput Unit)
      (RoutedNetR (List Bool) (Option (List Bool)))) (κ : ℕ) :
    ∃ z : List Bool,
      advantage leakyChannelProto (fsmt (fun _ _ => true)).toProtocol
        (dummyAdversary 2 _ _) S ∅ leakyEnv κ z = 1 := by
  let pIdeal :=
    (execMachine (fsmt (fun _ _ => true)).toProtocol S κ ∅).run
      (leakyReplyProg [])
  have hfin := ProbComp.eval_support_finite pIdeal
  let f : ℕ → RoutedNetR (List Bool) (Option (List Bool)) :=
    fun n => .inr (some (List.replicate n false))
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun
      | Sum.inr (some l) => l.length
      | _ => 0) hab
    simpa [f] using h
  have hnot : ¬ Set.range f ⊆ pIdeal.eval.support :=
    fun hsub => Set.infinite_range_of_injective hinj (hfin.subset hsub)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.not_subset.mp hnot
  refine ⟨List.replicate n false, ?_⟩
  have hzero : pIdeal.eval (f n) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hn
  have hreal :
      (exec leakyChannelProto (dummyAdversary 2 _ _) ∅ leakyEnv κ
        (List.replicate n false)).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    let C0 := corruptRouter (∅ : Finset (Fin 2)) (leakyChannelProto κ ∅)
    let s0 : C0.State := none
    have hinit : C0.init.eval = PMF.pure s0 := by
      simp [C0, s0, corruptRouter, leakyChannelProto]
    change (C0.init.eval.bind fun s =>
      (Machine.closeEval
        (C0.runFrom (leakyEnv κ (List.replicate n false)) s)).map Prod.fst) =
      PMF.pure true
    rw [hinit, PMF.pure_bind]
    simp only [C0, s0, leakyEnv, queryParty, queryAdv, Machine.runFrom_bind,
      Machine.runFrom_query, corruptRouter, routeNet, leakyChannelProto,
      Finset.notMem_empty, ↓reduceIte, StateT.run_map]
    simp [StateT.run]
  have hideal :
      (exec (fsmt (fun _ _ => true)).toProtocol S ∅ leakyEnv κ
        (List.replicate n false)).eval true = 0 := by
    have heq :
        (exec (fsmt (fun _ _ => true)).toProtocol S ∅ leakyEnv κ
          (List.replicate n false)).eval =
        pIdeal.eval.map (fun r => decide (r = f n)) := by
      have hprog :
          leakyEnv κ (List.replicate n false) =
          (fun r => decide (r = f n)) <$>
            leakyReplyProg (List.replicate n false) := by
        simp [leakyEnv, leakyReplyProg, f, bind_pure_comp, map_bind]
      let MI := execMachine (fsmt (fun _ _ => true)).toProtocol S κ ∅
      change (MI.run (leakyEnv κ (List.replicate n false))).eval = _
      rw [hprog, Machine.eval_run_eq_bind_closeEval]
      have hstep :
          (MI.init.eval.bind fun s =>
            (Machine.closeEval (MI.runFrom
              ((fun r => decide (r = f n)) <$>
                leakyReplyProg (List.replicate n false)) s)).map Prod.fst) =
          (MI.init.eval.bind fun s =>
            (Machine.closeEval (MI.runFrom
              (leakyReplyProg (List.replicate n false)) s)).map Prod.fst).map
            (fun r => decide (r = f n)) := by
        rw [PMF.map_bind]
        congr 1; funext s
        rw [Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp,
          PMF.map_comp]
        rfl
      rw [hstep, ← Machine.eval_run_eq_bind_closeEval]
      exact congrArg (PMF.map _) (ideal_leakyReply_indep κ _ S)
    rw [heq, PMF.map_apply]
    simp [hzero]
  rw [advantage, hreal, Game.advantage, Game.succProbability,
    Game.succProbability, hideal]
  simp

/-- `leakyChannelProto` fails call-bounded UC realization of `fsmt`. -/
theorem not_realizes_leakyChannelProto_fsmt :
    ¬ Realizes leakyChannelProto (fsmt (fun _ _ => true)) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (Polynomial.C 2)
  have hZ : leakyEnv.PolyBounded (Polynomial.C 2) := fun κ _ => by
    rw [Polynomial.eval_C]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr _)).bind (m := 1) fun _ => ?_).mono (by omega)
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr _)).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 1 zero_lt_one
  obtain ⟨z, hz⟩ := leakyChannelProto_advantage_eq_one S m
  have h1 : (1 : ℝ≥0) ≤ ν m := hz ▸ hadv ∅ leakyEnv hZ m z
  exact not_lt_of_ge h1 (by simpa using hm m le_rfl)
```

With {name}`Realizes` validated against both trivial leaks and classical impossibility barriers, the
plain-model commitment impossibility from the opening section is a single line:

```lean
example (CommitMsg OpenMsg : Type) [DecidableEq CommitMsg]
    [DecidableEq OpenMsg] (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (pV : Polynomial ℕ)
    (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (hc : scheme.PerfectlyComplete) :
    ¬ Realizes scheme.toProtocol fcom :=
  not_realizes_fcom_of_perfectlyComplete hV hc
```

In the call-bounded setting, quantifying over _every_ adversary `A` seems daunting until we notice
that an adversary can always be absorbed into the environment. The {name}`dummyAdversary` simply
forwards every query between `Z` and the routed network. Given a simulator `S_D` built specifically
against {name}`dummyAdversary`, wrapping any general adversary `A` behind `S_D` via {name}`compSim`
`S_D A` yields an exact execution equivalence against {name}`absorbAdversary` `C A Z`
({name}`exec_compSim` and {name}`exec_eq_exec_dummy`). Consequently, call-bounded black-box UC
emulation is equivalent to {name}`EmulatesDummy`—simulating the dummy adversary alone:

```lean
example {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) :
    Emulates π φ ↔ EmulatesDummy π φ :=
  emulates_iff_emulatesDummy π φ
```

In the strict-PPT layer this absorption is not free. Linking a PPT adversary into a PPT environment
needs a polynomial cap on the replies ({name}`Computational.AdversaryCap`); without one, the
linked environment can fail {name}`Environment.IsPPT` (witnessed by
`link_without_isReplyBounded_not_isPPT` in the test suite), and there is no general computational
dummy-adversary equivalence theorem. That is why the computational profiles below carry such caps.

Once protocols compose, modular proofs split into two independent obligations. Given a
{name}`HybridProtocol` `ρ` that makes internal calls on a subroutine party port, {name}`compose`
`ρ σ` wires `ρ` to a sub-protocol `σ` while exposing both `ρ`'s network port and `σ`'s routed
network port (`corruptRouter` applies the same corruption set `C` to both). A simulator `S_D` for
`π` against `φ` lifts mechanically to {name}`hybridSim` `S_D` by forwarding `ρ`'s traffic and
letting {name}`absorbHybrid` move `ρ` into the environment. In the call-bounded layer,
{name}`Realizes.compose` replaces `F` with any protocol `π` realizing `F`, and
{name}`Realizes.compose_trans` chains the realization through an outer ideal functionality `G`:

```lean
example {n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR GQ GR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (G : IdealFunctionality n In Out GQ GR)
    (pρ : Polynomial ℕ) (hρ : ρ.PolyBounded pρ) (hπ : Realizes π F)
    (hρG : Realizes (compose ρ F.toProtocol) G) :
    Realizes (compose ρ π) G :=
  hπ.compose_trans hρ hρG
```

The call-bounded layer also covers a fixed number of sessions (`composeMulti` / `composeFamily`) and
depth-1 lazy dynamic sessions (`composeDyn`). For computational strict-PPT security,
{name}`Computational.oneChild_of_emulates` and {name}`Computational.oneChildWitness` provide a
conditional single-child replacement rule once the outer profile's resource-preservation and
reply-cap obligations are discharged (nested dynamic sub-sessions and multi-session PPT composition
remain open).

# A Complete Worked Proof: One-Time-Pad Secure Channel
%%%
tag := "uc-otp-secure-channel"
%%%

To see UC simulation work end-to-end on a concrete protocol, consider realizing secure message
transmission {name}`fsmt` in the heterogeneous ({name}`fke`, {name}`fauth`)-hybrid model, where
{name}`padProtocol` calls {name}`fke` as subroutine session `0` and {name}`fauth` as subroutine
session `1`, composed via {name}`composeHetFamily` into {name}`padHybridProtocol`. A {name}`PadScheme` `P` supplies a key
generator `P.keyGen`, a key/message domain `P.keyDom`/`P.msgDom`, a dummy ciphertext distribution
`P.ctGen`, and functions `mask`, `unmask`, and `unkey` satisfying `P.mask κ (P.unkey κ c m) m = c`
for valid `c` and `m`, together with perfect secrecy in the form a simulator needs: for a valid
`m`, a fresh key together with its ciphertext `(k, P.mask κ k m)` has the same law as a fresh
ciphertext together with the key it determines `(P.unkey κ c m, c)`. For {name}`PadScheme.xor`, all
three operations are bitwise XOR:

```lean
example :
    PadScheme.xor.mask 3 [true, false, true] [true, true, false] =
      [false, true, true] ∧
    PadScheme.xor.unmask 3 [true, false, true] [false, true, true] =
      [true, true, false] ∧
    PadScheme.xor.unkey 3 [false, true, true] [true, true, false] =
      [true, false, true] :=
  ⟨rfl, rfl, rfl⟩
```

In {name}`padHybridProtocol` `P` (`composeHetFamily (padProtocol P) (padSubProtocols P)`), session `0`
runs {name}`fke` and session `1` runs {name}`fauth`. When party `0` sends a message `m`, it queries
session `0` ({name}`fke`) for the shared key (holding `m` in `pending` until the adversary issues
`deliver 0`), computes `c := P.mask κ k m`, and sends `c` to session `1` ({name}`fauth`). When the
adversary leaks from session `1`, it sees `c`; once it releases `fauth` and delivers `1`'s key from
`fke`, party `1` reads `c` from session `1` and unmasks `P.unmask κ k c = m`.

How does the simulator {name}`padSim` work against `fsmt` without knowing `m` when both parties are
honest?

* *No corruption (`C = ∅`):* once `fsmt` reports the message `live`, {name}`padSim` draws a _dummy_
  ciphertext `c ← P.ctGen κ` into its copy of `fauth`. Its copy of `fke` holds only a placeholder
  key, because the adversary never sees the key. `PadScheme.secrecy` says that a real key with its
  ciphertext has the law of `(P.unkey κ c m, c)`, and the proof uses that to relate the
  simulator's state to the real one.
* *Corrupted receiver (`1 ∈ C`, honest sender):* with any corruption the adversary chooses the
  `fke` key `k` itself (`setKey`), so the simulator knows it. It has the live message delivered,
  reads `m` as the corrupted receiver, and shows `P.mask κ k m`.
* *Corrupted sender (`0 ∈ C`):* the adversary writes any word `c` to `fauth`. When the honest
  receiver would read it, the simulator submits `P.unmask κ k c` to `fsmt` as the sender and has it
  delivered.

By tracking a joint invariant kernel matching the real protocol and subroutine states (`PadState`,
`KeState`, `AuthState`) with the simulator's `PadSimState` (and `SmtState`), {name}`eval_exec_pad_eq`
proves *exact equality* of the two execution distributions for every corruption set `C` and every
environment `Z`, yielding statistical call-bounded realization {name}`padProtocol_realizes` /
{name}`xorPad_realizes` with error `0`, and modular replacement of either or both functionalities
via {name}`padProtocol_realizes_compose`:

```lean
example (P : PadScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR)
    (κ : ℕ) (z : List Bool) :
    (exec (padHybridProtocol P) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval :=
  eval_exec_pad_eq P C Z κ z

example :
    Realizes (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom) :=
  xorPad_realizes

example (P : PadScheme) {NQ NR : Fin 2 → Type}
    (π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j))
    (pπ : Fin 2 → Polynomial ℕ) (pKey pCt : Polynomial ℕ)
    (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (pKey.eval κ))
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (pCt.eval κ))
    (hReal : ∀ j, Realizes (π j) (padSubFuncs P j)) :
    Realizes (composeHetFamily (padProtocol P) π) (fsmt P.msgDom) :=
  padProtocol_realizes_compose P hπ hkey hct hReal
```

# Computational Strict-PPT UC
%%%
tag := "uc-computational-ppt"
%%%

To apply computational hardness assumptions (such as `OneWay` or `WordSignatureScheme.EUFCMA`),
call counts are no longer enough: a reduction built out of `Z`, `A`, and `π` must actually run in
strict polynomial time on bit strings. `CslibFrontier.Crypto.Protocols.UC` connects algebraic UC
machines to multi-tape probabilistic Turing machines via four components:

1. *Total bit-string ports* ({name}`WordPort`, {name}`WordInterface`): every query/reply boundary is
   paired with injective encodings with total polynomial-time decoders (which map malformed
   off-image bit strings safely to fallback defaults).
2. *Bounded reply lowering* ({name}`ProbOracleComp.lowerWith`): a Turing-machine execution takes a
   `replyBound : ℕ` cap from its parameter ({name}`PPTParam` for stateful machines,
   {name}`EnvParam` for environments) and truncates incoming oracle reply words at `replyBound` bits
   before decoding. This guarantees strict polynomial runtime on every tape even if a mathematical
   oracle type could encode arbitrarily large words.
3. *Strict-PPT certificates* ({name}`PPTCertificate`, {name}`Adversary.IsPPT`,
   {name}`Protocol.IsPPT`, and stateless {name}`Environment.IsPPT`): for a stateful machine
   ({name}`Adversary.IsPPT` and the separate honest-protocol certificate {name}`Protocol.IsPPT`), a
   {name}`PPTCertificate` over {name}`PPTParam` fixes a bit-string `codec` for the machine's state,
   proves that initialization and each lowered word activation are realized by uniform strict
   (oracle-)PPT machines, proves `enc ∘ decode` (`normalize`) is polynomial-time, and bounds
   encoded-state growth by a polynomial (`growth`, `preserve`) per activation. By contrast, an
   {name}`Environment` is a stateless `ProbOracleComp` program rather than a `Machine`, so
   {name}`Environment.IsPPT` uses no `PPTCertificate`, `PPTParam`, state `codec`, `init`,
   `normalize`, or `growth`/`preserve`; it directly asserts `IsOraclePPTOn encEnvParam encBool` on
   `ProbOracleComp.lowerWith (WordInterface.exec party adv) e.replyBound (Z e.secParam e.aux)`,
   taking `replyBound` from {name}`EnvParam`. To compose a simulator with an adversary
   (`compSim S A`) without blowing up tape lengths, we pair machine certificates with reply-length
   bounds ({name}`Machine.IsReplyBounded`) and reachable cap predicates
   ({name}`Computational.ReplyCap`, {name}`Computational.AdversaryCap`).
4. *Source and target profiles* ({name}`Computational.Profile`): a {name}`Computational.Profile`
   packages the network `WordPort`, an `adversary` eligibility predicate, and a `tester`
   admissibility predicate `(A, C, Z)`. The headline predicate {name}`Computational.EmulatesOn`
   `party control source target π φ` asserts that every `A` satisfying `source.Eligible control A`
   has a simulator `S` satisfying `target.Eligible control S` that preserves all admitted testers
   and achieves {name}`Computational.Close` (negligible advantage for every uniform strict-PPT
   auxiliary-input sampler; non-uniform advice is not part of `EmulatesOn`).

Returning to the XOR one-time pad exposes a subtle trap in strict Turing-machine simulation.
{name}`Machine.IsReplyBounded` quantifies universally over _every_ state, including unreachable
ones, and from an off-invariant state `.leak` on the unsanitized simulator returns an arbitrarily
long stored word ({name}`not_isReplyBounded_padSimWith`). The computational layer replaces `padSim`
with {name}`padSimClean`, which normalizes the state on entry to each activation and agrees with
`padSim` on every run ({name}`eval_exec_padSimCleanWith_eq`). Wired through {name}`padSource` and
{name}`padTarget`, {name}`xorPad_emulatesOn` establishes uniform strict-PPT emulation
unconditionally with zero extra profile restrictions:

```lean
example (Q R : Type) (ctl : WordPort Q R) :
    Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol :=
  xorPad_emulatesOn ctl
```

Unlike the unconditional XOR pad, several current cryptographic realizations in the library impose
explicit admissibility hypotheses in their source {name}`Computational.Profile` so the library's
`compSim S A` PPT-composition and reduction-cut machinery goes through; reading those predicates is
essential when auditing a theorem.

In *Random-Oracle Bit Commitment* (`Constructions.ROCommitment`), the protocol
{name}`roCommitProtocol` commits to a bit `b` with fresh `saltBits κ`-bit randomness `r` by querying
a local programmable random oracle {name}`froDyadic` at `(b, r)` over an authenticated `0 → 1`
channel. With zero computational hardness assumption in the local programmable RO model
(`κ ≤ saltBits κ` and `κ ≤ outBits κ` eventually, together with {name}`ROCommitParamsEfficient`),
{name}`roCommit_emulatesOn_admissible` proves {name}`Computational.EmulatesOn` against {name}`fcom`,
while {name}`roCommit_dummy_witness` certifies the dummy adversary directly:

```lean
example (saltBits outBits : ℕ → ℕ)
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    (AdvQ AdvR : Type) (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol saltBits outBits)
      fcom.toProtocol :=
  roCommit_emulatesOn_admissible hp hSalt hOut control
```

Looking inside {name}`roCommitSource` reveals two restrictions arising from the strict-PPT
simulator-composition infrastructure (removing them remains open): {name}`SteadyAdversaryAdmissible`
(restricting the adversary class by excluding adversaries whose `steady` field fails—retaining
replies across activations—or whose `sends` request lengths depend on untruncated replies) and
{name}`Computational.AdversaryCap` (ensuring encoded adversary-to-environment replies fit under a
polynomial cut). {name}`roCommitSource_tests_dummy` shows that {name}`dummyAdversary` together with
_every_ strict-PPT environment is admitted unconditionally, though without a computational
dummy-adversary equivalence theorem that does not yield the general-adversary statement.

In *Existentially Unforgeable Signatures* (`Constructions.UCSignature`), {name}`sigProtocol` `S`
realizes {name}`fsig` from `S.EUFCMA` alone:

```lean
example (S : WordSignatureScheme) (hS : S.EUFCMA) (Q R : Type)
    (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl (sigSource S ctl)
      (sigTarget Q R) (sigProtocol S) fsig.toProtocol :=
  sig_emulatesOn S hS ctl
```

Inspecting {name}`sigSource` shows that its restriction sits on the _tester_ via
{name}`Computational.AdversaryCap` and {name}`Computational.ProtocolCap` (bundled by
{name}`Computational.Profile.execCut` as a computable cap on encoded protocol replies to
`absorbAdversary C A Z`): the reduction builds a strict-PPT EUF-CMA forger (`sigCutForger`) that
intercepts `Z`'s session at a polynomial reply cut, and {name}`Computational.ProtocolCap` ensures
the cut does not alter `Z`'s real-world view even when `S` emits long signatures. Unlike
`ROCommitment`, this tester restriction still applies with the dummy adversary
({name}`sig_dummy_witness` still imposes {name}`Computational.ProtocolCap` via `sigSource`, with
no unrestricted "every PPT `Z`" companion), and the converse direction (`UCSignature.Converse`) is
proved under the exact same profiles. Note also the corrupted-signer scope documented in
`UCSignature`: when signer `0 ∈ C`, the signing key pair lives inside `sigResource`, so a
corrupted signer neither learns the secret key nor chooses the public key.

# Beyond Static Stand-Alone Setup
%%%
tag := "uc-beyond-static"
%%%

Many cryptographic protocols go beyond a single static-corruption session with local setup.
`cslib-frontier` models three foundational extensions as self-contained layers atop the core
call-bounded machine semantics.

## Joint-State Composition
%%%
tag := "uc-joint-state"
%%%

Running an independent setup (such as a signature key or CRS) inside every protocol session is
wasteful; instead, `m` protocol instances share one multiplexed ideal specification
{name}`IdealFunctionality.multiSession` (or its budget-preserving variant
{name}`IdealFunctionality.multiSessionProtocol`), which models `m` independent copies behind a
session-tagged interface. A realizing protocol `ρHat` then shares one underlying state across
sessions (`JointStateSignature`), while {name}`MultiHybridProtocol.toJoint` rewires an `m`-session
hybrid protocol `ρ` into session-tagged calls, and {name}`Realizes.compose_toJoint` /
{name}`Realizes.compose_toJoint_trans` prove fixed-`m` static call-bounded joint-state
replacement:

```lean
example {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR GQ GR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (G : IdealFunctionality n In Out GQ GR)
    (ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR)
    (pρ : Polynomial ℕ) (hρ : ρ.PolyBounded pρ)
    (h : Realizes ρHat (F.multiSession (Fin m)))
    (hρG : Realizes (composeMulti ρ F.toProtocol) G) :
    Realizes (compose ρ.toJoint ρHat) G :=
  h.compose_toJoint_trans hρ hρG
```

## Adaptive Corruptions
%%%
tag := "uc-adaptive"
%%%

Static corruption fixes `C : Finset (Fin n)` before execution starts. {name}`AdaptiveProtocol`
instead bundles `machine`, `view`, `onCorrupt`, and {name}`PartyMemory` (`.erasing` vs.
`.nonErasing`), and `adaptiveExec` runs it under {name}`CorruptionMode` (`.static` vs. `.adaptive`).
The adaptive router records view snapshots, `.corrupt` queries return {name}`CorruptionReport`
values, and {name}`AdaptiveEmulates` captures snapshot-corruption emulation. When an adversary uses
{name}`AdaptiveAdversary.ofStatic` and never sends `.corrupt` queries,
{name}`AdaptiveProtocol.toStatic` and {name}`adaptiveExec_adaptive_ofStatic` recover the static
execution identically:

```lean
example {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : ℕ → Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive P (AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ z =
      exec P.toStatic A (C κ) Z κ z :=
  adaptiveExec_adaptive_ofStatic P A C Z κ z
```

Note the boundary documented in `Adaptive.lean` and `AdaptiveStorage.lean`: the base module
models algebraic snapshot corruptions, and `AdaptiveStorage.lean` adds a call-bounded
`withWriteOnce` coin-logging wrapper recording per-party inputs, outputs, `ProbComp.unifFin` draws,
and post-views, still short of Canetti 2020 (§7.1.1) write-once PPT ITM worktapes and adaptive
PPT composition.

## Global Setup and Non-Programmability
%%%
tag := "uc-global-setup"
%%%

When an ideal functionality like {name}`froDyadic` is composed via {name}`compose`, it is _local_ to
the protocol, so the simulator can intercept queries and program answers. In contrast,
{name}`GlobalSetup`, {name}`GlobalProtocol`, and {name}`GlobalExec` provide a call-bounded,
static, single-session layer exposing a shared setup oracle directly to _all_ parties, the
adversary/simulator, and the environment `Z` simultaneously. Shared-setup composition
{name}`GRealizes.compose` still holds under {name}`GRealizes`, but non-programmability strictly
separates global from local setup: {name}`localCoinProto` UC-realizes {name}`indepCoinFunc` with
zero error when `coinSetup` is exposed as a local CRS ({name}`localCoinCRS`, where
{name}`localCoinSim` reads `r` from `indepCoinFunc.onBackdoor` and programs the simulated local
CRS), whereas {name}`coinReaderProto` _cannot_ GUC-realize
{name}`indepCoinFunc` when `coinSetup` is global ({name}`not_gRealizes_coinSetup`), because `Z`
queries `coinSetup` directly and checks equality with party `0`'s output:

```lean
example :
    Realizes localCoinProto indepCoinFunc ∧
      ¬ GRealizes coinSetup coinReaderProto indepCoinFunc :=
  ⟨localCoinProto_realizes_indepCoinFunc, not_gRealizes_coinSetup⟩
```

## Case Study: PAKE-to-aPAKE and the Global-RO Boundary
%%%
tag := "uc-pake-to-apake"
%%%

The `Constructions.PAKEtoAPAKE` compiler turns a symmetric PAKE functionality ({name}`PAKE.fpake`)
plus a random oracle into an asymmetric PAKE protocol targeting {name}`fapakeUniform`: at
registration the client draws a random `salt`, hashes `rw := H(uid, salt, pw)`, and stores
`(salt, rw)` at the server; at login the server sends `salt`, the client recomputes `rw`, and both
parties run `fpake(rw)` followed by directional key-confirmation tags. Formalizing this compiler
pinpoints the sharp boundary between local programmable ROs, global non-programmable ROs
({name}`gRO` and observable {name}`ObservableRO.obsResource`), and unmodified {name}`fapakeUniform`:

1. *Positive local programmable-RO realization* (`PAKEtoAPAKE.Realize`): in the local programmable
   RO hybrid model, {name}`pakeToApakeStaticProtocol` UC-realizes {name}`fapakeStaticUniform`
   across all four static corruption sets `C : Finset (Fin 2)` ({name}`realizes_pakeToApakeStatic`
   and concrete {name}`realizesWithin_pakeToApakeStatic`). Against unmodified {name}`fapakeUniform`,
   {name}`pakeToApakeLocalProtocol` achieves the same concrete `Adv[...]` bound under static server
   compromise (`C = {0}`, {name}`advantage_pakeToApakeLocal_fapake_corruptServer`), under `C = {0,
   1}` ({name}`advantage_pakeToApakeLocal_fapake_corruptBoth`), and for every
   {name}`NoCompromiseLocalEnv` environment ({name}`advantage_pakeToApakeLocal_fapake_noCompromise`),
   alongside honest-run completeness ({name}`eval_exec_pakeToApakeLocal_honest_complete`).
2. *Stolen-verifier client-to-server separation* (`PAKEtoAPAKE.StolenVerifier`): bare salted-hash
   `fpake(rw)` without asymmetric client authentication *cannot* realize unmodified
   {name}`fapakeUniform` ({name}`not_realizes_pakeToApakeLocal_fapake`), because a corrupted client
   (`C = {1}`) that steals `(salt, rw)` via `compromiseFile` immediately completes an online
   `fpake(rw)` session with the honest server without ever knowing `pw`.
3. *Non-programmable `G_RO` and `G_oRO` impossibilities* (`ImpossibilityGRO`, `ImpossibilityGORO`):
   placing the random oracle into a shared non-programmable global setup ({name}`gRO` or observable
   {name}`goroSetup`, built on {name}`ObservableRO.obsResource`) breaks GUC realization under server
   compromise (`C = {0}`) ({name}`not_gRealizes_pakeToApakeGRO`, authenticated
   {name}`not_authEmulatesWithin_pakeToApakeGORO`, and the raw-port corollary
   {name}`not_gRealizes_pakeToApakeGORO` on
   `GlobalPort.bindTarget (GlobalPort.inside Set.univ) (pakeToApakeGOROProtocol ...)`), because the
   simulator must hand the corrupted server a password file before learning `pw` and cannot later
   program the global oracle at `(uid, salt, pw)`. Positive pre-compromise extraction in the
   observable `G_oRO` model is tracked as follow-up work.

```lean
example {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    (outBits : ℕ) (hout : 1 ≤ outBits)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) :
    Realizes (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
        (fapakeStaticUniform keyLen) ∧
      ¬ Realizes (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen) ∧
      ¬ GRealizes (gRO outLen)
        (pakeToApakeGROProtocol saltLen keyLen kcLen)
        (fapakeUniform keyLen) ∧
      ¬ GlobalPort.AuthEmulatesWithin (goroSetup outBits)
        ProgrammableRO.Position.party
        (pakeToApakeGOROProtocol outBits true saltLen keyLen kcLen)
        (fapakeUniform keyLen).toGlobalProtocol g ε ∧
      ¬ GRealizes (goroSetup outBits)
        (GlobalPort.bindTarget (GlobalPort.inside Set.univ)
          (pakeToApakeGOROProtocol outBits true saltLen keyLen kcLen))
        (fapakeUniform keyLen) :=
  ⟨realizes_pakeToApakeStatic hSalt hOut hKc,
   not_realizes_pakeToApakeLocal_fapake saltLen outLen keyLen kcLen,
   not_gRealizes_pakeToApakeGRO saltLen outLen keyLen kcLen
     ((hOut.and (Filter.eventually_ge_atTop 1)).mono fun _ h =>
       le_trans h.2 h.1),
   not_authEmulatesWithin_pakeToApakeGORO outBits hout true
     saltLen keyLen kcLen g ε hε,
   not_gRealizes_pakeToApakeGORO outBits hout true saltLen keyLen kcLen⟩
```

# Auditing a UC Theorem
%%%
tag := "uc-auditing"
%%%

Before citing a UC realization theorem in this library—or building a larger protocol on top of
one—walk through the six-point audit checklist below, summarized from the
[UC TCB audit sheet and deviation ledger][uc-tcb-audit] alongside the
[hardness assumptions inventory][assumptions]:

1. *Identify the security layer:* Is the theorem proved in the algebraic call-bounded statistical
   model ({name}`Realizes`, {name}`Emulates`, `GRealizes`, `AdaptiveEmulates`, where local
   computation and the simulator are unbounded), or the uniform strict-PPT layer
   ({name}`Computational.EmulatesOn`)?
2. *Unfold every profile* ({name}`Computational.Profile`): Inspect both `adversary` eligibility and
   `tester` admissibility (`SteadyAdversaryAdmissible`, `Computational.AdversaryCap`,
   {name}`Computational.ProtocolCap`, etc.). Confirm that {name}`dummyAdversary` and standard
   honest/PPT environments are actually admitted so the quantification is non-vacuous.
3. *Check corruption and party isolation:* Verify what `C` can corrupt and inspect. For instance,
   does a corrupted party choose its own secret state arbitrarily, or does a setup resource hold
   sealed keys (`UCSignature`)? Are corruptions static, snapshot-adaptive, or global?
4. *Check pull scaffolding and honest completeness:* Because `exec` is pull-driven, look for a
   companion honest-run completeness theorem confirming that honest executions actually deliver
   outputs rather than blocking (neither `Realizes` nor `EmulatesOn` implies liveness), and inspect
   `WordPort` decoders for safe off-image defaults.
5. *Check setup locality and composition scope:* Local setups (`froDyadic`, `fke`, `fauth` inside
   `compose` or `composeHetFamily`) allow simulator programming; {name}`GlobalSetup` does not. Note
   whether a composition step covers a single child (`Realizes.compose_trans`,
   {name}`Computational.oneChild_of_emulates`) or fixed-`m` joint state ({name}`Realizes.compose_toJoint`).
6. *Verify hardness assumptions and trust boundaries:* Check every named cryptographic hypothesis
   (such as `WordSignatureScheme.EUFCMA` or `PrimeOrderGroupFamily.DDH`) in the
   [hardness assumptions inventory][assumptions]. Lean verifies all simulators, reductions,
   adversary/environment PPT certificates (honest {name}`Protocol.IsPPT` is separate), and
   distinguishing bounds; what you must audit as part of the _trusted computing base_ (TCB) are the
   execution semantics ({name}`Machine`, {name}`exec`, {name}`GlobalExec`), word interfaces and
   concrete codecs ({name}`WordPort`, {name}`ProbOracleComp.lowerWith`), `Profile` predicates, the
   ideal functionalities themselves (`fauth`, `fsmt`, `fcom`, `fsig`, `froDyadic`), and the stated
   deviation ledger against textbook ITM UC.

[uc-tcb-audit]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/workflows/uc-tcb-audit.md
[assumptions]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/programs-crypto-and-probability/assumptions.md
