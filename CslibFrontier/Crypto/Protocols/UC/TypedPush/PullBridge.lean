/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.PullAdvance
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.ThreeRole
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Statically Typed Pull-to-Push Bridge for `UC.exec`

This module defines a statically typed local-port push embedding (`ucTypedPushSystem`) of
monolithic call-bounded `UC.exec` executions (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`)
on top of the generic three-role typed push vocabulary
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/ThreeRole.lean`) and execution engine
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`). By construction,
`ucTypedPushSystem π A C Z κ` is definitionally equal (`rfl`) to
`execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)` over `PushRole`. The module
proves exact Boolean output-distribution equality (`eval_exec_ucTypedPushSystem`) once `fuel` is at
least a sufficient query-bound threshold, and lifts call-bounded `UC.Emulates` /
`UC.EmulatesWithin` as well as `UC.Computational.Close` (when supplied with per-run query bounds
on `Z` and per-activation external-query bounds on `A` and `S`) into typed-push
indistinguishability for embedded pull-model components.

```
+-----------------------------------------------------------------------------+
|  Three-Role TypedPush Embedding of UC.exec (`ucWiring`)                     |
+-----------------------------------------------------------------------------+
|                                                                             |
|  +---------------+   .partyQuery : Fin n × In    +----------------------+   |
|  |  ucEnvComp Z  | ----------------------------> | ucProtoComp π        |   |
|  |  (decider)    | <---------------------------- | (corruptRouter C π)  |   |
|  +---------------+   .partyReply : Option Out    +----------------------+   |
|         |    ^                                           ^    |             |
|         |    |                                           |    |             |
|  .advQuery  .advReply                           .netQuery    .netReply      |
|  : AdvQ      : AdvR                             : RoutedNetQ  : RoutedNetR  |
|         v    |                                           |    v             |
|  +---------------+ --------------------------------------+                  |
|  |  ucAdvComp A  | <------------------------------------------+             |
|  +---------------+                                                          |
+-----------------------------------------------------------------------------+
```

## Contrast with the untyped `PushProperties.ucPushSystem`

This module is the typed-port replacement for the legacy untyped bridge in
`CslibFrontier/Crypto/Protocols/UC/PushProperties.lean` (tracked for eventual retirement under
`#8377`); both coexist while downstream `PushProperties` callers migrate.
`PushProperties.ucPushSystem` embeds `UC.exec` into a 3-node untyped `PushSystem 3 UCMsg` using a
shared global payload type `UCMsg`, raw `Fin 3` addressing, a runtime `ucPushControl` predicate,
and per-handler `(e.sender, e.tape)` checks with bounce-to-`Z` fallback. Here `ucTypedPushSystem`
keeps the same underlying `UC.Protocol` / `UC.ExecAdversary` / `UC.Environment` pull-model
semantics while moving the 3-role wiring onto `UC.TypedPush`:

* **Two `PushComponent` roles + distinguished `EnvComponent`**: `PushRole` has only `.adv` and
  `.proto`, while `Z` occupies `TypedSystem.env` (the sole decider).
* **No shared `UCMsg`, no raw `Fin 3` targets, no `ControlFunction`, and no refused-write bounce in
  the wiring**: each component communicates strictly through its own `PortSig` (`ucEnvSig`,
  `ucAdvSig`, `ucProtoSig`), every edge in `ucWiring` is type-checked (`h := by rfl`), and
  port-capability isolation (`support_pushWiring_proto_netQuery_from_adv`,
  `support_pushWiring_proto_partyQuery_from_env` in `ThreeRole.lean`) holds purely from
  `pushWiring` and `TypedPush` reachability without handler-level sender/tape checks.
* **Wrapper fallbacks and `corruptRouter` checks remain**: `ucAdvComp` and `ucEnvComp` still carry
  off-protocol fallback branches (`ucAdvComp` yields on unmatched `(input, state)`, handing
  `.env .resume` back to `Z`, and `ucEnvComp` decides `false` on unmatched deliveries), which are
  unreachable in `UC.exec` runs within sufficient fuel but reachable if mixed with arbitrary native
  components. Likewise, `.netQuery` carries `UC.RoutedNetQ`, so stopping an adversary from driving
  an honest party via `.inl (i, x)` still relies on the runtime `i ∈ C` check inside
  `UC.corruptRouter`, not on `ucWiring` alone.

## Scope

This module embeds monolithic static-corruption `UC.exec` using call-bounded scheduler fuel
(subroutine-hiding subsystem composition and native PPT scheduler bounds are handled separately).
The security lifts (`typedPush_of_emulatesWithin`, `typedPush_of_emulates`, and
`typedPush_of_close`) quantify strictly over embedded pull-model wrappers (`ucAdvComp`,
`ucEnvComp`); they say nothing about arbitrary native `PushComponent` adversaries (for example one
that yields instead of replying) or arbitrary native `EnvComponent` environments. Moreover,
`typedPush_of_close` requires explicit external-query bounds on `Z`, `A`, and `S`, since
strict-PPT eligibility alone does not supply query bounds.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucEnvSig`, `ucAdvSig`, `ucProtoSig`, `ucNodeSig`,
  `ucWiring`: specializations of `pushEnvSig`, `pushAdvSig`, `pushProtoSig`, `pushNodeSig`, and
  `pushWiring` (over `PushRole`) to the monolithic `UC.exec` interface.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucEnvComp`, `ucAdvComp`, `ucProtoComp`,
  `ucTypedPushSystem`: typed push components and full 3-role embedding (`execSystem` instance) of
  `(π, A, C, Z, κ)`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_init_ucTypedPushSystem`: finite-role initialization
  characterization for `ucTypedPushSystem`, showing the environment starts in `none` and the
  adversary starts `.idle`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem`,
  `eval_exec_ucTypedPushSystem`, `eval_exec_ucTypedPushSystem_of_polyBounded`: exact
  output-distribution equality with `UC.exec` once `fuel` is at least a sufficient query-bound
  threshold.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_of_emulatesWithin`, `typedPush_of_emulates`,
  `typedPush_of_close`: lifting call-bounded `UC.EmulatesWithin`, `UC.Emulates` (hence
  `UC.Realizes`), and query-bounded `UC.Computational.Close` into embedded typed-push
  indistinguishability.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation)
  and §4 (static-corruption UC execution).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### UC-specialized port signatures and static wiring -/

/-- Environment local port signature matching `UC.execSpec n In Out AdvQ AdvR`. -/
abbrev ucEnvSig (n : ℕ) (In Out AdvQ AdvR : Type) : PortSig :=
  pushEnvSig (Fin n × In) (Option Out) AdvQ AdvR

/-- Adversary local port signature mediating `(AdvQ, AdvR)` and `UC.RoutedNetQ` /
`UC.RoutedNetR`. -/
abbrev ucAdvSig (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : PortSig :=
  pushAdvSig AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-- Corruption-routed protocol local port signature matching `UC.protocolSpec` after
`UC.corruptRouter`. -/
abbrev ucProtoSig (n : ℕ) (In Out NetQ NetR : Type) : PortSig :=
  pushProtoSig (Fin n × In) (Option Out) (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-- Family of local port signatures indexed by `PushRole`. -/
abbrev ucNodeSig (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : PushRole → PortSig :=
  pushNodeSig (Fin n × In) (Option Out) AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-- Static well-typed wiring connecting `Z` (`env`), `A` (`.adv`), and `corruptRouter C π`
(`.proto`) over the six directed UC ports with zero runtime control functions or address tags. -/
abbrev ucWiring (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) :
    Wiring (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) :=
  pushWiring (Fin n × In) (Option Out) AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-! ### Component embeddings and `ucTypedPushSystem` -/

/-- Saved environment continuation awaiting a reply on `.partyReply` or `.advReply`. -/
abbrev UCEnvCont (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  (q : (Fin n × In) ⊕ AdvQ) ×
    (UC.execSpec n In Out AdvQ AdvR q → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)

/-- State of the typed-push adversary wrapper `ucAdvComp`: either idle holding `sA : StateA`, or
awaiting a `.netReply` with its saved network-oracle continuation. -/
inductive UCAdvState (n : ℕ) (In Out NetQ NetR AdvR StateA : Type) : Type
  /-- Ready to accept a new `.advQuery` with adversary state `sA`. -/
  | idle (sA : StateA)
  /-- Suspended waiting for `.netReply` to resume `cont`. -/
  | waiting
      (cont : UC.RoutedNetR Out NetR →
        ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
          (AdvR × StateA))

/-- Convert a `UC.CompStep` of `Z` into an `EnvOutcome` and optional next continuation. -/
@[expose] def ucEnvAction {n : ℕ} {In Out AdvQ AdvR : Type} :
    UC.CompStep (UC.execSpec n In Out AdvQ AdvR) Bool →
      EnvOutcome (ucEnvSig n In Out AdvQ AdvR) × Option (UCEnvCont n In Out AdvQ AdvR)
  | .done b => (.decide b, none)
  | .wait (.inl (i, x)) cont => (.emit .partyQuery (i, x), some ⟨.inl (i, x), cont⟩)
  | .wait (.inr q) cont => (.emit .advQuery q, some ⟨.inr q, cont⟩)

/-- Convert a `UC.CompStep` of `A` into a `PushOutcome` and next `UCAdvState`. -/
@[expose] def ucAdvAction {n : ℕ} {In Out NetQ NetR AdvQ AdvR StateA : Type} :
    UC.CompStep (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × StateA) →
      PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
        UCAdvState n In Out NetQ NetR AdvR StateA
  | .done (r, sA') => (.emit .advReply r, .idle sA')
  | .wait rq cont => (.emit .netQuery rq, .waiting cont)

/-- Typed-push `EnvComponent` wrapping a pull-based `UC.Environment`. -/
@[expose] def ucEnvComp {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) :
    EnvComponent (ucEnvSig n In Out AdvQ AdvR) where
  State := Option (UCEnvCont n In Out AdvQ AdvR)
  init := pure none
  handle d state := match d, state with
    | .start z, _ => ucEnvAction <$> UC.advance (Z κ z)
    | .deliver ⟨.partyReply, o⟩, some ⟨.inl _, cont⟩ => ucEnvAction <$> UC.advance (cont o)
    | .deliver ⟨.advReply, r⟩, some ⟨.inr _, cont⟩ => ucEnvAction <$> UC.advance (cont r)
    | _, _ => pure (.decide false, state)

/-- Typed-push `PushComponent` wrapping a pull-based `UC.ExecAdversary`. -/
@[expose] def ucAdvComp {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) :
    PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR) where
  State := UCAdvState n In Out NetQ NetR AdvR (A κ C).State
  init := UCAdvState.idle <$> (A κ C).init
  handle input state := match input, state with
    | ⟨.advQuery, q⟩, .idle sA => ucAdvAction <$> UC.advance (((A κ C).handle q).run sA)
    | ⟨.netReply, rr⟩, .waiting cont => ucAdvAction <$> UC.advance (cont rr)
    | _, _ => pure (.yield, state)

/-- Typed-push `PushComponent` wrapping `UC.corruptRouter C (π κ C)`. -/
@[expose] def ucProtoComp {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n)) :
    PushComponent (ucProtoSig n In Out NetQ NetR) where
  State := (π κ C).State
  init := (π κ C).init
  handle input sP := match input with
    | ⟨.partyQuery, (i, x)⟩ => do
      let y ← Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP)
      return (.emit .partyReply y.1, y.2)
    | ⟨.netQuery, rq⟩ => do
      let y ← Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)
      return (.emit .netReply y.1, y.2)

/-- Complete statically typed 3-role push system embedding `UC.exec π A C Z κ`. By construction,
this is definitionally equal (`rfl`) to
`execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)`. -/
@[expose] def ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) :
    TypedSystem (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) :=
  execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)

/-! ### Pull-to-push distribution equivalence -/

section BridgeProof

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
  (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)

private abbrev ucSysState
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) : SystemState (ucTypedPushSystem π A C Z κ) where
  env := sE
  node i := PushRole.casesOn i sA sP

private theorem ucSysState_node_adv
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).node .adv = sA := rfl

private theorem ucSysState_node_proto
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).node .proto = sP := rfl

private theorem ucSysState_updateAdv
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA sA' : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).updateNode .adv sA' =
      ucSysState π A C Z κ sE sA' sP :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem ucSysState_updateProto
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) (sP' : (UC.corruptRouter C (π κ C)).State) :
    (ucSysState π A C Z κ sE sA sP).updateNode .proto sP' =
      ucSysState π A C Z κ sE sA sP' :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem ucProtoComp_handle_party (i : Fin n) (x : In) (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.partyQuery, (i, x)⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.partyReply y.1, y.2)) <$>
        Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP) := by
  simp only [ucTypedPushSystem, execSystem, ucProtoComp, bind_pure_comp]
  rfl

private theorem ucProtoComp_handle_net (rq : UC.RoutedNetQ n In NetQ) (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.netQuery, rq⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) <$>
        Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP) := by
  simp only [ucTypedPushSystem, execSystem, ucProtoComp, bind_pure_comp]
  rfl

private theorem ucAdvComp_handle_advQuery (q : AdvQ) (sA : (A κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .adv).handle ⟨.advQuery, q⟩ (.idle sA) =
      ucAdvAction <$> UC.advance (((A κ C).handle q).run sA) := rfl

private abbrev UCSched (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : Type :=
  SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR)

private noncomputable def runEnvStep (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$>
    ((ucEnvAction <$> UC.advance prog) >>= fun x =>
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) x.1) { st with env := x.2 })

private noncomputable def runAdvStep (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State)) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$>
    ((ucAdvAction <$> UC.advance sub) >>= fun x =>
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv x.1) (st.updateNode .adv x.2))

private theorem runEnvStep_sample (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ)) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    runEnvStep π A C Z κ f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runEnvStep π A C Z κ f ts st (cont a) := by
  simp only [runEnvStep, map_bind]
  rfl

private theorem runAdvStep_sample (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ)) (k : ℕ)
    (cont : Fin (k + 1) →
      ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × (A κ C).State)) :
    runAdvStep π A C Z κ f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runAdvStep π A C Z κ f ts st (cont a) := by
  simp only [runAdvStep, map_bind]
  rfl

private theorem runAdvStep_eq_closeProgram
    (sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State))
    {bA bZ_rem tA : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bA)
    (cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    (houter : ∀ (r : AdvR) (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
      (sE : Option (UCEnvCont n In Out AdvQ AdvR)) (sA : (A κ C).State) (sP : (π κ C).State),
      ts.token = .env (.deliver ⟨.advReply, r⟩) → ts.output = none → ts.halted = ∅ →
      2 * bZ_rem * (tA + 1) ≤ f →
      runEnvStep π A C Z κ f ts (ucSysState π A C Z κ sE (.idle sA) sP) (cont r) =
        (some ∘ Prod.fst) <$>
          Machine.closeProgram ((UC.execMachine π A κ C).runFrom (cont r) (sA, sP)))
    {q : AdvQ} {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    {s₁ : UCAdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bA + 1 + 2 * bZ_rem * (tA + 1) ≤ f) :
    runAdvStep π A C Z κ f ts (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub =
      (some ∘ Prod.fst) <$>
        (Machine.closeProgram
            ((UC.corruptRouter C (π κ C)).runFrom (UC.liftNet sub) sP) >>=
          fun ((r, sA'), sP') =>
            Machine.closeProgram
              ((UC.execMachine π A κ C).runFrom (cont r) (sA', sP'))) := by
  let S := ucTypedPushSystem π A C Z κ
  let W := ucWiring n In Out NetQ NetR AdvQ AdvR
  induction sub using OracleComp.induction generalizing bA f ts s₁ sP with
  | pure res =>
    rcases res with ⟨r, sA'⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    uc_norm [UC.liftNet, runAdvStep, UC.advance_pure, ucAdvAction, ucSysState_updateAdv]
    rw [runFrom_succ_env S f' (ts := ts.stepNode W .adv (.emit .advReply r))
      (d := .deliver ⟨.advReply, r⟩) ho rfl]
    exact houter r f' _ (some ⟨.inr q, cont⟩) sA' sP rfl ho hh (by omega)
  | query_bind u kA ih =>
    rcases u with k | rq
    · have hkA := (OracleComp.IsCostBounded.liftBind_iff.mp hsub).2
      rw [runAdvStep_sample,
        show (UC.corruptRouter C (π κ C)).runFrom
            (UC.liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) kA)) sP = _ from
          UC.liftRight_runFrom_sample (UC.partySpec n In Out) (UC.corruptRouter C (π κ C)) k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind]
      exact bind_congr fun a => ih a (hkA a) ho hh hf
    · obtain ⟨hle, hkA⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hsub
      simp only [Sum.elim_inr] at hle hkA
      obtain ⟨b', rfl⟩ : ∃ b', bA = b' + 1 := ⟨bA - 1, by omega⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
      rw [runAdvStep, UC.advance_query]
      simp only [map_pure, pure_bind, ucAdvAction, ucSysState_updateAdv]
      rw [runFrom_succ_node S (f' + 1) (ts := ts.stepNode W .adv (.emit .netQuery rq))
        (i := .proto) (input := ⟨.netQuery, rq⟩) ho rfl (by simp [hh]),
        ucSysState_node_proto, ucProtoComp_handle_net]
      refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
      rw [map_bind,
        show (UC.corruptRouter C (π κ C)).runFrom
            (UC.liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) kA)) sP = _ from
          UC.liftRight_runFrom_query (UC.partySpec n In Out) (UC.corruptRouter C (π κ C)) rq kA sP,
        Machine.closeProgram_bind, bind_assoc, map_bind]
      refine bind_congr fun y => ?_
      rw [ucSysState_updateProto π A C Z κ _ _ sP y.2, runFrom_succ_node S f'
        (ts := (ts.stepNode W .adv (.emit .netQuery rq)).stepNode S.wiring
          .proto (.emit .netReply y.1))
        (i := .adv) (input := ⟨.netReply, y.1⟩) ho rfl (by simp [hh])]
      exact ih y.1 (hkA y.1) ho (by simp [hh]) (by omega)

private theorem runEnvStep_eq_closeProgram
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    {bZ tA : ℕ} (hprog : ProbOracleComp.IsQueryBounded prog bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    {sE : Option (UCEnvCont n In Out AdvQ AdvR)} {sA : (A κ C).State} {sP : (π κ C).State}
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : 2 * bZ * (tA + 1) ≤ f) :
    runEnvStep π A C Z κ f ts (ucSysState π A C Z κ sE (.idle sA) sP) prog =
      (some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.execMachine π A κ C).runFrom prog (sA, sP)) := by
  let S := ucTypedPushSystem π A C Z κ
  let W := ucWiring n In Out NetQ NetR AdvQ AdvR
  induction prog using OracleComp.induction generalizing bZ f ts sE sA sP with
  | pure b =>
    rw [runEnvStep, UC.advance_pure, map_pure, pure_bind]
    simp only [ucEnvAction]
    rw [runFrom_of_output_isSome S f (by simp)]
    rfl
  | query_bind u cont ih =>
    rcases u with k | q
    · have hcont := (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2
      rw [runEnvStep_sample, ← Machine.closeProgram_map,
        show (UC.execMachine π A κ C).runFrom
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) (sA, sP) = _ from
          UC.machine_runFrom_sample (UC.execMachine π A κ C) k cont (sA, sP)]
      uc_norm
      exact bind_congr fun a => ih a (hcont a) ho hh hf
    · obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      simp only [Sum.elim_inr] at hle hcont
      obtain ⟨b', rfl⟩ : ∃ b', bZ = b' + 1 := ⟨bZ - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hcont
      rcases q with ⟨i, x⟩ | q
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 :=
          ⟨f - 2, (Nat.sub_add_cancel (by nlinarith : 2 ≤ f)).symm⟩
        rw [runEnvStep, UC.advance_query]
        uc_norm [ucEnvAction]
        rw [runFrom_succ_node S (f' + 1) (ts := ts.stepEnv W (.emit .partyQuery (i, x)))
          (i := .proto) (input := ⟨.partyQuery, (i, x)⟩) ho rfl (by simp [hh]),
          ucSysState_node_proto, ucProtoComp_handle_party]
        refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst))
          (bind_map_left ..)).trans ?_
        rw [map_bind, ← Machine.closeProgram_map, UC.execMachine_runFrom_party, map_bind,
          Machine.closeProgram_bind]
        refine bind_congr fun y => ?_
        rw [Machine.closeProgram_map, ucSysState_updateProto π A C Z κ _ _ sP y.2,
          runFrom_succ_env S f' (ts := (ts.stepEnv W (.emit .partyQuery (i, x))).stepNode S.wiring
            .proto (.emit .partyReply y.1)) (d := .deliver ⟨.partyReply, y.1⟩) ho rfl]
        exact ih y.1 (hcont y.1) ho (by simp [hh]) (by nlinarith)
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 :=
          ⟨f - 1, (Nat.sub_add_cancel (by nlinarith : 1 ≤ f)).symm⟩
        rw [runEnvStep, UC.advance_query]
        uc_norm [ucEnvAction]
        rw [runFrom_succ_node S f' (ts := ts.stepEnv W (.emit .advQuery q))
          (i := .adv) (input := ⟨.advQuery, q⟩) ho rfl (by simp [hh]),
          ucSysState_node_adv, ucAdvComp_handle_advQuery, ← Machine.closeProgram_map,
          UC.execMachine_runFrom_adv_split, map_bind, Machine.closeProgram_bind]
        simp only [Machine.closeProgram_map]
        rw [← map_bind]
        exact runAdvStep_eq_closeProgram π A C Z κ (((A κ C).handle q).run sA) (hA q sA) cont
          (fun r f'' ts'' sE'' sA'' sP'' _ ho'' hh'' hf'' => ih r (hcont r) ho'' hh'' hf'')
          ho (by simp [hh]) (by nlinarith)

private theorem runFrom_ucTypedPushSystem_eq_closeProgram
    (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel)
    (sA : (A κ C).State) (sP : (π κ C).State) :
    (fun x => x.1.output) <$>
        runFrom (ucTypedPushSystem π A C Z κ) fuel (SchedulerState.initial z)
          (ucSysState π A C Z κ none (.idle sA) sP) =
      (some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.execMachine π A κ C).runFrom (Z κ z) (sA, sP)) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [runFrom_succ_env (ucTypedPushSystem π A C Z κ) f' (d := .start z) rfl rfl]
  have hf' : 2 * bZ * (tA + 1) ≤ f' := by omega
  exact runEnvStep_eq_closeProgram π A C Z κ (Z κ z)
    (ts := SchedulerState.initial z) (sE := none) (sA := sA) (sP := sP) hZ hA rfl rfl hf'

/-- Finite-role initialization characterization for `ucTypedPushSystem`: initializing the system
samples `(A κ C).init` and `(π κ C).init` independently, leaving the environment state `none` and
the adversary state `.idle`. -/
theorem eval_init_ucTypedPushSystem :
    (initSystem (ucTypedPushSystem π A C Z κ)).eval =
      ((A κ C).init.eval).bind fun sA =>
        ((π κ C).init.eval).map fun sP =>
          SystemState.mk none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP) := by
  rw [eval_initSystem]
  dsimp only [FinEnum.equiv, ucTypedPushSystem, execSystem, ucEnvComp]
  simp only [ucAdvComp, ucProtoComp, pushRoleEquivFin2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  refine congrArg ((A κ C).init.eval.bind) (funext fun sA => ?_)
  refine congrArg ((π κ C).init.eval.map) (funext fun sP => ?_)
  congr 1
  funext i
  cases i <;> rfl

end BridgeProof

/-- **Pull-to-push output equivalence for `TypedPush.run`**: when `Z κ z` makes at most `bZ`
external queries, each activation of `A κ C` makes at most `tA` external queries, and
`2 * bZ * (tA + 1) + 1 ≤ fuel`, running `ucTypedPushSystem π A C Z κ` produces the exact same
output distribution as `UC.exec π A C Z κ z` (wrapped in `some`). -/
theorem eval_run_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval.map some := by
  uc_norm [eval_run, eval_init_ucTypedPushSystem π A C Z κ, UC.eval_exec_eq_bind_closeProgram]
  refine congrArg ((A κ C).init.eval.bind) (funext fun sA => ?_)
  refine congrArg ((π κ C).init.eval.bind) (funext fun sP => ?_)
  have hrun := congrArg ProbComp.eval
    (runFrom_ucTypedPushSystem_eq_closeProgram π A C Z κ z hZ hA hfuel sA sP)
  simpa only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] using hrun

/-- **Pull-to-push output equivalence for `TypedPush.exec`**: under `2 * bZ * (tA + 1) + 1 ≤ fuel`,
`exec (ucTypedPushSystem π A C Z κ) z fuel` has the exact same Boolean output distribution as
`UC.exec π A C Z κ z`. -/
theorem eval_exec_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel) :
    (exec (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval := by
  rw [eval_exec, eval_run_ucTypedPushSystem π A C Z κ z hZ hA hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Specialization of `eval_exec_ucTypedPushSystem` to `UC.Environment.PolyBounded` and
`UC.Adversary.PolyBounded`. -/
theorem eval_exec_ucTypedPushSystem_of_polyBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    {pZ pA : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (hA : A.PolyBounded pA)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : 2 * pZ.eval κ * (pA.eval κ + 1) + 1 ≤ fuel) :
    (exec (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval :=
  eval_exec_ucTypedPushSystem π A C Z κ z
    ((hZ κ z).of_le fun q => by cases q <;> simp)
    (fun q s => ((hA κ C).2 q s).of_le fun q' => by cases q' <;> simp) hfuel

/-! ### Lifting `UC.Emulates` and `UC.Computational.Close` to embedded `UC.TypedPush` -/

/-- Lift concrete call-bounded emulation (`UC.EmulatesWithin`) into `ucTypedPushSystem`: for every
polynomial-call-bounded embedded pull adversary `ucAdvComp A`, a polynomial-call-bounded
embedded pull simulator `ucAdvComp S` achieves the same bound `ε pA pZ κ` on all sufficiently fueled
typed-push runs against any polynomial-call-bounded embedded pull environment `ucEnvComp Z`. -/
theorem typedPush_of_emulatesWithin {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesWithin π φ g ε) {AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) {pZ : Polynomial ℕ},
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            2 * pZ.eval κ * (max (pA.eval κ) (pS.eval κ) + 1) + 1 ≤ fuel →
            Game.advantage
                (exec (ucTypedPushSystem π A C Z κ) z fuel).eval
                (exec (ucTypedPushSystem φ S C Z κ) z fuel).eval ≤ ε pA pZ κ := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z fuel hfuel => ?_⟩
  rw [eval_exec_ucTypedPushSystem_of_polyBounded π A C Z hZ hA κ z
      (by nlinarith [le_max_left (pA.eval κ) (pS.eval κ)]),
    eval_exec_ucTypedPushSystem_of_polyBounded φ S C Z hZ hS κ z
      (by nlinarith [le_max_right (pA.eval κ) (pS.eval κ)])]
  exact hadv C Z pZ hZ κ z

/-- Lift negligible-error call-bounded emulation (`UC.Emulates`) into embedded `ucTypedPushSystem`
runs (over `ucAdvComp` and `ucEnvComp` only; arbitrary native push components are out of scope). -/
theorem typedPush_of_emulates {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    (h : UC.Emulates π φ) {AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              2 * pZ.eval κ * (max (pA.eval κ) (pS.eval κ) + 1) + 1 ≤ fuel →
              Game.advantage
                  (exec (ucTypedPushSystem π A C Z κ) z fuel).eval
                  (exec (ucTypedPushSystem φ S C Z κ) z fuel).eval ≤ ν κ := by
  obtain ⟨S, pS, hS, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨ν, hν, fun C Z hZ κ z fuel hfuel => ?_⟩
  rw [eval_exec_ucTypedPushSystem_of_polyBounded π A C Z hZ hA κ z
      (by nlinarith [le_max_left (pA.eval κ) (pS.eval κ)]),
    eval_exec_ucTypedPushSystem_of_polyBounded φ S C Z hZ hS κ z
      (by nlinarith [le_max_right (pA.eval κ) (pS.eval κ)])]
  exact hbound C Z hZ κ z

/-- Lift `UC.Computational.Close` between pull executions into `UC.Computational.Close` between
embedded `ucTypedPushSystem` executions, conditional on explicit per-run query bounds on `Z`,
per-activation external-query bounds on `A` and `S`, and `fuel` meeting both query-bound thresholds
(embedded pull components only; strict-PPT eligibility alone does not supply query bounds). -/
theorem typedPush_of_close {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {X : UC.Protocol n I O N₁ R₁} {F : UC.Protocol n I O N₂ R₂}
    {A : UC.ExecAdversary n I O N₁ R₁ Q R} {S : UC.ExecAdversary n I O N₂ R₂ Q R}
    {C : Finset (Fin n)} {Z : UC.Environment n I O Q R}
    (hclose : UC.Computational.Close (UC.exec X A C Z) (UC.exec F S C Z))
    {bZ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hfuelA : ∀ κ z, 2 * bZ κ z * (tA κ + 1) + 1 ≤ fuel κ z)
    (hfuelS : ∀ κ z, 2 * bZ κ z * (tS κ + 1) + 1 ≤ fuel κ z) :
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem X A C Z κ) z (fuel κ z))
      (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel κ z)) :=
  Game.Indistinguishable.trans
    (UC.Computational.Close.of_eval_eq fun κ z =>
      eval_exec_ucTypedPushSystem X A C Z κ z (hZ κ z) (hA κ) (hfuelA κ z))
    (Game.Indistinguishable.trans hclose
      (UC.Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_ucTypedPushSystem F S C Z κ z (hZ κ z) (hS κ) (hfuelS κ z)).symm))

end Cslib.Crypto.Protocols.UC.TypedPush
