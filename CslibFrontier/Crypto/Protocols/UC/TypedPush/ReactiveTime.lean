/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.BurstExit
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.ThreeRole
import CslibFrontier.Tactic.SuppCases

/-!
# Reactive Burst Execution, Encapsulation, and Finite-Fuel Termination for `UC.TypedPush`

This module bridges the closed-subsystem burst-exit bounds of
`CslibFrontier/Crypto/Protocols/UC/TypedPush/BurstExit.lean` (`SubWiring`, `SubCompState`,
`SubExitsWithin`, `SubReactiveWiring`, `reactiveBurstFuel`) to the full single-token execution
engine of `CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean` (`step`, `runFrom`, `runFull`,
`run`, `exec`) and the canonical three-role UC system of
`CslibFrontier/Crypto/Protocols/UC/TypedPush/ThreeRole.lean` (`execSystem`), without runtime import
tokens ([Canetti2020], §3.1.2, §3.2):

1. **Subsystem embedding and encapsulation (`SubWiring.Matches`, `projectSubState`,
   `ExternalUnchanged`, `runSubBurst`)**: embeds a finite subsystem `Sub` into a full
   `TypedSystem` along any injection `embed : Sub ↪ Node`. `runSubBurst` runs `step` up to `k`
   steps until `output` is decided or the token leaves `embed`, factoring `runFrom` exactly
   (`runFrom_eq_bind_runSubBurst`), proving read-isolation of the burst distribution from external
   state (`eval_runSubBurst_congr_sub`), and showing that `SubExitsWithin` guarantees exit within
   `1..k` steps while keeping the environment, decision bit, external node states/halted flags, and
   external activation trace untouched (`support_runSubBurst_of_subExitsWithin`,
   `support_runFrom_of_subExitsWithin`, `exists_inv_runSubBurst_of_subReactiveWiring`).
2. **Global finite-fuel reactive termination (`EnvComponent.EmitBounded`, `reactiveGlobalFuel`)**:
   when the full node set satisfies `SubExitsWithin` (in particular `SubReactiveWiring` with
   `CascadeBounded` nodes via `Wiring.toSubWiring`) and the environment emits at most `m` times
   before deciding, every execution decides within `reactiveGlobalFuel m B = m * (B + 1) + 1` steps
   (`support_runFull_output_isSome_of_subExitsWithin`,
   `support_runFull_output_isSome_of_reactive`), timeout probability vanishes
   (`eval_run_none_eq_zero_of_reactive`), and extra fuel leaves `runFull` (and hence `run` and
   `exec`) identically unchanged (`runFrom_eq_of_support_output_isSome`,
   `runFull_eq_of_support_output_isSome`, `runFull_eq_of_reactive`).
3. **Three-role `PushRole` specialization (`pushAdvCascadeSpec`,
   `support_runFull_output_isSome_execSystem`)**: any `execSystem P A Z` with arbitrary protocol
   `P`, `tA`-cascade-bounded adversary `A`, and `m`-emission-bounded environment `Z` decides within
   `reactiveGlobalFuel m (2 * tA + 3)` steps.

**Scope:** all results are call-bounded / finite-fuel scheduler termination and encapsulation laws
in the single-token push runtime (not Word-RAM or Turing-machine running-time bounds).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.WireDest.IsOutside`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ActiveToken.IsOutside`: destination and token predicates
  for leaving an embedded subsystem `embed : Sub ↪ Node`.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubWiring.Matches`,
  `Cslib.Crypto.Protocols.UC.TypedPush.Wiring.toSubWiring`: wiring compatibility between a closed
  `SubWiring` and a full `Wiring`, and the canonical full-system `SubWiring` view.
* `Cslib.Crypto.Protocols.UC.TypedPush.projectSubState`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ExternalUnchanged`: subsystem state projection and
  write/activation encapsulation frame.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubBurstResult`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runSubBurst`: bounded burst execution stopping on subsystem
  exit or decision.
* `Cslib.Crypto.Protocols.UC.TypedPush.EnvComponent.EmitBounded`,
  `Cslib.Crypto.Protocols.UC.TypedPush.reactiveGlobalFuel`: per-run environment emission budget
  and global finite-fuel step threshold.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushAdvCascadeSpec`: standard three-role adversary cascade
  specification for `execSystem`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.ActiveToken.isOutside_refl_iff`,
  `Cslib.Crypto.Protocols.UC.TypedPush.Wiring.toSubWiring_matches`,
  `Cslib.Crypto.Protocols.UC.TypedPush.projectSubState_node`,
  `Cslib.Crypto.Protocols.UC.TypedPush.mem_projectSubState_halted`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runSubBurst_zero`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runSubBurst_of_isOutside`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.runFrom_eq_bind_runSubBurst`: exact `ProbComp`
  factorization of `runFrom` through `runSubBurst`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_runSubBurst_congr_sub`: read-encapsulation showing
  that a subsystem burst's `(steps, token, subState)` law depends only on subsystem state.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runSubBurst_of_subExitsWithin`,
  `Cslib.Crypto.Protocols.UC.TypedPush.support_runFrom_of_subExitsWithin`,
  `Cslib.Crypto.Protocols.UC.TypedPush.exists_inv_runSubBurst_of_subReactiveWiring`: burst exit
  and encapsulation bounds bridging `BurstExit` to `Link.step` and `Link.runFrom`.
* `Cslib.Crypto.Protocols.UC.TypedPush.runFrom_eq_of_support_output_isSome`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runFull_eq_of_support_output_isSome`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_none_eq_zero_of_support_output_isSome`: exact
  `ProbComp` fuel stabilization and zero timeout mass once every supported run decides.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFull_output_isSome_of_subExitsWithin`,
  `Cslib.Crypto.Protocols.UC.TypedPush.support_runFull_output_isSome_of_reactive`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_none_eq_zero_of_reactive`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runFull_eq_of_reactive`: global finite-fuel reactive
  termination, zero timeout mass, and exact fuel stabilization.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFull_output_isSome_execSystem`: three-role
  finite-fuel termination for `execSystem P A Z`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (JACM pp. 28:23–28:24),
  §3.2 (import-bounded runtime motivation), and §3.3.2, "Deleting ITIs" (JACM p. 28:33).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

/-! ### Section 1: Subsystem embedding, encapsulation, and burst-until-exit -/

section SubsystemBridge

/-- Predicate asserting that a wire destination lands outside the embedded subsystem `embed`
(either at the environment `.toEnv` or at a component not in the image of `embed`). -/
@[expose] def WireDest.IsOutside {Node Sub : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} {M : Type} (embed : Sub ↪ Node) :
    WireDest envSig nodeSig M → Prop
  | .toEnv _ _ => True
  | .toNode u _ _ => ∀ i : Sub, embed i ≠ u

/-- Predicate asserting that an active token is outside the embedded subsystem `embed`
(either held by the environment `.env` or by a component not in the image of `embed`). -/
@[expose] def ActiveToken.IsOutside {Node Sub : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} (embed : Sub ↪ Node) :
    ActiveToken envSig nodeSig → Prop
  | .env _ => True
  | .node u _ => ∀ i : Sub, embed i ≠ u

/-- For the identity embedding `Function.Embedding.refl Node`, being outside the full node set is
equivalent to holding an environment token. -/
@[simp] theorem ActiveToken.isOutside_refl_iff {Node : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} (tok : ActiveToken envSig nodeSig) :
    tok.IsOutside (Function.Embedding.refl Node) ↔ ∃ d, tok = .env d := by
  cases tok with
  | env d => exact ⟨fun _ => ⟨d, rfl⟩, fun _ => trivial⟩
  | node u _ => exact ⟨fun h => (h u rfl).elim, fun ⟨_, h⟩ => nomatch h⟩

private theorem ActiveToken.isOutside_ofDest {Node Sub : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} {M : Type} {embed : Sub ↪ Node}
    {dest : WireDest envSig nodeSig M} (h : dest.IsOutside embed) (msg : M) :
    (ActiveToken.ofDest dest msg).IsOutside embed := by
  cases dest with
  | toEnv _ _ => trivial
  | toNode _ _ _ => exact h

/-- Static wiring compatibility: on every output port of an embedded subsystem node `embed i`,
internal `.toNode dst q h` wires in `Wsub` route to `.toNode (embed dst) q h` in `W`, while
boundary `.toEnv` exits in `Wsub` route outside `embed` in `W`. -/
@[expose] def SubWiring.Matches {Node Sub : Type} {envSig extSig : PortSig}
    {nodeSig : Node → PortSig} (embed : Sub ↪ Node)
    (Wsub : SubWiring extSig (fun i => nodeSig (embed i)))
    (W : Wiring envSig nodeSig) : Prop :=
  ∀ (i : Sub) (p : (nodeSig (embed i)).OutPort),
    match Wsub.fromSub i p with
    | .toEnv _ _ => (W.fromNode (embed i) p).IsOutside embed
    | .toNode dst q h => W.fromNode (embed i) p = .toNode (embed dst) q h

/-- View the non-environment node wiring of a full `Wiring` as a `SubWiring envSig.dual nodeSig`
whose `.toEnv` exits are exactly the environment-bound wires. -/
@[expose] def Wiring.toSubWiring {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}
    (W : Wiring envSig nodeSig) : SubWiring envSig.dual nodeSig where
  fromSub := W.fromNode

/-- Every full `Wiring` matches its own `Wiring.toSubWiring` along `Function.Embedding.refl`. -/
theorem Wiring.toSubWiring_matches {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}
    (W : Wiring envSig nodeSig) :
    W.toSubWiring.Matches (Function.Embedding.refl Node) W := fun i p => by
  dsimp only [SubWiring.Matches, Wiring.toSubWiring]
  cases h : W.fromNode i p with
  | toEnv _ _ =>
    change (W.fromNode i p).IsOutside (Function.Embedding.refl Node)
    rw [h]
    trivial
  | toNode _ _ _ => exact h

/-- Project the private states and halted subset of the embedded subsystem `embed` out of a full
scheduler and system state. -/
@[expose] def projectSubState {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    (embed : Sub ↪ Node) (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    SubCompState (fun i => S.comp (embed i)) where
  node i := st.node (embed i)
  halted := Finset.univ.filter fun i => embed i ∈ ts.halted

@[simp] theorem projectSubState_node {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    (embed : Sub ↪ Node) (ts : SchedulerState envSig nodeSig) (st : SystemState S) (i : Sub) :
    (projectSubState embed ts st).node i = st.node (embed i) := rfl

@[simp] theorem mem_projectSubState_halted {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    (embed : Sub ↪ Node) (ts : SchedulerState envSig nodeSig) (st : SystemState S) (i : Sub) :
    i ∈ (projectSubState embed ts st).halted ↔ embed i ∈ ts.halted := by
  simp only [projectSubState, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem projectSubState_eq_iff {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    {embed : Sub ↪ Node} {ts₁ ts₂ : SchedulerState envSig nodeSig} {st₁ st₂ : SystemState S} :
    projectSubState embed ts₁ st₁ = projectSubState embed ts₂ st₂ ↔
      (∀ i, st₁.node (embed i) = st₂.node (embed i)) ∧
        (∀ i, embed i ∈ ts₁.halted ↔ embed i ∈ ts₂.halted) := by
  constructor
  · intro h
    refine ⟨fun i => congrFun (congrArg SubCompState.node h) i, fun i => ?_⟩
    simpa only [mem_projectSubState_halted] using
      (congrArg (fun cs : SubCompState (fun j => S.comp (embed j)) => i ∈ cs.halted) h).to_iff
  · rintro ⟨hn, hh⟩
    cases h₁ : projectSubState embed ts₁ st₁
    cases h₂ : projectSubState embed ts₂ st₂
    have hNode : ∀ i, (projectSubState embed ts₁ st₁).node i =
        (projectSubState embed ts₂ st₂).node i := hn
    have hHalt : (projectSubState embed ts₁ st₁).halted =
        (projectSubState embed ts₂ st₂).halted := Finset.ext fun i => by
      simp only [mem_projectSubState_halted, hh i]
    rw [h₁, h₂] at hNode hHalt
    exact congrArg₂ SubCompState.mk (funext hNode) hHalt

private theorem projectSubState_updateNode {Node Sub : Type} [DecidableEq Node] [DecidableEq Sub]
    [Fintype Sub] {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    (embed : Sub ↪ Node) (ts : SchedulerState envSig nodeSig) (st : SystemState S)
    (i : Sub) (s' : (S.comp (embed i)).State) :
    projectSubState embed ts (st.updateNode (embed i) s') =
      { projectSubState embed ts st with
        node := Function.update (projectSubState embed ts st).node i s' } := by
  refine congrArg (fun n => SubCompState.mk n (projectSubState embed ts st).halted)
    (funext fun j => ?_)
  by_cases hji : j = i
  · subst hji
    simp only [SystemState.updateNode, Function.update_self]
  · have hne : embed j ≠ embed i := fun h => hji (embed.injective h)
    simp only [projectSubState_node, SystemState.updateNode, Function.update_of_ne hji,
      Function.update_of_ne hne]

private theorem projectSubState_insert_halted {Node Sub : Type} [DecidableEq Node]
    [DecidableEq Sub] [Fintype Sub] {envSig : PortSig} {nodeSig : Node → PortSig}
    {S : TypedSystem envSig nodeSig} (embed : Sub ↪ Node)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) (i : Sub) :
    projectSubState embed { ts with halted := insert (embed i) ts.halted } st =
      { projectSubState embed ts st with
        halted := insert i (projectSubState embed ts st).halted } := by
  refine congrArg (SubCompState.mk (projectSubState embed ts st).node) (Finset.ext fun j => ?_)
  simp only [projectSubState, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    embed.injective.eq_iff]

private theorem projectSubState_initial {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    (embed : Sub ↪ Node) (aux : List Bool) (st : SystemState S) :
    projectSubState embed (SchedulerState.initial aux) st =
      ⟨fun i => st.node (embed i), ∅⟩ := by
  refine congrArg (SubCompState.mk (fun i => st.node (embed i))) (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SchedulerState.initial, Finset.notMem_empty]

/-- Subsystem encapsulation frame: `ts'` and `st'` preserve the decision bit, environment state,
and every external component's private state and halted status, while every activation appended to
`trace` belongs to `embed`. -/
@[expose] def ExternalUnchanged {Node Sub : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig} (embed : Sub ↪ Node)
    (ts ts' : SchedulerState envSig nodeSig) (st st' : SystemState S) : Prop :=
  ts'.output = ts.output ∧
    st'.env = st.env ∧
    (∀ u : Node, (∀ i : Sub, embed i ≠ u) →
      st'.node u = st.node u ∧ (u ∈ ts'.halted ↔ u ∈ ts.halted)) ∧
    ∃ tr, ts'.trace = ts.trace ++ tr ∧ ∀ a ∈ tr, ∃ i : Sub, a = some (embed i)

private theorem externalUnchanged_trans {Node Sub : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig} {embed : Sub ↪ Node}
    {ts₁ ts₂ ts₃ : SchedulerState envSig nodeSig} {st₁ st₂ st₃ : SystemState S}
    (h₁ : ExternalUnchanged embed ts₁ ts₂ st₁ st₂)
    (h₂ : ExternalUnchanged embed ts₂ ts₃ st₂ st₃) :
    ExternalUnchanged embed ts₁ ts₃ st₁ st₃ := by
  rcases h₁ with ⟨ho₁, he₁, hnode₁, tr₁, htr₁, hmem₁⟩
  rcases h₂ with ⟨ho₂, he₂, hnode₂, tr₂, htr₂, hmem₂⟩
  refine ⟨ho₂.trans ho₁, he₂.trans he₁, fun u hu =>
    ⟨(hnode₂ u hu).1.trans (hnode₁ u hu).1, (hnode₂ u hu).2.trans (hnode₁ u hu).2⟩,
    tr₁ ++ tr₂, by rw [htr₂, htr₁, List.append_assoc], fun a ha => ?_⟩
  rcases List.mem_append.mp ha with h | h
  · exact hmem₁ a h
  · exact hmem₂ a h

private theorem externalUnchanged_halted_skip {Node Sub : Type} {envSig : PortSig}
    {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig} (embed : Sub ↪ Node)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    ExternalUnchanged embed ts { ts with token := .env .resume } st st :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, Iff.rfl⟩, [], (List.append_nil _).symm, fun _ h => nomatch h⟩

private theorem externalUnchanged_stepNode {Node Sub : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} {S : TypedSystem envSig nodeSig}
    (embed : Sub ↪ Node) (ts : SchedulerState envSig nodeSig) (st : SystemState S)
    (i : Sub) (out : PushOutcome (nodeSig (embed i))) (s' : (S.comp (embed i)).State) :
    ExternalUnchanged embed ts (ts.stepNode S.wiring (embed i) out) st
      (st.updateNode (embed i) s') := by
  cases out <;>
    refine ⟨rfl, rfl, fun u hu => ?_, [some (embed i)], rfl,
      fun a ha => ⟨i, List.mem_singleton.mp ha⟩⟩ <;>
    simp only [SystemState.updateNode, Function.update_of_ne (hu i).symm,
      SchedulerState.stepNode_emit, SchedulerState.stepNode_yield, SchedulerState.stepNode_halt,
      Finset.mem_insert, (hu i).symm, false_or, and_self]

/-- Outcome of running an embedded subsystem burst until exit or step budget exhaustion. -/
structure SubBurstResult {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) : Type where
  /-- Number of scheduler steps executed during the burst. -/
  steps : ℕ
  /-- Scheduler state when the burst stopped. -/
  sched : SchedulerState envSig nodeSig
  /-- System state when the burst stopped. -/
  state : SystemState S

/-- Execute at most `k` steps of `S` from `(ts, st)`, stopping immediately once `ts.output` is
decided or `ts.token` leaves the embedded subsystem `embed`. -/
@[expose] def runSubBurst {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node) :
    ℕ → SchedulerState envSig nodeSig → SystemState S → ProbComp (SubBurstResult S)
  | 0, ts, st => pure ⟨0, ts, st⟩
  | k + 1, ts, st =>
    match ts.output with
    | some _ => pure ⟨0, ts, st⟩
    | none =>
      match ts.token with
      | .env _ => pure ⟨0, ts, st⟩
      | .node u _ =>
        if u ∈ Finset.univ.image embed then do
          let x ← step S ts st
          let res ← runSubBurst S embed k x.1 x.2
          return ⟨res.steps + 1, res.sched, res.state⟩
        else pure ⟨0, ts, st⟩

@[simp] theorem runSubBurst_zero {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node)
    (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    runSubBurst S embed 0 ts st = pure ⟨0, ts, st⟩ := rfl

/-- When `ts.token` is already outside `embed`, `runSubBurst` takes `0` steps at every budget. -/
theorem runSubBurst_of_isOutside {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node) (k : ℕ)
    {ts : SchedulerState envSig nodeSig} (h : ts.token.IsOutside embed) (st : SystemState S) :
    runSubBurst S embed k ts st = pure ⟨0, ts, st⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold runSubBurst
    cases ts.output with
    | some _ => rfl
    | none =>
      cases ht : ts.token with
      | env _ => rfl
      | node u _ =>
        rw [ht] at h
        have hnot : u ∉ Finset.univ.image embed := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          exact h i hi
        simp only [hnot, ↓reduceIte]

/-- **Exact `ProbComp` factorization of `runFrom` through `runSubBurst`**: for any budget
`k ≤ fuel`, running `S` for `fuel` steps is identically equal to running `runSubBurst S embed k`
and continuing `runFrom` with the remaining `fuel - res.steps` steps. -/
theorem runFrom_eq_bind_runSubBurst {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node)
    {k fuel : ℕ} (hk : k ≤ fuel) (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    runFrom S fuel ts st = (do
      let res ← runSubBurst S embed k ts st
      runFrom S (fuel - res.steps) res.sched res.state) := by
  induction k generalizing fuel ts st with
  | zero =>
    simp only [runSubBurst_zero, pure_bind, Nat.sub_zero]
  | succ k ih =>
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    unfold runSubBurst
    cases ho : ts.output with
    | some _ => simp only [pure_bind, Nat.sub_zero]
    | none =>
      cases ht : ts.token with
      | env _ => simp only [pure_bind, Nat.sub_zero]
      | node u inp =>
        by_cases hu : u ∈ Finset.univ.image embed
        · simp only [hu, ↓reduceIte, bind_assoc, pure_bind, Nat.succ_sub_succ_eq_sub]
          rw [runFrom_succ]
          exact bind_congr fun x => ih (Nat.le_of_succ_le_succ hk) x.1 x.2
        · simp only [hu, ↓reduceIte, pure_bind, Nat.sub_zero]

/-- **Read-encapsulation for subsystem bursts**: two configurations of `S` agreeing on
`output.isSome`, `token`, and `projectSubState embed` (with arbitrary external node states,
environment states, external halted sets, and prior logs) induce the exact same
`(steps, token, subState)` distribution under `runSubBurst S embed k`. -/
theorem eval_runSubBurst_congr_sub {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node) (k : ℕ)
    {ts₁ ts₂ : SchedulerState envSig nodeSig} {st₁ st₂ : SystemState S}
    (ho : ts₁.output.isSome = ts₂.output.isSome) (htok : ts₁.token = ts₂.token)
    (hsub : projectSubState embed ts₁ st₁ = projectSubState embed ts₂ st₂) :
    (runSubBurst S embed k ts₁ st₁).eval.map
        (fun r => (r.steps, r.sched.token, projectSubState embed r.sched r.state)) =
      (runSubBurst S embed k ts₂ st₂).eval.map
        (fun r => (r.steps, r.sched.token, projectSubState embed r.sched r.state)) := by
  induction k generalizing ts₁ ts₂ st₁ st₂ with
  | zero => simp only [runSubBurst_zero, ProbComp.eval_pure, PMF.pure_map, htok, hsub]
  | succ k ih =>
    unfold runSubBurst
    cases ho₁ : ts₁.output with
    | some b =>
      obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp (ho.symm.trans (ho₁ ▸ Option.isSome_some))
      simp only [hb₂, ProbComp.eval_pure, PMF.pure_map, htok, hsub]
    | none =>
      have ho₂ : ts₂.output = none := by
        cases h : ts₂.output
        · rfl
        · simp only [ho₁, h, Option.isSome_none, Option.isSome_some, Bool.false_eq_true] at ho
      simp only [ho₂]
      cases ht₁ : ts₁.token with
      | env d => simp only [← htok, ht₁, ProbComp.eval_pure, PMF.pure_map, hsub]
      | node u inp =>
        have ht₂ : ts₂.token = .node u inp := htok.symm.trans ht₁
        simp only [ht₂]
        by_cases hu : u ∈ Finset.univ.image embed
        · simp only [hu, ↓reduceIte]
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hnode, hhalt⟩ := projectSubState_eq_iff.mp hsub
          by_cases hh₁ : embed i ∈ ts₁.halted
          · have hh₂ : embed i ∈ ts₂.halted := (hhalt i).mp hh₁
            rw [step_node_of_mem_halted S ho₁ ht₁ hh₁ st₁,
              step_node_of_mem_halted S ho₂ ht₂ hh₂ st₂, pure_bind, pure_bind,
              runSubBurst_of_isOutside S embed k (by trivial) st₁,
              runSubBurst_of_isOutside S embed k (by trivial) st₂]
            simp only [pure_bind, ProbComp.eval_pure, PMF.pure_map]
            exact congrArg (fun cs => PMF.pure (1, ActiveToken.env .resume, cs)) hsub
          · have hh₂ : embed i ∉ ts₂.halted := fun h => hh₁ ((hhalt i).mpr h)
            rw [step_node_of_not_mem_halted S ho₁ ht₁ hh₁ st₁,
              step_node_of_not_mem_halted S ho₂ ht₂ hh₂ st₂, hnode i]
            simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg (((S.comp (embed i)).handle inp (st₂.node (embed i))).eval.bind)
              (funext fun ⟨out, s'⟩ => ?_)
            have hSub' : projectSubState embed (ts₁.stepNode S.wiring (embed i) out)
                  (st₁.updateNode (embed i) s') =
                projectSubState embed (ts₂.stepNode S.wiring (embed i) out)
                  (st₂.updateNode (embed i) s') := projectSubState_eq_iff.mpr ⟨fun j => by
                by_cases hji : embed j = embed i
                · rw [hji]
                  simp only [SystemState.updateNode, Function.update_self]
                · simp only [SystemState.updateNode, Function.update_of_ne hji, hnode j],
              fun j => by cases out <;> simp only [SchedulerState.stepNode_emit,
                SchedulerState.stepNode_yield, SchedulerState.stepNode_halt, Finset.mem_insert,
                hhalt j]⟩
            have hstep := congrArg
              (PMF.map fun t : ℕ × ActiveToken envSig nodeSig ×
                  SubCompState (fun j => S.comp (embed j)) => (t.1 + 1, t.2))
              (ih (by cases out <;> exact ho) (by cases out <;> rfl) hSub')
            simp only [ProbComp.eval_pure, PMF.pure_map]
            change PMF.map _ _ = PMF.map _ _
            simpa only [PMF.map_comp, Function.comp_def] using hstep
        · simp only [hu, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, ht₁, ht₂, hsub]

/-- **Bridging `SubExitsWithin` to `runSubBurst` (and `Link.step`)**: whenever `Wsub` matches
`S.wiring` along `embed` and `SubExitsWithin` holds for budget `k`, every supported outcome of
`runSubBurst S embed k ts st` exits `embed` in `1..k` steps, preserves `ExternalUnchanged`, and
preserves `Inv` on the projected subsystem state. -/
theorem support_runSubBurst_of_subExitsWithin
    {Node Sub : Type} [DecidableEq Node] [DecidableEq Sub] [Fintype Sub]
    {envSig extSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node)
    (Wsub : SubWiring extSig (fun i => nodeSig (embed i)))
    (hMatch : Wsub.Matches embed S.wiring)
    {Inv : SubCompState (fun i => S.comp (embed i)) → Prop}
    {k : ℕ} {tok : SubToken (fun i => nodeSig (embed i))}
    {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (ho : ts.output = none) (htok : ts.token = .node (embed tok.node) tok.input)
    (hexit : SubExitsWithin (fun i => S.comp (embed i)) Wsub Inv k tok
      (projectSubState embed ts st))
    {res : SubBurstResult S}
    (hres : res ∈ (runSubBurst S embed k ts st).eval.support) :
    1 ≤ res.steps ∧ res.steps ≤ k ∧
      res.sched.token.IsOutside embed ∧
      ExternalUnchanged embed ts res.sched st res.state ∧
      Inv (projectSubState embed res.sched res.state) := by
  induction k generalizing tok ts st res with
  | zero => exact ((subExitsWithin_zero _ _ _ _ _).mp hexit).elim
  | succ k ih =>
    have hmemImg : embed tok.node ∈ Finset.univ.image embed :=
      Finset.mem_image_of_mem embed (Finset.mem_univ tok.node)
    simp only [runSubBurst, ho, htok, hmemImg, ↓reduceIte] at hres
    by_cases hh : embed tok.node ∈ ts.halted
    · have hInv := (subExitsWithin_succ_of_mem_halted
        ((mem_projectSubState_halted embed ts st tok.node).mpr hh)).mp hexit
      rw [step_node_of_mem_halted S ho htok hh st, pure_bind,
        runSubBurst_of_isOutside S embed k (by trivial), pure_bind] at hres
      supp_cases hres
      exact ⟨le_rfl, Nat.succ_pos k, trivial, externalUnchanged_halted_skip embed ts st, hInv⟩
    · have hhSub : tok.node ∉ (projectSubState embed ts st).halted :=
        fun h => hh ((mem_projectSubState_halted embed ts st tok.node).mp h)
      have hAll := (subExitsWithin_succ_of_not_mem_halted hhSub).mp hexit
      rw [step_node_of_not_mem_halted S ho htok hh st, bind_assoc] at hres
      supp_cases hres with ⟨⟨out, s'⟩, hhand, hcont⟩
      obtain ⟨res', hres', rfl⟩ := hcont
      have hStep := hAll out s' hhand
      have hExt1 := externalUnchanged_stepNode embed ts st tok.node out s'
      cases out with
      | yield =>
        rw [runSubBurst_of_isOutside S embed k (by trivial)] at hres'
        supp_cases hres'
        exact ⟨le_rfl, Nat.succ_pos k, trivial, hExt1,
          (projectSubState_updateNode embed ts st tok.node s').symm ▸ hStep⟩
      | halt =>
        rw [runSubBurst_of_isOutside S embed k (by trivial)] at hres'
        supp_cases hres'
        have hSub : projectSubState embed (ts.stepNode S.wiring (embed tok.node) .halt)
              (st.updateNode (embed tok.node) s') =
            { projectSubState embed ts st with
              node := Function.update (projectSubState embed ts st).node tok.node s'
              halted := insert tok.node (projectSubState embed ts st).halted } :=
          (projectSubState_insert_halted embed ts
            (st.updateNode (embed tok.node) s') tok.node).trans
            (by rw [projectSubState_updateNode])
        exact ⟨le_rfl, Nat.succ_pos k, trivial, hExt1, hSub.symm ▸ hStep⟩
      | emit p msg =>
        have hw := hMatch tok.node p
        have hSub' := projectSubState_updateNode embed ts st tok.node s'
        cases hd : Wsub.fromSub tok.node p with
        | toEnv _ _ =>
          simp only [hd] at hStep hw
          have hout := ActiveToken.isOutside_ofDest hw msg
          rw [runSubBurst_of_isOutside S embed k hout] at hres'
          supp_cases hres'
          exact ⟨le_rfl, Nat.succ_pos k, hout, hExt1, hSub'.symm ▸ hStep⟩
        | toNode dst q heq =>
          simp only [hd] at hStep hw
          have htok' : (ts.stepNode S.wiring (embed tok.node) (.emit p msg)).token =
              .node (embed dst) ⟨q, heq.symm ▸ msg⟩ := by
            simp only [SchedulerState.stepNode_emit, hw, ActiveToken.ofDest]
          obtain ⟨_, hle, hout, hExt2, hInv'⟩ := ih
            (ts := ts.stepNode S.wiring (embed tok.node) (.emit p msg))
            (st := st.updateNode (embed tok.node) s') ho htok' (hSub'.symm ▸ hStep) hres'
          exact ⟨Nat.succ_pos _, Nat.succ_le_succ hle, hout,
            externalUnchanged_trans hExt1 hExt2, hInv'⟩

/-- **Bridging `SubExitsWithin` directly to `Link.runFrom`**: for any `k ≤ fuel`, every supported
final state of `runFrom S fuel ts st` factors through a subsystem exit `res` in `1..k` steps
preserving `ExternalUnchanged` and `Inv`, followed by `runFrom` on the remaining `fuel - res.steps`
steps. -/
theorem support_runFrom_of_subExitsWithin
    {Node Sub : Type} [DecidableEq Node] [DecidableEq Sub] [Fintype Sub]
    {envSig extSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node)
    (Wsub : SubWiring extSig (fun i => nodeSig (embed i)))
    (hMatch : Wsub.Matches embed S.wiring)
    {Inv : SubCompState (fun i => S.comp (embed i)) → Prop}
    {k fuel : ℕ} (hk : k ≤ fuel) {tok : SubToken (fun i => nodeSig (embed i))}
    {ts ts' : SchedulerState envSig nodeSig} {st st' : SystemState S}
    (ho : ts.output = none) (htok : ts.token = .node (embed tok.node) tok.input)
    (hexit : SubExitsWithin (fun i => S.comp (embed i)) Wsub Inv k tok
      (projectSubState embed ts st))
    (hmem : (ts', st') ∈ (runFrom S fuel ts st).eval.support) :
    ∃ res ∈ (runSubBurst S embed k ts st).eval.support,
      1 ≤ res.steps ∧ res.steps ≤ k ∧
      res.sched.token.IsOutside embed ∧
      ExternalUnchanged embed ts res.sched st res.state ∧
      Inv (projectSubState embed res.sched res.state) ∧
      (ts', st') ∈ (runFrom S (fuel - res.steps) res.sched res.state).eval.support := by
  rw [runFrom_eq_bind_runSubBurst S embed hk ts st] at hmem
  supp_cases hmem with ⟨res, hres, htail⟩
  obtain ⟨hpos, hle, hout, hExt, hInv⟩ :=
    support_runSubBurst_of_subExitsWithin S embed Wsub hMatch ho htok hexit hres
  exact ⟨res, hres, hpos, hle, hout, hExt, hInv, htail⟩

/-- **Automatic embedded subsystem burst-exit and encapsulation from `SubReactiveWiring`**:
combines `BurstExit.subExitsWithin_of_subReactiveWiring` with
`support_runSubBurst_of_subExitsWithin` to produce a subsystem invariant holding after system
initialization and guaranteeing exit within `reactiveBurstFuel rank t R` steps with full external
state and activation-trace encapsulation. -/
theorem exists_inv_runSubBurst_of_subReactiveWiring
    {Node Sub : Type} [DecidableEq Node] [Fintype Sub]
    {envSig extSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) (embed : Sub ↪ Node)
    (Wsub : SubWiring extSig (fun i => nodeSig (embed i)))
    (specs : (i : Sub) → CascadeSpec (nodeSig (embed i)))
    (rank t : Sub → ℕ) (R : ℕ)
    (hRank : ∀ i, rank i ≤ R)
    (hComp : ∀ i, (S.comp (embed i)).CascadeBounded (specs i) (t i))
    (hW : SubReactiveWiring Wsub specs rank)
    (hMatch : Wsub.Matches embed S.wiring) :
    ∃ Inv : SubCompState (fun i => S.comp (embed i)) → Prop,
      (∀ (aux : List Bool) (st : SystemState S),
        (∀ i : Sub, st.node (embed i) ∈ (S.comp (embed i)).init.eval.support) →
        Inv (projectSubState embed (SchedulerState.initial aux) st)) ∧
      (∀ (ts : SchedulerState envSig nodeSig) (st : SystemState S)
        (i : Sub) (inp : PortInput (nodeSig (embed i))),
        ts.output = none → ts.token = .node (embed i) inp →
        Inv (projectSubState embed ts st) →
        ∀ res ∈ (runSubBurst S embed (reactiveBurstFuel rank t R) ts st).eval.support,
          1 ≤ res.steps ∧ res.steps ≤ reactiveBurstFuel rank t R ∧
          res.sched.token.IsOutside embed ∧
          ExternalUnchanged embed ts res.sched st res.state ∧
          Inv (projectSubState embed res.sched res.state)) := by
  classical
  obtain ⟨Inv, hInit, hExit⟩ := subExitsWithin_of_subReactiveWiring
    (fun i => S.comp (embed i)) Wsub specs rank t R hRank hComp hW
  refine ⟨Inv, fun aux st hst => ?_, fun ts st i inp ho htok hInv res hres => ?_⟩
  · rw [projectSubState_initial]
    exact hInit (fun i => st.node (embed i)) hst
  · exact support_runSubBurst_of_subExitsWithin S embed Wsub hMatch ho htok
      (hExit ⟨i, inp⟩ _ hInv) hres

end SubsystemBridge

/-! ### Section 2: Global finite-fuel reactive termination and fuel stabilization -/

section GlobalTermination

/-- **Environment emission-call budget `m`**: starting from `Inv m s₀`, every `.emit` outcome of
`Z` consumes `1` emission budget (`1 ≤ k ∧ Inv (k - 1) s'`), forcing `Z` to `.decide` after at
most `m` emissions (at most `m + 1` environment activations). -/
@[expose] def EnvComponent.EmitBounded {sig : PortSig} (Z : EnvComponent sig) (m : ℕ) : Prop :=
  ∃ Inv : ℕ → Z.State → Prop,
    (∀ s₀ ∈ Z.init.eval.support, Inv m s₀) ∧
    (∀ {k s d out s'}, Inv k s → (out, s') ∈ (Z.handle d s).eval.support →
      match out with
      | .emit _ _ => 1 ≤ k ∧ Inv (k - 1) s'
      | .decide _ => True)

/-- Worst-case total scheduler steps for a reactive typed push system whose environment emits at
most `m` times and whose non-environment bursts each exit within `burstFuel` steps: up to `m`
rounds of `1` environment emission plus `burstFuel` non-environment steps, followed by `1` final
deciding environment activation. -/
@[expose] def reactiveGlobalFuel (m burstFuel : ℕ) : ℕ :=
  m * (burstFuel + 1) + 1

/-- **Exact `ProbComp` fuel stabilization for `runFrom`**: once every supported outcome of
`runFrom S fuel₀ ts st` has decided, adding extra fuel leaves the `ProbComp` program unchanged. -/
theorem runFrom_eq_of_support_output_isSome {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig)
    {fuel₀ fuel : ℕ} {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (hdec : ∀ ts' st', (ts', st') ∈ (runFrom S fuel₀ ts st).eval.support → ts'.output.isSome)
    (hle : fuel₀ ≤ fuel) :
    runFrom S fuel ts st = runFrom S fuel₀ ts st := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runFrom_add]
  refine (OracleComp.bind_congr_on_support fun x hx => ?_).trans (bind_pure _)
  exact runFrom_of_output_isSome S d (hdec x.1 x.2 (by rwa [ProbComp.support_eval])) x.2

/-- **Exact `ProbComp` fuel stabilization for `runFull`**: once every supported outcome of
`runFull S aux fuel₀` has decided, adding extra fuel leaves `runFull` (and hence `runTrace`,
`run`, and `exec`) identically unchanged. -/
theorem runFull_eq_of_support_output_isSome {Node : Type} [DecidableEq Node] [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig)
    (aux : List Bool) {fuel₀ fuel : ℕ}
    (hdec : ∀ ts' st', (ts', st') ∈ (runFull S aux fuel₀).eval.support → ts'.output.isSome)
    (hle : fuel₀ ≤ fuel) :
    runFull S aux fuel = runFull S aux fuel₀ := by
  rw [runFull_eq, runFull_eq]
  refine OracleComp.bind_congr_on_support fun st₀ hst₀ => ?_
  refine runFrom_eq_of_support_output_isSome S (fun ts' st' hmem => hdec ts' st' ?_) hle
  rw [eval_runFull, PMF.mem_support_bind_iff]
  exact ⟨st₀, by rwa [ProbComp.support_eval], hmem⟩

/-- If every supported outcome of `runFull S aux fuel` has decided, the timeout probability
`(run S aux fuel).eval none` is `0`. -/
theorem eval_run_none_eq_zero_of_support_output_isSome {Node : Type} [DecidableEq Node]
    [FinEnum Node] {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig)
    (aux : List Bool) (fuel : ℕ)
    (hdec : ∀ ts' st', (ts', st') ∈ (runFull S aux fuel).eval.support → ts'.output.isSome) :
    (run S aux fuel).eval none = 0 := by
  by_contra hne
  have hmem : none ∈ (run S aux fuel).eval.support := (PMF.mem_support_iff _ _).mpr hne
  supp_cases hmem [run] with ⟨⟨ts', st'⟩, hfull, hnone⟩
  have hsome := hdec ts' st' hfull
  rw [hnone] at hsome
  cases hsome

private theorem mem_support_initSystem {Node : Type} [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) {st₀ : SystemState S}
    (hmem : st₀ ∈ (initSystem S).eval.support) :
    st₀.env ∈ S.env.init.eval.support ∧
      ∀ i : Node, st₀.node i ∈ (S.comp i).init.eval.support := by
  rw [eval_initSystem] at hmem
  supp_cases hmem with ⟨e₀, he₀, vec, hvec, rfl⟩
  refine ⟨he₀, fun i => ?_⟩
  have hi := (ProbComp.mem_support_pi_iff _ vec).mp hvec (FinEnum.equiv i)
  have hcast : ∀ {a b : Node} (h : a = b) (v : (S.comp a).State),
      v ∈ (S.comp a).init.eval.support →
      cast (congrArg (fun j => (S.comp j).State) h) v ∈ (S.comp b).init.eval.support := by
    rintro a _ rfl v hv
    exact hv
  exact hcast ((FinEnum.equiv (α := Node)).symm_apply_apply i) (vec (FinEnum.equiv i)) hi

/-- **Global finite-fuel termination from `SubExitsWithin`**: if `S.env` is `m`-emission-bounded
and all non-environment nodes satisfy an initializable `SubExitsWithin` invariant with burst
budget `B`, then every supported execution of `runFull S aux fuel` decides once
`reactiveGlobalFuel m B ≤ fuel`. -/
theorem support_runFull_output_isSome_of_subExitsWithin {Node : Type} [DecidableEq Node]
    [FinEnum Node] {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) {m B fuel : ℕ}
    {Inv : SubCompState S.comp → Prop}
    (hEnv : S.env.EmitBounded m)
    (hInit : ∀ nSub, (∀ i, nSub i ∈ (S.comp i).init.eval.support) → Inv ⟨nSub, ∅⟩)
    (hExit : ∀ tok cs, Inv cs → SubExitsWithin S.comp S.wiring.toSubWiring Inv B tok cs)
    (hfuel : reactiveGlobalFuel m B ≤ fuel) (aux : List Bool)
    {ts' : SchedulerState envSig nodeSig} {st' : SystemState S}
    (hmem : (ts', st') ∈ (runFull S aux fuel).eval.support) :
    ts'.output.isSome := by
  obtain ⟨InvE, hInitE, hStepE⟩ := hEnv
  have hLoop : ∀ k {f : ℕ} {ts : SchedulerState envSig nodeSig} {st : SystemState S}
      {d : EnvDelivery envSig},
      ts.output = none → ts.token = .env d → InvE k st.env →
      Inv (projectSubState (Function.Embedding.refl Node) ts st) →
      k * (B + 1) + 1 ≤ f →
      ∀ ts'' st'', (ts'', st'') ∈ (runFrom S f ts st).eval.support → ts''.output.isSome := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro f ts st d ho htok hInvE hInvN hf ts'' st'' hrun
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [runFrom_succ_env S f' ho htok st] at hrun
      supp_cases hrun with ⟨⟨out, e'⟩, hhand, hrem⟩
      have hE := hStepE hInvE hhand
      cases out with
      | decide b =>
        rw [runFrom_of_output_isSome S f' (by simp only [SchedulerState.stepEnv_decide,
          Option.isSome_some])] at hrem
        supp_cases hrem
        simp only [SchedulerState.stepEnv_decide, Option.isSome_some]
      | emit p msg =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hInvE' : InvE k' e' := by simpa only [Nat.add_sub_cancel] using hE.2
        have hf' : k' * (B + 1) + (B + 1) ≤ f' := by
          rw [Nat.succ_mul] at hf
          omega
        let ts₁ := ts.stepEnv S.wiring (.emit p msg)
        let st₁ : SystemState S := { st with env := e' }
        cases hdest : S.wiring.fromEnv p with
        | toEnv q heq =>
          exact ih k' (Nat.lt_succ_self k') (f := f') (ts := ts₁) (st := st₁)
            (d := .deliver ⟨q, heq.symm ▸ msg⟩) ho
            (by simp only [ts₁, SchedulerState.stepEnv_emit, hdest, ActiveToken.ofDest])
            hInvE' hInvN (by omega) ts'' st'' hrem
        | toNode dst q heq =>
          have htok₁ : ts₁.token = .node dst ⟨q, heq.symm ▸ msg⟩ := by
            simp only [ts₁, SchedulerState.stepEnv_emit, hdest, ActiveToken.ofDest]
          obtain ⟨res, _, _, hle, hout, hExt, hInvN', htail⟩ :=
            support_runFrom_of_subExitsWithin S (Function.Embedding.refl Node) S.wiring.toSubWiring
              S.wiring.toSubWiring_matches (k := B) (fuel := f')
              (tok := ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩) (ts := ts₁) (st := st₁) (by omega) ho htok₁
              (hExit ⟨dst, ⟨q, heq.symm ▸ msg⟩⟩ _ hInvN) hrem
          obtain ⟨d', hd'⟩ := (ActiveToken.isOutside_refl_iff res.sched.token).mp hout
          exact ih k' (Nat.lt_succ_self k') (f := f' - res.steps) (d := d') (hExt.1.trans ho) hd'
            (hExt.2.1.symm ▸ hInvE') hInvN' (by omega) ts'' st'' htail
  supp_cases hmem [runFull] with ⟨st₀, hst₀, hrun⟩
  obtain ⟨he₀, hnode₀⟩ := mem_support_initSystem S hst₀
  have hInvN₀ : Inv (projectSubState (Function.Embedding.refl Node)
      (SchedulerState.initial aux) st₀) := by
    rw [projectSubState_initial]
    exact hInit st₀.node hnode₀
  exact hLoop m rfl rfl (hInitE st₀.env he₀) hInvN₀ hfuel ts' st' hrun

/-- **Global finite-fuel reactive termination**: if `S.env` is `m`-emission-bounded, every
component satisfies `CascadeBounded`, and `S.wiring.toSubWiring` satisfies `SubReactiveWiring`
for ranks `≤ R`, then every supported run of `runFull S aux fuel` decides once
`reactiveGlobalFuel m (reactiveBurstFuel rank t R) ≤ fuel`. -/
theorem support_runFull_output_isSome_of_reactive {Node : Type} [DecidableEq Node] [Fintype Node]
    [FinEnum Node] {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig)
    (specs : (i : Node) → CascadeSpec (nodeSig i)) (rank t : Node → ℕ) (m R fuel : ℕ)
    (hEnv : S.env.EmitBounded m)
    (hRank : ∀ i, rank i ≤ R)
    (hComp : ∀ i, (S.comp i).CascadeBounded (specs i) (t i))
    (hW : SubReactiveWiring S.wiring.toSubWiring specs rank)
    (hfuel : reactiveGlobalFuel m (reactiveBurstFuel rank t R) ≤ fuel) (aux : List Bool)
    {ts' : SchedulerState envSig nodeSig} {st' : SystemState S}
    (hmem : (ts', st') ∈ (runFull S aux fuel).eval.support) :
    ts'.output.isSome := by
  obtain ⟨Inv, hInit, hExit⟩ := subExitsWithin_of_subReactiveWiring
    S.comp S.wiring.toSubWiring specs rank t R hRank hComp hW
  exact support_runFull_output_isSome_of_subExitsWithin S hEnv hInit hExit hfuel aux hmem

/-- **Zero timeout probability for reactive systems**: under `EmitBounded`, `CascadeBounded`, and
`SubReactiveWiring`, `(run S aux fuel).eval none = 0` for all
`fuel ≥ reactiveGlobalFuel m (reactiveBurstFuel rank t R)`. -/
theorem eval_run_none_eq_zero_of_reactive {Node : Type} [DecidableEq Node] [Fintype Node]
    [FinEnum Node] {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig)
    (specs : (i : Node) → CascadeSpec (nodeSig i)) (rank t : Node → ℕ) (m R fuel : ℕ)
    (hEnv : S.env.EmitBounded m)
    (hRank : ∀ i, rank i ≤ R)
    (hComp : ∀ i, (S.comp i).CascadeBounded (specs i) (t i))
    (hW : SubReactiveWiring S.wiring.toSubWiring specs rank)
    (hfuel : reactiveGlobalFuel m (reactiveBurstFuel rank t R) ≤ fuel) (aux : List Bool) :
    (run S aux fuel).eval none = 0 :=
  eval_run_none_eq_zero_of_support_output_isSome S aux fuel fun _ _ hmem =>
    support_runFull_output_isSome_of_reactive S specs rank t m R fuel hEnv hRank hComp hW hfuel
      aux hmem

/-- **Exact fuel stabilization for reactive systems**: adding extra fuel above
`reactiveGlobalFuel m (reactiveBurstFuel rank t R)` leaves `runFull` (and hence `run` and `exec`)
identically unchanged. -/
theorem runFull_eq_of_reactive {Node : Type} [DecidableEq Node] [Fintype Node] [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig)
    (specs : (i : Node) → CascadeSpec (nodeSig i)) (rank t : Node → ℕ) (m R fuel : ℕ)
    (hEnv : S.env.EmitBounded m)
    (hRank : ∀ i, rank i ≤ R)
    (hComp : ∀ i, (S.comp i).CascadeBounded (specs i) (t i))
    (hW : SubReactiveWiring S.wiring.toSubWiring specs rank)
    (hfuel : reactiveGlobalFuel m (reactiveBurstFuel rank t R) ≤ fuel) (aux : List Bool) :
    runFull S aux fuel = runFull S aux (reactiveGlobalFuel m (reactiveBurstFuel rank t R)) :=
  runFull_eq_of_support_output_isSome S aux
    (fun _ _ hmem => support_runFull_output_isSome_of_reactive S specs rank t m R _ hEnv hRank
      hComp hW le_rfl aux hmem) hfuel

end GlobalTermination

/-! ### Section 3: Three-role `PushRole` specialization -/

section ThreeRoleReactive

/-- Standard cascade port classification for the adversary/simulator role in `execSystem`:
`.netReply` receives replies to sub-calls, while `.netQuery` issues downward sub-calls to
`.proto`. -/
@[expose] def pushAdvCascadeSpec (AIn AOut NIn NOut : Type) :
    CascadeSpec (pushAdvSig AIn AOut NIn NOut) where
  isReplyIn
    | .advQuery => false
    | .netReply => true
  isCallOut
    | .advReply => false
    | .netQuery => true

/-- **Three-role finite-fuel termination**: for any protocol `P`, any `tA`-cascade-bounded
adversary `A`, and any `m`-emission-bounded environment `Z`, every supported run of
`execSystem P A Z` decides within `reactiveGlobalFuel m (2 * tA + 3)` steps (hence stabilizes via
`runFull_eq_of_support_output_isSome` and has zero timeout via
`eval_run_none_eq_zero_of_support_output_isSome`). -/
theorem support_runFull_output_isSome_execSystem {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut))
    {m tA fuel : ℕ}
    (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) tA)
    (hfuel : reactiveGlobalFuel m (2 * tA + 3) ≤ fuel) (aux : List Bool)
    {ts' : SchedulerState (pushEnvSig PIn POut AIn AOut)
      (pushNodeSig PIn POut AIn AOut NIn NOut)}
    {st' : SystemState (execSystem P A Z)}
    (hmem : (ts', st') ∈ (runFull (execSystem P A Z) aux fuel).eval.support) :
    ts'.output.isSome := by
  let specs : (i : PushRole) → CascadeSpec (pushNodeSig PIn POut AIn AOut NIn NOut i)
    | .adv => pushAdvCascadeSpec AIn AOut NIn NOut
    | .proto => leafCascadeSpec (pushProtoSig PIn POut NIn NOut)
  let rank : PushRole → ℕ
    | .proto => 0
    | .adv => 1
  let budget : PushRole → ℕ
    | .proto => 0
    | .adv => tA
  have hW : SubReactiveWiring (execSystem P A Z).wiring.toSubWiring specs rank := by
    rintro (_ | _) (_ | _)
    · trivial
    · exact Nat.zero_lt_one
    · trivial
    · exact ⟨Nat.zero_lt_one, rfl⟩
  have hBudget : rankBudget rank budget 1 = tA := by
    unfold rankBudget
    rw [Fintype.sum_equiv pushRoleEquivFin2 _ (fun k : Fin 2 =>
      if rank (pushRoleEquivFin2.symm k) = 1 then budget (pushRoleEquivFin2.symm k) else 0)
      (fun i => by simp only [Equiv.symm_apply_apply])]
    simp only [Fin.sum_univ_two, pushRoleEquivFin2, Equiv.coe_fn_symm_mk, rank, budget,
      ↓reduceIte, zero_ne_one, add_zero]
  have hBurst : reactiveBurstFuel rank budget 1 = 2 * tA + 3 := by
    simp only [reactiveBurstFuel, hBudget]
    omega
  exact support_runFull_output_isSome_of_reactive (execSystem P A Z) specs rank budget m 1 fuel hZ
    (by rintro (_ | _) <;> decide)
    (by
      rintro (_ | _)
      · exact hA
      · exact PushComponent.cascadeBounded_leaf P)
    hW (hBurst ▸ hfuel) aux hmem

end ThreeRoleReactive

end Cslib.Crypto.Protocols.UC.TypedPush
