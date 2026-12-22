/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Compose
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Probability.PMF.Pullback
import CslibFrontier.Tactic.SuppCases

/-!
# Standalone Subsystem Burst Coupling and Contextual Substitution for `UC.TypedPush`

This module (`CslibFrontier/Crypto/Protocols/UC/TypedPush/SubBurstSim.lean`) provides
context-independent subsystem burst execution (`SubSystem.runBurstFrom`, `SubSystem.runBurst`),
relational burst equivalence (`SubBurstCoupling`), and contextual substitution under
`plugSystem ctx` over `Cslib.Crypto.Protocols.UC.TypedPush`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Compose.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/ReactiveTime.lean`, and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`), in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime ([Canetti2020], §3.1.2).

All definitions and theorems are original library infrastructure (no cited definition or result),
advancing `#8377`. This module does **not** prove Canetti's interactive-Turing-machine UC
composition theorem (Theorem 3 or Theorem 22 of [Canetti2020]): it makes no PPT or Word-RAM
running-time claims, models no cumulative import tokens or dynamic/multi-session instantiation, and
requires zero-error coupled standalone bursts (`SubBurstCoupling`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.SubSystem.EntersNode`: predicate ruling out zero-hop
  pass-through boundary entries.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubBurstExit`, `SubBurstExit.toActiveToken`,
  `StandaloneBurstResult`, `SubSystem.runBurstFrom`, `SubSystem.runBurst`: standalone budgeted
  subsystem burst semantics independent of any `AmbientContext`.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubBurstCoupling`: context-independent relational coupling of
  two subsystems sharing a boundary signature across standalone burst budgets `b₁` and `b₂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.stepBurstSimPlugSystemOfOne`: `StepBurstSim` with factor
  `max 1 b₂` induced by a `b₁ = 1` `SubBurstCoupling` between two `EntersNode` subsystems.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.subExitsWithin_iff_support_runBurstFrom`,
  `eval_runSubBurst_plugSystem_eq`: bridges relating standalone `SubSystem.runBurstFrom` to
  `SubExitsWithin` and `runSubBurst` inside `plugSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_le`,
  `eval_run_plugSystem_le_of_entersNode`: fuel-budgeted contextual substitution under arbitrary
  `AmbientContext` (factor `b₂ + 1` in general, tightened to `max 1 b₂` under `EntersNode`).
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_eq_of_none_eq_zero`: exact equality of
  `run` output distributions whenever both plugged systems have zero timeout mass.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_plugSystem_indistinguishableWithin`,
  `typedPush_plugSystem_indistinguishableWithin_of_entersNode`,
  `typedPush_plugSystem_indistinguishableWithin_of_none_eq_zero`: concrete
  `Game.IndistinguishableWithin` transfers under `plugSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_plugSystem_of_one`: initial-state
  coupling companion for `stepBurstSimPlugSystemOfOne`.

## Interface lemmas

`SubBurstCoupling.refl`, `SubBurstCoupling.ofSubExitsWithin`, `SubBurstCoupling.mono`,
`SubBurstCoupling.symm`, `SubBurstCoupling.trans`, `eval_exec_plugSystem_eq_of_none_eq_zero`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-- Predicate asserting that every boundary entry of `sub` routes into an internal component (no
zero-hop pass-through wires straight to a boundary exit). -/
@[expose] def SubSystem.EntersNode {Sub : Type} {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig) : Prop :=
  ∀ p : bdrySig.InPort, ∃ dst q h, sub.entry p = .toNode dst q h


/-! ### Standalone subsystem bursts, `SubBurstCoupling`, and contextual substitution -/

section SubBurstSubstitution

/-- Boundary exit outcome of a standalone subsystem burst: either a typed boundary emission
`.emit port msg`, or `.resume` (from `yield`, `halt`, or activating a halted internal node). -/
inductive SubBurstExit (bdrySig : PortSig) : Type where
  /-- Exit the subsystem on external output port `port` with message `msg`. -/
  | emit (port : bdrySig.OutPort) (msg : bdrySig.outMsg port)
  /-- Return control directly to the outer environment with `.resume`. -/
  | resume

/-- Route a `SubBurstExit` into the plugged system's `ActiveToken` via `fromSub`. -/
@[expose] def SubBurstExit.toActiveToken {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (fromSub : (q : bdrySig.OutPort) → WireDest envSig outSig (bdrySig.outMsg q)) :
    SubBurstExit bdrySig → ActiveToken envSig (Sum.elim outSig subSig)
  | .emit q msg => ActiveToken.ofDest (liftOuterDest (fromSub q)) msg
  | .resume => .env .resume

/-- Result of running a standalone subsystem burst (independent of any ambient context). -/
structure StandaloneBurstResult {Sub : Type} {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig) : Type where
  /-- Number of internal component activations executed. -/
  steps : ℕ
  /-- Boundary exit outcome (`none` if the step budget ran out inside `sub`). -/
  exit : Option (SubBurstExit bdrySig)
  /-- Post-burst internal component states and halted subset. -/
  state : SubCompState sub.comp

/-- Execute at most `k` internal activations of `sub` starting from internal token `tok` and
subsystem state `sc`, stopping as soon as the burst exits the boundary (`SubBurstExit`). -/
@[expose] def SubSystem.runBurstFrom {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) :
    ℕ → SubToken subSig → SubCompState sub.comp → ProbComp (StandaloneBurstResult sub)
  | 0, _, sc => pure ⟨0, none, sc⟩
  | k + 1, tok, sc =>
    if tok.node ∈ sc.halted then
      pure ⟨1, some .resume, sc⟩
    else do
      let x ← (sub.comp tok.node).handle tok.input (sc.node tok.node)
      let sc' : SubCompState sub.comp := { sc with node := Function.update sc.node tok.node x.2 }
      match x.1 with
      | .yield => pure ⟨1, some .resume, sc'⟩
      | .halt => pure ⟨1, some .resume, { sc' with halted := insert tok.node sc'.halted }⟩
      | .emit p msg =>
        match sub.wiring.fromSub tok.node p with
        | .toEnv q hq => pure ⟨1, some (.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)), sc'⟩
        | .toNode dst q hq => do
          let res ← sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc'
          return ⟨res.steps + 1, res.exit, res.state⟩

/-- Execute a standalone burst of `sub` (budget `k`) triggered by boundary entry `(p, msg)` from
subsystem state `sc` (independent of any `AmbientContext`). -/
@[expose] def SubSystem.runBurst {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (k : ℕ) (p : bdrySig.InPort) (msg : bdrySig.inMsg p) (sc : SubCompState sub.comp) :
    ProbComp (StandaloneBurstResult sub) :=
  match sub.entry p with
  | .toEnv q hq => pure ⟨0, some (.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)), sc⟩
  | .toNode dst q hq => sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc

/-- Exact equivalence between `BurstExit.SubExitsWithin` and standalone `SubSystem.runBurstFrom`
exiting on every supported path while preserving `Inv`. -/
theorem subExitsWithin_iff_support_runBurstFrom {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (Inv : SubCompState sub.comp → Prop) (k : ℕ) (tok : SubToken subSig)
    (sc : SubCompState sub.comp) :
    SubExitsWithin sub.comp sub.wiring Inv k tok sc ↔
      ∀ r ∈ (sub.runBurstFrom k tok sc).eval.support, r.exit.isSome ∧ Inv r.state := by
  induction k generalizing tok sc with
  | zero =>
    simp only [subExitsWithin_zero, SubSystem.runBurstFrom, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, forall_eq, Option.isSome_none, Bool.false_eq_true, false_and]
  | succ k ih =>
    by_cases hh : tok.node ∈ sc.halted
    · rw [subExitsWithin_succ_of_mem_halted hh]
      simp only [SubSystem.runBurstFrom, hh, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, forall_eq, Option.isSome_some, true_and]
    · rw [subExitsWithin_succ_of_not_mem_halted hh]
      simp only [SubSystem.runBurstFrom, hh, ↓reduceIte]
      constructor
      · intro hAll r hr
        supp_cases hr with ⟨⟨out, s'⟩, hhand, hcont⟩
        have hStep := hAll out s' hhand
        cases out with
        | yield | halt => supp_cases hcont; exact ⟨rfl, hStep⟩
        | emit p msg =>
          cases hw : sub.wiring.fromSub tok.node p with
          | toEnv q hq => simp only [hw] at hcont hStep; supp_cases hcont; exact ⟨rfl, hStep⟩
          | toNode dst q hq =>
            simp only [hw] at hcont hStep; supp_cases hcont with ⟨res, hres, rfl⟩
            exact (ih _ _).mp hStep res hres
      · intro hAll out s' hhand
        cases out with
        | yield =>
          refine (hAll ⟨1, some .resume, _⟩ ?_).2
          simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
          exact ⟨(PushOutcome.yield, s'), hhand, by
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]⟩
        | halt =>
          refine (hAll ⟨1, some .resume, _⟩ ?_).2
          simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
          exact ⟨(PushOutcome.halt, s'), hhand, by
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff]⟩
        | emit p msg =>
          cases hw : sub.wiring.fromSub tok.node p with
          | toEnv q hq =>
            simp only [hw]
            refine (hAll ⟨1, some (.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)), _⟩ ?_).2
            simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
            exact ⟨(PushOutcome.emit p msg, s'), hhand, by simp only [hw, ProbComp.eval_pure,
              PMF.mem_support_pure_iff]⟩
          | toNode dst q hq =>
            simp only [hw]
            refine (ih _ _).mpr fun res hres => hAll ⟨res.steps + 1, res.exit, res.state⟩ ?_
            simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
            exact ⟨(PushOutcome.emit p msg, s'), hhand, by
              simp only [hw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff]
              exact ⟨res, hres, rfl⟩⟩

private theorem runBurstFrom_steps_le {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (k : ℕ) (tok : SubToken subSig) (sc : SubCompState sub.comp)
    {r : StandaloneBurstResult sub} (hr : r ∈ (sub.runBurstFrom k tok sc).eval.support) :
    r.steps ≤ k ∧ (r.exit.isSome → 1 ≤ r.steps) := by
  induction k generalizing tok sc r with
  | zero =>
    supp_cases hr [SubSystem.runBurstFrom]
    exact ⟨le_rfl, fun h => nomatch h⟩
  | succ k ih =>
    by_cases hh : tok.node ∈ sc.halted
    · supp_cases hr [SubSystem.runBurstFrom, hh]
      exact ⟨Nat.succ_pos k, fun _ => le_rfl⟩
    · simp only [SubSystem.runBurstFrom, hh, ↓reduceIte] at hr
      supp_cases hr with ⟨⟨out, s'⟩, _, hcont⟩
      cases out with
      | yield | halt => supp_cases hcont; exact ⟨Nat.succ_pos k, fun _ => le_rfl⟩
      | emit p msg =>
        cases hw : sub.wiring.fromSub tok.node p with
        | toEnv q hq =>
          simp only [hw] at hcont; supp_cases hcont; exact ⟨Nat.succ_pos k, fun _ => le_rfl⟩
        | toNode dst q hq =>
          simp only [hw] at hcont; supp_cases hcont with ⟨res, hres, rfl⟩
          exact ⟨Nat.succ_le_succ (ih _ _ hres).1, fun _ => Nat.succ_pos _⟩

private theorem runBurstFrom_eq_of_exit_isSome {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (tok : SubToken subSig) (sc : SubCompState sub.comp)
    (hexit : ∀ r ∈ (sub.runBurstFrom k₁ tok sc).eval.support, r.exit.isSome) :
    sub.runBurstFrom k₂ tok sc = sub.runBurstFrom k₁ tok sc := by
  induction k₁ generalizing k₂ tok sc with
  | zero =>
    have h0 := hexit ⟨0, none, sc⟩ (by simp [SubSystem.runBurstFrom])
    cases h0
  | succ k₁ ih =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    by_cases hh : tok.node ∈ sc.halted
    · simp only [SubSystem.runBurstFrom, hh, ↓reduceIte]
    · simp only [SubSystem.runBurstFrom, hh, ↓reduceIte]
      refine OracleComp.bind_congr_on_support fun ⟨out, s'⟩ hx => ?_
      dsimp only
      cases out with
      | yield | halt => rfl
      | emit p msg =>
        cases hw : sub.wiring.fromSub tok.node p with
        | toEnv _ _ => simp only [hw]
        | toNode dst q hq =>
          simp only [hw]
          refine congrArg (· >>= _) (ih (Nat.le_of_succ_le_succ hle) _ _ fun res hres => ?_)
          refine hexit ⟨res.steps + 1, res.exit, res.state⟩ ?_
          simp only [SubSystem.runBurstFrom, hh, ↓reduceIte, ProbComp.eval_bind,
            PMF.mem_support_bind_iff]
          exact ⟨(.emit p msg, s'), (ProbComp.support_eval _).symm ▸ hx, by
            simp only [hw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff]
            exact ⟨res, hres, rfl⟩⟩

private theorem runBurst_eq_of_exit_isSome {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (p : bdrySig.InPort) (msg : bdrySig.inMsg p)
    (sc : SubCompState sub.comp)
    (hexit : ∀ r ∈ (sub.runBurst k₁ p msg sc).eval.support, r.exit.isSome) :
    sub.runBurst k₂ p msg sc = sub.runBurst k₁ p msg sc := by
  unfold SubSystem.runBurst at hexit ⊢
  cases he : sub.entry p with
  | toEnv _ _ => rfl
  | toNode dst q hq =>
    simp only [he] at hexit ⊢
    exact runBurstFrom_eq_of_exit_isSome sub hle _ sc hexit

/-- Project the subsystem component state and halted set out of a `plugSystem` configuration
without requiring `[Fintype Sub]` (avoiding `FinEnum`/`Fintype` diamonds). -/
private noncomputable def projectPlugSub {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub)) : SubCompState sub.comp where
  node s := st.node (.inr s)
  halted := ts.halted.preimage Sum.inr Sum.inr_injective.injOn

private theorem projectPlugSub_eq_projectSubState {Out Sub : Type} [DecidableEq Out]
    [DecidableEq Sub] [Fintype Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub)) :
    projectPlugSub ts st = projectSubState Function.Embedding.inr ts st := by
  refine congrArg (SubCompState.mk fun s => st.node (.inr s)) (Finset.ext fun s => ?_)
  simp only [Finset.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.inr_apply]

private theorem projectPlugSub_updateNode_inr {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub)) (i : Sub) (s' : (sub.comp i).State) :
    projectPlugSub ts (st.updateNode (.inr i) s') =
      { projectPlugSub ts st with node := Function.update (projectPlugSub ts st).node i s' } := by
  refine congrArg (fun n => SubCompState.mk n _) (funext fun j => ?_)
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    exact SystemState.updateNode_node_self st (.inr j) s'
  · rw [Function.update_of_ne hji]
    exact SystemState.updateNode_node_ne st (fun h => hji (Sum.inr.inj h)) s'

private theorem projectPlugSub_updateNode_inl {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    {ts ts' : SchedulerState envSig (Sum.elim outSig subSig)}
    (st : SystemState (plugSystem ctx sub)) (o : Out) (s' : (ctx.outComp o).State)
    (hh : ∀ s, Sum.inr s ∈ ts'.halted ↔ Sum.inr s ∈ ts.halted) :
    projectPlugSub ts' (st.updateNode (.inl o) s') = projectPlugSub ts st :=
  congrArg₂ SubCompState.mk
    (funext fun _ => SystemState.updateNode_node_ne st Sum.inr_ne_inl s')
    (Finset.ext fun s => by simp only [Finset.mem_preimage, hh s])

private theorem stepNode_plugSystem_toNode_token {Out Sub : Type}
    [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    {i dst : Sub} {p : (subSig i).OutPort} {q : (subSig dst).InPort}
    {hq : (subSig dst).inMsg q = (subSig i).outMsg p} (msg : (subSig i).outMsg p)
    (hw : sub.wiring.fromSub i p = .toNode dst q hq) :
    (ts.stepNode (plugSystem ctx sub).wiring (.inr i) (.emit p msg)).token =
      .node (.inr dst) ⟨q, hq.symm ▸ msg⟩ := by
  dsimp only [SchedulerState.stepNode, plugSystem]
  rw [hw]
  rfl

private theorem runBurstFrom_succ_toNode_exit_isSome {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} {sub : SubSystem bdrySig subSig}
    {k : ℕ} {tok : SubToken subSig} {sc : SubCompState sub.comp}
    (hh : tok.node ∉ sc.halted)
    {p : (subSig tok.node).OutPort} {msg : (subSig tok.node).outMsg p}
    {s' : (sub.comp tok.node).State}
    (hhand : (PushOutcome.emit p msg, s') ∈
      ((sub.comp tok.node).handle tok.input (sc.node tok.node)).eval.support)
    {dst : Sub} {q : (subSig dst).InPort}
    {hq : (subSig dst).inMsg q = (subSig tok.node).outMsg p}
    (hw : sub.wiring.fromSub tok.node p = .toNode dst q hq)
    (hexit : ∀ r ∈ (sub.runBurstFrom (k + 1) tok sc).eval.support, r.exit.isSome) :
    ∀ r ∈ (sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
      { sc with node := Function.update sc.node tok.node s' }).eval.support, r.exit.isSome :=
  fun r hr => hexit ⟨r.steps + 1, r.exit, r.state⟩ (by
    simp only [SubSystem.runBurstFrom, hh, ↓reduceIte, ProbComp.eval_bind,
      PMF.mem_support_bind_iff]
    exact ⟨(.emit p msg, s'), hhand, by
      simp only [hw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨r, hr, rfl⟩⟩)

/-- **Bridge between `ReactiveTime.runSubBurst` and standalone `SubSystem.runBurstFrom`**: whenever
`sub.runBurstFrom k` exits cleanly on every supported path, `runSubBurst (plugSystem ctx sub)
Function.Embedding.inr k` induces the exact same `(steps, exitToken, subState)` distribution. -/
theorem eval_runSubBurst_plugSystem_eq
    {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub] [Fintype Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (k : ℕ) (tok : SubToken subSig)
    {ts : SchedulerState envSig (Sum.elim outSig subSig)}
    {st : SystemState (plugSystem ctx sub)}
    (ho : ts.output = none) (htok : ts.token = .node (.inr tok.node) tok.input)
    (hexit : ∀ r ∈ (sub.runBurstFrom k tok
        (projectSubState Function.Embedding.inr ts st)).eval.support, r.exit.isSome) :
    (runSubBurst (plugSystem ctx sub) Function.Embedding.inr k ts st).eval.map
        (fun r =>
          (r.steps, r.sched.token, projectSubState Function.Embedding.inr r.sched r.state)) =
      (sub.runBurstFrom k tok (projectSubState Function.Embedding.inr ts st)).eval.map
        (fun r => (r.steps,
          match r.exit with
          | some ex => ex.toActiveToken ctx.fromSub
          | none => .env .resume,
          r.state)) := by
  induction k generalizing tok ts st with
  | zero =>
    exact (Bool.false_ne_true (Option.isSome_none.symm.trans
      (hexit ⟨0, none, projectSubState Function.Embedding.inr ts st⟩
        (by simp [SubSystem.runBurstFrom])))).elim
  | succ k ih =>
    have hmemImg : Sum.inr tok.node ∈ Finset.univ.image (Function.Embedding.inr (α := Out)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ tok.node)
    simp only [runSubBurst, ho, htok, hmemImg, ↓reduceIte]
    by_cases hh : Sum.inr tok.node ∈ ts.halted
    · have hhSub := (mem_projectSubState_halted Function.Embedding.inr ts st tok.node).mpr hh
      rw [step_node_of_mem_halted (plugSystem ctx sub) ho htok hh st, pure_bind,
        runSubBurst_of_isOutside _ _ k (by trivial) st, pure_bind]
      simp only [SubSystem.runBurstFrom, hhSub, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
        SubBurstExit.toActiveToken]
      rfl
    · have hhSub : tok.node ∉ (projectSubState Function.Embedding.inr ts st).halted :=
        fun h => hh ((mem_projectSubState_halted Function.Embedding.inr ts st tok.node).mp h)
      rw [step_node_of_not_mem_halted (plugSystem ctx sub) ho htok hh st]
      simp only [SubSystem.runBurstFrom, hhSub, ↓reduceIte, bind_assoc, ProbComp.eval_bind,
        PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨out, s'⟩ hhand => ?_
      have hUpd : projectSubState Function.Embedding.inr ts (st.updateNode (.inr tok.node) s') =
          ⟨Function.update (projectSubState Function.Embedding.inr ts st).node tok.node s',
            (projectSubState Function.Embedding.inr ts st).halted⟩ := by
        rw [← projectPlugSub_eq_projectSubState, ← projectPlugSub_eq_projectSubState]
        exact projectPlugSub_updateNode_inr ts st tok.node s'
      cases out with
      | yield =>
        rw [ProbComp.eval_pure, PMF.pure_bind, runSubBurst_of_isOutside _ _ k (by trivial)]
        simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, SubBurstExit.toActiveToken]
        exact congrArg (fun cs => PMF.pure (1, ActiveToken.env .resume, cs)) hUpd
      | halt =>
        rw [ProbComp.eval_pure, PMF.pure_bind, runSubBurst_of_isOutside _ _ k (by trivial)]
        simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, SubBurstExit.toActiveToken]
        have hSubH : projectSubState Function.Embedding.inr
            (ts.stepNode (plugSystem ctx sub).wiring (.inr tok.node) .halt)
            (st.updateNode (.inr tok.node) s') =
            { projectSubState Function.Embedding.inr ts st with
              node := Function.update (projectSubState Function.Embedding.inr ts st).node
                tok.node s'
              halted := insert tok.node (projectSubState Function.Embedding.inr ts st).halted } :=
          congrArg₂ SubCompState.mk (congrArg SubCompState.node hUpd) (Finset.ext fun j => by
            simp only [projectSubState, SchedulerState.stepNode, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Function.Embedding.inr_apply, Sum.inr.injEq])
        exact congrArg (fun cs => PMF.pure (1, ActiveToken.env .resume, cs)) hSubH
      | emit p msg =>
        cases hw : sub.wiring.fromSub tok.node p with
        | toEnv q hq =>
          have htokExit : (ts.stepNode (plugSystem ctx sub).wiring
              (.inr tok.node) (.emit p msg)).token =
              (SubBurstExit.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)).toActiveToken
                ctx.fromSub := by
            simp only [SchedulerState.stepNode_emit, plugSystem, hw]
            exact activeToken_ofDest_plugSubDest_toEnv ctx.fromSub q hq msg
          have hout : (ts.stepNode (plugSystem ctx sub).wiring (.inr tok.node)
              (.emit p msg)).token.IsOutside Function.Embedding.inr := by
            rw [htokExit]; dsimp only [SubBurstExit.toActiveToken, liftOuterDest]
            cases ctx.fromSub q with | toEnv _ _ => trivial | toNode _ _ _ => intro _ h; cases h
          rw [ProbComp.eval_pure, PMF.pure_bind, runSubBurst_of_isOutside _ _ k hout]
          simp only [hw, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, htokExit]
          exact congrArg (fun cs => PMF.pure (1,
            (SubBurstExit.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)).toActiveToken
              ctx.fromSub, cs)) hUpd
        | toNode dst q hq =>
          rw [ProbComp.eval_pure, PMF.pure_bind]
          have hrec := congrArg (PMF.map fun t : ℕ × _ => (t.1 + 1, t.2))
            (ih ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
              (ts := ts.stepNode (plugSystem ctx sub).wiring (.inr tok.node) (.emit p msg))
              (st := st.updateNode (.inr tok.node) s') ho
              (stepNode_plugSystem_toNode_token ts msg hw) fun r hr =>
              runBurstFrom_succ_toNode_exit_isSome hhSub hhand hw hexit r (hUpd ▸ hr))
          simp only [hw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
          have hRhs : (sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
              (projectSubState Function.Embedding.inr
                (ts.stepNode (plugSystem ctx sub).wiring (.inr tok.node) (.emit p msg))
                (st.updateNode (.inr tok.node) s'))).eval =
              (sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
                ⟨Function.update (projectSubState Function.Embedding.inr ts st).node tok.node s',
                  (projectSubState Function.Embedding.inr ts st).halted⟩).eval :=
            congrArg (fun sc => (sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc).eval) hUpd
          exact (PMF.bind_pure_comp _ _).trans
            ((PMF.map_comp _ _ _).symm.trans
              (((hrec.trans (PMF.map_comp _ _ _)).trans
                (congrArg (PMF.map fun r : StandaloneBurstResult sub =>
                  (r.steps + 1,
                    match r.exit with
                    | some ex => ex.toActiveToken ctx.fromSub
                    | none => .env .resume,
                    r.state)) hRhs)).trans (PMF.bind_pure_comp _ _).symm))

/-- Context-independent burst equivalence coupling two subsystems `sub₁` (burst budget `b₁`) and
`sub₂` (burst budget `b₂`) sharing boundary signature `bdrySig`. -/
structure SubBurstCoupling {Sub₁ Sub₂ : Type} [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {bdrySig : PortSig} {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (sub₁ : SubSystem bdrySig subSig₁) (sub₂ : SubSystem bdrySig subSig₂)
    (b₁ b₂ : ℕ) : Type where
  /-- Coupling relation on encapsulated subsystem states. -/
  Rel : SubCompState sub₁.comp → SubCompState sub₂.comp → Prop
  /-- Coupled initial subsystem state distribution supported on `Rel`. -/
  init_coupling : ∃ μ₀ : PMF (SubCompState sub₁.comp × SubCompState sub₂.comp),
    (∀ sc ∈ μ₀.support, Rel sc.1 sc.2) ∧
    μ₀.map Prod.fst = sub₁.initState.eval ∧
    μ₀.map Prod.snd = sub₂.initState.eval
  /-- From related states and any boundary entry `(p, msg)`, both standalone bursts exit cleanly
  with identical `SubBurstExit` and coupled post-burst states. -/
  burst_match : ∀ {sc₁ sc₂}, Rel sc₁ sc₂ → ∀ (p : bdrySig.InPort) (msg : bdrySig.inMsg p),
    ∃ μ : PMF (StandaloneBurstResult sub₁ × StandaloneBurstResult sub₂),
      (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧ Rel r.1.state r.2.state) ∧
      μ.map Prod.fst = (sub₁.runBurst b₁ p msg sc₁).eval ∧
      μ.map Prod.snd = (sub₂.runBurst b₂ p msg sc₂).eval

private theorem SubBurstCoupling.burst_exit_isSome {Sub₁ Sub₂ : Type}
    [DecidableEq Sub₁] [DecidableEq Sub₂] [FinEnum Sub₁] [FinEnum Sub₂]
    {bdrySig : PortSig} {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂)
    {sc₁ : SubCompState sub₁.comp} {sc₂ : SubCompState sub₂.comp}
    (hrel : c.Rel sc₁ sc₂) (p : bdrySig.InPort) (msg : bdrySig.inMsg p) :
    (∀ r ∈ (sub₁.runBurst b₁ p msg sc₁).eval.support, r.exit.isSome) ∧
      (∀ r ∈ (sub₂.runBurst b₂ p msg sc₂).eval.support, r.exit.isSome) := by
  obtain ⟨μ, hR, hF, hS⟩ := c.burst_match hrel p msg
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hF, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨pair, hp, rfl⟩
    exact (hR pair hp).1
  · rw [← hS, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨pair, hp, rfl⟩
    have hpr := hR pair hp
    exact hpr.2.1 ▸ hpr.1

/-- Reflexivity of `SubBurstCoupling` on any subsystem equipped with a reachable burst-exit
invariant `Inv`. -/
@[expose] def SubBurstCoupling.refl {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) (b : ℕ)
    (Inv : SubCompState sub.comp → Prop)
    (hInit : ∀ sc ∈ sub.initState.eval.support, Inv sc)
    (hExit : ∀ sc, Inv sc → ∀ (p : bdrySig.InPort) (msg : bdrySig.inMsg p),
      ∀ r ∈ (sub.runBurst b p msg sc).eval.support, r.exit.isSome ∧ Inv r.state) :
    SubBurstCoupling sub sub b b where
  Rel sc₁ sc₂ := sc₁ = sc₂ ∧ Inv sc₁
  init_coupling :=
    ⟨sub.initState.eval.map fun sc => (sc, sc),
      fun _ h => by supp_cases h with ⟨sc, hsc, rfl⟩; exact ⟨rfl, hInit sc hsc⟩,
      (PMF.map_comp ..).trans (PMF.map_id _),
      (PMF.map_comp ..).trans (PMF.map_id _)⟩
  burst_match := fun {sc₁ sc₂} ⟨heq, hInv⟩ p msg => by
    subst heq
    exact ⟨(sub.runBurst b p msg sc₁).eval.map fun r => (r, r),
      fun _ h => by
        supp_cases h with ⟨r, hr, rfl⟩
        exact ⟨(hExit sc₁ hInv p msg r hr).1, rfl, rfl, (hExit sc₁ hInv p msg r hr).2⟩,
      (PMF.map_comp ..).trans (PMF.map_id _),
      (PMF.map_comp ..).trans (PMF.map_id _)⟩

/-- Build a reflexive `SubBurstCoupling` directly from `BurstExit.SubExitsWithin` (for instance
discharged automatically by `subExitsWithin_of_subReactiveWiring`). -/
@[expose] def SubBurstCoupling.ofSubExitsWithin {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) (b : ℕ)
    (Inv : SubCompState sub.comp → Prop)
    (hInit : ∀ nSub, (∀ i, nSub i ∈ (sub.comp i).init.eval.support) → Inv ⟨nSub, ∅⟩)
    (hExit : ∀ tok sc, Inv sc → SubExitsWithin sub.comp sub.wiring Inv b tok sc) :
    SubBurstCoupling sub sub b b :=
  SubBurstCoupling.refl sub b Inv
    (fun sc hsc => by
      supp_cases hsc [SubSystem.initState] with ⟨vec, hvec, rfl⟩
      refine hInit _ fun i => ?_
      have hi := (ProbComp.mem_support_pi_iff _ vec).mp hvec (FinEnum.equiv i)
      have hcast : ∀ {a b : Sub} (h : a = b) (v : (sub.comp a).State),
          v ∈ (sub.comp a).init.eval.support →
          cast (congrArg (fun j => (sub.comp j).State) h) v ∈ (sub.comp b).init.eval.support := by
        rintro a _ rfl v hv; exact hv
      exact hcast ((FinEnum.equiv (α := Sub)).symm_apply_apply i) (vec (FinEnum.equiv i)) hi)
    (fun sc hInv p msg r hr => by
      unfold SubSystem.runBurst at hr
      cases he : sub.entry p with
      | toEnv q hq =>
        simp only [he, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr; exact ⟨rfl, hInv⟩
      | toNode dst q hq =>
        simp only [he] at hr
        exact (subExitsWithin_iff_support_runBurstFrom sub Inv b _ sc).mp (hExit _ sc hInv) r hr)

/-- Enlarging either burst budget preserves `SubBurstCoupling` (since exiting bursts stabilize). -/
@[expose] def SubBurstCoupling.mono {Sub₁ Sub₂ : Type} [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {bdrySig : PortSig} {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₁' b₂ b₂' : ℕ} (h₁ : b₁ ≤ b₁') (h₂ : b₂ ≤ b₂')
    (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) : SubBurstCoupling sub₁ sub₂ b₁' b₂' where
  Rel := c.Rel
  init_coupling := c.init_coupling
  burst_match hrel p msg := by
    obtain ⟨μ, hR, hF, hS⟩ := c.burst_match hrel p msg
    obtain ⟨hex₁, hex₂⟩ := c.burst_exit_isSome hrel p msg
    exact ⟨μ, hR,
      hF.trans (congrArg ProbComp.eval (runBurst_eq_of_exit_isSome sub₁ h₁ p msg _ hex₁).symm),
      hS.trans (congrArg ProbComp.eval (runBurst_eq_of_exit_isSome sub₂ h₂ p msg _ hex₂).symm)⟩

/-- Symmetry of `SubBurstCoupling`. -/
@[expose] def SubBurstCoupling.symm {Sub₁ Sub₂ : Type} [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {bdrySig : PortSig} {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) : SubBurstCoupling sub₂ sub₁ b₂ b₁ where
  Rel sc₂ sc₁ := c.Rel sc₁ sc₂
  init_coupling := by
    obtain ⟨μ₀, hR, hF, hS⟩ := c.init_coupling
    refine ⟨μ₀.map Prod.swap, fun p hp => ?_, by rw [PMF.map_comp]; exact hS,
      by rw [PMF.map_comp]; exact hF⟩
    supp_cases hp with ⟨q, hq, rfl⟩; exact hR q hq
  burst_match hrel p msg := by
    obtain ⟨μ, hR, hF, hS⟩ := c.burst_match hrel p msg
    refine ⟨μ.map Prod.swap, fun r hr => ?_, by rw [PMF.map_comp]; exact hS,
      by rw [PMF.map_comp]; exact hF⟩
    supp_cases hr with ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hR q hq; exact ⟨h2 ▸ h1, h2.symm, h3⟩

/-- Transitivity of `SubBurstCoupling` across arbitrary intermediate burst budgets `(b₂, b₂')`. -/
@[expose] def SubBurstCoupling.trans {Sub₁ Sub₂ Sub₃ : Type}
    [DecidableEq Sub₁] [DecidableEq Sub₂] [DecidableEq Sub₃]
    [FinEnum Sub₁] [FinEnum Sub₂] [FinEnum Sub₃]
    {bdrySig : PortSig} {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {subSig₃ : Sub₃ → PortSig}
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {sub₃ : SubSystem bdrySig subSig₃} {b₁ b₂ b₂' b₃ : ℕ}
    (c₁₂ : SubBurstCoupling sub₁ sub₂ b₁ b₂) (c₂₃ : SubBurstCoupling sub₂ sub₃ b₂' b₃) :
    SubBurstCoupling sub₁ sub₃ b₁ b₃ where
  Rel sc₁ sc₃ := ∃ sc₂, c₁₂.Rel sc₁ sc₂ ∧ c₂₃.Rel sc₂ sc₃
  init_coupling := by
    obtain ⟨μ₁₂, hR₁₂, hF₁₂, hS₁₂⟩ := c₁₂.init_coupling
    obtain ⟨μ₂₃, hR₂₃, hF₂₃, hS₂₃⟩ := c₂₃.init_coupling
    obtain ⟨μ₁₃, hSup, hF, hS⟩ := PMF.glue_couplings μ₁₂ μ₂₃ (hF₂₃.trans hS₁₂.symm)
    exact ⟨μ₁₃, fun p hp => by
      obtain ⟨sc₂, h1, h2⟩ := hSup p hp; exact ⟨sc₂, hR₁₂ _ h1, hR₂₃ _ h2⟩,
      hF.trans hF₁₂, hS.trans hS₂₃⟩
  burst_match := by
    rintro sc₁ sc₃ ⟨sc₂, h₁₂, h₂₃⟩ p msg
    obtain ⟨μ₁₂, hR₁₂, hF₁₂, hS₁₂⟩ := (c₁₂.mono le_rfl (le_max_left b₂ b₂')).burst_match h₁₂ p msg
    obtain ⟨μ₂₃, hR₂₃, hF₂₃, hS₂₃⟩ := (c₂₃.mono (le_max_right b₂ b₂') le_rfl).burst_match h₂₃ p msg
    obtain ⟨μ₁₃, hSup, hF, hS⟩ := PMF.glue_couplings μ₁₂ μ₂₃ (hF₂₃.trans hS₁₂.symm)
    refine ⟨μ₁₃, fun r hr => ?_, hF.trans hF₁₂, hS.trans hS₂₃⟩
    obtain ⟨r₂, h1, h2⟩ := hSup r hr
    obtain ⟨ha1, ha2, ha3⟩ := hR₁₂ _ h1
    obtain ⟨_, hb2, hb3⟩ := hR₂₃ _ h2
    exact ⟨ha1, ha2.trans hb2, ⟨r₂.state, ha3, hb3⟩⟩

/-! #### Private scheduler-congruence and plugged-burst unpacking helpers -/

private theorem eval_runFrom_output_congr {Node : Type} [DecidableEq Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) (fuel : ℕ)
    {ts₁ ts₂ : SchedulerState envSig nodeSig} (st : SystemState S)
    (htok : ts₁.token = ts₂.token) (hhalt : ts₁.halted = ts₂.halted)
    (hout : ts₁.output = ts₂.output) :
    (runFrom S fuel ts₁ st).eval.map (·.1.output) =
      (runFrom S fuel ts₂ st).eval.map (·.1.output) := by
  induction fuel generalizing ts₁ ts₂ st with
  | zero => simp only [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, hout]
  | succ fuel ih =>
    cases ho₁ : ts₁.output with
    | some c =>
      have ho₂ : ts₂.output = some c := hout.symm.trans ho₁
      rw [runFrom_of_output_isSome S _ (by simp only [ho₁, Option.isSome_some]),
        runFrom_of_output_isSome S _ (by simp only [ho₂, Option.isSome_some])]
      simp only [ProbComp.eval_pure, PMF.pure_map, ho₁, ho₂]
    | none =>
      have ho₂ : ts₂.output = none := hout.symm.trans ho₁
      cases ht₁ : ts₁.token with
      | env d =>
        have ht₂ : ts₂.token = .env d := htok.symm.trans ht₁
        rw [runFrom_succ_env S fuel ho₁ ht₁, runFrom_succ_env S fuel ho₂ ht₂,
          ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨out, e'⟩ => ih { st with env := e' } ?_ ?_ ?_)
        · cases out <;> simp only [SchedulerState.stepEnv_emit, SchedulerState.stepEnv_decide, htok]
        · cases out <;>
            simp only [SchedulerState.stepEnv_emit, SchedulerState.stepEnv_decide, hhalt]
        · cases out <;> simp only [SchedulerState.stepEnv_emit, SchedulerState.stepEnv_decide, hout]
      | node i inp =>
        have ht₂ : ts₂.token = .node i inp := htok.symm.trans ht₁
        by_cases hi : i ∈ ts₁.halted
        · rw [runFrom_succ_node_of_mem_halted S fuel ho₁ ht₁ hi,
            runFrom_succ_node_of_mem_halted S fuel ho₂ ht₂ (hhalt ▸ hi)]
          exact ih st rfl hhalt hout
        · rw [runFrom_succ_node S fuel ho₁ ht₁ hi,
            runFrom_succ_node S fuel ho₂ ht₂ (hhalt ▸ hi),
            ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
          refine congrArg _ (funext fun ⟨out, s'⟩ => ih (st.updateNode i s') ?_ ?_ ?_)
          · cases out <;> simp only [SchedulerState.stepNode_emit, SchedulerState.stepNode_yield,
              SchedulerState.stepNode_halt]
          · cases out <;> simp only [SchedulerState.stepNode_emit, SchedulerState.stepNode_yield,
              SchedulerState.stepNode_halt, hhalt]
          · cases out <;> simp only [SchedulerState.stepNode_emit, SchedulerState.stepNode_yield,
              SchedulerState.stepNode_halt, hout]

private def applySubSched {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (ex : SubBurstExit bdrySig) (sc : SubCompState sub.comp) :
    SchedulerState envSig (Sum.elim outSig subSig) :=
  { ts with
    token := ex.toActiveToken ctx.fromSub
    halted := (ts.halted.filter (·.isLeft)) ∪ sc.halted.map Function.Embedding.inr }

private def applySubState {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (st : SystemState (plugSystem ctx sub)) (sc : SubCompState sub.comp) :
    SystemState (plugSystem ctx sub) where
  env := st.env
  node
    | .inl o => st.node (.inl o)
    | .inr s => sc.node s

private theorem applySub_project {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub))
    (ex : SubBurstExit bdrySig) (sc : SubCompState sub.comp) :
    projectPlugSub (applySubSched (ctx := ctx) ts ex sc) (applySubState st sc) = sc ∧
      (∀ o : Out, Sum.inl o ∈ (applySubSched (ctx := ctx) ts ex sc).halted ↔
        Sum.inl o ∈ ts.halted) := by
  refine ⟨congrArg (SubCompState.mk sc.node) (Finset.ext fun s => ?_), fun o => ?_⟩
  · simp only [applySubSched, Finset.mem_preimage, Finset.mem_union, Finset.mem_filter,
      Finset.mem_map, Function.Embedding.inr_apply, Sum.isLeft_inr, Bool.false_eq_true, and_false,
      false_or, Sum.inr.injEq, exists_eq_right]
  · simp only [applySubSched, Finset.mem_union, Finset.mem_filter, Finset.mem_map,
      Function.Embedding.inr_apply, Sum.isLeft_inl, and_true, reduceCtorEq, and_false,
      exists_false, or_false]

private theorem applySubState_self {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub)) :
    applySubState st (projectPlugSub ts st) = st :=
  congrArg (SystemState.mk st.env) (funext fun x => by rcases x with o | s <;> rfl)

private theorem applySubState_updateNode_inr {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub)) (i : Sub) (s' : (sub.comp i).State)
    (hSet : Finset Sub) :
    applySubState st ⟨Function.update (projectPlugSub ts st).node i s', hSet⟩ =
      st.updateNode (.inr i) s' :=
  congrArg (SystemState.mk st.env) (funext fun x => by
    rcases x with o | s
    · exact (SystemState.updateNode_node_ne st Sum.inl_ne_inr s').symm
    · by_cases hs : s = i
      · subst hs
        dsimp only [applySubState]
        rw [Function.update_self]
        exact (SystemState.updateNode_node_self st (.inr s) s').symm
      · dsimp only [applySubState]
        rw [Function.update_of_ne hs]
        exact (SystemState.updateNode_node_ne st (fun h => hs (Sum.inr.inj h)) s').symm)

private theorem applySubSched_halted_self {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub)) (ex : SubBurstExit bdrySig)
    (nSub : (i : Sub) → (sub.comp i).State) :
    (applySubSched (ctx := ctx) ts ex ⟨nSub, (projectPlugSub ts st).halted⟩).halted = ts.halted :=
  Finset.ext fun x => by rcases x with o | s <;> simp [applySubSched, projectPlugSub]

private theorem applySub_step_congr {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {sub : SubSystem bdrySig subSig}
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub))
    (i : Sub) (out : PushOutcome (subSig i)) (s' : (sub.comp i).State) :
    (∀ (ex : SubBurstExit bdrySig) (sc : SubCompState sub.comp),
        (applySubSched (ctx := ctx) (ts.stepNode (plugSystem ctx sub).wiring (.inr i) out)
          ex sc).halted = (applySubSched (ctx := ctx) ts ex sc).halted) ∧
      (∀ sc : SubCompState sub.comp,
        applySubState (st.updateNode (.inr i) s') sc = applySubState st sc) := by
  refine ⟨fun ex sc => Finset.ext fun x => ?_, fun sc => congrArg (SystemState.mk st.env)
    (funext fun x => ?_)⟩
  · rcases x with o | s
    · cases out <;> simp [applySubSched, SchedulerState.stepNode]
    · simp only [applySubSched, Finset.mem_union, Finset.mem_filter, Sum.isLeft_inr,
        Bool.false_eq_true, and_false, false_or]
  · rcases x with o | s
    · exact SystemState.updateNode_node_ne st Sum.inl_ne_inr s'
    · rfl

private theorem eval_runFrom_plugSystem_burstFrom {Out Sub : Type}
    [DecidableEq Out] [DecidableEq Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (k : ℕ) :
    ∀ (f : ℕ) (tok : SubToken subSig)
      (ts : SchedulerState envSig (Sum.elim outSig subSig))
      (st : SystemState (plugSystem ctx sub)),
      ts.output = none → ts.token = .node (.inr tok.node) tok.input →
      (∀ r ∈ (sub.runBurstFrom k tok (projectPlugSub ts st)).eval.support, r.exit.isSome) →
      (runFrom (plugSystem ctx sub) f ts st).eval.map (·.1.output) =
        (sub.runBurstFrom k tok (projectPlugSub ts st)).eval.bind fun r =>
          match r.exit with
          | some ex =>
            if r.steps ≤ f then
              (runFrom (plugSystem ctx sub) (f - r.steps)
                (applySubSched (ctx := ctx) ts ex r.state)
                (applySubState st r.state)).eval.map (·.1.output)
            else PMF.pure none
          | none => PMF.pure none := by
  induction k with
  | zero =>
    intro _ _ ts st _ _ hexit
    exact (Bool.false_ne_true (Option.isSome_none.symm.trans
      (hexit ⟨0, none, projectPlugSub ts st⟩ (by simp [SubSystem.runBurstFrom])))).elim
  | succ k ih =>
    intro f tok ts st ho htok hexit
    cases f with
    | zero =>
      rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, ho]
      refine (PMF.bind_const _ (PMF.pure none)).symm.trans
        (PMF.bind_congr_on_support _ _ _ fun r hr => ?_)
      have hpos := (runBurstFrom_steps_le sub (k + 1) tok _ hr).2 (hexit r hr)
      cases r.exit with
      | none => rfl
      | some _ => simp only [show ¬ r.steps ≤ 0 by omega, ↓reduceIte]
    | succ f' =>
      by_cases hh : Sum.inr tok.node ∈ ts.halted
      · have hhSub : tok.node ∈ (projectPlugSub ts st).halted := by
          simp only [projectPlugSub, Finset.mem_preimage, hh]
        rw [runFrom_succ_node_of_mem_halted (plugSystem ctx sub) f' ho htok hh st]
        simp only [SubSystem.runBurstFrom, hhSub, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
          Nat.succ_sub_one, applySubState_self]
        exact eval_runFrom_output_congr (plugSystem ctx sub) f' st rfl
          (applySubSched_halted_self ts st .resume _).symm rfl
      · have hhSub : tok.node ∉ (projectPlugSub ts st).halted :=
          fun h => hh (by simpa only [projectPlugSub, Finset.mem_preimage] using h)
        rw [runFrom_succ_node (plugSystem ctx sub) f' ho htok hh st,
          ProbComp.eval_bind, PMF.map_bind]
        simp only [SubSystem.runBurstFrom, hhSub, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨out, s'⟩ hhand => ?_
        have hUpd := projectPlugSub_updateNode_inr ts st tok.node s'
        have hcongr := applySub_step_congr ts st tok.node out s'
        have h1le : 1 ≤ f' + 1 := Nat.succ_le_succ (Nat.zero_le f')
        let st' := st.updateNode (.inr tok.node) s'
        let ts' := ts.stepNode (plugSystem ctx sub).wiring (.inr tok.node) out
        let n' := Function.update (projectPlugSub ts st).node tok.node s'
        have hstep (ex : SubBurstExit bdrySig) (hSet : Finset Sub)
            (ht : ts'.token = (applySubSched (ctx := ctx) ts ex ⟨n', hSet⟩).token)
            (hh' : ts'.halted = (applySubSched (ctx := ctx) ts ex ⟨n', hSet⟩).halted) :
            (runFrom (plugSystem ctx sub) f' ts' st').eval.map (·.1.output) =
            (runFrom (plugSystem ctx sub) f' (applySubSched (ctx := ctx) ts ex ⟨n', hSet⟩)
              (applySubState st ⟨n', hSet⟩)).eval.map (·.1.output) :=
          (eval_runFrom_output_congr (plugSystem ctx sub) f' st' ht hh'
            (by cases out <;> rfl)).trans
            (congrArg (fun s => (runFrom (plugSystem ctx sub) f'
              (applySubSched (ctx := ctx) ts ex ⟨n', hSet⟩) s).eval.map (·.1.output))
              (applySubState_updateNode_inr ts st tok.node s' hSet).symm)
        cases out with
        | yield =>
          simp only [ProbComp.eval_pure, PMF.pure_bind, h1le, ↓reduceIte, Nat.succ_sub_one]
          exact hstep .resume _ rfl (applySubSched_halted_self ts st .resume _).symm
        | halt =>
          simp only [ProbComp.eval_pure, PMF.pure_bind, h1le, ↓reduceIte, Nat.succ_sub_one]
          exact hstep .resume _ rfl (Finset.ext fun x => by
            rcases x with o | s <;>
              simp [ts', applySubSched, projectPlugSub])
        | emit p msg =>
          cases hw : sub.wiring.fromSub tok.node p with
          | toEnv q hq =>
            simp only [hw, ProbComp.eval_pure, PMF.pure_bind, h1le, ↓reduceIte, Nat.succ_sub_one]
            exact hstep (.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)) _
              ((congrArg (fun d => ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg) hw).trans
                (activeToken_ofDest_plugSubDest_toEnv ctx.fromSub q hq msg))
              (applySubSched_halted_self ts st _ _).symm
          | toNode dst q hq =>
            rw [ih f' ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
              (ts.stepNode (plugSystem ctx sub).wiring (.inr tok.node) (.emit p msg))
              (st.updateNode (.inr tok.node) s') ho
              (stepNode_plugSystem_toNode_token ts msg hw) fun r hr =>
              runBurstFrom_succ_toNode_exit_isSome hhSub hhand hw hexit r (hUpd ▸ hr)]
            simp only [hw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
              ← hUpd]
            refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
            cases r.exit with
            | none => rfl
            | some ex =>
              simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
              split_ifs
              · rw [hcongr.2 r.state]
                exact eval_runFrom_output_congr (plugSystem ctx sub) (f' - r.steps) _ rfl
                  (hcongr.1 ex r.state) rfl
              · rfl

private theorem eval_runFrom_plugSystem_entry {Out Sub : Type}
    [DecidableEq Out] [DecidableEq Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (k f : ℕ) (p : bdrySig.InPort) (msg : bdrySig.inMsg p)
    (ts : SchedulerState envSig (Sum.elim outSig subSig))
    (st : SystemState (plugSystem ctx sub))
    (ho : ts.output = none)
    (htok : ts.token = ActiveToken.ofDest
      (plugCtxDest ctx.fromSub sub.entry (.toSub p rfl)) msg)
    (hexit : ∀ r ∈ (sub.runBurst k p msg (projectPlugSub ts st)).eval.support, r.exit.isSome) :
    (runFrom (plugSystem ctx sub) f ts st).eval.map (·.1.output) =
      (sub.runBurst k p msg (projectPlugSub ts st)).eval.bind fun r =>
        match r.exit with
        | some ex =>
          if r.steps ≤ f then
            (runFrom (plugSystem ctx sub) (f - r.steps)
              (applySubSched (ctx := ctx) ts ex r.state)
              (applySubState st r.state)).eval.map (·.1.output)
          else PMF.pure none
        | none => PMF.pure none := by
  unfold SubSystem.runBurst at hexit ⊢
  cases he : sub.entry p with
  | toEnv q hq =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      applySubState_self]
    exact eval_runFrom_output_congr (plugSystem ctx sub) f st
      ((htok.trans (congrArg (fun d => ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg)
        he)).trans (activeToken_ofDest_plugSubDest_toEnv ctx.fromSub q hq msg))
      (applySubSched_halted_self ts st _ _).symm rfl
  | toNode dst q hq =>
    simp only [he] at hexit
    exact eval_runFrom_plugSystem_burstFrom ctx sub k f ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ ts st
      ho (htok.trans (congrArg (fun d => ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg) he))
      hexit

private def PlugOuterRel {Out Sub₁ Sub₂ : Type}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    (Rel : SubCompState sub₁.comp → SubCompState sub₂.comp → Prop)
    (ts₁ : SchedulerState envSig (Sum.elim outSig subSig₁))
    (st₁ : SystemState (plugSystem ctx sub₁))
    (ts₂ : SchedulerState envSig (Sum.elim outSig subSig₂))
    (st₂ : SystemState (plugSystem ctx sub₂)) : Prop :=
  ts₁.output = ts₂.output ∧
    st₁.env = st₂.env ∧
    (∀ o : Out, st₁.node (.inl o) = st₂.node (.inl o)) ∧
    (∀ o : Out, Sum.inl o ∈ ts₁.halted ↔ Sum.inl o ∈ ts₂.halted) ∧
    Rel (projectPlugSub ts₁ st₁) (projectPlugSub ts₂ st₂) ∧
    ((∃ d, ts₁.token = .env d ∧ ts₂.token = .env d) ∨
      (∃ o inp, ts₁.token = .node (.inl o) inp ∧ ts₂.token = .node (.inl o) inp))

private theorem plugOuterRel_of_exit {Out Sub₁ Sub₂ : Type} [DecidableEq Out]
    [DecidableEq Sub₁] [DecidableEq Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig}
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {Rel : SubCompState sub₁.comp → SubCompState sub₂.comp → Prop}
    {ts₁ : SchedulerState envSig (Sum.elim outSig subSig₁)}
    {st₁ : SystemState (plugSystem ctx sub₁)}
    {ts₂ : SchedulerState envSig (Sum.elim outSig subSig₂)}
    {st₂ : SystemState (plugSystem ctx sub₂)}
    (ho : ts₁.output = ts₂.output) (he : st₁.env = st₂.env)
    (hnode : ∀ o, st₁.node (.inl o) = st₂.node (.inl o))
    (hhalt : ∀ o, Sum.inl o ∈ ts₁.halted ↔ Sum.inl o ∈ ts₂.halted)
    (ex : SubBurstExit bdrySig) {sc₁ : SubCompState sub₁.comp} {sc₂ : SubCompState sub₂.comp}
    (hRel : Rel sc₁ sc₂) :
    PlugOuterRel ctx Rel
      (applySubSched (ctx := ctx) ts₁ ex sc₁) (applySubState st₁ sc₁)
      (applySubSched (ctx := ctx) ts₂ ex sc₂) (applySubState st₂ sc₂) := by
  have hp₁ := applySub_project ts₁ st₁ ex sc₁
  have hp₂ := applySub_project ts₂ st₂ ex sc₂
  refine ⟨ho, he, hnode, fun o => (hp₁.2 o).trans ((hhalt o).trans (hp₂.2 o).symm),
    hp₁.1.symm ▸ hp₂.1.symm ▸ hRel, ?_⟩
  cases ex with
  | resume => exact Or.inl ⟨.resume, rfl, rfl⟩
  | emit q msg =>
    dsimp only [applySubSched, SubBurstExit.toActiveToken, liftOuterDest]
    cases ctx.fromSub q with
    | toEnv r hr => exact Or.inl ⟨.deliver ⟨r, hr.symm ▸ msg⟩, rfl, rfl⟩
    | toNode o r hr => exact Or.inr ⟨o, ⟨r, hr.symm ▸ msg⟩, rfl, rfl⟩

private theorem updateNode_inl_eq {Out Sub₁ Sub₂ : Type} [DecidableEq Out]
    [DecidableEq Sub₁] [DecidableEq Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig}
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {st₁ : SystemState (plugSystem ctx sub₁)} {st₂ : SystemState (plugSystem ctx sub₂)}
    (hnode : ∀ o, st₁.node (.inl o) = st₂.node (.inl o)) (o : Out) (s' : (ctx.outComp o).State) :
    ∀ o', (st₁.updateNode (.inl o) s').node (.inl o') =
      (st₂.updateNode (.inl o) s').node (.inl o') := fun o' => by
  by_cases ho' : o' = o
  · subst ho'
    exact (SystemState.updateNode_node_self st₁ (.inl o') s').trans
      (SystemState.updateNode_node_self st₂ (.inl o') s').symm
  · exact (SystemState.updateNode_node_ne st₁ (fun h => ho' (Sum.inl.inj h)) s').trans
      ((hnode o').trans
        (SystemState.updateNode_node_ne st₂ (fun h => ho' (Sum.inl.inj h)) s').symm)

private theorem eval_runFrom_plugSystem_ctxDest {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ K : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂)
    (hK : 1 ≤ K ∧ (∀ p msg sc₁ sc₂ r₁ r₂, c.Rel sc₁ sc₂ →
      r₁ ∈ (sub₁.runBurst b₁ p msg sc₁).eval.support →
      r₂ ∈ (sub₂.runBurst b₂ p msg sc₂).eval.support →
      1 + r₂.steps ≤ (1 + r₁.steps) * K))
    {n : ℕ} {M : Type} (dest : CtxDest envSig outSig bdrySig M) (msg : M)
    {ts₁ : SchedulerState envSig (Sum.elim outSig subSig₁)}
    {st₁ : SystemState (plugSystem ctx sub₁)}
    {ts₂ : SchedulerState envSig (Sum.elim outSig subSig₂)}
    {st₂ : SystemState (plugSystem ctx sub₂)}
    (ho₁ : ts₁.output = none) (ho₂ : ts₂.output = none) (he : st₁.env = st₂.env)
    (hnode : ∀ o, st₁.node (.inl o) = st₂.node (.inl o))
    (hhalt : ∀ o, Sum.inl o ∈ ts₁.halted ↔ Sum.inl o ∈ ts₂.halted)
    (hRel : c.Rel (projectPlugSub ts₁ st₁) (projectPlugSub ts₂ st₂))
    (htok₁ : ts₁.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry dest) msg)
    (htok₂ : ts₂.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry dest) msg)
    (ih : ∀ m ≤ n, ∀ ts₁' st₁' ts₂' st₂', PlugOuterRel ctx c.Rel ts₁' st₁' ts₂' st₂' →
      ∀ b, ((runFrom (plugSystem ctx sub₁) m ts₁' st₁').eval.map (·.1.output)) (some b) ≤
        ((runFrom (plugSystem ctx sub₂) (m * K) ts₂' st₂').eval.map (·.1.output)) (some b))
    (b : Bool) :
    ((runFrom (plugSystem ctx sub₁) n ts₁ st₁).eval.map (·.1.output)) (some b) ≤
      ((runFrom (plugSystem ctx sub₂) ((n + 1) * K - 1) ts₂ st₂).eval.map
        (·.1.output)) (some b) := by
  cases dest with
  | toEnv p h =>
    refine (ih n le_rfl ts₁ st₁ ts₂ st₂
      ⟨ho₁.trans ho₂.symm, he, hnode, hhalt, hRel,
        Or.inl ⟨.deliver ⟨p, h.symm ▸ msg⟩, htok₁, htok₂⟩⟩ b).trans ?_
    exact eval_runFrom_some_mono (plugSystem ctx sub₂) (by rw [Nat.succ_mul]; omega) _ _ b
  | toOuter o p h =>
    refine (ih n le_rfl ts₁ st₁ ts₂ st₂
      ⟨ho₁.trans ho₂.symm, he, hnode, hhalt, hRel,
        Or.inr ⟨o, ⟨p, h.symm ▸ msg⟩, htok₁, htok₂⟩⟩ b).trans ?_
    exact eval_runFrom_some_mono (plugSystem ctx sub₂) (by rw [Nat.succ_mul]; omega) _ _ b
  | toSub p h =>
    obtain ⟨μ, hR, hF, hS⟩ := c.burst_match hRel p (h.symm ▸ msg)
    obtain ⟨hex₁, hex₂⟩ := c.burst_exit_isSome hRel p (h.symm ▸ msg)
    rw [eval_runFrom_plugSystem_entry ctx sub₁ b₁ n p (h.symm ▸ msg) ts₁ st₁ ho₁
        (htok₁.trans (plugCtxDest_toSub_cast ctx.fromSub sub₁.entry p h msg)) hex₁,
      eval_runFrom_plugSystem_entry ctx sub₂ b₂ ((n + 1) * K - 1) p (h.symm ▸ msg) ts₂ st₂ ho₂
        (htok₂.trans (plugCtxDest_toSub_cast ctx.fromSub sub₂.entry p h msg)) hex₂,
      ← hF, ← hS, PMF.bind_map, PMF.bind_map]
    refine PMF.bind_apply_mono_on_support μ (some b) fun pair hpair => ?_
    obtain ⟨hSome, hExEq, hPost⟩ := hR pair hpair
    obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp hSome
    simp only [Function.comp_apply, hex, ← hExEq]
    have hleK := hK.2 p (h.symm ▸ msg) _ _ pair.1 pair.2 hRel
      (hF ▸ PMF.support_map Prod.fst μ ▸ Set.mem_image_of_mem Prod.fst hpair)
      (hS ▸ PMF.support_map Prod.snd μ ▸ Set.mem_image_of_mem Prod.snd hpair)
    split_ifs with hle₁ hle₂
    · have h1 : (n - pair.1.steps) * K + (1 + pair.1.steps) * K = (n + 1) * K := by
        rw [← Nat.add_mul]; congr 1; omega
      refine (ih (n - pair.1.steps) (Nat.sub_le _ _) _ _ _ _
        (plugOuterRel_of_exit (ho₁.trans ho₂.symm) he hnode hhalt ex hPost) b).trans ?_
      exact eval_runFrom_some_mono (plugSystem ctx sub₂) (by omega) _ _ b
    · have h2 : (1 + pair.1.steps) * K ≤ (n + 1) * K := Nat.mul_le_mul_right K (by omega)
      exact absurd (by omega) hle₂
    · simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_le]
    · simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_le]

private theorem eval_runFrom_plugSystem_le_aux {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ K : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂)
    (hK : 1 ≤ K ∧ (∀ p msg sc₁ sc₂ r₁ r₂, c.Rel sc₁ sc₂ →
      r₁ ∈ (sub₁.runBurst b₁ p msg sc₁).eval.support →
      r₂ ∈ (sub₂.runBurst b₂ p msg sc₂).eval.support →
      1 + r₂.steps ≤ (1 + r₁.steps) * K))
    (n : ℕ) :
    ∀ ts₁ st₁ ts₂ st₂, PlugOuterRel ctx c.Rel ts₁ st₁ ts₂ st₂ → ∀ b,
      ((runFrom (plugSystem ctx sub₁) n ts₁ st₁).eval.map (·.1.output)) (some b) ≤
        ((runFrom (plugSystem ctx sub₂) (n * K) ts₂ st₂).eval.map (·.1.output)) (some b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ts₁ st₁ ts₂ st₂ ⟨hout, he, hnode, hhalt, hRel, htok⟩ b
    cases ho₁ : ts₁.output with
    | some v =>
      have ho₂ : ts₂.output = some v := hout.symm.trans ho₁
      rw [runFrom_of_output_isSome (plugSystem ctx sub₁) _ (by simp [ho₁]),
        runFrom_of_output_isSome (plugSystem ctx sub₂) _ (by simp [ho₂])]
      simp only [ProbComp.eval_pure, PMF.pure_map, ho₁, ho₂, le_rfl]
    | none =>
      have ho₂ : ts₂.output = none := hout.symm.trans ho₁
      cases n with
      | zero =>
        simp only [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, ho₁,
          reduceCtorEq, ↓reduceIte, zero_le]
      | succ n' =>
        have hpos : 1 ≤ (n' + 1) * K := Nat.mul_pos (Nat.succ_pos n') hK.1
        obtain ⟨m₂, hm₂⟩ : ∃ m₂, (n' + 1) * K = m₂ + 1 := ⟨(n' + 1) * K - 1, by omega⟩
        have hm₂eq : m₂ = (n' + 1) * K - 1 := by omega
        have hm₂ge : n' * K ≤ m₂ := by rw [Nat.succ_mul] at hm₂; omega
        rcases htok with ⟨d, ht₁, ht₂⟩ | ⟨o, inp, ht₁, ht₂⟩
        · rw [hm₂, runFrom_succ_env (plugSystem ctx sub₁) n' ho₁ ht₁,
            runFrom_succ_env (plugSystem ctx sub₂) m₂ ho₂ ht₂, he,
            ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
          refine PMF.bind_apply_mono_on_support _ (some b) fun ⟨out, e'⟩ _ => ?_
          cases out with
          | decide bit =>
            rw [runFrom_of_output_isSome (plugSystem ctx sub₁) _ (by simp),
              runFrom_of_output_isSome (plugSystem ctx sub₂) _ (by simp)]
            simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepEnv_decide, le_rfl]
          | emit p msg =>
            rw [hm₂eq]
            exact eval_runFrom_plugSystem_ctxDest ctx c hK (ctx.fromEnv p) msg
              (ts₁ := ts₁.stepEnv (plugSystem ctx sub₁).wiring (.emit p msg))
              (st₁ := { st₁ with env := e' })
              (ts₂ := ts₂.stepEnv (plugSystem ctx sub₂).wiring (.emit p msg))
              (st₂ := { st₂ with env := e' })
              ho₁ ho₂ rfl hnode hhalt hRel rfl rfl (fun m hm => ih m (Nat.lt_succ_of_le hm)) b
        · by_cases hi : Sum.inl o ∈ ts₁.halted
          · rw [hm₂, runFrom_succ_node_of_mem_halted (plugSystem ctx sub₁) n' ho₁ ht₁ hi,
              runFrom_succ_node_of_mem_halted (plugSystem ctx sub₂) m₂ ho₂ ht₂ ((hhalt o).mp hi)]
            exact (ih n' (Nat.lt_succ_self n')
              { ts₁ with token := .env .resume } st₁ { ts₂ with token := .env .resume } st₂
              ⟨hout, he, hnode, hhalt, hRel, Or.inl ⟨.resume, rfl, rfl⟩⟩ b).trans
              (eval_runFrom_some_mono (plugSystem ctx sub₂) hm₂ge _ _ b)
          · rw [hm₂, runFrom_succ_node (plugSystem ctx sub₁) n' ho₁ ht₁ hi,
              runFrom_succ_node (plugSystem ctx sub₂) m₂ ho₂ ht₂ (fun h => hi ((hhalt o).mpr h)),
              hnode o, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
            refine PMF.bind_apply_mono_on_support _ (some b) fun ⟨out, s'⟩ _ => ?_
            have hnode' := updateNode_inl_eq hnode o s'
            have hSub₁ := projectPlugSub_updateNode_inl
              (ts := ts₁) (ts' := ts₁.stepNode (plugSystem ctx sub₁).wiring (.inl o) out)
              st₁ o s' (fun _ => by cases out <;> simp [SchedulerState.stepNode])
            have hSub₂ := projectPlugSub_updateNode_inl
              (ts := ts₂) (ts' := ts₂.stepNode (plugSystem ctx sub₂).wiring (.inl o) out)
              st₂ o s' (fun _ => by cases out <;> simp [SchedulerState.stepNode])
            have hRel' := hSub₁.symm ▸ hSub₂.symm ▸ hRel
            cases out with
            | yield =>
              exact (ih n' (Nat.lt_succ_self n')
                (ts₁.stepNode (plugSystem ctx sub₁).wiring (.inl o) .yield)
                (st₁.updateNode (.inl o) s')
                (ts₂.stepNode (plugSystem ctx sub₂).wiring (.inl o) .yield)
                (st₂.updateNode (.inl o) s')
                ⟨hout, he, hnode', hhalt, hRel', Or.inl ⟨.resume, rfl, rfl⟩⟩ b).trans
                (eval_runFrom_some_mono (plugSystem ctx sub₂) hm₂ge _ _ b)
            | halt =>
              exact (ih n' (Nat.lt_succ_self n')
                (ts₁.stepNode (plugSystem ctx sub₁).wiring (.inl o) .halt)
                (st₁.updateNode (.inl o) s')
                (ts₂.stepNode (plugSystem ctx sub₂).wiring (.inl o) .halt)
                (st₂.updateNode (.inl o) s')
                ⟨hout, he, hnode', fun o' => by
                  dsimp only [SchedulerState.stepNode]
                  simp only [Finset.mem_insert, Sum.inl.injEq, hhalt o'],
                  hRel', Or.inl ⟨.resume, rfl, rfl⟩⟩ b).trans
                (eval_runFrom_some_mono (plugSystem ctx sub₂) hm₂ge _ _ b)
            | emit p msg =>
              rw [hm₂eq]
              exact eval_runFrom_plugSystem_ctxDest ctx c hK (ctx.fromOuter o p) msg
                (ts₁ := ts₁.stepNode (plugSystem ctx sub₁).wiring (.inl o) (.emit p msg))
                (st₁ := st₁.updateNode (.inl o) s')
                (ts₂ := ts₂.stepNode (plugSystem ctx sub₂).wiring (.inl o) (.emit p msg))
                (st₂ := st₂.updateNode (.inl o) s')
                ho₁ ho₂ he hnode' hhalt hRel' rfl rfl (fun m hm => ih m (Nat.lt_succ_of_le hm)) b

private theorem exists_init_coupling_plugSystem_aux {Out Sub₁ Sub₂ : Type}
    [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx sub₁) × SystemState (plugSystem ctx sub₂)),
      (∀ st ∈ μ₀.support,
        st.1.env = st.2.env ∧
        (∀ o, st.1.node (.inl o) = st.2.node (.inl o)) ∧
        c.Rel (projectPlugSub (SchedulerState.initial aux) st.1)
          (projectPlugSub (SchedulerState.initial aux) st.2)) ∧
      μ₀.map Prod.fst = (initSystem (plugSystem ctx sub₁)).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx sub₂)).eval := by
  obtain ⟨μSub, hR₀, hF₀, hS₀⟩ := c.init_coupling
  let mkState : ctx.env.State → ((o : Out) → (ctx.outComp o).State) →
      SubCompState sub₁.comp × SubCompState sub₂.comp →
      SystemState (plugSystem ctx sub₁) × SystemState (plugSystem ctx sub₂) :=
    fun e₀ nOut sc =>
      (⟨e₀, fun | .inl o => nOut o | .inr s => sc.1.node s⟩,
       ⟨e₀, fun | .inl o => nOut o | .inr s => sc.2.node s⟩)
  let μ₀ := ctx.env.init.eval.bind fun e₀ =>
    (piTypedEval fun o : Out => (ctx.outComp o).init).bind fun nOut =>
      μSub.map (mkState e₀ nOut)
  refine ⟨μ₀, fun st hst => ?_, ?_, ?_⟩
  · supp_cases hst [μ₀] with ⟨e₀, _, nOut, _, ⟨sc₁, sc₂⟩, hsc, rfl⟩
    have hProj₁ : projectPlugSub (SchedulerState.initial aux)
        (mkState e₀ nOut (sc₁, sc₂)).1 = sc₁ := by
      have hm : sc₁ ∈ sub₁.initState.eval.support :=
        hF₀ ▸ (PMF.mem_support_map_iff ..).mpr ⟨(sc₁, sc₂), hsc, rfl⟩
      supp_cases hm [SubSystem.initState] with ⟨_, _, hEq⟩
      subst hEq
      exact congrArg (SubCompState.mk _)
        (Finset.ext fun _ => by simp [SchedulerState.initial])
    have hProj₂ : projectPlugSub (SchedulerState.initial aux)
        (mkState e₀ nOut (sc₁, sc₂)).2 = sc₂ := by
      have hm : sc₂ ∈ sub₂.initState.eval.support :=
        hS₀ ▸ (PMF.mem_support_map_iff ..).mpr ⟨(sc₁, sc₂), hsc, rfl⟩
      supp_cases hm [SubSystem.initState] with ⟨_, _, hEq⟩
      subst hEq
      exact congrArg (SubCompState.mk _)
        (Finset.ext fun _ => by simp [SchedulerState.initial])
    exact ⟨rfl, fun _ => rfl, hProj₁.symm ▸ hProj₂.symm ▸ hR₀ (sc₁, sc₂) hsc⟩
  · rw [eval_initSystem_plugSystem]
    simp only [μ₀, mkState, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun e₀ => congrArg _ (funext fun nOut => ?_))
    rw [← hF₀, PMF.map_comp]
    rfl
  · rw [eval_initSystem_plugSystem]
    simp only [μ₀, mkState, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun e₀ => congrArg _ (funext fun nOut => ?_))
    rw [← hS₀, PMF.map_comp]
    rfl

private theorem eval_run_plugSystem_le_with_factor {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ K : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂)
    (hK : 1 ≤ K ∧ (∀ p msg sc₁ sc₂ r₁ r₂, c.Rel sc₁ sc₂ →
      r₁ ∈ (sub₁.runBurst b₁ p msg sc₁).eval.support →
      r₂ ∈ (sub₂.runBurst b₂ p msg sc₂).eval.support →
      1 + r₂.steps ≤ (1 + r₁.steps) * K))
    (aux : List Bool) (n : ℕ) (b : Bool) :
    (run (plugSystem ctx sub₁) aux n).eval (some b) ≤
      (run (plugSystem ctx sub₂) aux (n * K)).eval (some b) := by
  obtain ⟨μ₀, hR₀, hF₀, hS₀⟩ := exists_init_coupling_plugSystem_aux ctx c aux
  rw [eval_run, eval_run, ← hF₀, ← hS₀, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support μ₀ (some b) fun st hst => ?_
  obtain ⟨he, hnode, hrel⟩ := hR₀ st hst
  exact eval_runFrom_plugSystem_le_aux ctx c hK n _ _ _ _
    ⟨rfl, he, hnode, fun _ => by simp only [SchedulerState.initial, Finset.notMem_empty],
      hrel, Or.inl ⟨.start aux, rfl, rfl⟩⟩ b

private theorem runBurst_steps_le {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (k : ℕ) (p : bdrySig.InPort) (msg : bdrySig.inMsg p) (sc : SubCompState sub.comp)
    {r : StandaloneBurstResult sub} (hr : r ∈ (sub.runBurst k p msg sc).eval.support) :
    r.steps ≤ k := by
  unfold SubSystem.runBurst at hr
  cases he : sub.entry p with
  | toEnv _ _ =>
    simp only [he, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact Nat.zero_le k
  | toNode dst q hq =>
    simp only [he] at hr
    exact (runBurstFrom_steps_le sub k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc hr).1

private theorem runBurst_steps_pos_of_entersNode {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} {sub : SubSystem bdrySig subSig}
    (hEnter : sub.EntersNode) (k : ℕ) (p : bdrySig.InPort) (msg : bdrySig.inMsg p)
    (sc : SubCompState sub.comp) {r : StandaloneBurstResult sub}
    (hr : r ∈ (sub.runBurst k p msg sc).eval.support) (hex : r.exit.isSome) :
    1 ≤ r.steps := by
  obtain ⟨dst, q, hq, he⟩ := hEnter p
  simp only [SubSystem.runBurst, he] at hr
  exact (runBurstFrom_steps_le sub k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc hr).2 hex

/-- **General fuel-budgeted contextual substitution**: any context-independent
`SubBurstCoupling sub₁ sub₂ b₁ b₂` transfers `plugSystem ctx sub₁` at fuel `n` into
`plugSystem ctx sub₂` at fuel `n * (b₂ + 1)` for every `AmbientContext ctx` (allowing even
zero-hop pass-through wires in `sub₁`). -/
theorem eval_run_plugSystem_le {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂)
    (aux : List Bool) (n : ℕ) (b : Bool) :
    (run (plugSystem ctx sub₁) aux n).eval (some b) ≤
      (run (plugSystem ctx sub₂) aux (n * (b₂ + 1))).eval (some b) :=
  eval_run_plugSystem_le_with_factor ctx c
    ⟨Nat.succ_pos b₂, fun p msg _ _ r₁ r₂ _ _ hr₂ => by
      have hle := runBurst_steps_le sub₂ b₂ p msg _ hr₂
      exact (by omega : 1 + r₂.steps ≤ b₂ + 1).trans
        (Nat.le_mul_of_pos_left (b₂ + 1) (by omega : 0 < 1 + r₁.steps))⟩ aux n b

/-- **Sharp contextual substitution for non-bypass subsystems**: when every boundary entry of `sub₁`
routes into an internal node (`sub₁.EntersNode`), the fuel factor tightens from `b₂ + 1` to
`max 1 b₂` (in particular, factor `1` whenever `b₂ = 1`). -/
theorem eval_run_plugSystem_le_of_entersNode {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (hEnter : sub₁.EntersNode)
    (aux : List Bool) (n : ℕ) (b : Bool) :
    (run (plugSystem ctx sub₁) aux n).eval (some b) ≤
      (run (plugSystem ctx sub₂) aux (n * max 1 b₂)).eval (some b) :=
  eval_run_plugSystem_le_with_factor ctx c
    ⟨le_max_left 1 b₂, fun p msg sc₁ sc₂ r₁ r₂ hrel hr₁ hr₂ => by
      obtain ⟨μ, hR, hF, _⟩ := c.burst_match hrel p msg
      rw [← hF, PMF.mem_support_map_iff] at hr₁
      rcases hr₁ with ⟨pair, hpair, rfl⟩
      have hpos₁ := runBurst_steps_pos_of_entersNode hEnter b₁ p msg sc₁
        (hF ▸ (PMF.mem_support_map_iff ..).mpr ⟨pair, hpair, rfl⟩) (hR pair hpair).1
      have hle₂ := runBurst_steps_le sub₂ b₂ p msg sc₂ hr₂
      have h1 : 1 ≤ max 1 b₂ := le_max_left 1 b₂
      have h2 : b₂ ≤ max 1 b₂ := le_max_right 1 b₂
      have hmul : 2 * max 1 b₂ ≤ (1 + pair.1.steps) * max 1 b₂ :=
        Nat.mul_le_mul_right _ (by omega)
      omega⟩ aux n b

/-- **Exact zero-error reactive contextual substitution (`run`)**: whenever both plugged systems
have zero timeout mass at fuels `f₁` and `f₂` (for instance from `ReactiveTime`), any
`SubBurstCoupling sub₁ sub₂ b₁ b₂` yields identical `Option Bool` distributions. -/
theorem eval_run_plugSystem_eq_of_none_eq_zero {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ f₁ f₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (aux : List Bool)
    (hnone₁ : (run (plugSystem ctx sub₁) aux f₁).eval none = 0)
    (hnone₂ : (run (plugSystem ctx sub₂) aux f₂).eval none = 0) :
    (run (plugSystem ctx sub₁) aux f₁).eval = (run (plugSystem ctx sub₂) aux f₂).eval := by
  have hle : ∀ {S₁ S₂ : Type} [DecidableEq S₁] [DecidableEq S₂] [FinEnum S₁] [FinEnum S₂]
      {sSig₁ : S₁ → PortSig} {sSig₂ : S₂ → PortSig}
      {u₁ : SubSystem bdrySig sSig₁} {u₂ : SubSystem bdrySig sSig₂} {k₁ k₂ : ℕ} (g₁ g₂ : ℕ),
      SubBurstCoupling u₁ u₂ k₁ k₂ →
      (run (plugSystem ctx u₁) aux g₁).eval none = 0 →
      (run (plugSystem ctx u₂) aux g₂).eval none = 0 → ∀ b,
      (run (plugSystem ctx u₁) aux g₁).eval (some b) ≤
        (run (plugSystem ctx u₂) aux g₂).eval (some b) := fun g₁ g₂ c' hn₁ hn₂ b => by
    let F := max g₁ g₂
    calc (run (plugSystem ctx _) aux g₁).eval (some b)
          = (run (plugSystem ctx _) aux F).eval (some b) :=
            congrArg (· (some b)) (eval_run_eq_of_none_eq_zero _ aux hn₁ (le_max_left g₁ g₂)).symm
        _ ≤ (run (plugSystem ctx _) aux (F * (_ + 1))).eval (some b) :=
            eval_run_plugSystem_le ctx c' aux F b
        _ = (run (plugSystem ctx _) aux g₂).eval (some b) :=
            congrArg (· (some b)) (eval_run_eq_of_none_eq_zero _ aux hn₂
              ((le_max_right g₁ g₂).trans (Nat.le_mul_of_pos_right F (Nat.succ_pos _))))
  exact PMF.ext_of_apply_some fun b =>
    le_antisymm (hle f₁ f₂ c hnone₁ hnone₂ b) (hle f₂ f₁ c.symm hnone₂ hnone₁ b)

/-- **Exact zero-error reactive contextual substitution (`exec`)**. -/
theorem eval_exec_plugSystem_eq_of_none_eq_zero {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ f₁ f₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (aux : List Bool)
    (hnone₁ : (run (plugSystem ctx sub₁) aux f₁).eval none = 0)
    (hnone₂ : (run (plugSystem ctx sub₂) aux f₂).eval none = 0) :
    (exec (plugSystem ctx sub₁) aux f₁).eval = (exec (plugSystem ctx sub₂) aux f₂).eval := by
  rw [eval_exec, eval_exec, eval_run_plugSystem_eq_of_none_eq_zero ctx c aux hnone₁ hnone₂]

private theorem typedPush_plugSystem_indistinguishableWithin_of_factor {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂] {Resource : Type*}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ K : ℕ} {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (hKpos : 1 ≤ K)
    (hleFwd : ∀ aux n b,
      (run (plugSystem ctx sub₁) aux n).eval (some b) ≤
        (run (plugSystem ctx sub₂) aux (n * K)).eval (some b))
    (hTail : Game.SuccWithin (typedPushTimeoutGame (plugSystem ctx sub₁)) Within tail) :
    Game.IndistinguishableWithin (typedPushGame (plugSystem ctx sub₁))
      (fun aux n => typedPushGame (plugSystem ctx sub₂) aux (K * n)) Within tail := by
  intro n r aux hw
  have h1 : typedPushGame (plugSystem ctx sub₁) aux n true ≤
      typedPushGame (plugSystem ctx sub₂) aux (K * n) true +
        (run (plugSystem ctx sub₁) aux n).eval none := by
    rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm K n]
    exact (hleFwd aux n true).trans le_self_add
  have h2 : typedPushGame (plugSystem ctx sub₂) aux (K * n) true ≤
      typedPushGame (plugSystem ctx sub₁) aux n true +
        (run (plugSystem ctx sub₁) aux n).eval none := by
    rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm K n]
    refine (eval_run_plugSystem_le ctx c.symm aux (n * K) true).trans ?_
    have hle : n ≤ n * K * (b₁ + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right n (Nat.mul_pos hKpos (Nat.succ_pos b₁))
    exact eval_run_some_le_add_none (plugSystem ctx sub₁) aux hle true
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  have hsucc := hTail n r aux hw
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at hsucc
  refine NNReal.coe_le_coe.mp (hadv.trans ?_)
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top ((run (plugSystem ctx sub₁) aux n).eval) none)]
  exact NNReal.coe_le_coe.mpr hsucc

/-- Concrete fuel-scaled `Game.IndistinguishableWithin` transfer for arbitrary `SubBurstCoupling`
with timeout tail bounded on `plugSystem ctx sub₁`. -/
theorem typedPush_plugSystem_indistinguishableWithin {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂] {Resource : Type*}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling sub₁ sub₂ b₁ b₂)
    (hTail : Game.SuccWithin (typedPushTimeoutGame (plugSystem ctx sub₁)) Within tail) :
    Game.IndistinguishableWithin (typedPushGame (plugSystem ctx sub₁))
      (fun aux n => typedPushGame (plugSystem ctx sub₂) aux ((b₂ + 1) * n)) Within tail :=
  typedPush_plugSystem_indistinguishableWithin_of_factor ctx c (Nat.succ_pos b₂)
    (eval_run_plugSystem_le ctx c) hTail

/-- Sharp concrete fuel-scaled `Game.IndistinguishableWithin` transfer at `max 1 b₂ * n` when
`sub₁.EntersNode`. -/
theorem typedPush_plugSystem_indistinguishableWithin_of_entersNode {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂] {Resource : Type*}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (hEnter : sub₁.EntersNode)
    (hTail : Game.SuccWithin (typedPushTimeoutGame (plugSystem ctx sub₁)) Within tail) :
    Game.IndistinguishableWithin (typedPushGame (plugSystem ctx sub₁))
      (fun aux n => typedPushGame (plugSystem ctx sub₂) aux (max 1 b₂ * n)) Within tail :=
  typedPush_plugSystem_indistinguishableWithin_of_factor ctx c (le_max_left 1 b₂)
    (eval_run_plugSystem_le_of_entersNode ctx c hEnter) hTail

/-- Zero-error concrete `Game.IndistinguishableWithin` substitution across arbitrary terminating
fuel schedules `f₁`, `f₂`. -/
theorem typedPush_plugSystem_indistinguishableWithin_of_none_eq_zero {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂] {Resource : Type*}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (f₁ f₂ : ℕ → ℕ)
    {Within : ℕ → Resource → List Bool → Prop}
    (hnone₁ : ∀ n r aux, Within n r aux → (run (plugSystem ctx sub₁) aux (f₁ n)).eval none = 0)
    (hnone₂ : ∀ n r aux, Within n r aux → (run (plugSystem ctx sub₂) aux (f₂ n)).eval none = 0) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem ctx sub₁) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx sub₂) aux (f₂ n))
      Within (fun _ _ => 0) := by
  intro n r aux hw
  simp only [typedPushGame,
    eval_exec_plugSystem_eq_of_none_eq_zero ctx c aux (hnone₁ n r aux hw) (hnone₂ n r aux hw),
    Game.advantage_self, le_rfl]

private theorem eval_runSubBurst_plugSystem_obs {Out Sub : Type}
    [DecidableEq Out] [DecidableEq Sub] [Fintype Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (k : ℕ) {p : bdrySig.InPort} {msg : bdrySig.inMsg p} {dst : Sub}
    {q : (subSig dst).InPort} {hq : (subSig dst).inMsg q = bdrySig.inMsg p}
    (he : sub.entry p = .toNode dst q hq)
    {ts : SchedulerState envSig (Sum.elim outSig subSig)}
    {st : SystemState (plugSystem ctx sub)}
    (ho : ts.output = none) (htok : ts.token = .node (.inr dst) ⟨q, hq.symm ▸ msg⟩)
    (hexit : ∀ r ∈ (sub.runBurst k p msg (projectPlugSub ts st)).eval.support, r.exit.isSome) :
    (runSubBurst (plugSystem ctx sub) Function.Embedding.inr k ts st).eval.map
        (fun r => (r.sched.token, projectPlugSub r.sched r.state)) =
      (sub.runBurst k p msg (projectPlugSub ts st)).eval.map
        (fun r =>
          (match r.exit with | some ex => ex.toActiveToken ctx.fromSub | none => .env .resume,
          r.state)) := by
  have hex' : ∀ r ∈ (sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
      (projectSubState Function.Embedding.inr ts st)).eval.support, r.exit.isSome := by
    rw [← projectPlugSub_eq_projectSubState]
    simpa only [SubSystem.runBurst, he] using hexit
  have hbr := (PMF.map_comp ..).symm.trans ((congrArg (PMF.map Prod.snd)
    (eval_runSubBurst_plugSystem_eq ctx sub k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
      ho htok hex')).trans (PMF.map_comp ..))
  let burst := (runSubBurst (plugSystem ctx sub) Function.Embedding.inr k ts st).eval
  rw [SubSystem.runBurst, he, projectPlugSub_eq_projectSubState]
  exact (congrArg (PMF.map · burst) (funext fun r =>
    congrArg (Prod.mk r.sched.token)
      (projectPlugSub_eq_projectSubState r.sched r.state))).trans hbr

private def PlugStepRel {Out Sub₁ Sub₂ : Type}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    (Rel : SubCompState sub₁.comp → SubCompState sub₂.comp → Prop)
    (x₁ : SysCfg (plugSystem ctx sub₁)) (x₂ : SysCfg (plugSystem ctx sub₂)) : Prop :=
  x₁.1.output = x₂.1.output ∧
    x₁.2.env = x₂.2.env ∧
    (∀ o : Out, x₁.2.node (.inl o) = x₂.2.node (.inl o)) ∧
    (∀ o : Out, Sum.inl o ∈ x₁.1.halted ↔ Sum.inl o ∈ x₂.1.halted) ∧
    Rel (projectPlugSub x₁.1 x₁.2) (projectPlugSub x₂.1 x₂.2) ∧
    ((∃ d, x₁.1.token = .env d ∧ x₂.1.token = .env d) ∨
      (∃ o inp, x₁.1.token = .node (.inl o) inp ∧ x₂.1.token = .node (.inl o) inp) ∨
      (∃ (p : bdrySig.InPort) (msg : bdrySig.inMsg p),
        x₁.1.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry (.toSub p rfl)) msg ∧
        x₂.1.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry (.toSub p rfl)) msg))

private theorem plugStepRel_of_ctxDest {Out Sub₁ Sub₂ : Type}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {M : Type} (dest : CtxDest envSig outSig bdrySig M) (msg : M) :
    (∃ d, ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry dest) msg = .env d ∧
        ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry dest) msg = .env d) ∨
      (∃ o inp,
        ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry dest) msg = .node (.inl o) inp ∧
        ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry dest) msg = .node (.inl o) inp) ∨
      (∃ (p : bdrySig.InPort) (m : bdrySig.inMsg p),
        ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry dest) msg =
          ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry (.toSub p rfl)) m ∧
        ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry dest) msg =
          ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry (.toSub p rfl)) m) := by
  cases dest with
  | toEnv p h => exact Or.inl ⟨.deliver ⟨p, h.symm ▸ msg⟩, rfl, rfl⟩
  | toOuter o p h => exact Or.inr (Or.inl ⟨o, ⟨p, h.symm ▸ msg⟩, rfl, rfl⟩)
  | toSub p h =>
    exact Or.inr (Or.inr ⟨p, h.symm ▸ msg,
      plugCtxDest_toSub_cast ctx.fromSub sub₁.entry p h msg,
      plugCtxDest_toSub_cast ctx.fromSub sub₂.entry p h msg⟩)

private theorem plugStep_external_one {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {x y : SysCfg (plugSystem ctx sub)} {dst : Sub} {inp : PortInput (subSig dst)}
    (ho : x.1.output = none) (ht : x.1.token = .node (.inr dst) inp)
    (hy : y ∈ (step (plugSystem ctx sub) x.1 x.2).eval.support) :
    y.1.output = none ∧ y.2.env = x.2.env ∧
      (∀ o, y.2.node (.inl o) = x.2.node (.inl o)) ∧
      (∀ o, Sum.inl o ∈ y.1.halted ↔ Sum.inl o ∈ x.1.halted) := by
  by_cases hh : Sum.inr dst ∈ x.1.halted
  · rw [step_node_of_mem_halted (plugSystem ctx sub) ho ht hh] at hy
    supp_cases hy; exact ⟨ho, rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  · rw [step_node_of_not_mem_halted (plugSystem ctx sub) ho ht hh] at hy
    supp_cases hy with ⟨⟨out, s'⟩, _, rfl⟩
    cases out <;> refine ⟨ho, rfl, fun _ => SystemState.updateNode_node_ne _ Sum.inl_ne_inr _,
      fun _ => by simp [SchedulerState.stepNode]⟩

private theorem plugStep_entry_match {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ 1 b₂)
    (hEnter₁ : sub₁.EntersNode) (hEnter₂ : sub₂.EntersNode)
    {x₁ : SysCfg (plugSystem ctx sub₁)} {x₂ : SysCfg (plugSystem ctx sub₂)}
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none) (he : x₁.2.env = x₂.2.env)
    (hnode : ∀ o, x₁.2.node (.inl o) = x₂.2.node (.inl o))
    (hhalt : ∀ o, Sum.inl o ∈ x₁.1.halted ↔ Sum.inl o ∈ x₂.1.halted)
    (hRel : c.Rel (projectPlugSub x₁.1 x₁.2) (projectPlugSub x₂.1 x₂.2))
    (p : bdrySig.InPort) (msg : bdrySig.inMsg p)
    (ht₁ : x₁.1.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₁.entry (.toSub p rfl)) msg)
    (ht₂ : x₂.1.token =
      ActiveToken.ofDest (plugCtxDest ctx.fromSub sub₂.entry (.toSub p rfl)) msg) :
    ∃ μ : PMF (SysCfg (plugSystem ctx sub₁) × SysCfg (plugSystem ctx sub₂)),
      (∀ y ∈ μ.support, PlugStepRel ctx c.Rel y.1 y.2) ∧
      μ.map Prod.fst = (step (plugSystem ctx sub₁) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx sub₂) (max 1 b₂) x₂ (μ.map Prod.snd) := by
  obtain ⟨dst₁, q₁, hq₁, he₁⟩ := hEnter₁ p
  obtain ⟨dst₂, q₂, hq₂, he₂⟩ := hEnter₂ p
  have ht₁' : x₁.1.token = .node (.inr dst₁) ⟨q₁, hq₁.symm ▸ msg⟩ :=
    ht₁.trans (congrArg (fun d => ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg) he₁)
  have ht₂' : x₂.1.token = .node (.inr dst₂) ⟨q₂, hq₂.symm ▸ msg⟩ :=
    ht₂.trans (congrArg (fun d => ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg) he₂)
  obtain ⟨μsub, hRsub, hFsub, hSsub⟩ := c.burst_match hRel p msg
  obtain ⟨hex₁, hex₂⟩ := c.burst_exit_isSome hRel p msg
  have hpos₂ : 1 ≤ b₂ := by
    rcases (sub₂.runBurst b₂ p msg (projectPlugSub x₂.1 x₂.2)).eval.support_nonempty with ⟨r, hr⟩
    exact (runBurst_steps_pos_of_entersNode hEnter₂ b₂ p msg _ hr (hex₂ r hr)).trans
      (runBurst_steps_le sub₂ b₂ p msg _ hr)
  let burst₂ := (runSubBurst (plugSystem ctx sub₂) Function.Embedding.inr b₂ x₂.1 x₂.2).eval
  let obs₁ : SysCfg (plugSystem ctx sub₁) → _ := fun y => (y.1.token, projectPlugSub y.1 y.2)
  let obs₂ : SubBurstResult (plugSystem ctx sub₂) → _ := fun r =>
    (r.sched.token, projectPlugSub r.sched r.state)
  let toObs₁ : StandaloneBurstResult sub₁ →
      ActiveToken envSig (Sum.elim outSig subSig₁) × SubCompState sub₁.comp := fun r =>
    (match r.exit with | some ex => ex.toActiveToken ctx.fromSub | none => .env .resume, r.state)
  let toObs₂ : StandaloneBurstResult sub₂ →
      ActiveToken envSig (Sum.elim outSig subSig₂) × SubCompState sub₂.comp := fun r =>
    (match r.exit with | some ex => ex.toActiveToken ctx.fromSub | none => .env .resume, r.state)
  have h1 : (step (plugSystem ctx sub₁) x₁.1 x₁.2).eval.map obs₁ =
      μsub.map (toObs₁ ∘ Prod.fst) := by
    have hmem : Sum.inr dst₁ ∈ Finset.univ.image (Function.Embedding.inr (α := Out)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ dst₁)
    have hstep1 : (runSubBurst (plugSystem ctx sub₁) Function.Embedding.inr 1 x₁.1 x₁.2).eval.map
        (fun r => (r.sched.token, projectPlugSub r.sched r.state)) =
        (step (plugSystem ctx sub₁) x₁.1 x₁.2).eval.map obs₁ := by
      simp only [runSubBurst, ho₁, ht₁', hmem, ↓reduceIte, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, obs₁]
      exact PMF.bind_pure_comp _ _
    rw [← hstep1, ← PMF.map_comp, hFsub]
    exact eval_runSubBurst_plugSystem_obs ctx sub₁ 1 he₁ ho₁ ht₁' hex₁
  have h2 : burst₂.map obs₂ = μsub.map (toObs₂ ∘ Prod.snd) := by
    rw [← PMF.map_comp, hSsub]
    exact eval_runSubBurst_plugSystem_obs ctx sub₂ b₂ he₂ ho₂ ht₂' hex₂
  let pb₁ :=
    PMF.pmfPullback (step (plugSystem ctx sub₁) x₁.1 x₁.2).eval μsub obs₁ (toObs₁ ∘ Prod.fst)
  have hpb₂mid : burst₂.map obs₂ = pb₁.map (fun p => toObs₂ p.2.2) := by
    rw [h2]
    simpa only [PMF.map_comp, Function.comp_def] using
      (congrArg (PMF.map (toObs₂ ∘ Prod.snd)) (PMF.pmfPullback_map_snd ..)).symm
  let pb₂ := PMF.pmfPullback pb₁ burst₂ (fun p => toObs₂ p.2.2) obs₂
  refine ⟨pb₂.map fun q => (q.1.1, (q.2.sched, q.2.state)), fun y hy => ?_, ?_, ?_⟩
  · supp_cases hy with ⟨⟨⟨y₁, ⟨r₁, r₂⟩⟩, res₂⟩, hq, rfl⟩
    dsimp only
    obtain ⟨hq₁, hres₂, hobs₂⟩ := PMF.pmfPullback_support hpb₂mid hq
    obtain ⟨hy₁, hr₁₂, hobs₁⟩ := PMF.pmfPullback_support h1.symm hq₁
    obtain ⟨hobs₁_tok, hobs₁_st⟩ := Prod.mk.inj hobs₁
    obtain ⟨hobs₂_tok, hobs₂_st⟩ := Prod.mk.inj hobs₂
    obtain ⟨hSome, hExEq, hPost⟩ := hRsub (r₁, r₂) hr₁₂
    obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp hSome
    have hExt₁ := plugStep_external_one ctx sub₁ ho₁ ht₁' hy₁
    have hExW := (subExitsWithin_iff_support_runBurstFrom sub₂ (fun _ => True) b₂
      ⟨dst₂, ⟨q₂, hq₂.symm ▸ msg⟩⟩ (projectSubState Function.Embedding.inr x₂.1 x₂.2)).mpr
      fun r hr => ⟨hex₂ r (by
        rw [SubSystem.runBurst, he₂, projectPlugSub_eq_projectSubState]
        exact hr), trivial⟩
    have hExt₂ := (support_runSubBurst_of_subExitsWithin (plugSystem ctx sub₂)
      Function.Embedding.inr sub₂.wiring (plugSystem_subWiringMatches ctx sub₂)
      (tok := ⟨dst₂, ⟨q₂, hq₂.symm ▸ msg⟩⟩) ho₂ ht₂' hExW hres₂).2.2.2.1
    have hTok₁ : y₁.1.token = ex.toActiveToken ctx.fromSub := by rw [hobs₁_tok, hex]
    have hTok₂ : res₂.sched.token = ex.toActiveToken ctx.fromSub := by
      rw [← hobs₂_tok, ← hExEq, hex]
    refine ⟨hExt₁.1.trans (hExt₂.1.trans ho₂).symm, hExt₁.2.1.trans (he.trans hExt₂.2.1.symm),
      fun o => (hExt₁.2.2.1 o).trans
        ((hnode o).trans (hExt₂.2.2.1 (.inl o) (fun _ h => by cases h)).1.symm),
      fun o => (hExt₁.2.2.2 o).trans
        ((hhalt o).trans (hExt₂.2.2.1 (.inl o) (fun _ h => by cases h)).2.symm),
      hobs₁_st.symm ▸ hobs₂_st ▸ hPost, ?_⟩
    cases ex with
    | resume => exact Or.inl ⟨.resume, hTok₁, hTok₂⟩
    | emit eq emsg =>
      dsimp only [SubBurstExit.toActiveToken, liftOuterDest] at hTok₁ hTok₂
      cases hfs : ctx.fromSub eq with
      | toEnv r hr =>
        simp only [hfs] at hTok₁ hTok₂
        exact Or.inl ⟨.deliver ⟨r, hr.symm ▸ emsg⟩, hTok₁, hTok₂⟩
      | toNode o r hr =>
        simp only [hfs] at hTok₁ hTok₂
        exact Or.inr (Or.inl ⟨o, ⟨r, hr.symm ▸ emsg⟩, hTok₁, hTok₂⟩)
  · have h1f := PMF.pmfPullback_map_fst _ _ _ _ h1.symm
    simpa only [PMF.map_comp, Function.comp_def] using
      (congrArg (PMF.map Prod.fst) (PMF.pmfPullback_map_fst _ _ _ _ hpb₂mid)).trans h1f
  · have heq : (pb₂.map fun q => (q.1.1, (q.2.sched, q.2.state))).map Prod.snd =
        burst₂.map fun r => (r.sched, r.state) := by
      simpa only [PMF.map_comp, Function.comp_def] using congrArg
        (PMF.map fun r : SubBurstResult (plugSystem ctx sub₂) => (r.sched, r.state))
        (PMF.pmfPullback_map_snd ..)
    exact heq ▸ (runsWithin_runSubBurst Function.Embedding.inr hpos₂ ht₂').mono (le_max_right 1 b₂)

private theorem plugStep_env_match {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ 1 b₂)
    {x₁ : SysCfg (plugSystem ctx sub₁)} {x₂ : SysCfg (plugSystem ctx sub₂)}
    (ho₁ : x₁.1.output = none) (hout : x₁.1.output = x₂.1.output) (he : x₁.2.env = x₂.2.env)
    (hnode : ∀ o, x₁.2.node (.inl o) = x₂.2.node (.inl o))
    (hhalt : ∀ o, Sum.inl o ∈ x₁.1.halted ↔ Sum.inl o ∈ x₂.1.halted)
    (hRel : c.Rel (projectPlugSub x₁.1 x₁.2) (projectPlugSub x₂.1 x₂.2))
    (d : EnvDelivery envSig) (ht₁ : x₁.1.token = .env d) (ht₂ : x₂.1.token = .env d) :
    ∃ μ : PMF (SysCfg (plugSystem ctx sub₁) × SysCfg (plugSystem ctx sub₂)),
      (∀ y ∈ μ.support, PlugStepRel ctx c.Rel y.1 y.2) ∧
      μ.map Prod.fst = (step (plugSystem ctx sub₁) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx sub₂) (max 1 b₂) x₂ (μ.map Prod.snd) := by
  have ho₂ : x₂.1.output = none := hout.symm.trans ho₁
  let f : EnvOutcome envSig × ctx.env.State → _ := fun ⟨out, e'⟩ =>
    ((x₁.1.stepEnv (plugSystem ctx sub₁).wiring out, { x₁.2 with env := e' }),
      (x₂.1.stepEnv (plugSystem ctx sub₂).wiring out, { x₂.2 with env := e' }))
  refine ⟨(ctx.env.handle d x₁.2.env).eval.map f, fun y hy => ?_, ?_, ?_⟩
  · supp_cases hy with ⟨⟨out, e'⟩, _, rfl⟩
    cases out with
    | decide _ => exact ⟨rfl, rfl, hnode, hhalt, hRel, Or.inl ⟨d, ht₁, ht₂⟩⟩
    | emit ep emsg =>
      exact ⟨hout, rfl, hnode, hhalt, hRel, plugStepRel_of_ctxDest ctx (ctx.fromEnv ep) emsg⟩
  · uc_norm [step_env (plugSystem ctx sub₁) ho₁ ht₁]
  · have hs : ((ctx.env.handle d x₁.2.env).eval.map f).map Prod.snd =
        (step (plugSystem ctx sub₂) x₂.1 x₂.2).eval := by
      uc_norm [step_env (plugSystem ctx sub₂) ho₂ ht₂, he]
    exact hs ▸ RunsWithin.one (le_max_left 1 b₂) x₂

private theorem plugStep_outerNode_match {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ 1 b₂)
    {x₁ : SysCfg (plugSystem ctx sub₁)} {x₂ : SysCfg (plugSystem ctx sub₂)}
    (ho₁ : x₁.1.output = none) (hout : x₁.1.output = x₂.1.output) (he : x₁.2.env = x₂.2.env)
    (hnode : ∀ o, x₁.2.node (.inl o) = x₂.2.node (.inl o))
    (hhalt : ∀ o, Sum.inl o ∈ x₁.1.halted ↔ Sum.inl o ∈ x₂.1.halted)
    (hRel : c.Rel (projectPlugSub x₁.1 x₁.2) (projectPlugSub x₂.1 x₂.2))
    (o : Out) (inp : PortInput (outSig o))
    (ht₁ : x₁.1.token = .node (.inl o) inp) (ht₂ : x₂.1.token = .node (.inl o) inp) :
    ∃ μ : PMF (SysCfg (plugSystem ctx sub₁) × SysCfg (plugSystem ctx sub₂)),
      (∀ y ∈ μ.support, PlugStepRel ctx c.Rel y.1 y.2) ∧
      μ.map Prod.fst = (step (plugSystem ctx sub₁) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx sub₂) (max 1 b₂) x₂ (μ.map Prod.snd) := by
  have ho₂ : x₂.1.output = none := hout.symm.trans ho₁
  by_cases hi : Sum.inl o ∈ x₁.1.halted
  · refine ⟨PMF.pure (({ x₁.1 with token := .env .resume }, x₁.2),
        ({ x₂.1 with token := .env .resume }, x₂.2)), fun y hy => ?_, ?_, ?_⟩
    · supp_cases hy
      exact ⟨hout, he, hnode, hhalt, hRel, Or.inl ⟨.resume, rfl, rfl⟩⟩
    · rw [PMF.pure_map, step_node_of_mem_halted _ ho₁ ht₁ hi, ProbComp.eval_pure]
    · rw [PMF.pure_map, ← ProbComp.eval_pure,
        ← step_node_of_mem_halted (plugSystem ctx sub₂) ho₂ ht₂ ((hhalt o).mp hi)]
      exact RunsWithin.one (le_max_left 1 b₂) x₂
  · let f : PushOutcome (outSig o) × (ctx.outComp o).State → _ := fun ⟨out, s'⟩ =>
      ((x₁.1.stepNode (plugSystem ctx sub₁).wiring (.inl o) out, x₁.2.updateNode (.inl o) s'),
        (x₂.1.stepNode (plugSystem ctx sub₂).wiring (.inl o) out, x₂.2.updateNode (.inl o) s'))
    refine ⟨((ctx.outComp o).handle inp (x₁.2.node (.inl o))).eval.map f,
      fun y hy => ?_, ?_, ?_⟩
    · supp_cases hy with ⟨⟨out, s'⟩, _, rfl⟩
      have hSub₁ := projectPlugSub_updateNode_inl
        (ts := x₁.1) (ts' := x₁.1.stepNode (plugSystem ctx sub₁).wiring (.inl o) out) x₁.2 o s'
        (fun _ => by cases out <;> simp [SchedulerState.stepNode])
      have hSub₂ := projectPlugSub_updateNode_inl
        (ts := x₂.1) (ts' := x₂.1.stepNode (plugSystem ctx sub₂).wiring (.inl o) out) x₂.2 o s'
        (fun _ => by cases out <;> simp [SchedulerState.stepNode])
      have hRel' := hSub₁.symm ▸ hSub₂.symm ▸ hRel
      cases out with
      | yield =>
        exact ⟨hout, he, updateNode_inl_eq hnode o s', hhalt, hRel', Or.inl ⟨.resume, rfl, rfl⟩⟩
      | halt =>
        exact ⟨hout, he, updateNode_inl_eq hnode o s',
          fun o' => by
            dsimp only [f, SchedulerState.stepNode]
            simp only [Finset.mem_insert, Sum.inl.injEq, hhalt o'], hRel',
          Or.inl ⟨.resume, rfl, rfl⟩⟩
      | emit op omsg =>
        exact ⟨hout, he, updateNode_inl_eq hnode o s', hhalt, hRel',
          plugStepRel_of_ctxDest ctx (ctx.fromOuter o op) omsg⟩
    · uc_norm [step_node_of_not_mem_halted (plugSystem ctx sub₁) ho₁ ht₁ hi]
    · have hs : (((ctx.outComp o).handle inp (x₁.2.node (.inl o))).eval.map f).map Prod.snd =
          (step (plugSystem ctx sub₂) x₂.1 x₂.2).eval := by
        uc_norm [step_node_of_not_mem_halted (plugSystem ctx sub₂) ho₂ ht₂
          (fun h => hi ((hhalt o).mpr h)), hnode o]
      exact hs ▸ RunsWithin.one (le_max_left 1 b₂) x₂

/-- **Direct `StepBurstSim` (hence `BurstSim`) induced by a `b₁ = 1` `SubBurstCoupling`**: when
`sub₁` exits every burst in `1` step and both subsystems enter nodes (`EntersNode`), plugging them
into any `AmbientContext ctx` induces a composable `StepBurstSim` with factor `max 1 b₂`. -/
def stepBurstSimPlugSystemOfOne {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ 1 b₂)
    (hEnter₁ : sub₁.EntersNode) (hEnter₂ : sub₂.EntersNode) :
    StepBurstSim (plugSystem ctx sub₁) (plugSystem ctx sub₂) (max 1 b₂) where
  Rel := PlugStepRel ctx c.Rel
  output_eq h := h.1
  step_match := fun ⟨hout, he, hnode, hhalt, hRel, htok⟩ ho₁ =>
    htok.elim
      (fun ⟨d, ht₁, ht₂⟩ =>
        plugStep_env_match ctx c ho₁ hout he hnode hhalt hRel d ht₁ ht₂)
      (fun h => h.elim
        (fun ⟨o, inp, ht₁, ht₂⟩ =>
          plugStep_outerNode_match ctx c ho₁ hout he hnode hhalt hRel o inp ht₁ ht₂)
        (fun ⟨p, msg, ht₁, ht₂⟩ =>
          plugStep_entry_match ctx c hEnter₁ hEnter₂ ho₁ (hout.symm.trans ho₁) he hnode hhalt
            hRel p msg ht₁ ht₂))

/-- Coupled initial-state witness matching `initSystem (plugSystem ctx sub₁)` with
`initSystem (plugSystem ctx sub₂)` under `stepBurstSimPlugSystemOfOne`. -/
theorem exists_init_coupling_plugSystem_of_one {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {b₂ : ℕ} (c : SubBurstCoupling sub₁ sub₂ 1 b₂)
    (hEnter₁ : sub₁.EntersNode) (hEnter₂ : sub₂.EntersNode) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx sub₁) × SystemState (plugSystem ctx sub₂)),
      (∀ st ∈ μ₀.support, (stepBurstSimPlugSystemOfOne ctx c hEnter₁ hEnter₂).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (plugSystem ctx sub₁)).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx sub₂)).eval := by
  obtain ⟨μ₀, hR₀, hF₀, hS₀⟩ := exists_init_coupling_plugSystem_aux ctx c aux
  refine ⟨μ₀, fun st hst => ?_, hF₀, hS₀⟩
  obtain ⟨he, hnode, hrel⟩ := hR₀ st hst
  exact ⟨rfl, he, hnode, fun _ => by simp only [SchedulerState.initial, Finset.notMem_empty],
    hrel, Or.inl ⟨.start aux, rfl, rfl⟩⟩

end SubBurstSubstitution

end Cslib.Crypto.Protocols.UC.TypedPush
