/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.ReactiveTime
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Probability.PMF.Pullback
import CslibFrontier.Tactic.SuppCases

/-!
# Modular Subsystem Plugging, Burst Compositionality, and Context Absorption for `UC.TypedPush`

This module supplies the modular subsystem plugging and context-absorption composition layer over
`Cslib.Crypto.Protocols.UC.TypedPush` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/Core.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/BurstExit.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Simulation.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/ReactiveTime.lean`, and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`), in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime ([Canetti2020], §3.1.2).

All definitions and theorems are original library infrastructure (no cited theorem), advancing
`#8377`. This module does **not** prove Canetti's interactive-Turing-machine UC composition theorem
(Theorem 3 or Theorem 22 of [Canetti2020]): it makes no PPT or Word-RAM running-time claims, models
no cumulative import tokens or dynamic/multi-session instantiation, and does not yet package a
protocol/adversary/simulator split (which downstream `#8377` modules build on top).

1. **Adaptive Multi-Step Execution and `BurstSim` Compositionality (`RunsAtMost`, `RunsWithin`,
   `StepBurstSim`)**: generalizes `BurstSim.step_of_eq`
   (`CslibFrontier/Crypto/Protocols/UC/TypedPush/Simulation.lean`) from single-step couplings to
   adaptive `1..k`-step randomized bursts (`BurstSim.step_of_runsWithin`), giving structural
   reflexivity, monotonicity, and transitivity (`StepBurstSim.refl`, `.mono`, `.trans`,
   `.transBurstSim`, `BurstSim.refl`, `.mono`), alongside unconditional distributional and concrete
   `Game.IndistinguishableWithin` chaining for arbitrary `BurstSim` (`eval_run_burst_le_trans`,
   `typedPush_burstSim_trans_indistinguishableWithin`). (General `BurstSim` is not structurally
   transitive without step-backing because output-probability inequalities allow unreachable shadow
   states on the intermediate system; see the concrete 3-system counterexample in namespace
   `CslibFrontierTests.Crypto.UCTypedPushCompose` in
   CslibFrontierTests/Crypto/UCTypedPushSimulation.lean.)
2. **Modular Subsystem Plugging and Nested Context Associativity (`SubSystem`, `AmbientContext`,
   `SubContext`, `plugSystem`)**: packages an encapsulated subsystem over `BurstExit.SubWiring`,
   plugs it into any `AmbientContext` over `Out ⊕ Sub` while automatically discharging
   `ReactiveTime`'s `SubWiring.Matches` (`plugSystem_subWiringMatches`), and proves exact
   nested-context associativity along `Equiv.sumAssoc` via `Simulation.reindexSystem`
   (`run_reindexSystem_plugSystem_compose`, `eval_run_plugSystem_compose`,
   `eval_exec_plugSystem_compose`).
3. **Context Absorption (`AmbientContext.absorbEnv`) and Modular Contextual Transfer**: absorbs any
   outer-burst-bounded `AmbientContext` (`OuterExitsWithin`) into a standalone
   `EnvComponent bdrySig.dual` preserving sampling-call budgets (`isBounded_absorbEnv`), constructs
   `StepBurstSim (sub.close (ctx.absorbEnv k_out)) (plugSystem ctx sub) k_out`
   (`stepBurstSimAbsorbEnv`), and lifts concrete `ε`-indistinguishability between standalone
   subsystems (`subSystemGame`) to `plugSystem ctx sub₁` vs. `plugSystem ctx sub₂` for a fixed
   `ctx` (`typedPush_plugSystem_indistinguishableWithin_of_sub`,
   `typedPush_plugSystem_indistinguishableWithin_of_sub_tail`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.RunsAtMost`, `RunsWithin`, `StepBurstSim`: adaptive
  bounded-step execution predicates and composable step-backed burst simulations.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubSystem`, `SubSystem.close`, `SubSystem.initState`,
  `CtxDest`, `AmbientContext`, `SubContext`, `plugSubDest`, `plugCtxDest`, `plugSystem`,
  `SubContext.plugSub`, `composeMidDest`, `composeCtxDest`, `AmbientContext.compose`: modular
  subsystem and context plugging.
* `Cslib.Crypto.Protocols.UC.TypedPush.AbsorbState`, `AmbientContext.initAbsorbState`,
  `AmbientContext.deliveryToken`, `AmbientContext.runOuterBurst`, `AmbientContext.absorbEnv`,
  `AmbientContext.OuterExitsWithin`, `subSystemGame`: context absorption into a standalone boundary
  environment and concrete subsystem games.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.RunsAtMost.comp`, `runsAtMost_runSubBurst`,
  `runsWithin_runSubBurst`: adaptive multi-step composition and `runSubBurst` bridges.
* `Cslib.Crypto.Protocols.UC.TypedPush.BurstSim.step_of_runsWithin`, `StepBurstSim.trans`,
  `StepBurstSim.transBurstSim`, `eval_run_burst_le_trans`,
  `typedPush_burstSim_trans_indistinguishableWithin`: burst-simulation compositionality and
  chaining.
* `Cslib.Crypto.Protocols.UC.TypedPush.plugSystem_subWiringMatches`,
  `run_reindexSystem_plugSystem_compose`, `eval_run_plugSystem_compose`: wiring compatibility and
  nested context associativity.
* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_absorbEnv`, `stepBurstSimAbsorbEnv`,
  `exists_init_coupling_absorbEnv`, `eval_run_absorbEnv_le`, `eval_run_plugSystem_eq_absorbEnv`,
  `advantage_plugSystem_le_of_absorbEnv`, `typedPush_plugSystem_indistinguishableWithin_of_sub`,
  `typedPush_plugSystem_indistinguishableWithin_of_sub_tail`: context absorption and modular
  contextual-transfer composition.

## Interface lemmas

`RunsAtMost.mono`, `RunsWithin.mono`, `RunsWithin.one`, `RunsWithin.toRunsAtMost`,
`StepBurstSim.toBurstSim`, `StepBurstSim.refl`, `StepBurstSim.mono`, `BurstSim.refl`,
`BurstSim.mono`, `eval_exec_plugSystem_compose`, `eval_exec_plugSystem_eq_absorbEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* Original modular plugging, burst-composition, and context-absorption infrastructure over
  `UC.TypedPush` (general motivation from [Canetti2020]).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

private theorem choose_on_support {α β : Type*} (p : PMF α) (P : α → β → Prop) (d : α → β)
    (h : ∀ a ∈ p.support, ∃ b, P a b) : ∃ f : α → β, ∀ a ∈ p.support, P a (f a) := by
  classical
  refine ⟨fun a => if ha : a ∈ p.support then (h a ha).choose else d a, fun a ha => ?_⟩
  simpa only [ha, ↓reduceDIte] using (h a ha).choose_spec

private theorem pmf_glue_couplings {α β γ : Type*} (μ₁₂ : PMF (α × β)) (μ₂₃ : PMF (β × γ))
    (hmid : μ₂₃.map Prod.fst = μ₁₂.map Prod.snd) :
    ∃ μ₁₃ : PMF (α × γ),
      (∀ p ∈ μ₁₃.support, ∃ b, (p.1, b) ∈ μ₁₂.support ∧ (b, p.2) ∈ μ₂₃.support) ∧
      μ₁₃.map Prod.fst = μ₁₂.map Prod.fst ∧
      μ₁₃.map Prod.snd = μ₂₃.map Prod.snd := by
  let μ₁₃ := (PMF.pmfPullback μ₁₂ μ₂₃ Prod.snd Prod.fst).map fun ((a, _), (_, c)) => (a, c)
  refine ⟨μ₁₃, fun p hp => ?_, ?_, ?_⟩
  · supp_cases hp [μ₁₃] with ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, hab, rfl⟩
    obtain ⟨ha, hb, heq⟩ := PMF.pmfPullback_support hmid hab
    dsimp only at heq
    subst heq
    exact ⟨a₂, ha, hb⟩
  · have hf := congrArg (PMF.map Prod.fst) (PMF.pmfPullback_map_fst μ₁₂ μ₂₃ Prod.snd Prod.fst hmid)
    simpa only [μ₁₃, PMF.map_comp, Function.comp_def] using hf
  · have hs := congrArg (PMF.map Prod.snd) (PMF.pmfPullback_map_snd μ₁₂ μ₂₃ Prod.snd Prod.fst)
    simpa only [μ₁₃, PMF.map_comp, Function.comp_def] using hs

/-! ### Section 1: Adaptive multi-step execution and `BurstSim` compositionality -/

section BurstComposition

/-- Adaptive `0..k`-step randomized execution of `S` from configuration `x` producing distribution
`ν`: stop immediately (`pure`), take one step and continue adaptively within `k` steps (`step`), or
form a convex combination (`bind`). -/
inductive RunsAtMost {Node : Type} [DecidableEq Node] {envSig : PortSig}
    {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) :
    ℕ → SysCfg S → PMF (SysCfg S) → Prop where
  | pure (k : ℕ) (x : SysCfg S) : RunsAtMost S k x (PMF.pure x)
  | step {k : ℕ} {x : SysCfg S} {cont : SysCfg S → PMF (SysCfg S)}
      (hcont : ∀ y ∈ (step S x.1 x.2).eval.support, RunsAtMost S k y (cont y)) :
      RunsAtMost S (k + 1) x ((step S x.1 x.2).eval.bind cont)
  | bind {α : Type} {k : ℕ} {x : SysCfg S} (p : PMF α) (f : α → PMF (SysCfg S))
      (hf : ∀ a ∈ p.support, RunsAtMost S k x (f a)) :
      RunsAtMost S k x (p.bind f)

/-- Adaptive `1..k`-step randomized execution of `S` from `x` producing `ν`: at least one step
followed by `RunsAtMost S (k - 1)`. -/
@[expose] def RunsWithin {Node : Type} [DecidableEq Node] {envSig : PortSig}
    {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) (k : ℕ)
    (x : SysCfg S) (ν : PMF (SysCfg S)) : Prop :=
  1 ≤ k ∧ ∃ cont : SysCfg S → PMF (SysCfg S),
    ν = (step S x.1 x.2).eval.bind cont ∧
    ∀ y ∈ (step S x.1 x.2).eval.support, RunsAtMost S (k - 1) y (cont y)

section RunsProperties

variable {Node : Type} [DecidableEq Node] {envSig : PortSig} {nodeSig : Node → PortSig}
  {S : TypedSystem envSig nodeSig}

/-- Enlarging the step cap preserves `RunsAtMost`. -/
theorem RunsAtMost.mono {k₁ k₂ : ℕ} {x : SysCfg S} {ν : PMF (SysCfg S)}
    (hle : k₁ ≤ k₂) (h : RunsAtMost S k₁ x ν) : RunsAtMost S k₂ x ν := by
  induction h generalizing k₂ with
  | pure _ x => exact .pure k₂ x
  | step hcont ih =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    exact .step fun y hy => ih y hy (Nat.le_of_succ_le_succ hle)
  | bind p f _ ih => exact .bind p f fun a ha => ih a ha hle

/-- Sequencing `RunsAtMost S k₁` with a continuation satisfying `RunsAtMost S k₂` on support yields
`RunsAtMost S (k₁ + k₂)`. -/
theorem RunsAtMost.comp {k₁ k₂ : ℕ} {x : SysCfg S} {ν : PMF (SysCfg S)}
    {cont : SysCfg S → PMF (SysCfg S)} (h₁ : RunsAtMost S k₁ x ν)
    (h₂ : ∀ y ∈ ν.support, RunsAtMost S k₂ y (cont y)) :
    RunsAtMost S (k₁ + k₂) x (ν.bind cont) := by
  induction h₁ with
  | pure k₁ x =>
    rw [PMF.pure_bind]
    exact (h₂ x ((PMF.mem_support_pure_iff x x).mpr rfl)).mono (Nat.le_add_left k₂ k₁)
  | step hcont ih =>
    rw [PMF.bind_bind, Nat.succ_add]
    exact .step fun y hy => ih y hy fun z hz =>
      h₂ z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩)
  | bind p f _ ih =>
    rw [PMF.bind_bind]
    exact .bind p (fun a => (f a).bind cont) fun a ha => ih a ha fun z hz =>
      h₂ z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨a, ha, hz⟩)

/-- Enlarging the step cap preserves `RunsWithin`. -/
theorem RunsWithin.mono {k₁ k₂ : ℕ} {x : SysCfg S} {ν : PMF (SysCfg S)}
    (hle : k₁ ≤ k₂) (h : RunsWithin S k₁ x ν) : RunsWithin S k₂ x ν := by
  rcases h with ⟨hk₁, cont, rfl, hcont⟩
  exact ⟨hk₁.trans hle, cont, rfl, fun y hy => (hcont y hy).mono (Nat.sub_le_sub_right hle 1)⟩

/-- A single step satisfies `RunsWithin S k` for any `1 ≤ k`. -/
theorem RunsWithin.one {k : ℕ} (hk : 1 ≤ k) (x : SysCfg S) :
    RunsWithin S k x (step S x.1 x.2).eval :=
  ⟨hk, PMF.pure, (PMF.bind_pure _).symm, fun y _ => .pure (k - 1) y⟩

/-- Every `RunsWithin S k` execution satisfies `RunsAtMost S k`. -/
theorem RunsWithin.toRunsAtMost {k : ℕ} {x : SysCfg S} {ν : PMF (SysCfg S)}
    (h : RunsWithin S k x ν) : RunsAtMost S k x ν := by
  rcases h with ⟨hk, cont, rfl, hcont⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact .step hcont

/-- Every `runSubBurst` distribution satisfies `RunsAtMost` at its budget unconditionally. -/
theorem runsAtMost_runSubBurst {Sub : Type} [Fintype Sub] (embed : Sub ↪ Node)
    (k : ℕ) (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    RunsAtMost S k (ts, st)
      ((runSubBurst S embed k ts st).eval.map fun r => (r.sched, r.state)) := by
  induction k generalizing ts st with
  | zero =>
    simp only [runSubBurst_zero, ProbComp.eval_pure, PMF.pure_map]
    exact .pure 0 (ts, st)
  | succ k ih =>
    unfold runSubBurst
    cases ho : ts.output with
    | some _ =>
      simp only [ProbComp.eval_pure, PMF.pure_map]
      exact .pure (k + 1) (ts, st)
    | none =>
      cases ht : ts.token with
      | env _ =>
        simp only [ProbComp.eval_pure, PMF.pure_map]
        exact .pure (k + 1) (ts, st)
      | node u _ =>
        by_cases hu : u ∈ Finset.univ.image embed
        · simp only [hu, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure,
            PMF.pure_map]
          refine .step fun y _ => ?_
          change RunsAtMost S k (y.1, y.2)
            ((runSubBurst S embed k y.1 y.2).eval.bind (PMF.pure ∘ fun r => (r.sched, r.state)))
          rw [PMF.bind_pure_comp]
          exact ih y.1 y.2
        · simp only [hu, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
          exact .pure (k + 1) (ts, st)

/-- Starting at an embedded node (whether undecided or already decided) with positive budget
`1 ≤ k`, `runSubBurst` satisfies `RunsWithin S k`. -/
theorem runsWithin_runSubBurst {Sub : Type} [Fintype Sub] (embed : Sub ↪ Node)
    {k : ℕ} (hk : 1 ≤ k) {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    {i : Sub} {inp : PortInput (nodeSig (embed i))}
    (htok : ts.token = .node (embed i) inp) :
    RunsWithin S k (ts, st)
      ((runSubBurst S embed k ts st).eval.map fun r => (r.sched, r.state)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases ho : ts.output with
  | some _ =>
    have hstep : (step S ts st).eval = PMF.pure (ts, st) :=
      step_of_output_isSome S (ho ▸ Option.isSome_some) st ▸ ProbComp.eval_pure (ts, st)
    simp only [runSubBurst, ho, ProbComp.eval_pure, PMF.pure_map]
    exact hstep ▸ RunsWithin.one (Nat.succ_pos k') (ts, st)
  | none =>
    have hmem : embed i ∈ Finset.univ.image embed :=
      Finset.mem_image_of_mem embed (Finset.mem_univ i)
    let cont : SysCfg S → PMF (SysCfg S) := fun y =>
      (runSubBurst S embed k' y.1 y.2).eval.map fun r : SubBurstResult S => (r.sched, r.state)
    refine ⟨Nat.succ_pos k', cont, ?_, fun y _ => runsAtMost_runSubBurst embed k' y.1 y.2⟩
    simp only [runSubBurst, ho, htok, hmem, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind,
      ProbComp.eval_pure, PMF.pure_map, cont]
    exact congrArg (step S ts st).eval.bind (funext fun _ =>
      PMF.bind_pure_comp (f := fun r : SubBurstResult S => (r.sched, r.state)) (p := _))

private theorem runsAtMost_lower {k : ℕ} {x : SysCfg S} {ν : PMF (SysCfg S)}
    (h : RunsAtMost S k x ν) :
    ∀ m ≥ k, ∀ b,
      (ν.bind fun y => (runFrom S (m - k) y.1 y.2).eval.map (·.1.output)) (some b) ≤
        ((runFrom S m x.1 x.2).eval.map (·.1.output)) (some b) := by
  induction h with
  | pure k x =>
    intro m _ b
    rw [PMF.pure_bind]
    exact eval_runFrom_some_mono S (Nat.sub_le m k) x.1 x.2 b
  | step hcont ih =>
    intro m hm b
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [PMF.bind_bind, runFrom_succ, ProbComp.eval_bind, PMF.map_bind]
    exact PMF.bind_apply_mono_on_support _ _ fun y hy => by
      simpa only [Nat.succ_sub_succ_eq_sub] using ih y hy m' (by omega) b
  | bind p f _ ih =>
    intro m hm b
    rw [PMF.bind_bind]
    exact PMF.bind_apply_le_on_support p fun a ha => ih a ha m hm b

private theorem runsAtMost_upper {k : ℕ} {x : SysCfg S} {ν : PMF (SysCfg S)}
    (h : RunsAtMost S k x ν) :
    ∀ m b,
      ((runFrom S m x.1 x.2).eval.map (·.1.output)) (some b) ≤
        (ν.bind fun y => (runFrom S m y.1 y.2).eval.map (·.1.output)) (some b) := by
  induction h with
  | pure _ _ =>
    intro m b
    rw [PMF.pure_bind]
  | @step _ x' _ hcont ih =>
    intro m b
    rw [PMF.bind_bind]
    cases m with
    | zero =>
      cases ho : x'.1.output with
      | none =>
        simp only [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, ho,
          reduceCtorEq, ↓reduceIte, zero_le]
      | some c =>
        have hs : (step S x'.1 x'.2).eval = PMF.pure x' := by
          rw [step_of_output_isSome S (by simp only [ho, Option.isSome_some]) x'.2,
            ProbComp.eval_pure]
        rw [hs, PMF.pure_bind]
        exact ih x' (hs.symm ▸ (PMF.mem_support_pure_iff x' x').mpr rfl) 0 b
    | succ m' =>
      rw [runFrom_succ, ProbComp.eval_bind, PMF.map_bind]
      refine PMF.bind_apply_mono_on_support _ _ fun y hy => (ih y hy m' b).trans ?_
      exact PMF.bind_apply_mono_on_support _ _ fun z _ =>
        eval_runFrom_some_mono S (Nat.le_succ m') z.1 z.2 b
  | bind p f _ ih =>
    intro m b
    rw [PMF.bind_bind]
    exact PMF.le_bind_apply_on_support p fun a ha => ih a ha m b

private theorem pmf_bind_conditionalSnd_eq {α β γ : Type*}
    (μ : PMF (α × β)) (K : α × β → PMF γ) :
    μ.bind K = (μ.map Prod.snd).bind fun y =>
      (PMF.conditionalSnd (μ.map fun p => (p.2, p)) y).bind K := by
  have hrec := congrArg (fun d => d.bind fun q => K q.2)
    (PMF.bind_conditionalSnd (μ.map fun p => (p.2, p)))
  rw [PMF.map_fst_map_prodMk, PMF.bind_bind, PMF.bind_map] at hrec
  simpa only [PMF.bind_map, Function.comp_def] using hrec.symm

private theorem runsAtMost_bind_snd {α : Type} {k₁ k₂ : ℕ} {x₂ : SysCfg S}
    {μ : PMF (α × SysCfg S)} {K : α × SysCfg S → PMF (SysCfg S)}
    (h₁ : RunsAtMost S k₁ x₂ (μ.map Prod.snd))
    (h₂ : ∀ p ∈ μ.support, RunsAtMost S k₂ p.2 (K p)) :
    RunsAtMost S (k₁ + k₂) x₂ (μ.bind K) := by
  rw [pmf_bind_conditionalSnd_eq]
  refine h₁.comp fun y hy => .bind _ K fun p hp => ?_
  obtain ⟨hpmem, hpy⟩ := (PMF.mem_support_conditionalSnd_map_iff μ Prod.snd
    ((PMF.mem_support_iff _ _).mp hy) p).mp hp
  exact hpy ▸ h₂ p hpmem

private theorem runsWithin_bind_snd {α : Type} {k₁ k₂ : ℕ} {x₂ : SysCfg S}
    {μ : PMF (α × SysCfg S)} {K : α × SysCfg S → PMF (SysCfg S)}
    (h₁ : RunsWithin S k₁ x₂ (μ.map Prod.snd))
    (h₂ : ∀ p ∈ μ.support, RunsAtMost S k₂ p.2 (K p)) :
    RunsWithin S (k₁ + k₂) x₂ (μ.bind K) := by
  rcases h₁ with ⟨hk₁, cont, hmarg, hcont⟩
  refine ⟨by omega, fun z => (cont z).bind fun y =>
      (PMF.conditionalSnd (μ.map fun p => (p.2, p)) y).bind K,
    by rw [pmf_bind_conditionalSnd_eq, hmarg, PMF.bind_bind], fun z hz => ?_⟩
  rw [show k₁ + k₂ - 1 = (k₁ - 1) + k₂ by omega]
  refine (hcont z hz).comp fun y hy => .bind _ K fun p hp => ?_
  obtain ⟨hpmem, hpy⟩ := (PMF.mem_support_conditionalSnd_map_iff μ Prod.snd
    ((PMF.mem_support_iff _ _).mp (hmarg ▸ (PMF.mem_support_bind_iff ..).mpr ⟨z, hz, hy⟩)) p).mp hp
  exact hpy ▸ h₂ p hpmem

end RunsProperties

variable {Node₁ Node₂ Node₃ : Type} [DecidableEq Node₁] [DecidableEq Node₂] [DecidableEq Node₃]
  {eSig₁ : PortSig} {nSig₁ : Node₁ → PortSig}
  {eSig₂ : PortSig} {nSig₂ : Node₂ → PortSig}
  {eSig₃ : PortSig} {nSig₃ : Node₃ → PortSig}

/-- Discharge `BurstStepMatch k` directly from an adaptive `RunsWithin S₂ k` coupling (generalizing
`BurstSim.step_of_eq` from single steps to multi-step bursts). -/
theorem BurstSim.step_of_runsWithin {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {k : ℕ} (Rel : SysCfg S₁ → SysCfg S₂ → Prop) {x₁ : SysCfg S₁} {x₂ : SysCfg S₂}
    (μ : PMF (SysCfg S₁ × SysCfg S₂))
    (hRel : ∀ y ∈ μ.support, Rel y.1 y.2)
    (hFst : μ.map Prod.fst = (step S₁ x₁.1 x₁.2).eval)
    (hRun : RunsWithin S₂ k x₂ (μ.map Prod.snd)) :
    BurstStepMatch k Rel x₁ x₂ := by
  rcases hRun with ⟨hk, cont, hmarg, hcont⟩
  refine ⟨μ, hRel, hFst, ?_, ?_⟩
  · intro m hm b
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hmarg, PMF.bind_bind, runFrom_succ, ProbComp.eval_bind, PMF.map_bind]
    refine PMF.bind_apply_mono_on_support _ _ fun y hy => ?_
    simpa only [show m' + 1 - k = m' - (k - 1) by omega] using
      runsAtMost_lower (hcont y hy) m' (by omega) b
  · intro m hm b
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hmarg, PMF.bind_bind, runFrom_succ, ProbComp.eval_bind, PMF.map_bind]
    exact PMF.bind_apply_mono_on_support _ _ fun y hy => runsAtMost_upper (hcont y hy) m' b

/-- Step-backed stuttering burst simulation from `S₁` to `S₂` with burst factor `k`: each undecided
step of `S₁` is coupled to an adaptive `1..k`-step execution (`RunsWithin S₂ k`) of `S₂`. Unlike
general `BurstSim`, `StepBurstSim` is closed under structural composition (`StepBurstSim.trans`). -/
structure StepBurstSim (S₁ : TypedSystem eSig₁ nSig₁) (S₂ : TypedSystem eSig₂ nSig₂) (k : ℕ) :
    Type where
  /-- Simulation relation on paired configurations. -/
  Rel : SysCfg S₁ → SysCfg S₂ → Prop
  /-- Related configurations agree on their scheduler output bit. -/
  output_eq : ∀ {x₁ x₂}, Rel x₁ x₂ → x₁.1.output = x₂.1.output
  /-- Coupled single step of `S₁` matched by an adaptive `1..k`-step burst of `S₂`. -/
  step_match : ∀ {x₁ x₂}, Rel x₁ x₂ → x₁.1.output = none →
    ∃ μ : PMF (SysCfg S₁ × SysCfg S₂),
      (∀ y ∈ μ.support, Rel y.1 y.2) ∧
      μ.map Prod.fst = (step S₁ x₁.1 x₁.2).eval ∧
      RunsWithin S₂ k x₂ (μ.map Prod.snd)

/-- Forget step-backing to view any `StepBurstSim` as a `BurstSim` with the same `Rel` and `k`. -/
@[expose] def StepBurstSim.toBurstSim {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {k : ℕ} (sbs : StepBurstSim S₁ S₂ k) : BurstSim S₁ S₂ k where
  Rel := sbs.Rel
  output_eq := sbs.output_eq
  step_match h ho := by
    obtain ⟨μ, hRel, hFst, hRun⟩ := sbs.step_match h ho
    exact BurstSim.step_of_runsWithin sbs.Rel μ hRel hFst hRun

/-- Reflexivity of `StepBurstSim` at burst factor `1`. -/
@[expose] def StepBurstSim.refl (S : TypedSystem eSig₁ nSig₁) : StepBurstSim S S 1 where
  Rel := Eq
  output_eq h := h ▸ rfl
  step_match {x₁ x₂} h _ := by
    subst h
    refine ⟨(step S x₁.1 x₁.2).eval.map fun y => (y, y), fun y hy => ?_, ?_, ?_⟩
    · supp_cases hy with ⟨z, _, rfl⟩
      rfl
    · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
    · rw [PMF.map_comp, show Prod.snd ∘ (fun y : SysCfg S => (y, y)) = id from rfl, PMF.map_id]
      exact RunsWithin.one le_rfl x₁

/-- Enlarging the burst factor preserves `StepBurstSim`. -/
@[expose] def StepBurstSim.mono {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (sbs : StepBurstSim S₁ S₂ k₁) : StepBurstSim S₁ S₂ k₂ where
  Rel := sbs.Rel
  output_eq := sbs.output_eq
  step_match h ho := by
    obtain ⟨μ, hRel, hFst, hRun⟩ := sbs.step_match h ho
    exact ⟨μ, hRel, hFst, hRun.mono hle⟩

/-- Reflexivity of `BurstSim` at burst factor `1`. -/
@[expose] def BurstSim.refl (S : TypedSystem eSig₁ nSig₁) : BurstSim S S 1 :=
  (StepBurstSim.refl S).toBurstSim

/-- Enlarging the burst factor preserves `BurstSim` (for all `k₁ ≤ k₂`, including `k₁ = 0`). -/
@[expose] def BurstSim.mono {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (bs : BurstSim S₁ S₂ k₁) : BurstSim S₁ S₂ k₂ where
  Rel := bs.Rel
  output_eq := bs.output_eq
  step_match h ho := by
    obtain ⟨μ, hRel, hFst, hLo, hHi⟩ := bs.step_match h ho
    refine ⟨μ, hRel, hFst, fun m hm b => ?_, hHi⟩
    refine (PMF.bind_apply_mono_on_support _ _ fun y _ =>
      eval_runFrom_some_mono S₂ (Nat.sub_le_sub_left hle m) y.1 y.2 b).trans ?_
    exact hLo m (hle.trans hm) b

private structure StepLiftWitness {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃}
    (Rel : SysCfg S₂ → SysCfg S₃ → Prop) (r : ℕ) (x₃ : SysCfg S₃)
    (ν₂ : PMF (SysCfg S₂)) (μ : PMF (SysCfg S₂ × SysCfg S₃)) : Prop where
  support_rel : ∀ y ∈ μ.support, Rel y.1 y.2
  map_fst : μ.map Prod.fst = ν₂
  runs_snd : RunsAtMost S₃ r x₃ (μ.map Prod.snd)

private theorem lift_runsAtMost_stepBurstSim
    {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃} {k₂ r : ℕ}
    (sbs₂ : StepBurstSim S₂ S₃ k₂) {x₂ : SysCfg S₂} {ν₂ : PMF (SysCfg S₂)}
    (hRun : RunsAtMost S₂ r x₂ ν₂) :
    ∀ {x₃ : SysCfg S₃}, sbs₂.Rel x₂ x₃ →
      ∃ μ, StepLiftWitness sbs₂.Rel (r * k₂) x₃ ν₂ μ := by
  induction hRun with
  | pure r x₂ =>
    intro x₃ hrel
    exact ⟨PMF.pure (x₂, x₃),
      fun y hy => (PMF.mem_support_pure_iff ..).mp hy ▸ hrel,
      PMF.pure_map .., (PMF.pure_map (f := Prod.snd) (x₂, x₃)).symm ▸ .pure (r * k₂) x₃⟩
  | @bind _ r x₂ p f _ ih =>
    intro x₃ hrel
    obtain ⟨g, hg⟩ := choose_on_support p (fun a => StepLiftWitness sbs₂.Rel (r * k₂) x₃ (f a))
      (fun _ => PMF.pure (x₂, x₃)) fun a ha => ih a ha hrel
    refine ⟨p.bind g, fun y hy => ?_, ?_, ?_⟩
    · supp_cases hy with ⟨a, ha, hga⟩
      exact (hg a ha).support_rel y hga
    · rw [PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun a ha => (hg a ha).map_fst
    · rw [PMF.map_bind]
      exact .bind p (fun a => (g a).map Prod.snd) fun a ha => (hg a ha).runs_snd
  | @step r x₂ cont _ ih =>
    intro x₃ hrel
    cases ho₂ : x₂.1.output with
    | some _ =>
      have hs : (step S₂ x₂.1 x₂.2).eval = PMF.pure x₂ :=
        step_of_output_isSome S₂ (ho₂ ▸ Option.isSome_some) x₂.2 ▸ ProbComp.eval_pure x₂
      obtain ⟨μ, hW⟩ := ih x₂ (hs.symm ▸ (PMF.mem_support_pure_iff x₂ x₂).mpr rfl) hrel
      exact ⟨μ, hW.support_rel, hW.map_fst.trans (by rw [hs, PMF.pure_bind]),
        hW.runs_snd.mono (Nat.mul_le_mul_right k₂ (Nat.le_succ r))⟩
    | none =>
      obtain ⟨μh, hRh, hFh, hRunh⟩ := sbs₂.step_match hrel ho₂
      obtain ⟨K, hK⟩ := choose_on_support μh
        (fun p => StepLiftWitness sbs₂.Rel (r * k₂) p.2 (cont p.1)) PMF.pure fun p hp =>
          ih p.1 (hFh ▸ (PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩) (hRh p hp)
      refine ⟨μh.bind K, fun y hy => ?_, ?_, ?_⟩
      · supp_cases hy with ⟨p, hp, hKp⟩
        exact (hK p hp).support_rel y hKp
      · rw [PMF.map_bind, ← hFh, PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun p hp => (hK p hp).map_fst
      · rw [PMF.map_bind, Nat.succ_mul, Nat.add_comm]
        exact runsAtMost_bind_snd hRunh.toRunsAtMost fun p hp => (hK p hp).runs_snd

/-- Structural transitivity of `StepBurstSim` (`k₁ * k₂` with no positivity hypotheses). -/
@[expose] def StepBurstSim.trans
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃}
    {k₁ k₂ : ℕ} (sbs₁ : StepBurstSim S₁ S₂ k₁) (sbs₂ : StepBurstSim S₂ S₃ k₂) :
    StepBurstSim S₁ S₃ (k₁ * k₂) where
  Rel x₁ x₃ := ∃ x₂, sbs₁.Rel x₁ x₂ ∧ sbs₂.Rel x₂ x₃
  output_eq := fun ⟨_, h₁, h₂⟩ => (sbs₁.output_eq h₁).trans (sbs₂.output_eq h₂)
  step_match := by
    rintro x₁ x₃ ⟨x₂, h₁, h₂⟩ ho₁
    obtain ⟨μ₁₂, hR₁₂, hF₁₂, hk₁, cont₂, hS₁₂, hcont₂⟩ := sbs₁.step_match h₁ ho₁
    obtain ⟨μh, hRh, hFh, hRunh⟩ := sbs₂.step_match h₂ ((sbs₁.output_eq h₁).symm.trans ho₁)
    obtain ⟨K, hK⟩ := choose_on_support μh
      (fun p => StepLiftWitness sbs₂.Rel ((k₁ - 1) * k₂) p.2 (cont₂ p.1)) PMF.pure fun p hp =>
        lift_runsAtMost_stepBurstSim sbs₂
          (hcont₂ p.1 (hFh ▸ (PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩)) (hRh p hp)
    let μ₂₃ := μh.bind K
    have hF₂₃ : μ₂₃.map Prod.fst = μ₁₂.map Prod.snd := by
      rw [hS₁₂, PMF.map_bind, ← hFh, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun p hp => (hK p hp).map_fst
    obtain ⟨μ₁₃, hSup, hF₁₃, hS₁₃⟩ := pmf_glue_couplings μ₁₂ μ₂₃ hF₂₃
    refine ⟨μ₁₃, fun y hy => ?_, hF₁₃.trans hF₁₂, ?_⟩
    · obtain ⟨y₂, hy₁, hy₂⟩ := hSup y hy
      supp_cases hy₂ [μ₂₃] with ⟨r, hr, hKr⟩
      exact ⟨y₂, hR₁₂ (y.1, y₂) hy₁, (hK r hr).support_rel (y₂, y.2) hKr⟩
    · rw [hS₁₃, PMF.map_bind, show k₁ * k₂ = k₂ + (k₁ - 1) * k₂ by
        obtain ⟨k₁', rfl⟩ : ∃ k₁', k₁ = k₁' + 1 := ⟨k₁ - 1, by omega⟩
        rw [Nat.succ_mul, Nat.add_sub_cancel, Nat.add_comm]]
      exact runsWithin_bind_snd hRunh fun p hp => (hK p hp).runs_snd

private structure BurstLiftWitness {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃}
    (Rel : SysCfg S₂ → SysCfg S₃ → Prop) (r : ℕ) (x₃ : SysCfg S₃)
    (ν₂ : PMF (SysCfg S₂)) (μ : PMF (SysCfg S₂ × SysCfg S₃)) : Prop where
  support_rel : ∀ y ∈ μ.support, Rel y.1 y.2
  map_fst : μ.map Prod.fst = ν₂
  lower : ∀ m ≥ r, ∀ b,
    ((μ.map Prod.snd).bind fun y => (runFrom S₃ (m - r) y.1 y.2).eval.map (·.1.output)) (some b) ≤
      ((runFrom S₃ m x₃.1 x₃.2).eval.map (·.1.output)) (some b)
  upper : ∀ m b,
    ((runFrom S₃ m x₃.1 x₃.2).eval.map (·.1.output)) (some b) ≤
      ((μ.map Prod.snd).bind fun y => (runFrom S₃ m y.1 y.2).eval.map (·.1.output)) (some b)

omit [DecidableEq Node₂] in
private theorem burst_step_combine_bounds {S₂ : TypedSystem eSig₂ nSig₂}
    {S₃ : TypedSystem eSig₃ nSig₃} {k₂ r : ℕ} {x₃ : SysCfg S₃}
    {μh : PMF (SysCfg S₂ × SysCfg S₃)} {K : SysCfg S₂ × SysCfg S₃ → PMF (SysCfg S₂ × SysCfg S₃)}
    (hLoh : ∀ m ≥ k₂, ∀ b,
      ((μh.map Prod.snd).bind fun y =>
        (runFrom S₃ (m - k₂) y.1 y.2).eval.map (·.1.output)) (some b) ≤
        ((runFrom S₃ m x₃.1 x₃.2).eval.map (·.1.output)) (some b))
    (hHih : ∀ m ≥ 1, ∀ b,
      ((runFrom S₃ m x₃.1 x₃.2).eval.map (·.1.output)) (some b) ≤
        ((μh.map Prod.snd).bind fun y =>
          (runFrom S₃ (m - 1) y.1 y.2).eval.map (·.1.output)) (some b))
    (hLoK : ∀ y₂ y₃, (y₂, y₃) ∈ μh.support → ∀ m ≥ r, ∀ b,
      (((K (y₂, y₃)).map Prod.snd).bind fun y =>
        (runFrom S₃ (m - r) y.1 y.2).eval.map (·.1.output)) (some b) ≤
        ((runFrom S₃ m y₃.1 y₃.2).eval.map (·.1.output)) (some b))
    (hHiK : ∀ y₂ y₃, (y₂, y₃) ∈ μh.support → ∀ m b,
      ((runFrom S₃ m y₃.1 y₃.2).eval.map (·.1.output)) (some b) ≤
        (((K (y₂, y₃)).map Prod.snd).bind fun y =>
          (runFrom S₃ m y.1 y.2).eval.map (·.1.output)) (some b)) :
    (∀ m ≥ k₂ + r, ∀ b,
      (((μh.bind K).map Prod.snd).bind fun y =>
        (runFrom S₃ (m - (k₂ + r)) y.1 y.2).eval.map (·.1.output)) (some b) ≤
        ((runFrom S₃ m x₃.1 x₃.2).eval.map (·.1.output)) (some b)) ∧
    (∀ m ≥ 1, ∀ b,
      ((runFrom S₃ m x₃.1 x₃.2).eval.map (·.1.output)) (some b) ≤
        (((μh.bind K).map Prod.snd).bind fun y =>
          (runFrom S₃ (m - 1) y.1 y.2).eval.map (·.1.output)) (some b)) := by
  refine ⟨fun m hm b => ?_, fun m hm b => ?_⟩
  · rw [PMF.map_bind, PMF.bind_bind]
    refine le_trans ?_ (hLoh m (by omega) b)
    rw [PMF.bind_map]
    refine PMF.bind_apply_mono_on_support μh (some b) fun ⟨y₂, y₃⟩ hp => ?_
    rw [show m - (k₂ + r) = (m - k₂) - r by omega]
    exact hLoK y₂ y₃ hp (m - k₂) (by omega) b
  · rw [PMF.map_bind, PMF.bind_bind]
    refine (hHih m hm b).trans ?_
    rw [PMF.bind_map]
    exact PMF.bind_apply_mono_on_support μh (some b) fun ⟨y₂, y₃⟩ hp => hHiK y₂ y₃ hp (m - 1) b

private theorem lift_runsAtMost_burstSim
    {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃} {k₂ r : ℕ}
    (bs₂ : BurstSim S₂ S₃ k₂) {x₂ : SysCfg S₂} {ν₂ : PMF (SysCfg S₂)}
    (hRun : RunsAtMost S₂ r x₂ ν₂) :
    ∀ {x₃ : SysCfg S₃}, bs₂.Rel x₂ x₃ →
      ∃ μ, BurstLiftWitness bs₂.Rel (r * k₂) x₃ ν₂ μ := by
  induction hRun with
  | pure r x₂ => exact fun {x₃} hrel => ⟨PMF.pure (x₂, x₃),
      fun y hy => (PMF.mem_support_pure_iff ..).mp hy ▸ hrel, PMF.pure_map ..,
      fun m _ b => by simpa only [PMF.pure_map, PMF.pure_bind] using
        eval_runFrom_some_mono S₃ (Nat.sub_le m _) x₃.1 x₃.2 b,
      fun m b => by rw [PMF.pure_map, PMF.pure_bind]⟩
  | @bind _ r x₂ p f _ ih =>
    intro x₃ hrel
    obtain ⟨g, hg⟩ := choose_on_support p (fun a => BurstLiftWitness bs₂.Rel (r * k₂) x₃ (f a))
      (fun _ => PMF.pure (x₂, x₃)) fun a ha => ih a ha hrel
    refine ⟨p.bind g, fun y hy => ((PMF.mem_support_bind_iff ..).mp hy).elim
        fun a h => (hg a h.1).support_rel y h.2,
      (PMF.map_bind ..).trans (PMF.bind_congr_on_support _ _ _ fun a ha => (hg a ha).map_fst),
      fun m hm b => ?_, fun m b => ?_⟩
    · rw [PMF.map_bind, PMF.bind_bind]
      exact PMF.bind_apply_le_on_support p fun a ha => (hg a ha).lower m hm b
    · rw [PMF.map_bind, PMF.bind_bind]
      exact PMF.le_bind_apply_on_support p fun a ha => (hg a ha).upper m b
  | @step r x₂ cont _ ih =>
    intro x₃ hrel
    cases ho₂ : x₂.1.output with
    | some _ =>
      have hs : (step S₂ x₂.1 x₂.2).eval = PMF.pure x₂ :=
        step_of_output_isSome S₂ (ho₂ ▸ Option.isSome_some) x₂.2 ▸ ProbComp.eval_pure x₂
      obtain ⟨μ, hW⟩ := ih x₂ (hs.symm ▸ (PMF.mem_support_pure_iff ..).mpr rfl) hrel
      refine ⟨μ, hW.support_rel, hW.map_fst.trans (by rw [hs, PMF.pure_bind]),
        fun m hm b => (PMF.bind_apply_mono_on_support _ _ fun y _ => eval_runFrom_some_mono S₃
          (Nat.sub_le_sub_left (Nat.mul_le_mul_right k₂ (Nat.le_succ r)) m) y.1 y.2 b).trans
          (hW.lower m ((Nat.mul_le_mul_right k₂ (Nat.le_succ r)).trans hm) b), hW.upper⟩
    | none =>
      obtain ⟨μh, hRh, hFh, hLoh, hHih⟩ := bs₂.step_match hrel ho₂
      obtain ⟨K, hK⟩ := choose_on_support μh
        (fun p => BurstLiftWitness bs₂.Rel (r * k₂) p.2 (cont p.1)) PMF.pure fun p hp =>
          ih p.1 (hFh ▸ (PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩) (hRh p hp)
      have hcomb := burst_step_combine_bounds hLoh hHih
        (fun y₂ y₃ hp => (hK (y₂, y₃) hp).lower) (fun y₂ y₃ hp => (hK (y₂, y₃) hp).upper)
      refine ⟨μh.bind K, fun y hy => ((PMF.mem_support_bind_iff ..).mp hy).elim
          fun p h => (hK p h.1).support_rel y h.2, ?_, fun m hm b => ?_, fun m b => ?_⟩
      · rw [PMF.map_bind, ← hFh, PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun p hp => (hK p hp).map_fst
      · rw [Nat.succ_mul, Nat.add_comm] at hm ⊢
        exact hcomb.1 m hm b
      · cases m with
        | zero => simp [runFrom_zero, PMF.pure_map, (bs₂.output_eq hrel).symm.trans ho₂]
        | succ m' =>
          exact (hcomb.2 (m' + 1) (Nat.succ_pos m') b).trans
            (PMF.bind_apply_mono_on_support _ _ fun y _ =>
              eval_runFrom_some_mono S₃ (Nat.le_succ m') y.1 y.2 b)

/-- Compose a step-backed `StepBurstSim S₁ S₂ k₁` on the left with any `BurstSim S₂ S₃ k₂` on the
right to obtain `BurstSim S₁ S₃ (k₁ * k₂)`. -/
@[expose] def StepBurstSim.transBurstSim
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃}
    {k₁ k₂ : ℕ} (sbs₁ : StepBurstSim S₁ S₂ k₁) (bs₂ : BurstSim S₂ S₃ k₂) :
    BurstSim S₁ S₃ (k₁ * k₂) where
  Rel x₁ x₃ := ∃ x₂, sbs₁.Rel x₁ x₂ ∧ bs₂.Rel x₂ x₃
  output_eq := fun ⟨_, h₁, h₂⟩ => (sbs₁.output_eq h₁).trans (bs₂.output_eq h₂)
  step_match := by
    rintro x₁ x₃ ⟨x₂, h₁, h₂⟩ ho₁
    obtain ⟨μ₁₂, hR₁₂, hF₁₂, hk₁, cont₂, hS₁₂, hcont₂⟩ := sbs₁.step_match h₁ ho₁
    obtain ⟨μh, hRh, hFh, hLoh, hHih⟩ := bs₂.step_match h₂ ((sbs₁.output_eq h₁).symm.trans ho₁)
    obtain ⟨K, hK⟩ := choose_on_support μh
      (fun p => BurstLiftWitness bs₂.Rel ((k₁ - 1) * k₂) p.2 (cont₂ p.1)) PMF.pure fun p hp =>
        lift_runsAtMost_burstSim bs₂
          (hcont₂ p.1 (hFh ▸ (PMF.mem_support_map_iff ..).mpr ⟨p, hp, rfl⟩)) (hRh p hp)
    let μ₂₃ := μh.bind K
    have hF₂₃ : μ₂₃.map Prod.fst = μ₁₂.map Prod.snd := by
      rw [hS₁₂, PMF.map_bind, ← hFh, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun p hp => (hK p hp).map_fst
    obtain ⟨μ₁₃, hSup, hF₁₃, hS₁₃⟩ := pmf_glue_couplings μ₁₂ μ₂₃ hF₂₃
    have hcomb := burst_step_combine_bounds hLoh hHih
      (fun y₂ y₃ hp => (hK (y₂, y₃) hp).lower) (fun y₂ y₃ hp => (hK (y₂, y₃) hp).upper)
    have hkEq : k₁ * k₂ = k₂ + (k₁ - 1) * k₂ := by
      obtain ⟨k₁', rfl⟩ : ∃ k₁', k₁ = k₁' + 1 := ⟨k₁ - 1, by omega⟩
      rw [Nat.succ_mul, Nat.add_sub_cancel, Nat.add_comm]
    refine ⟨μ₁₃, fun y hy => ?_, hF₁₃.trans hF₁₂, ?_, ?_⟩
    · obtain ⟨y₂, hy₁, hy₂⟩ := hSup y hy
      supp_cases hy₂ [μ₂₃] with ⟨r, hr, hKr⟩
      exact ⟨y₂, hR₁₂ (y.1, y₂) hy₁, (hK r hr).support_rel (y₂, y.2) hKr⟩
    · simpa only [hS₁₃, hkEq] using hcomb.1
    · simpa only [hS₁₃] using hcomb.2

/-- Unconditional distributional chaining of arbitrary `BurstSim S₁ S₂ k₁` and `BurstSim S₂ S₃ k₂`
(without step-backing and for all `k₁, k₂ : ℕ`). -/
theorem eval_run_burst_le_trans [FinEnum Node₁] [FinEnum Node₂] [FinEnum Node₃]
    {k₁ k₂ : ℕ} {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {S₃ : TypedSystem eSig₃ nSig₃}
    (bs₁ : BurstSim S₁ S₂ k₁) (bs₂ : BurstSim S₂ S₃ k₂) (aux : List Bool)
    (hInit₁ : ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs₁.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    (hInit₂ : ∃ μ₀ : PMF (SystemState S₂ × SystemState S₃),
      (∀ st ∈ μ₀.support, bs₂.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₂).eval ∧ μ₀.map Prod.snd = (initSystem S₃).eval) :
    (∀ n b, (run S₁ aux n).eval (some b) ≤ (run S₃ aux (n * (k₁ * k₂))).eval (some b)) ∧
    (∀ m b, (run S₃ aux m).eval (some b) ≤ (run S₁ aux m).eval (some b)) := by
  have h1 := eval_run_burst_le bs₁ aux hInit₁
  have h2 := eval_run_burst_le bs₂ aux hInit₂
  refine ⟨fun n b => ?_, fun m b => (h2.2 m b).trans (h1.2 m b)⟩
  refine (h1.1 n b).trans ?_
  rw [← Nat.mul_assoc]
  exact h2.1 (n * k₁) b

/-- Concrete `Game.IndistinguishableWithin` chaining across two arbitrary `BurstSim` hops
(`k₁` and `k₂`) with combined fuel `(k₁ * k₂) * n` and timeout loss bounded on `S₁`. -/
theorem typedPush_burstSim_trans_indistinguishableWithin
    [FinEnum Node₁] [FinEnum Node₂] [FinEnum Node₃] {Resource : Type*} {k₁ k₂ : ℕ}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂} {S₃ : TypedSystem eSig₃ nSig₃}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (bs₁ : BurstSim S₁ S₂ k₁) (bs₂ : BurstSim S₂ S₃ k₂)
    (hInit₁ : ∀ n r aux, Within n r aux → ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs₁.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    (hInit₂ : ∀ n r aux, Within n r aux → ∃ μ₀ : PMF (SystemState S₂ × SystemState S₃),
      (∀ st ∈ μ₀.support, bs₂.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₂).eval ∧ μ₀.map Prod.snd = (initSystem S₃).eval)
    (hTail : Game.SuccWithin (typedPushTimeoutGame S₁) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S₁)
      (fun aux n => typedPushGame S₃ aux ((k₁ * k₂) * n)) Within tail := by
  intro n r aux hw
  have hch := eval_run_burst_le_trans bs₁ bs₂ aux (hInit₁ n r aux hw) (hInit₂ n r aux hw)
  have h1 : typedPushGame S₁ aux n true ≤
      typedPushGame S₃ aux ((k₁ * k₂) * n) true + (run S₁ aux n).eval none := by
    rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm (k₁ * k₂) n]
    exact (hch.1 n true).trans le_self_add
  have h2 : typedPushGame S₃ aux ((k₁ * k₂) * n) true ≤
      typedPushGame S₁ aux n true + (run S₁ aux n).eval none := by
    rcases Nat.eq_zero_or_pos (k₁ * k₂) with hzero | hpos
    · rw [hzero, Nat.zero_mul, eval_typedPushGame_true, eval_run_zero]
      simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_le]
    · rw [eval_typedPushGame_true, eval_typedPushGame_true, Nat.mul_comm (k₁ * k₂) n]
      exact (hch.2 (n * (k₁ * k₂)) true).trans
        (eval_run_some_le_add_none S₁ aux (Nat.le_mul_of_pos_right n hpos) true)
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  have hsucc := hTail n r aux hw
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at hsucc
  refine NNReal.coe_le_coe.mp (hadv.trans ?_)
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top ((run S₁ aux n).eval) none)]
  exact NNReal.coe_le_coe.mpr hsucc

end BurstComposition

/-! ### Section 2: Modular subsystem plugging and nested context associativity -/

section ModularPlugging

/-- A self-contained typed push subsystem with external boundary signature `bdrySig` and internal
node family `subSig`: bundles internal components, boundary entry routing (`entry`), and internal
plus boundary-exit wiring (`BurstExit.SubWiring`). -/
structure SubSystem {Sub : Type} (bdrySig : PortSig) (subSig : Sub → PortSig) : Type 1 where
  /-- Internal push components of the subsystem. -/
  comp : (i : Sub) → PushComponent (subSig i)
  /-- Routing of each boundary input port into an internal node or directly to a boundary exit. -/
  entry : (p : bdrySig.InPort) → WireDest bdrySig.dual subSig (bdrySig.inMsg p)
  /-- Internal and boundary-exit output wiring of the subsystem nodes. -/
  wiring : SubWiring bdrySig subSig

/-- Close a `SubSystem bdrySig subSig` with a standalone boundary environment `Z` to obtain a full
`TypedSystem bdrySig.dual subSig`. -/
@[expose] def SubSystem.close {Sub : Type} {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig) (Z : EnvComponent bdrySig.dual) :
    TypedSystem bdrySig.dual subSig where
  env := Z
  comp := sub.comp
  wiring := { fromEnv := sub.entry, fromNode := sub.wiring.fromSub }

/-- Initialize all internal components of `sub` with an empty halted set. -/
@[expose] def SubSystem.initState {Sub : Type} [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig) : ProbComp (SubCompState sub.comp) :=
  let e : Sub ≃ Fin (FinEnum.card Sub) := FinEnum.equiv
  do
    let vec ← OracleComp.pi fun k : Fin (FinEnum.card Sub) => (sub.comp (e.symm k)).init
    return ⟨fun i =>
      cast (congrArg (fun j => (sub.comp j).State) (e.symm_apply_apply i)) (vec (e i)), ∅⟩

/-- Destination of an outer wire in an `AmbientContext` or `SubContext`: route to the outer
environment/boundary (`toEnv`), to a local outer node (`toOuter`), or into the subsystem hole
(`toSub`). -/
inductive CtxDest {Out : Type} (envSig : PortSig) (outSig : Out → PortSig)
    (bdrySig : PortSig) (M : Type) : Type where
  /-- Route to the environment or outer-boundary input port `port`. -/
  | toEnv (port : envSig.InPort) (h : envSig.inMsg port = M := by rfl)
  /-- Route to local outer component `dst`'s input port `port`. -/
  | toOuter (dst : Out) (port : (outSig dst).InPort)
      (h : (outSig dst).inMsg port = M := by rfl)
  /-- Route into the subsystem hole's input port `port`. -/
  | toSub (port : bdrySig.InPort) (h : bdrySig.inMsg port = M := by rfl)

/-- An ambient execution context surrounding a subsystem hole of signature `bdrySig`: bundles the
environment `env`, outer nodes `outComp`, outer routing (`fromEnv`, `fromOuter`), and return
routing `fromSub` from every boundary exit of the subsystem back to `env` or an outer node. -/
structure AmbientContext {Out : Type} (envSig : PortSig) (outSig : Out → PortSig)
    (bdrySig : PortSig) : Type 1 where
  /-- Distinguished environment component. -/
  env : EnvComponent envSig
  /-- Outer non-environment components outside the subsystem boundary. -/
  outComp : (o : Out) → PushComponent (outSig o)
  /-- Routing of each environment output port. -/
  fromEnv : (p : envSig.OutPort) → CtxDest envSig outSig bdrySig (envSig.outMsg p)
  /-- Routing of each outer component's output port. -/
  fromOuter : (o : Out) → (p : (outSig o).OutPort) →
    CtxDest envSig outSig bdrySig ((outSig o).outMsg p)
  /-- Return routing of each subsystem boundary exit back to `env` or an outer node. -/
  fromSub : (q : bdrySig.OutPort) → WireDest envSig outSig (bdrySig.outMsg q)

/-- A middle/wrapper subsystem context with outer boundary `midSig`, local nodes `Out₂`, and inner
subsystem hole `bdrySig` (modeling a hybrid protocol calling a sub-functionality). -/
structure SubContext {Out₂ : Type} (midSig : PortSig) (outSig₂ : Out₂ → PortSig)
    (bdrySig : PortSig) : Type 1 where
  /-- Local push components of the wrapper layer. -/
  comp : (o : Out₂) → PushComponent (outSig₂ o)
  /-- Routing of outer boundary inputs into `midSig` exit, a local node, or the inner hole. -/
  entry : (p : midSig.InPort) → CtxDest midSig.dual outSig₂ bdrySig (midSig.inMsg p)
  /-- Routing of local node outputs into `midSig` exit, another local node, or the inner hole. -/
  fromNode : (o : Out₂) → (p : (outSig₂ o).OutPort) →
    CtxDest midSig.dual outSig₂ bdrySig ((outSig₂ o).outMsg p)
  /-- Routing of inner hole boundary exits to `midSig` exit or a local node. -/
  fromSub : (q : bdrySig.OutPort) → WireDest midSig.dual outSig₂ (bdrySig.outMsg q)

private def liftOuterDest {Out Sub : Type} {envSig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig} {M : Type} :
    WireDest envSig outSig M → WireDest envSig (Sum.elim outSig subSig) M
  | .toEnv p h => .toEnv p h
  | .toNode o p h => .toNode (.inl o) p h

/-- Route a subsystem-internal/exit destination `WireDest bdrySig.dual subSig M` into `Out ⊕ Sub`
using `fromSub`. -/
@[expose] def plugSubDest {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig} {M : Type}
    (fromSub : (q : bdrySig.OutPort) → WireDest envSig outSig (bdrySig.outMsg q)) :
    WireDest bdrySig.dual subSig M → WireDest envSig (Sum.elim outSig subSig) M
  | .toEnv q hq =>
    match fromSub q with
    | .toEnv r hr => .toEnv r (hr.trans hq)
    | .toNode o r hr => .toNode (.inl o) r (hr.trans hq)
  | .toNode s r hr => .toNode (.inr s) r hr

/-- Route a context destination `CtxDest` into `Out ⊕ Sub` by resolving `.toSub` through `entry`
and `fromSub`. -/
@[expose] def plugCtxDest {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig} {M : Type}
    (fromSub : (q : bdrySig.OutPort) → WireDest envSig outSig (bdrySig.outMsg q))
    (entry : (p : bdrySig.InPort) → WireDest bdrySig.dual subSig (bdrySig.inMsg p)) :
    CtxDest envSig outSig bdrySig M → WireDest envSig (Sum.elim outSig subSig) M
  | .toEnv p h => .toEnv p h
  | .toOuter o p h => .toNode (.inl o) p h
  | .toSub p h => h ▸ plugSubDest fromSub (entry p)

private theorem plugCtxDest_toSub_cast {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (fromSub : (q : bdrySig.OutPort) → WireDest envSig outSig (bdrySig.outMsg q))
    (entry : (p : bdrySig.InPort) → WireDest bdrySig.dual subSig (bdrySig.inMsg p))
    {M : Type} (p : bdrySig.InPort) (hp : bdrySig.inMsg p = M) (msg : M) :
    ActiveToken.ofDest (plugCtxDest fromSub entry (.toSub p hp)) msg =
      ActiveToken.ofDest (plugCtxDest fromSub entry (.toSub p rfl)) (hp.symm ▸ msg) := by
  subst hp
  rfl

private theorem activeToken_ofDest_plugSubDest_toEnv {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (fromSub : (q : bdrySig.OutPort) → WireDest envSig outSig (bdrySig.outMsg q))
    {M : Type} (q : bdrySig.OutPort) (hq : bdrySig.outMsg q = M) (msg : M) :
    ActiveToken.ofDest (plugSubDest (subSig := subSig) fromSub (.toEnv q hq)) msg =
      ActiveToken.ofDest (liftOuterDest (fromSub q)) (hq.symm ▸ msg) := by
  subst hq
  dsimp only [plugSubDest, liftOuterDest]
  cases fromSub q <;> rfl

/-- Plug a modular subsystem `sub` into an ambient context `ctx`, forming a complete `TypedSystem`
over `Out ⊕ Sub`. -/
@[expose] def plugSystem {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig) :
    TypedSystem envSig (Sum.elim outSig subSig) where
  env := ctx.env
  comp
    | .inl o => ctx.outComp o
    | .inr s => sub.comp s
  wiring :=
    { fromEnv := fun p => plugCtxDest ctx.fromSub sub.entry (ctx.fromEnv p)
      fromNode := fun
        | .inl o, p => plugCtxDest ctx.fromSub sub.entry (ctx.fromOuter o p)
        | .inr s, p => plugSubDest ctx.fromSub (sub.wiring.fromSub s p) }

/-- Plug an inner subsystem `sub` into a middle `SubContext`, producing a composite `SubSystem` over
`Out₂ ⊕ Sub`. -/
@[expose] def SubContext.plugSub {Out₂ Sub : Type} {midSig bdrySig : PortSig}
    {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (mid : SubContext midSig outSig₂ bdrySig) (sub : SubSystem bdrySig subSig) :
    SubSystem midSig (Sum.elim outSig₂ subSig) where
  comp
    | .inl o => mid.comp o
    | .inr s => sub.comp s
  entry p := plugCtxDest mid.fromSub sub.entry (mid.entry p)
  wiring :=
    { fromSub := fun
        | .inl o, p => plugCtxDest mid.fromSub sub.entry (mid.fromNode o p)
        | .inr s, p => plugSubDest mid.fromSub (sub.wiring.fromSub s p) }

/-- Lift a middle-context destination into an outer ambient context over `Out₁ ⊕ Out₂` using
`fromSub₁`. -/
@[expose] def composeMidDest {Out₁ Out₂ : Type} {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {M : Type}
    (fromSub₁ : (q : midSig.OutPort) → WireDest envSig outSig₁ (midSig.outMsg q)) :
    CtxDest midSig.dual outSig₂ bdrySig M → CtxDest envSig (Sum.elim outSig₁ outSig₂) bdrySig M
  | .toEnv q hq =>
    match fromSub₁ q with
    | .toEnv r hr => .toEnv r (hr.trans hq)
    | .toNode o₁ r hr => .toOuter (.inl o₁) r (hr.trans hq)
  | .toOuter o₂ r hr => .toOuter (.inr o₂) r hr
  | .toSub r hr => .toSub r hr

/-- Route an outer-context destination through a middle context's entry map `entry₂` and return map
`fromSub₁` into `Out₁ ⊕ Out₂`. -/
@[expose] def composeCtxDest {Out₁ Out₂ : Type} {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {M : Type}
    (fromSub₁ : (q : midSig.OutPort) → WireDest envSig outSig₁ (midSig.outMsg q))
    (entry₂ : (p : midSig.InPort) → CtxDest midSig.dual outSig₂ bdrySig (midSig.inMsg p)) :
    CtxDest envSig outSig₁ midSig M → CtxDest envSig (Sum.elim outSig₁ outSig₂) bdrySig M
  | .toEnv p h => .toEnv p h
  | .toOuter o₁ p h => .toOuter (.inl o₁) p h
  | .toSub p h => h ▸ composeMidDest fromSub₁ (entry₂ p)

/-- Compose an outer `AmbientContext` with a middle `SubContext` into a single `AmbientContext`
over `Out₁ ⊕ Out₂` facing the inner hole `bdrySig`. -/
@[expose] def AmbientContext.compose {Out₁ Out₂ : Type} {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig)
    (mid : SubContext midSig outSig₂ bdrySig) :
    AmbientContext envSig (Sum.elim outSig₁ outSig₂) bdrySig where
  env := ctx₁.env
  outComp
    | .inl o₁ => ctx₁.outComp o₁
    | .inr o₂ => mid.comp o₂
  fromEnv p := composeCtxDest ctx₁.fromSub mid.entry (ctx₁.fromEnv p)
  fromOuter
    | .inl o₁, p => composeCtxDest ctx₁.fromSub mid.entry (ctx₁.fromOuter o₁ p)
    | .inr o₂, p => composeMidDest ctx₁.fromSub (mid.fromNode o₂ p)
  fromSub q := plugSubDest ctx₁.fromSub (mid.fromSub q)

private theorem subWiring_matches_of {Node Sub : Type} {envSig extSig : PortSig}
    {nodeSig : Node → PortSig} (embed : Sub ↪ Node)
    (Wsub : SubWiring extSig (fun i => nodeSig (embed i))) (W : Wiring envSig nodeSig)
    (hEnv : ∀ i p q h, Wsub.fromSub i p = .toEnv q h → (W.fromNode (embed i) p).IsOutside embed)
    (hNode : ∀ i p dst q h, Wsub.fromSub i p = .toNode dst q h →
      W.fromNode (embed i) p = .toNode (embed dst) q h) :
    Wsub.Matches embed W := by
  intro i p
  cases h : Wsub.fromSub i p with
  | toEnv q hq => exact hEnv i p q hq h
  | toNode dst q hq => exact hNode i p dst q hq h

/-- Every `plugSystem ctx sub` automatically satisfies `ReactiveTime`'s `SubWiring.Matches` along
`Function.Embedding.inr`, unlocking `runSubBurst`, `eval_runSubBurst_congr_sub`, and
`support_runSubBurst_of_subExitsWithin`. -/
theorem plugSystem_subWiringMatches {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig) :
    sub.wiring.Matches Function.Embedding.inr (plugSystem ctx sub).wiring := by
  have hfn : ∀ (i : Sub) (p : (subSig i).OutPort),
      (plugSystem ctx sub).wiring.fromNode (Function.Embedding.inr i) p =
        plugSubDest ctx.fromSub (sub.wiring.fromSub i p) := fun i p => by
    have aux : ∀ (x : Out ⊕ Sub), x = .inr i →
        ∀ (q : (Sum.elim outSig subSig x).OutPort), q ≍ p →
          (plugSystem ctx sub).wiring.fromNode x q ≍
            plugSubDest ctx.fromSub (sub.wiring.fromSub i p) := by
      rintro _ rfl q hq
      obtain rfl : q = p := eq_of_heq hq
      rfl
    exact eq_of_heq (aux _ (Function.Embedding.inr_apply i) p HEq.rfl)
  refine subWiring_matches_of Function.Embedding.inr sub.wiring (plugSystem ctx sub).wiring
    (fun i p q hq h => ?_) (fun i p dst r hr h => ?_)
  · let p' : (subSig i).OutPort := p
    let h' : sub.wiring.fromSub i p' = .toEnv q hq := h
    have hEq : (plugSystem ctx sub).wiring.fromNode (Function.Embedding.inr i) p =
        plugSubDest ctx.fromSub (.toEnv q hq) :=
      (hfn i p').trans (congrArg (plugSubDest ctx.fromSub) h')
    have hout : ∀ d : WireDest envSig (Sum.elim outSig subSig) ((subSig i).outMsg p'),
        d = plugSubDest ctx.fromSub (.toEnv q hq) → d.IsOutside Function.Embedding.inr := by
      rintro _ rfl
      dsimp only [plugSubDest]
      cases ctx.fromSub q with
      | toEnv _ _ => trivial
      | toNode _ _ _ =>
        exact fun j hj => Sum.inr_ne_inl ((Function.Embedding.inr_apply j).symm.trans hj)
    exact hout _ hEq
  · let p' : (subSig i).OutPort := p
    let h' : sub.wiring.fromSub i p' = .toNode dst r hr := h
    exact (hfn i p').trans (congrArg (plugSubDest ctx.fromSub) h')

private theorem sumAssoc_sig_eq {Out₁ Out₂ Sub : Type}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig} :
    (fun x => Sum.elim (Sum.elim outSig₁ outSig₂) subSig
        ((Equiv.sumAssoc Out₁ Out₂ Sub).symm x)) =
      Sum.elim outSig₁ (Sum.elim outSig₂ subSig) := by
  funext x
  rcases x with o₁ | (o₂ | s) <;> rfl

private theorem reindex_plugSubDest_compose {Out₁ Out₂ Sub : Type}
    {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig) (mid : SubContext midSig outSig₂ bdrySig)
    {M : Type} (d : WireDest bdrySig.dual subSig M) :
    HEq (reindexDest (Equiv.sumAssoc Out₁ Out₂ Sub)
          (plugSubDest (ctx₁.compose mid).fromSub d))
      (plugSubDest ctx₁.fromSub (plugSubDest mid.fromSub d)) := by
  cases d with
  | toNode s r hr =>
    exact reindexDest_toNode_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq rfl HEq.rfl
  | toEnv q hq =>
    dsimp only [AmbientContext.compose, plugSubDest]
    cases mid.fromSub q with
    | toNode o₂ r hr =>
      exact reindexDest_toNode_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq rfl HEq.rfl
    | toEnv u hu =>
      dsimp only [plugSubDest]
      cases ctx₁.fromSub u with
      | toEnv v hv =>
        dsimp only
        exact reindexDest_toEnv_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq
      | toNode o₁ v hv =>
        dsimp only
        exact reindexDest_toNode_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq rfl HEq.rfl

private theorem reindex_plugCtxDest_mid {Out₁ Out₂ Sub : Type}
    {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig) (mid : SubContext midSig outSig₂ bdrySig)
    (sub : SubSystem bdrySig subSig) {M : Type}
    (d : CtxDest midSig.dual outSig₂ bdrySig M) :
    HEq (reindexDest (Equiv.sumAssoc Out₁ Out₂ Sub)
          (plugCtxDest (ctx₁.compose mid).fromSub sub.entry (composeMidDest ctx₁.fromSub d)))
      (plugSubDest ctx₁.fromSub (plugCtxDest mid.fromSub sub.entry d)) := by
  match d with
  | .toEnv q _ =>
    dsimp only [composeMidDest, plugCtxDest, plugSubDest]
    cases ctx₁.fromSub q with
    | toEnv r hr =>
      dsimp only [plugCtxDest]
      exact reindexDest_toEnv_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq
    | toNode o₁ r hr =>
      dsimp only [plugCtxDest]
      exact reindexDest_toNode_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq rfl HEq.rfl
  | .toOuter _ _ _ =>
    exact reindexDest_toNode_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq rfl HEq.rfl
  | .toSub p hp =>
    change bdrySig.inMsg p = M at hp
    cases hp
    exact reindex_plugSubDest_compose ctx₁ mid (sub.entry p)

private theorem reindex_plugCtxDest_outer {Out₁ Out₂ Sub : Type}
    {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig) (mid : SubContext midSig outSig₂ bdrySig)
    (sub : SubSystem bdrySig subSig) {M : Type}
    (d : CtxDest envSig outSig₁ midSig M) :
    HEq (reindexDest (Equiv.sumAssoc Out₁ Out₂ Sub)
          (plugCtxDest (ctx₁.compose mid).fromSub sub.entry
            (composeCtxDest ctx₁.fromSub mid.entry d)))
      (plugCtxDest ctx₁.fromSub (mid.plugSub sub).entry d) := by
  match d with
  | .toEnv _ _ => exact reindexDest_toEnv_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq
  | .toOuter _ _ _ =>
    exact reindexDest_toNode_heq (Equiv.sumAssoc Out₁ Out₂ Sub) sumAssoc_sig_eq rfl HEq.rfl
  | .toSub p h =>
    change midSig.inMsg p = M at h
    cases h
    exact reindex_plugCtxDest_mid ctx₁ mid sub (mid.entry p)

/-- Exact `ProbComp` associativity of nested context plugging after reindexing along
`Equiv.sumAssoc`. -/
theorem run_reindexSystem_plugSystem_compose
    {Out₁ Out₂ Sub : Type} [DecidableEq Out₁] [DecidableEq Out₂] [DecidableEq Sub]
    [FinEnum Out₁] [FinEnum Out₂] [FinEnum Sub]
    {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig) (mid : SubContext midSig outSig₂ bdrySig)
    (sub : SubSystem bdrySig subSig) (aux : List Bool) (fuel : ℕ) :
    run (reindexSystem (Equiv.sumAssoc Out₁ Out₂ Sub) (plugSystem (ctx₁.compose mid) sub))
        aux fuel =
      run (plugSystem ctx₁ (mid.plugSub sub)) aux fuel := by
  refine run_congr_sig sumAssoc_sig_eq _ _ rfl (fun i => ?_) (fun q => ?_)
    (fun i p₁ p₂ hp => ?_) aux fuel
  · rcases i with o₁ | (o₂ | s) <;> exact HEq.rfl
  · exact reindex_plugCtxDest_outer ctx₁ mid sub (ctx₁.fromEnv q)
  · rcases i with o₁ | (o₂ | s)
    · cases eq_of_heq hp
      exact reindex_plugCtxDest_outer ctx₁ mid sub (ctx₁.fromOuter o₁ p₁)
    · cases eq_of_heq hp
      exact reindex_plugCtxDest_mid ctx₁ mid sub (mid.fromNode o₂ p₁)
    · cases eq_of_heq hp
      exact reindex_plugSubDest_compose ctx₁ mid (sub.wiring.fromSub s p₁)

/-- Exact `Option Bool` distributional associativity for nested subsystem plugging. -/
theorem eval_run_plugSystem_compose
    {Out₁ Out₂ Sub : Type} [DecidableEq Out₁] [DecidableEq Out₂] [DecidableEq Sub]
    [FinEnum Out₁] [FinEnum Out₂] [FinEnum Sub]
    {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig) (mid : SubContext midSig outSig₂ bdrySig)
    (sub : SubSystem bdrySig subSig) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem (ctx₁.compose mid) sub) aux fuel).eval =
      (run (plugSystem ctx₁ (mid.plugSub sub)) aux fuel).eval := by
  rw [← eval_run_reindexSystem (Equiv.sumAssoc Out₁ Out₂ Sub),
    run_reindexSystem_plugSystem_compose]

/-- Exact Boolean distributional associativity for nested subsystem plugging. -/
theorem eval_exec_plugSystem_compose
    {Out₁ Out₂ Sub : Type} [DecidableEq Out₁] [DecidableEq Out₂] [DecidableEq Sub]
    [FinEnum Out₁] [FinEnum Out₂] [FinEnum Sub]
    {envSig midSig bdrySig : PortSig}
    {outSig₁ : Out₁ → PortSig} {outSig₂ : Out₂ → PortSig} {subSig : Sub → PortSig}
    (ctx₁ : AmbientContext envSig outSig₁ midSig) (mid : SubContext midSig outSig₂ bdrySig)
    (sub : SubSystem bdrySig subSig) (aux : List Bool) (fuel : ℕ) :
    (exec (plugSystem (ctx₁.compose mid) sub) aux fuel).eval =
      (exec (plugSystem ctx₁ (mid.plugSub sub)) aux fuel).eval := by
  rw [eval_exec, eval_exec, eval_run_plugSystem_compose]

end ModularPlugging

/-! ### Private `FinEnum` sum-initialization splitting helpers -/

section SumInitHelpers

private theorem piFin_dep_apply :
    ∀ {k : ℕ} {α : Fin k → Type*} (p : (i : Fin k) → PMF (α i)) (v : (i : Fin k) → α i),
      PMF.piFin p v = ∏ i, p i (v i)
  | 0, _, _, v => by
    rw [PMF.piFin, Fin.prod_univ_zero, PMF.pure_apply, ite_eq_left (funext fun i => i.elim0)]
  | k + 1, _, p, v => by
    rw [PMF.piFin, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (v 0)]
    · have hcons : v = Fin.cons (v 0) (fun j : Fin k => v j.succ) :=
        funext (Fin.cases rfl fun _ => rfl)
      rw [PMF.map_apply, tsum_eq_single (fun j : Fin k => v j.succ),
        piFin_dep_apply (fun j : Fin k => p j.succ), ite_eq_left hcons]
      exact fun w hw => ite_eq_right fun h => hw (funext fun j => (congrFun h j.succ).symm)
    · intro a ha
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun w => ite_eq_right fun h => ha (congrFun h 0).symm,
        mul_zero]

private theorem piTypedEval_apply {Node : Type} [FinEnum Node] [Fintype Node] {β : Node → Type}
    (f : (i : Node) → ProbComp (β i)) (v : (i : Node) → β i) :
    piTypedEval f v = ∏ i : Node, (f i).eval (v i) := by
  let e : Node ≃ Fin (FinEnum.card Node) := FinEnum.equiv
  let g : ((k : Fin (FinEnum.card Node)) → β (e.symm k)) → (i : Node) → β i := fun vec i =>
    cast (congrArg β (e.symm_apply_apply i)) (vec (e i))
  have hgv : g (fun k => v (e.symm k)) = v := funext fun i => by
    have hv : ∀ j, j = i → v j ≍ v i := by
      rintro _ rfl
      rfl
    exact eq_of_heq ((cast_heq _ _).trans (hv (e.symm (e i)) (e.symm_apply_apply i)))
  have hinj : Function.Injective g := fun u₁ u₂ h => funext fun k => by
    have hEq : HEq (u₁ (e (e.symm k))) (u₂ (e (e.symm k))) :=
      (cast_heq _ _).symm.trans ((heq_of_eq (congrFun h (e.symm k))).trans (cast_heq _ _))
    rw [e.apply_symm_apply] at hEq
    exact eq_of_heq hEq
  rw [piTypedEval, PMF.map_apply, tsum_eq_single (fun k => v (e.symm k))]
  · rw [ite_eq_left hgv.symm, ProbComp.eval_pi_eq_piFin, piFin_dep_apply]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  · exact fun w hw => ite_eq_right fun h => hw (hinj (h.symm.trans hgv.symm))

private theorem eval_piTypedEval_sum {Out Sub : Type} [FinEnum Out] [FinEnum Sub]
    {β : Out ⊕ Sub → Type} (f : (x : Out ⊕ Sub) → ProbComp (β x)) :
    piTypedEval f =
      (piTypedEval fun o : Out => f (.inl o)).bind fun nOut =>
        (piTypedEval fun s : Sub => f (.inr s)).map fun nSub =>
          fun
            | .inl o => nOut o
            | .inr s => nSub s := by
  ext v
  rw [piTypedEval_apply, Fintype.prod_sum_type, PMF.bind_apply,
    tsum_eq_single (fun o => v (.inl o))]
  · rw [PMF.map_apply, tsum_eq_single (fun s => v (.inr s)), piTypedEval_apply, piTypedEval_apply,
      ite_eq_left (funext fun x => by cases x <;> rfl)]
    exact fun nSub hne => ite_eq_right fun h => hne (funext fun s => (congrFun h (.inr s)).symm)
  · intro nOut hne
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun nSub =>
      ite_eq_right fun h => hne (funext fun o => (congrFun h (.inl o)).symm), mul_zero]

private theorem eval_initSystem_plugSystem {Out Sub : Type} [FinEnum Out] [FinEnum Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig) :
    (initSystem (plugSystem ctx sub)).eval =
      ctx.env.init.eval.bind fun e₀ =>
        (piTypedEval fun o : Out => (ctx.outComp o).init).bind fun nOut =>
          sub.initState.eval.map fun sc =>
            ⟨e₀, fun
              | .inl o => nOut o
              | .inr s => sc.node s⟩ := by
  rw [eval_initSystem]
  refine congrArg ctx.env.init.eval.bind (funext fun e₀ => ?_)
  have hsum := congrArg (PMF.map (SystemState.mk (S := plugSystem ctx sub) e₀))
    (eval_piTypedEval_sum (fun x : Out ⊕ Sub => ((plugSystem ctx sub).comp x).init))
  rw [piTypedEval, PMF.map_comp, PMF.map_bind] at hsum
  refine hsum.trans (congrArg _ (funext fun _ => ?_))
  simp only [SubSystem.initState, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, piTypedEval, PMF.map_comp, Function.comp_def]
  rfl

end SumInitHelpers

/-! ### Section 3: Context absorption (`absorbEnv`) and modular contextual-transfer composition -/

section ContextAbsorption

/-- Private state of an absorbed ambient context: the outer environment state, all outer node
states, and the set of halted outer components. -/
structure AbsorbState {Out : Type} {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) : Type where
  /-- Private state of `ctx.env`. -/
  env : ctx.env.State
  /-- Private states of all outer components `ctx.outComp o`. -/
  outNode : (o : Out) → (ctx.outComp o).State
  /-- Halted subset of outer components. -/
  outHalted : Finset Out

/-- Initialize the absorbed state of `ctx` (`ctx.env` and all `ctx.outComp o`, no halted nodes). -/
@[expose] def AmbientContext.initAbsorbState {Out : Type} [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) : ProbComp (AbsorbState ctx) :=
  let e : Out ≃ Fin (FinEnum.card Out) := FinEnum.equiv
  do
    let e₀ ← ctx.env.init
    let vec ← OracleComp.pi fun k : Fin (FinEnum.card Out) => (ctx.outComp (e.symm k)).init
    return ⟨e₀, fun o =>
      cast (congrArg (fun j => (ctx.outComp j).State) (e.symm_apply_apply o)) (vec (e o)), ∅⟩

/-- Map a boundary `EnvDelivery bdrySig.dual` into the outer activation token inside `ctx`. -/
@[expose] def AmbientContext.deliveryToken {Out : Type}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) :
    EnvDelivery bdrySig.dual → ActiveToken envSig outSig
  | .start aux => .env (.start aux)
  | .deliver ⟨q, msg⟩ => ActiveToken.ofDest (ctx.fromSub q) msg
  | .resume => .env .resume

/-- Execute up to `k` outer steps of `ctx` until `ctx.env` decides (`some (.decide b)`) or an outer
step emits into the subsystem boundary (`some (.emit q msg)`), returning `none` if `k` runs out. -/
@[expose] def AmbientContext.runOuterBurst {Out : Type} [DecidableEq Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) :
    ℕ → ActiveToken envSig outSig → AbsorbState ctx →
      ProbComp (Option (EnvOutcome bdrySig.dual) × AbsorbState ctx)
  | 0, _, ast => pure (none, ast)
  | k + 1, .env d, ast => do
    let x ← ctx.env.handle d ast.env
    let ast' : AbsorbState ctx := { ast with env := x.2 }
    match x.1 with
    | .decide b => pure (some (.decide b), ast')
    | .emit p msg =>
      match ctx.fromEnv p with
      | .toEnv q hq => ctx.runOuterBurst k (.env (.deliver ⟨q, hq.symm ▸ msg⟩)) ast'
      | .toOuter o q hq => ctx.runOuterBurst k (.node o ⟨q, hq.symm ▸ msg⟩) ast'
      | .toSub q hq => pure (some (.emit q (hq.symm ▸ msg : bdrySig.inMsg q)), ast')
  | k + 1, .node o inp, ast =>
    if o ∈ ast.outHalted then
      ctx.runOuterBurst k (.env .resume) ast
    else do
      let x ← (ctx.outComp o).handle inp (ast.outNode o)
      let ast' : AbsorbState ctx := { ast with outNode := Function.update ast.outNode o x.2 }
      match x.1 with
      | .yield => ctx.runOuterBurst k (.env .resume) ast'
      | .halt =>
        ctx.runOuterBurst k (.env .resume) { ast' with outHalted := insert o ast'.outHalted }
      | .emit p msg =>
        match ctx.fromOuter o p with
        | .toEnv q hq => ctx.runOuterBurst k (.env (.deliver ⟨q, hq.symm ▸ msg⟩)) ast'
        | .toOuter o' q hq => ctx.runOuterBurst k (.node o' ⟨q, hq.symm ▸ msg⟩) ast'
        | .toSub q hq => pure (some (.emit q (hq.symm ▸ msg : bdrySig.inMsg q)), ast')

/-- Absorb an ambient context `ctx` into a standalone `EnvComponent bdrySig.dual` executing at most
`k_out` outer steps per activation. -/
@[expose] def AmbientContext.absorbEnv {Out : Type} [DecidableEq Out] [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (k_out : ℕ) :
    EnvComponent bdrySig.dual where
  State := AbsorbState ctx
  init := ctx.initAbsorbState
  handle d ast := do
    let res ← ctx.runOuterBurst k_out (ctx.deliveryToken d) ast
    return (res.1.getD (.decide false), res.2)

/-- Outer burst-exit certificate for `ctx` (independent of any subsystem): every boundary delivery
from an `InvOut` state exits `ctx.runOuterBurst k_out` with `some out`, preserving `InvOut` on
`some (.emit _ _)` (post-decision states are unconstrained because `step` is permanently a no-op
once `ctx.env` decides). Like `EnvComponent.EmitBounded`, this quantifies over all `EnvDelivery`
values (including duplicate `.start`), so contexts that loop on a repeated `.start` are excluded. -/
@[expose] def AmbientContext.OuterExitsWithin {Out : Type} [DecidableEq Out] [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    (InvOut : AbsorbState ctx → Prop) (k_out : ℕ) : Prop :=
  (∀ ast ∈ ctx.initAbsorbState.eval.support, InvOut ast) ∧
    ∀ (d : EnvDelivery bdrySig.dual) (ast : AbsorbState ctx), InvOut ast →
      ∀ r ∈ (ctx.runOuterBurst k_out (ctx.deliveryToken d) ast).eval.support,
        match r.1 with
        | none => False
        | some (.decide _) => True
        | some (.emit _ _) => InvOut r.2

/-- Standalone concrete Boolean game for a subsystem `sub` driven by an arbitrary boundary
environment `Z : EnvComponent bdrySig.dual` and auxiliary input `aux`. -/
@[expose] noncomputable def subSystemGame {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig)
    (envAux : EnvComponent bdrySig.dual × List Bool) (fuel : ℕ) : Game :=
  typedPushGame (sub.close envAux.1) envAux.2 fuel

private theorem isQueryBounded_runOuterBurst {Out : Type} [DecidableEq Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) {t : ℕ}
    (hEnv : ctx.env.IsBounded t) (hOut : ∀ o, (ctx.outComp o).IsBounded t)
    (k : ℕ) (tok : ActiveToken envSig outSig) (ast : AbsorbState ctx) :
    (ctx.runOuterBurst k tok ast).IsQueryBounded (k * t) := by
  induction k generalizing tok ast with
  | zero => exact .pure _ (0 * t)
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * t) t]
    cases tok with
    | env d =>
      refine (hEnv.2 d ast.env).bind fun ⟨out, e'⟩ => ?_
      cases out with
      | decide _ => exact .pure _ (k * t)
      | emit p msg =>
        dsimp only
        cases ctx.fromEnv p with
        | toEnv _ _ | toOuter _ _ _ => exact ih _ _
        | toSub _ _ => exact .pure _ (k * t)
    | node o inp =>
      dsimp only [AmbientContext.runOuterBurst]
      split_ifs
      · exact (ih _ _).mono (Nat.le_add_left _ t)
      · refine ((hOut o).2 inp (ast.outNode o)).bind fun ⟨out, s'⟩ => ?_
        cases out with
        | yield | halt => exact ih _ _
        | emit p msg =>
          dsimp only
          cases ctx.fromOuter o p with
          | toEnv _ _ | toOuter _ _ _ => exact ih _ _
          | toSub _ _ => exact .pure _ (k * t)

/-- Sampling-call budget preservation for `AmbientContext.absorbEnv`. -/
theorem isBounded_absorbEnv {Out : Type} [DecidableEq Out] [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (k_out : ℕ) {t : ℕ}
    (hEnv : ctx.env.IsBounded t) (hOut : ∀ o, (ctx.outComp o).IsBounded t) :
    (ctx.absorbEnv k_out).IsBounded (max (t + FinEnum.card Out * t) (k_out * t)) := by
  refine ⟨?_, fun d ast => ?_⟩
  · exact (hEnv.1.bind fun _ =>
      (OracleComp.isCostBounded_pi fun k =>
        (hOut ((FinEnum.equiv (α := Out)).symm k)).1).bind_pure).mono (le_max_left _ _)
  · exact ((isQueryBounded_runOuterBurst ctx hEnv hOut k_out (ctx.deliveryToken d)
      ast).bind_pure).mono (le_max_right _ _)

private def liftOuterToken {Out Sub : Type} {envSig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig} :
    ActiveToken envSig outSig → ActiveToken envSig (Sum.elim outSig subSig)
  | .env d => .env d
  | .node o inp => .node (.inl o) inp

private def AbsorbMatchOuter {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (ast : AbsorbState ctx) (sc : SubCompState sub.comp)
    (y₂ : SysCfg (plugSystem ctx sub)) : Prop :=
  y₂.2.env = ast.env ∧
    (∀ o, y₂.2.node (.inl o) = ast.outNode o) ∧
    (∀ o, Sum.inl o ∈ y₂.1.halted ↔ o ∈ ast.outHalted) ∧
    (∀ s, y₂.2.node (.inr s) = sc.node s) ∧
    (∀ s, Sum.inr s ∈ y₂.1.halted ↔ s ∈ sc.halted)

private def AbsorbPost {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (sc : SubCompState sub.comp) :
    (EnvOutcome bdrySig.dual × AbsorbState ctx) × SysCfg (plugSystem ctx sub) → Prop
  | ((out, ast), y₂) =>
    AbsorbMatchOuter ctx sub ast sc y₂ ∧
      match out with
      | .decide b => y₂.1.output = some b
      | .emit p msg =>
        y₂.1.output = none ∧
        y₂.1.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub.entry (.toSub p rfl)) msg

private structure AbsorbBranchWitness {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (sc : SubCompState sub.comp) (k : ℕ) (x₂ : SysCfg (plugSystem ctx sub))
    (f : ProbComp (Option (EnvOutcome bdrySig.dual) × AbsorbState ctx))
    (μ : PMF ((EnvOutcome bdrySig.dual × AbsorbState ctx) × SysCfg (plugSystem ctx sub))) :
    Prop where
  support_post : ∀ y ∈ μ.support, AbsorbPost ctx sub sc y
  map_fst : μ.map Prod.fst = f.eval.map fun r => (r.1.getD (.decide false), r.2)
  runs_snd : RunsAtMost (plugSystem ctx sub) k x₂ (μ.map Prod.snd)

private def liftAbsorbToken {Out Sub : Type} {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) :
    ActiveToken bdrySig.dual subSig → ActiveToken envSig (Sum.elim outSig subSig)
  | .env d => liftOuterToken (ctx.deliveryToken d)
  | .node s inp => .node (.inr s) inp

private def AbsorbCfgRel {Out Sub : Type} [DecidableEq Out] [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (InvOut : AbsorbState ctx → Prop) (k_out : ℕ)
    (x₁ : SysCfg (sub.close (ctx.absorbEnv k_out)))
    (x₂ : SysCfg (plugSystem ctx sub)) : Prop :=
  x₁.1.output = x₂.1.output ∧
    AbsorbMatchOuter ctx sub x₁.2.env ⟨x₁.2.node, x₁.1.halted⟩ x₂ ∧
    (x₁.1.output = none → InvOut x₁.2.env ∧ x₂.1.token = liftAbsorbToken ctx x₁.1.token)

private theorem outerExits_pos {Out : Type} [DecidableEq Out] [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {ctx : AmbientContext envSig outSig bdrySig} {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) : 1 ≤ k_out := by
  obtain ⟨ast, hast⟩ := ctx.initAbsorbState.eval.support_nonempty
  cases k_out with
  | zero => exact (hOuter.2 .resume ast (hOuter.1 ast hast) (none, ast)
      (by simp [AmbientContext.runOuterBurst])).elim
  | succ _ => exact Nat.succ_pos _

private theorem liftOuterToken_ofDest {Out Sub : Type} {envSig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig} {M : Type}
    (d : WireDest envSig outSig M) (msg : M) :
    liftOuterToken (subSig := subSig) (ActiveToken.ofDest d msg) =
      ActiveToken.ofDest (liftOuterDest d) msg := by
  cases d <;> rfl

private theorem absorb_bind_step {Out Sub α : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (sc : SubCompState sub.comp) (k : ℕ)
    (p : ProbComp α) (stepMap : α → SysCfg (plugSystem ctx sub))
    (x₂ : SysCfg (plugSystem ctx sub))
    (hstep : step (plugSystem ctx sub) x₂.1 x₂.2 = p >>= fun a => pure (stepMap a))
    (f : α → ProbComp (Option (EnvOutcome bdrySig.dual) × AbsorbState ctx))
    (hex : ∀ r ∈ (p >>= f).eval.support, r.1.isSome)
    (hBranch : ∀ a ∈ p.eval.support,
      (∀ r ∈ (f a).eval.support, r.1.isSome) →
      ∃ μ, AbsorbBranchWitness ctx sub sc k (stepMap a) (f a) μ) :
    ∃ μ : PMF ((EnvOutcome bdrySig.dual × AbsorbState ctx) × SysCfg (plugSystem ctx sub)),
      (∀ y ∈ μ.support, AbsorbPost ctx sub sc y) ∧
      μ.map Prod.fst =
        (p >>= f).eval.map (fun r => (r.1.getD (.decide false), r.2)) ∧
      RunsWithin (plugSystem ctx sub) (k + 1) x₂ (μ.map Prod.snd) := by
  obtain ⟨K, hK⟩ := choose_on_support p.eval
    (fun a => AbsorbBranchWitness ctx sub sc k (stepMap a) (f a))
    (fun _ => PMF.pure ((.decide false, ⟨x₂.2.env, fun o => x₂.2.node (.inl o), ∅⟩), x₂))
    fun a ha => hBranch a ha fun r hr => hex r (by
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨a, ha, hr⟩)
  refine ⟨p.eval.bind K, fun y hy => ?_, ?_, ?_⟩
  · supp_cases hy with ⟨a, ha, hKa⟩
    exact (hK a ha).support_post y hKa
  · rw [ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
    exact PMF.bind_congr_on_support p.eval _ _ fun a ha => (hK a ha).map_fst
  · let μh := p.eval.map fun a => (a, stepMap a)
    have hμhS : μh.map Prod.snd = (step (plugSystem ctx sub) x₂.1 x₂.2).eval := by
      rw [hstep, ProbComp.eval_bind, PMF.map_comp]
      rfl
    have hbind : (p.eval.bind K).map Prod.snd = μh.bind fun q => (K q.1).map Prod.snd := by
      simp only [μh, PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [hbind, show k + 1 = 1 + k by omega]
    refine runsWithin_bind_snd (hμhS ▸ RunsWithin.one le_rfl x₂) fun q hq => ?_
    supp_cases hq [μh] with ⟨a, ha, rfl⟩
    exact (hK a ha).runs_snd

private theorem absorb_ctxDest_branch {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (sc : SubCompState sub.comp) (k : ℕ)
    {M : Type} (dest : CtxDest envSig outSig bdrySig M) (msg : M)
    (ast' : AbsorbState ctx) (x₂' : SysCfg (plugSystem ctx sub))
    (ho₂ : x₂'.1.output = none)
    (htok : x₂'.1.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub.entry dest) msg)
    (hMatch : AbsorbMatchOuter ctx sub ast' sc x₂')
    (ih : ∀ tok ast x₂, x₂.1.output = none → x₂.1.token = liftOuterToken tok →
      AbsorbMatchOuter ctx sub ast sc x₂ →
      (∀ r ∈ (ctx.runOuterBurst k tok ast).eval.support, r.1.isSome) →
      ∃ μ : PMF ((EnvOutcome bdrySig.dual × AbsorbState ctx) × SysCfg (plugSystem ctx sub)),
        (∀ y ∈ μ.support, AbsorbPost ctx sub sc y) ∧
        μ.map Prod.fst =
          (ctx.runOuterBurst k tok ast).eval.map (fun r => (r.1.getD (.decide false), r.2)) ∧
        RunsWithin (plugSystem ctx sub) k x₂ (μ.map Prod.snd))
    (hex : ∀ r ∈ ((match dest with
      | .toEnv q hq => ctx.runOuterBurst k (.env (.deliver ⟨q, hq.symm ▸ msg⟩)) ast'
      | .toOuter o q hq => ctx.runOuterBurst k (.node o ⟨q, hq.symm ▸ msg⟩) ast'
      | .toSub q hq => pure (some (.emit q (hq.symm ▸ msg : bdrySig.inMsg q)), ast') :
        ProbComp (Option (EnvOutcome bdrySig.dual) × AbsorbState ctx))).eval.support, r.1.isSome) :
    ∃ μ, AbsorbBranchWitness ctx sub sc k x₂'
      (match dest with
        | .toEnv q hq => ctx.runOuterBurst k (.env (.deliver ⟨q, hq.symm ▸ msg⟩)) ast'
        | .toOuter o q hq => ctx.runOuterBurst k (.node o ⟨q, hq.symm ▸ msg⟩) ast'
        | .toSub q hq => pure (some (.emit q (hq.symm ▸ msg : bdrySig.inMsg q)), ast')) μ := by
  cases dest with
  | toSub q hq =>
    refine ⟨PMF.pure ((.emit q (hq.symm ▸ msg : bdrySig.inMsg q), ast'), x₂'), fun y hy => ?_,
      by simp only [ProbComp.eval_pure, PMF.pure_map, Option.getD_some],
      (PMF.pure_map (f := Prod.snd) _).symm ▸ .pure k x₂'⟩
    supp_cases hy
    exact ⟨hMatch, ho₂, htok.trans (plugCtxDest_toSub_cast ctx.fromSub sub.entry q hq msg)⟩
  | toEnv q hq =>
    obtain ⟨μ, hR, hF, hRun⟩ := ih (.env (.deliver ⟨q, hq.symm ▸ msg⟩)) ast' x₂' ho₂ htok hMatch hex
    exact ⟨μ, hR, hF, hRun.toRunsAtMost⟩
  | toOuter o q hq =>
    obtain ⟨μ, hR, hF, hRun⟩ := ih (.node o ⟨q, hq.symm ▸ msg⟩) ast' x₂' ho₂ htok hMatch hex
    exact ⟨μ, hR, hF, hRun.toRunsAtMost⟩

private theorem update_inj_eq {α γ : Type} [DecidableEq α] [DecidableEq γ]
    {β : γ → Type} {ι : α → γ} (hι : Function.Injective ι)
    (f : (x : γ) → β x) (g : (a : α) → β (ι a)) (hfg : ∀ a, f (ι a) = g a)
    (a : α) (s' : β (ι a)) (a' : α) :
    Function.update f (ι a) s' (ι a') = Function.update g a s' a' := by
  rcases eq_or_ne a' a with rfl | h
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (hι.ne h), Function.update_of_ne h, hfg]

private theorem absorb_outerBurst_couple {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    (sc : SubCompState sub.comp) (k : ℕ) :
    ∀ (tok : ActiveToken envSig outSig) (ast : AbsorbState ctx)
      (x₂ : SysCfg (plugSystem ctx sub)),
      x₂.1.output = none → x₂.1.token = liftOuterToken tok →
      AbsorbMatchOuter ctx sub ast sc x₂ →
      (∀ r ∈ (ctx.runOuterBurst k tok ast).eval.support, r.1.isSome) →
      ∃ μ : PMF ((EnvOutcome bdrySig.dual × AbsorbState ctx) × SysCfg (plugSystem ctx sub)),
        (∀ y ∈ μ.support, AbsorbPost ctx sub sc y) ∧
        μ.map Prod.fst =
          (ctx.runOuterBurst k tok ast).eval.map (fun r => (r.1.getD (.decide false), r.2)) ∧
        RunsWithin (plugSystem ctx sub) k x₂ (μ.map Prod.snd) := by
  induction k with
  | zero =>
    intro _ ast _ _ _ _ hex
    exact absurd (hex (none, ast) (by simp [AmbientContext.runOuterBurst])) (by simp)
  | succ k ih =>
    rintro tok ast x₂ ho₂ ht₂ ⟨he, hno, hho, hns, hhs⟩ hex
    cases tok with
    | env d =>
      refine absorb_bind_step ctx sub sc k (ctx.env.handle d ast.env)
        (fun x => (x₂.1.stepEnv (plugSystem ctx sub).wiring x.1, { x₂.2 with env := x.2 })) x₂
        (he ▸ step_env (plugSystem ctx sub) ho₂ ht₂ x₂.2) _ hex fun ⟨out, e'⟩ _ hex' => ?_
      cases out with
      | decide b => exact ⟨PMF.pure ((.decide b, { ast with env := e' }),
          (x₂.1.stepEnv (plugSystem ctx sub).wiring (.decide b), { x₂.2 with env := e' })),
          fun _ hy => ((PMF.mem_support_pure_iff ..).mp hy) ▸ ⟨⟨rfl, hno, hho, hns, hhs⟩, rfl⟩,
          by simp only [ProbComp.eval_pure, PMF.pure_map, Option.getD_some],
          (PMF.pure_map (f := Prod.snd) _).symm ▸ .pure k _⟩
      | emit p msg =>
        dsimp only at hex' ⊢
        let y := (x₂.1.stepEnv (plugSystem ctx sub).wiring (.emit p msg), { x₂.2 with env := e' })
        have ht : y.1.token = .ofDest (plugCtxDest ctx.fromSub sub.entry (ctx.fromEnv p)) msg := rfl
        generalize ctx.fromEnv p = d' at ht hex' ⊢
        cases d' <;> exact absorb_ctxDest_branch ctx sub sc k _ msg { ast with env := e' } y ho₂ ht
          ⟨rfl, hno, hho, hns, hhs⟩ ih hex'
    | node o inp =>
      by_cases hh : o ∈ ast.outHalted
      · have hSt := step_node_of_mem_halted (plugSystem ctx sub) ho₂ ht₂ ((hho o).mpr hh) x₂.2
        obtain ⟨μ, hR, hF, hRun⟩ := ih (.env .resume) ast
          ({ x₂.1 with token := .env .resume }, x₂.2) ho₂ rfl ⟨he, hno, hho, hns, hhs⟩
          fun r hr => hex r (by simp [AmbientContext.runOuterBurst, hh, hr])
        exact ⟨μ, hR, by simpa only [AmbientContext.runOuterBurst, hh, ↓reduceIte] using hF,
          ⟨Nat.succ_pos k, fun _ => μ.map Prod.snd, by rw [hSt, ProbComp.eval_pure, PMF.pure_bind],
            fun _ hy => ((PMF.mem_support_pure_iff ..).mp (hSt ▸ hy)) ▸ hRun.toRunsAtMost⟩⟩
      · simp only [AmbientContext.runOuterBurst, hh, ↓reduceIte] at hex ⊢
        refine absorb_bind_step ctx sub sc k ((ctx.outComp o).handle inp (ast.outNode o))
          (fun x => (x₂.1.stepNode _ (.inl o) x.1, x₂.2.updateNode (.inl o) x.2)) x₂
          (hno o ▸ step_node_of_not_mem_halted _ ho₂ ht₂ (fun h => hh ((hho o).mp h)) x₂.2)
          _ hex fun ⟨out, s'⟩ _ hex' => ?_
        let ast' : AbsorbState ctx := { ast with outNode := Function.update ast.outNode o s' }
        let stepX u := (x₂.1.stepNode (plugSystem ctx sub).wiring (.inl o) u,
          x₂.2.updateNode (.inl o) s')
        have hno' := update_inj_eq Sum.inl_injective x₂.2.node ast.outNode hno o s'
        have hns' := fun s => (Function.update_of_ne Sum.inr_ne_inl s' x₂.2.node).trans (hns s)
        cases out with
        | yield => exact (ih (.env .resume) ast' (stepX .yield) ho₂ rfl
            ⟨he, hno', hho, hns', hhs⟩ hex').imp fun _ ⟨a, b, c⟩ => ⟨a, b, c.toRunsAtMost⟩
        | halt => exact ((ih (.env .resume) { ast' with outHalted := insert o ast.outHalted }
            (stepX .halt) ho₂ rfl
            ⟨he, hno', fun o' => by simp [stepX, SchedulerState.stepNode, hho o'], hns',
              fun s => by simp [stepX, SchedulerState.stepNode, hhs s]⟩ hex').imp
                    fun _ ⟨a, b, c⟩ => ⟨a, b, c.toRunsAtMost⟩)
        | emit p msg =>
          dsimp only at hex' ⊢
          let y := stepX (.emit p msg)
          have ht : y.1.token =
              .ofDest (plugCtxDest ctx.fromSub sub.entry (ctx.fromOuter o p)) msg := rfl
          generalize ctx.fromOuter o p = d at ht hex' ⊢
          cases d <;> exact absorb_ctxDest_branch ctx sub sc k _ msg ast' y ho₂ ht
            ⟨he, hno', hho, hns', hhs⟩ ih hex'

private theorem absorb_plugSubDest_token {Out Sub : Type}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) {M : Type}
    (d : WireDest bdrySig.dual subSig M) (msg : M) :
    ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg =
      liftAbsorbToken ctx (ActiveToken.ofDest d msg) := by
  cases d with
  | toEnv q hq =>
    exact (activeToken_ofDest_plugSubDest_toEnv ctx.fromSub q hq msg).trans
      (liftOuterToken_ofDest (ctx.fromSub q) (hq.symm ▸ msg : bdrySig.dual.inMsg q)).symm
  | toNode _ _ _ => rfl

private theorem stepBurstSim_absorbEnv_node {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ} (hkPos : 1 ≤ k_out)
    {x₁ : SysCfg (sub.close (ctx.absorbEnv k_out))} {x₂ : SysCfg (plugSystem ctx sub)}
    {s : Sub} {inp : PortInput (subSig s)}
    (ho₁ : x₁.1.output = none) (hout : x₁.1.output = x₂.1.output)
    (hInv : InvOut x₁.2.env)
    (hMatch : AbsorbMatchOuter ctx sub x₁.2.env ⟨x₁.2.node, x₁.1.halted⟩ x₂)
    (ht₁ : x₁.1.token = .node s inp) (htok : x₂.1.token = .node (.inr s) inp) :
    ∃ μ : PMF (SysCfg (sub.close (ctx.absorbEnv k_out)) × SysCfg (plugSystem ctx sub)),
      (∀ y ∈ μ.support, AbsorbCfgRel ctx sub InvOut k_out y.1 y.2) ∧
      μ.map Prod.fst = (step (sub.close (ctx.absorbEnv k_out)) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx sub) k_out x₂ (μ.map Prod.snd) := by
  have ho₂ : x₂.1.output = none := hout.symm.trans ho₁
  obtain ⟨he, hno, hho, hns, hhs⟩ := hMatch
  by_cases hh : s ∈ x₁.1.halted
  · refine ⟨PMF.pure (({ x₁.1 with token := .env .resume }, x₁.2),
        ({ x₂.1 with token := .env .resume }, x₂.2)), fun y hy => ?_, ?_, ?_⟩
    · supp_cases hy
      exact ⟨hout, ⟨he, hno, hho, hns, hhs⟩, fun _ => ⟨hInv, rfl⟩⟩
    · rw [PMF.pure_map, step_node_of_mem_halted _ ho₁ ht₁ hh, ProbComp.eval_pure]
    · rw [PMF.pure_map, ← ProbComp.eval_pure,
        ← step_node_of_mem_halted (plugSystem ctx sub) ho₂ htok ((hhs s).mpr hh)]
      exact RunsWithin.one hkPos x₂
  · let f : PushOutcome (subSig s) × (sub.comp s).State → _ := fun ⟨out, s'⟩ =>
      ((x₁.1.stepNode (sub.close (ctx.absorbEnv k_out)).wiring s out, x₁.2.updateNode s s'),
        (x₂.1.stepNode (plugSystem ctx sub).wiring (.inr s) out, x₂.2.updateNode (.inr s) s'))
    refine ⟨((sub.comp s).handle inp (x₁.2.node s)).eval.map f, fun y hy => ?_,
      by uc_norm [step_node_of_not_mem_halted (sub.close (ctx.absorbEnv k_out)) ho₁ ht₁ hh], ?_⟩
    · supp_cases hy with ⟨⟨out, s'⟩, _, rfl⟩
      dsimp only [f]
      have hno' := fun o => (Function.update_of_ne Sum.inl_ne_inr s' x₂.2.node).trans (hno o)
      have hns' := update_inj_eq Sum.inr_injective x₂.2.node x₁.2.node hns s s'
      cases out with
      | yield => exact ⟨hout, ⟨he, hno', hho, hns', hhs⟩, fun _ => ⟨hInv, rfl⟩⟩
      | halt => exact ⟨hout, ⟨he, hno',
          fun o => by simp [SchedulerState.stepNode, SystemState.updateNode, hho o],
          hns', fun j => by simp [SchedulerState.stepNode, hhs j]⟩, fun _ => ⟨hInv, rfl⟩⟩
      | emit p msg => exact ⟨hout, ⟨he, hno', hho, hns', hhs⟩,
          fun _ => ⟨hInv, absorb_plugSubDest_token ctx (sub.wiring.fromSub s p) msg⟩⟩
    · have hs : (((sub.comp s).handle inp (x₁.2.node s)).eval.map f).map Prod.snd =
          (step (plugSystem ctx sub) x₂.1 x₂.2).eval := by
        uc_norm [step_node_of_not_mem_halted (plugSystem ctx sub) ho₂ htok
          (fun h => hh ((hhs s).mp h)), hns s]
      exact hs ▸ RunsWithin.one hkPos x₂

private theorem stepBurstSim_absorbEnv_env {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out)
    {x₁ : SysCfg (sub.close (ctx.absorbEnv k_out))} {x₂ : SysCfg (plugSystem ctx sub)}
    {d : EnvDelivery bdrySig.dual}
    (ho₁ : x₁.1.output = none) (hout : x₁.1.output = x₂.1.output)
    (hInv : InvOut x₁.2.env)
    (hMatch : AbsorbMatchOuter ctx sub x₁.2.env ⟨x₁.2.node, x₁.1.halted⟩ x₂)
    (ht₁ : x₁.1.token = .env d)
    (htok : x₂.1.token = liftOuterToken (ctx.deliveryToken d)) :
    ∃ μ : PMF (SysCfg (sub.close (ctx.absorbEnv k_out)) × SysCfg (plugSystem ctx sub)),
      (∀ y ∈ μ.support, AbsorbCfgRel ctx sub InvOut k_out y.1 y.2) ∧
      μ.map Prod.fst = (step (sub.close (ctx.absorbEnv k_out)) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx sub) k_out x₂ (μ.map Prod.snd) := by
  obtain ⟨μ, hR, hF, hRun⟩ := absorb_outerBurst_couple ctx sub ⟨x₁.2.node, x₁.1.halted⟩ k_out
    (ctx.deliveryToken d) x₁.2.env x₂ (hout.symm.trans ho₁) htok hMatch
    fun ⟨r1, r2⟩ hr => match r1, hOuter.2 d x₁.2.env hInv (r1, r2) hr with
      | none, h => h.elim | some _, _ => rfl
  let lift₁ : EnvOutcome bdrySig.dual × AbsorbState ctx →
      SysCfg (sub.close (ctx.absorbEnv k_out)) := fun ⟨out, ast'⟩ =>
    (x₁.1.stepEnv (sub.close (ctx.absorbEnv k_out)).wiring out, { x₁.2 with env := ast' })
  refine ⟨μ.map fun p => (lift₁ p.1, p.2), fun y hy => ?_, ?_,
    by simpa only [pmf_norm, Function.comp_def] using hRun⟩
  · supp_cases hy with ⟨⟨⟨out, ast'⟩, y₂⟩, hp, rfl⟩
    obtain ⟨hM', hTokOut⟩ := hR ((out, ast'), y₂) hp
    cases out with
    | decide b => exact ⟨hTokOut.symm, hM', fun h => nomatch h⟩
    | emit p msg =>
      have hm : (EnvOutcome.emit p msg, ast') ∈
          ((ctx.runOuterBurst k_out (ctx.deliveryToken d) x₁.2.env).eval.map
            fun r => (r.1.getD (.decide false), r.2)).support :=
        hF ▸ (PMF.mem_support_map_iff ..).mpr ⟨_, hp, rfl⟩
      supp_cases hm with ⟨⟨r1, r2⟩, hr, hEq⟩
      have hEx := hOuter.2 d x₁.2.env hInv (r1, r2) hr
      cases r1 with
      | none => exact hEx.elim
      | some o =>
        obtain rfl : o = .emit p msg := hEq.1
        exact ⟨ho₁.trans hTokOut.1.symm, hM', fun _ => ⟨hEq.2 ▸ hEx,
          hTokOut.2.trans (absorb_plugSubDest_token ctx (sub.entry p) (msg : bdrySig.inMsg p))⟩⟩
  · rw [step_env (sub.close (ctx.absorbEnv k_out)) ho₁ ht₁]
    have h1 : (μ.map fun p => (lift₁ p.1, p.2)).map Prod.fst = (μ.map Prod.fst).map lift₁ := by
      simp only [pmf_norm, Function.comp_def]
    rw [h1, hF]
    dsimp only [SubSystem.close, AmbientContext.absorbEnv]
    simp only [pmf_norm]
    exact (PMF.map_comp ..).trans (PMF.bind_pure_comp
      (f := fun r : Option (EnvOutcome bdrySig.dual) × AbsorbState ctx =>
        lift₁ (r.1.getD (.decide false), r.2)) _).symm

/-- **Context absorption `StepBurstSim`**: when `ctx` satisfies `OuterExitsWithin ctx InvOut k_out`,
closing `sub` with `ctx.absorbEnv k_out` simulates `plugSystem ctx sub` with burst factor `k_out`
(every absorbed outer burst of `1` step in `sub.close` matches `1..k_out` steps in `plugSystem`,
and every internal `sub` step matches `1`-for-`1`). -/
def stepBurstSimAbsorbEnv {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) :
    StepBurstSim (sub.close (ctx.absorbEnv k_out)) (plugSystem ctx sub) k_out where
  Rel := AbsorbCfgRel ctx sub InvOut k_out
  output_eq h := h.1
  step_match := fun {x₁ _} ⟨hout, hMatch, hNone⟩ ho₁ =>
    let ⟨hInv, htok'⟩ := hNone ho₁
    match ht₁ : x₁.1.token with
    | .node _ _ =>
      stepBurstSim_absorbEnv_node ctx sub (outerExits_pos hOuter) ho₁ hout hInv hMatch ht₁
        (htok'.trans (congrArg (liftAbsorbToken ctx) ht₁))
    | .env _ =>
      stepBurstSim_absorbEnv_env ctx sub hOuter ho₁ hout hInv hMatch ht₁
        (htok'.trans (congrArg (liftAbsorbToken ctx) ht₁))

/-- Coupled initial-state witness matching `initSystem (sub.close (ctx.absorbEnv k_out))` with
`initSystem (plugSystem ctx sub)` under `stepBurstSimAbsorbEnv`. -/
theorem exists_init_coupling_absorbEnv {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] [FinEnum Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (sub.close (ctx.absorbEnv k_out)) ×
        SystemState (plugSystem ctx sub)),
      (∀ st ∈ μ₀.support, (stepBurstSimAbsorbEnv ctx sub hOuter).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (sub.close (ctx.absorbEnv k_out))).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx sub)).eval := by
  let unpack : SystemState (sub.close (ctx.absorbEnv k_out)) → SystemState (plugSystem ctx sub) :=
    fun st => ⟨st.env.env, fun | .inl o => st.env.outNode o | .inr s => st.node s⟩
  refine ⟨(initSystem (sub.close (ctx.absorbEnv k_out))).eval.map fun st => (st, unpack st),
    fun st hst => ?_, (PMF.map_comp ..).trans (PMF.map_id _), ?_⟩
  · supp_cases hst with ⟨st₁, hst₁, rfl⟩
    have hInitAst : st₁.env ∈ ctx.initAbsorbState.eval.support := by
      rw [eval_initSystem] at hst₁
      supp_cases hst₁ with ⟨ast, hast, _, _, rfl⟩
      exact hast
    have hEmpty : st₁.env.outHalted = ∅ := by
      supp_cases hInitAst [AmbientContext.initAbsorbState] with ⟨_, _, _, _, hEq⟩
      exact congrArg AbsorbState.outHalted hEq
    refine ⟨rfl, ⟨rfl, fun _ => rfl,
      fun _ => by simp only [SchedulerState.initial, hEmpty, Finset.notMem_empty],
      fun _ => rfl, fun _ => by simp only [SchedulerState.initial, Finset.notMem_empty]⟩,
      fun _ => ⟨hOuter.1 st₁.env hInitAst, rfl⟩⟩
  · rw [PMF.map_comp, eval_initSystem_plugSystem, eval_initSystem]
    simp only [unpack, SubSystem.close, AmbientContext.absorbEnv, AmbientContext.initAbsorbState,
      SubSystem.initState, piTypedEval, pmf_norm, Function.comp_def]
    rfl

/-- Fuel-scaled output inequalities between `sub.close (ctx.absorbEnv k_out)` and
`plugSystem ctx sub`. -/
theorem eval_run_absorbEnv_le {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] [FinEnum Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool) :
    (∀ n b, (run (sub.close (ctx.absorbEnv k_out)) aux n).eval (some b) ≤
      (run (plugSystem ctx sub) aux (n * k_out)).eval (some b)) ∧
    (∀ m b, (run (plugSystem ctx sub) aux m).eval (some b) ≤
      (run (sub.close (ctx.absorbEnv k_out)) aux m).eval (some b)) :=
  eval_run_burst_le (stepBurstSimAbsorbEnv ctx sub hOuter).toBurstSim aux
    (exists_init_coupling_absorbEnv ctx sub hOuter aux)

/-- **Exact zero-error context absorption (`run`)**: once `sub.close (ctx.absorbEnv k_out)` decides
with zero timeout at fuel `f_abs`, `plugSystem ctx sub` has the exact same `Option Bool`
distribution at every fuel `f_plug ≥ f_abs * k_out`. -/
theorem eval_run_plugSystem_eq_absorbEnv {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] [FinEnum Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out f_abs f_plug : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool)
    (hnone : (run (sub.close (ctx.absorbEnv k_out)) aux f_abs).eval none = 0)
    (hfuel : f_abs * k_out ≤ f_plug) :
    (run (plugSystem ctx sub) aux f_plug).eval =
      (run (sub.close (ctx.absorbEnv k_out)) aux f_abs).eval := by
  have hle := eval_run_absorbEnv_le ctx sub hOuter aux
  refine PMF.ext_of_apply_some fun b => le_antisymm ?_ ?_
  · calc (run (plugSystem ctx sub) aux f_plug).eval (some b)
        ≤ (run (sub.close (ctx.absorbEnv k_out)) aux f_plug).eval (some b) := hle.2 f_plug b
      _ = (run (sub.close (ctx.absorbEnv k_out)) aux f_abs).eval (some b) :=
          congrArg (· (some b)) (eval_run_eq_of_none_eq_zero _ aux hnone
            ((Nat.le_mul_of_pos_right f_abs (outerExits_pos hOuter)).trans hfuel))
  · exact (hle.1 f_abs b).trans (eval_run_some_mono _ aux hfuel b)

/-- **Exact zero-error context absorption (`exec`)**. -/
theorem eval_exec_plugSystem_eq_absorbEnv {Out Sub : Type} [DecidableEq Out] [DecidableEq Sub]
    [FinEnum Out] [FinEnum Sub] {envSig bdrySig : PortSig}
    {outSig : Out → PortSig} {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) (sub : SubSystem bdrySig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out f_abs f_plug : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool)
    (hnone : (run (sub.close (ctx.absorbEnv k_out)) aux f_abs).eval none = 0)
    (hfuel : f_abs * k_out ≤ f_plug) :
    (exec (plugSystem ctx sub) aux f_plug).eval =
      (exec (sub.close (ctx.absorbEnv k_out)) aux f_abs).eval := by
  rw [eval_exec, eval_exec, eval_run_plugSystem_eq_absorbEnv ctx sub hOuter aux hnone hfuel]

/-- **Pointwise advantage bound via context absorption**: for any fuels `f₁, f₂ ≥ n * k_out`, bounds
the distinguishing advantage between `plugSystem ctx sub₁` and `plugSystem ctx sub₂` by the
standalone `subSystemGame` advantage against `ctx.absorbEnv k_out` at fuel `n` plus the `max` of the
two absorbed timeout probabilities. -/
theorem advantage_plugSystem_le_of_absorbEnv {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    (sub₁ : SubSystem bdrySig subSig₁) (sub₂ : SubSystem bdrySig subSig₂)
    {InvOut : AbsorbState ctx → Prop} {k_out f₁ f₂ : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool) (n : ℕ)
    (hf₁ : n * k_out ≤ f₁) (hf₂ : n * k_out ≤ f₂) :
    Game.advantage (typedPushGame (plugSystem ctx sub₁) aux f₁)
        (typedPushGame (plugSystem ctx sub₂) aux f₂) ≤
      Game.advantage (subSystemGame sub₁ (ctx.absorbEnv k_out, aux) n)
        (subSystemGame sub₂ (ctx.absorbEnv k_out, aux) n) +
      max (Game.succProbability
          (typedPushTimeoutGame (sub₁.close (ctx.absorbEnv k_out)) aux n))
        (Game.succProbability
          (typedPushTimeoutGame (sub₂.close (ctx.absorbEnv k_out)) aux n)) := by
  have hbr : ∀ {Sub : Type} [DecidableEq Sub] [FinEnum Sub] {subSig : Sub → PortSig}
      (sub : SubSystem bdrySig subSig) {f : ℕ}, n * k_out ≤ f →
      (Game.succProbability (subSystemGame sub (ctx.absorbEnv k_out, aux) n) : ℝ) ≤
        Game.succProbability (typedPushGame (plugSystem ctx sub) aux f) ∧
      (Game.succProbability (typedPushGame (plugSystem ctx sub) aux f) : ℝ) ≤
        Game.succProbability (subSystemGame sub (ctx.absorbEnv k_out, aux) n) +
        Game.succProbability (typedPushTimeoutGame (sub.close (ctx.absorbEnv k_out)) aux n) := by
    intro Sub _ _ subSig sub f hf
    have hle := eval_run_absorbEnv_le ctx sub hOuter aux
    have hnf : n ≤ f := (Nat.le_mul_of_pos_right n (outerExits_pos hOuter)).trans hf
    simp only [Game.coe_succProbability, subSystemGame, eval_typedPushGame_true,
      eval_typedPushTimeoutGame_true]
    refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        ((hle.1 n true).trans (eval_run_some_mono _ aux hf true)), ?_⟩
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      ((hle.2 f true).trans (eval_run_some_le_add_none _ aux hnf true))
  obtain ⟨hl₁, hu₁⟩ := hbr sub₁ hf₁
  obtain ⟨hl₂, hu₂⟩ := hbr sub₂ hf₂
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_max, Game.coe_advantage, Game.coe_advantage]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact (sub_le_sub hu₁ hl₂).trans
      ((add_sub_right_comm _ _ _).le.trans (add_le_add (le_abs_self _) (le_max_left _ _)))
  · rw [abs_sub_comm, max_comm]
    exact (sub_le_sub hu₂ hl₁).trans
      ((add_sub_right_comm _ _ _).le.trans (add_le_add (le_abs_self _) (le_max_left _ _)))

/-- **Modular contextual-transfer composition (subroutine congruence via context absorption; exact
zero-timeout)**: for a fixed outer-burst-bounded `AmbientContext ctx`, lifts `subSystemGame`
`ε`-indistinguishability over an arbitrary caller-supplied admission predicate `WithinSub` to
`plugSystem ctx sub₁` vs. `plugSystem ctx sub₂` with exact error `ε n (mapRes n r)`, given admission
transfer `hTransfer` on `ctx.absorbEnv k_out` (discharged on `EnvComponent.IsBounded` via
`isBounded_absorbEnv`), fuels `f₁ n, f₂ n ≥ n * k_out`, and zero-timeout hypotheses `hnone₁`,
`hnone₂`. -/
theorem typedPush_plugSystem_indistinguishableWithin_of_sub {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂] {ResourceOut ResourceSub : Type*}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out)
    {WithinOut : ℕ → ResourceOut → List Bool → Prop}
    {WithinSub : ℕ → ResourceSub → EnvComponent bdrySig.dual × List Bool → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (hSub : Game.IndistinguishableWithin (subSystemGame sub₁) (subSystemGame sub₂) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux →
      WithinSub n (mapRes n r) (ctx.absorbEnv k_out, aux))
    (f₁ f₂ : ℕ → ℕ)
    (hf₁ : ∀ n r aux, WithinOut n r aux → n * k_out ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → n * k_out ≤ f₂ n)
    (hnone₁ : ∀ n r aux, WithinOut n r aux →
      (run (sub₁.close (ctx.absorbEnv k_out)) aux n).eval none = 0)
    (hnone₂ : ∀ n r aux, WithinOut n r aux →
      (run (sub₂.close (ctx.absorbEnv k_out)) aux n).eval none = 0) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem ctx sub₁) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx sub₂) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r)) := by
  intro n r aux hw
  dsimp only [typedPushGame]
  rw [eval_exec_plugSystem_eq_absorbEnv ctx sub₁ hOuter aux (hnone₁ n r aux hw) (hf₁ n r aux hw),
    eval_exec_plugSystem_eq_absorbEnv ctx sub₂ hOuter aux (hnone₂ n r aux hw) (hf₂ n r aux hw)]
  exact hSub n (mapRes n r) (ctx.absorbEnv k_out, aux) (hTransfer n r aux hw)

/-- **Modular contextual-transfer composition (subroutine congruence via context absorption;
fuel-budgeted with `max` timeout tail)**: for a fixed outer-burst-bounded `AmbientContext ctx`,
lifts `subSystemGame` `ε`-indistinguishability over an arbitrary admission predicate `WithinSub` to
`plugSystem ctx sub₁` vs. `plugSystem ctx sub₂` at any fuels `f₁ n, f₂ n ≥ n * k_out` with error
`ε n (mapRes n r) + max (tail₁ n r) (tail₂ n r)`, given `hTransfer` (discharged on
`EnvComponent.IsBounded` via `isBounded_absorbEnv`) and absorbed timeout bounds `hTail₁`, `hTail₂`.
-/
theorem typedPush_plugSystem_indistinguishableWithin_of_sub_tail {Out Sub₁ Sub₂ : Type}
    [DecidableEq Out] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out] [FinEnum Sub₁] [FinEnum Sub₂] {ResourceOut ResourceSub : Type*}
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂}
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out)
    {WithinOut : ℕ → ResourceOut → List Bool → Prop}
    {WithinSub : ℕ → ResourceSub → EnvComponent bdrySig.dual × List Bool → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub}
    {ε : ℕ → ResourceSub → ℝ≥0} {tail₁ tail₂ : ℕ → ResourceOut → ℝ≥0}
    (hSub : Game.IndistinguishableWithin (subSystemGame sub₁) (subSystemGame sub₂) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux →
      WithinSub n (mapRes n r) (ctx.absorbEnv k_out, aux))
    (f₁ f₂ : ℕ → ℕ)
    (hf₁ : ∀ n r aux, WithinOut n r aux → n * k_out ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → n * k_out ≤ f₂ n)
    (hTail₁ : Game.SuccWithin (typedPushTimeoutGame (sub₁.close (ctx.absorbEnv k_out)))
      WithinOut tail₁)
    (hTail₂ : Game.SuccWithin (typedPushTimeoutGame (sub₂.close (ctx.absorbEnv k_out)))
      WithinOut tail₂) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem ctx sub₁) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx sub₂) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r) + max (tail₁ n r) (tail₂ n r)) := by
  intro n r aux hw
  refine (advantage_plugSystem_le_of_absorbEnv ctx sub₁ sub₂ hOuter aux n
    (hf₁ n r aux hw) (hf₂ n r aux hw)).trans ?_
  exact add_le_add (hSub n (mapRes n r) (ctx.absorbEnv k_out, aux) (hTransfer n r aux hw))
    (max_le_max (hTail₁ n r aux hw) (hTail₂ n r aux hw))

end ContextAbsorption

end Cslib.Crypto.Protocols.UC.TypedPush
