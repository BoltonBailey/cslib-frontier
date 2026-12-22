/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.SubBurstSim
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tests for Stuttering Simulation, Reindexing, Concrete Budgets, and Composition (`UC.TypedPush`)

Concrete witness suite exercising `Cslib.Crypto.Protocols.UC.TypedPush.Simulation`,
`Cslib.Crypto.Protocols.UC.TypedPush.Concrete`, `Cslib.Crypto.Protocols.UC.TypedPush.Compose`,
and `Cslib.Crypto.Protocols.UC.TypedPush.SubBurstSim`:

* **Stuttering `k = 2` burst simulation across distinct node types**: `directRelaySys` (1-hop node
  over `Unit`) vs. `bufferedRelaySys` (2-hop relay over `Bool`), proving a `BurstSim` with factor
  `k = 2`, fuel-3 halting vs. divergence separation (`run bufferedRelaySys aux 3 ≠ run
  directRelaySys aux 3`), and concrete `eval_run_burst_le` probability-1 transfer at `fuel = 6`.
* **Node reindexing & signature congruence**: `reindexSystem` along `boolSwapEquiv : Bool ≃ Bool`
  on `bufferedRelaySys`, verifying `run_congr_sig` (via `reindexDest_toEnv_heq` and
  `reindexDest_toNode_heq`) and end-to-end `eval_exec_reindexSystem` invariance on
  `bufferedRelaySys`.
* **Concrete step-budget security, sharpness, and pull-to-push transfers (`TypedPush.Concrete`)**:
  exercises all `13` public declarations in `TypedPush/Concrete.lean` — two-fuel truncation,
  `reindexSystem` zero-error invariance, factor-`1` burst equivalence (`bufferedRelaySys` vs.
  `bufferedRelaySwapped`), parameterized `k`-burst (`k ≥ 3`) sub-`k` advantage-`1` sharpness,
  exact `m / (d + 1)` non-halting tail sharpness at `1 / 2 < 1` (`1 / 4` and `3 / 4` refutations),
  and `ucTypedPushGame` pull-to-push transfers (`echoProto` / `altEchoProto` / `constProto`).
* **Modular composition, 3-system `BurstSim` transitivity counterexample, and `ε > 0` context
  absorption (`TypedPush.Compose`)**: exercises `TypedPush/Compose.lean` — a concrete 3-system
  counterexample proving general `BurstSim` is not structurally transitive alongside valid
  `StepBurstSim.trans` and unconditional `eval_run_burst_le_trans`, nested `Equiv.sumAssoc` context
  associativity, boundary cases (`Out = Empty`, `Sub = Empty`, `fuel = 0`), and a sharp `ε = 1 / 2`
  `AmbientContext.absorbEnv` modular contextual-transfer witness (with `1 / 4` refutation).
* **Standalone subsystem burst coupling and contextual substitution (`TypedPush.SubBurstSim`)**:
  exercises `TypedPush/SubBurstSim.lean` — `SubSystem.EntersNode` separation (`echoSub` vs.
  `passThroughSub`), `SubBurstCoupling` construction (`ofSubExitsWithin`, `mono`, `symm`, `trans`),
  sharp fuel-3 separation showing `EntersNode` is necessary for the `max 1 b₂` tightening,
  contextual `eval_run_plugSystem_le`/`_of_entersNode`/`_eq_of_none_eq_zero` and
  `Game.IndistinguishableWithin` transfers, `eval_runSubBurst_plugSystem_eq`, and end-to-end
  `stepBurstSimPlugSystemOfOne` + `exists_init_coupling_plugSystem_of_one` composition.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCTypedPushSimulation

open Cslib
open Cslib.Probability
open Cslib.Crypto.Protocols.UC.TypedPush

private instance : FinEnum Bool :=
  FinEnum.ofList [false, true] (by rintro (_ | _) <;> decide)

/-! ### Direct vs. 2-hop buffered relay systems -/

private abbrev relayPortSig : PortSig :=
  ⟨Unit, fun _ => Bool, Unit, fun _ => Bool⟩

private def relayEnv : EnvComponent relayPortSig :=
  EnvComponent.stateless fun
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false

private def relayNodeComp : PushComponent relayPortSig :=
  PushComponent.stateless fun ⟨(), b⟩ => .emit () b

private def directRelaySys : TypedSystem relayPortSig (fun _ : Unit => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode () ()
      fromNode := fun _ _ => .toEnv () }

private def bufferedRelaySys : TypedSystem relayPortSig (fun _ : Bool => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode false ()
      fromNode := fun i _ => if i then .toEnv () else .toNode true () }

private def relayInitState₁ : SystemState directRelaySys :=
  ⟨(), fun _ => ()⟩

private def relayInitState₂ : SystemState bufferedRelaySys :=
  ⟨(), fun _ => ()⟩

private theorem relayInitState₁_pure :
    (initSystem directRelaySys).eval = PMF.pure relayInitState₁ :=
  eval_initSystem_of_pure directRelaySys relayInitState₁ rfl (fun _ => rfl)

private theorem relayInitState₂_pure :
    (initSystem bufferedRelaySys).eval = PMF.pure relayInitState₂ :=
  eval_initSystem_of_pure bufferedRelaySys relayInitState₂ rfl (fun _ => rfl)

private theorem directRelay_run3 (aux : List Bool) :
    (run directRelaySys aux 3).eval = PMF.pure (some true) := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init directRelaySys aux 3 relayInitState₁ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure directRelaySys 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure directRelaySys 1 rfl rfl (Finset.notMem_empty ()) (by rfl),
    runFrom_succ_env_of_pure directRelaySys 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem bufferedRelay_run3 (aux : List Bool) :
    (run bufferedRelaySys aux 3).eval = PMF.pure none := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init bufferedRelaySys aux 3 relayInitState₂ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 1 rfl rfl (Finset.notMem_empty false) (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 0 rfl rfl (Finset.notMem_empty true) (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem bufferedRelay_run4 (aux : List Bool) :
    (run bufferedRelaySys aux 4).eval = PMF.pure (some true) := by
  rw [run, ProbComp.eval_map,
    eval_runFull_of_pure_init bufferedRelaySys aux 4 relayInitState₂ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 3 rfl rfl (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 2 rfl rfl (Finset.notMem_empty false) (by rfl),
    runFrom_succ_node_of_pure bufferedRelaySys 1 rfl rfl (Finset.notMem_empty true) (by rfl),
    runFrom_succ_env_of_pure bufferedRelaySys 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-! ### Stuttering `k = 2` `BurstSim` witnessing `directRelaySys` vs. `bufferedRelaySys` -/

private def relayBurstRel (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys) : Prop :=
  (x₁.1.output = none ∧ x₂.1.output = none ∧ x₁.1.halted = ∅ ∧ x₂.1.halted = ∅ ∧
    ((∃ d, x₁.1.token = .env d ∧ x₂.1.token = .env d) ∨
      (∃ b, x₁.1.token = .node () ⟨(), b⟩ ∧ x₂.1.token = .node false ⟨(), b⟩))) ∨
  (∃ c, x₁.1.output = some c ∧ x₂.1.output = some c)

private theorem relayBurst_envStep (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys)
    (d : EnvDelivery relayPortSig)
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hh₁ : x₁.1.halted = ∅) (hh₂ : x₂.1.halted = ∅)
    (ht₁ : x₁.1.token = .env d) (ht₂ : x₂.1.token = .env d) :
    BurstStepMatch 2 relayBurstRel x₁ x₂ := by
  let out : EnvOutcome relayPortSig :=
    match d with
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false
  let y₁ : SysCfg directRelaySys :=
    (x₁.1.stepEnv directRelaySys.wiring out, { x₁.2 with env := () })
  let y₂ : SysCfg bufferedRelaySys :=
    (x₂.1.stepEnv bufferedRelaySys.wiring out, { x₂.2 with env := () })
  refine BurstSim.step_of_eq (k := 2) (by decide) relayBurstRel (PMF.pure (y₁, y₂))
    (fun y hy => ?_) ?_ ?_
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    cases d with
    | start aux =>
      exact Or.inl ⟨ho₁, ho₂, hh₁, hh₂, Or.inr ⟨true, rfl, rfl⟩⟩
    | deliver msg =>
      rcases msg with ⟨⟨⟩, b⟩
      exact Or.inr ⟨b, rfl, rfl⟩
    | resume =>
      exact Or.inr ⟨false, rfl, rfl⟩
  · rw [PMF.pure_map, step_env directRelaySys ho₁ ht₁, ProbComp.eval_bind]
    cases d <;>
      simp only [directRelaySys, relayEnv, EnvComponent.stateless, EnvComponent.ofPure,
        ProbComp.eval_pure, PMF.pure_bind] <;> rfl
  · rw [PMF.pure_map, step_env bufferedRelaySys ho₂ ht₂, ProbComp.eval_bind]
    cases d <;>
      simp only [bufferedRelaySys, relayEnv, EnvComponent.stateless, EnvComponent.ofPure,
        ProbComp.eval_pure, PMF.pure_bind] <;> rfl

private theorem relayBurst_hopStep (x₁ : SysCfg directRelaySys) (x₂ : SysCfg bufferedRelaySys)
    (b : Bool)
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hh₁ : x₁.1.halted = ∅) (hh₂ : x₂.1.halted = ∅)
    (ht₁ : x₁.1.token = .node () ⟨(), b⟩) (ht₂ : x₂.1.token = .node false ⟨(), b⟩) :
    BurstStepMatch 2 relayBurstRel x₁ x₂ := by
  let y₁ : SysCfg directRelaySys :=
    (x₁.1.stepNode directRelaySys.wiring () (.emit () b), x₁.2.updateNode () ())
  let mid : SysCfg bufferedRelaySys :=
    (x₂.1.stepNode bufferedRelaySys.wiring false (.emit () b), x₂.2.updateNode false ())
  let y₂ : SysCfg bufferedRelaySys :=
    (mid.1.stepNode bufferedRelaySys.wiring true (.emit () b), mid.2.updateNode true ())
  have hmidOut : mid.1.output = none := ho₂
  have hmidHalted : true ∉ mid.1.halted := by simp only [mid, SchedulerState.stepNode_emit, hh₂,
    Finset.notMem_empty, not_false_eq_true]
  have hmidTok : mid.1.token = .node true ⟨(), b⟩ := rfl
  have hfnot : false ∉ x₂.1.halted := by simp only [hh₂, Finset.notMem_empty, not_false_eq_true]
  have hunot : () ∉ x₁.1.halted := by simp only [hh₁, Finset.notMem_empty, not_false_eq_true]
  refine ⟨PMF.pure (y₁, y₂), fun y hy => ?_, ?_, ?_, ?_⟩
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact Or.inl ⟨ho₁, hmidOut, hh₁, hh₂, Or.inl ⟨.deliver ⟨(), b⟩, rfl, rfl⟩⟩
  · rw [PMF.pure_map, step_node_of_not_mem_halted directRelaySys ho₁ ht₁ hunot,
      ProbComp.eval_bind]
    simp only [directRelaySys, relayNodeComp, PushComponent.stateless, PushComponent.ofPure,
      ProbComp.eval_pure, PMF.pure_bind]
    rfl
  · intro m hm c
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [PMF.pure_map, PMF.pure_bind]
    have hrun : runFrom bufferedRelaySys (m' + 2) x₂.1 x₂.2 =
        runFrom bufferedRelaySys m' y₂.1 y₂.2 := by
      rw [runFrom_succ_node_of_pure bufferedRelaySys (m' + 1) ho₂ ht₂ hfnot (s' := ()) (by rfl),
        runFrom_succ_node_of_pure bufferedRelaySys m' hmidOut hmidTok hmidHalted (s' := ())
          (by rfl)]
    rw [hrun, show m' + 2 - 2 = m' by omega]
  · intro m hm c
    rw [PMF.pure_map, PMF.pure_bind]
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hrun1 : runFrom bufferedRelaySys 1 x₂.1 x₂.2 = pure mid := by
          rw [runFrom_succ_node_of_pure bufferedRelaySys 0 ho₂ ht₂ hfnot (s' := ()) (by rfl),
            runFrom_zero]
        rw [hrun1, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, hmidOut]
        simp only [reduceCtorEq, ↓reduceIte, zero_le]
      | succ m'' =>
        have hrun : runFrom bufferedRelaySys (m'' + 2) x₂.1 x₂.2 =
            runFrom bufferedRelaySys m'' y₂.1 y₂.2 := by
          rw [runFrom_succ_node_of_pure bufferedRelaySys (m'' + 1) ho₂ ht₂ hfnot (s' := ())
              (by rfl),
            runFrom_succ_node_of_pure bufferedRelaySys m'' hmidOut hmidTok hmidHalted (s' := ())
              (by rfl)]
        rw [hrun, show m'' + 1 + 1 - 1 = m'' + 1 by omega]
        exact eval_runFrom_some_mono bufferedRelaySys (Nat.le_succ m'') y₂.1 y₂.2 c

private def relayBurstSim : BurstSim directRelaySys bufferedRelaySys 2 where
  Rel := relayBurstRel
  output_eq h := by
    rcases h with ⟨ho₁, ho₂, _⟩ | ⟨c, hc₁, hc₂⟩
    · exact ho₁.trans ho₂.symm
    · exact hc₁.trans hc₂.symm
  step_match {x₁ x₂} h hNone := by
    rcases h with ⟨ho₁, ho₂, hh₁, hh₂, ⟨d, ht₁, ht₂⟩ | ⟨b, ht₁, ht₂⟩⟩ | ⟨c, hc₁, _⟩
    · exact relayBurst_envStep x₁ x₂ d ho₁ ho₂ hh₁ hh₂ ht₁ ht₂
    · exact relayBurst_hopStep x₁ x₂ b ho₁ ho₂ hh₁ hh₂ ht₁ ht₂
    · cases hNone.symm.trans hc₁

private theorem relayBurst_distribution_and_separation (aux : List Bool) :
    (run bufferedRelaySys aux 3).eval ≠ (run directRelaySys aux 3).eval ∧
      (run bufferedRelaySys aux 6).eval (some true) = 1 ∧
      (exec bufferedRelaySys aux 4).eval = PMF.pure true := by
  have hInit : ∃ μ₀ : PMF (SystemState directRelaySys × SystemState bufferedRelaySys),
      (∀ st ∈ μ₀.support, relayBurstSim.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem directRelaySys).eval ∧
      μ₀.map Prod.snd = (initSystem bufferedRelaySys).eval := by
    refine ⟨PMF.pure (relayInitState₁, relayInitState₂), fun st hst => ?_, ?_, ?_⟩
    · rw [PMF.mem_support_pure_iff] at hst
      subst hst
      exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl ⟨.start aux, rfl, rfl⟩⟩
    · rw [PMF.pure_map, relayInitState₁_pure]
    · rw [PMF.pure_map, relayInitState₂_pure]
  have hle : (run directRelaySys aux 3).eval (some true) ≤
      (run bufferedRelaySys aux 6).eval (some true) :=
    (eval_run_burst_le relayBurstSim aux hInit).1 3 true
  simp only [directRelay_run3, PMF.pure_apply, ↓reduceIte] at hle
  have hRun6 : (run bufferedRelaySys aux 6).eval (some true) = 1 :=
    le_antisymm (PMF.coe_le_one _ _) hle
  have hSep : (run bufferedRelaySys aux 3).eval ≠ (run directRelaySys aux 3).eval := by
    rw [bufferedRelay_run3, directRelay_run3]
    intro heq
    have h := congrArg (fun p : PMF (Option Bool) => p none) heq
    simp only [PMF.pure_apply, ↓reduceIte, reduceCtorEq] at h
    exact one_ne_zero h
  have hExec4 : (exec bufferedRelaySys aux 4).eval = PMF.pure true := by
    rw [eval_exec, bufferedRelay_run4, PMF.pure_map]
    rfl
  exact ⟨hSep, hRun6, hExec4⟩

/-! ### `reindexSystem` and `congr_sig` tests -/

private def boolSwapEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def bufferedRelaySwapped : TypedSystem relayPortSig (fun _ : Bool => relayPortSig) where
  env := relayEnv
  comp _ := relayNodeComp
  wiring :=
    { fromEnv := fun _ => .toNode true ()
      fromNode := fun i _ => if i then .toNode false () else .toEnv () }

private theorem bufferedRelay_congr_sig (aux : List Bool) (fuel : ℕ) :
    (exec (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel).eval =
        (exec bufferedRelaySwapped aux fuel).eval ∧
      (exec bufferedRelaySys aux fuel).eval = (exec bufferedRelaySwapped aux fuel).eval := by
  have hrun :
      run (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel =
        run bufferedRelaySwapped aux fuel := by
    refine run_congr_sig (rfl : (fun _ : Bool => relayPortSig) = fun _ : Bool => relayPortSig)
      (reindexSystem boolSwapEquiv bufferedRelaySys) bufferedRelaySwapped rfl
      (fun _ => HEq.rfl) (fun q => ?_) (fun i p₁ p₂ _ => ?_) aux fuel
    · cases q
      dsimp [reindexSystem, reindexWiring, bufferedRelaySys, bufferedRelaySwapped, boolSwapEquiv]
      exact reindexDest_toNode_heq boolSwapEquiv rfl rfl HEq.rfl
    · cases i <;> cases p₁ <;> cases p₂ <;>
        dsimp [reindexSystem, reindexWiring, bufferedRelaySys, bufferedRelaySwapped, boolSwapEquiv]
      · exact reindexDest_toEnv_heq boolSwapEquiv rfl
      · exact reindexDest_toNode_heq boolSwapEquiv rfl rfl HEq.rfl
  have hexec : (exec (reindexSystem boolSwapEquiv bufferedRelaySys) aux fuel).eval =
      (exec bufferedRelaySwapped aux fuel).eval := by
    rw [eval_exec, eval_exec, hrun]
  exact ⟨hexec, (eval_exec_reindexSystem boolSwapEquiv bufferedRelaySys aux fuel).symm.trans hexec⟩

/-! ### Concrete step-budget security, sharpness, and pull-to-push transfers (`#11047`) -/

section ConcreteTypedPushTests

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev burstEnvSig : PortSig where
  InPort := Unit
  inMsg _ := Unit
  OutPort := Unit
  outMsg _ := Unit

private abbrev burstNodeSig : PortSig where
  InPort := Unit
  inMsg _ := Unit
  OutPort := Bool
  outMsg _ := Unit

private abbrev burstWiring : Wiring burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  fromEnv _ := .toNode 0 ()
  fromNode _ b := if b then .toEnv () else .toNode 0 ()

private abbrev burstFastSystem : TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env := EnvComponent.stateless fun _ => .decide true
  comp _ := PushComponent.stateless fun _ => .emit true ()
  wiring := burstWiring

private abbrev burstSlowSystem (k : ℕ) :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env := EnvComponent.stateless fun
    | .start _ => .emit () ()
    | .deliver _ => .decide true
    | .resume => .decide true
  comp _ :=
    { State := ℕ
      init := pure 0
      handle := fun _ c =>
        if c + 3 < k then pure (.emit false (), c + 1) else pure (.emit true (), c) }
  wiring := burstWiring

private theorem runFrom_burstSlow_node {k : ℕ} :
    ∀ (r m : ℕ) (ts : SchedulerState burstEnvSig (fun _ : Fin 1 => burstNodeSig))
      (st : SystemState (burstSlowSystem k)) (c : ℕ),
      ts.output = none → ts.token = .node 0 ⟨(), ()⟩ → (0 : Fin 1) ∉ ts.halted →
      c + r + 3 = k → st.node 0 = c →
      ((runFrom (burstSlowSystem k) m ts st).eval.map (·.1.output)) =
        PMF.pure (if r + 2 ≤ m then some true else none) := by
  intro r
  induction r with
  | zero =>
    intro m ts st c ho ht hh hsum hc
    rcases m with _ | m
    · simp [ho]
    · have hnot : ¬ c + 3 < k := by omega
      have hstep : ((burstSlowSystem k).comp 0).handle ⟨(), ()⟩ (st.node 0) =
          pure (.emit true (), st.node 0) := by
        simp only [burstSlowSystem, hc, hnot, ↓reduceIte]
      rw [runFrom_succ_node_of_pure (burstSlowSystem k) m ho ht hh hstep]
      rcases m with _ | m
      · rw [runFrom_zero]
        simp [SchedulerState.stepNode_emit, ho]
      · have hstepE : (burstSlowSystem k).env.handle (.deliver ⟨(), ()⟩) () =
            pure (.decide true, ()) := rfl
        rw [runFrom_succ_env_of_pure (burstSlowSystem k) m
          (by simp [SchedulerState.stepNode_emit, ho]) (by rfl) hstepE,
          runFrom_of_output_isSome (burstSlowSystem k) m (by simp [SchedulerState.stepEnv_decide])]
        simp [SchedulerState.stepEnv_decide]
  | succ r ih =>
    intro m ts st c ho ht hh hsum hc
    rcases m with _ | m
    · simp [ho]
    · have hlt : c + 3 < k := by omega
      have hstep : ((burstSlowSystem k).comp 0).handle ⟨(), ()⟩ (st.node 0) =
          pure (.emit false (), c + 1) := by
        simp only [burstSlowSystem, hc, hlt, ↓reduceIte]
      rw [runFrom_succ_node_of_pure (burstSlowSystem k) m ho ht hh hstep,
        ih m _ _ (c + 1) (by simp [SchedulerState.stepNode_emit, ho]) (by rfl)
          (by simp [SchedulerState.stepNode_emit, hh]) (by omega)
          (by simp [SystemState.updateNode])]
      simp only [show (r + 2 ≤ m) ↔ (r + 1 + 2 ≤ m + 1) by omega]

private theorem runFrom_burstSlow_start {k m : ℕ} (hk : 3 ≤ k) (aux : List Bool)
    (ts : SchedulerState burstEnvSig (fun _ : Fin 1 => burstNodeSig))
    (ho : ts.output = none) (ht : ts.token = .env (.start aux)) (hh : (0 : Fin 1) ∉ ts.halted)
    (st : SystemState (burstSlowSystem k)) (hc : st.node 0 = 0) :
    ((runFrom (burstSlowSystem k) m ts st).eval.map (·.1.output)) =
      PMF.pure (if k ≤ m then some true else none) := by
  rcases m with _ | m
  · have hnot : ¬ k ≤ 0 := by omega
    simp [ho, hnot]
  · have hstepE : (burstSlowSystem k).env.handle (.start aux) st.env =
        pure (.emit () (), st.env) := rfl
    rw [runFrom_succ_env_of_pure (burstSlowSystem k) m ho ht hstepE]
    simpa only [show (k - 3 + 2 ≤ m) ↔ (k ≤ m + 1) by omega] using
      runFrom_burstSlow_node (k - 3) m _ _ 0 (by simp [SchedulerState.stepEnv_emit, ho]) rfl
        (by simp [SchedulerState.stepEnv_emit, hh]) (by omega) hc

private theorem eval_run_burstFast (aux : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    (run burstFastSystem aux n).eval = PMF.pure (some true) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hinit : (initSystem burstFastSystem).eval = PMF.pure ⟨(), fun _ => ()⟩ :=
    eval_initSystem_of_pure burstFastSystem ⟨(), fun _ => ()⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  have hstep : burstFastSystem.env.handle (.start aux) () = pure (.decide true, ()) := rfl
  rw [runFrom_succ_env_of_pure burstFastSystem n' rfl rfl hstep,
    runFrom_of_output_isSome burstFastSystem n' (by simp [SchedulerState.stepEnv_decide])]
  simp [SchedulerState.stepEnv_decide]

private theorem eval_run_burstSlow {k m : ℕ} (hk : 3 ≤ k) (aux : List Bool) :
    (run (burstSlowSystem k) aux m).eval = PMF.pure (if k ≤ m then some true else none) := by
  have hinit : (initSystem (burstSlowSystem k)).eval = PMF.pure ⟨(), fun _ => 0⟩ :=
    eval_initSystem_of_pure (burstSlowSystem k) ⟨(), fun _ => 0⟩ rfl fun _ => rfl
  rw [eval_run, hinit, PMF.pure_bind]
  exact runFrom_burstSlow_start hk aux (SchedulerState.initial aux) rfl rfl
    (Finset.notMem_empty _) _ rfl

private def BurstFastSlowRel (k : ℕ)
    (x₁ : SysCfg burstFastSystem) (x₂ : SysCfg (burstSlowSystem k)) : Prop :=
  (x₁.1.output = none ∧ x₂.1.output = none ∧
    (∃ d, x₁.1.token = .env d) ∧ (∃ aux, x₂.1.token = .env (.start aux)) ∧
    (0 : Fin 1) ∉ x₂.1.halted ∧ x₂.2.node 0 = 0) ∨
    (x₁.1.output = some true ∧ x₂.1.output = some true)

private theorem burstFastSlow_step_match {k : ℕ} (hk : 3 ≤ k) :
    ∀ {x₁ : SysCfg burstFastSystem} {x₂ : SysCfg (burstSlowSystem k)},
      BurstFastSlowRel k x₁ x₂ → x₁.1.output = none →
      BurstStepMatch k (BurstFastSlowRel k) x₁ x₂ := by
  rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩
    (⟨ho1, ho2, ⟨d, ht1⟩, ⟨aux, ht2⟩, hh2, hc2⟩ | ⟨ho1, _⟩) hnone
  · have hst1 : step burstFastSystem ts₁ st₁ =
        pure (ts₁.stepEnv burstWiring (.decide true), st₁) := by
      rw [step_env burstFastSystem ho1 ht1 st₁]
      have hhd : burstFastSystem.env.handle d st₁.env = pure (.decide true, st₁.env) := rfl
      rw [hhd, pure_bind]
    let x₁' : SysCfg burstFastSystem := (ts₁.stepEnv burstWiring (.decide true), st₁)
    let x₂' : SysCfg (burstSlowSystem k) := ({ ts₂ with output := some true }, st₂)
    have hx2 (r' : ℕ) : ((runFrom (burstSlowSystem k) r' x₂'.1 x₂'.2).eval.map (·.1.output)) =
        PMF.pure (some true) := by
      rw [runFrom_of_output_isSome (burstSlowSystem k) _ (by simp [x₂'])]
      simp [x₂']
    have hts (r' : ℕ) (hge : k ≤ r') :
        ((runFrom (burstSlowSystem k) r' ts₂ st₂).eval.map (·.1.output)) =
          PMF.pure (some true) := by
      rw [runFrom_burstSlow_start hk aux ts₂ ho2 ht2 hh2 st₂ hc2]
      simp [hge]
    refine ⟨PMF.pure (x₁', x₂'), ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [PMF.mem_support_pure_iff] at hy
      subst hy
      exact Or.inr ⟨rfl, rfl⟩
    · simp [hst1, x₁']
    · intro m hm b
      rw [PMF.pure_map]
      dsimp only
      rw [PMF.pure_bind, hx2 (m - k), hts m hm]
    · intro m _ b
      by_cases hmk : m < k
      · rw [runFrom_burstSlow_start hk aux ts₂ ho2 ht2 hh2 st₂ hc2]
        simp [Nat.not_le.mpr hmk, PMF.pure_apply]
      · rw [PMF.pure_map]
        dsimp only
        rw [PMF.pure_bind, hts m (Nat.le_of_not_lt hmk), hx2 (m - 1)]
  · exact absurd (ho1.symm.trans hnone) (by decide)

private def burstFastSlowSim {k : ℕ} (hk : 3 ≤ k) :
    BurstSim burstFastSystem (burstSlowSystem k) k where
  Rel := BurstFastSlowRel k
  output_eq := by rintro x₁ x₂ (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> rw [h1, h2]
  step_match := burstFastSlow_step_match hk

private theorem burstFast_halts_within_one (n : ℕ) (hn : 1 ≤ n) (aux : List Bool) :
    Game.succProbability (typedPushTimeoutGame burstFastSystem aux n) ≤ 0 := by
  rw [Game.succProbability, eval_typedPushTimeoutGame_true, eval_run_burstFast aux hn,
    PMF.pure_apply]
  simp

private def relaySwapTok (t : ActiveToken relayPortSig (fun _ : Bool => relayPortSig)) :
    ActiveToken relayPortSig (fun _ : Bool => relayPortSig) :=
  match t with
  | .env d => .env d
  | .node i inp => .node (!i) inp

private def RelaySwapRel (x₁ : SysCfg bufferedRelaySys) (x₂ : SysCfg bufferedRelaySwapped) : Prop :=
  x₂.1.token = relaySwapTok x₁.1.token ∧
  x₂.1.halted = x₁.1.halted.map boolSwapEquiv.toEmbedding ∧
  x₂.1.output = x₁.1.output

private def relaySwapBurstOne : BurstSim bufferedRelaySys bufferedRelaySwapped 1 where
  Rel := RelaySwapRel
  output_eq h := h.2.2.symm
  step_match := by
    rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩ ⟨htok, hhalt, hout⟩ ho₁
    have ho₂ : ts₂.output = none := hout.trans ho₁
    have hstep : ∃ y₁ y₂, step bufferedRelaySys ts₁ st₁ = pure y₁ ∧
        step bufferedRelaySwapped ts₂ st₂ = pure y₂ ∧ RelaySwapRel y₁ y₂ := by
      cases ht₁ : ts₁.token with
      | env d =>
        have ht₂ : ts₂.token = .env d := by simpa [relaySwapTok, ht₁] using htok
        rw [step_env bufferedRelaySys ho₁ ht₁ st₁, step_env bufferedRelaySwapped ho₂ ht₂ st₂]
        cases d with
        | start aux =>
          refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩
          simp [SchedulerState.stepEnv_emit, ActiveToken.ofDest, relaySwapTok,
            bufferedRelaySys, bufferedRelaySwapped]
        | deliver msg => exact ⟨_, _, rfl, rfl, htok, hhalt, rfl⟩
        | resume => exact ⟨_, _, rfl, rfl, htok, hhalt, rfl⟩
      | node i inp =>
        have ht₂ : ts₂.token = .node (!i) inp := by simpa [relaySwapTok, ht₁] using htok
        have hmem : (!i) ∈ ts₂.halted ↔ i ∈ ts₁.halted := by
          rw [hhalt, Finset.mem_map]
          constructor
          · rintro ⟨j, hj, hji⟩
            have : j = i := by
              have hnot : (!j) = (!i) := hji
              cases i <;> cases j <;> simp_all
            exact this ▸ hj
          · intro hi
            exact ⟨i, hi, rfl⟩
        by_cases hh : i ∈ ts₁.halted
        · rw [step_node_of_mem_halted bufferedRelaySys ho₁ ht₁ hh st₁,
            step_node_of_mem_halted bufferedRelaySwapped ho₂ ht₂ (hmem.mpr hh) st₂]
          exact ⟨_, _, rfl, rfl, rfl, hhalt, hout⟩
        · rw [step_node_of_not_mem_halted bufferedRelaySys ho₁ ht₁ hh st₁,
            step_node_of_not_mem_halted bufferedRelaySwapped ho₂ ht₂ (fun h => hh (hmem.mp h)) st₂]
          cases i <;> refine ⟨_, _, rfl, rfl, ?_, hhalt, hout⟩ <;>
            simp [SchedulerState.stepNode_emit, ActiveToken.ofDest, relaySwapTok,
              bufferedRelaySys, bufferedRelaySwapped]
    rcases hstep with ⟨y₁, y₂, h1, h2, hy⟩
    refine BurstSim.step_of_eq (le_refl 1) RelaySwapRel (PMF.pure (y₁, y₂)) ?_ ?_ ?_
    · intro p hp
      simp only [PMF.mem_support_pure_iff] at hp
      subst hp
      exact hy
    · simp [h1]
    · simp [h2]

example :
    typedPushGame burstFastSystem [] 1 true = 1 ∧
    typedPushTimeoutGame burstFastSystem [] 1 true = 0 ∧
    Game.advantage (typedPushGame burstFastSystem [] 1)
      (typedPushGame burstFastSystem [] 5) = 0 ∧
    typedPushGame bufferedRelaySys [] 4 true = 1 ∧
    typedPushGame (reindexSystem boolSwapEquiv bufferedRelaySys) [] 4 true = 1 ∧
    Game.advantage (typedPushGame (reindexSystem boolSwapEquiv bufferedRelaySys) [] 4)
      (typedPushGame bufferedRelaySys [] 4) = 0 ∧
    Game.IndistinguishableWithin (typedPushGame bufferedRelaySys)
      (typedPushGame bufferedRelaySwapped) (fun n (_ : Unit) _ => n = 4) (fun _ _ => 0) ∧
    typedPushGame bufferedRelaySwapped [] 4 true = 1 := by
  have hfuel := typedPush_fuel_indistinguishableWithin burstFastSystem (fun n => n + 4)
    (fun _ _ _ _ => by omega) (Within := fun n (_ : Unit) _ => 1 ≤ n) (tail := fun _ _ => 0)
    fun n _ aux hn => burstFast_halts_within_one n hn aux
  have hre := typedPush_reindexSystem_indistinguishableWithin boolSwapEquiv bufferedRelaySys
    (fun n (_ : Unit) _ => n = 4)
  have hinit1 : ∀ aux, ∃ μ₀ : PMF (SystemState bufferedRelaySys × SystemState bufferedRelaySwapped),
      (∀ st ∈ μ₀.support, relaySwapBurstOne.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem bufferedRelaySys).eval ∧
      μ₀.map Prod.snd = (initSystem bufferedRelaySwapped).eval := fun aux => by
    refine ⟨PMF.pure (relayInitState₂, ⟨(), fun _ => ()⟩), ?_, ?_, ?_⟩
    · intro st hst
      simp only [PMF.mem_support_pure_iff] at hst
      subst hst
      exact ⟨rfl, rfl, rfl⟩
    · rw [PMF.pure_map, relayInitState₂_pure]
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure bufferedRelaySwapped ⟨(), fun _ => ()⟩ rfl fun _ => rfl).symm
  have hb1 := typedPush_burstSim_one_indistinguishableWithin
    (Within := fun n (_ : Unit) _ => n = 4) relaySwapBurstOne fun _ _ aux _ => hinit1 aux
  have hbuf : typedPushGame bufferedRelaySys [] 4 true = 1 := by
    rw [eval_typedPushGame_true, bufferedRelay_run4]
    simp
  have hswap : typedPushGame bufferedRelaySwapped [] 4 true = 1 := by
    rw [eval_typedPushGame_true, ← eval_run_burst_eq_of_one relaySwapBurstOne [] 4 (hinit1 []),
      bufferedRelay_run4]
    simp
  refine ⟨?_, ?_, nonpos_iff_eq_zero.mp (hfuel 1 () [] (le_refl 1)), hbuf, ?_,
    nonpos_iff_eq_zero.mp (hre 4 () [] rfl), hb1, hswap⟩
  · rw [eval_typedPushGame_true, eval_run_burstFast [] (le_refl 1)]
    simp
  · rw [eval_typedPushTimeoutGame_true, eval_run_burstFast [] (le_refl 1)]
    simp
  · rw [typedPushGame, eval_exec_reindexSystem]
    exact hbuf

example {k s : ℕ} (hk : 3 ≤ k) (hs : s < k) :
    Game.IndistinguishableWithin (typedPushGame burstFastSystem)
      (fun aux n => typedPushGame (burstSlowSystem k) aux (k * n))
      (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 0) ∧
    typedPushGame (burstSlowSystem 4) [] 4 = PMF.pure true ∧
    typedPushGame (burstSlowSystem 4) [] 3 = PMF.pure false ∧
    ¬ Game.IndistinguishableWithin (typedPushGame burstFastSystem)
        (fun aux n => typedPushGame (burstSlowSystem k) aux (s * n))
        (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 1 / 2) := by
  have hInit : ∀ aux, ∃ μ₀ : PMF (SystemState burstFastSystem × SystemState (burstSlowSystem k)),
      (∀ st ∈ μ₀.support, (burstFastSlowSim hk).Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem burstFastSystem).eval ∧
      μ₀.map Prod.snd = (initSystem (burstSlowSystem k)).eval := fun aux => by
    refine ⟨PMF.pure (⟨(), fun _ => ()⟩, ⟨(), fun _ => 0⟩), ?_, ?_, ?_⟩
    · intro st hst
      simp only [PMF.mem_support_pure_iff] at hst
      subst hst
      exact Or.inl ⟨rfl, rfl, ⟨.start aux, rfl⟩, ⟨aux, rfl⟩, Finset.notMem_empty _, rfl⟩
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure burstFastSystem ⟨(), fun _ => ()⟩ rfl fun _ => rfl).symm
    · rw [PMF.pure_map]
      exact (eval_initSystem_of_pure (burstSlowSystem k) ⟨(), fun _ => 0⟩ rfl fun _ => rfl).symm
  have hpos := typedPush_burstSim_indistinguishableWithin (burstFastSlowSim hk)
    (fun _ _ aux _ => hInit aux) (Within := fun n (_ : Unit) _ => 1 ≤ n) (tail := fun _ _ => 0)
    fun n _ aux hn => burstFast_halts_within_one n hn aux
  have hnot : ¬ Game.IndistinguishableWithin (typedPushGame burstFastSystem)
      (fun aux n => typedPushGame (burstSlowSystem k) aux (s * n))
      (fun n (_ : Unit) _ => 1 ≤ n) (fun _ _ => 1 / 2) := by
    refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) (le_refl 1) ?_
    have h1 : typedPushGame burstFastSystem [] 1 = PMF.pure true := by
      simp [typedPushGame, eval_exec, eval_run_burstFast [] (le_refl 1)]
    have h2 : typedPushGame (burstSlowSystem k) [] (s * 1) = PMF.pure false := by
      simp [typedPushGame, eval_exec, eval_run_burstSlow (m := s) hk [], Nat.not_le.mpr hs]
    rw [h1, h2, Game.advantage_pure_false, Game.succProbability]
    norm_num
  refine ⟨hpos, ?_, ?_, hnot⟩
  · simp [typedPushGame, eval_exec, eval_run_burstSlow (k := 4) (m := 4) (by omega) []]
  · simp [typedPushGame, eval_exec, eval_run_burstSlow (k := 4) (m := 3) (by omega) []]

private abbrev tailSharpSystem (m d : ℕ) :
    TypedSystem burstEnvSig (fun _ : Fin 1 => burstNodeSig) where
  env :=
    { State := Unit
      init := pure ()
      handle := fun
        | .start _, () => do
          let r ← ProbComp.unifFin d
          if r.val < m then return (.emit () (), ())
          else return (.decide false, ())
        | _, () => return (.decide true, ()) }
  comp _ := PushComponent.stateless fun _ => .emit true ()
  wiring := burstWiring

private theorem eval_run_tailSharp_succ (m d n : ℕ) (aux : List Bool)
    (f : Bool → PMF (Option Bool))
    (htrue : ((runFrom (tailSharpSystem m d) n
        ((SchedulerState.initial aux).stepEnv burstWiring (.emit () ()))
        ⟨(), fun _ => ()⟩).eval.map (·.1.output)) = f true)
    (hfalse : ((runFrom (tailSharpSystem m d) n
        ((SchedulerState.initial aux).stepEnv burstWiring (.decide false))
        ⟨(), fun _ => ()⟩).eval.map (·.1.output)) = f false) :
    (run (tailSharpSystem m d) aux (n + 1)).eval =
      (ProbComp.unifFin d).eval.bind fun r => f (decide (r.val < m)) := by
  let st₀ : SystemState (tailSharpSystem m d) := ⟨(), fun _ => ()⟩
  have hinit : (initSystem (tailSharpSystem m d)).eval = PMF.pure st₀ :=
    eval_initSystem_of_pure (tailSharpSystem m d) st₀ rfl fun _ => rfl
  have hstart : (tailSharpSystem m d).env.handle (.start aux) () =
      (ProbComp.unifFin d >>= fun r : Fin (d + 1) =>
        if r.val < m then pure (EnvOutcome.emit () (), ()) else pure (.decide false, ())) := rfl
  rw [eval_run, hinit, PMF.pure_bind, runFrom_succ_env (tailSharpSystem m d) n rfl rfl,
    hstart, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  refine congrArg (ProbComp.unifFin d).eval.bind (funext fun r => ?_)
  by_cases hr : r.val < m
  · simp only [hr, ↓reduceIte, decide_true, pure_bind]
    exact htrue
  · simp only [hr, ↓reduceIte, decide_false, pure_bind]
    exact hfalse

private theorem eval_run_tailSharp_one (m d : ℕ) (aux : List Bool) :
    (run (tailSharpSystem m d) aux 1).eval =
      (ProbComp.unifFin d).eval.bind fun r =>
        PMF.pure (if r.val < m then none else some false) := by
  refine (eval_run_tailSharp_succ m d 0 aux
    (fun b => PMF.pure (if b then none else some false)) ?_ ?_).trans ?_
  · simp [runFrom_zero, SchedulerState.stepEnv_emit, SchedulerState.initial]
  · simp [runFrom_zero, SchedulerState.stepEnv_decide]
  · simp

private theorem eval_run_tailSharp_three (m d : ℕ) (aux : List Bool) :
    (run (tailSharpSystem m d) aux 3).eval =
      (ProbComp.unifFin d).eval.bind fun r => PMF.pure (some (decide (r.val < m))) := by
  refine eval_run_tailSharp_succ m d 2 aux (fun b => PMF.pure (some b)) ?_ ?_
  · have hstepN : ((tailSharpSystem m d).comp 0).handle ⟨(), ()⟩ () =
        pure (.emit true (), ()) := rfl
    rw [runFrom_succ_node_of_pure (tailSharpSystem m d) 1
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) rfl
      (by simp [SchedulerState.stepEnv_emit, SchedulerState.initial]) hstepN]
    have hstepE : (tailSharpSystem m d).env.handle (.deliver ⟨(), ()⟩) () =
        pure (.decide true, ()) := rfl
    rw [runFrom_succ_env_of_pure (tailSharpSystem m d) 0
      (by simp [SchedulerState.stepNode_emit, SchedulerState.stepEnv_emit,
        SchedulerState.initial]) rfl hstepE, runFrom_zero]
    simp [SchedulerState.stepEnv_decide]
  · rw [runFrom_of_output_isSome (tailSharpSystem m d) 2 (by simp [SchedulerState.stepEnv_decide])]
    simp [SchedulerState.stepEnv_decide]

private theorem unifFin_lt_prob (m d : ℕ) (hm : m ≤ d + 1) :
    ((ProbComp.unifFin d).eval.bind fun r => PMF.pure (decide (r.val < m))) true =
      (((m : ℝ≥0) / (d + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hcard : (Finset.univ.filter fun r : Fin (d + 1) => r.val < m).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right hm]
  rw [ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
    eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_add, Nat.cast_one]
  rw [ENNReal.coe_div (by positivity : (d + 1 : ℝ≥0) ≠ 0), ENNReal.coe_natCast,
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, div_eq_mul_inv]

private theorem tailSharp_timeout_and_adv (m d : ℕ) (hm : m ≤ d + 1) (aux : List Bool) :
    typedPushGame (tailSharpSystem m d) aux 1 = PMF.pure false ∧
    Game.succProbability (typedPushTimeoutGame (tailSharpSystem m d) aux 1) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) ∧
    Game.advantage (typedPushGame (tailSharpSystem m d) aux 1)
      (typedPushGame (tailSharpSystem m d) aux 3) = (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
  have h1 : typedPushGame (tailSharpSystem m d) aux 1 = PMF.pure false := by
    rw [typedPushGame, eval_exec, eval_run_tailSharp_one, PMF.map_bind]
    drop_uniform with r
    by_cases hr : r.val < m <;> simp [hr]
  have hto : Game.succProbability (typedPushTimeoutGame (tailSharpSystem m d) aux 1) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
    rw [Game.succProbability, eval_typedPushTimeoutGame_true, eval_run_tailSharp_one]
    have hnone : ((ProbComp.unifFin d).eval.bind fun r =>
          PMF.pure (if r.val < m then none else some false)) none =
        ((ProbComp.unifFin d).eval.bind fun r => PMF.pure (decide (r.val < m))) true := by
      simp only [PMF.bind_apply]
      refine tsum_congr fun r => congrArg _ ?_
      by_cases hr : r.val < m <;> simp [hr]
    rw [hnone, unifFin_lt_prob m d hm, ENNReal.toNNReal_coe]
  have h3 : Game.succProbability (typedPushGame (tailSharpSystem m d) aux 3) =
      (m : ℝ≥0) / (d + 1 : ℝ≥0) := by
    rw [Game.succProbability, typedPushGame, eval_exec, eval_run_tailSharp_three, PMF.map_bind]
    simp only [PMF.pure_map, Option.getD_some]
    rw [unifFin_lt_prob m d hm, ENNReal.toNNReal_coe]
  refine ⟨h1, hto, ?_⟩
  rw [h1, Game.advantage_pure_false_left, h3]

example :
    ((1 : ℝ≥0) / 2 < 1) ∧
    Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux _ => typedPushGame (tailSharpSystem 1 1) aux 3)
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) ∧
    Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
      (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) ∧
    ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 1))
        (fun aux n => typedPushGame (tailSharpSystem 1 1) aux (3 * n))
        (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 4) ∧
    ¬ Game.IndistinguishableWithin (typedPushGame (tailSharpSystem 1 0))
        (fun aux n => typedPushGame (tailSharpSystem 1 0) aux (3 * n))
        (fun n (_ : Unit) _ => n = 1) (fun _ _ => 3 / 4) := by
  have hTail : Game.SuccWithin (typedPushTimeoutGame (tailSharpSystem 1 1))
      (fun n (_ : Unit) _ => n = 1) (fun _ _ => 1 / 2) := by
    rintro n _ aux rfl
    rw [(tailSharp_timeout_and_adv 1 1 (by omega) aux).2.1]
    norm_num
  let selfSim : BurstSim (tailSharpSystem 1 1) (tailSharpSystem 1 1) 3 :=
    { Rel := Eq
      output_eq := fun h => h ▸ rfl
      step_match := fun {x₁ x₂} hrel _ => by
        subst hrel
        exact BurstSim.step_of_eq (by omega : 1 ≤ 3) Eq
          ((step (tailSharpSystem 1 1) x₁.1 x₁.2).eval.map fun x => (x, x))
          (fun y hy => by
            simp only [PMF.mem_support_map_iff] at hy
            rcases hy with ⟨z, _, rfl⟩
            rfl)
          ((PMF.map_comp _ _ _).trans (PMF.map_id _))
          ((PMF.map_comp _ _ _).trans (PMF.map_id _)) }
  have hInit : ∀ aux, ∃ μ₀ : PMF (SystemState (tailSharpSystem 1 1) ×
        SystemState (tailSharpSystem 1 1)),
      (∀ st ∈ μ₀.support, selfSim.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (tailSharpSystem 1 1)).eval ∧
      μ₀.map Prod.snd = (initSystem (tailSharpSystem 1 1)).eval := fun aux =>
    ⟨(initSystem (tailSharpSystem 1 1)).eval.map fun s => (s, s),
      fun st hst => by
        simp only [PMF.mem_support_map_iff] at hst
        rcases hst with ⟨s, _, rfl⟩
        rfl,
      (PMF.map_comp _ _ _).trans (PMF.map_id _),
      (PMF.map_comp _ _ _).trans (PMF.map_id _)⟩
  refine ⟨by norm_num,
    typedPush_fuel_indistinguishableWithin (tailSharpSystem 1 1) (fun _ => 3)
      (fun n _ _ hn => by omega) hTail,
    typedPush_burstSim_indistinguishableWithin selfSim (fun _ _ aux _ => hInit aux) hTail, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) rfl ?_
    rw [Nat.mul_one, (tailSharp_timeout_and_adv 1 1 (by omega) []).2.2]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 1 () ([] : List Bool) rfl ?_
    rw [Nat.mul_one, (tailSharp_timeout_and_adv 1 0 (by omega) []).2.2]
    norm_num

private def echoProto : UC.Protocol 1 Bool Bool Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun | .inl (_, x) => return some x | .inr q => return q }

private def altEchoProto : UC.Protocol 1 Bool Bool Bool Bool := fun _ _ =>
  { State := Bool
    init := pure false
    handle := fun | .inl (_, x) => return some x | .inr q => do modify Bool.not; return q }

private def constProto (b : Bool) : UC.Protocol 1 Bool Bool Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun | .inl _ => return some b | .inr _ => return b }

private def pingAdv : UC.ExecAdversary 1 Bool Bool Bool Bool Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q s => (fun _ => (q, s)) <$> ProbOracleComp.query (.inr q) }

private theorem pingAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) : (pingAdv κ C).IsBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure () 1, fun q _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q)))⟩

private def echoProbeEnv : UC.Environment 1 Bool Bool Bool Bool := fun _ _ => do
  let o ← queryParty 0 true
  return o == some true

private theorem echoProbe_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (echoProbeEnv κ z) 1 :=
  ((OracleComp.IsCostBounded.query (cost := fun q => Sum.elim (fun _ => 0) (fun _ => 1) q)
    (spec := probOracleSpec (execSpec 1 Bool Bool Bool Bool))
    (Sum.inr (Sum.inl (0, true)))).bind fun o =>
      OracleComp.IsCostBounded.pure (o == some true) 0).mono (by simp)

private def coinQueryEnv : UC.Environment 1 Bool Bool Bool Bool := fun _ _ => do
  let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let o ← queryParty 0 true
  return o == some true

private theorem coinQueryEnv_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (coinQueryEnv κ z) 1 := by
  have h1 := ProbOracleComp.IsQueryBounded.sample
    (spec := execSpec 1 Bool Bool Bool Bool) (ProbComp.unifFin 1)
  refine (h1.bind fun _ => ?_).mono (Nat.zero_add 1).le
  exact echoProbe_extBounded κ z

private theorem coinQueryEnv_not_withinCalls_one (κ : ℕ) :
    ¬ ucWithinCalls κ 1 ⟨∅, coinQueryEnv, []⟩ := by
  intro h
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 ⟨0, by omega⟩
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
  omega

private theorem eval_exec_probe {P : UC.Protocol 1 Bool Bool Bool Bool} {κ : ℕ}
    {sP : (P κ ∅).State} {out : Bool}
    (hinit : (P κ ∅).init = pure sP)
    (hhandle : (P κ ∅).handle (.inl (0, true)) sP = pure (some out, sP)) :
    (UC.exec P pingAdv ∅ echoProbeEnv κ []).eval = PMF.pure out := by
  let M := execMachine P pingAdv κ ∅
  let s₀ : M.State := ((), sP)
  have hMinit : M.init.eval = PMF.pure s₀ := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, liftAdversary, Machine.liftRight,
      pingAdv, s₀]
    rw [hinit]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hrun : M.runFrom (echoProbeEnv κ []) s₀ = pure (out, s₀) := by
    change M.runFrom (ProbOracleComp.query (.inl (0, true)) >>= fun o =>
      pure (o == some true)) s₀ = pure (out, s₀)
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
    change (do
      let x ← (fun (p : Option Bool × (P κ ∅).State) => (p.1, ((), p.2))) <$>
        ((P κ ∅).handle (.inl (0, true)) sP)
      M.runFrom (pure (x.1 == some true)) x.2) = pure (out, s₀)
    rw [hhandle]
    simp only [map_pure, pure_bind]
    cases out <;> rfl
  rw [UC.exec]
  change (M.run (echoProbeEnv κ [])).eval = PMF.pure out
  rw [Machine.eval_run_eq_bind_closeEval, hMinit, PMF.pure_bind, hrun, Machine.closeEval_pure,
    PMF.pure_map]

private theorem echo_altEcho_dummy_indist {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool) (UC.RoutedNetR Bool Bool) → Prop) :
    Game.IndistinguishableWithin (ucDummyGame echoProto)
      (ucGame altEchoProto (UC.dummyAdversary 1 _ _)) Within (fun _ _ => 0) := by
  intro κ _ test _
  let P₁ := corruptRouter test.corrupted (echoProto κ test.corrupted)
  let P₂ := corruptRouter test.corrupted (altEchoProto κ test.corrupted)
  have hstep :
      ∀ (q : (Fin 1 × Bool) ⊕ UC.RoutedNetQ 1 Bool Bool) (s₁ : Unit) (s₂ : Bool)
        (k₁ : (protocolSpec 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool)
            (UC.RoutedNetR Bool Bool)) q × Unit → ProbOracleComp OracleSpec.empty Bool)
        (k₂ : (protocolSpec 1 Bool Bool (UC.RoutedNetQ 1 Bool Bool)
            (UC.RoutedNetR Bool Bool)) q × Bool → ProbOracleComp OracleSpec.empty Bool),
        True → True → (∀ r s₁' s₂', True → k₁ (r, s₁') = k₂ (r, s₂')) →
        ((P₁.handle q).run s₁ >>= k₁) = ((P₂.handle q).run s₂ >>= k₂) := by
    intro q s₁ s₂ k₁ k₂ _ _ hk
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | b⟩
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      by_cases hi : i ∈ test.corrupted <;> simp only [hi, ↓reduceIte]
      · rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk none s₁ s₂ trivial
      · rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk (some x) s₁ s₂ trivial
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      by_cases hi : i ∈ test.corrupted <;> simp only [hi, ↓reduceIte]
      · rw [StateT.run_map, StateT.run_map, StateT.run_pure, StateT.run_pure, map_pure, map_pure,
          pure_bind, pure_bind]
        exact hk (Sum.inl (some x)) s₁ s₂ trivial
      · rw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact hk (Sum.inl none) s₁ s₂ trivial
    · dsimp only [P₁, P₂, corruptRouter, routeNet, echoProto, altEchoProto]
      rw [StateT.run_map, StateT.run_map, StateT.run_pure, StateT.run_bind,
        show (modify Bool.not : StateT Bool (ProbOracleComp OracleSpec.empty) Unit).run s₂ =
          pure ((), !s₂) from rfl,
        pure_bind, StateT.run_pure, map_pure, map_pure, pure_bind, pure_bind]
      exact hk (Sum.inr b) s₁ (!s₂) trivial
  let s₁₀ : P₁.State := ()
  let s₂₀ : P₂.State := false
  have hcl := congrArg Machine.closeEval (Machine.runFrom_intertwine P₁ P₂ (fun _ => True)
    (fun _ _ => True) (test.env κ test.aux)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s₁₀ s₂₀ trivial (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl) hstep)
  simp only [bind_pure_comp, Machine.closeEval_map] at hcl
  have heval : (UC.exec echoProto (dummyAdversary 1 _ _) test.corrupted test.env κ test.aux).eval =
      (UC.exec altEchoProto (dummyAdversary 1 _ _) test.corrupted test.env κ test.aux).eval := by
    simp only [UC.exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    change P₁.init.eval.bind (fun s => (Machine.closeEval (P₁.runFrom (test.env κ test.aux) s)).map
        Prod.fst) =
      P₂.init.eval.bind (fun s => (Machine.closeEval (P₂.runFrom (test.env κ test.aux) s)).map
        Prod.fst)
    rw [show P₁.init.eval = PMF.pure s₁₀ from ProbComp.eval_pure s₁₀,
      show P₂.init.eval = PMF.pure s₂₀ from ProbComp.eval_pure s₂₀,
      PMF.pure_bind, PMF.pure_bind]
    exact hcl
  rw [ucDummyGame, ucGame, ucGame, heval, Game.advantage_self]

example :
    (∀ κ C, ((UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) κ C).IsBounded
        (ucCompSimBound 1 1)) ∧
    Game.IndistinguishableWithin
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 25))
      (ucTypedPushGame altEchoProto (UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) (fun _ _ => 25))
      (fun κ (qZ : ℕ) test => qZ ≤ 3 ∧ ucWithinCalls κ qZ test)
      (fun _ qZ => (ucAbsorbBound qZ 1 : ℝ≥0) / 100) ∧
    Game.IndistinguishableWithin
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 5))
      (ucTypedPushGame altEchoProto (UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) (fun _ _ => 9))
      (fun κ (qZ : ℕ) test =>
        test.corrupted = ∅ ∧ qZ ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ)
      (fun _ _ => 0) ∧
    ¬ ucWithinCalls 0 1 ⟨∅, coinQueryEnv, []⟩ ∧
    Game.advantage
      (ucTypedPushGame echoProto pingAdv (fun _ _ => 5) ⟨∅, coinQueryEnv, []⟩ 0)
      (ucGame echoProto pingAdv ⟨∅, coinQueryEnv, []⟩ 0) = 0 ∧
    ucTypedPushGame echoProto pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 = PMF.pure true ∧
    Game.advantage
      (ucTypedPushGame (constProto true) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0)
      (ucTypedPushGame (constProto false) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0) = 1 := by
  have hcomp := ucTypedPushGame_compSim_indistinguishableWithin
    (fun _ _ => Machine.isBounded_id _)
    ((echo_altEcho_dummy_indist ucWithinCalls).mono
      (ε₂ := fun _ (qZ : ℕ) => (qZ : ℝ≥0) / 100) fun _ _ => zero_le)
    pingAdv pingAdv_isBounded
    (Within := fun κ (qZ : ℕ) test => qZ ≤ 3 ∧ ucWithinCalls κ qZ test)
    (bZ := fun _ qZ => qZ) (fuel₁ := fun _ _ => 25) (fuel₂ := fun _ _ => 25)
    (fun _ _ _ h => h.2)
    (fun _ _ _ ⟨hq, _⟩ => by simp [ucPullBridgeFuel]; omega)
    (fun _ _ _ ⟨hq, _⟩ => by simp [ucCompSimBound, ucPullBridgeFuel]; omega)
  have hAext : ∀ κ C q s,
      ProbOracleComp.IsQueryBounded (((pingAdv κ C).handle q).run s) 1 := fun κ C q s =>
    ((pingAdv_isBounded κ C).2 q s).of_le fun q' => by cases q' <;> simp
  have hSext : ∀ κ C q s,
      ProbOracleComp.IsQueryBounded
        ((((UC.compSim (UC.dummyAdversary 1 _ _) pingAdv) κ C).handle q).run s) 3 :=
    fun κ C q s => ((hcomp.1 κ C).2 q s).of_le fun q' => by cases q' <;> simp
  let WithinExt : ℕ → ℕ → UCTest 1 Bool Bool Bool Bool → Prop := fun κ qZ test =>
    test.corrupted = ∅ ∧ qZ ≤ 1 ∧ ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ
  have hdirect := ucTypedPushGame_indistinguishableWithin
    (compSim_indistinguishableWithin_of_transfer (WithinOut := WithinExt)
      (WithinSub := fun _ (_ : Unit) _ => True) (mapRes := fun _ _ => ()) pingAdv
      (fun _ _ _ _ => trivial) (echo_altEcho_dummy_indist _))
    (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 9)
    (fun κ qZ test ⟨_, hq, hZ⟩ =>
      ⟨qZ, 1, hZ, hAext κ test.corrupted, by simp [ucPullBridgeFuel]; omega⟩)
    (fun κ qZ test ⟨_, hq, hZ⟩ =>
      ⟨qZ, 3, hZ, hSext κ test.corrupted, by simp [ucPullBridgeFuel]; omega⟩)
  have hbridge := ucTypedPushGame_indistinguishableWithin_ucGame echoProto pingAdv (fun _ _ => 5)
    (Within := WithinExt) fun κ qZ test ⟨_, hq, hZ⟩ =>
      ⟨qZ, 1, hZ, hAext κ test.corrupted, by simp [ucPullBridgeFuel]; omega⟩
  have heq : ucTypedPushGame echoProto pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame echoProto pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame echoProto pingAdv (fun _ _ => 5)
      (echoProbe_extBounded 0 []) (hAext 0 ∅) (by simp [ucPullBridgeFuel])
  have ht : ucTypedPushGame (constProto true) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame (constProto true) pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame (constProto true) pingAdv (fun _ _ => 5)
      (echoProbe_extBounded 0 []) (hAext 0 ∅) (by simp [ucPullBridgeFuel])
  have hf : ucTypedPushGame (constProto false) pingAdv (fun _ _ => 5) ⟨∅, echoProbeEnv, []⟩ 0 =
      ucGame (constProto false) pingAdv ⟨∅, echoProbeEnv, []⟩ 0 :=
    ucTypedPushGame_eq_ucGame (constProto false) pingAdv (fun _ _ => 5)
      (echoProbe_extBounded 0 []) (hAext 0 ∅) (by simp [ucPullBridgeFuel])
  refine ⟨hcomp.1, hcomp.2, hdirect, coinQueryEnv_not_withinCalls_one 0,
    nonpos_iff_eq_zero.mp (hbridge 0 1 ⟨∅, coinQueryEnv, []⟩
      ⟨rfl, le_rfl, coinQueryEnv_extBounded 0 []⟩),
    heq.trans (eval_exec_probe (P := echoProto) rfl rfl), ?_⟩
  rw [ht, hf, ucGame, ucGame, eval_exec_probe (P := constProto true) rfl rfl,
    eval_exec_probe (P := constProto false) rfl rfl]
  simp [Game.advantage_pure_false, Game.succProbability]

end ConcreteTypedPushTests

end CslibFrontierTests.Crypto.UCTypedPushSimulation

namespace CslibFrontierTests.Crypto.UCTypedPushCompose

open Cslib
open Cslib.Probability
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped ENNReal NNReal

private theorem fairCoin_apply (b : Bool) :
    ((ProbComp.unifFin 1).eval.map fun r => decide (r.val = 0)) b = (2 : ℝ≥0∞)⁻¹ := by
  rw [ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  cases b <;> simp [PMF.uniformOfFintype_apply]

private theorem fairCoin_some_apply (b : Bool) :
    ((ProbComp.unifFin 1).eval.map fun r => some (decide (r.val = 0))) (some b) = (2 : ℝ≥0∞)⁻¹ := by
  rw [ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  cases b <;> simp [PMF.uniformOfFintype_apply]

/-! ### Part 1: 3-system counterexample to structural `BurstSim` transitivity & `StepBurstSim` -/

private abbrev ceSig : PortSig :=
  ⟨Unit, fun _ => Unit, Unit, fun _ => Unit⟩

private abbrev ceWiring : Wiring ceSig (fun i : Empty => i.elim) where
  fromEnv _ := .toEnv ()
  fromNode i := i.elim

private abbrev ceSys₁ : TypedSystem ceSig (fun i : Empty => i.elim) where
  env :=
    { State := Option Bool
      init := pure none
      handle := fun _ s =>
        match s with
        | none => do
          let r ← ProbComp.unifFin 1
          return (.emit () (), some (decide (r.val = 0)))
        | some b => pure (.decide b, some b) }
  comp i := i.elim
  wiring := ceWiring

private abbrev ceSys₂ : TypedSystem ceSig (fun i : Empty => i.elim) where
  env :=
    { State := Bool ⊕ Bool
      init := pure (.inl false)
      handle := fun _ s =>
        match s with
        | .inl false => pure (.emit () (), .inl true)
        | .inl true => do
          let r ← ProbComp.unifFin 1
          return (.decide (decide (r.val = 0)), .inl true)
        | .inr b => pure (.decide b, .inr b) }
  comp i := i.elim
  wiring := ceWiring

private abbrev ceSys₃ : TypedSystem ceSig (fun i : Empty => i.elim) where
  env :=
    { State := Bool
      init := pure false
      handle := fun _ s =>
        match s with
        | false => pure (.emit () (), true)
        | true => do
          let r ← ProbComp.unifFin 1
          return (.decide (decide (r.val = 0)), true) }
  comp i := i.elim
  wiring := ceWiring

private theorem ceSys₃_runFrom_true (m : ℕ) (ts : SchedulerState ceSig (fun i : Empty => i.elim))
    (st : SystemState ceSys₃) (ho : ts.output = none) (hs : st.env = true) :
    ((runFrom ceSys₃ (m + 1) ts st).eval.map (·.1.output)) =
      (ProbComp.unifFin 1).eval.map fun r => some (decide (r.val = 0)) := by
  cases ht : ts.token with
  | node i _ => exact i.elim
  | env d =>
    rw [runFrom_succ_env ceSys₃ m ho ht st]
    have hhd : ceSys₃.env.handle d st.env =
        (ProbComp.unifFin 1 >>= fun r => pure (.decide (decide (r.val = 0)), true)) := by
      simp [ceSys₃, hs]
    rw [hhd, bind_assoc, ProbComp.eval_bind, PMF.map_bind, ← PMF.bind_pure_comp]
    refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
    rw [pure_bind, runFrom_of_output_isSome ceSys₃ m rfl]
    simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepEnv_decide, Function.comp_apply]

private theorem ceSys₃_runFrom_le_half (m : ℕ) (ts : SchedulerState ceSig (fun i : Empty => i.elim))
    (st : SystemState ceSys₃) (ho : ts.output = none) (b : Bool) :
    ((runFrom ceSys₃ m ts st).eval.map (·.1.output)) (some b) ≤ (2 : ℝ≥0∞)⁻¹ := by
  cases m with
  | zero =>
    simp [runFrom_zero, PMF.pure_map, ho]
  | succ m' =>
    cases hs : st.env with
    | true =>
      rw [ceSys₃_runFrom_true m' ts st ho hs, fairCoin_some_apply]
    | false =>
      cases ht : ts.token with
      | node i _ => exact i.elim
      | env d =>
        have hhd : ceSys₃.env.handle d st.env = pure (.emit () (), true) := by simp [ceSys₃, hs]
        rw [runFrom_succ_env_of_pure ceSys₃ m' ho ht hhd]
        cases m' with
        | zero => simp [runFrom_zero, PMF.pure_map, SchedulerState.stepEnv_emit, ho]
        | succ m'' =>
          rw [ceSys₃_runFrom_true m'' _ _ (by simp [SchedulerState.stepEnv_emit, ho]) rfl,
            fairCoin_some_apply]

private theorem ceSys₂_runFrom_inl_false (m : ℕ)
    (ts : SchedulerState ceSig (fun i : Empty => i.elim))
    (st : SystemState ceSys₂) (ho : ts.output = none) (hs : st.env = .inl false) :
    ((runFrom ceSys₂ (m + 1) ts st).eval.map (·.1.output)) =
      if m = 0 then PMF.pure none
      else (ProbComp.unifFin 1).eval.map fun r => some (decide (r.val = 0)) := by
  cases ht : ts.token with
  | node i _ => exact i.elim
  | env d =>
    have hhd : ceSys₂.env.handle d st.env = pure (.emit () (), .inl true) := by simp [ceSys₂, hs]
    rw [runFrom_succ_env_of_pure ceSys₂ m ho ht hhd]
    cases m with
    | zero => simp [runFrom_zero, PMF.pure_map, SchedulerState.stepEnv_emit, ho]
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [runFrom_succ_env ceSys₂ m' (by simp [SchedulerState.stepEnv_emit, ho]) rfl]
      have hhd₂ : ceSys₂.env.handle (.deliver ⟨(), ()⟩) (.inl true) =
          (ProbComp.unifFin 1 >>= fun r => pure (.decide (decide (r.val = 0)), .inl true)) := rfl
      rw [hhd₂, bind_assoc, ProbComp.eval_bind, PMF.map_bind, ← PMF.bind_pure_comp]
      refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
      rw [pure_bind, runFrom_of_output_isSome ceSys₂ m' rfl]
      simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepEnv_decide,
        Function.comp_apply]

private def ceRel₁₂ (x₁ : SysCfg ceSys₁) (x₂ : SysCfg ceSys₂) : Prop :=
  x₁.1.output = x₂.1.output ∧
    (x₁.1.output = none →
      (x₁.2.env = none ∧ x₂.2.env = .inl false) ∨
      ∃ b, x₁.2.env = some b ∧ x₂.2.env = .inr b)

private theorem ceBurstSim₁₂_none_step {x₁ : SysCfg ceSys₁} {x₂ : SysCfg ceSys₂}
    (ho₁ : x₁.1.output = none) (ho₂ : x₂.1.output = none)
    (hs₁ : x₁.2.env = none) (hs₂ : x₂.2.env = .inl false) :
    BurstStepMatch 1 ceRel₁₂ x₁ x₂ := by
  cases ht₁ : x₁.1.token with
  | node i _ => exact i.elim
  | env d₁ =>
    let mk₁ : Fin 2 → SysCfg ceSys₁ := fun r =>
      (x₁.1.stepEnv ceWiring (.emit () ()), { x₁.2 with env := some (decide (r.val = 0)) })
    let mk₂ : Fin 2 → SysCfg ceSys₂ := fun r =>
      (x₂.1.stepEnv ceWiring (.emit () ()), { x₂.2 with env := .inr (decide (r.val = 0)) })
    let μ := (ProbComp.unifFin 1).eval.map fun r => (mk₁ r, mk₂ r)
    have hEq : ∀ m ≥ 1, ((μ.map Prod.snd).bind fun y =>
          (runFrom ceSys₂ (m - 1) y.1 y.2).eval.map (·.1.output)) =
        ((runFrom ceSys₂ m x₂.1 x₂.2).eval.map (·.1.output)) := fun m hm => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ceSys₂_runFrom_inl_false m' x₂.1 x₂.2 ho₂ hs₂, PMF.map_comp, PMF.bind_map]
      cases m' with
      | zero =>
        simp only [Nat.add_sub_cancel, ↓reduceIte, Function.comp_def, runFrom_zero,
          ProbComp.eval_pure, PMF.pure_map, mk₂, SchedulerState.stepEnv_emit, ho₂]
        exact PMF.bind_const _ _
      | succ m'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Function.comp_def,
          ← PMF.bind_pure_comp]
        refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
        have hhd : ceSys₂.env.handle (.deliver ⟨(), ()⟩) (.inr (decide (r.val = 0))) =
            pure (.decide (decide (r.val = 0)), .inr (decide (r.val = 0))) := rfl
        rw [runFrom_succ_env_of_pure ceSys₂ m'' (by simp [mk₂, SchedulerState.stepEnv_emit, ho₂])
            rfl hhd,
          runFrom_of_output_isSome ceSys₂ m'' rfl]
        simp only [ProbComp.eval_pure, PMF.pure_bind, SchedulerState.stepEnv_decide]
    refine ⟨μ, fun y hy => ?_, ?_, fun m hm c => (congrArg (· (some c)) (hEq m hm)).le,
      fun m hm c => (congrArg (· (some c)) (hEq m hm).symm).le⟩
    · simp only [μ, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, _, rfl⟩
      exact ⟨ho₁.trans ho₂.symm, fun _ => Or.inr ⟨decide (r.val = 0), rfl, rfl⟩⟩
    · rw [step_env ceSys₁ ho₁ ht₁ x₁.2]
      have hhd : ceSys₁.env.handle d₁ x₁.2.env =
          (ProbComp.unifFin 1 >>= fun r => pure (.emit () (), some (decide (r.val = 0)))) := by
        simp [ceSys₁, hs₁]
      rw [hhd, bind_assoc, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
      simp only [mk₁, pure_bind, ProbComp.eval_pure, Function.comp_apply]

private def ceBurstSim₁₂ : BurstSim ceSys₁ ceSys₂ 1 where
  Rel := ceRel₁₂
  output_eq h := h.1
  step_match {x₁ x₂} h ho₁ := by
    have ho₂ : x₂.1.output = none := h.1.symm.trans ho₁
    rcases h.2 ho₁ with ⟨hs₁, hs₂⟩ | ⟨b, hs₁, hs₂⟩
    · exact ceBurstSim₁₂_none_step ho₁ ho₂ hs₁ hs₂
    · cases ht₁ : x₁.1.token with
      | node i _ => exact i.elim
      | env d₁ =>
        cases ht₂ : x₂.1.token with
        | node i _ => exact i.elim
        | env d₂ =>
          let y₁ : SysCfg ceSys₁ := (x₁.1.stepEnv ceWiring (.decide b), { x₁.2 with env := some b })
          let y₂ : SysCfg ceSys₂ := (x₂.1.stepEnv ceWiring (.decide b), { x₂.2 with env := .inr b })
          refine BurstSim.step_of_eq le_rfl ceRel₁₂ (PMF.pure (y₁, y₂)) (fun y hy => ?_) ?_ ?_
          · rw [PMF.mem_support_pure_iff] at hy
            subst hy
            exact ⟨rfl, fun h => nomatch h⟩
          · rw [PMF.pure_map, step_env ceSys₁ ho₁ ht₁ x₁.2]
            simp [ceSys₁, hs₁, y₁]
          · rw [PMF.pure_map, step_env ceSys₂ ho₂ ht₂ x₂.2]
            simp [ceSys₂, hs₂, y₂]

private def ceRel₂₃ (x₂ : SysCfg ceSys₂) (x₃ : SysCfg ceSys₃) : Prop :=
  x₂.1.output = x₃.1.output ∧
    (x₂.1.output = none → ∃ s : Bool, x₂.2.env = .inl s ∧ x₃.2.env = s)

private def ceStepBurstSim₂₃ : StepBurstSim ceSys₂ ceSys₃ 1 where
  Rel := ceRel₂₃
  output_eq h := h.1
  step_match {x₂ x₃} h ho₂ := by
    have ho₃ : x₃.1.output = none := h.1.symm.trans ho₂
    rcases h.2 ho₂ with ⟨s, hs₂, hs₃⟩
    cases ht₂ : x₂.1.token with
    | node i _ => exact i.elim
    | env d₂ =>
      cases ht₃ : x₃.1.token with
      | node i _ => exact i.elim
      | env d₃ =>
        cases s with
        | false =>
          let y₂ : SysCfg ceSys₂ :=
            (x₂.1.stepEnv ceWiring (.emit () ()), { x₂.2 with env := .inl true })
          let y₃ : SysCfg ceSys₃ := (x₃.1.stepEnv ceWiring (.emit () ()), { x₃.2 with env := true })
          refine ⟨PMF.pure (y₂, y₃), fun y hy => ?_, ?_, ?_⟩
          · rw [PMF.mem_support_pure_iff] at hy
            subst hy
            exact ⟨ho₂.trans ho₃.symm, fun _ => ⟨true, rfl, rfl⟩⟩
          · rw [PMF.pure_map, step_env ceSys₂ ho₂ ht₂ x₂.2]
            simp [ceSys₂, hs₂, y₂]
          · have hs3 : (step ceSys₃ x₃.1 x₃.2).eval = PMF.pure y₃ := by
              rw [step_env ceSys₃ ho₃ ht₃ x₃.2]
              simp [ceSys₃, hs₃, y₃]
            rw [PMF.pure_map, ← hs3]
            exact RunsWithin.one le_rfl x₃
        | true =>
          let mk₂ : Fin 2 → SysCfg ceSys₂ := fun r =>
            (x₂.1.stepEnv ceWiring (.decide (decide (r.val = 0))), { x₂.2 with env := .inl true })
          let mk₃ : Fin 2 → SysCfg ceSys₃ := fun r =>
            (x₃.1.stepEnv ceWiring (.decide (decide (r.val = 0))), { x₃.2 with env := true })
          let μ := (ProbComp.unifFin 1).eval.map fun r => (mk₂ r, mk₃ r)
          refine ⟨μ, fun y hy => ?_, ?_, ?_⟩
          · simp only [μ, PMF.mem_support_map_iff] at hy
            rcases hy with ⟨r, _, rfl⟩
            exact ⟨rfl, fun h => nomatch h⟩
          · rw [step_env ceSys₂ ho₂ ht₂ x₂.2]
            have hhd : ceSys₂.env.handle d₂ x₂.2.env =
                (ProbComp.unifFin 1 >>= fun r =>
                  pure (.decide (decide (r.val = 0)), .inl true)) := by
              simp [ceSys₂, hs₂]
            rw [hhd, bind_assoc, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
            refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
            simp only [mk₂, pure_bind, ProbComp.eval_pure, Function.comp_apply]
          · have hs3 : μ.map Prod.snd = (step ceSys₃ x₃.1 x₃.2).eval := by
              rw [step_env ceSys₃ ho₃ ht₃ x₃.2]
              have hhd : ceSys₃.env.handle d₃ x₃.2.env =
                  (ProbComp.unifFin 1 >>= fun r => pure (.decide (decide (r.val = 0)), true)) := by
                simp [ceSys₃, hs₃]
              rw [hhd, bind_assoc, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
              refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
              simp only [mk₃, pure_bind, ProbComp.eval_pure, Function.comp_apply]
            exact hs3 ▸ RunsWithin.one le_rfl x₃

private theorem ceSys₁_ceSys₃_no_burstSim (aux : List Bool) :
    ¬ ∃ (k : ℕ) (bs : BurstSim ceSys₁ ceSys₃ k),
      bs.Rel (SchedulerState.initial aux, ⟨none, fun i => i.elim⟩)
        (SchedulerState.initial aux, ⟨false, fun i => i.elim⟩) := by
  rintro ⟨k, bs, h0⟩
  obtain ⟨μ, hRel, hFst, _, _⟩ := bs.step_match h0 rfl
  let y₁ : SysCfg ceSys₁ :=
    ((SchedulerState.initial aux).stepEnv ceWiring (.emit () ()), ⟨some true, fun i => i.elim⟩)
  have hy₁ : y₁ ∈ (step ceSys₁ (SchedulerState.initial aux)
      ⟨none, fun i => i.elim⟩).eval.support := by
    rw [step_env ceSys₁ rfl rfl]
    dsimp only [ceSys₁]
    rw [bind_assoc, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨0, ?_, by simp [y₁]⟩
    rw [PMF.mem_support_iff, ProbComp.eval_unifFin, PMF.uniformOfFintype_apply]
    simp
  rw [← hFst, PMF.mem_support_map_iff] at hy₁
  rcases hy₁ with ⟨⟨_, y₂⟩, hmem, hEq⟩
  dsimp only at hEq
  subst hEq
  have hrel' : bs.Rel y₁ y₂ := hRel (y₁, y₂) hmem
  have ho₂ : y₂.1.output = none := (bs.output_eq hrel').symm
  have hle : ((runFrom ceSys₁ 1 y₁.1 y₁.2).eval.map (·.1.output)) (some true) ≤
      ((runFrom ceSys₃ (1 * k) y₂.1 y₂.2).eval.map (·.1.output)) (some true) :=
    eval_runFrom_burst_le bs 1 hrel' true
  have hL : ((runFrom ceSys₁ 1 y₁.1 y₁.2).eval.map (·.1.output)) (some true) = 1 := by
    rw [runFrom_succ_env_of_pure ceSys₁ 0 rfl rfl (by rfl), runFrom_zero, ProbComp.eval_pure,
      PMF.pure_map]
    simp [SchedulerState.stepEnv_decide]
  have hcontra : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (hL.symm.trans_le hle).trans (ceSys₃_runFrom_le_half (1 * k) y₂.1 y₂.2 ho₂ true)
  exact not_le_of_gt (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two) hcontra

private theorem ceInit₁₂ (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState ceSys₁ × SystemState ceSys₂),
      (∀ st ∈ μ₀.support, ceBurstSim₁₂.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem ceSys₁).eval ∧ μ₀.map Prod.snd = (initSystem ceSys₂).eval := by
  refine ⟨PMF.pure (⟨none, fun i => i.elim⟩, ⟨.inl false, fun i => i.elim⟩),
    fun st hst => ?_, ?_, ?_⟩
  · rw [PMF.mem_support_pure_iff] at hst
    subst hst
    exact ⟨rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  · rw [PMF.pure_map, eval_initSystem_of_pure ceSys₁ ⟨none, fun i => i.elim⟩ rfl fun i => i.elim]
  · rw [PMF.pure_map, eval_initSystem_of_pure ceSys₂
      ⟨.inl false, fun i => i.elim⟩ rfl fun i => i.elim]

private theorem ceInit₂₃ (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState ceSys₂ × SystemState ceSys₃),
      (∀ st ∈ μ₀.support, ceStepBurstSim₂₃.toBurstSim.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem ceSys₂).eval ∧ μ₀.map Prod.snd = (initSystem ceSys₃).eval := by
  refine ⟨PMF.pure (⟨.inl false, fun i => i.elim⟩, ⟨false, fun i => i.elim⟩),
    fun st hst => ?_, ?_, ?_⟩
  · rw [PMF.mem_support_pure_iff] at hst
    subst hst
    exact ⟨rfl, fun _ => ⟨false, rfl, rfl⟩⟩
  · rw [PMF.pure_map, eval_initSystem_of_pure ceSys₂
      ⟨.inl false, fun i => i.elim⟩ rfl fun i => i.elim]
  · rw [PMF.pure_map, eval_initSystem_of_pure ceSys₃ ⟨false, fun i => i.elim⟩ rfl fun i => i.elim]

private theorem ceSys₁_run_none_zero (aux : List Bool) {n : ℕ} (hn : 2 ≤ n) :
    (run ceSys₁ aux n).eval none = 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have hinit := eval_initSystem_of_pure ceSys₁ ⟨none, fun i => i.elim⟩ rfl fun i => i.elim
  rw [eval_run, hinit, PMF.pure_bind, runFrom_succ_env ceSys₁ (n' + 1) rfl rfl]
  dsimp only [ceSys₁]
  rw [bind_assoc, ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply, tsum_eq_zero_iff]
  intro r
  rw [pure_bind, runFrom_succ_env_of_pure ceSys₁ n' rfl rfl rfl,
    runFrom_of_output_isSome ceSys₁ n' rfl, ProbComp.eval_pure, PMF.pure_map]
  simp [SchedulerState.stepEnv_decide]

example :
    (¬ ∃ (k : ℕ) (bs : BurstSim ceSys₁ ceSys₃ k),
      bs.Rel (SchedulerState.initial [], ⟨none, fun i => i.elim⟩)
        (SchedulerState.initial [], ⟨false, fun i => i.elim⟩)) ∧
    ((run ceSys₁ [] 2).eval (some true) ≤ (run ceSys₃ [] (2 * (1 * 1))).eval (some true)) ∧
    Game.IndistinguishableWithin (typedPushGame ceSys₁)
      (fun aux n => typedPushGame ceSys₃ aux ((1 * 1) * n))
      (fun n (_ : Unit) _ => 2 ≤ n) (fun _ _ => 0) ∧
    (StepBurstSim.trans (StepBurstSim.refl ceSys₂) ceStepBurstSim₂₃).Rel
      (SchedulerState.initial [], ⟨.inl false, fun i => i.elim⟩)
      (SchedulerState.initial [], ⟨false, fun i => i.elim⟩) ∧
    (StepBurstSim.transBurstSim (StepBurstSim.mono (le_refl 1) ceStepBurstSim₂₃)
      (BurstSim.mono (le_refl 1) (BurstSim.refl ceSys₃))).Rel
      (SchedulerState.initial [], ⟨.inl false, fun i => i.elim⟩)
      (SchedulerState.initial [], ⟨false, fun i => i.elim⟩) := by
  have hch := eval_run_burst_le_trans ceBurstSim₁₂ ceStepBurstSim₂₃.toBurstSim []
    (ceInit₁₂ []) (ceInit₂₃ [])
  have hInd := typedPush_burstSim_trans_indistinguishableWithin
    (Within := fun n (_ : Unit) _ => 2 ≤ n) (tail := fun _ _ => 0)
    ceBurstSim₁₂ ceStepBurstSim₂₃.toBurstSim
    (fun _ _ aux _ => ceInit₁₂ aux) (fun _ _ aux _ => ceInit₂₃ aux)
    (fun _ _ aux hn => by
      rw [Game.succProbability, eval_typedPushTimeoutGame_true, ceSys₁_run_none_zero aux hn]
      simp)
  refine ⟨ceSys₁_ceSys₃_no_burstSim [], hch.1 2 true, hInd,
    ⟨_, rfl, rfl, fun _ => ⟨false, rfl, rfl⟩⟩,
    ⟨_, ⟨rfl, fun _ => ⟨false, rfl, rfl⟩⟩, rfl⟩⟩

/-! ### Part 2: Concrete modular plugging, nested composition, and boundary executions -/

private abbrev bitSig : PortSig :=
  ⟨Unit, fun _ => Bool, Unit, fun _ => Bool⟩

private def outerCtx₁ : AmbientContext bitSig (fun _ : Unit => bitSig) bitSig where
  env := EnvComponent.stateless fun
    | .start _ => .emit () true
    | .deliver ⟨(), b⟩ => .decide b
    | .resume => .decide false
  outComp _ := PushComponent.stateless fun ⟨(), b⟩ => .emit () b
  fromEnv _ := .toOuter () ()
  fromOuter _ _ := .toSub ()
  fromSub _ := .toEnv ()

private def midCtx : SubContext bitSig (fun _ : Unit => bitSig) bitSig where
  comp _ := PushComponent.stateless fun ⟨(), b⟩ => .emit () (!b)
  entry _ := .toOuter () ()
  fromNode _ _ := .toSub ()
  fromSub _ := .toEnv ()

private def echoSub : SubSystem bitSig (fun _ : Unit => bitSig) where
  comp _ := PushComponent.stateless fun ⟨(), b⟩ => .emit () b
  entry _ := .toNode () ()
  wiring := { fromSub := fun _ _ => .toEnv () }

private def emptyOutCtx : AmbientContext bitSig (fun i : Empty => i.elim) bitSig where
  env := outerCtx₁.env
  outComp i := i.elim
  fromEnv _ := .toSub ()
  fromOuter i := i.elim
  fromSub _ := .toEnv ()

private def passThroughSub : SubSystem bitSig (fun i : Empty => i.elim) where
  comp i := i.elim
  entry _ := .toEnv ()
  wiring := { fromSub := fun i => i.elim }

private theorem eval_run_outerCtx₁_passThrough_three (aux : List Bool) :
    (run (plugSystem outerCtx₁ passThroughSub) aux 3).eval = PMF.pure (some true) := by
  let st₀ : SystemState (plugSystem outerCtx₁ passThroughSub) :=
    ⟨(), fun | .inl _ => () | .inr i => i.elim⟩
  rw [eval_run, eval_initSystem_of_pure _ st₀ rfl (fun | .inl _ => rfl | .inr i => i.elim),
    PMF.pure_bind,
    runFrom_succ_env_of_pure _ 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure _ 1 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_env_of_pure _ 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

example (aux : List Bool) :
    (run (plugSystem (outerCtx₁.compose midCtx) echoSub) aux 5).eval = PMF.pure (some false) ∧
    (run (plugSystem outerCtx₁ (midCtx.plugSub echoSub)) aux 5).eval = PMF.pure (some false) ∧
    (run (plugSystem emptyOutCtx echoSub) aux 3).eval = PMF.pure (some true) ∧
    (run (plugSystem outerCtx₁ passThroughSub) aux 3).eval = PMF.pure (some true) ∧
    (echoSub.initState.eval = PMF.pure ⟨fun _ => (), ∅⟩) := by
  have hNested :
      (run (plugSystem (outerCtx₁.compose midCtx) echoSub) aux 5).eval = PMF.pure (some false) := by
    let st₀ : SystemState (plugSystem (outerCtx₁.compose midCtx) echoSub) :=
      ⟨(), fun | .inl (.inl _) => () | .inl (.inr _) => () | .inr _ => ()⟩
    rw [eval_run, eval_initSystem_of_pure _ st₀ rfl
        (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl),
      PMF.pure_bind,
      runFrom_succ_env_of_pure _ 4 rfl rfl (by rfl),
      runFrom_succ_node_of_pure _ 3 rfl rfl (Finset.notMem_empty _) (by rfl),
      runFrom_succ_node_of_pure _ 2 rfl rfl (Finset.notMem_empty _) (by rfl),
      runFrom_succ_node_of_pure _ 1 rfl rfl (Finset.notMem_empty _) (by rfl),
      runFrom_succ_env_of_pure _ 0 rfl rfl (by rfl),
      runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hEmptyOut : (run (plugSystem emptyOutCtx echoSub) aux 3).eval = PMF.pure (some true) := by
    let st₀ : SystemState (plugSystem emptyOutCtx echoSub) :=
      ⟨(), fun | .inl i => i.elim | .inr _ => ()⟩
    rw [eval_run, eval_initSystem_of_pure _ st₀ rfl (fun | .inl i => i.elim | .inr _ => rfl),
      PMF.pure_bind,
      runFrom_succ_env_of_pure _ 2 rfl rfl (by rfl),
      runFrom_succ_node_of_pure _ 1 rfl rfl (Finset.notMem_empty _) (by rfl),
      runFrom_succ_env_of_pure _ 0 rfl rfl (by rfl),
      runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hSubInit : echoSub.initState.eval = PMF.pure ⟨fun _ => (), ∅⟩ := by
    simp only [SubSystem.initState, echoSub, PushComponent.stateless, PushComponent.ofPure,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_pure, PMF.pure_bind]
  exact ⟨hNested, (eval_run_plugSystem_compose outerCtx₁ midCtx echoSub aux 5).symm.trans hNested,
    hEmptyOut, eval_run_outerCtx₁_passThrough_three aux, hSubInit⟩

example (aux : List Bool) :
    (RunsAtMost (plugSystem outerCtx₁ echoSub) 2
      (SchedulerState.initial aux, ⟨(), fun | .inl _ => () | .inr _ => ()⟩)
      (PMF.pure (SchedulerState.initial aux, ⟨(), fun | .inl _ => () | .inr _ => ()⟩))) ∧
    (RunsAtMost (plugSystem outerCtx₁ echoSub) 3
      ({ SchedulerState.initial aux with token := .node (.inr ()) ⟨(), true⟩ },
        ⟨(), fun | .inl _ => () | .inr _ => ()⟩)
      ((runSubBurst (plugSystem outerCtx₁ echoSub) Function.Embedding.inr 2
        { SchedulerState.initial aux with token := .node (.inr ()) ⟨(), true⟩ }
        ⟨(), fun | .inl _ => () | .inr _ => ()⟩).eval.map fun r => (r.sched, r.state))) ∧
    (RunsWithin (plugSystem outerCtx₁ echoSub) 1
      ({ SchedulerState.initial aux with
          output := some true, token := .node (.inr ()) ⟨(), true⟩ },
        ⟨(), fun | .inl _ => () | .inr _ => ()⟩)
      ((runSubBurst (plugSystem outerCtx₁ echoSub) Function.Embedding.inr 1
        { SchedulerState.initial aux with
          output := some true, token := .node (.inr ()) ⟨(), true⟩ }
        ⟨(), fun | .inl _ => () | .inr _ => ()⟩).eval.map fun r => (r.sched, r.state))) ∧
    BurstStepMatch 1 (S₁ := plugSystem outerCtx₁ echoSub) Eq
      (SchedulerState.initial aux, ⟨(), fun | .inl _ => () | .inr _ => ()⟩)
      (SchedulerState.initial aux, ⟨(), fun | .inl _ => () | .inr _ => ()⟩) := by
  let cfg : SysCfg (plugSystem outerCtx₁ echoSub) :=
    (SchedulerState.initial aux, ⟨(), fun | .inl _ => () | .inr _ => ()⟩)
  have hRuns : RunsAtMost (plugSystem outerCtx₁ echoSub) 2 cfg (PMF.pure cfg) := by
    have hc := (RunsAtMost.mono (Nat.zero_le 1) (RunsAtMost.pure 0 cfg)).comp
      (cont := PMF.pure) fun y _ => RunsAtMost.pure 1 y
    simpa only [PMF.pure_bind] using hc
  have hSubBurst := runsWithin_runSubBurst (S := plugSystem outerCtx₁ echoSub)
    Function.Embedding.inr (k := 2) (by decide)
    (ts := { SchedulerState.initial aux with token := .node (.inr ()) ⟨(), true⟩ }) (st := cfg.2)
    (i := ()) (inp := ⟨(), true⟩) rfl
  have hSubBurstDec := runsWithin_runSubBurst (S := plugSystem outerCtx₁ echoSub)
    Function.Embedding.inr (k := 1) (le_refl 1)
    (ts := { SchedulerState.initial aux with
      output := some true, token := .node (.inr ()) ⟨(), true⟩ }) (st := cfg.2)
    (i := ()) (inp := ⟨(), true⟩) rfl
  have hSubAtMost := (RunsWithin.mono (k₂ := 3) (by decide) hSubBurst).toRunsAtMost
  have hsnd : (((step _ cfg.1 cfg.2).eval.map fun y => (y, y)).map Prod.snd) =
      (step _ cfg.1 cfg.2).eval := (PMF.map_comp ..).trans (PMF.map_id _)
  have hStepMatch : BurstStepMatch 1 Eq cfg cfg :=
    BurstSim.step_of_runsWithin Eq ((step _ cfg.1 cfg.2).eval.map fun y => (y, y))
      (fun y hy => by
        simp only [PMF.mem_support_map_iff] at hy
        rcases hy with ⟨_, _, rfl⟩
        rfl)
      ((PMF.map_comp ..).trans (PMF.map_id _)) (hsnd.symm ▸ RunsWithin.one le_rfl cfg)
  exact ⟨hRuns, hSubAtMost, hSubBurstDec, hStepMatch⟩

/-! ### Part 3: Concrete `ε = 1 / 2 > 0` context absorption & sharp modular contextual transfer -/

private def zeroSub : SubSystem bitSig (fun _ : Unit => bitSig) where
  comp _ := PushComponent.stateless fun _ => .emit () false
  entry _ := .toNode () ()
  wiring := { fromSub := fun _ _ => .toEnv () }

private def coinSub : SubSystem bitSig (fun _ : Unit => bitSig) where
  comp _ :=
    { State := Unit
      init := pure ()
      handle := fun _ () => do
        let r ← ProbComp.unifFin 1
        return (.emit () (decide (r.val = 0)), ()) }
  entry _ := .toNode () ()
  wiring := { fromSub := fun _ _ => .toEnv () }

private def outerCtx₁_initAbsorb : AbsorbState outerCtx₁ :=
  ⟨(), fun _ => (), ∅⟩

private theorem outerCtx₁_initAbsorb_eval :
    outerCtx₁.initAbsorbState.eval = PMF.pure outerCtx₁_initAbsorb := by
  simp only [AmbientContext.initAbsorbState, outerCtx₁, EnvComponent.stateless, EnvComponent.ofPure,
    PushComponent.stateless, PushComponent.ofPure, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_pi_pure, PMF.pure_bind]
  rfl

private theorem outerCtx₁_outerExits :
    outerCtx₁.OuterExitsWithin (fun ast => ast.outHalted = ∅) 2 := by
  refine ⟨fun ast hast => ?_, fun d ast hh r hr => ?_⟩
  · rw [outerCtx₁_initAbsorb_eval, PMF.mem_support_pure_iff] at hast
    subst hast
    rfl
  · cases d with
    | start aux =>
      have hnot : () ∉ ast.outHalted := hh ▸ Finset.notMem_empty ()
      simp only [AmbientContext.deliveryToken, AmbientContext.runOuterBurst, outerCtx₁,
        EnvComponent.stateless, EnvComponent.ofPure, PushComponent.stateless, PushComponent.ofPure,
        hnot, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ r).mp hr
      exact hh
    | deliver msg =>
      rcases msg with ⟨⟨⟩, b⟩
      simp only [AmbientContext.deliveryToken, AmbientContext.runOuterBurst, outerCtx₁,
        ActiveToken.ofDest, EnvComponent.stateless, EnvComponent.ofPure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ r).mp hr
      trivial
    | resume =>
      simp only [AmbientContext.deliveryToken, AmbientContext.runOuterBurst, outerCtx₁,
        EnvComponent.stateless, EnvComponent.ofPure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ r).mp hr
      trivial

private def OneRoundEnv (n : ℕ) (_ : Unit)
    (envAux : EnvComponent bitSig.dual × List Bool) : Prop :=
  3 ≤ n ∧ ∃ (s₀ s₁ : envAux.1.State) (q : Bool) (f : Bool → Bool),
    envAux.1.init.eval = PMF.pure s₀ ∧
    (envAux.1.handle (.start envAux.2) s₀).eval = PMF.pure (.emit () q, s₁) ∧
    ∀ b, (envAux.1.handle (.deliver ⟨(), b⟩) s₁).eval = PMF.pure (.decide (f b), s₁)

private theorem absorbEnv_handle_start (aux : List Bool) :
    ((outerCtx₁.absorbEnv 2).handle (.start aux) outerCtx₁_initAbsorb).eval =
      PMF.pure (.emit () true, outerCtx₁_initAbsorb) := by
  simp only [AmbientContext.absorbEnv, AmbientContext.deliveryToken, AmbientContext.runOuterBurst,
    outerCtx₁_initAbsorb, outerCtx₁, EnvComponent.stateless, EnvComponent.ofPure,
    PushComponent.stateless, PushComponent.ofPure, Finset.notMem_empty, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, Option.getD_some]

private theorem absorbEnv_handle_deliver (b : Bool) :
    ((outerCtx₁.absorbEnv 2).handle (.deliver ⟨(), b⟩) outerCtx₁_initAbsorb).eval =
      PMF.pure (.decide b, outerCtx₁_initAbsorb) := by
  simp only [AmbientContext.absorbEnv, AmbientContext.deliveryToken, AmbientContext.runOuterBurst,
    outerCtx₁_initAbsorb, outerCtx₁, ActiveToken.ofDest, EnvComponent.stateless,
    EnvComponent.ofPure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    Option.getD_some]

private theorem absorbEnv_in_oneRoundEnv (n : ℕ) (hn : 3 ≤ n) (aux : List Bool) :
    OneRoundEnv n () (outerCtx₁.absorbEnv 2, aux) :=
  ⟨hn, outerCtx₁_initAbsorb, outerCtx₁_initAbsorb, true, id, outerCtx₁_initAbsorb_eval,
    absorbEnv_handle_start aux, absorbEnv_handle_deliver⟩

private theorem eval_run_zeroSub_oneRound {Z : EnvComponent bitSig.dual} {aux : List Bool} {n : ℕ}
    {s₀ s₁ : Z.State} {q : Bool} {f : Bool → Bool} (hn : 3 ≤ n)
    (hinit : Z.init.eval = PMF.pure s₀)
    (hstart : (Z.handle (.start aux) s₀).eval = PMF.pure (.emit () q, s₁))
    (hdeliv : ∀ b, (Z.handle (.deliver ⟨(), b⟩) s₁).eval = PMF.pure (.decide (f b), s₁)) :
    (run (zeroSub.close Z) aux n).eval = PMF.pure (some (f false)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
  have hInitSys : (initSystem (zeroSub.close Z)).eval = PMF.pure ⟨s₀, fun _ => ()⟩ := by
    rw [eval_initSystem]
    dsimp only [zeroSub, SubSystem.close, PushComponent.stateless, PushComponent.ofPure]
    rw [hinit, PMF.pure_bind, ProbComp.eval_pi_pure, PMF.pure_map]
  rw [eval_run, hInitSys, PMF.pure_bind, runFrom_succ_env _ (n' + 2) rfl rfl, ProbComp.eval_bind]
  dsimp only [SubSystem.close]
  rw [hstart, PMF.pure_bind,
    runFrom_succ_node_of_pure _ (n' + 1) rfl rfl (Finset.notMem_empty ()) (by rfl),
    runFrom_succ_env _ n' rfl rfl, ProbComp.eval_bind]
  dsimp only [SubSystem.close, SystemState.updateNode]
  rw [hdeliv false, PMF.pure_bind,
    runFrom_of_output_isSome _ n' rfl, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem eval_run_coinSub_oneRound {Z : EnvComponent bitSig.dual} {aux : List Bool} {n : ℕ}
    {s₀ s₁ : Z.State} {q : Bool} {f : Bool → Bool} (hn : 3 ≤ n)
    (hinit : Z.init.eval = PMF.pure s₀)
    (hstart : (Z.handle (.start aux) s₀).eval = PMF.pure (.emit () q, s₁))
    (hdeliv : ∀ b, (Z.handle (.deliver ⟨(), b⟩) s₁).eval = PMF.pure (.decide (f b), s₁)) :
    (run (coinSub.close Z) aux n).eval =
      (ProbComp.unifFin 1).eval.map fun r => some (f (decide (r.val = 0))) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
  have hInitSys : (initSystem (coinSub.close Z)).eval = PMF.pure ⟨s₀, fun _ => ()⟩ := by
    rw [eval_initSystem]
    dsimp only [coinSub, SubSystem.close]
    rw [hinit, PMF.pure_bind, ProbComp.eval_pi_pure, PMF.pure_map]
  rw [eval_run, hInitSys, PMF.pure_bind, runFrom_succ_env _ (n' + 2) rfl rfl, ProbComp.eval_bind]
  dsimp only [SubSystem.close]
  rw [hstart, PMF.pure_bind, runFrom_succ_node _ (n' + 1) rfl rfl (Finset.notMem_empty ())]
  dsimp only [coinSub]
  rw [bind_assoc, ProbComp.eval_bind, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg (ProbComp.unifFin 1).eval.bind (funext fun r => ?_)
  rw [pure_bind, runFrom_succ_env _ n' rfl rfl, ProbComp.eval_bind]
  dsimp only [SubSystem.close, SystemState.updateNode]
  rw [hdeliv (decide (r.val = 0)), PMF.pure_bind, runFrom_of_output_isSome _ n' rfl]
  simp only [ProbComp.eval_pure, PMF.pure_map, SchedulerState.stepEnv_decide, Function.comp_apply]

private theorem subSystemGame_zero_coin_indist :
    Game.IndistinguishableWithin (subSystemGame zeroSub) (subSystemGame coinSub)
      OneRoundEnv (fun _ _ => 1 / 2) := by
  rintro n _ ⟨Z, aux⟩ ⟨hn, s₀, s₁, q, f, hinit, hstart, hdeliv⟩
  have h0 : subSystemGame zeroSub (Z, aux) n = PMF.pure (f false) := by
    rw [subSystemGame, typedPushGame, eval_exec,
      eval_run_zeroSub_oneRound hn hinit hstart hdeliv, PMF.pure_map]
    rfl
  have h1 : subSystemGame coinSub (Z, aux) n =
      (ProbComp.unifFin 1).eval.map fun r => f (decide (r.val = 0)) := by
    rw [subSystemGame, typedPushGame, eval_exec,
      eval_run_coinSub_oneRound hn hinit hstart hdeliv, PMF.map_comp]
    rfl
  rw [h0, h1]
  cases hf0 : f false <;> cases hf1 : f true
  · have heq : ((ProbComp.unifFin 1).eval.map fun r => f (decide (r.val = 0))) =
        PMF.pure false := by
      have hf : ∀ r : Fin 2, f (decide (r.val = 0)) = false := fun r => by
        cases decide (r.val = 0) <;> simp [hf0, hf1]
      exact (congrArg (PMF.map · _) (funext hf)).trans (PMF.map_const _ _)
    rw [heq, Game.advantage_self]
    exact zero_le
  · have heq : ((ProbComp.unifFin 1).eval.map fun r => f (decide (r.val = 0))) =
        (ProbComp.unifFin 1).eval.map fun r => decide (r.val = 0) := by
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      cases decide (r.val = 0) <;> simp [hf0, hf1]
    rw [heq, Game.advantage_pure_false_left, Game.succProbability, fairCoin_apply true,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  · have heq : ((ProbComp.unifFin 1).eval.map fun r => f (decide (r.val = 0))) =
        (ProbComp.unifFin 1).eval.map fun r => !decide (r.val = 0) := by
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      cases decide (r.val = 0) <;> simp [hf0, hf1]
    rw [heq, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability]
    have hp : ((ProbComp.unifFin 1).eval.map fun r => !decide (r.val = 0)) true = (2 : ℝ≥0∞)⁻¹ := by
      rw [ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
      simp [PMF.uniformOfFintype_apply]
    rw [hp, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  · have heq : ((ProbComp.unifFin 1).eval.map fun r => f (decide (r.val = 0))) = PMF.pure true := by
      have hf : ∀ r : Fin 2, f (decide (r.val = 0)) = true := fun r => by
        cases decide (r.val = 0) <;> simp [hf0, hf1]
      exact (congrArg (PMF.map · _) (funext hf)).trans (PMF.map_const _ _)
    rw [heq, Game.advantage_self]
    exact zero_le

private theorem plugSystem_zero_coin_not_quarter :
    ¬ Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem outerCtx₁ zeroSub) aux (2 * n))
      (fun aux n => typedPushGame (plugSystem outerCtx₁ coinSub) aux (2 * n))
      (fun n (_ : Unit) _ => 3 ≤ n) (fun _ _ => 1 / 4) := by
  refine Game.IndistinguishableWithin.not_of_lt 3 () ([] : List Bool) (le_refl 3) ?_
  have hrun0 := eval_run_zeroSub_oneRound (le_refl 3) outerCtx₁_initAbsorb_eval
    (absorbEnv_handle_start []) absorbEnv_handle_deliver
  have hrun1 := eval_run_coinSub_oneRound (le_refl 3) outerCtx₁_initAbsorb_eval
    (absorbEnv_handle_start []) absorbEnv_handle_deliver
  have hnone0 : (run (zeroSub.close (outerCtx₁.absorbEnv 2)) [] 3).eval none = 0 := by
    rw [hrun0, PMF.pure_apply]
    simp
  have hnone1 : (run (coinSub.close (outerCtx₁.absorbEnv 2)) [] 3).eval none = 0 := by
    rw [hrun1, PMF.map_apply]
    simp
  dsimp only [typedPushGame]
  rw [eval_exec_plugSystem_eq_absorbEnv outerCtx₁ zeroSub outerCtx₁_outerExits [] hnone0 (by omega),
    eval_exec_plugSystem_eq_absorbEnv outerCtx₁ coinSub outerCtx₁_outerExits [] hnone1 (by omega),
    eval_exec, eval_exec, hrun0, hrun1, PMF.pure_map, PMF.map_comp]
  change (1 / 4 : ℝ≥0) < Game.advantage (PMF.pure false)
    ((ProbComp.unifFin 1).eval.map fun r => decide (r.val = 0))
  rw [Game.advantage_pure_false_left, Game.succProbability, fairCoin_apply true,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

example :
    (outerCtx₁.absorbEnv 2).IsBounded 0 ∧
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem outerCtx₁ zeroSub) aux (2 * n))
      (fun aux n => typedPushGame (plugSystem outerCtx₁ coinSub) aux (2 * n))
      (fun n (_ : Unit) _ => 3 ≤ n) (fun _ _ => 1 / 2) ∧
    ¬ Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem outerCtx₁ zeroSub) aux (2 * n))
      (fun aux n => typedPushGame (plugSystem outerCtx₁ coinSub) aux (2 * n))
      (fun n (_ : Unit) _ => 3 ≤ n) (fun _ _ => 1 / 4) := by
  have hBnd : (outerCtx₁.absorbEnv 2).IsBounded 0 := by
    have hE : outerCtx₁.env.IsBounded 0 := EnvComponent.isBounded_ofPure Unit () _
    have hO : ∀ o, (outerCtx₁.outComp o).IsBounded 0 := fun _ =>
      PushComponent.isBounded_ofPure Unit () _
    simpa using isBounded_absorbEnv outerCtx₁ 2 hE hO
  have hnone₀ : ∀ n (_ : Unit) aux, 3 ≤ n →
      (run (zeroSub.close (outerCtx₁.absorbEnv 2)) aux n).eval none = 0 := fun n _ aux hn => by
    rw [eval_run_zeroSub_oneRound hn outerCtx₁_initAbsorb_eval
      (absorbEnv_handle_start aux) absorbEnv_handle_deliver, PMF.pure_apply]
    simp
  have hnone₁ : ∀ n (_ : Unit) aux, 3 ≤ n →
      (run (coinSub.close (outerCtx₁.absorbEnv 2)) aux n).eval none = 0 := fun n _ aux hn => by
    rw [eval_run_coinSub_oneRound hn outerCtx₁_initAbsorb_eval
      (absorbEnv_handle_start aux) absorbEnv_handle_deliver, PMF.map_apply]
    simp
  have hComp := typedPush_plugSystem_indistinguishableWithin_of_sub outerCtx₁ outerCtx₁_outerExits
    subSystemGame_zero_coin_indist (WithinOut := fun n (_ : Unit) _ => 3 ≤ n)
    (mapRes := fun _ _ => ()) (fun n _ aux hn => absorbEnv_in_oneRoundEnv n hn aux)
    (fun n => 2 * n) (fun n => 2 * n) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
    hnone₀ hnone₁
  exact ⟨hBnd, hComp, plugSystem_zero_coin_not_quarter⟩

/-! ### Part 4: Standalone `SubBurstCoupling`, `EntersNode`, and contextual substitution -/

private def twoHopEchoSub : SubSystem bitSig (fun _ : Bool => bitSig) where
  comp _ := PushComponent.stateless fun ⟨(), b⟩ => .emit () b
  entry _ := .toNode false ()
  wiring := { fromSub := fun i _ => if i then .toEnv () else .toNode true () }

private theorem echoSub_entersNode : echoSub.EntersNode :=
  fun _ => ⟨(), (), rfl, rfl⟩

private theorem twoHopEchoSub_entersNode : twoHopEchoSub.EntersNode :=
  fun _ => ⟨false, (), rfl, rfl⟩

private theorem passThroughSub_not_entersNode : ¬ passThroughSub.EntersNode :=
  fun h => (h ()).choose.elim

private theorem passThroughSub_initState_eval :
    passThroughSub.initState.eval = PMF.pure ⟨fun i => i.elim, ∅⟩ := by
  simp only [SubSystem.initState, ProbComp.eval_bind, ProbComp.eval_pure]
  have hpi : ProbComp.eval (OracleComp.pi fun k : Fin (FinEnum.card Empty) =>
      (passThroughSub.comp ((FinEnum.equiv (α := Empty)).symm k)).init) =
      PMF.pure fun k : Fin (FinEnum.card Empty) =>
        ((FinEnum.equiv (α := Empty)).symm k).elim := by
    rw [show (fun k : Fin (FinEnum.card Empty) =>
        (passThroughSub.comp ((FinEnum.equiv (α := Empty)).symm k)).init) =
        (fun k => pure (((FinEnum.equiv (α := Empty)).symm k).elim)) from
      funext fun k => ((FinEnum.equiv (α := Empty)).symm k).elim,
      ProbComp.eval_pi_pure]
  rw [hpi, PMF.pure_bind]
  exact congrArg (fun f => PMF.pure (SubCompState.mk f ∅)) (funext fun i => i.elim)

private theorem echoSub_initState_eval :
    echoSub.initState.eval = PMF.pure ⟨fun _ => (), ∅⟩ := by
  simp only [SubSystem.initState, echoSub, PushComponent.stateless, PushComponent.ofPure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_pure, PMF.pure_bind]

private theorem twoHopEchoSub_initState_eval :
    twoHopEchoSub.initState.eval = PMF.pure ⟨fun _ => (), ∅⟩ := by
  simp only [SubSystem.initState, twoHopEchoSub, PushComponent.stateless, PushComponent.ofPure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_pure, PMF.pure_bind]

private def passEchoCoupling : SubBurstCoupling passThroughSub echoSub 0 1 where
  Rel _ sc₂ := sc₂.halted = ∅
  init_coupling :=
    ⟨PMF.pure (⟨fun i => i.elim, ∅⟩, ⟨fun _ => (), ∅⟩),
      fun _ hp => ((PMF.mem_support_pure_iff ..).mp hp).symm ▸ rfl,
      by rw [PMF.pure_map, passThroughSub_initState_eval],
      by rw [PMF.pure_map, echoSub_initState_eval]⟩
  burst_match {sc₁ sc₂} hh p msg := by
    cases p
    have hnot : () ∉ sc₂.halted := hh ▸ Finset.notMem_empty ()
    let r₁ : StandaloneBurstResult passThroughSub := ⟨0, some (.emit () msg), sc₁⟩
    let r₂ : StandaloneBurstResult echoSub :=
      ⟨1, some (.emit () msg), { sc₂ with node := Function.update sc₂.node () () }⟩
    refine ⟨PMF.pure (r₁, r₂),
      fun _ hr => ((PMF.mem_support_pure_iff ..).mp hr).symm ▸ ⟨rfl, rfl, hh⟩, ?_, ?_⟩
    · rw [PMF.pure_map]
      simp only [SubSystem.runBurst, passThroughSub, ProbComp.eval_pure, r₁]
    · rw [PMF.pure_map]
      simp only [SubSystem.runBurst, SubSystem.runBurstFrom, echoSub, PushComponent.stateless,
        PushComponent.ofPure, hnot, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, r₂]
      rfl

private def echoTwoHopCoupling : SubBurstCoupling echoSub twoHopEchoSub 1 2 where
  Rel sc₁ sc₂ := sc₁.halted = ∅ ∧ sc₂.halted = ∅
  init_coupling :=
    ⟨PMF.pure (⟨fun _ => (), ∅⟩, ⟨fun _ => (), ∅⟩),
      fun _ hp => ((PMF.mem_support_pure_iff ..).mp hp).symm ▸ ⟨rfl, rfl⟩,
      by rw [PMF.pure_map, echoSub_initState_eval],
      by rw [PMF.pure_map, twoHopEchoSub_initState_eval]⟩
  burst_match {sc₁ sc₂} hh p msg := by
    cases p
    have hnot₁ : () ∉ sc₁.halted := hh.1 ▸ Finset.notMem_empty ()
    have hnotF : false ∉ sc₂.halted := hh.2 ▸ Finset.notMem_empty false
    have hnotT : true ∉ sc₂.halted := hh.2 ▸ Finset.notMem_empty true
    let r₁ : StandaloneBurstResult echoSub :=
      ⟨1, some (.emit () msg), { sc₁ with node := Function.update sc₁.node () () }⟩
    let sc₂' : SubCompState twoHopEchoSub.comp :=
      { sc₂ with node := Function.update (Function.update sc₂.node false ()) true () }
    let r₂ : StandaloneBurstResult twoHopEchoSub := ⟨2, some (.emit () msg), sc₂'⟩
    refine ⟨PMF.pure (r₁, r₂),
      fun _ hr => ((PMF.mem_support_pure_iff ..).mp hr).symm ▸ ⟨rfl, rfl, hh⟩, ?_, ?_⟩
    · rw [PMF.pure_map]
      simp only [SubSystem.runBurst, SubSystem.runBurstFrom, echoSub, PushComponent.stateless,
        PushComponent.ofPure, hnot₁, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, r₁]
      rfl
    · rw [PMF.pure_map]
      simp only [SubSystem.runBurst, SubSystem.runBurstFrom, twoHopEchoSub,
        PushComponent.stateless, PushComponent.ofPure, hnotF, hnotT, ↓reduceIte,
        Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, r₂, sc₂']
      rfl

private theorem eval_run_outerCtx₁_echoSub_three (aux : List Bool) :
    (run (plugSystem outerCtx₁ echoSub) aux 3).eval = PMF.pure none := by
  let st₀ : SystemState (plugSystem outerCtx₁ echoSub) := ⟨(), fun | .inl _ => () | .inr _ => ()⟩
  rw [eval_run, eval_initSystem_of_pure _ st₀ rfl (fun | .inl _ => rfl | .inr _ => rfl),
    PMF.pure_bind,
    runFrom_succ_env_of_pure _ 2 rfl rfl (by rfl),
    runFrom_succ_node_of_pure _ 1 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure _ 0 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem eval_run_outerCtx₁_echoSub_four (aux : List Bool) :
    (run (plugSystem outerCtx₁ echoSub) aux 4).eval = PMF.pure (some true) := by
  let st₀ : SystemState (plugSystem outerCtx₁ echoSub) := ⟨(), fun | .inl _ => () | .inr _ => ()⟩
  rw [eval_run, eval_initSystem_of_pure _ st₀ rfl (fun | .inl _ => rfl | .inr _ => rfl),
    PMF.pure_bind,
    runFrom_succ_env_of_pure _ 3 rfl rfl (by rfl),
    runFrom_succ_node_of_pure _ 2 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure _ 1 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_env_of_pure _ 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem eval_run_outerCtx₁_twoHop_five (aux : List Bool) :
    (run (plugSystem outerCtx₁ twoHopEchoSub) aux 5).eval = PMF.pure (some true) := by
  let st₀ : SystemState (plugSystem outerCtx₁ twoHopEchoSub) :=
    ⟨(), fun | .inl _ => () | .inr _ => ()⟩
  rw [eval_run, eval_initSystem_of_pure _ st₀ rfl (fun | .inl _ => rfl | .inr _ => rfl),
    PMF.pure_bind,
    runFrom_succ_env_of_pure _ 4 rfl rfl (by rfl),
    runFrom_succ_node_of_pure _ 3 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure _ 2 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_node_of_pure _ 1 rfl rfl (Finset.notMem_empty _) (by rfl),
    runFrom_succ_env_of_pure _ 0 rfl rfl (by rfl),
    runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

private def echoSelfCoupling : SubBurstCoupling echoSub echoSub 1 1 :=
  SubBurstCoupling.ofSubExitsWithin echoSub 1 (fun sc => sc.halted = ∅) (fun _ _ => rfl)
    fun tok sc hh => (subExitsWithin_iff_support_runBurstFrom echoSub _ 1 tok sc).mpr fun r hr => by
      have hnot : tok.node ∉ sc.halted := hh ▸ Finset.notMem_empty _
      simp only [SubSystem.runBurstFrom, echoSub, PushComponent.stateless, PushComponent.ofPure,
        hnot, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hr
      exact ((PMF.mem_support_pure_iff ..).mp hr).symm ▸ ⟨rfl, hh⟩

example (aux : List Bool) :
    echoSub.EntersNode ∧ twoHopEchoSub.EntersNode ∧ ¬ passThroughSub.EntersNode ∧
    (run (plugSystem outerCtx₁ echoSub) aux 3).eval = PMF.pure none ∧
    (run (plugSystem outerCtx₁ echoSub) aux 6).eval (some true) = 1 ∧
    (run (plugSystem outerCtx₁ twoHopEchoSub) aux 8).eval (some true) = 1 ∧
    (run (plugSystem outerCtx₁ passThroughSub) aux 3).eval =
      (run (plugSystem outerCtx₁ twoHopEchoSub) aux 5).eval ∧
    (exec (plugSystem outerCtx₁ passThroughSub) aux 3).eval =
      (exec (plugSystem outerCtx₁ twoHopEchoSub) aux 5).eval := by
  let passToTwoHop : SubBurstCoupling passThroughSub twoHopEchoSub 0 2 :=
    (passEchoCoupling.mono le_rfl (le_refl 1)).trans echoTwoHopCoupling.symm.symm
  have hEcho6 : (run (plugSystem outerCtx₁ echoSub) aux 6).eval (some true) = 1 := by
    have hle := eval_run_plugSystem_le outerCtx₁ passEchoCoupling aux 3 true
    rw [eval_run_outerCtx₁_passThrough_three, PMF.pure_apply] at hle
    exact le_antisymm (PMF.coe_le_one _ _) (by simpa using hle)
  have hTwo8 : (run (plugSystem outerCtx₁ twoHopEchoSub) aux 8).eval (some true) = 1 := by
    have hle := eval_run_plugSystem_le_of_entersNode outerCtx₁ echoTwoHopCoupling
      echoSub_entersNode aux 4 true
    rw [eval_run_outerCtx₁_echoSub_four, PMF.pure_apply] at hle
    exact le_antisymm (PMF.coe_le_one _ _) (by simpa using hle)
  have hNonePass : (run (plugSystem outerCtx₁ passThroughSub) aux 3).eval none = 0 := by
    rw [eval_run_outerCtx₁_passThrough_three, PMF.pure_apply]
    simp
  have hNoneTwo : (run (plugSystem outerCtx₁ twoHopEchoSub) aux 5).eval none = 0 := by
    rw [eval_run_outerCtx₁_twoHop_five, PMF.pure_apply]
    simp
  exact ⟨echoSub_entersNode, twoHopEchoSub_entersNode, passThroughSub_not_entersNode,
    eval_run_outerCtx₁_echoSub_three aux, hEcho6, hTwo8,
    eval_run_plugSystem_eq_of_none_eq_zero outerCtx₁ passToTwoHop aux hNonePass hNoneTwo,
    eval_exec_plugSystem_eq_of_none_eq_zero outerCtx₁ passToTwoHop aux hNonePass hNoneTwo⟩

example (aux : List Bool) :
    Game.IndistinguishableWithin (typedPushGame (plugSystem outerCtx₁ passThroughSub))
      (fun a n => typedPushGame (plugSystem outerCtx₁ echoSub) a (2 * n))
      (fun n (_ : Unit) _ => n = 3) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (typedPushGame (plugSystem outerCtx₁ echoSub))
      (fun a n => typedPushGame (plugSystem outerCtx₁ twoHopEchoSub) a (2 * n))
      (fun n (_ : Unit) _ => n = 4) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun a _ => typedPushGame (plugSystem outerCtx₁ passThroughSub) a 3)
      (fun a _ => typedPushGame (plugSystem outerCtx₁ twoHopEchoSub) a 5)
      (fun n (_ : Unit) _ => n = 0) (fun _ _ => 0) ∧
    (run (plugSystem outerCtx₁ twoHopEchoSub) aux 8).eval (some true) = 1 ∧
    (runSubBurst (plugSystem outerCtx₁ twoHopEchoSub) Function.Embedding.inr 2
        { SchedulerState.initial aux with token := .node (.inr false) ⟨(), true⟩ }
        ⟨(), fun | .inl _ => () | .inr _ => ()⟩).eval.map
      (fun r => (r.steps, r.sched.token)) = PMF.pure (2, .env (.deliver ⟨(), true⟩)) := by
  let hStep := stepBurstSimPlugSystemOfOne outerCtx₁
    (echoSelfCoupling.trans echoTwoHopCoupling) echoSub_entersNode twoHopEchoSub_entersNode
  have hInit := exists_init_coupling_plugSystem_of_one outerCtx₁
    (echoSelfCoupling.trans echoTwoHopCoupling) echoSub_entersNode twoHopEchoSub_entersNode aux
  have hBurst8 : (run (plugSystem outerCtx₁ twoHopEchoSub) aux 8).eval (some true) = 1 := by
    have hle := (eval_run_burst_le hStep.toBurstSim aux hInit).1 4 true
    rw [eval_run_outerCtx₁_echoSub_four, PMF.pure_apply] at hle
    exact le_antisymm (PMF.coe_le_one _ _) (by simpa using hle)
  have hIndPass := typedPush_plugSystem_indistinguishableWithin outerCtx₁ passEchoCoupling
    (Within := fun n (_ : Unit) _ => n = 3) (tail := fun _ _ => 0)
    fun n _ a hn => by
      subst hn
      rw [Game.succProbability, eval_typedPushTimeoutGame_true,
        eval_run_outerCtx₁_passThrough_three, PMF.pure_apply]
      simp
  have hIndEnter := typedPush_plugSystem_indistinguishableWithin_of_entersNode outerCtx₁
    echoTwoHopCoupling echoSub_entersNode (Within := fun n (_ : Unit) _ => n = 4)
    (tail := fun _ _ => 0) fun n _ a hn => by
      subst hn
      rw [Game.succProbability, eval_typedPushTimeoutGame_true,
        eval_run_outerCtx₁_echoSub_four, PMF.pure_apply]
      simp
  have hIndZero := typedPush_plugSystem_indistinguishableWithin_of_none_eq_zero outerCtx₁
    (passEchoCoupling.trans echoTwoHopCoupling) (fun _ => 3) (fun _ => 5)
    (Within := fun n (_ : Unit) _ => n = 0)
    (fun _ _ a _ => by rw [eval_run_outerCtx₁_passThrough_three, PMF.pure_apply]; simp)
    (fun _ _ a _ => by rw [eval_run_outerCtx₁_twoHop_five, PMF.pure_apply]; simp)
  have hSubBurst : (runSubBurst (plugSystem outerCtx₁ twoHopEchoSub) Function.Embedding.inr 2
        { SchedulerState.initial aux with token := .node (.inr false) ⟨(), true⟩ }
        ⟨(), fun | .inl _ => () | .inr _ => ()⟩).eval.map
      (fun r => (r.steps, r.sched.token)) = PMF.pure (2, .env (.deliver ⟨(), true⟩)) := by
    let ts₀ : SchedulerState bitSig (Sum.elim (fun _ : Unit => bitSig) (fun _ : Bool => bitSig)) :=
      { SchedulerState.initial aux with token := .node (.inr false) ⟨(), true⟩ }
    let st₀ : SystemState (plugSystem outerCtx₁ twoHopEchoSub) :=
      ⟨(), fun | .inl _ => () | .inr _ => ()⟩
    have hRun : (twoHopEchoSub.runBurstFrom 2 ⟨false, ⟨(), true⟩⟩
        (projectSubState Function.Embedding.inr ts₀ st₀)).eval =
        PMF.pure ⟨2, some (.emit () true), { node := fun _ => (), halted := ∅ }⟩ := by
      simp only [SubSystem.runBurstFrom, twoHopEchoSub, projectSubState, ts₀,
        SchedulerState.initial, PushComponent.stateless, PushComponent.ofPure,
        Finset.notMem_empty, Finset.filter_false, ↓reduceIte, Bool.false_eq_true,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hEq := congrArg (PMF.map fun t : ℕ × _ × _ => (t.1, t.2.1))
      (eval_runSubBurst_plugSystem_eq outerCtx₁ twoHopEchoSub 2 ⟨false, ⟨(), true⟩⟩
        (ts := ts₀) (st := st₀) rfl rfl fun r hr => by
          rw [hRun] at hr
          exact ((PMF.mem_support_pure_iff ..).mp hr).symm ▸ rfl)
    exact (PMF.map_comp _ _ _).symm.trans
      (hEq.trans ((congrArg (PMF.map fun t : ℕ × _ × _ => (t.1, t.2.1))
        ((congrArg (PMF.map _) hRun).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)))
  exact ⟨hIndPass, by simpa only [show max 1 2 = 2 from rfl] using hIndEnter,
    hIndZero, hBurst8, hSubBurst⟩

end CslibFrontierTests.Crypto.UCTypedPushCompose
