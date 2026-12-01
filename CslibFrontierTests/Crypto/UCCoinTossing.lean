/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment

/-!
# Module-mode client tests for UC Coin Tossing

Exercises `unifBool`, `fcoin`, `coinTossHybrid`, `coinTossProtocol`, `coinTossSim`, behavioral
scenarios (honest uniformity/agreement, selective delivery and explicit abort by corrupted
committer `0`, non-abortability and forged-bit rejection, `C = {1}` unbiasedness), all realization
theorems, and `compose_trans` via public exports and the shared port/kernel evaluation laws.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCCoinTossing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev CTEnv := Environment 2 CoinTossInput CoinTossOutput
  (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ) (RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev qA := queryAdv (n := 2) (In := CoinTossInput) (Out := CoinTossOutput)
  (AdvQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
  (AdvR := RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev qFcom (bq : CommitmentBackdoor) := qA (.inr (.inr (.inr bq)))
private abbrev qNet (nq : CoinTossNetQ) := qA (.inr (.inl nq))
private abbrev qCom (i : Fin 2) (x : CommitmentInput) := qA (.inr (.inr (.inl (i, x))))

private theorem eval_bind_bool (f : Bool → Bool) :
    (unifBool.eval.bind fun c => PMF.pure (f c)) true =
      (if f false then (2 : ℝ≥0∞)⁻¹ else 0) + (if f true then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.pure_apply, eq_comm (a := true), add_comm]

local macro "run_ideal_step" : tactic =>
  `(tactic| simp only [qFcom, qNet, qCom, qA, queryParty, queryAdv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      coinTossIdealStep_inl, coinTossIdealStep_inr_inr,
      runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inl, runFcoin_q_inr,
      pollFcoin, coinTossSim, simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
      ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, ValComState.applyOpen,
      ValComState.receiverView, ValComState.backdoorView,
      fcoin, StateT.run, ValComState.committed, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map, PMF.pure_bind, PMF.bind_bind, PMF.bind_const,
      PMF.pure_apply_self, Finset.notMem_empty, Finset.mem_singleton, not_false_eq_true,
      ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
      Bool.true_or, Bool.false_or, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
      Bool.not_not, Option.bind_some, Option.getD_some, Option.map_some, Option.isNone_none,
      Option.isNone_some, Option.isSome_some, Option.isSome_none, reduceCtorEq, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, eq_self, ne_eq,
      beq_self_eq_true, bne_self_eq_false, and_self, true_and, and_true, false_and, and_false,
      or_self, true_or, or_true, false_or, or_false, not_true_eq_false, Function.comp_def])

local macro "run_ideal" e:ident : tactic =>
  `(tactic| (rw [eval_exec_fcoin_coinTossSim]; simp only [$e:ident]; run_ideal_step))

-- 1. `unifBool` & `fcoin` non-vacuity, hiding, and budget witnesses.
example : unifBool.IsQueryBounded 1 ∧ unifBool.eval true = (2 : ℝ≥0∞)⁻¹ ∧
    unifBool.eval false = (2 : ℝ≥0∞)⁻¹ ∧ fcoin.toProtocol.PolyBounded 1 ∧
    coinTossHybrid.PolyBounded 3 ∧ coinTossProtocol.PolyBounded 4 ∧
    coinTossSim.PolyBounded 4 ∧
    ∀ κ C, (corruptRouter C (fcoin.toProtocol κ C)).IsBounded 1 :=
  ⟨unifBool_isQueryBounded, eval_unifBool_apply true, eval_unifBool_apply false,
    fcoin_polyBounded, coinTossHybrid_polyBounded, coinTossProtocol_polyBounded,
    coinTossSim_polyBounded, corruptRouter_fcoin_isBounded⟩

private def fcoinStatus (C : Finset (Fin 2)) : ProbComp (Option CoinTossStatus) := do
  let s0 ← fcoin.init 0 C
  let (_, s1) ← (fcoin.onInput 0 .toss).run s0
  let (_, s2) ← (fcoin.onInput 1 .toss).run s1
  return (← (fcoin.onBackdoor .query).run s2).1

example : (fcoinStatus {1}).eval (some ⟨true, true, none⟩) = 1 ∧
    (fcoinStatus ∅).eval (some ⟨true, true, none⟩) = 1 ∧
    ((fcoinStatus {0}).eval.map fun o => (o.bind CoinTossStatus.coin).isSome) true = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fcoinStatus, fcoin, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.pure_bind, PMF.bind_bind, PMF.bind_const, PMF.pure_apply_self, Finset.notMem_empty,
      Finset.mem_singleton, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
      decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and,
      Bool.true_or, Bool.false_or, Option.isNone_none, Option.bind_some, Option.isSome_some,
      Function.comp_def]

-- 2. Honest completeness, uniformity, and agreement (`C = ∅`).
private def honestTossEnv (p : Option CoinTossOutput → Option CoinTossOutput → Bool) : CTEnv :=
  fun _ _ => do
    let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss; let _ ← qFcom .deliverCommit
    let b := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
    let _ ← qNet (.deliverBit b); let _ ← qFcom .deliverOpen
    return p (← queryParty 0 .query) (← queryParty 1 .query)

example (κ : ℕ) (z : List Bool) :
    (∀ b : Bool, (exec coinTossProtocol (dummyAdversary 2 _ _) ∅
      (honestTossEnv fun o0 _ => decide (o0 = some (.coin b))) κ z).eval true = (2 : ℝ≥0∞)⁻¹) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestTossEnv fun o0 o1 =>
      decide (o0 = o1 ∧ o0 ≠ none ∧ o0 ≠ some .abort)) κ z).eval true = 1 :=
  ⟨fun b => by rw [eval_exec_coinToss_eq]; run_ideal honestTossEnv
               rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_apply, PMF.bind_apply,
                 tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
               cases b <;> simp [PMF.pure_apply, ENNReal.inv_two_add_inv_two],
   by rw [eval_exec_coinToss_eq]; run_ideal honestTossEnv
      rw [eval_bind_bool]; simp [ENNReal.inv_two_add_inv_two]⟩

-- 3. Selective delivery/abort (`C = {0}`), non-abortability & forged bit (`C = ∅`),
-- unbiasedness (`C = {1}`).
private def selectiveAbortEnv (target : Option CoinTossOutput) : CTEnv := fun _ _ => do
  let _ ← queryParty 1 .toss; let _ ← qCom 0 (.commit false); let _ ← qFcom .deliverCommit
  let b1 := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
  if b1 then let _ ← qCom 0 .openCom; let _ ← qFcom .deliverOpen else let _ ← qNet .abort1
  return decide ((← queryParty 1 .query) = target)

private def forgedAbortEnv : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss
  let _ ← qNet .abort0; let _ ← qNet .abort1
  let _ ← qNet (.deliverBit false); let _ ← qNet (.deliverBit true)
  return decide ((← queryParty 0 .query) = none ∧ (← queryParty 1 .query) = none)

private def wrongBitAuthEnv : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss; let _ ← qFcom .deliverCommit
  let b := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
  let _ ← qNet (.deliverBit (!b))
  let mid0 ← queryParty 0 .query
  let _ ← qNet (.deliverBit b); let _ ← qFcom .deliverOpen
  let o0 ← queryParty 0 .query; let o1 ← queryParty 1 .query
  return decide (mid0 = none ∧ o0 = o1 ∧ o0 ≠ none ∧ o0 ≠ some .abort)

private def corruptRecvEnv (b1 target : Bool) : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← qNet (.deliverBit b1)
  return decide ((← queryParty 0 .query) = some (.coin target))

example (κ : ℕ) (z : List Bool) :
    (∀ t ∈ [some (.coin true), some .abort],
      (exec coinTossProtocol (dummyAdversary 2 _ _) {0} (selectiveAbortEnv t) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ ∧
      (exec fcoin.toProtocol coinTossSim {0} (selectiveAbortEnv t) κ z).eval true = (2 : ℝ≥0∞)⁻¹ ∧
      advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim {0}
        (selectiveAbortEnv t) κ z = 0) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ forgedAbortEnv κ z).eval true = 1 ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ wrongBitAuthEnv κ z).eval true = 1 ∧
    (∀ b1 t : Bool, (exec coinTossProtocol (dummyAdversary 2 _ _) {1}
      (corruptRecvEnv b1 t) κ z).eval true = (2 : ℝ≥0∞)⁻¹) := by
  refine ⟨fun t ht => ?_, ?_, ?_, fun b1 t => ?_⟩
  · have hi : (exec fcoin.toProtocol coinTossSim {0} (selectiveAbortEnv t) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> (
        run_ideal selectiveAbortEnv
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        run_ideal_step
        simp [PMF.pure_apply])
    exact ⟨by rw [eval_exec_coinToss_eq, hi], hi, advantage_coinToss_eq_zero _ _ _ _⟩
  · rw [eval_exec_coinToss_eq]; run_ideal forgedAbortEnv
  · rw [eval_exec_coinToss_eq]; run_ideal wrongBitAuthEnv
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_apply, PMF.bind_apply,
      tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false]
    run_ideal_step
    simp [PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  · rw [eval_exec_coinToss_eq]; run_ideal corruptRecvEnv; rw [eval_bind_bool]
    cases t <;> simp

-- 4. All 4 corruption sets and realization hierarchy.
example (Z : CTEnv) (κ : ℕ) (z : List Bool) (x : ℕ) :
    (∀ C ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
      (exec coinTossProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
        (exec fcoin.toProtocol coinTossSim C Z κ z).eval ∧
      advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim C Z κ z = 0) ∧
    EmulatesDummyWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ => 0) ∧
    EmulatesBlackBoxWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ _ => 0) ∧
    RealizesWithin coinTossProtocol fcoin (compSimPoly 4) (fun _ _ _ => 0) ∧
    (compSimPoly 4).eval x = 5 * x + 4 ∧ Realizes coinTossProtocol fcoin :=
  ⟨fun C _ => ⟨eval_exec_coinToss_eq C Z κ z, advantage_coinToss_eq_zero C Z κ z⟩,
   emulatesDummyWithin_coinToss, emulatesBlackBoxWithin_coinToss, realizesWithin_coinToss,
   by simp only [eval_compSimPoly, Polynomial.eval_ofNat]; omega, realizes_coinToss⟩

-- 5. Generic `compose_trans` witnesses (self + bit-flipping `flipFcom`).
example : Realizes (compose coinTossHybrid fcom.toProtocol) fcoin ∧
    RealizesWithin (compose coinTossHybrid fcom.toProtocol) fcoin
      ((compSimPoly 4).comp (Polynomial.X + compSimPoly (Polynomial.X.comp (Polynomial.X + 1) + 1)))
      (fun _ _ _ => 0) :=
  ⟨realizes_compose_coinToss (Emulates.refl fcom.toProtocol),
   realizesWithin_compose_coinToss (EmulatesWithin.refl fcom.toProtocol)⟩

private def flipIn : CommitmentInput → CommitmentInput | .commit b => .commit (!b) | x => x
private def flipOut : CommitmentOutput → CommitmentOutput | .opened b => .opened (!b) | x => x
private def flipSt : CommitmentState → CommitmentState
  | .idle => .idle | .active b p => .active (!b) p

private def flipFcom : Protocol 2 CommitmentInput CommitmentOutput
    CommitmentBackdoor (Option CommitmentOutput) := fun κ C => {
  State := CommitmentState, init := pure .idle
  handle
    | .inl (i, x) => fun s => (fun p => (p.1.map flipOut, p.2)) <$>
        ((fcom.toProtocol κ C).handle (.inl (i, flipIn x))).run s
    | .inr q => (fcom.toProtocol κ C).handle (.inr q) }

private def flipSim : FcomAdversary (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput)) := fun _ _ => {
  State := PUnit, init := pure .unit
  handle
    | .inl p => fun s => (·, s) <$> queryNet (.inl p)
    | .inr q => fun s => (fun r => (Sum.map id (Option.map flipOut) r, s)) <$> queryNet (.inr q) }

local macro "flip_simp" : tactic =>
  `(tactic| (
    simp only [flipFcom, fcom, fcomVal, IdealFunctionality.toProtocol, flipIn, flipOut, flipSt,
      ValComState.committed, ValComState.receiverView, ValComState.backdoorView,
      ValComState.applyOpen, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
      ValComState.stepInput, ValComState.stepBackdoor, StateT.run,
      ProbOracleComp.sample_pure, map_pure, Sum.map_inr, Option.map_some, Option.map_none,
      Option.getD_some, Option.getD_none, Bool.not_not, Bool.false_eq_true, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, ↓reduceIte, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, Prod.map, id_eq]
    rfl))

private theorem flipFcom_realizes : Realizes flipFcom fcom := by
  have hD : EmulatesDummyWithin flipFcom fcom.toProtocol 1 (fun _ _ => 0) := by
    refine ⟨flipSim, fun _ _ => by rw [Polynomial.eval_one]; exact
        ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => by
          cases q <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query _) |>.mono (by simp)⟩,
      fun C Z _ _ κ z => ?_⟩
    have hst : ∀ q s, ((corruptRouter C (flipFcom κ C)).handle q).run (flipSt s.2) =
        Prod.map id (fun p => flipSt p.2) <$>
          ((execMachine fcom.toProtocol flipSim κ C).handle q).run s := by
      intro q ⟨_, s⟩; rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq
      · by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi,
            StateT.run_pure, map_pure]; rfl
        · erw [corruptRouter_handle_inl_of_notMem C _ hi,
            execMachine_handle_inl_of_notMem _ _ _ _ hi]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
            rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
      · by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map, execMachine_handle_inr]
          dsimp only [flipSim, StateT.run]
          rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
            Machine.runFrom_map, Machine.runFrom_query,
            corruptRouter_handle_inr_inl_of_mem C _ hi]
          erw [StateT.run_map]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
            rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
        · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure,
            execMachine_handle_inr]
          dsimp only [flipSim, StateT.run]
          rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
            Machine.runFrom_map, Machine.runFrom_query,
            corruptRouter_handle_inr_inl_of_notMem C _ hi]
          erw [StateT.run_pure]; flip_simp
      · erw [corruptRouter_handle_inr_inr, StateT.run_map, execMachine_handle_inr]
        dsimp only [flipSim, StateT.run]
        rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
          Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inr_inr]
        erw [StateT.run_map]
        cases bq <;> rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
    have heq : exec flipFcom (dummyAdversary 2 _ _) C Z κ z =
        exec fcom.toProtocol flipSim C Z κ z := by
      rw [exec_dummyAdversary, exec]
      have hrun := Machine.runFrom_map_state (corruptRouter C (flipFcom κ C))
        (execMachine fcom.toProtocol flipSim κ C) (fun p => flipSt p.2) hst (Z κ z) (.unit, .idle)
      change Machine.closeProgram ((corruptRouter C (flipFcom κ C)).link (Z κ z)) =
        Machine.closeProgram ((execMachine fcom.toProtocol flipSim κ C).link (Z κ z))
      simp only [Machine.link, corruptRouter, flipFcom, execMachine, Machine.comp, flipSim,
        liftAdversary, Machine.liftRight, fcom, IdealFunctionality.toProtocol, flipSt,
        ProbOracleComp.sample_pure, pure_bind] at hrun ⊢
      rw [hrun, Functor.map_map]; rfl
    rw [advantage, heq, Game.advantage_self]
  exact hD.emulatesWithin.emulates fun _ _ => negligible_zero

example : Realizes (compose coinTossHybrid flipFcom) fcoin :=
  realizes_compose_coinToss flipFcom_realizes

end CslibFrontierTests.Crypto.UCCoinTossing
