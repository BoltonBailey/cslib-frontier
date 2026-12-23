/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/
module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecution
import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.AuthenticatedConcrete
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Forwarding
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Localize
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tests for UC with Global Setup (EUC / GUC)

Checked witnesses exercising `CslibFrontier.Crypto.Protocols.UC.GlobalSetup`:
- Empty-port advantage and a counter shared by the environment, adversary and party.
- Shared live `G` state across outer hybrid protocol and subroutine (`xorWithCoin` composed with
  `coinReaderProto` returns `true` with probability `1`, whereas composing `xorWithCoin` with
  `indepCoinFunc.toGlobalProtocol` returns `true` with probability `1/2`, separating the two and
  witnessing non-vacuity of `GEmulates.compose`).
- Authenticated oracle reads, repeated programs, cache bounds and zero-error replacement.
- Direct setup access by corrupted parties, a separation using a
  flag writable only by one party, and failures of emulation under forgery or overlap.
- Authenticated call order and disjoint reservations in a hierarchy of session identifiers.
- Concrete and asymptotic dummy-adversary completeness, transitivity, and composition instantiations
  and polynomial budget bounds.
- Local-vs-global non-programmability separation (`localCoinProto` UC-realizes `indepCoinFunc`
  with zero advantage, while `coinReaderProto` fails to GUC-realize `indepCoinFunc` against
  `coinSetup` with advantage `1/2` against every simulator).
- External `module`-import strict-PPT witnesses for `UC.PPT.GlobalSetup` covering `coinSetup`,
  `coinReaderProto`, `xorWithCoin`, a stateful coin-probing `GlobalAdversary`, an auxiliary-input-
  reading `GlobalEnvironment`, `gAbsorbAdversary`, `gAbsorbHybrid`, `gDummyAdversary`, and
  `GlobalExec`, plus corruption-boundary evaluation checks.
- Bidirectional (`.mpr` and `.mp`) empty-setup concrete/asymptotic equivalence witnesses
  (`GlobalSetup.LocalSecurity`) and arbitrary-setup localization and strict-hierarchy witnesses
  (`GlobalSetup.Localize`, including `coinSetup` and `gRO`).
-/

public section

namespace CslibFrontierTests.Crypto.UCGlobalSetup

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

/-- A global hybrid protocol that queries both party `0` of its subroutine and `coinSetup` directly,
testing whether both returned the same bit. -/
def xorWithCoin :
    GlobalHybridProtocol 1 Unit Bool Unit Unit Unit Bool (netSpec Unit Bool) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, _) => StateT.lift (do
          let subOut ← ProbOracleComp.query
            (spec := partySpec 1 Unit Bool ⊕ₒ netSpec Unit Bool) (.inl ((0 : Fin 1), ()))
          let gBit ← ProbOracleComp.query
            (spec := partySpec 1 Unit Bool ⊕ₒ netSpec Unit Bool) (.inr ())
          return subOut.map (fun b => decide (b = gBit)))
      | .inr _ => pure () }

theorem xorWithCoin_polyBounded : xorWithCoin.PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q s => ?_⟩
  rcases q with p | _
  · dsimp only [xorWithCoin]
    erw [StateT.run_lift, bind_pure_comp]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
      ((OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0)).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ 2

theorem coinReaderProto_polyBounded : coinReaderProto.PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with p | _
  · dsimp only [coinReaderProto]
    erw [StateT.run_lift, bind_pure_comp, Functor.map_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Environment polling party `0` once and checking whether the returned output equals `some true`.
-/
def askPartyG {AdvQ AdvR : Type} :
    GlobalEnvironment 1 Unit Bool AdvQ AdvR (netSpec Unit Bool) := fun _ _ => do
  let r ← ProbOracleComp.query
    (spec := execSpec 1 Unit Bool AdvQ AdvR ⊕ₒ netSpec Unit Bool) (.inl (.inl ((0 : Fin 1), ())))
  return decide (r = some true)

theorem askPartyG_polyBounded {AdvQ AdvR : Type} :
    (askPartyG : GlobalEnvironment 1 Unit Bool AdvQ AdvR (netSpec Unit Bool)).PolyBounded 1 :=
  fun _ _ => by
  rw [Polynomial.eval_one]
  simp only [askPartyG, bind_pure_comp, ProbOracleComp.query]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Because `xorWithCoin` and `coinReaderProto` share the same live `coinSetup` instance in
`gCompose`, querying party `0` deterministically yields `true` with probability `1`. -/
theorem eval_gExec_xorWithCoin_coinReader (κ : ℕ) (z : List Bool) :
    (GlobalExec coinSetup (gCompose xorWithCoin coinReaderProto)
      (gDummyAdversary 1 _ _ _) ∅ askPartyG κ z).eval = PMF.pure true := by
  have hrunFrom : ∀ c : Bool,
      (gExecMachine coinSetup (gCompose xorWithCoin coinReaderProto)
        (gDummyAdversary 1 _ _ _) κ ∅).runFrom (askPartyG κ z) (((), ((), ())), c) =
      pure (true, (((), ((), ())), c)) := fun c => by
    dsimp only [askPartyG]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have hq :
        ((gExecMachine coinSetup (gCompose xorWithCoin coinReaderProto)
          (gDummyAdversary 1 _ _ _) κ ∅).handle (Sum.inl (Sum.inl ((0 : Fin 1), ())))).run
          (((), ((), ())), c) =
        pure (some true, (((), ((), ())), c)) := by
      simp only [gExecMachine, Machine.comp, gLiftAdversary, gDummyAdversary, shareRight,
        routeCorrupt, gCompose, gHybridWrap, xorWithCoin, coinReaderProto, liftPartyWithG,
        coinSetup, StateT.run, StateT.lift, Finset.notMem_empty, ↓reduceIte, Machine.runFrom_bind,
        Machine.runFrom_map, Machine.runFrom_query, bind_pure_comp, interp_norm, Functor.map_map,
        map_pure, Prod.map_apply, id_eq, Equiv.prodAssoc_apply, Option.map_some,
        decide_true]
      rfl
    erw [hq, pure_bind, Machine.runFrom_pure]
    rfl
  rw [GlobalExec, Machine.run, Machine.link, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind]
  dsimp only [gExecMachine, Machine.comp, shareRight, routeCorrupt, gCompose, gHybridWrap,
    xorWithCoin, coinReaderProto, coinSetup, gLiftAdversary, gDummyAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def]
  conv_rhs => rw [← PMF.bind_const (ProbComp.unifFin 1).eval (PMF.pure true)]
  congr 1
  funext rG
  erw [hrunFrom (decide (rG.val = 1)), map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]

private theorem eval_gExec_xorWithCoin_indepCoin_eq {AdvQ AdvR : Type}
    (S : GlobalExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Bool)
      AdvQ AdvR (netSpec Unit Bool))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol)
      S ∅ askPartyG κ z).eval =
      (ProbComp.unifFin 1).eval.bind fun rG =>
        (ProbComp.unifFin 1).eval.bind fun rP =>
          PMF.pure (decide (decide (rP.val = 1) = decide (rG.val = 1))) := by
  have hrunFrom : ∀ (sS : (S κ ∅).State) (r c : Bool),
      (gExecMachine coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol)
        S κ ∅).runFrom (askPartyG κ z) ((sS, ((), r)), c) =
      pure (decide (r = c), ((sS, ((), r)), c)) := fun sS r c => by
    dsimp only [askPartyG]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    have hq :
        ((gExecMachine coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol)
          S κ ∅).handle (Sum.inl (Sum.inl ((0 : Fin 1), ())))).run ((sS, ((), r)), c) =
        pure (some (decide (r = c)), ((sS, ((), r)), c)) := by
      simp only [gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
        gCompose, gHybridWrap, xorWithCoin, liftPartyWithG, IdealFunctionality.toGlobalProtocol,
        indepCoinFunc, coinSetup, StateT.run, StateT.lift, Finset.notMem_empty, ↓reduceIte,
        Machine.runFrom_map, Machine.runFrom_query, ProbOracleComp.sample_pure, bind_pure_comp,
        interp_norm, Functor.map_map]
      rfl
    erw [hq, pure_bind, Machine.runFrom_pure]
    simp only [Option.some.injEq]
    rfl
  rw [GlobalExec, Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind]
  dsimp only [gExecMachine, Machine.comp, shareRight, routeCorrupt, gCompose, gHybridWrap,
    xorWithCoin, IdealFunctionality.toGlobalProtocol, indepCoinFunc, coinSetup, gLiftAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def]
  congr 1; funext rG
  congr 1; funext rP
  have hcongr : ((S κ ∅).init.eval.bind fun sS =>
      (Machine.closeProgram (Prod.fst <$> (gExecMachine coinSetup
        (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S κ ∅).runFrom (askPartyG κ z)
        ((sS, ((), decide (rP.val = 1))), decide (rG.val = 1)))).eval) =
      ((S κ ∅).init.eval.bind fun _ =>
        PMF.pure (decide (decide (rP.val = 1) = decide (rG.val = 1)))) := by
    congr 1; funext sS
    erw [hrunFrom sS (decide (rP.val = 1)) (decide (rG.val = 1)), map_pure,
      Machine.closeProgram_pure, ProbComp.eval_pure]
  dsimp only [gExecMachine, Machine.comp, shareRight, routeCorrupt, gCompose, gHybridWrap,
    xorWithCoin, IdealFunctionality.toGlobalProtocol, indepCoinFunc, coinSetup,
    gLiftAdversary] at hcongr
  rw [hcongr, PMF.bind_const]

/-- Composing `xorWithCoin` with `indepCoinFunc` (which ignores `coinSetup`) matches the direct
`coinSetup` bit only with probability `1 / 2`, regardless of the adversary `S`. -/
theorem eval_gExec_xorWithCoin_indepCoin {AdvQ AdvR : Type}
    (S : GlobalExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Bool)
      AdvQ AdvR (netSpec Unit Bool))
    (κ : ℕ) (z : List Bool) (b : Bool) :
    (GlobalExec coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol)
      S ∅ askPartyG κ z).eval b = (1 / 2 : ℝ≥0∞) := by
  rw [eval_gExec_xorWithCoin_indepCoin_eq]
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [PMF.bind_apply, tsum_fintype, ProbComp.eval_unifFin,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  cases b <;>
    (norm_num
     simp only [← one_div]
     rw [show (1 / 2 : ℝ≥0∞) * (1 / 2) + (1 / 2) * (1 / 2) =
       (1 / 2 + 1 / 2) * (1 / 2) by ring, ENNReal.add_halves, one_mul])

/-- Non-vacuity witness for `GEmulates.compose`: `gCompose xorWithCoin coinReaderProto` does not
GUC-emulate `gCompose xorWithCoin indepCoinFunc.toGlobalProtocol`. -/
theorem not_gEmulates_gCompose_xorWithCoin :
    ¬ GEmulates coinSetup
      (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) := by
  intro h
  obtain ⟨S, _, _, hadv⟩ := h _ _ (gDummyAdversary 1 _ _ _) 1
    (gDummyAdversary_polyBounded 1 _ _ _)
  obtain ⟨ν, hν, hbound⟩ := hadv 1
  obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 (1 / 2 : ℝ≥0) (by norm_num)
  have hlt := hm m le_rfl
  simp only [pow_zero, one_mul] at hlt
  have hle := hbound ∅ askPartyG askPartyG_polyBounded m []
  have hadv_eq : gAdvantage coinSetup
      (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol)
      (gDummyAdversary 1 _ _ _) S ∅ askPartyG m [] = 1 / 2 := by
    rw [gAdvantage, eval_gExec_xorWithCoin_coinReader, Game.advantage_pure_true_left,
      Game.failProbability, eval_gExec_xorWithCoin_indepCoin S m [] false]
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal (by norm_num)]
    norm_num
  rw [hadv_eq] at hle
  exact not_lt_of_ge hle hlt

/-! ### Positive GUC composition, dummy completeness, budgets, and separation checks -/

/-- Positive shared-setup EUC composition for `xorWithCoin` and `coinReaderProto`. -/
example :
    GEmulates coinSetup
      (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto) :=
  (GEmulates.refl coinSetup coinReaderProto).compose xorWithCoin_polyBounded

-- The forwarding branch fits inside the same polynomial as plain replacement.
example :
    GEmulatesWithin coinSetup
      (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto)
      (compSimPoly (Polynomial.X.comp (Polynomial.X + 1) + 1))
      (fun _ _ _ => 0) :=
  (GEmulatesWithin.refl coinSetup coinReaderProto).compose xorWithCoin_polyBounded

/-- Dummy-adversary completeness equivalence in the `coinSetup` model. -/
example :
    GEmulates coinSetup coinReaderProto coinReaderProto ↔
      GEmulatesDummy coinSetup coinReaderProto coinReaderProto :=
  gEmulates_iff_gEmulatesDummy coinSetup coinReaderProto coinReaderProto

/-- Explicit polynomial budgets of `gCompose`, `gAbsorbHybrid`, and `gAbsorbAdversary`. -/
example (C : Finset (Fin 1)) :
    (gCompose xorWithCoin coinReaderProto).PolyBounded ((2 + 1) * (1 + 2) + (1 + 1)) ∧
      (gAbsorbHybrid (NQ := Unit) (NR := Bool) C xorWithCoin
        (askPartyG : GlobalEnvironment 1 Unit Bool
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Bool))
          (netSpec Unit Bool))).PolyBounded
        (absorbPoly 1 2) ∧
      ∀ κ, (absorbPoly 1 2).eval κ = 7 :=
  ⟨gCompose_polyBounded xorWithCoin_polyBounded coinReaderProto_polyBounded,
    gAbsorbHybrid_polyBounded C xorWithCoin_polyBounded askPartyG_polyBounded,
    fun κ => by simp⟩

/-- Checked local-vs-global separation pair: `localCoinProto` UC-realizes `indepCoinFunc` with zero
error, while `coinReaderProto` fails to GUC-realize `indepCoinFunc` against `coinSetup`. -/
example :
    Realizes localCoinProto indepCoinFunc ∧ ¬ GRealizes coinSetup coinReaderProto indepCoinFunc :=
  ⟨localCoinProto_realizes_indepCoinFunc, not_gRealizes_coinSetup⟩

example (g : Polynomial ℕ) :
    ¬ GRealizesWithin coinSetup coinReaderProto indepCoinFunc g (fun _ _ _ => (1 / 4 : ℝ≥0)) :=
  not_gRealizesWithin_coinSetup g (fun _ _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num)

private def privateCoinFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Bool
  init _ _ := (fun r => decide (r.val = 1)) <$> ProbComp.unifFin 1
  onInput _ _ s := pure (some s, s)
  onBackdoor _ s := pure ((), s)

private def localCoinDistinguisherEnv :
    Environment 1 Unit Bool
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Bool)) := fun _ _ => do
  let pOut ← queryParty (0 : Fin 1) ()
  let aOut ← queryAdv (Sum.inr (Sum.inr (Sum.inr ())))
  let cBit := match aOut with
    | .inr (.inr (.inr b)) => b
    | _ => false
  return decide (pOut = some cBit)

private theorem localCoinDistinguisherEnv_polyBounded :
    localCoinDistinguisherEnv.PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0)).mono (by omega)

private theorem eval_exec_localCoinProto_distinguisher (κ : ℕ) (z : List Bool) :
    (exec localCoinProto (dummyAdversary 1 _ _) ∅ localCoinDistinguisherEnv κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [corruptRouter, localCoinProto, compose, hybridWrap, hybridWrapWith,
    coinReaderHybrid, localCoinCRS, HybridFunctionality.close, HybridFunctionality.toMachine,
    coinSetup, Machine.comp]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def]
  conv_rhs => rw [← PMF.bind_const (ProbComp.unifFin 1).eval (PMF.pure true)]
  congr 1
  funext r
  dsimp only [localCoinDistinguisherEnv, queryParty, queryAdv]
  rw [Machine.runFrom_bind, Machine.runFrom_query]
  have h1 : ((corruptRouter ∅ (localCoinProto κ ∅)).handle (.inl ((0 : Fin 1), ()))).run
      ((), ((), decide (r.val = 1))) =
      pure (some (decide (r.val = 1)), ((), ((), decide (r.val = 1)))) := by
    uc_norm [corruptRouter, localCoinProto, compose, hybridWrap, hybridWrapWith,
      coinReaderHybrid, localCoinCRS, HybridFunctionality.close, HybridFunctionality.toMachine,
      coinSetup, Machine.comp, Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift,
      StateT.pure, StateT.map, queryParty, bind_pure_comp, Equiv.prodAssoc_apply]
  erw [h1]
  simp only [pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
  have h2 : ((corruptRouter ∅ (localCoinProto κ ∅)).handle
      (.inr (.inr (.inr (.inr ()))))).run ((), ((), decide (r.val = 1))) =
      pure (.inr (.inr (.inr (decide (r.val = 1)))), ((), ((), decide (r.val = 1)))) := by
    uc_norm [corruptRouter, routeNet, localCoinProto, compose, hybridWrap, hybridWrapWith,
      coinReaderHybrid, localCoinCRS, HybridFunctionality.close, HybridFunctionality.toMachine,
      coinSetup, Machine.comp, StateT.run, StateT.lift, StateT.pure, StateT.map, queryAdv,
      bind_pure_comp, Equiv.prodAssoc_apply]
  erw [h2]
  simp only [pure_bind, Machine.runFrom_pure, decide_true, Machine.closeEval_pure, PMF.pure_bind]

private theorem eval_exec_indepCoin_localCoinSim_distinguisher (κ : ℕ) (z : List Bool) :
    (exec indepCoinFunc.toProtocol localCoinSim ∅ localCoinDistinguisherEnv κ z).eval =
      PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  dsimp only [execMachine, Machine.comp, corruptRouter, indepCoinFunc,
    IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, localCoinSim]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.map, Function.comp_def]
  conv_rhs => rw [← PMF.bind_const (ProbComp.unifFin 1).eval (PMF.pure true)]
  congr 1
  funext r
  dsimp only [localCoinDistinguisherEnv, queryParty, queryAdv]
  rw [Machine.runFrom_bind, Machine.runFrom_query]
  have h1 : ((execMachine indepCoinFunc.toProtocol localCoinSim κ ∅).handle
      (.inl ((0 : Fin 1), ()))).run ((), decide (r.val = 1)) =
      pure (some (decide (r.val = 1)), ((), decide (r.val = 1))) := by
    uc_norm [execMachine, Machine.comp, corruptRouter, indepCoinFunc,
      IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, Finset.notMem_empty,
      ↓reduceIte, StateT.run, StateT.lift, StateT.pure, StateT.map, bind_pure_comp,
      Equiv.prodAssoc_apply]
  erw [h1]
  simp only [pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
  have h2 : ((execMachine indepCoinFunc.toProtocol localCoinSim κ ∅).handle
      (.inr (.inr (.inr (.inr ()))))).run ((), decide (r.val = 1)) =
      pure (.inr (.inr (.inr (decide (r.val = 1)))), ((), decide (r.val = 1))) := by
    uc_norm [execMachine, Machine.comp, corruptRouter, routeNet, indepCoinFunc,
      IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, localCoinSim,
      StateT.run, StateT.lift, StateT.pure, StateT.map, bind_pure_comp, Equiv.prodAssoc_apply]
  erw [h2]
  simp only [pure_bind, Machine.runFrom_pure, decide_true, Machine.closeEval_pure, PMF.pure_bind]

private theorem runFrom_liftRight_privateCoinFunc_const {α : Type} (m : ℕ)
    (p : ProbOracleComp (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) α)
    (b : (corruptRouter ∅ (privateCoinFunc.toProtocol m ∅)).State) :
    (corruptRouter ∅ (privateCoinFunc.toProtocol m ∅)).runFrom
        (Machine.liftRightProgram (partySpec 1 Unit Bool) p) b =
      (fun x => (x.1, b)) <$>
        (corruptRouter ∅ (privateCoinFunc.toProtocol m ∅)).runFrom
          (Machine.liftRightProgram (partySpec 1 Unit Bool) p)
          (false : (corruptRouter ∅ (privateCoinFunc.toProtocol m ∅)).State) := by
  let R := corruptRouter ∅ (privateCoinFunc.toProtocol m ∅)
  let sFalse : R.State := false
  change R.runFrom (Machine.liftRightProgram (partySpec 1 Unit Bool) p) b =
    (fun x => (x.1, b)) <$> R.runFrom (Machine.liftRightProgram (partySpec 1 Unit Bool) p) sFalse
  induction p using OracleComp.induction with
  | pure a => uc_norm
  | query_bind q k ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with n | nq
    · have hsample : OracleComp.query (spec := probOracleSpec
          (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))) (Sum.inl n) =
          ProbOracleComp.sample (ProbComp.unifFin n) := rfl
      rw [hsample]
      uc_norm
      congr 1
      funext x
      exact ih x
    · have hq : OracleComp.query (spec := probOracleSpec
          (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))) (Sum.inr nq) =
          ProbOracleComp.query nq := rfl
      rw [hq]
      rcases nq with ⟨i, _⟩ | ⟨_⟩
      · uc_norm [R, corruptRouter, routeNet, privateCoinFunc, IdealFunctionality.toProtocol,
          Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.pure, StateT.map]
        exact ih (.inl none)
      · uc_norm [R, corruptRouter, routeNet, privateCoinFunc, IdealFunctionality.toProtocol,
          StateT.run, StateT.pure, StateT.map]
        exact ih (.inr ())

private theorem eval_exec_privateCoinFunc_distinguisher_false
    (S : ExecAdversary 1 Unit Bool Unit Unit
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Bool))) (m : ℕ) :
    (exec privateCoinFunc.toProtocol S ∅ localCoinDistinguisherEnv m []).eval false =
      (1 / 2 : ℝ≥0∞) := by
  let R := corruptRouter ∅ (privateCoinFunc.toProtocol m ∅)
  let sFalse : R.State := false
  let extractBit : RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Bool) → Bool
    | .inr (.inr (.inr c)) => c
    | _ => false
  let μ : PMF Bool :=
    (S m ∅).init.eval.bind fun sS =>
      (Machine.closeEval (R.runFrom
        (Machine.liftRightProgram (partySpec 1 Unit Bool)
          (((S m ∅).handle (.inr (.inr (.inr ())))).run sS)) sFalse)).map
        fun x => extractBit x.1.1
  have hI : (exec privateCoinFunc.toProtocol S ∅ localCoinDistinguisherEnv m []).eval =
      (ProbComp.unifFin 1).eval.bind fun r =>
        μ.map fun c => decide (decide (r.val = 1) = c) := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    dsimp only [execMachine, Machine.comp, corruptRouter, privateCoinFunc,
      IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map, Function.comp_def, μ]
    congr 1
    funext r
    congr 1
    funext sS
    dsimp only [localCoinDistinguisherEnv, queryParty, queryAdv]
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    have h1 : ((execMachine privateCoinFunc.toProtocol S m ∅).handle
        (.inl ((0 : Fin 1), ()))).run (sS, decide (r.val = 1)) =
        pure (some (decide (r.val = 1)), (sS, decide (r.val = 1))) := by
      uc_norm [execMachine, Machine.comp, corruptRouter, privateCoinFunc,
        IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, Finset.notMem_empty,
        ↓reduceIte, StateT.run, StateT.lift, StateT.pure, StateT.map, bind_pure_comp,
        Equiv.prodAssoc_apply]
    erw [h1]
    simp only [pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    have h2 : ((execMachine privateCoinFunc.toProtocol S m ∅).handle
        (.inr (.inr (.inr (.inr ()))))).run (sS, decide (r.val = 1)) =
        (fun x => (x.1.1, (x.1.2, decide (r.val = 1)))) <$>
          R.runFrom
            (Machine.liftRightProgram (partySpec 1 Unit Bool)
              (((S m ∅).handle (.inr (.inr (.inr ())))).run sS)) sFalse := by
      let sR : R.State := decide (r.val = 1)
      change Equiv.prodAssoc _ _ _ <$>
        R.runFrom
          (Machine.liftRightProgram (partySpec 1 Unit Bool)
            (((S m ∅).handle (.inr (.inr (.inr ())))).run sS)) sR = _
      rw [runFrom_liftRight_privateCoinFunc_const m _ sR, Functor.map_map]
      rfl
    erw [h2]
    simp only [bind_map_left, Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_pure,
      Option.some.injEq, PMF.bind_bind, PMF.pure_bind, extractBit]
  rw [hI, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    PMF.map_apply, tsum_bool]
  simp only [Fin.val_zero, zero_ne_one, decide_false, Bool.false_eq, Fin.val_one, decide_true,
    Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
  have hsum : μ true + μ false = 1 := by
    have h := μ.tsum_coe
    rw [tsum_bool, add_comm] at h
    exact h
  calc (2 : ℝ≥0∞)⁻¹ * μ true + (2 : ℝ≥0∞)⁻¹ * μ false
      = (2 : ℝ≥0∞)⁻¹ * (μ true + μ false) := by ring
    _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [hsum]
    _ = 1 / 2 := by rw [mul_one, one_div]

private theorem not_realizes_localCoinProto_privateCoinFunc :
    ¬ Realizes localCoinProto privateCoinFunc := by
  intro hReal
  obtain ⟨S, _, _, hadv⟩ := hReal _ _ (dummyAdversary 1 _ _) 1 (dummyAdversary_polyBounded 1 _ _)
  obtain ⟨ν, hν, hbound⟩ := hadv 2
  obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 (1 / 2 : ℝ≥0) (by norm_num)
  have hlt := hm m le_rfl
  simp only [pow_zero, one_mul] at hlt
  have hle := hbound ∅ localCoinDistinguisherEnv localCoinDistinguisherEnv_polyBounded m []
  have hadv_eq : advantage localCoinProto privateCoinFunc.toProtocol (dummyAdversary 1 _ _) S ∅
      localCoinDistinguisherEnv m [] = (1 / 2 : ℝ≥0) := by
    rw [advantage, eval_exec_localCoinProto_distinguisher, Game.advantage_pure_true_left,
      Game.failProbability, eval_exec_privateCoinFunc_distinguisher_false, ← ENNReal.coe_inj,
      ENNReal.coe_toNNReal (by norm_num)]
    norm_num
  rw [hadv_eq] at hle
  exact not_lt_of_ge hle hlt

/-- Local-CRS programmability boundary witness: `localCoinDistinguisherEnv` (querying party `0` and
the local CRS backdoor via `dummyAdversary`) outputs `true` with probability `1` in both
`localCoinProto` and `(indepCoinFunc, localCoinSim)` (`0` advantage via simulator programming), yet
no simulator can realize `localCoinProto` against `privateCoinFunc` (which hides the coin on
`onBackdoor`). -/
example :
    (∀ κ z,
      (exec localCoinProto (dummyAdversary 1 _ _) ∅ localCoinDistinguisherEnv κ z).eval =
        PMF.pure true ∧
      (exec indepCoinFunc.toProtocol localCoinSim ∅ localCoinDistinguisherEnv κ z).eval =
        PMF.pure true) ∧
    ¬ Realizes localCoinProto privateCoinFunc :=
  ⟨fun κ z => ⟨eval_exec_localCoinProto_distinguisher κ z,
      eval_exec_indepCoin_localCoinSim_distinguisher κ z⟩,
    not_realizes_localCoinProto_privateCoinFunc⟩

-- A noninjective global view may collapse the two Boolean requests. The private
-- sample and the adaptive call on the other port still reach their original targets.
open GlobalPort in
example :
    rename (B := netSpec Unit Bool) (netSpec Bool Bool) (fun _ : Bool => ())
      (do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let c ← ProbOracleComp.query (Sum.inl b)
        ProbOracleComp.query (Sum.inr c)) =
      (do
        let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let _ ← ProbOracleComp.query (spec := netSpec Bool Bool ⊕ₒ netSpec Unit Bool) (Sum.inl b)
        ProbOracleComp.query (Sum.inr ())) := by
  simp only [rename, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_query, onRight]

namespace SharedCounter

open GlobalPort

private abbrev Tick := netSpec Unit ℕ
private abbrev reserved : Set Unit := Set.univ
private abbrev owner : Unit → Option (Fin 1) := fun _ => none
private abbrev view := outside reserved owner ∅

private def counter : GlobalSetup (Stamped Unit Tick) := fun _ => {
  State := ℕ × List (Caller Unit)
  init := pure (0, [])
  handle := fun q s => pure (s.1, s.1 + 1, q.1 :: s.2) }

private def protocol : GlobalProtocol 1 Unit ℕ Unit Unit (Inside reserved Tick) := fun _ _ => {
  State := ℕ
  init := pure 0
  handle
    | .inl _ => fun p => do
      let t ← ProbOracleComp.query (spec := Inside reserved Tick) (⟨(), trivial⟩, ())
      pure (some t, p + 1)
    | .inr _ => pure () }

private def caller : ScopedAdv reserved owner Unit ℕ (RoutedNetQ 1 Unit Unit)
    (RoutedNetR ℕ Unit) Tick := fun _ C => {
  State := ℕ
  init := pure 0
  handle _ a := do
    let t ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR ℕ Unit) ⊕ₒ
      Inside (access reserved owner C) Tick) (.inr (⟨.adversary, trivial⟩, ()))
    pure (t, a + 1) }

private abbrev Port := execSpec 1 Unit ℕ Unit ℕ ⊕ₒ Inside view Tick

private def schedule : GlobalEnvironment 1 Unit ℕ Unit ℕ (Inside view Tick) := fun _ _ => do
  let x ← ProbOracleComp.query (spec := Port) (.inr (⟨.environment, trivial⟩, ()))
  let y ← ProbOracleComp.query (spec := Port) (.inl (.inr ()))
  let z ← ProbOracleComp.query (spec := Port) (.inl (.inl (0, ())))
  let w ← ProbOracleComp.query (spec := Port) (.inr (⟨.environment, trivial⟩, ()))
  return decide (x = 0 ∧ y = 1 ∧ z = some 2 ∧ w = 3)

private abbrev system (k : ℕ) :=
  gExecMachine counter (bindTarget (inside reserved) protocol) (routeAccess caller) k ∅

-- Direct setup access preserves arbitrary intermediate states, even after a prior call.
example (k a p v : ℕ) (log : List (Caller Unit)) :
    (((system k).handle (.inr (.environment, ()))).run ((a, p), v, log)) =
      pure (v, (a, p), v + 1, .environment :: log) := by
  unfold system
  erw [gExecMachine_handle_setup]
  rfl

-- All four accesses use the same counter. Its reverse log retains the caller at each step.
example (k a p : ℕ) (z : List Bool) :
    (system k).runFrom (bindEnv (B := Stamped Unit Tick) (install view) schedule k z)
      ((a, p), 0, []) =
      pure (true, (a + 1, p + 1), 4, [.environment, .component (), .adversary, .environment]) := by
  rfl

example (A : ExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
      (Unit ⊕ RoutedNetR Bool Bool) Bool Bool)
    (S : ExecAdversary 1 Unit Bool Unit Bool Bool Bool) (C : Finset (Fin 1))
    (Z : Environment 1 Unit Bool Bool Bool) (k : ℕ) (z : List Bool) :
    gAdvantage Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol
      (Ambient.adversary OracleSpec.empty A) (Ambient.adversary OracleSpec.empty S) C
      (Ambient.environment OracleSpec.empty Z) k z =
      advantage localCoinProto indepCoinFunc.toProtocol A S C Z k z := by
  rw [gAdvantage, Ambient.globalExec_empty, Ambient.globalExec_empty]
  rfl

example (a : ℕ) : Ambient.simBound Empty 0 a = a ∧ Ambient.simBound Unit 0 a = a * 2 + 1 := by
  simp [Ambient.simBound]

-- The port preserves both the independent coin's zero-error realization and the
-- impossibility of simulating two network calls with a one-call budget at κ = 0.
example : GEmulatesWithin Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol
    (compSimPoly 1) (fun _ _ _ => 0) :=
  (Ambient.gEmulatesWithin_empty_iff _ _ _ _).mpr localCoinProto_realizesWithin_indepCoinFunc

example : ¬ GEmulatesWithin Ambient.emptySetup (netThreshProto 1) (netThreshProto 2)
    Polynomial.X (fun _ _ _ => 0) := by
  intro h
  exact not_emulatesWithin_netThreshProto (B_src := 1) (B_tgt := 2) (g := Polynomial.X)
    (ε := fun _ _ _ => 0) 0 (by simp) (by simp) ((Ambient.gEmulatesWithin_empty_iff _ _ _ _).mp h)

end SharedCounter

section LocalizationAndEmptySetup

private def constTrueProto : Protocol 1 Unit Bool Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl _ => pure (some true)
    | .inr _ => pure () }

private def constFalseFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some false)
  onBackdoor _ := pure ()

private def pollZeroEnv {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR := fun _ _ => do
  let out ← ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (.inl (0, ()))
  return decide (out = some true)

private theorem pollZeroEnv_polyBounded {AdvQ AdvR : Type} :
    (pollZeroEnv (AdvQ := AdvQ) (AdvR := AdvR)).PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem advantage_constTrue_constFalse_eq_one {AdvQ AdvR : Type}
    (A S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) (κ : ℕ) :
    advantage constTrueProto constFalseFunc.toProtocol A S ∅ pollZeroEnv κ [] = 1 := by
  have hT : (exec constTrueProto A ∅ pollZeroEnv κ []).eval = PMF.pure true := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hstep : ∀ s, PMF.map Prod.fst
        (Machine.closeEval ((execMachine constTrueProto A κ ∅).runFrom
          (pollZeroEnv κ []) s)) = PMF.pure true := fun s => by
      rw [pollZeroEnv, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
      rcases s with ⟨sA, sP⟩
      change PMF.map Prod.fst (Machine.closeEval (Prod.map (fun a => decide (a = some true)) id <$>
        (Equiv.prodAssoc _ _ _ <$> (corruptRouter ∅ (constTrueProto κ ∅)).runFrom
          ((StateT.lift (ProbOracleComp.query
            (spec := protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
            (.inl (0, ())))).run sA) sP))) = PMF.pure true
      rw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
      simp only [corruptRouter, constTrueProto, Finset.notMem_empty, ↓reduceIte]
      change PMF.map Prod.fst (Machine.closeEval (pure (true, (sA, sP)))) = PMF.pure true
      rw [Machine.closeEval_pure, PMF.map, PMF.pure_bind]
      rfl
    simp only [hstep, PMF.bind_const]
  have hF : (exec constFalseFunc.toProtocol S ∅ pollZeroEnv κ []).eval = PMF.pure false := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hstep : ∀ s, PMF.map Prod.fst
        (Machine.closeEval ((execMachine constFalseFunc.toProtocol S κ ∅).runFrom
          (pollZeroEnv κ []) s)) = PMF.pure false := fun s => by
      rw [pollZeroEnv, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
      rcases s with ⟨sS, sP⟩
      change PMF.map Prod.fst (Machine.closeEval (Prod.map (fun a => decide (a = some true)) id <$>
        (Equiv.prodAssoc _ _ _ <$> (corruptRouter ∅ (constFalseFunc.toProtocol κ ∅)).runFrom
          ((StateT.lift (ProbOracleComp.query
            (spec := protocolSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
            (.inl (0, ())))).run sS) sP))) = PMF.pure false
      rw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
      simp only [corruptRouter, constFalseFunc, IdealFunctionality.toProtocol, Finset.notMem_empty,
        ↓reduceIte, StateT.run_pure, ProbOracleComp.sample_pure]
      change PMF.map Prod.fst (Machine.closeEval (pure (false, (sS, sP)))) = PMF.pure false
      rw [Machine.closeEval_pure, PMF.map, PMF.pure_bind]
      rfl
    simp only [hstep, PMF.bind_const]
  rw [advantage, hT, hF, Game.advantage_pure_true_left, Game.failProbability,
    PMF.pure_apply_self, ENNReal.toNNReal_one]

-- Empty-setup Layer 1 equivalences: positive (`.mpr`) witnesses on `localCoinProto`/`indepCoinFunc`
-- and impossibility reflection (`.mp`) witnesses on `constTrueProto`/`constFalseFunc`.
example :
    GRealizesWithin Ambient.emptySetup localCoinProto indepCoinFunc (compSimPoly 1)
        (fun _ _ _ => 0) ∧
      GRealizes Ambient.emptySetup localCoinProto indepCoinFunc ∧
      GEmulates Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol ∧
      GEmulatesDummy Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol ∧
      GEmulatesDummyWithin Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol
        ((compSimPoly 1).comp (Polynomial.X + 1)) (fun _ _ => 0) := by
  have hrealW : RealizesWithin localCoinProto indepCoinFunc (compSimPoly 1) (fun _ _ _ => 0) :=
    localCoinProto_realizesWithin_indepCoinFunc
  have hreal : Realizes localCoinProto indepCoinFunc := localCoinProto_realizes_indepCoinFunc
  refine ⟨(Ambient.gRealizesWithin_empty_iff _ _ _ _).mpr hrealW,
    (Ambient.gRealizes_empty_iff _ _).mpr hreal,
    (Ambient.gEmulates_empty_iff _ _).mpr hreal,
    (Ambient.gEmulatesDummy_empty_iff _ _).mpr ((emulates_iff_emulatesDummy _ _).mp hreal),
    (Ambient.gEmulatesDummyWithin_empty_iff _ _ _ _).mpr hrealW.emulatesDummyWithin_comp⟩

example (g pD : Polynomial ℕ) :
    ¬ GRealizesWithin Ambient.emptySetup constTrueProto constFalseFunc g (fun _ _ _ => 0) ∧
      ¬ GRealizes Ambient.emptySetup constTrueProto constFalseFunc ∧
      ¬ GEmulates Ambient.emptySetup constTrueProto constFalseFunc.toProtocol ∧
      ¬ GEmulatesDummy Ambient.emptySetup constTrueProto constFalseFunc.toProtocol ∧
      ¬ GEmulatesDummyWithin Ambient.emptySetup constTrueProto constFalseFunc.toProtocol pD
        (fun _ _ => 0) := by
  have hnotReal : ¬ Realizes constTrueProto constFalseFunc := by
    intro h
    obtain ⟨S, _, _, hadv⟩ := h _ _ (dummyAdversary 1 _ _) 1 (dummyAdversary_polyBounded 1 _ _)
    obtain ⟨ν, hν, hbound⟩ := hadv 1
    obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 1 one_pos
    have hlt := hm m le_rfl
    simp only [pow_zero, one_mul] at hlt
    have hle := hbound ∅ pollZeroEnv pollZeroEnv_polyBounded m []
    rw [advantage_constTrue_constFalse_eq_one] at hle
    exact not_lt_of_ge hle hlt
  have hnotRealW : ¬ RealizesWithin constTrueProto constFalseFunc g (fun _ _ _ => 0) := by
    intro h
    obtain ⟨S, _, _, _, hadv⟩ := h _ _ (dummyAdversary 1 _ _) 1 (dummyAdversary_polyBounded 1 _ _)
    have hle := hadv ∅ pollZeroEnv 1 pollZeroEnv_polyBounded 0 []
    rw [advantage_constTrue_constFalse_eq_one] at hle
    exact not_lt_of_ge hle one_pos
  have hnotDummyW :
      ¬ EmulatesDummyWithin constTrueProto constFalseFunc.toProtocol pD (fun _ _ => 0) := by
    intro ⟨S, _, hadv⟩
    have hle := hadv ∅ pollZeroEnv 1 pollZeroEnv_polyBounded 0 []
    rw [advantage_constTrue_constFalse_eq_one] at hle
    exact not_lt_of_ge hle one_pos
  exact ⟨fun h => hnotRealW ((Ambient.gRealizesWithin_empty_iff _ _ _ _).mp h),
    fun h => hnotReal ((Ambient.gRealizes_empty_iff _ _).mp h),
    fun h => hnotReal ((Ambient.gEmulates_empty_iff _ _).mp h),
    fun h => hnotReal ((emulates_iff_emulatesDummy _ _).mpr
      ((Ambient.gEmulatesDummy_empty_iff _ _).mp h)),
    fun h => hnotDummyW ((Ambient.gEmulatesDummyWithin_empty_iff _ _ _ _).mp h)⟩

-- Non-empty setup embedding (`↔` call budgets and dummy-adversary preservation) and localization
-- budget/execution/advantage/security bridges on `coinSetup`.
example {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
    (A_ideal : ExecAdversary 1 Unit Bool Unit Bool AdvQ AdvR)
    (C : Finset (Fin 1))
    (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    Ambient.adversary (netSpec Unit Bool) (dummyAdversary 1 Unit Unit) =
        gDummyAdversary 1 Unit Unit (netSpec Unit Bool) ∧
      ((Ambient.adversary (netSpec Unit Bool) (dummyAdversary 1 Unit Unit)).PolyBounded 1 ↔
        (dummyAdversary 1 Unit Unit).PolyBounded 1) ∧
      ((Ambient.environment (netSpec Unit Bool)
          (pollZeroEnv (AdvQ := AdvQ) (AdvR := AdvR))).PolyBounded 1 ↔
        (pollZeroEnv (AdvQ := AdvQ) (AdvR := AdvR)).PolyBounded 1) ∧
      (localizeSetup coinSetup coinReaderProto).PolyBounded (1 * (1 + 1) + 1) ∧
      (localizeAdv coinSetup (gDummyAdversary 1 Unit Unit (netSpec Unit Bool))).PolyBounded
        (1 * (1 + 1) + 1) ∧
      GlobalExec coinSetup coinReaderProto (Ambient.adversary (netSpec Unit Bool) A) C
          (Ambient.environment (netSpec Unit Bool) Z) κ z =
        exec (localizeSetup coinSetup coinReaderProto) A C Z κ z ∧
      (GlobalExec coinSetup (indepCoinFunc.toProtocol.toGlobalProtocol (GSpec := netSpec Unit Bool))
          (Ambient.adversary (netSpec Unit Bool) A_ideal) C
          (Ambient.environment (netSpec Unit Bool) Z) κ z).eval =
        (exec indepCoinFunc.toProtocol
          (localizeAdv coinSetup (Ambient.adversary (netSpec Unit Bool) A_ideal)) C Z κ z).eval ∧
      (GlobalExec coinSetup indepCoinFunc.toGlobalProtocol
          (Ambient.adversary (netSpec Unit Bool) A_ideal) C
          (Ambient.environment (netSpec Unit Bool) Z) κ z).eval =
        (exec indepCoinFunc.toProtocol
          (localizeAdv coinSetup (Ambient.adversary (netSpec Unit Bool) A_ideal)) C Z κ z).eval ∧
      gAdvantage coinSetup coinReaderProto
          (indepCoinFunc.toProtocol.toGlobalProtocol (GSpec := netSpec Unit Bool))
          (Ambient.adversary (netSpec Unit Bool) A)
          (Ambient.adversary (netSpec Unit Bool) A_ideal) C
          (Ambient.environment (netSpec Unit Bool) Z) κ z =
        advantage (localizeSetup coinSetup coinReaderProto) indepCoinFunc.toProtocol A
          (localizeAdv coinSetup (Ambient.adversary (netSpec Unit Bool) A_ideal)) C Z κ z := by
  have hreader : coinReaderProto.PolyBounded 1 := fun _ _ => by
    rw [Polynomial.eval_one]
    refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
    rcases q with ⟨_, _⟩ | _
    · change OracleComp.IsQueryBounded
        ((StateT.lift (some <$> ProbOracleComp.query (spec := netSpec Unit Bool) ())).run s) 1
      rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    · exact OracleComp.IsCostBounded.pure _ 1
  exact ⟨Ambient.adversary_dummyAdversary (netSpec Unit Bool),
    Ambient.adversary_polyBounded (netSpec Unit Bool) _ 1,
    Ambient.environment_polyBounded (netSpec Unit Bool) _ 1,
    localizeSetup_polyBounded coinSetup_polyBounded hreader,
    localizeAdv_polyBounded coinSetup_polyBounded (gDummyAdversary_polyBounded 1 _ _ _),
    globalExec_extend coinSetup coinReaderProto A C Z κ z,
    eval_globalExec_toGlobalProtocol_extendEnv coinSetup indepCoinFunc.toProtocol _ C Z κ z,
    eval_globalExec_ideal_extendEnv coinSetup indepCoinFunc _ C Z κ z,
    gAdvantage_extend_toGlobalProtocol coinSetup coinReaderProto indepCoinFunc.toProtocol
      A _ C Z κ z⟩

example :
    EmulatesWithin (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol)
        indepCoinFunc.toProtocol (Polynomial.X * (1 + 1) + 1) (fun _ _ _ => 0) ∧
      Emulates (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol)
        indepCoinFunc.toProtocol ∧
      EmulatesDummyWithin (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol)
        indepCoinFunc.toProtocol (1 * (1 + 1) + 1) (fun _ _ => 0) ∧
      RealizesWithin (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol) indepCoinFunc
        (Polynomial.X * (1 + 1) + 1) (fun _ _ _ => 0) ∧
      Realizes (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol) indepCoinFunc ∧
      ¬ GRealizes coinSetup coinReaderProto indepCoinFunc := by
  have hgW : GEmulatesWithin coinSetup indepCoinFunc.toGlobalProtocol
      (indepCoinFunc.toProtocol.toGlobalProtocol (GSpec := netSpec Unit Bool))
      Polynomial.X (fun _ _ _ => 0) := by
    rw [toGlobalProtocol_ideal]
    exact GEmulatesWithin.refl coinSetup indepCoinFunc.toGlobalProtocol
  have hg : GEmulates coinSetup indepCoinFunc.toGlobalProtocol
      (indepCoinFunc.toProtocol.toGlobalProtocol (GSpec := netSpec Unit Bool)) := by
    rw [toGlobalProtocol_ideal]
    exact GEmulates.refl coinSetup indepCoinFunc.toGlobalProtocol
  have hgD : GEmulatesDummyWithin coinSetup indepCoinFunc.toGlobalProtocol
      (indepCoinFunc.toProtocol.toGlobalProtocol (GSpec := netSpec Unit Bool))
      1 (fun _ _ => 0) := by
    rw [toGlobalProtocol_ideal]
    exact ⟨gDummyAdversary 1 _ _ _, gDummyAdversary_polyBounded 1 _ _ _,
      fun _ _ _ _ _ _ => by simp⟩
  exact ⟨hgW.localize_toGlobalProtocol coinSetup_polyBounded,
    hg.localize_toGlobalProtocol coinSetup_polyBounded,
    hgD.localize_toGlobalProtocol coinSetup_polyBounded,
    GRealizesWithin.localize coinSetup_polyBounded
      (GEmulatesWithin.refl coinSetup indepCoinFunc.toGlobalProtocol),
    GRealizes.localize coinSetup_polyBounded
      (GEmulates.refl coinSetup indepCoinFunc.toGlobalProtocol),
    strict_hierarchy_coinSetup.2.2⟩

private theorem gRO_polyBounded (outLen : ℕ → ℕ) : (gRO outLen).PolyBounded 1 := fun κ => by
  rw [Polynomial.eval_one]
  exact gRO_isBounded outLen κ

private theorem localizeSetup_gROReaderProto_eq (outLen : ℕ → ℕ) :
    localizeSetup (gRO outLen) gROReaderProto = localROProto outLen := by
  funext κ C
  refine congrArg (Machine.comp · (gRO outLen κ)) ?_
  refine congrArg (Machine.mk Unit (pure ())) (funext fun q => funext fun s => ?_)
  rcases q with ⟨_, _⟩ | _ <;> rfl

-- Concrete strict-hierarchy witness on `gRO`: every `gRO outLen`-global realization localizes with
-- overhead `g₀ * (1 + 1) + 1`, whereas `gROReaderProto` realizes `indepROFunc outLen` after
-- localization yet fails `GRealizesWithin` with zero error whenever `1 ≤ outLen κ`.
example (outLen : ℕ → ℕ) (κ : ℕ) (hlen : 1 ≤ outLen κ) (g : Polynomial ℕ) :
    (∀ {m : ℕ} {X Y U V BQ BR : Type}
      {π : GlobalProtocol m X Y U V (netSpec (List Bool) (List Bool))}
      {F : IdealFunctionality m X Y BQ BR}
      {g₀ : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0},
      GRealizesWithin (gRO outLen) π F g₀ ε →
        RealizesWithin (localizeSetup (gRO outLen) π) F (g₀ * (1 + 1) + 1) ε) ∧
      RealizesWithin (localizeSetup (gRO outLen) gROReaderProto) (indepROFunc outLen)
        Polynomial.X (fun _ _ _ => 0) ∧
      ¬ GRealizesWithin (gRO outLen) gROReaderProto (indepROFunc outLen) g (fun _ _ _ => 0) := by
  have hpos : (0 : ℝ≥0) < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
    have hpow : (2⁻¹ : ℝ≥0) ^ outLen κ < 1 :=
      pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    exact tsub_pos_of_lt hpow
  refine ⟨fun h => h.localize (gRO_polyBounded outLen), ?_,
    not_gRealizesWithin_gROReader_indepRO outLen g (fun _ _ _ => 0) κ hpos⟩
  rw [localizeSetup_gROReaderProto_eq]
  exact localROProto_realizesWithin_indepROFunc outLen

end LocalizationAndEmptySetup

section Positions

open GlobalPort

private abbrev Calls := netSpec Unit Bool
private def traceSetup {I : Type} : GlobalSetup (Stamped I Calls) := fun _ => {
  State := List (Caller I)
  init := pure []
  handle := fun r s => pure (true, r.1 :: s) }

-- One session has two party positions and a nondelegable functionality position.
private abbrev Pos := Option (Fin 2)
private abbrev roles := (Set.univ : Set Pos)
private abbrev networkQ := RoutedNetQ 2 Unit Unit
private abbrev networkR := RoutedNetR Bool Unit

-- The request exercises the party position directly, without any protocol activation.
private def useParty :
    ScopedAdv roles id (Fin 2) Bool networkQ networkR Calls := fun _ C => {
  State := Unit
  init := pure ()
  handle := fun i => if h : i ∈ C then
    StateT.lift (ProbOracleComp.query (Sum.inr
      (⟨.component (some i), Set.mem_univ _, i, h, rfl⟩, ())))
    else pure false }

example : (routeAccess useParty).PolyBounded 1 := by
  apply routeAccess_polyBounded
  intro κ C
  rw [Polynomial.eval_one]
  refine ⟨.pure _ _, fun i s => ?_⟩
  dsimp only [useParty]
  split
  · exact ProbOracleComp.isQueryBounded_run_lift_query _ _
  · exact .pure _ _

-- The adversarial activation does not choose which of the two reserved identities
-- reaches the setup. Each instance of the same code sees only its own connection.
private def askSetup : GlobalProtocol 2 Unit Bool Unit Bool Calls := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl _ => pure none
    | .inr _ => StateT.lift (ProbOracleComp.query ()) }

example (κ : ℕ) (C : Finset (Fin 2)) (i : Pos) :
    let fixed := atPosition (D := roles) ⟨i, Set.mem_univ i⟩ askSetup
    let deployed := bindTarget (B := Stamped Pos Calls) (inside roles) fixed
    ((deployed κ C).handle (.inr ())).run () =
      ((StateT.lift (ProbOracleComp.query (spec := Stamped Pos Calls)
        (.component i, ()))).run ()) := by
  rfl

private def idle : GlobalProtocol 2 Unit Bool Unit Unit (Inside roles Calls) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => pure none
      | .inr _ => pure () }

-- Ask the adversary to try both positions. The tests also inspect the setup's final log.
private def askBoth : GlobalEnvironment 2 Unit Bool (Fin 2) Bool Calls := fun _ _ => do
  let a ← ProbOracleComp.query (spec := execSpec 2 Unit Bool (Fin 2) Bool ⊕ₒ Calls)
    (.inl (.inr 0))
  let b ← ProbOracleComp.query (spec := execSpec 2 Unit Bool (Fin 2) Bool ⊕ₒ Calls)
    (.inl (.inr 1))
  return a && !b

-- Only party zero is corrupt. Its caller identity reaches the shared setup unchanged.
example (κ : ℕ) (z : List Bool) :
    (gExecMachine traceSetup (bindTarget (inside roles) idle) (routeAccess useParty)
      κ {0}).runFrom (bindEnv (B := Stamped Pos Calls) (Prod.mk .environment) askBoth κ z)
        (((), ()), []) = pure (true, (((), ()), [Caller.component (some 0)])) := by
  rfl

-- The environment calls first, then asks the adversary to act for each party.
-- Only party zero is corrupt. The newest entry must retain its delegated origin.
example (κ : ℕ) (z : List Bool) :
    let P := outside roles id {0}
    let Z : GlobalEnvironment 2 Unit Bool (Fin 2) Bool (Inside P Calls) := fun k w => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 Unit Bool (Fin 2) Bool ⊕ₒ Inside P Calls)
        (.inr (⟨.environment, trivial⟩, ()))
      bindEnv (B := Inside P Calls) (Prod.mk ⟨.environment, trivial⟩) askBoth k w
    (gExecMachine traceSetup (bindTarget (inside roles) idle)
      (gDummyAdversary 2 networkQ networkR _) κ {0}).runFrom
        (bindEnv (B := Stamped Pos Calls) (install P)
          (gAbsorbAdversary {0} (bindAdv (n := 2) (B := Inside P Calls)
            (accessOutsideMap roles id {0}) (fun k _ => useParty k {0})) Z) κ z)
        ((PUnit.unit, ()), []) =
      pure (true, ((PUnit.unit, ()), [Caller.component (some 0), .environment])) := by
  intro P Z
  unfold P
  rw [← gAbsorbAdversary_install useParty {0}]
  rfl

-- In gCompSim only network calls pass through the inner simulator.
private def dropNetwork : GlobalAdversary 2 networkQ networkR networkQ networkR
    (Stamped Pos Calls) := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun _ => pure (.inl none) }

example (κ : ℕ) (z : List Bool) :
    (gExecMachine traceSetup (bindTarget (inside roles) idle)
      (gCompSim dropNetwork (routeAccess useParty)) κ {0}).runFrom
        (bindEnv (B := Stamped Pos Calls) (Prod.mk .environment) askBoth κ z)
        ((((), ()), ()), []) =
      pure (true, ((((), ()), ()), [Caller.component (some 0)])) := by
  rfl

-- The query type excludes the honest party and, even under total corruption, the
-- functionality. These exclusions apply to arbitrary clients independently of useParty.
example : Caller.component (some 1) ∉ access roles id {0} := by
  rw [access_iff (owner := id) (i := some 1) (p := 1) rfl]
  simp

example : Caller.component none ∉ outside roles id {0, 1} := by
  exact fun h => no_access_of_unowned (owner := id) (i := none) rfl roles {0, 1}
    ((outside_iff_access (Set.mem_univ none) id {0, 1}).mp h)

-- Only the designated position sets the flag. Bob reads it in both protocols.
private def flagSetup (writer : Pos) : GlobalSetup (Stamped Pos Calls) := fun _ => {
  State := Bool
  init := pure false
  handle := fun r seen => pure (seen, match r.1 with
    | .component i => seen || decide (i = writer)
    | _ => seen) }

private abbrev flagRoles (w : Pos) : Set Pos := {w, some 1}
private abbrev childSlots := flagRoles none

private def readFlag (w : Pos) (report : Bool) :
    GlobalProtocol 2 Unit Bool Unit Unit (Inside (flagRoles w) Calls) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, _) => if i = 1 then StateT.lift (do
          let seen ← ProbOracleComp.query (spec := Inside (flagRoles w) Calls)
            (⟨some 1, by simp [flagRoles]⟩, ())
          return some (report && seen)) else pure none
      | .inr _ => pure () }

private abbrev Raw := Stamped Pos Calls

-- Both the raw and scoped experiments below run a two-call distinguisher.
private def observe {I : Type} (i : I) :
    GlobalEnvironment 2 Unit Bool networkQ networkR (fun _ : I × Unit => Bool) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 Unit Bool networkQ networkR ⊕ₒ
      (fun _ : I × Unit => Bool)) (.inr (i, ()))
    let r ← ProbOracleComp.query (spec := execSpec 2 Unit Bool networkQ networkR ⊕ₒ
      (fun _ : I × Unit => Bool)) (.inl (.inl (1, ())))
    return r.getD false

private theorem observe_bound {I : Type} (i : I) : (observe i).PolyBounded 2 := by
  intro k z
  rw [Polynomial.eval_ofNat]
  simp only [observe, ProbOracleComp.query]
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

-- The environment never activates the simulator. Its arbitrary initial state factors out.
private theorem flag_eval {Q R : Type} (w : Pos) (b : Bool) (C : Finset (Fin 2))
    (π : GlobalProtocol 2 Unit Bool Q R Raw)
    (S : GlobalExecAdversary 2 Unit Bool Q R (RoutedNetQ 2 Unit Q) (RoutedNetR Bool R) Raw)
    (Z : GlobalEnvironment 2 Unit Bool (RoutedNetQ 2 Unit Q) (RoutedNetR Bool R) Raw)
    (κ : ℕ) (x : (π κ C).State) (hx : (π κ C).init = pure x)
    (hr : ∀ s : (S κ C).State, (gExecMachine (flagSetup w) π S κ C).runFrom
      (Z κ []) ((s, x), false) = pure (b, ((s, x), true))) :
    (GlobalExec (flagSetup w) π S C Z κ []).eval = PMF.pure b := by
  let M := gExecMachine (flagSetup w) π S κ C
  rw [GlobalExec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind _ = _
  have hi : M.init.eval = (S κ C).init.eval.map (fun s => ((s, x), false)) := by
    dsimp only [M, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
      flagSetup]
    simp only [hx, pmf_norm]
    rfl
  erw [hi, PMF.map, PMF.bind_bind]
  conv_rhs => rw [← PMF.bind_const (S κ C).init.eval (PMF.pure b)]
  congr 1
  funext s
  simp only [Function.comp_apply]
  erw [PMF.pure_bind, hr s, Machine.closeEval_pure, PMF.pure_map]

private def alice : ↥(outside (flagRoles (some 0)) id {0}) :=
  ⟨.component (some 0), fun _ => ⟨0, by simp, rfl⟩⟩

-- The surrounding computation can use corrupt Alice's position directly. No simulator
-- can change honest Bob's answer.
example (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (κ : ℕ) (hε : ε 1 2 κ < 1) :
    ¬ AuthEmulatesWithin (flagSetup (some 0)) id
      (readFlag (some 0) true) (readFlag (some 0) false) g ε := by
  intro h
  obtain ⟨_, _, _, _, ha⟩ := h.dummy
  have ht := ha {0} (observe alice) 2 (observe_bound alice) κ []
  have hev (b : Bool) (S : GlobalAdversary 2 networkQ networkR networkQ networkR Raw) :=
    flag_eval (some 0) b {0}
      (bindTarget (B := Raw) (inside (flagRoles (some 0))) (readFlag (some 0) b)) S
      (bindEnv (install (outside (flagRoles (some 0)) id {0})) (observe alice)) κ () rfl
        (fun _ => by cases b <;> rfl)
  rw [gAdvantage, hev, hev, Game.advantage_pure_true_left] at ht
  apply (not_le_of_gt hε)
  simpa [Game.failProbability] using ht

private theorem writer_reserved : none ∈ childSlots := by simp [childSlots, flagRoles]

-- Reserve the only writable position for the functionality. Even when both parties
-- are corrupt, every permitted setup call leaves the flag false.
private theorem flag_hidden (C : Finset (Fin 2))
    (Z : GlobalEnvironment 2 Unit Bool networkQ networkR (Inside (outside childSlots id C) Calls))
    (κ : ℕ) (z : List Bool) :
    let run := fun b => GlobalExec (flagSetup none)
      (bindTarget (inside childSlots) (readFlag none b))
      (gDummyAdversary 2 _ _ Raw) C (bindEnv (install (outside childSlots id C)) Z) κ z
    run true = run false := by
  let M := fun b => (shareRight (routeCorrupt C
    (bindTarget (B := Raw) (inside childSlots) (readFlag none b) κ C))).comp (flagSetup none κ)
  let P := bindEnv (B := Raw) (install (outside childSlots id C)) Z κ z
  dsimp only
  rw [gExec_dummyAdversary, gExec_dummyAdversary, ← Machine.run_comp, ← Machine.run_comp]
  change (M true).run P = (M false).run P
  apply congrArg Machine.closeProgram
  change (Prod.fst <$> (M true).runFrom P ((), false)) =
    (Prod.fst <$> (M false).runFrom P ((), false))
  rw [← bind_pure_comp, ← bind_pure_comp]
  have hr := queriesSatisfy_rename (B := Raw) (L := execSpec 2 Unit Bool networkQ networkR)
    (install (outside childSlots id C)) (Z κ z)
  refine Machine.runFrom_intertwine (M true) (M false) _
    (fun s t => s = ((), false) ∧ t = ((), false)) P hr ((), false) ((), false)
    ⟨rfl, rfl⟩ (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl) ?_
  rintro (q | r) s t k l h ⟨rfl, rfl⟩ ih
  · rcases q with ⟨i, _⟩ | ⟨i, _⟩ | _
    · by_cases hc : i ∈ C <;>
        simp only [M, Machine.comp, shareRight, routeCorrupt, bindTarget, readFlag,
          hc, ↓reduceIte, StateT.run] <;>
        (try split) <;> exact ih _ ((), false) ((), false) ⟨rfl, rfl⟩
    · by_cases hc : i ∈ C <;>
        simp only [M, Machine.comp, shareRight, routeCorrupt, routeNet, bindTarget,
          readFlag, hc, ↓reduceIte, StateT.run] <;>
        (try split) <;> exact ih _ ((), false) ((), false) ⟨rfl, rfl⟩
    · exact ih (.inr ()) ((), false) ((), false) ⟨rfl, rfl⟩
  · obtain ⟨⟨⟨c, hc⟩, u⟩, rfl⟩ := h
    rcases c with _ | _ | (_ | i)
    · exact ih false ((), false) ((), false) ⟨rfl, rfl⟩
    · exact ih false ((), false) ((), false) ⟨rfl, rfl⟩
    · exact (no_access_of_unowned (owner := id) (i := none) rfl childSlots C
        ((outside_iff_access writer_reserved id C).mp hc)).elim
    · exact ih false ((), false) ((), false) ⟨rfl, rfl⟩

private theorem no_gap {p q : ProbComp Bool} (h : p = q) :
    Game.advantage p.eval q.eval ≤ 0 := by rw [h, Game.advantage_self]

private theorem flag_secure :
    AuthEmulatesWithin (flagSetup none) id (readFlag none true) (readFlag none false)
      (Polynomial.X * (1 + 2) + (1 + 1)) (fun _ _ _ => 0) := by
  suffices h : AuthEmulatesDummyWithin (flagSetup none) id
      (readFlag none true) (readFlag none false)
      1 (fun _ _ => 0) from h.emulates
  refine ⟨fun κ C => gDummyAdversary 2 _ _ (Inside (access childSlots id C) Calls) κ C,
    fun κ C => gDummyAdversary_polyBounded 2 _ _ (Inside (access childSlots id C) Calls) κ C, ?_⟩
  intro C Z pZ hZ κ z
  rw [routeAccess_gDummyAdversary (B := Calls) childSlots id, gAdvantage]
  exact no_gap (flag_hidden C Z κ z)

-- A further replacement keeps its error when the application uses only its own stamp.
example {ψ : GlobalProtocol 2 Unit Bool Unit Unit (Inside childSlots Calls)}
    {g : Polynomial ℕ} {δ : ℕ → ℝ≥0}
    (h : AuthEmulatesWithin (flagSetup none) id (readFlag none false) ψ g (fun _ _ => δ))
    (A : ScopedAdv childSlots id Unit Bool networkQ networkR Calls)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ S : ScopedAdv childSlots id Unit Bool networkQ networkR Calls,
      (∃ pS, S.PolyBounded pS) ∧ ∀ C (Z : GlobalEnvironment 2 Unit Bool Unit Bool Calls)
        pZ, Z.PolyBounded pZ → ∀ κ z,
          gAdvantage (flagSetup none) (bindTarget (inside childSlots) (readFlag none true))
            (bindTarget (inside childSlots) ψ) (routeAccess A) (routeAccess S) C
            (bindEnv (Prod.mk .environment) Z) κ z ≤ δ κ := by
  obtain ⟨S, pS, hs, _, he⟩ := (flag_secure.trans h).application A hA
  exact ⟨S, ⟨pS, hs⟩, fun C Z pZ hz κ z => by simpa using he C Z pZ hz κ z⟩

-- Without authenticated binding, the environment can forge the functionality's stamp.
example (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (κ : ℕ) (hε : ε 1 2 κ < 1) :
    ¬ GEmulatesWithin (flagSetup none) (bindTarget (inside childSlots) (readFlag none true))
      (bindTarget (inside childSlots) (readFlag none false)) g ε := by
  intro h
  obtain ⟨_, _, _, _, ha⟩ := h.gEmulatesDummyWithin
  let w : Caller Pos := .component none
  have ht := ha ∅ (observe w) 2 (observe_bound w) κ []
  have hev (b : Bool) (S : GlobalAdversary 2 networkQ networkR networkQ networkR Raw) :=
    flag_eval none b ∅ (bindTarget (B := Raw) (inside childSlots) (readFlag none b)) S (observe w)
      κ () rfl (fun _ => by cases b <;> rfl)
  rw [gAdvantage, hev, hev, Game.advantage_pure_true_left] at ht
  apply (not_le_of_gt hε)
  simpa [Game.failProbability] using ht

-- The parent calls the setup at its own position and then polls Bob.
private def poke (w : Pos) :
    GlobalHybridProtocol 2 Unit Bool Unit Unit Unit Bool (Inside {w} Calls) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => StateT.lift (do
          let _ ← ProbOracleComp.query (spec := partySpec 2 Unit Bool ⊕ₒ Inside {w} Calls)
            (.inr (⟨w, rfl⟩, ()))
          ProbOracleComp.query (spec := partySpec 2 Unit Bool ⊕ₒ Inside {w} Calls)
            (.inl (1, ())))
      | .inr _ => pure () }

private theorem poke_bound (w : Pos) : (poke w).PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q s => ?_⟩
  rcases q with p | _
  · dsimp only [poke]
    erw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ 2

-- Pin the overhead even when the child protocols differ and the parent can write.
example : AuthEmulatesWithin (flagSetup none) id
    (GlobalPort.compose (poke (some 0)) (readFlag none true))
    (GlobalPort.compose (poke (some 0)) (readFlag none false))
    (compSimPoly ((Polynomial.X * (1 + 2) + (1 + 1)).comp (Polynomial.X + 1) + 1))
    (fun _ _ _ => 0) := by
  apply flag_secure.compose (poke_bound (some 0))
  simp [Set.disjoint_singleton_right, flagRoles]

-- Give the parent the same functionality position instead.
private abbrev writes := ({none} : Set Pos)
private abbrev parentQ := RoutedNetQ 2 Unit (Unit ⊕ networkQ)
private abbrev parentR := RoutedNetR Bool (Unit ⊕ networkR)
private abbrev publicCalls := Inside (outside (childSlots ∪ writes) id ∅) Calls

private def poll : GlobalEnvironment 2 Unit Bool parentQ parentR publicCalls :=
  fun _ _ => do
    let r ← ProbOracleComp.query (spec := execSpec 2 Unit Bool parentQ parentR ⊕ₒ publicCalls)
      (.inl (.inl (1, ())))
    return r.getD false

-- The child has zero error, yet the composites are perfectly distinguishable. The parent
-- is bounded and the only missing hypothesis of the replacement theorem is disjointness.
example :
    AuthEmulatesWithin (flagSetup none) id (readFlag none true) (readFlag none false)
      (Polynomial.X * (1 + 2) + (1 + 1)) (fun _ _ _ => 0) ∧
    (poke none).PolyBounded 2 ∧ ¬ Disjoint childSlots writes ∧
    ∀ g (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) κ, ε 1 1 κ < 1 →
      ¬ AuthEmulatesWithin (flagSetup none) id
      (GlobalPort.compose (poke none) (readFlag none true))
      (GlobalPort.compose (poke none) (readFlag none false))
      g ε := by
  refine ⟨flag_secure, poke_bound none, fun h => Set.disjoint_left.mp h writer_reserved rfl, ?_⟩
  intro g ε κ hε h
  obtain ⟨_, _, _, _, ha⟩ := h.dummy
  have hz : poll.PolyBounded 1 := by
    intro k z
    rw [Polynomial.eval_one]
    simp only [poll, ProbOracleComp.query]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have ht := ha ∅ poll 1 hz κ []
  have hev (b : Bool) (S : GlobalAdversary 2 parentQ parentR parentQ parentR Raw) :=
    flag_eval none b ∅ (bindTarget (B := Raw) (inside (childSlots ∪ writes))
      (GlobalPort.compose (poke none) (readFlag none b))) S
      (bindEnv (install (outside (childSlots ∪ writes) id ∅)) poll) κ ((), ()) rfl
      (fun _ => by cases b <;> rfl)
  rw [gAdvantage, hev, hev, Game.advantage_pure_true_left] at ht
  apply (not_le_of_gt hε)
  simpa [Game.failProbability] using ht

-- Assign component positions using paths in a static deployment.
private abbrev Path := SessionPath ℕ Bool
private abbrev Log := Stamped Path Calls

private def outerAt (i : Path) :
    GlobalHybridProtocol 1 Unit Bool Unit Unit Unit Bool (Inside {i} Calls) :=
  bindOuter (B := Inside {i} Calls) (Prod.mk ⟨i, rfl⟩) xorWithCoin

private def pair (p q : Path) :=
  bindTarget (B := Log) (inside ({p} ∪ {q})) (GlobalPort.compose
    (outerAt q) (atPosition (D := {p}) ⟨p, rfl⟩ coinReaderProto))

private def direct :
    GlobalExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
      (Unit ⊕ RoutedNetR Bool Unit) Unit Bool Calls := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun _ => StateT.lift (ProbOracleComp.query (Sum.inr ())) }

/-- The context uses its own direct connection, asks the adversary to make a direct call,
and activates the composite. The subroutine calls the setup before its parent does. -/
private def probe : GlobalEnvironment 1 Unit Bool Unit Bool Calls := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool ⊕ₒ Calls) (.inr ())
  let _ ← ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool ⊕ₒ Calls) (.inl (.inr ()))
  let r ← ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Bool ⊕ₒ Calls)
    (.inl (.inl (0, ())))
  return r.getD false

-- Inspect the final state of the actual execution machine, with the newest call first.
example (p q : Path) (κ : ℕ) (z : List Bool) :
    (gExecMachine traceSetup (pair p q) (bindAdv (Prod.mk .adversary) direct) κ ∅).runFrom
      (bindEnv (B := Log) (Prod.mk .environment) probe κ z) (((), ((), ())), []) =
        pure (true, (((), ((), ())),
          [Caller.component q, .component p, .adversary, .environment])) := by
  rfl

-- The authenticated composition theorem applies to different branches of one deployment.
example (p : Path) (owner : Path → Option (Fin 1)) {G : GlobalSetup Log} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    {π φ : GlobalProtocol 1 Unit Bool Unit Unit (Inside {p.child false} Calls)}
    (h : AuthEmulatesWithin G owner π φ g ε) :
    AuthEmulatesWithin G owner
      (GlobalPort.compose (outerAt (p.child true)) π)
      (GlobalPort.compose (outerAt (p.child true)) φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) 2)) := by
  have ho : (outerAt (p.child true)).PolyBounded 2 :=
    bindOuter_polyBounded (B := Inside {p.child true} Calls) _ xorWithCoin_polyBounded
  exact h.compose_children (p := p) (i := false) (j := true) ho id (by decide)
    (by rintro _ rfl; exact SessionPath.mem_subtree _)
    (by rintro _ rfl; exact SessionPath.mem_subtree _)

-- Two composed branches fit under their root. A different deployment needs no
-- information about the choices of labels or the depths of either branch.
example (p q : Path) (hne : p.root ≠ q.root) :
    Disjoint ((p.child false).subtree ∪ (p.child true).subtree) q.subtree :=
  (SessionPath.disjoint_of_root_ne hne).mono_left
    (Set.union_subset (p.subtree_child_subset false) (p.subtree_child_subset true))

-- Granting the entire parent subtree to a sibling would also grant the child's position.
example (p : Path) (i : Bool) : ¬ Disjoint (p.child i).subtree p.subtree := by
  intro hd
  have hm := (p.child i).mem_subtree
  exact Set.disjoint_left.mp hd hm (p.subtree_child_subset i hm)

end Positions

section Oracle

open ProgrammableRO GlobalPort

private abbrev Addr := ℕ
private abbrev Values := fun _ : Addr => Bool
private abbrev Oracle := Reply Bool Values
private abbrev Place := Position Bool 2
private abbrev controller (s : Bool) : Place := ⟨s, none⟩
private abbrev held := ({controller false, ⟨false, some 0⟩} : Set Place)
private abbrev parent := ({controller true} : Set Place)

-- Exercise a fresh read, a cache hit and an overwrite. The first of two conflicting
-- entries wins. The second batch restores the old bit.
example :
    (do
      let (v, s) ← read false 0 (empty : State Bool Values)
      let (w, t) ← read false 0 s
      let c := Caller.component (controller false)
      let (ok, r) := program c [⟨0, !v⟩, ⟨0, v⟩] t
      let (x, u) ← read false 0 r
      let (again, t') := program c [⟨0, v⟩] u
      let (y, _) ← read false 0 t'
      return (v == w && ok && x == !v && again && y == v)) =
    (fun _ => true) <$> ProbComp.uniform Bool := by
  let store (v : Bool) : State Bool Values :=
    ⟨Function.update (empty : State Bool Values).cells false
      (Function.update ((empty : State Bool Values).cells false) 0 (some v))⟩
  have miss : read false 0 (empty : State Bool Values) =
      (fun v => (v, store v)) <$> ProbComp.uniform Bool := rfl
  rw [miss, bind_map_left, ← bind_pure_comp]
  congr 1
  funext v
  cases v <;> rfl

-- The child writes false, then overwrites it with true.
private def childWriter : GlobalProtocol 2 Unit Bool Unit Unit (Inside held Oracle) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => StateT.lift (do
          let c : ↥held := ⟨controller false, by simp [held]⟩
          let ok ← ProbOracleComp.query (spec := Inside held Oracle)
            (c, .program [⟨0, false⟩])
          let again ← ProbOracleComp.query (spec := Inside held Oracle)
            (c, .program [⟨0, true⟩])
          return some (ok && again))
      | .inr _ => pure () }

-- The parent writes false at the same address under its own session identifier.
private def parentWriter :
    GlobalHybridProtocol 2 Unit Bool Unit Unit Unit Bool (Inside parent Oracle) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => StateT.lift (do
          let c : ↥parent := ⟨controller true, rfl⟩
          let ok ← ProbOracleComp.query (spec := partySpec 2 Unit Bool ⊕ₒ Inside parent Oracle)
            (.inr (c, .program [⟨0, false⟩]))
          let r ← ProbOracleComp.query (spec := partySpec 2 Unit Bool ⊕ₒ Inside parent Oracle)
            (.inl (1, ()))
          return some (ok && r.getD false))
      | .inr _ => pure () }

-- The adversary tries to program the session through corrupted party zero's position.
private def tryWrite :
    ScopedAdv (held ∪ parent) Position.party Unit Bool parentQ parentR Oracle :=
  fun _ C => {
    State := Unit
    init := pure ()
    handle := fun _ => if h : 0 ∈ C then
      StateT.lift (ProbOracleComp.query (spec := netSpec parentQ parentR ⊕ₒ
        Inside (access (held ∪ parent) Position.party C) Oracle) (.inr
        (⟨.component ⟨false, some 0⟩, Or.inl (by simp [held, controller]), 0, h, rfl⟩,
          .program [⟨0, false⟩])))
      else pure false }

private def inspectBoth : GlobalEnvironment 2 Unit Bool Unit Bool Oracle := fun _ _ => do
  let forged ← ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Bool ⊕ₒ Oracle)
    (.inl (.inr ()))
  let r ← ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Bool ⊕ₒ Oracle)
    (.inl (.inl (1, ())))
  let a ← ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Bool ⊕ₒ Oracle)
    (.inr (.read false 0))
  let b ← ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Bool ⊕ₒ Oracle)
    (.inr (.read true 0))
  return !forged && r.getD false && a && !b

-- Both sessions share one live setup. The environment observes the different answers.
example (κ : ℕ) (z : List Bool) :
    Disjoint held parent ∧
    GlobalExec (resource 2 Bool Values)
      (bindTarget (inside (held ∪ parent)) (GlobalPort.compose parentWriter childWriter))
      (routeAccess tryWrite) {0} (bindEnv (Prod.mk .environment) inspectBoth) κ z =
        pure true := by
  constructor
  · simp [held, parent, controller]
  · let M := gExecMachine (resource 2 Bool Values)
      (bindTarget (inside (held ∪ parent)) (GlobalPort.compose parentWriter childWriter))
      (routeAccess tryWrite) κ {0}
    let s : M.State := (((), ((), ())), empty)
    let t : M.State := (((), ((), ())), commit false [⟨0, true⟩]
      (commit false [⟨0, false⟩] (commit true [⟨0, false⟩] empty)))
    have denied : (M.handle (.inl (.inr ()))).run s = pure (false, s) := by rfl
    have both : (M.handle (.inl (.inl (1, ())))).run s = pure (some true, t) := by rfl
    have visible (i : Bool) :
        (M.handle (.inr (.environment, .read i 0))).run t = pure (!i, t) := by cases i <;> rfl
    change M.run (bindEnv (B := Stamped Place Oracle) (Prod.mk .environment) inspectBoth κ z) = _
    have hi : M.init = pure s := rfl
    simp only [Machine.run, Machine.link, hi, ProbOracleComp.sample_pure, pure_bind,
      bindEnv, inspectBoth, GlobalPort.rename, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, onRight,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      denied, both, visible]
    rfl

-- A real reader has no controller connection. Its ideal replacement reinstalls exactly
-- the value returned by the live resource, even on an address read before activation.
private abbrev unprivileged := held \ {controller false}

private def reader : GlobalProtocol 2 Unit Bool Unit Unit (Inside unprivileged Oracle) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => StateT.lift (do
          let p : ↥unprivileged := ⟨⟨false, some 0⟩, by simp [unprivileged, held, controller]⟩
          let b ← ProbOracleComp.query (spec := Inside unprivileged Oracle) (p, .read false 0)
          return some b)
      | .inr _ => pure () }

-- A denied write would force the ideal output to false.
private def reinstall : GlobalProtocol 2 Unit Bool Unit Unit (Inside held Oracle) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => StateT.lift (do
          let c : ↥held := ⟨controller false, by simp [held]⟩
          let b ← ProbOracleComp.query (spec := Inside held Oracle) (c, .read false 0)
          let ok ← ProbOracleComp.query (spec := Inside held Oracle) (c, .program [⟨0, b⟩])
          return some (ok && b))
      | .inr _ => pure () }

private abbrev realReader := reserve (D := held) false reader
private abbrev deployed (π : GlobalProtocol 2 Unit Bool Unit Unit (Inside held Oracle)) :=
  bindTarget (B := Stamped Place Oracle) (inside held) π

private theorem same_step (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (s : State Bool Values) :
    let G := resource 2 Bool Values κ
    G.runFrom (((deployed realReader κ C).handle (.inl (i, ()))).run ()) s =
      G.runFrom (((deployed reinstall κ C).handle (.inl (i, ()))).run ()) s := by
  let G := resource 2 Bool Values κ
  let Q := Stamped Place Oracle
  let ask (p : Place) : ProbOracleComp Q Bool :=
    ProbOracleComp.query (spec := Q) (.component p, .read false 0)
  let write (b : Bool) : ProbOracleComp Q Bool :=
    ProbOracleComp.query (spec := Q) (.component (controller false), .program [⟨0, b⟩])
  change G.runFrom ((ask ⟨false, some 0⟩ >>= fun b => pure (some b)) >>= fun x =>
      pure (x, ())) s =
    G.runFrom ((ask (controller false) >>= fun b => write b >>= fun ok => pure (some (ok && b))) >>=
      fun x => pure (x, ())) s
  have hw (b : Bool) (r : State Bool Values) :
      G.runFrom (write b) r = pure (true, commit false [⟨0, b⟩] r) := by
    erw [Machine.runFrom_query]
    rfl
  conv_lhs => erw [Machine.runFrom_bind, Machine.runFrom_bind]
  conv_rhs => erw [Machine.runFrom_bind, Machine.runFrom_bind]
  have hr (p : Place) : G.runFrom (ask p) s = ProbOracleComp.sample (read false 0 s) := by
    erw [Machine.runFrom_query]
    rfl
  simp only [hr, Machine.runFrom_pure]
  let draw : ProbOracleComp OracleSpec.empty (Bool × State Bool Values) :=
    ProbOracleComp.sample (read false 0 s)
  have post (x : Bool × State Bool Values) :
      G.runFrom (write x.1 >>= fun ok => pure (some (ok && x.1))) x.2 =
        pure (some x.1, commit false [⟨0, x.1⟩] x.2) := by
    erw [Machine.runFrom_bind, hw]
    rfl
  have eq : (draw >>= fun x => pure (some x.1, x.2)) =
      (draw >>= fun x => pure (some x.1, commit false [⟨0, x.1⟩] x.2)) := by
    unfold draw
    cases h : s.cells false 0 with
    | some b =>
      rw [read_hit _ _ _ _ h]
      simp [commit, patch, ← h]
    | none =>
      simp [ProgrammableRO.read, h, commit, patch, Function.update_idem]
  have step : (draw >>= fun x => pure (some x.1, x.2)) =
      (draw >>= fun x => G.runFrom (write x.1 >>= fun ok => pure (some (ok && x.1))) x.2) := by
    simp only [post]
    exact eq
  erw [step]
  rfl

private theorem same_machine (κ : ℕ) (C : Finset (Fin 2)) :
    let M := fun π => (shareRight (routeCorrupt C (deployed π κ C))).comp
      (resource 2 Bool Values κ)
    M realReader = M reinstall := by
  dsimp only [Machine.comp]
  congr 1
  funext q s
  rcases s with ⟨u, st⟩
  rcases q with (⟨i, _⟩ | ⟨i, _⟩ | _) | _
  · by_cases h : i ∈ C
    · simp only [shareRight, routeCorrupt, h, ↓reduceIte]; rfl
    · simp only [shareRight, routeCorrupt, h, ↓reduceIte]
      erw [same_step κ C i st]
      rfl
  · by_cases h : i ∈ C
    · simp only [shareRight, routeCorrupt, routeNet, h, ↓reduceIte]
      erw [StateT.run_map, StateT.run_map, Machine.runFrom_map, Machine.runFrom_map,
        same_step κ C i st]
      rfl
    · simp only [shareRight, routeCorrupt, routeNet, h, ↓reduceIte]; rfl
  · rfl
  · rfl

private theorem reader_secure :
    AuthEmulatesWithin (resource 2 Bool Values) Position.party realReader reinstall
      (Polynomial.X * (1 + 2) + (1 + 1)) (fun _ _ _ => 0) := by
  suffices h : AuthEmulatesDummyWithin (resource 2 Bool Values) Position.party
      realReader reinstall 1 (fun _ _ => 0) from h.emulates
  let S : ScopedAdv held Position.party networkQ networkR networkQ networkR Oracle :=
    fun k c => gDummyAdversary 2 _ _ (Inside (access held Position.party c) Oracle) k c
  refine ⟨S, fun k c => gDummyAdversary_polyBounded 2 _ _
    (Inside (access held Position.party c) Oracle) k c, ?_⟩
  intro C Z pZ hZ κ z
  rw [routeAccess_gDummyAdversary (B := Oracle) held Position.party, gAdvantage]
  apply no_gap
  rw [gExec_dummyAdversary, gExec_dummyAdversary, ← Machine.run_comp, ← Machine.run_comp]
  exact congrArg (fun M => Machine.run M _) (same_machine κ C)

-- The parent writes to its own session and then reads through the child.
example : ∃ g, AuthEmulatesWithin (resource 2 Bool Values) Position.party
    (GlobalPort.compose parentWriter realReader)
    (GlobalPort.compose parentWriter reinstall) g (fun _ _ _ => 0) := by
  have hp : parentWriter.PolyBounded 2 := by
    intro κ C
    rw [Polynomial.eval_ofNat]
    refine ⟨.pure _ _, ?_⟩
    rintro (p | _) s
    · dsimp only [parentWriter]
      erw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0)
    · exact .pure _ _
  let root : Path := ⟨0, []⟩
  refine ⟨_, reader_secure.compose_children (p := root) (i := false) (j := true)
    hp (fun i => root.child i.sid) (by decide) ?_ ?_⟩
  · rintro _ (rfl | h)
    · exact SessionPath.mem_subtree _
    · cases Set.mem_singleton_iff.mp h
      exact SessionPath.mem_subtree _
  · rintro _ rfl
    exact SessionPath.mem_subtree _

-- Retain the real execution's output and cache together. The address space is infinite.
-- After a controller batch, an arbitrary continuation without the controller preserves
-- the installed answers and increases the cover by at most its own query budget.
example (A : ScopedAdv held Position.party Unit Bool networkQ networkR Oracle)
    (C : Finset (Fin 2))
    (Z : GlobalEnvironment 2 Unit Bool Unit Bool (Inside (outside held Position.party C) Oracle))
    (κ : ℕ) (z : List Bool) {qA qZ : ℕ}
    (ha : (A κ C).IsBounded qA) (hz : OracleComp.IsQueryBounded (Z κ z) qZ) :
    let K := kernel 2 false Values κ
    let joint := ProbOracleComp.runWith K (realClient (D := held) (t := false)
      (by simp [held, controller]) reader A C Z κ z) empty
    let k := ucAbsorbBound (ucAbsorbBound qZ qA) 1
    (GlobalExec (resource 2 Bool Values) (deployed realReader) (routeAccess A) C
      (bindEnv (install (outside held Position.party C)) Z) κ z).eval = joint.map Prod.fst ∧
    ∀ b s, (b, s) ∈ joint.support → Covered false k s ∧
      ∀ (w : Writes Values) (P : ProbOracleComp (Inside (others 2 false) Oracle) Bool)
        q, ProbOracleComp.IsQueryBounded P q → ∀ y t,
        (y, t) ∈ (ProbOracleComp.runWith K P (commit false w s)).support →
        Covered false (k + w.length + q) t ∧
        ∀ x v, (commit false w s).cells false x = some v → t.cells false x = some v := by
  have ht : (⟨false, none⟩ : Place) ∈ held := by simp [held, controller]
  have hp : (reader κ C).IsBounded 1 := by
    refine ⟨.pure _ _, ?_⟩
    rintro (p | _) s
    · dsimp only [reader]
      erw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0)
    · exact .pure _ _
  refine ⟨globalExec_eq ht reader A C Z κ z, ?_⟩
  intro b s hs
  have h := globalExec_covered ht reader A C Z κ z hp ha hz hs
  exact ⟨h, fun w P q hq y t hy => ⟨(h.commit w).run κ q P hq y t hy,
    preserves_cached false κ P _ y t hy⟩⟩

-- Concrete `Game.IndistinguishableWithin` transfer from `reader_secure` (`AuthEmulatesWithin`),
-- including `authApplication_indistinguishableWithin` on the compiled `gGame` application.
example (AQ AR : Type)
    (A : ScopedAdv held Position.party AQ AR
      (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) (Reply Bool Values))
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ScopedAdv held Position.party AQ AR
        (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) (Reply Bool Values),
      (∀ κ C, (S κ C).IsBounded ((Polynomial.X * (1 + 2) + (1 + 1)).eval (κ + qA κ))) ∧
      Cslib.Crypto.Game.IndistinguishableWithin
        (authGame Position.party (resource 2 Bool Values) realReader (routeAccess A))
        (authGame Position.party (resource 2 Bool Values) reinstall (routeAccess S))
        (authWithinCalls Position.party) (fun _ _ => 0) ∧
      Cslib.Crypto.Game.IndistinguishableWithin
        (fun test κ => gGame (resource 2 Bool Values)
          (bindTarget (inside held) realReader) (routeAccess A) (appTest test) κ)
        (fun test κ => gGame (resource 2 Bool Values)
          (bindTarget (inside held) reinstall) (routeAccess S) (appTest test) κ)
        gWithinCalls (fun _ _ => 0) := by
  obtain ⟨S, hS, hInd⟩ := authEmulatesWithin_to_game reader_secure A qA hA
  refine ⟨S, hS, ?_, ?_⟩
  · simpa using hInd
  · simpa using authApplication_indistinguishableWithin hInd

end Oracle

section ConcreteTransfers

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GlobalPort

-- Sharp `1 / 2` non-programmability separation against `ignoreStamp Unit coinSetup` at `qZ = 2`.
example (S : _) (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
        (authDummyGame (fun _ => none) (ignoreStamp Unit coinSetup)
          (atPosition (D := (Set.univ : Set Unit)) ⟨(), trivial⟩ coinReaderProto))
        (authGame (fun _ => none) (ignoreStamp Unit coinSetup) indepCoinFunc.toGlobalProtocol S)
        (authWithinCalls (fun _ => none)) (fun _ _ => (1 / 3 : NNReal)) :=
  not_authIndistinguishableWithin_stampedCoinSetup
    (D := (Set.univ : Set Unit)) ⟨(), trivial⟩ (fun _ => none) S κ (by norm_num)

-- Zero-error dummy emulation of `tagWriteProto` by `tagIdleProto` on `{false}`, application
-- specialization directly on `gDummyAdversary` (not `routeAccess`), and disjoint concrete
-- composition with `tagReadHybrid` on `{true}` (discharging `IsBounded 2` directly).
example :
    ∃ S_D : ScopedAdv ({false} : Set Bool) (fun _ => none)
        (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
        (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (fun _ : Bool => Bool),
      Game.IndistinguishableWithin
        (fun test κ => gGame tagFlagSetup (bindTarget (inside ({false} : Set Bool)) tagWriteProto)
          (gDummyAdversary 1 _ _ _) (appTest test) κ)
        (fun test κ => gGame tagFlagSetup (bindTarget (inside ({false} : Set Bool)) tagIdleProto)
          (routeAccess S_D) (appTest test) κ)
        gWithinCalls (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (authDummyGame (fun _ => none) tagFlagSetup
          (GlobalPort.compose (tagReadHybrid ({true} : Set Bool) ⟨true, rfl⟩) tagWriteProto))
        (authGame (fun _ => none) tagFlagSetup
          (GlobalPort.compose (tagReadHybrid ({true} : Set Bool) ⟨true, rfl⟩) tagIdleProto)
          (routeAccess (authHybridSim ({false} : Set Bool) ({true} : Set Bool)
            (fun _ => none) S_D)))
        (authWithinCalls (fun _ => none)) (fun _ _ => 0) := by
  obtain ⟨S_D, hSD, hInd⟩ :=
    authEmulatesDummyWithin_to_game authEmulatesDummyWithin_tagWrite_tagIdle
  have hApp := authApplication_indistinguishableWithin hInd
  have hdisj : Disjoint ({false} : Set Bool) ({true} : Set Bool) := by simp
  have ⟨_, hComp⟩ := authCompose_dummy_indistinguishableWithin
    (tagReadHybrid_isBounded ({true} : Set Bool) ⟨true, rfl⟩) hdisj (fun κ => hSD κ) hInd
  exact ⟨S_D, by simpa using hApp, by simpa using hComp⟩

-- Concrete sibling-branch composition via `authCompose_children_indistinguishableWithin` on
-- `tagReadHybrid` (`{true}`) over `tagWriteProto` / `tagIdleProto` (`{false}`).
example (AQ AR : Type)
    (A : ScopedAdv (({false} : Set Bool) ∪ {true}) (fun _ => none) AQ AR
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) (fun _ : Bool => Bool))
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ScopedAdv (({false} : Set Bool) ∪ {true}) (fun _ => none) AQ AR
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) (fun _ : Bool => Bool),
      (∀ κ C, (S κ C).IsBounded (gCompSimBound (1 + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame (fun _ => none) tagFlagSetup
          (GlobalPort.compose (tagReadHybrid ({true} : Set Bool) ⟨true, rfl⟩) tagWriteProto)
          (routeAccess A))
        (authGame (fun _ => none) tagFlagSetup
          (GlobalPort.compose (tagReadHybrid ({true} : Set Bool) ⟨true, rfl⟩) tagIdleProto)
          (routeAccess S))
        (authWithinCalls (fun _ => none)) (fun _ _ => 0) := by
  obtain ⟨S_D, hSD, hInd⟩ :=
    authEmulatesDummyWithin_to_game authEmulatesDummyWithin_tagWrite_tagIdle
  let root : SessionPath Unit Bool := ⟨(), []⟩
  have ⟨hSB, hComp⟩ := authCompose_children_indistinguishableWithin (p := root)
    (tagReadHybrid_isBounded ({true} : Set Bool) ⟨true, rfl⟩)
    (fun b => root.child b) Bool.false_ne_true
    (fun _ hx => by rcases hx with rfl; exact SessionPath.mem_subtree _)
    (fun _ hy => by rcases hy with rfl; exact SessionPath.mem_subtree _)
    (fun κ => hSD κ) hInd A hA
  exact ⟨_, by simpa using hSB, by simpa using hComp⟩

-- Overlapping setup region `E = {false}` breaks composition with concrete advantage `1` even
-- though `tagReadHybrid {false} ⟨false, rfl⟩` satisfies the outer `IsBounded 2` call budget.
example (S : _) (κ : ℕ) :
    (∀ C, (tagReadHybrid ({false} : Set Bool) ⟨false, rfl⟩ κ C).IsBounded 2) ∧
    ¬ Game.IndistinguishableWithin
        (authDummyGame (fun _ => none) tagFlagSetup
          (GlobalPort.compose (tagReadHybrid ({false} : Set Bool) ⟨false, rfl⟩) tagWriteProto))
        (authGame (fun _ => none) tagFlagSetup
          (GlobalPort.compose (tagReadHybrid ({false} : Set Bool) ⟨false, rfl⟩) tagIdleProto) S)
        (authWithinCalls (fun _ => none)) (fun _ _ => (1 / 2 : NNReal)) :=
  ⟨tagReadHybrid_isBounded ({false} : Set Bool) ⟨false, rfl⟩ κ,
    not_authCompose_indistinguishableWithin_overlap S κ (by norm_num)⟩

end ConcreteTransfers

/-! ### Strict-PPT witnesses for `UC.PPT.GlobalSetup` -/

section StrictPPTGlobalSetup

open Cslib.Probability Turing.MultiTapeTM

private abbrev unitPort : WordPort Unit Unit :=
  WordPort.ofDecoder Decoder.unit Decoder.unit

private abbrev coinSetupPort : WordPort Unit Bool :=
  WordPort.ofDecoder Decoder.unit Decoder.bool

private abbrev coinSetupInterface : WordInterface (netSpec Unit Bool) :=
  WordInterface.net coinSetupPort

private abbrev coinPartyPort : WordPort (Fin 1 × Unit) (Option Bool) :=
  WordPort.party (n := 1) coinSetupPort

private abbrev unitCodec : WordCodec Unit :=
  WordCodec.ofDecoder Decoder.unit

private abbrev boolCodec : WordCodec Bool :=
  WordCodec.ofDecoder Decoder.bool

private theorem isOraclePPTOn_constQuery {α ι : Type} {I : ι → Type} {encIn : α ↪ List Bool}
    (iI : WordInterface I) (q : ι) {limit : α → ℕ}
    (hlim : ComputableInPolyTime limit encIn encUnary) :
    IsOraclePPTOn (Operation := iI.Channel) encIn encBits
      (fun x => iI.reply q <$> ProbOracleComp.lowerWith iI (limit x) (ProbOracleComp.query q)) :=
  iI.isOraclePPTOn_lowerWith_query (query := fun _ => q) (limit := limit)
    (ComputableInPolyTime.const (iI.channel q)) (ComputableInPolyTime.const (iI.request q)) hlim

private theorem isReplyBounded_coinProto {ιI : Type} {I : ιI → Type}
    (M : ℕ → Finset (Fin 1) → Machine I (protocolSpec 1 Unit Bool Unit Unit))
    (iI : WordInterface I) :
    Machine.IsReplyBounded M iI (WordInterface.protocol coinPartyPort unitPort) := by
  refine ⟨fun _ => 2, PolyBounded.const 2, fun _ q _ x _ => ?_⟩
  rcases q with ⟨_, _⟩ | _
  · rcases x with ⟨o, _⟩
    change (coinPartyPort.reply o).length ≤ 2
    rcases o with _ | (_ | _) <;> decide
  · rcases x with ⟨u, _⟩
    change (encUnit u).length ≤ 2
    cases u; decide

private theorem coinSetup_isPPT : coinSetup.IsPPT coinSetupInterface := by
  refine ⟨{
    codec := fun _ _ => boolCodec
    init := by
      have h : IsPPTOn (encPPTParam 0) encBits
          (fun _ : PPTParam 0 => encBool <$> ProbComp.uniform Bool) :=
        (isPPTOn_uniform_bool (encPPTParam 0)).map
          (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) fun _ => rfl)
      have hcoin : ((fun r : Fin 2 => decide (r.val = 1)) <$> ProbComp.unifFin 1).eval =
          (ProbComp.uniform Bool).eval := by
        ext b
        cases b <;>
          simp only [ProbComp.eval_map, ProbComp.eval_unifFin, ProbComp.eval_uniform, PMF.map_apply,
            Probability.PMF.uniformOfFintype_apply, tsum_fintype, Fin.sum_univ_two] <;>
          norm_num
      refine h.congr fun _ => ?_
      rw [ProbComp.eval_map, ProbComp.eval_map]
      change PMF.map encBool (ProbComp.uniform Bool).eval =
        PMF.map encBool ((fun r : Fin 2 => decide (r.val = 1)) <$> ProbComp.unifFin 1).eval
      rw [hcoin]
    handle := by
      have hstep : ComputableInPolyTime
          (fun (⟨_, _, state⟩ : PPTParam 0 × (Unit × List Bool) × List Bool) =>
            (encBool (Decoder.bool.decode state), encBool (Decoder.bool.decode state)))
          (encHandlerCall (encPPTParam 0) (encFinite coinSetupInterface.Channel) encBits)
          (encProd encBits encBits) := by
        have := Decoder.bool.computableInPolyTime
        unfold encHandlerCall
        realize_ppt
      exact hstep.isOraclePPTOn.congr fun _ _ _ _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bool
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p req s result hr => by
      dsimp only [wordHandle, coinSetup, boolCodec, WordCodec.ofDecoder] at hr
      obtain ⟨⟨_, b⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      let s' : Bool := s
      change (encBool b).length ≤ (encBool s').length + 0
      cases b <;> cases s' <;> decide }⟩

private theorem coinSetup_isReplyBounded :
    Machine.IsReplyBounded (n := 0) (fun κ _ => coinSetup κ) WordInterface.empty
      coinSetupInterface := by
  refine ⟨fun _ => 1, PolyBounded.const 1, fun p q s x _ => ?_⟩
  rcases x with ⟨b, _⟩
  change (encBool b).length ≤ 1
  cases b <;> decide

private theorem isPPT_unitStateProto {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    (body : ProbOracleComp I (Option Bool))
    (hPPT : IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 1)
        (encFinite (WordInterface.protocol coinPartyPort unitPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => (fun r => (coinPartyPort.reply r, encUnit ())) <$>
        ProbOracleComp.lowerWith iI x.1.replyBound body)) :
    Machine.IsPPTFamily (n := 1)
      (fun _ _ => {
        State := Unit
        init := pure ()
        handle
          | .inl (_, _) => StateT.lift body
          | .inr _ => pure () })
      iI (WordInterface.protocol coinPartyPort unitPort) := by
  let M : ℕ → Finset (Fin 1) → Machine I (protocolSpec 1 Unit Bool Unit Unit) :=
    fun _ _ => {
      State := Unit
      init := pure ()
      handle
        | .inl (_, _) => StateT.lift body
        | .inr _ => pure () }
  let iOut := WordInterface.protocol coinPartyPort unitPort
  let EIn := encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits
  refine ⟨{
    codec := fun _ _ => unitCodec
    init := by simp only [map_pure]; realize_ppt
    handle := ?_
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p req s result hr => by
      dsimp only [wordHandle] at hr
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact Nat.le_refl _ }⟩
  refine IsOraclePPTOn.finite_cases (Operation := iI.Channel)
    (input := EIn) (output := encProd encBits encBits)
    (Tag := iOut.Channel) (tagEncoding := encFinite _)
    (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch)
    (branch := fun ch ⟨p, ⟨_, w⟩, state⟩ =>
      wordHandle M iI iOut (fun _ _ => unitCodec) p (ch, w) state)
    (by unfold EIn encHandlerCall; realize_ppt) fun ch => ?_
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · refine hPPT.congr fun ⟨p, ⟨_, w⟩, state⟩ _ _ _ => ?_
    simp only [M, iOut, wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      StateT.run_lift, bind_pure_comp, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      Functor.map_map]
    rfl
  · exact (ComputableInPolyTime.const (encUnit (), encUnit ())).isOraclePPTOn.congr
      fun _ _ _ _ => rfl

private theorem coinReaderProto_isPPT :
    coinReaderProto.IsPPT coinPartyPort unitPort coinSetupInterface := by
  let EIn := encHandlerCall (encPPTParam 1)
    (encFinite (WordInterface.protocol coinPartyPort unitPort).Channel) encBits
  refine isPPT_unitStateProto (iI := coinSetupInterface)
    (some <$> ProbOracleComp.query (spec := netSpec Unit Bool) ()) ?_
  have hq := isOraclePPTOn_constQuery (encIn := EIn) coinSetupInterface ()
    (limit := fun x => x.1.replyBound) (by unfold EIn encHandlerCall; fun_prop)
  have hmap : ComputableInPolyTime (fun w : List Bool =>
      (coinPartyPort.reply (some (Decoder.bool.decode w)), encUnit ())) encBits
      (encProd encBits encBits) := by
    have := Decoder.bool.computableInPolyTime
    realize_ppt [coinPartyPort, WordPort.party, coinSetupPort, WordPort.ofDecoder]
  refine (hq.map hmap).congr fun _ _ _ _ => ?_
  simp only [coinSetupInterface, coinSetupPort, WordPort.ofDecoder, WordInterface.net,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
  rfl

private theorem xorWithCoin_isPPT :
    xorWithCoin.IsPPT coinPartyPort unitPort coinPartyPort coinSetupInterface := by
  let iIn := (WordInterface.net coinPartyPort).sum coinSetupInterface
  let iOut := WordInterface.protocol coinPartyPort unitPort
  let EIn := encHandlerCall (encPPTParam 1) (encFinite iOut.Channel) encBits
  refine isPPT_unitStateProto (iI := iIn) (do
      let subOut ← ProbOracleComp.query
        (spec := partySpec 1 Unit Bool ⊕ₒ netSpec Unit Bool) (.inl ((0 : Fin 1), ()))
      let gBit ← ProbOracleComp.query
        (spec := partySpec 1 Unit Bool ⊕ₒ netSpec Unit Bool) (.inr ())
      return subOut.map (fun b => decide (b = gBit))) ?_
  have hqSub := isOraclePPTOn_constQuery (encIn := EIn) iIn (.inl ((0 : Fin 1), ()))
    (limit := fun x => x.1.replyBound) (by unfold EIn encHandlerCall; fun_prop)
  have hqG := isOraclePPTOn_constQuery (encIn := EIn) iIn (.inr ())
    (limit := fun x => x.1.replyBound) (by unfold EIn encHandlerCall; fun_prop)
  let combine : ((PPTParam 1 × (iOut.Channel × List Bool) × List Bool) × List Bool) →
      List Bool → List Bool × List Bool := fun pair wG =>
    (coinPartyPort.reply ((coinPartyPort.replyDecoder.decode pair.2).map
      (fun b => decide (b = Decoder.bool.decode wG))), encUnit ())
  have hpost : ComputableInPolyTime
      (fun p : ((PPTParam 1 × (iOut.Channel × List Bool) × List Bool) × List Bool) × List Bool =>
        combine p.1 p.2)
      (encProd (encProd EIn encBits) encBits) (encProd encBits encBits) := by
    have := coinPartyPort.replyDecoder.computableInPolyTime
    have := Decoder.bool.computableInPolyTime
    unfold combine EIn encHandlerCall
    realize_ppt [coinPartyPort, WordPort.party, coinSetupPort, WordPort.ofDecoder]
  have hdecP (r : Option Bool) :
      coinPartyPort.replyDecoder.decode (iIn.reply (.inl ((0 : Fin 1), ())) r) = r :=
    coinPartyPort.replyDecoder.decode_enc r
  have hdecG (b : Bool) : Decoder.bool.decode (iIn.reply (.inr ()) b) = b :=
    Decoder.bool.decode_enc b
  refine (hqSub.bind_with
      (second := fun x wSub => combine (x, wSub) <$>
        (iIn.reply (.inr ()) <$> ProbOracleComp.lowerWith iIn x.1.replyBound
          (ProbOracleComp.query (spec := partySpec 1 Unit Bool ⊕ₒ netSpec Unit Bool) (.inr ()))))
      ((hqG.preprocess (ComputableInPolyTime.fst EIn encBits)).map_with (f := combine)
        hpost)).congr fun _ _ _ _ => ?_
  simp only [combine, iIn, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hdecP, hdecG]

/-- Stateful global adversary querying `coinSetup` on each activation, storing the observed bit,
and forwarding the routed network query unchanged. -/
private def probeCoinGAdv :
    GlobalExecAdversary 1 Unit Bool Unit Unit
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (netSpec Unit Bool) :=
  fun _ _ => {
    State := Bool
    init := pure false
    handle := fun q _ => do
      let c ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 1 Unit Unit)
        (RoutedNetR Bool Unit) ⊕ₒ netSpec Unit Bool) (.inr ())
      let r ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 1 Unit Unit)
        (RoutedNetR Bool Unit) ⊕ₒ netSpec Unit Bool) (.inl q)
      pure (r, c) }

private theorem probeCoinGAdv_isPPT :
    probeCoinGAdv.IsPPT (WordPort.sum coinPartyPort unitPort)
      (WordPort.sum coinPartyPort unitPort) coinSetupInterface := by
  let netP := WordPort.sum coinPartyPort unitPort
  let iIn := (WordInterface.net netP).sum coinSetupInterface
  let EIn := encHandlerCall (encPPTParam 1) (encFinite Unit) encBits
  refine ⟨{
    codec := fun _ _ => boolCodec
    init := by simp only [probeCoinGAdv, map_pure]; realize_ppt
    handle := ?_
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bool
    growth := fun _ _ => 1
    growth_poly := PolyBounded.const 1
    preserve := fun p req s result hr => by
      dsimp only [wordHandle, probeCoinGAdv, boolCodec, WordCodec.ofDecoder] at hr
      obtain ⟨y, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      have hlen : (encBool y.2).length ≤ 1 := by cases y.2 <;> decide
      exact hlen.trans (Nat.le_add_left _ _) }⟩
  have hqG := isOraclePPTOn_constQuery (encIn := EIn) iIn (.inr ())
    (limit := fun x => x.1.replyBound) (by unfold EIn encHandlerCall; fun_prop)
  have hqNet : IsOraclePPTOn (Operation := iIn.Channel) EIn encBits
      (fun ⟨p, ⟨_, w⟩, _⟩ =>
        iIn.reply (iIn.decodeQuery (.inl ()) w) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query (iIn.decodeQuery (.inl ()) w))) :=
    iIn.isOraclePPTOn_lowerWith_decodeQuery (ComputableInPolyTime.const (Sum.inl ()))
      (by unfold EIn encHandlerCall; realize_ppt) (by unfold EIn encHandlerCall; realize_ppt)
  let swapOut : ((PPTParam 1 × (Unit × List Bool) × List Bool) × List Bool) →
      List Bool → List Bool × List Bool := fun pair wNet => (wNet, pair.2)
  have hswap : ComputableInPolyTime
      (fun p : ((PPTParam 1 × (Unit × List Bool) × List Bool) × List Bool) × List Bool =>
        swapOut p.1 p.2)
      (encProd (encProd EIn encBits) encBits) (encProd encBits encBits) := by
    unfold swapOut EIn encHandlerCall; fun_prop
  refine (hqG.bind_with
      (second := fun x wG =>
        let ⟨p, ⟨_, w⟩, _⟩ := x
        swapOut (x, wG) <$>
          (iIn.reply (iIn.decodeQuery (.inl ()) w) <$>
            ProbOracleComp.lowerWith iIn p.replyBound
              (ProbOracleComp.query (iIn.decodeQuery (.inl ()) w))))
      ((hqNet.preprocess (ComputableInPolyTime.fst EIn encBits)).map_with (f := swapOut)
        hswap)).congr fun ⟨p, ⟨_, w⟩, state⟩ _ _ _ => ?_
  simp only [swapOut, wordHandle, probeCoinGAdv, iIn, netP, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply]
  rfl

private theorem probeCoinGAdv_isReplyBounded :
    Machine.IsReplyBounded probeCoinGAdv
      ((WordInterface.net (WordPort.sum coinPartyPort unitPort)).sum coinSetupInterface)
      (WordInterface.net (WordPort.sum coinPartyPort unitPort)) := by
  refine ⟨fun _ => 3, PolyBounded.const 3, fun p q s x _ => ?_⟩
  rcases x with ⟨r, _⟩
  change ((WordPort.sum coinPartyPort unitPort).reply r).length ≤ 3
  cases r with
  | inl o => rcases o with _ | (_ | _) <;> decide
  | inr u => cases u; decide

/-- Input-reading global environment: queries party `0` and `coinSetup` directly, and checks
whether party `0`'s output matches `xor gBit (z.headD false)`. -/
private def auxXorCoinEnv {AdvQ AdvR : Type} :
    GlobalEnvironment 1 Unit Bool AdvQ AdvR (netSpec Unit Bool) := fun _ z => do
  let r ← ProbOracleComp.query
    (spec := execSpec 1 Unit Bool AdvQ AdvR ⊕ₒ netSpec Unit Bool) (.inl (.inl ((0 : Fin 1), ())))
  let gBit ← ProbOracleComp.query
    (spec := execSpec 1 Unit Bool AdvQ AdvR ⊕ₒ netSpec Unit Bool) (.inr ())
  return decide (r = some (xor gBit (z.headD false)))

private theorem auxXorCoinEnv_isPPT {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (auxXorCoinEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT coinPartyPort adv coinSetupInterface := by
  let iE := (WordInterface.exec coinPartyPort adv).sum coinSetupInterface
  have hqP := isOraclePPTOn_constQuery (encIn := encEnvParam) iE (.inl (.inl ((0 : Fin 1), ())))
    (limit := EnvParam.replyBound) (by fun_prop)
  have hqG := isOraclePPTOn_constQuery (encIn := encEnvParam) iE (.inr ())
    (limit := EnvParam.replyBound) (by fun_prop)
  let decideOut : (EnvParam × List Bool) → List Bool → Bool := fun pair wG =>
    decide (coinPartyPort.replyDecoder.decode pair.2 =
      some (xor (Decoder.bool.decode wG) (pair.1.aux.headD false)))
  have hpost : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      decideOut p.1 p.2)
      (encProd (encProd encEnvParam encBits) encBits) encBool := by
    have := coinPartyPort.replyDecoder.computableInPolyTime
    have := Decoder.bool.computableInPolyTime
    unfold decideOut
    realize_ppt [coinPartyPort, WordPort.party, coinSetupPort, WordPort.ofDecoder]
  have hdecP (r : Option Bool) :
      coinPartyPort.replyDecoder.decode (iE.reply (.inl (.inl ((0 : Fin 1), ()))) r) = r :=
    coinPartyPort.replyDecoder.decode_enc r
  have hdecG (b : Bool) : Decoder.bool.decode (iE.reply (.inr ()) b) = b :=
    Decoder.bool.decode_enc b
  refine (hqP.bind_with
      (second := fun e wP => decideOut (e, wP) <$>
        (iE.reply (.inr ()) <$> ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR ⊕ₒ netSpec Unit Bool)
            (.inr ()))))
      ((hqG.preprocess (ComputableInPolyTime.fst encEnvParam encBits)).map_with (f := decideOut)
        hpost)).congr fun e _ _ _ => ?_
  simp only [decideOut, auxXorCoinEnv, iE, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hdecP, hdecG]

/-- Concrete evaluation witness: against honest party `0` (`C = ∅`), `auxXorCoinEnv` outputs
`!z.headD false` deterministically (confirming both shared `coinSetup` access and genuine dependence
on auxiliary input `z`), while corrupting party `0` (`C = {0}`) blocks party `0` so the output is
always `false`. -/
example (κ : ℕ) (z : List Bool) :
    (GlobalExec coinSetup coinReaderProto probeCoinGAdv ∅ auxXorCoinEnv κ z).eval =
      PMF.pure (!(z.headD false)) ∧
    (GlobalExec coinSetup coinReaderProto probeCoinGAdv ({0} : Finset (Fin 1))
        auxXorCoinEnv κ z).eval = PMF.pure false := by
  have hstep : ∀ (C : Finset (Fin 1)) (c : Bool),
      (gExecMachine coinSetup coinReaderProto probeCoinGAdv κ C).runFrom (auxXorCoinEnv κ z)
        (((false, ()), c) : (gExecMachine coinSetup coinReaderProto probeCoinGAdv κ C).State) =
      pure (decide ((if (0 : Fin 1) ∈ C then none else some c) =
        some (xor c (z.headD false))),
        (((false, ()), c) : (gExecMachine coinSetup coinReaderProto probeCoinGAdv κ C).State)) :=
    fun C c => by
    by_cases hC : (0 : Fin 1) ∈ C <;>
      uc_norm [auxXorCoinEnv, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
        coinReaderProto, coinSetup, hC, ↓reduceIte, Equiv.prodAssoc_apply]
  have heval : ∀ (C : Finset (Fin 1)) (res : Bool),
      (∀ c : Bool, decide ((if (0 : Fin 1) ∈ C then none else some c) =
        some (xor c (z.headD false))) = res) →
      (GlobalExec coinSetup coinReaderProto probeCoinGAdv C auxXorCoinEnv κ z).eval =
        PMF.pure res := fun C res hres => by
    rw [GlobalExec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind]
    dsimp only [gExecMachine, Machine.comp, shareRight, routeCorrupt, coinReaderProto,
      coinSetup, gLiftAdversary, probeCoinGAdv]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map, Function.comp_def]
    drop_uniform with rG
    have hst := hstep C (decide (rG.val = 1))
    dsimp only [gExecMachine, Machine.comp, shareRight, routeCorrupt, coinReaderProto,
      coinSetup, gLiftAdversary, probeCoinGAdv] at hst
    rw [hst, hres _, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  refine ⟨heval ∅ (!(z.headD false)) fun c => ?_, heval {0} false fun c => ?_⟩
  · cases c <;> cases z.headD false <;> decide
  · simp

/-- External `module`-import witnesses instantiating `Machine.isPPT_run`, `gAbsorbAdversary`,
`gAbsorbHybrid`, `gDummyAdversary`, and `isPPT_globalExec` on concrete stateful and input-reading
participants. -/
example (C : Finset (Fin 1)) :
    IsPPT encBool (fun κ _ => (coinSetup κ).run (queryNet (NetQ := Unit) (NetR := Bool) ())) ∧
      (gAbsorbAdversary C probeCoinGAdv auxXorCoinEnv).IsPPT coinPartyPort
        (WordPort.sum coinPartyPort unitPort) coinSetupInterface ∧
      (gAbsorbHybrid (NQ := Unit) (NR := Bool) C xorWithCoin
        (auxXorCoinEnv : GlobalEnvironment 1 Unit Bool
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Bool))
          (netSpec Unit Bool))).IsPPT coinPartyPort
        (WordPort.sum coinPartyPort coinSetupPort) coinSetupInterface ∧
      IsPPT encBool (fun κ z => GlobalExec coinSetup coinReaderProto probeCoinGAdv C
        auxXorCoinEnv κ z) ∧
      IsPPT encBool (fun κ z => GlobalExec coinSetup coinReaderProto
        (gDummyAdversary 1 _ _ _) C auxXorCoinEnv κ z) := by
  have hparty := WordPort.computable_partyIndex (n := 1) coinSetupPort
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Machine.isPPT_run (Z := fun _ _ => queryNet (NetQ := Unit) (NetR := Bool) ())
      (coinSetupPort.isOraclePPTOn_netCall (input := encEnvParam) (limit := EnvParam.replyBound)
        (ComputableInPolyTime.const ()) (by fun_prop))
      coinSetup_isPPT coinSetup_isReplyBounded ∅
  · exact (auxXorCoinEnv_isPPT _).gAbsorbAdversary probeCoinGAdv_isPPT
      probeCoinGAdv_isReplyBounded C
  · exact (auxXorCoinEnv_isPPT _).gAbsorbHybrid hparty xorWithCoin_isPPT
      (isReplyBounded_coinProto xorWithCoin _) C
  · exact isPPT_globalExec hparty coinSetup_isPPT coinSetup_isReplyBounded
      coinReaderProto_isPPT (isReplyBounded_coinProto coinReaderProto _)
      probeCoinGAdv_isPPT probeCoinGAdv_isReplyBounded (auxXorCoinEnv_isPPT _) C
  · exact isPPT_globalExec hparty coinSetup_isPPT coinSetup_isReplyBounded
      coinReaderProto_isPPT (isReplyBounded_coinProto coinReaderProto _)
      (GlobalAdversary.isPPT_gDummyAdversary 1 _ coinSetupInterface)
      (Machine.isReplyBounded_gDummyAdversary 1 _ coinSetupInterface)
      (auxXorCoinEnv_isPPT _) C

end StrictPPTGlobalSetup

end CslibFrontierTests.Crypto.UCGlobalSetup
