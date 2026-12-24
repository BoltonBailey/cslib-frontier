/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Concrete
import CslibFrontier.Crypto.Protocols.MAC.PolyEvalConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Concrete
import CslibFrontier.Crypto.Protocols.UC.SFEConcrete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete UC SFE, UC OPRF, and FO KEM / polynomial-MAC boundary tests

Consolidated concrete UC SFE witnesses, UC OPRF pre-delivery sharpness and naive-simulator
separations, FO `WithinROQueries` / spreadness / no-check refutations, and broken MAC layouts.
-/

set_option linter.privateModule false

/-! ## ConcreteUcSfe -/

section ConcreteUcSfeSection

namespace CslibFrontierTests.Crypto.ConcreteUcSfe

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Concrete `0`-error SFE privacy on 2-party AND (`fun x _ => and (x 0) (x 1)`) when party `0`
is corrupted (`C = {0}`) and corrupted outputs agree (`false = false`) even with distinct
corrupted inputs (`![false, true] 0 ≠ ![true, false] 0`) and honest inputs (`true ≠ false`), vs.
direct `not_of_lt` distinguishing break at budget `q = 3` via `sfeOutputDistNetProg_isQueryBounded`
and `advantage_sfeNetworkGame_outputDist` when corrupted outputs differ (`false ≠ true`). -/
private theorem fsfe_and_privacy_and_break_test (z : ℕ → List Bool) (κ : ℕ) :
    let andFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => and (x 0) (x 1)
    let qWithin := fun κ' q' (P : ℕ → List Bool → _) => (P κ' (z κ')).IsQueryBounded q'
    Game.IndistinguishableWithin
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![false, true] i), delivered := fun _ => false,
            aborted := false } z)
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z)
        qWithin (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z)
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z)
        qWithin (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  intro andFn qWithin
  refine ⟨fsfe_corrupt_inputs_indistinguishableWithin {0} andFn
    (fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0; rfl)
    (fun _ => false) false z qWithin, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt κ 3
    (sfeOutputDistNetProg 0 (andFn ![true, false] 0))
    ((sfeOutputDistNetProg_isQueryBounded (n := 2) (In := Bool)
      0 (andFn ![true, false] 0) κ (z κ)).mono (by decide : 2 ≤ 3)) ?_
  rw [advantage_sfeNetworkGame_outputDist (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    (by decide : andFn ![true, false] 0 ≠ andFn ![true, true] 0)]
  norm_num

/-- Pre-delivery SFE privacy on 2-party XOR even with `C = {0}` and differing outputs
`true ≠ false`, provided `.deliver 0` is forbidden (`WithinPreDeliver`), plus non-vacuity of
`WithinPreDeliver`. -/
private theorem fsfe_xor_predeliver_privacy_test (z : ℕ → List Bool) (κ : ℕ) :
    let xorFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => xor (x 0) (x 1)
    let qWithin := fun κ' q' (P : ℕ → List Bool → _) => (P κ' (z κ')).IsQueryBounded q'
    let preWithin := WithinPreDeliver {0} z qWithin
    let pollProg : ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ 2 (SFEInput Bool) (SFEBackdoor 2))
          (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 2))) Bool :=
      fun _ _ => do
        let _ ← queryNet (.inr .query)
        return false
    preWithin κ 1 pollProg ∧
      ¬ preWithin κ 2 (sfeOutputDistNetProg 0 true) ∧
      Game.IndistinguishableWithin
        (sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z)
        (sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z)
        preWithin (fun _ _ => 0) := by
  intro xorFn qWithin preWithin pollProg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [qWithin, pollProg, queryNet]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · dsimp only [pollProg, queryNet]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
      fun _ => OracleComp.QueriesSatisfy.pure _
  · rintro ⟨_, hq⟩
    dsimp only [sfeOutputDistNetProg, queryNet, ProbOracleComp.QueriesSatisfy, ProbOracleComp.query,
      OracleComp.query] at hq
    change OracleComp.QueriesSatisfy _
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr (SFEBackdoor.deliver (0 : Fin 2)))) _) at hq
    have h0 := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).1
    exact h0 (by decide)
  · let s₁ : SFEState 2 Bool :=
      { inputs := fun i => some (![true, false] i), delivered := fun _ => false, aborted := false }
    let s₂ : SFEState 2 Bool :=
      { inputs := fun i => some (![true, true] i), delivered := fun _ => false, aborted := false }
    exact fsfe_preDeliver_indistinguishableWithin {0} xorFn (s₁ := s₁) (s₂ := s₂)
      ⟨fun i hi => by
        fin_cases i
        · rfl
        · simp at hi,
       fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩ z qWithin

end CslibFrontierTests.Crypto.ConcreteUcSfe

end ConcreteUcSfeSection

/-! ## ConcreteUcOprf -/

section ConcreteUcOprfSection

namespace CslibFrontierTests.Crypto.ConcreteUcOprf

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open Cslib.Probability
open scoped ENNReal NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def d11 : schnorrDecodableGroups.Desc :=
  ⟨11, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def out8 : ℕ → ℕ := fun _ => 8

private noncomputable def setup23 : ℕ → ProbComp schnorrDecodableGroups.Desc :=
  fun _ => pure d23

private theorem setup23_order (κ : ℕ) {d : schnorrDecodableGroups.Desc}
    (hd : d ∈ (setup23 κ).eval.support) : schnorrDecodableGroups.order d = 11 := by
  simp only [setup23, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  rfl

/-! ### 2. Pre-`deliverToServer` `< 1` regime and `q = 0` / `q = 1` boundaries (`C = ∅`) -/

private def preDeliverZeroH2Test :
    UCTest 2 OPRFInput (OPRFOutput schnorrDecodableGroups.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ schnorrDecodableGroups))
      (RoutedNetR (OPRFOutput schnorrDecodableGroups.Desc)
        (OPRFRealNetR schnorrDecodableGroups)) :=
  { corrupted := ∅
    env := fun _ _ => do
      let _ ← queryParty (n := 2) (Out := OPRFOutput schnorrDecodableGroups.Desc) 1
        (.eval [true])
      let _ ← queryAdv (n := 2) (In := OPRFInput) (Out := OPRFOutput schnorrDecodableGroups.Desc)
        (.inr (.inl .readBlinded))
      let _ ← queryAdv (n := 2) (In := OPRFInput) (Out := OPRFOutput schnorrDecodableGroups.Desc)
        (.inr (.inr (.inr (.hashGroup d23 [true]))))
      return false
    aux := [] }

private theorem preDeliverZeroH2Test_within :
    WithinPreServerDeliver schnorrDecodableGroups (dummyAdversary 2 _ _)
      (fun κ q test => OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (oprfHashOutCost (F := schnorrDecodableGroups)))
        (test.env κ test.aux) q) 0 0 preDeliverZeroH2Test := by
  dsimp only [WithinPreServerDeliver, preDeliverZeroH2Test, queryParty, queryAdv]
  rw [absorbAdversary_dummy]
  refine ⟨rfl, ?_, ?_⟩
  · refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun _ =>
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun _ =>
        OracleComp.QueriesSatisfy.liftBind_iff.mpr
          ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure false⟩⟩⟩
  · refine ((ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
      (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
        (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
          OracleComp.IsCostBounded.pure false 0).mono ?_
    simp [oprfHashOutCost]

private theorem preDeliver_bounds_d23 :
    Game.advantage
        (ucDummyGame (oprfReal schnorrDecodableGroups setup23 out8) preDeliverZeroH2Test 0)
        (ucGame (foprf setup23 out8).toProtocol (oprfSim schnorrDecodableGroups out8)
          preDeliverZeroH2Test 0) = 0 ∧
      Game.advantage
        (ucDummyGame (oprfReal schnorrDecodableGroups setup23 out8)
          (oprfGuessOnceTest schnorrDecodableGroups [true]) 0)
        (ucGame (foprf setup23 out8).toProtocol (oprfSim schnorrDecodableGroups out8)
          (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) ≤ (1 : ℝ≥0) / 11 ∧
      (1 : ℝ≥0) / 11 < 1 := by
  have hM : ∀ κ : ℕ, 0 < 11 := fun _ => by decide
  have hgen : ∀ κ, ∀ d ∈ (setup23 κ).eval.support, 11 ≤ schnorrDecodableGroups.order d :=
    fun κ d hd => (setup23_order κ hd).ge
  have h0 : Game.advantage
      (ucDummyGame (oprfReal schnorrDecodableGroups setup23 out8) preDeliverZeroH2Test 0)
      (ucGame (foprf setup23 out8).toProtocol (oprfSim schnorrDecodableGroups out8)
        preDeliverZeroH2Test 0) ≤ ((0 : ℕ) : ℝ≥0) / ((11 : ℕ) : ℝ≥0) :=
    oprf_preDeliver_dummy_indistinguishableWithin schnorrDecodableGroups setup23 out8 hM hgen
      0 0 preDeliverZeroH2Test (Or.inr preDeliverZeroH2Test_within)
  have h1 : Game.advantage
      (ucDummyGame (oprfReal schnorrDecodableGroups setup23 out8)
        (oprfGuessOnceTest schnorrDecodableGroups [true]) 0)
      (ucGame (foprf setup23 out8).toProtocol (oprfSim schnorrDecodableGroups out8)
        (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) ≤
        ((1 : ℕ) : ℝ≥0) / ((11 : ℕ) : ℝ≥0) :=
    oprf_preDeliver_dummy_indistinguishableWithin schnorrDecodableGroups setup23 out8 hM hgen
      0 1 (oprfGuessOnceTest schnorrDecodableGroups [true])
      (Or.inr (oprfGuessOnceTest_withinPreServerDeliver schnorrDecodableGroups [true] 0))
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_div, nonpos_iff_eq_zero] at h0
  refine ⟨h0, by simpa only [Nat.cast_one, Nat.cast_ofNat] using h1, by norm_num⟩

private theorem preDeliver_ucWithinCalls_guessOnce_d23 :
    Game.advantage
        (ucDummyGame (oprfReal schnorrDecodableGroups setup23 out8)
          (oprfGuessOnceTest schnorrDecodableGroups [true]) 0)
        (ucGame (foprf setup23 out8).toProtocol (oprfSim schnorrDecodableGroups out8)
          (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) ≤ (2 : ℝ≥0) / 11 ∧
      (2 : ℝ≥0) / 11 < 1 := by
  have hM : ∀ κ : ℕ, 0 < 11 := fun _ => by decide
  have hgen : ∀ κ, ∀ d ∈ (setup23 κ).eval.support, 11 ≤ schnorrDecodableGroups.order d :=
    fun κ d hd => (setup23_order κ hd).ge
  have hpre : WithinPreServerDeliver schnorrDecodableGroups (dummyAdversary 2 _ _) ucWithinCalls
      0 2 (oprfGuessOnceTest schnorrDecodableGroups [true]) :=
    ⟨rfl, (oprfGuessOnceTest_withinPreServerDeliver schnorrDecodableGroups [true] 0).2.1,
      oprfGuessOnceTest_ucWithinCalls schnorrDecodableGroups [true] 0⟩
  have h2 := oprf_preDeliver_ucWithinCalls_dummy_indistinguishableWithin schnorrDecodableGroups
    setup23 out8 hM hgen 0 2 (oprfGuessOnceTest schnorrDecodableGroups [true]) hpre
  exact ⟨by simpa only [Nat.cast_ofNat] using h2, by norm_num⟩

/-! ### 3. Exact `1 / 11` sharpness & `1 / 22` refutation -/

private theorem guessOnce_sharpness_d23 :
    Game.succProbability
        (oprfBadDummyGame schnorrDecodableGroups setup23 out8
          (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) = (11 : ℝ≥0)⁻¹ ∧
      (22 : ℝ≥0)⁻¹ <
        Game.succProbability (oprfBadDummyGame schnorrDecodableGroups setup23 out8
          (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) ∧
      ¬ Game.SuccWithin (oprfBadDummyGame schnorrDecodableGroups setup23 out8)
        ucWithinCalls (fun _ _ => (22 : ℝ≥0)⁻¹) := by
  have heq : Game.succProbability (oprfBadDummyGame schnorrDecodableGroups setup23 out8
      (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) = (11 : ℝ≥0)⁻¹ :=
    succProbability_oprfBadDummyGame_guessOnce_eq schnorrDecodableGroups setup23 out8 [true]
      fun d hd => setup23_order 0 hd
  have hlt : (22 : ℝ≥0)⁻¹ < Game.succProbability (oprfBadDummyGame schnorrDecodableGroups setup23
      out8 (oprfGuessOnceTest schnorrDecodableGroups [true]) 0) := by
    rw [heq]; norm_num
  have href : ¬ Game.SuccWithin (oprfBadDummyGame schnorrDecodableGroups setup23 out8)
      ucWithinCalls (fun _ _ => (22 : ℝ≥0)⁻¹) :=
    Game.SuccWithin.not_of_lt 0 (2 : ℕ)
      (oprfGuessOnceTest schnorrDecodableGroups [true])
      (oprfGuessOnceTest_ucWithinCalls schnorrDecodableGroups [true] 0) hlt
  exact ⟨heq, hlt, href⟩

/-! ### 4. Naive `readParams`-ignoring simulator separation (`= 1`) -/

private def wrongParamSim :
    Adversary 2
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ schnorrDecodableGroups))
      (RoutedNetR (OPRFOutput schnorrDecodableGroups.Desc) (OPRFRealNetR schnorrDecodableGroups))
      (RoutedNetQ 2 OPRFInput OPRFBackQ)
      (RoutedNetR (OPRFOutput schnorrDecodableGroups.Desc)
        (OPRFBackR schnorrDecodableGroups.Desc)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inr (.inl .readParams), _ => pure (.inr (.inl (.params d11)), ())
        | .inl _, _ => pure (.inl none, ())
        | .inr (.inl _), _ => pure (.inr (.inl .ack), ())
        | .inr (.inr _), _ => pure (.inr (.inr (.inr (.digest 0))), ()) }

private def readParamsDistTest :
    UCTest 2 OPRFInput (OPRFOutput schnorrDecodableGroups.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ schnorrDecodableGroups))
      (RoutedNetR (OPRFOutput schnorrDecodableGroups.Desc)
        (OPRFRealNetR schnorrDecodableGroups)) :=
  { corrupted := ∅
    env := fun _ _ => do
      let r ← queryAdv (n := 2) (In := OPRFInput) (Out := OPRFOutput schnorrDecodableGroups.Desc)
        (.inr (.inl .readParams))
      match r with
      | .inr (.inl (.params d)) => return decide (schnorrDecodableGroups.order d = 11)
      | _ => return false
    aux := [] }

private theorem wrongParamSim_advantage_eq_one :
    advantage (oprfReal schnorrDecodableGroups setup23 out8) (foprf setup23 out8).toProtocol
        (dummyAdversary 2 _ _) wrongParamSim ∅ readParamsDistTest.env 0 [] = 1 := by
  have hord : schnorrDecodableGroups.order d11 ≠ 11 := by decide
  have h23 : schnorrDecodableGroups.order d23 = 11 := rfl
  have hreal : (exec (oprfReal schnorrDecodableGroups setup23 out8) (dummyAdversary 2 _ _) ∅
      readParamsDistTest.env 0 []).eval = PMF.pure true := by
    rw [eval_exec_oprfReal_eq_realFn, absorbAdversary_dummy]
    simp only [setup23, ProbComp.eval_pure, PMF.pure_bind, readParamsDistTest, queryAdv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, realFnHandler, oprfHybridHandle,
      PMF.pure_map, ProbOracleComp.runWith_pure, h23, decide_true, PMF.bind_const]
  have hstep (s : (execMachine (foprf setup23 out8).toProtocol wrongParamSim 0 ∅).State) :
      ∃ s' : (execMachine (foprf setup23 out8).toProtocol wrongParamSim 0 ∅).State,
        Machine.closeEval (((execMachine (foprf setup23 out8).toProtocol wrongParamSim 0 ∅).handle
          (.inr (.inr (.inl .readParams)))).run s) =
          PMF.pure (.inr (.inl (.params d11)), s') := by
    refine ⟨((), s.2), ?_⟩
    rw [execMachine_handle_inr]
    dsimp only [wrongParamSim, liftNet, Machine.liftRightProgram, StateT.run]
    simp only [OracleComp.interpret_pure, Machine.runFrom_pure, Machine.closeEval_map,
      Machine.closeEval_pure, PMF.pure_map]
  have hideal : (exec (foprf setup23 out8).toProtocol wrongParamSim ∅
      readParamsDistTest.env 0 []).eval = PMF.pure false := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    obtain ⟨s', hs'⟩ := hstep s
    simp only [readParamsDistTest, queryAdv, Machine.closeEval_runFrom,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hs', PMF.pure_bind, hord,
      decide_false, ProbOracleComp.runWith_pure, PMF.pure_map]
  rw [advantage, hreal, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]


end CslibFrontierTests.Crypto.ConcreteUcOprf

end ConcreteUcOprfSection

/-! ## ConcreteFoKemCarterWegman -/

section ConcreteFoKemCarterWegmanSection

namespace CslibFrontierTests.Crypto.ConcreteFoKemCarterWegman

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal NNReal

/-! ### Section 1: Concrete FO `WithinROQueries` Witness -/

-- Non-trivial query-making `WithinROQueries` witness (`1` `G` query + `1` `H` query).
private def oneGHQueryROAdv : ROAdversary Unit (BitString 8) Unit (BitString 8) (BitString 8) :=
  fun ch => do
    let _ ← OracleComp.query (ROQuery.G 0)
    let _ ← OracleComp.query (ROQuery.H (false, 0, ch.ct))
    return true

example (n : ℕ) :
    WithinROQueries n (1, 1) (fun _ => oneGHQueryROAdv) ∧
      ¬ WithinROQueries n (0, 1) (fun _ => oneGHQueryROAdv) := by
  refine ⟨fun ch => ⟨?_, ?_⟩, fun hq => ?_⟩
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString 8))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString 8), ch.ct))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString 8))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString 8), ch.ct))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · have hg := (OracleComp.IsCostBounded.liftBind_iff.mp (hq ⟨(), 0, 0⟩).1).1
    simp [ROQuery.gCost] at hg

/-! ### Section 2: Concrete FO Non-Vacuity Refutations (`SpreadNecessity` and `NoCheck`) -/

private noncomputable def byteIdPKE :
    ExplicitCoinPKE Unit Unit (BitString 8) Unit (BitString 8) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

-- Without `γ`-spreadness, `probeDecapsAdv` at `(0, 0, 1)` refutes any bound `< 255 / 256`.
private theorem not_indistinguishableWithin_byteId_unspread (b : Bool) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ _ : ℕ, ROAdversary Unit (BitString 8) Unit (Option (BitString 8)) (BitString 8))
        k => (unspreadScheme byteIdPKE 0 (ProbComp.uniform (BitString 8))
          (ProbComp.uniform (BitString 8))).eagerIndCcaBotGame (A k) b)
      (fun A k => ProbComp.eval ((unspreadScheme byteIdPKE 0 (ProbComp.uniform (BitString 8))
        (ProbComp.uniform (BitString 8))).simBotGame (A k) b))
      WithinROFullQueries
      (fun _ _ => (254 : ℝ≥0) / 256) := by
  refine not_indistinguishableWithin_unspreadScheme_bot
    (P := fun _ => byteIdPKE) (m₀ := fun _ => 0)
    (sampleMsg := fun _ => ProbComp.uniform (BitString 8))
    (sampleKey := fun _ => ProbComp.uniform (BitString 8))
    b (n := 0) (ProbComp.eval_uniform _) ?_
  rw [BitString.card]
  norm_num

private noncomputable def nibbleBitPKE :
    ExplicitCoinPKE Unit Unit (Fin 4 → Bool) Unit (Fin 4 → Bool) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

-- Dropping the `T` re-encryption check allows `leakAdv` at `(0, 5)` to refute `< 251 / 256`.
private theorem not_indistinguishableWithin_nibble_noCheck :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ _ : ℕ, ROAdversary Unit (Fin 4 → Bool) Unit
        ((Fin 4 → Bool) × Option (Fin 4)) (BitString 8)) k =>
        (⟨leakyPKE nibbleBitPKE, ProbComp.uniform (Fin 4 → Bool),
          ProbComp.uniform (BitString 8)⟩ :
          Scheme Unit Unit (Fin 4 → Bool) Unit
            ((Fin 4 → Bool) × Option (Fin 4)) (BitString 8)).eagerNoCheckGame (A k) false)
      (fun A k =>
        (⟨leakyPKE nibbleBitPKE, ProbComp.uniform (Fin 4 → Bool),
          ProbComp.uniform (BitString 8)⟩ :
          Scheme Unit Unit (Fin 4 → Bool) Unit
            ((Fin 4 → Bool) × Option (Fin 4)) (BitString 8)).eagerNoCheckGame (A k) true)
      WithinROQueries
      (fun _ _ => (250 : ℝ≥0) / 256) := by
  refine not_indistinguishableWithin_leakyPKE_noCheck
    (PK := fun _ => Unit) (SK := fun _ => Unit) (R := fun _ => Unit)
    (CT := fun _ => Fin 4 → Bool) (K := fun _ => BitString 8) (k := fun _ => 4)
    (P := fun _ => nibbleBitPKE) (sampleMsg := fun _ => ProbComp.uniform (Fin 4 → Bool))
    (sampleKey := fun _ => ProbComp.uniform (BitString 8))
    (n := 0) (ProbComp.eval_uniform _) (fun _ _ _ _ _ _ => rfl) ?_
  rw [BitString.card]
  norm_num

-- Non-trivial query-making `WithinROFullQueries` witness (`1` `G`, `1` `H`, `1` `decaps`).
private def rareFailROAdv (n : ℕ) :
    ROAdversary Unit (BitString n) (BitString n) (BitString n × BitString n) (BitString n) :=
  fun ch => do
    let _ ← OracleComp.query (ROQuery.G 0)
    let _ ← OracleComp.query (ROQuery.H (false, 0, ch.ct))
    let _ ← OracleComp.query (ROQuery.decaps (0, 0))
    return true

private theorem withinROFullQueries_rareFailROAdv (n : ℕ) :
    WithinROFullQueries n (1, 1, 1) rareFailROAdv ∧
      ¬ WithinROFullQueries n (1, 1, 0) rareFailROAdv := by
  refine ⟨⟨fun ch => ⟨?_, ?_⟩, fun ch => ?_⟩, fun hq => ?_⟩
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString n))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString n), ch.ct))).bind fun _ =>
        (OracleComp.IsCostBounded.query (ROQuery.decaps ((0, 0) : BitString n × BitString n))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString n))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString n), ch.ct))).bind fun _ =>
        (OracleComp.IsCostBounded.query (ROQuery.decaps ((0, 0) : BitString n × BitString n))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString n))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString n), ch.ct))).bind fun _ =>
        (OracleComp.IsCostBounded.query (ROQuery.decaps ((0, 0) : BitString n × BitString n))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · have hq0 := (OracleComp.IsCostBounded.liftBind_iff.mp (hq.2 ⟨(), (0, 0), 0⟩)).2 0
    have hq1 := (OracleComp.IsCostBounded.liftBind_iff.mp hq0).2 0
    have hq2 := (OracleComp.IsCostBounded.liftBind_iff.mp hq1).1
    simp [ROQuery.dCost] at hq2

-- Non-trivial query-making `WithinSaltedQueries` witness (`1` joint query + `1` decaps query).
private noncomputable def rareFailSaltedAdv (n : ℕ) :
    Salted.RandomizedAdversary Unit Unit (BitString n) Unit Unit Unit
      (BitString n × BitString n) Unit (BitString n) where
  Coins := Unit
  coins := pure ()
  run _ ch := do
    let _ ← OracleComp.query
      (Salted.Query.joint (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
        (RejectPrefix := Unit) (Sigma := Unit) (CT := BitString n × BitString n) ⟨(), 0, ()⟩)
    let _ ← OracleComp.query
      (Salted.Query.decaps (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
        (RejectPrefix := Unit) (Sigma := Unit) ch.ct)
    return true

private theorem withinSaltedQueries_rareFailSaltedAdv (n : ℕ) :
    WithinSaltedQueries n (1, 1) rareFailSaltedAdv ∧
      ¬ WithinSaltedQueries n (0, 1) rareFailSaltedAdv := by
  let jq := Salted.Query.joint (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
    (RejectPrefix := Unit) (Sigma := Unit) (CT := BitString n × BitString n) ⟨(), 0, ()⟩
  refine ⟨fun _ ch => ⟨?_, ?_⟩, fun hq => ?_⟩
  · let dq := Salted.Query.decaps (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
      (RejectPrefix := Unit) (Sigma := Unit) ch.ct
    exact ((OracleComp.IsCostBounded.query jq).bind fun _ =>
      (OracleComp.IsCostBounded.query dq).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0).mono (by simp [jq, dq])
  · let dq := Salted.Query.decaps (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
      (RejectPrefix := Unit) (Sigma := Unit) ch.ct
    exact ((OracleComp.IsCostBounded.query jq).bind fun _ =>
      (OracleComp.IsCostBounded.query dq).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0).mono (by simp [jq, dq])
  · have hq0 := (OracleComp.IsCostBounded.liftBind_iff.mp
      (hq () ⟨(), ⟨(0, 0), ()⟩, ()⟩).1).1
    simp at hq0


private theorem fact_prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
attribute [local instance] fact_prime17

-- Non-trivial `#11067` 2-query `WithinRandomNonceQueries` witness over `ZMod 17` (`ℓ = 8`,
-- `N = BitString 8`), tight at `Q = 2` (cannot fit `Q = 1`), and plugged into
-- `succWithin_randomNonceStrong_polyEvalHash` (`≤ 2.choose 2 / 256 + 8 / 17`).
private noncomputable def sampleRandomNonceWitness :
    RandomNonceForger (PolynomialEvaluation.Message (ZMod 17) 8) (BitString 8) (ZMod 17) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let p₀ ← OracleComp.query
      (spec := fun _ : PolynomialEvaluation.Message (ZMod 17) 8 => BitString 8 × ZMod 17)
      ⟨[0], by decide⟩
    let p₁ ← OracleComp.query
      (spec := fun _ : PolynomialEvaluation.Message (ZMod 17) 8 => BitString 8 × ZMod 17)
      ⟨[1], by decide⟩
    return ((⟨[2], by decide⟩, p₀.1), p₀.2 + p₁.2)

private theorem withinRandomNonceQueries_sampleWitness :
    WithinRandomNonceQueries 0 2 (fun _ => sampleRandomNonceWitness) ∧
      ¬ WithinRandomNonceQueries 0 1 (fun _ => sampleRandomNonceWitness) := by
  refine ⟨fun _ => .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0, fun hq => ?_⟩
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hq ())).2 (0, 0)
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
  omega

-- Broken polynomial layouts over `ZMod 17` (`ℓ = 4`, `e 1 = 0`) refute `< 1` for
-- `constantTermHash`, `fixedTopHash`, and `ascendingHash`.
private def brokenLenCode : Fin 4 → ZMod 17
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private theorem not_succWithin_polyLayouts_zmod17 :
    (¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 4) (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (PolynomialEvaluation.constantTermHash brokenLenCode) (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0) / 17)) ∧
    (¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 4) (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (PolynomialEvaluation.fixedTopHash brokenLenCode) (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0) / 17)) ∧
    (¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 4) (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (PolynomialEvaluation.ascendingHash brokenLenCode) (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0) / 17)) :=
  ⟨not_succWithin_oneTime_constantTermHash (F := fun _ => ZMod 17) (fun _ => 4) (fun _ => by omega)
      (fun _ => brokenLenCode) (n := 0) (by omega) (by norm_num),
   not_succWithin_oneTime_fixedTopHash_zeroLen (F := fun _ => ZMod 17) (fun _ => 4)
      (fun _ => by omega) (fun _ => brokenLenCode) (n := 0) (by omega) rfl (by norm_num),
   not_succWithin_oneTime_ascendingHash_zeroLen (F := fun _ => ZMod 17) (fun _ => 4)
      (fun _ => by omega) (fun _ => brokenLenCode) (n := 0) (by omega) rfl (by norm_num)⟩


end CslibFrontierTests.Crypto.ConcreteFoKemCarterWegman

end ConcreteFoKemCarterWegmanSection

/-! ## ConcreteStringOt -/

section ConcreteStringOtSection

namespace CslibFrontierTests.Crypto.ConcreteStringOt

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

-- Pointwise call bounds, two-regime concrete witnesses, and `ucCompSimBound` composition.
private theorem stringOT_concrete_and_compose_bounds :
    ((stringOTProtocol (fun _ => 2) 1 ∅).IsBounded 25) ∧
    ((stringOTSim (fun _ => 2) 1 {0}).IsBounded 8) ∧
    Computational.ConcreteEmulates
      (Q := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (R := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (Computational.ConcreteProfile.ofCalls (fun _ => 1)
        fun C => (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
      (Computational.ConcreteProfile.ofCalls (fun _ => ucCompSimBound 8 1)
        fun C => (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
      (stringOTProtocol (fun _ => 2)) (fotFixedLen (fun _ => 2)).toProtocol
      (fun _ qZ => qZ) (fun _ _ => 0) ∧
    Computational.ConcreteEmulates
      (Q := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (R := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (Computational.ConcreteProfile.ofCalls (fun _ => 1))
      (Computational.ConcreteProfile.ofCalls (fun _ => ucCompSimBound 8 1))
      (stringOTProtocol (fun _ => 2)) (fotFixedLen (fun _ => 2)).toProtocol
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨by simpa using isBounded_stringOTProtocol (fun _ => 2) 1 ∅,
    isBounded_stringOTSim (fun _ => 2) 1 {0},
    stringOT_exact_concreteEmulates (fun _ => 2) (fun _ => 1) fun _ h => h,
    stringOT_concreteEmulates (fun _ => 2) (fun _ => 1)⟩

-- Honest completeness non-vacuity and exact call-budget sharpness (`16` vs `15`).
private theorem stringOT_honest_completeness_and_sharpness :
    Game.succProbability (ucDummyGame (stringOTProtocol (fun _ => 1))
      (stringOTHonestTest (fun _ => 1) ⟨[true], [false]⟩ true []) 0) = 1 ∧
    Game.succProbability (ucGame (fotFixedLen (fun _ => 1)).toProtocol (stringOTSim (fun _ => 1))
      (stringOTHonestTest (fun _ => 1) ⟨[true], [false]⟩ true []) 0) = 1 ∧
    ucWithinCalls 0 16 (stringOTHonestTest (fun _ => 1) ⟨[true], [false]⟩ true []) ∧
    ¬ ucWithinCalls 0 15 (stringOTHonestTest (fun _ => 1) ⟨[true], [false]⟩ true []) := by
  have hCount : stringOTCount (fun _ => 1) 0 = 11 := by
    simp [stringOTCount, stringOTHashInput]
  refine ⟨succProbability_stringOTHonestTest_real_eq_one (fun _ => 1) ⟨[true], [false]⟩ true [] 0,
    succProbability_stringOTHonestTest_ideal_eq_one (fun _ => 1) ⟨[true], [false]⟩ true [] 0,
    ?_, ?_⟩
  · simpa [hCount] using
      ucWithinCalls_stringOTHonestTest (fun _ => 1) ⟨[true], [false]⟩ true [] 0
  · simpa [hCount] using
      not_ucWithinCalls_stringOTHonestTest (fun _ => 1) ⟨[true], [false]⟩ true [] 0

-- Corrupted-receiver zero-error impossibility (`C = {1}`).
private theorem stringOT_corruptReceiver_zeroError_impossibility :
    (¬ RealizesWithin (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1))
      1 (fun _ _ _ => 0)) ∧
    ¬ Computational.ConcreteEmulates
      (Q := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (R := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (Computational.ConcreteProfile.ofCalls (fun _ => 1) fun C => C = {1})
      (Computational.ConcreteProfile.ofCalls (fun _ => 9) fun C => C = {1})
      (stringOTProtocol (fun _ => 1)) (fotFixedLen (fun _ => 1)).toProtocol
      (fun _ qZ => qZ) (fun _ _ => 0) :=
  ⟨not_stringOT_corruptReceiver_realizesWithin_of_lt 1 (Polynomial.C 37) 0 (by simp)
      (by norm_num),
    not_stringOT_corruptReceiver_concreteEmulates_of_lt (qA := fun _ => 1)
      (corruptPred := fun C => C = {1}) rfl
      (t := Computational.ConcreteProfile.ofCalls (fun _ => 9) fun C => C = {1})
      (Φ := fun _ qZ => qZ) (ε := fun _ _ => 0)
      0 37 (fun _ => le_rfl) le_rfl (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteStringOt

end ConcreteStringOtSection
