/-
Copyright (c) 2026 Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO
import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
import CslibFrontier.Crypto.Protocols.UC.JointStateConcrete
import CslibFrontier.Tactic.Negligible
import CslibFrontierTests.Crypto.UCGlobalSetup

/-!
# UC GUC/JUC concrete and global random oracle tests
-/

set_option linter.privateModule false

/-!
## Concrete-security tests for Global-Setup UC and Joint-State UC

Checked witnesses exercising `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`,
`CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete`, and
`CslibFrontier.Crypto.Protocols.UC.JointStateConcrete`:
- Plain-UC and GUC black-box compilers (`compSim_indistinguishableWithin`,
  `gCompSim_indistinguishableWithin`), composition (`compose_dummy_indistinguishableWithin`,
  `gCompose_dummy_indistinguishableWithin`, `gCompose_indistinguishableWithin`), and
  `GEmulatesDummyWithin` / `GEmulatesWithin` / `GEmulatesDummy` / `GEmulates` bridges with
  non-constant `κ`-dependent simulator schedules.
- Concrete `1 / 2` global-setup non-programmability separation
  (`not_gIndistinguishableWithin_coinSetup`), plus non-vacuity separation between
  `coinReaderProto` and `indepCoinFunc` under `xorWithCoin`.
- Concrete JUC pointwise call-budget checks (`toJoint_isBounded_at`, `jointDemux_isBounded_at`,
  `jointMux_isBounded_at`, `jointDemux_hybridSim_isBounded_at`), factor-`1` concrete multi-session
  JUC composition (`m = 100`) with non-constant `κ`-dependent schedules, compatibility bridges
  (`compose_toJoint_to_emulatesWithin`, `compose_toJoint_to_emulates`), and negative non-vacuity
  (`1 / 2 > 1 / 4`).
-/
namespace CslibFrontierTests.Crypto.UCGucJucConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC CslibFrontierTests.Crypto.UCGlobalSetup
open scoped NNReal ENNReal

/-! ### Part 1: Concrete Global-Setup UC (GUC / EUC) tests -/

/-- Concrete black-box dummy compiler, `GEmulatesDummyWithin` / `GEmulatesWithin` /
`GEmulatesDummy` bridges, and non-constant `κ`-dependent simulator schedule witness on
`coinReaderProto`. -/
theorem coinReaderProto_gConcrete_basics :
    Game.IndistinguishableWithin (gDummyGame coinSetup coinReaderProto)
      (gGame coinSetup coinReaderProto (gDummyAdversary 1 _ _ (netSpec Unit Bool)))
      gWithinCalls (fun _ _ => 0) ∧
      (∀ (AdvQ AdvR : Type)
        (A : GlobalExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR (netSpec Unit Bool))
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        ∃ S : GlobalExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR (netSpec Unit Bool),
          (∀ κ C, (S κ C).IsBounded (gCompSimBound (κ + 1) (qA κ))) ∧
            Game.IndistinguishableWithin (gGame coinSetup coinReaderProto A)
              (gGame coinSetup coinReaderProto S) gWithinCalls (fun _ _ => 0)) ∧
      GEmulatesDummy coinSetup coinReaderProto coinReaderProto := by
  have hDW : GEmulatesDummyWithin coinSetup coinReaderProto coinReaderProto 1 (fun _ _ => 0) :=
    ⟨gDummyAdversary 1 _ _ _, fun κ C => gDummyAdversary_polyBounded 1 _ _ _ κ C,
      fun _ _ _ _ _ _ => by simp [gAdvantage]⟩
  obtain ⟨S_D, hSD, hIndD⟩ := gEmulatesDummyWithin_to_game hDW
  have hSD' : ∀ κ C, (S_D κ C).IsBounded (κ + 1) := fun κ C =>
    (hSD κ C).mono (by simp)
  have hGen : ∀ (AdvQ AdvR : Type)
      (A : GlobalExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR (netSpec Unit Bool))
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : GlobalExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR (netSpec Unit Bool),
        (∀ κ C, (S κ C).IsBounded (gCompSimBound (κ + 1) (qA κ))) ∧
          Game.IndistinguishableWithin (gGame coinSetup coinReaderProto A)
            (gGame coinSetup coinReaderProto S) gWithinCalls (fun _ _ => 0) :=
    fun _ _ A _ hA => ⟨gCompSim S_D A, gCompSim_indistinguishableWithin hSD' hIndD A hA⟩
  have hDW' : GEmulatesDummyWithin coinSetup coinReaderProto coinReaderProto 1 (fun _ _ => 0) :=
    gEmulatesDummyWithin_of_game (pD := 1)
      (fun κ C => by simpa only [Polynomial.eval_one] using hSD κ C) hIndD
  have hDummyAsym : GEmulatesDummy coinSetup coinReaderProto coinReaderProto :=
    gEmulatesDummy_of_game (pD := 1)
      (fun κ C => by simpa only [Polynomial.eval_one] using hSD κ C) hIndD
      (fun _ => by intro c; simp)
  have _ : GEmulatesWithin coinSetup coinReaderProto coinReaderProto
      (Polynomial.X * 3 + 2) (fun _ _ _ => 0) :=
    gEmulatesWithin_of_game (g := Polynomial.X * 3 + 2) (fun _ _ A qA hA => by
      obtain ⟨hSB, hSInd⟩ := gCompSim_indistinguishableWithin hSD hIndD A hA
      exact ⟨gCompSim S_D A, fun κ C => (hSB κ C).mono (by
        simp only [gCompSimBound, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_ofNat]
        omega), hSInd⟩)
  exact ⟨Game.IndistinguishableWithin.refl _ _, hGen, hDummyAsym⟩

/-- Concrete shared-setup composition for `xorWithCoin` over `coinReaderProto`, plus round-trip
bridges back to `GEmulatesWithin` and `GEmulates`. -/
theorem xorWithCoin_gConcrete_compose :
    (∀ κ C,
      ((gHybridSim (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        (gDummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
          (netSpec Unit Bool))) κ C).IsBounded 2) ∧
      GEmulatesWithin coinSetup (gCompose xorWithCoin coinReaderProto)
        (gCompose xorWithCoin coinReaderProto) (Polynomial.X * 4 + 3) (fun _ _ _ => 0) ∧
      GEmulates coinSetup (gCompose xorWithCoin coinReaderProto)
        (gCompose xorWithCoin coinReaderProto) := by
  have hρ : ∀ κ C, (xorWithCoin κ C).IsBounded 2 := fun κ C => by
    simpa only [Polynomial.eval_ofNat] using xorWithCoin_polyBounded κ C
  have hSD : ∀ κ C, ((gDummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (netSpec Unit Bool)) κ C).IsBounded 1 := fun κ C => by
    simpa only [Polynomial.eval_one] using gDummyAdversary_polyBounded 1 _ _ _ κ C
  have hReflD : Game.IndistinguishableWithin (gDummyGame coinSetup coinReaderProto)
      (gGame coinSetup coinReaderProto (gDummyAdversary 1 _ _ (netSpec Unit Bool)))
      gWithinCalls (fun _ _ => 0) :=
    Game.IndistinguishableWithin.refl _ _
  have hCD := gCompose_dummy_indistinguishableWithin hρ hSD hReflD
  have hCE : ∀ (AdvQ AdvR : Type)
      (A : GlobalExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
        (Unit ⊕ RoutedNetR Bool Unit) AdvQ AdvR (netSpec Unit Bool))
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : GlobalExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) AdvQ AdvR (netSpec Unit Bool),
        (∀ κ C, (S κ C).IsBounded (gCompSimBound 2 (qA κ))) ∧
          Game.IndistinguishableWithin (gGame coinSetup (gCompose xorWithCoin coinReaderProto) A)
            (gGame coinSetup (gCompose xorWithCoin coinReaderProto) S)
            gWithinCalls (fun _ _ => 0) := fun _ _ A _ hA =>
    ⟨gCompSim (gHybridSim (gDummyAdversary 1 _ _ _)) A,
      gCompose_indistinguishableWithin hρ hSD hReflD A hA⟩
  have hWithin : GEmulatesWithin coinSetup (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto) (Polynomial.X * 4 + 3) (fun _ _ _ => 0) :=
    gEmulatesWithin_of_game (g := Polynomial.X * 4 + 3) (fun _ _ A qA hA => by
      obtain ⟨S, hSB, hSInd⟩ := hCE _ _ A qA hA
      exact ⟨S, fun κ C => (hSB κ C).mono (by
        simp only [gCompSimBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        omega), hSInd⟩)
  have hAsym : GEmulates coinSetup (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto) :=
    gEmulates_of_game hCE (fun pA => ⟨pA * 4 + 3, fun κ => by simp [gCompSimBound]⟩)
      (fun _ _ => by intro c; simp)
  exact ⟨hCD.1, hWithin, hAsym⟩

/-- Concrete `1 / 2` global-setup non-programmability separation against `coinSetup` (valid for
every simulator `S` at call budget `2`). -/
theorem coinSetup_nonprogrammable_concrete
    (S : GlobalExecAdversary 1 Unit Bool Unit Bool
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (netSpec Unit Bool)) :
    ¬ Game.IndistinguishableWithin (gDummyGame coinSetup coinReaderProto)
        (gGame coinSetup indepCoinFunc.toGlobalProtocol S) gWithinCalls
        (fun _ _ => (1 : ℝ≥0) / 4) :=
  not_gIndistinguishableWithin_coinSetup S 0 (by norm_num)

/-- Non-vacuity witness for `gCompose` and `gWithinCalls`: composing `xorWithCoin` with
`coinReaderProto` differs from composing `xorWithCoin` with `indepCoinFunc.toGlobalProtocol` by
exact advantage `1 / 2 > 1 / 4` at `qZ = 1` for every simulator `S`. -/
theorem not_gCompose_xorWithCoin_indepCoin_quarter
    (S : GlobalExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
      (Unit ⊕ RoutedNetR Bool Bool) (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) (netSpec Unit Bool)) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame coinSetup (gCompose xorWithCoin coinReaderProto))
      (gGame coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S)
      gWithinCalls (fun _ _ => (1 : ℝ≥0) / 4) := by
  intro hInd
  let test : GlobalTest 1 Unit Bool (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) (netSpec Unit Bool) :=
    ⟨∅, askPartyG, []⟩
  have hqZ : gWithinCalls 0 1 test := by
    have h := @askPartyG_polyBounded (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) 0 []
    simpa only [gWithinCalls, Polynomial.eval_one, test] using h
  have hle := hInd 0 1 test hqZ
  have hR : (gDummyGame coinSetup (gCompose xorWithCoin coinReaderProto) test 0) true = 1 := by
    dsimp only [gDummyGame, gGame, test]
    rw [eval_gExec_xorWithCoin_coinReader]
    simp
  have hI : (gGame coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S test 0) true =
      (1 / 2 : ℝ≥0∞) := by
    simpa [gGame, test] using eval_gExec_xorWithCoin_indepCoin S 0 [] true
  have hadv : Game.advantage (gDummyGame coinSetup (gCompose xorWithCoin coinReaderProto) test 0)
      (gGame coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S test 0) = 1 / 2 := by
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability, hR, hI]
    simp only [one_div, ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
      NNReal.coe_one, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num
  rw [hadv] at hle
  have hleR : (1 / 2 : ℝ) ≤ 1 / 4 := by exact_mod_cast hle
  norm_num at hleR

/-! ### Part 2: Concrete Joint-State UC (JUC) tests -/

/-- Per-session relay state for the test joint-state relay functionality. -/
private structure TagRelayState : Type where
  last : Option Bool := none
  deriving DecidableEq

/-- Transition function of `tagRelayFunc`: `b = true` latches `some true`; `b = false` reads. -/
private def tagRelayStep (b : Bool) (s : TagRelayState) : Option Bool × TagRelayState :=
  if b then (some true, { last := some true }) else (s.last, s)

/-- Ideal relay functionality (`n = 2` parties) used in concrete JUC tests. -/
private def tagRelayFunc : IdealFunctionality 2 Bool Bool Unit Unit where
  State := TagRelayState
  init := fun _ _ => pure { last := none }
  onInput := fun _ b s => pure (tagRelayStep b s)
  onBackdoor := fun () s => pure ((), s)

/-- Shared state of `tagFaultyJointProto`: one global fault coin and lazy per-session state. -/
private structure TagFaultyState (m : ℕ) : Type where
  bad : Bool
  sessions : Fin m → Option TagRelayState

/-- Joint-state protocol implementing `m` sessions of `tagRelayFunc` with single joint error
`1 / 2 ^ (κ + 1)`. -/
private def tagFaultyJointProto (m : ℕ) :
    Protocol 2 (SubSessionInput (Fin m) Bool) Bool (SubSessionBackdoor (Fin m) Unit) Unit :=
  fun κ _ =>
    { State := TagFaultyState m
      init := do
        let r ← ProbComp.unifFin (2 ^ (κ + 1) - 1)
        pure { bad := decide (r.val = 0), sessions := fun _ => none }
      handle
        | .inl (_, req) => fun s =>
            let cur := (s.sessions req.ssid).getD { last := none }
            let step := if s.bad then (some false, cur) else tagRelayStep req.input cur
            pure (step.1, { s with sessions := Function.update s.sessions req.ssid (some step.2) })
        | .inr req => fun s =>
            let cur := (s.sessions req.ssid).getD { last := none }
            pure ((), { s with sessions := Function.update s.sessions req.ssid (some cur) }) }

/-- Multi-session outer hybrid querying sub-sessions `0` and `m - 1` and taking their AND. -/
private def tagAndOuter (m : ℕ) (hm : 1 < m) :
    MultiHybridProtocol m 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (p, b) => fun s => do
          let x₀ ← ProbOracleComp.query ⟨⟨0, by omega⟩, p, b⟩
          let x₁ ← ProbOracleComp.query ⟨⟨m - 1, by omega⟩, p, b⟩
          pure (some (x₀.getD false && x₁.getD false), s)
      | .inr () => fun s => pure ((), s) }

private theorem tagAndOuter_polyBounded (m : ℕ) (hm : 1 < m) :
    (tagAndOuter m hm).PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by simp), fun q _ => ?_⟩
  cases q with
  | inl pb =>
    exact ((OracleComp.IsCostBounded.query (Sum.inr (⟨⟨0, by omega⟩, pb.1, pb.2⟩ :
        SubSessionCall m 2 Bool))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (⟨⟨m - 1, by omega⟩, pb.1, pb.2⟩ :
        SubSessionCall m 2 Bool))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  | inr _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem tagAndOuter_isBounded (m : ℕ) (hm : 1 < m) :
    ∀ κ C, ((tagAndOuter m hm) κ C).IsBounded 2 := fun κ C => by
  simpa only [Polynomial.eval_ofNat] using tagAndOuter_polyBounded m hm κ C

private theorem runFrom_tagFaultyJointProto_false (m : ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 (SubSessionInput (Fin m) Bool) Bool
      (RoutedNetQ 2 (SubSessionInput (Fin m) Bool) (SubSessionBackdoor (Fin m) Unit))
      (RoutedNetR Bool Unit)) Bool)
    (t : Fin m → Option TagRelayState) :
    Prod.fst <$> (corruptRouter C (tagFaultyJointProto m κ C)).runFrom prog
        { bad := false, sessions := t } =
      Prod.fst <$> (corruptRouter C (tagRelayFunc.multiSessionProtocol (Fin m) κ C)).runFrom
        prog t := by
  let f : (tagRelayFunc.multiSessionProtocol (Fin m) κ C).State →
      (tagFaultyJointProto m κ C).State := fun s => { bad := false, sessions := s }
  have hHandle : ∀ q (s : Fin m → Option TagRelayState),
      ((tagFaultyJointProto m κ C).handle q).run (f s) =
        Prod.map _root_.id f <$>
          ((tagRelayFunc.multiSessionProtocol (Fin m) κ C).handle q).run s := by
    rintro (⟨i, req⟩ | req) s
    · dsimp only [tagFaultyJointProto, IdealFunctionality.multiSessionProtocol, lazySessionStep,
        tagRelayFunc, StateT.run, f]
      cases s req.ssid <;> cases req.input <;>
        simp only [Option.getD_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.sample_pure, pure_bind, map_pure, Prod.map_apply, id_eq]
    · dsimp only [tagFaultyJointProto, IdealFunctionality.multiSessionProtocol, lazySessionStep,
        tagRelayFunc, StateT.run, f]
      cases s req.ssid <;>
        simp only [Option.getD_none, Option.getD_some, ProbOracleComp.sample_pure, pure_bind,
          map_pure, Prod.map_apply, id_eq]
  rw [Machine.runFrom_map_state
    (corruptRouter C (tagFaultyJointProto m κ C))
    (corruptRouter C (tagRelayFunc.multiSessionProtocol (Fin m) κ C))
    f
    (handle_corruptRouter_map_state C (tagFaultyJointProto m κ C)
      (tagRelayFunc.multiSessionProtocol (Fin m) κ C) f hHandle)
    prog t,
    Functor.map_map]
  rfl

private theorem tagFaultyJointProto_concrete_realizes (m : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (tagFaultyJointProto m))
      (ucGame (tagRelayFunc.multiSessionProtocol (Fin m)) (dummyAdversary 2 _ _))
      ucWithinCalls (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 1)) := by
  intro κ qZ test hZ
  dsimp only [ucDummyGame, ucGame]
  change advantage (tagFaultyJointProto m) (tagRelayFunc.multiSessionProtocol (Fin m))
    (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) test.corrupted test.env κ test.aux ≤ _
  simp only [advantage, exec_dummyAdversary, Machine.run, Machine.link, corruptRouter,
    tagFaultyJointProto, IdealFunctionality.multiSessionProtocol, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, pure_bind, bind_assoc, Machine.closeProgram_map,
    Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_unifFin]
  refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ _ fun r hr => ?_).trans_eq ?_
  · have hne : r.val ≠ 0 := by simpa using Fin.val_ne_of_ne hr
    simp only [hne, decide_false, ← ProbComp.eval_map, ← Machine.closeProgram_map]
    exact congrArg (fun p => (Machine.closeProgram p).eval)
      (runFrom_tagFaultyJointProto_false m test.corrupted κ _ _)
  · simp [Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_pow (κ + 1) 2 (by decide)), one_div]

/-- Pointwise-at-`κ` concrete call-budget preservation checks on `toJoint_isBounded_at`,
`jointDemux_isBounded_at`, `jointMux_isBounded_at`, and `jointDemux_hybridSim_isBounded_at` at a
`κ`-dependent budget `κ + 1`. -/
theorem tagAndOuter_pointwise_budgets (κ : ℕ) :
    (∀ C, ((tagAndOuter 100 (by omega)).toJoint κ C).IsBounded 2) ∧
      (∀ C, ((jointDemux (m := 100) (In := Bool) (Out := Bool) (NetQ := Unit) (NetR := Bool)
        (SubIn := Bool) (SubOut := Bool) (BackQ := Unit) (BackR := Unit)
        (dummyAdversary 2 _ _)) κ C).IsBounded (κ + 1)) ∧
      (∀ C, ((jointMux (m := 100) (In := Bool) (Out := Bool) (NetQ := Unit) (NetR := Bool)
        (SubIn := Bool) (SubOut := Bool) (BackQ := Unit) (BackR := Unit)
        (dummyAdversary 2 _ _)) κ C).IsBounded (κ + 1)) ∧
      (∀ C, ((jointDemux (m := 100) (In := Bool) (Out := Bool) (NetQ := Unit) (NetR := Bool)
        (SubIn := Bool) (SubOut := Bool) (BackQ := Unit) (BackR := Unit)
        (hybridSim (dummyAdversary 2
          (RoutedNetQ 2 (SubSessionInput (Fin 100) Bool) (SubSessionBackdoor (Fin 100) Unit))
          (RoutedNetR Bool Unit)))) κ C).IsBounded (κ + 2)) := by
  have hDum : ∀ C, ((dummyAdversary 2
      (RoutedNetQ 2 (SubSessionInput (Fin 100) Bool) (SubSessionBackdoor (Fin 100) Unit))
      (RoutedNetR Bool Unit)) κ C).IsBounded (κ + 1) := fun C =>
    (dummyAdversary_polyBounded 2 _ _ κ C).mono (by simp)
  have hDum1 : ∀ C, ((dummyAdversary 2
      (RoutedNetQ 2 Bool
        (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 100) Bool) (SubSessionBackdoor (Fin 100) Unit)))
      (RoutedNetR Bool (Bool ⊕ RoutedNetR Bool Unit))) κ C).IsBounded (κ + 1) := fun C =>
    (dummyAdversary_polyBounded 2 _ _ κ C).mono (by simp)
  have hDum2 : ∀ C, ((dummyAdversary 2
      (RoutedNetQ 2 Bool (MultiNetQ 100 Unit (RoutedNetQ 2 Bool Unit)))
      (RoutedNetR Bool (Bool ⊕ RoutedNetR Bool Unit))) κ C).IsBounded (κ + 1) := fun C =>
    (dummyAdversary_polyBounded 2 _ _ κ C).mono (by simp)
  exact ⟨toJoint_isBounded_at (tagAndOuter_isBounded 100 (by omega) κ),
    jointDemux_isBounded_at hDum1, jointMux_isBounded_at hDum2,
    jointDemux_hybridSim_isBounded_at hDum⟩

/-- **Factor-`1` multi-session concrete JUC composition witness (`m = 100`):** exercises
`compose_toJoint_dummy_indistinguishableWithin` and `compose_toJoint_indistinguishableWithin` (with
non-constant `qD κ := κ + 1`), showing error `(1 : ℝ≥0) / 2 ^ (κ + 1)` with no `m` factor. -/
theorem tagAndOuter_juc_factor_one_100 :
    Game.IndistinguishableWithin
      (ucDummyGame (compose (tagAndOuter 100 (by omega)).toJoint (tagFaultyJointProto 100)))
      (ucGame (composeMulti (tagAndOuter 100 (by omega)) tagRelayFunc.toProtocol)
        (jointDemux (hybridSim (dummyAdversary 2 _ _))))
      ucWithinCalls (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 1)) ∧
      (∃ S_out : ExecAdversary 2 Bool Bool
          (MultiNetQ 100 Unit (RoutedNetQ 2 Bool Unit)) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 100) Bool)
            (SubSessionBackdoor (Fin 100) Unit)))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
        (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (κ + 2) 1)) ∧
        Game.IndistinguishableWithin
          (ucGame (compose (tagAndOuter 100 (by omega)).toJoint (tagFaultyJointProto 100))
            (dummyAdversary 2 _ _))
          (ucGame (composeMulti (tagAndOuter 100 (by omega)) tagRelayFunc.toProtocol) S_out)
          ucWithinCalls (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 1))) := by
  have hDumSub_k : ∀ κ C,
      ((dummyAdversary 2 (RoutedNetQ 2 (SubSessionInput (Fin 100) Bool)
          (SubSessionBackdoor (Fin 100) Unit)) (RoutedNetR Bool Unit)) κ C).IsBounded
        (κ + 1) := fun κ C =>
    (dummyAdversary_polyBounded 2 _ _ κ C).mono (by simp)
  have hDumOut : ∀ κ C,
      ((dummyAdversary 2 (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 100) Bool)
          (SubSessionBackdoor (Fin 100) Unit)))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) κ C).IsBounded 1 :=
    fun κ C => by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C
  have hDumComp := compose_toJoint_dummy_indistinguishableWithin
    (tagAndOuter_isBounded 100 (by omega)) (tagFaultyJointProto_concrete_realizes 100)
  have hRes := compose_toJoint_indistinguishableWithin
    (ρ := tagAndOuter 100 (by omega)) (F := tagRelayFunc) (ρHat := tagFaultyJointProto 100)
    (S_D := dummyAdversary 2 _ _) (tagAndOuter_isBounded 100 (by omega)) hDumSub_k
    (tagFaultyJointProto_concrete_realizes 100) (dummyAdversary 2 _ _) hDumOut
  refine ⟨hDumComp, _, fun κ C => ?_, hRes.2⟩
  simpa only [Nat.add_assoc] using hRes.1 κ C

/-- Compatibility check: lifting the concrete JUC bound on `tagFaultyJointProto 4` back to
`EmulatesWithin` and asymptotic `Emulates`. -/
theorem tagAndOuter_juc_to_within_and_emulates :
    EmulatesWithin
      (compose (tagAndOuter 4 (by omega)).toJoint (tagFaultyJointProto 4))
      (composeMulti (tagAndOuter 4 (by omega)) tagRelayFunc.toProtocol)
      (compSimPoly 2) (fun _ _ κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) ∧
      Emulates
        (compose (tagAndOuter 4 (by omega)).toJoint (tagFaultyJointProto 4))
        (composeMulti (tagAndOuter 4 (by omega)) tagRelayFunc.toProtocol) := by
  have hW := compose_toJoint_to_emulatesWithin (ρ := tagAndOuter 4 (by omega)) (F := tagRelayFunc)
    (ρHat := tagFaultyJointProto 4) (S_D := dummyAdversary 2 _ _) (pρ := 2) (pD := 1)
    (tagAndOuter_polyBounded 4 (by omega)) (dummyAdversary_polyBounded 2 _ _)
    (tagFaultyJointProto_concrete_realizes 4)
  have hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    fun _ => by negligible
  have hE := compose_toJoint_to_emulates (ρ := tagAndOuter 4 (by omega)) (F := tagRelayFunc)
    (ρHat := tagFaultyJointProto 4) (S_D := dummyAdversary 2 _ _) (pρ := 2) (pD := 1)
    (tagAndOuter_polyBounded 4 (by omega)) (dummyAdversary_polyBounded 2 _ _)
    (tagFaultyJointProto_concrete_realizes 4) hNeg
  exact ⟨by simpa only [one_add_one_eq_two] using hW, hE⟩

private def zTagJoint (m : ℕ) : Environment 2 Bool Bool
    (RoutedNetQ 2 Bool
      (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin m) Bool) (SubSessionBackdoor (Fin m) Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := fun _ _ => do
  let res ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), true))
  pure (!(res.getD false))

/-- Non-vacuity JUC witness at `m = 4`, `κ = 0`, `qZ = 1`: `compose (tagAndOuter 4).toJoint
(tagFaultyJointProto 4)` differs from `composeMulti (tagAndOuter 4) tagRelayFunc.toProtocol` by
exact advantage `1 / 2 > 1 / 4`. -/
theorem not_tagFaultyJointCompose_quarter :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (compose (tagAndOuter 4 (by omega)).toJoint (tagFaultyJointProto 4)))
      (ucGame (composeMulti (tagAndOuter 4 (by omega)) tagRelayFunc.toProtocol)
        (jointDemux (dummyAdversary 2 _ _)))
      ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 4) := by
  intro hInd
  have hLink : (routeCorrupt (∅ : Finset (Fin 2))
      (hybridWrap (NQ := RoutedNetQ 2 (SubSessionInput (Fin 4) Bool)
        (SubSessionBackdoor (Fin 4) Unit)) (NR := RoutedNetR Bool Unit)
        ((tagAndOuter 4 (by omega)).toJoint 0 ∅))).link
        (ProbOracleComp.query (Sum.inl ((0 : Fin 2), true)) >>= fun res =>
          pure (!(res.getD false))) =
      (ProbOracleComp.query (spec := protocolSpec 2 (SubSessionInput (Fin 4) Bool) Bool
          (RoutedNetQ 2 (SubSessionInput (Fin 4) Bool) (SubSessionBackdoor (Fin 4) Unit))
          (RoutedNetR Bool Unit)) (Sum.inl ((0 : Fin 2), ⟨(0 : Fin 4), true⟩)) >>= fun x₀ =>
        ProbOracleComp.query (Sum.inl ((0 : Fin 2), ⟨(3 : Fin 4), true⟩)) >>= fun x₁ =>
          pure (!(x₀.getD false && x₁.getD false))) := by
    rw [Machine.link]
    erw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      routeCorrupt_handle_inl]
  have hReal : (exec (compose (tagAndOuter 4 (by omega)).toJoint (tagFaultyJointProto 4))
      (dummyAdversary 2 _ _) ∅ (zTagJoint 4) 0 []).eval true = (2 : ENNReal)⁻¹ := by
    rw [exec_dummyAdversary]
    simp only [zTagJoint, compose, corruptRouter_comp, Machine.run_comp]
    rw [hLink]
    simp only [Machine.run, Machine.link, corruptRouter, tagFaultyJointProto,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, pure_bind, bind_assoc,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_map, Machine.closeProgram_pure, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.pure_map]
    simp [tagRelayStep, PMF.bind_apply, Probability.PMF.uniformOfFintype_apply, tsum_fintype,
      Fin.sum_univ_two]
  have hIdeal : (exec (composeMulti (tagAndOuter 4 (by omega)) tagRelayFunc.toProtocol)
      (jointDemux (dummyAdversary 2 _ _)) ∅ (zTagJoint 4) 0 []).eval true = 0 := by
    rw [← exec_compose_toJoint_multiSessionProtocol, exec_dummyAdversary]
    simp only [zTagJoint, compose, corruptRouter_comp, Machine.run_comp]
    rw [hLink]
    simp only [Machine.run, Machine.link, corruptRouter, IdealFunctionality.multiSessionProtocol,
      lazySessionStep, tagRelayFunc, tagRelayStep, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Finset.notMem_empty, ↓reduceIte,
      ProbOracleComp.sample_pure, pure_bind, id_eq,
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Machine.closeProgram_map, Machine.closeProgram_pure, ProbComp.eval_map, ProbComp.eval_pure,
      Option.getD_some, Bool.and_self, Bool.not_true, PMF.pure_map, PMF.pure_apply,
      Bool.true_eq_false]
  let test : UCTest 2 Bool Bool
      (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 4) Bool)
        (SubSessionBackdoor (Fin 4) Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := ⟨∅, zTagJoint 4, []⟩
  have hZ : ucWithinCalls 0 1 test := by
    dsimp only [ucWithinCalls, zTagJoint, test]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), true)))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  have hle := hInd 0 1 test hZ
  have hadv : Game.advantage
      (ucDummyGame (compose (tagAndOuter 4 (by omega)).toJoint (tagFaultyJointProto 4)) test 0)
      (ucGame (composeMulti (tagAndOuter 4 (by omega)) tagRelayFunc.toProtocol)
        (jointDemux (dummyAdversary 2 _ _)) test 0) = 1 / 2 := by
    dsimp only [ucDummyGame, ucGame, test]
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability,
      hReal, hIdeal]
    simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_zero,
      NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_zero]
    norm_num
  rw [hadv] at hle
  have hleR : (1 / 2 : ℝ) ≤ 1 / 4 := by exact_mod_cast hle
  norm_num at hleR

end CslibFrontierTests.Crypto.UCGucJucConcrete

/-!
## Tests for the Global Random Oracle (`gRO`)

Behavioral checks for `GlobalRO.lean`:
* Concrete `gRO` semantics: cache hit returns the stored digest deterministically (`PMF.pure`),
  a fresh 2-bit cache miss assigns exact probability `1 / 4` to `[true, false]`, and querying the
  same key twice returns equal digests with probability `1`.
-/
namespace CslibFrontierTests.Crypto.UCGlobalRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal

/-! ### Concrete `gRO` hit, miss, and consistency behavior -/

private theorem gRO_cache_hit_concrete :
    Machine.closeEval
        (((gRO (fun _ => 2) 0).handle [true]).run [([true], [false, true])]) =
      PMF.pure ([false, true], [([true], [false, true])]) := by
  rw [closeEval_gRO_handle, memoize_of_some _ _ _ _ (by rfl)]
  rfl

private theorem gRO_cache_miss_concrete :
    (Machine.closeEval (((gRO (fun _ => 2) 0).handle [true]).run []))
        ([true, false], [([true], [true, false])]) = (1 / 4 : ℝ≥0∞) := by
  rw [closeEval_gRO_handle, memoize_of_none _ _ _ (by rfl)]
  change ((BitString.uniformList 2).map fun v => (v, [([true], v)]))
      ([true, false], [([true], [true, false])]) = (1 / 4 : ℝ≥0∞)
  rw [Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hvec : List.ofFn ![true, false] = [true, false] := rfl
  rw [BitString.uniformList, ← hvec,
    Probability.PMF.map_apply_of_injective _ List.ofFn_injective]
  simp [Probability.PMF.uniformOfFintype_apply]

private theorem gRO_two_query_consistent (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool) :
    ((gRO outLen κ).run do
      let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      return decide (v₁ = v₂)).eval = PMF.pure true := by
  rw [Machine.eval_run_eq_bind_closeEval]
  change (ProbComp.eval (pure ([] : List (List Bool × List Bool)))).bind
    (fun s : List (List Bool × List Bool) =>
      (Machine.closeEval ((gRO outLen κ).runFrom _ s)).map Prod.fst) = PMF.pure true
  rw [ProbComp.eval_pure, PMF.pure_bind,
    gRO_runFrom_query_bind_query outLen κ q [] (fun v₁ v₂ => pure (decide (v₁ = v₂)))]
  simp only [Machine.closeEval, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    gRO, StateT.run, Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, decide_true, PMF.bind_const]

end CslibFrontierTests.Crypto.UCGlobalRO
