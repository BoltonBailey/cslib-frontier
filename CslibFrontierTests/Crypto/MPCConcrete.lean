/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
import CslibFrontier.Crypto.Protocols.MPC.IKNP.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.MPCAsymptotic
import Mathlib.Tactic.NormNum.Prime

/-!
# Nonvacuity and boundary tests for concrete semi-honest MPC security

Exercises all non-duplicative concrete declarations in
`CslibFrontier/Crypto/Protocols/MPC/Asymptotic.lean` (`ProtocolFamily.SemiHonestWithin`),
`DDHOT/Concrete.lean`, `IKNP/Concrete.lean`, and `EmptyCoalitionConcrete.lean` with discharged
hypotheses (zero `False` or uninstantiated computational assumptions):

1. Positive, close-simulator, resource-monotone, threshold `Filter.eventually_ge_atTop`, and
   refuted `ProtocolFamily.SemiHonestWithin` witnesses reusing
   `CslibFrontierTests.Crypto.MPCAsymptotic`'s `sendFamily`, `sendSimulator`, and
   `compareEnvironment`.
2. Explicit finite-group (`ZMod 7`) and Schnorr-group (`schnorrDecodableGroups`, `d23`) checks for
   `ddhOT_sender_indistinguishableWithin`, `ddhOT_receiver_indistinguishableWithin_of_reduction`,
   `ddhOTUnchecked_malicious_not_indistinguishableWithin` (at `5 / 6 < 1 - 1 / 7`), and all four
   static coalitions (`∅`, `{0}`, `{1}`, `Finset.univ`) of `ddhOTProbFamily` (showing concrete
   `≤ 1 / 4` at `n = 3` for `{0}` and `≤ 7 / 8` at `n = 4` for `{1}` against environments that
   ignore DDH `candidateShared`).
3. Discharged concrete `IKNP` security for `fun xs => xs.headD false` with `m _ = 1` at
   `1 ≤ k` (proving `CorrelationRobust.advantage = 0` for all distinguishers when `1 ≤ k`,
   contrast at `k = 0` with advantage `1 / 2`, finite-control `WithinCRControl` /
   `WithinIKNPControl` input-reading non-vacuity and `m = 1` `SemiHonestSecure` recovery, and
   explicit zero-kappa / two-query parity / weak-world separations).
4. Concrete empty-coalition bounds, distinct-resource `forgetViews` transfers (`Bool → ℕ × ℕ`),
   `CloseTo` output-correctness characterization, `k = 0` collapse vs. `1 ≤ k` separations, and
   PPT `Game.IndistinguishableWithin.not_of_lt` witnesses for `EmptyCoalitionConcrete.lean`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCConcrete

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MPCAsymptotic
open scoped NNReal

/-! ### 1. `ProtocolFamily.SemiHonestWithin` witnesses reusing `MPCAsymptotic` -/

private noncomputable def trueConstEnv : Environment (sendFamily true) noSetup {1} where
  choose _ _ _ := pure ⟨fun _ => true, []⟩
  guess _ _ _ _ := pure true

/-- Positive `0`-error concrete `SemiHonestWithin` witness on `sendFamily true`. -/
private theorem semiHonestWithin_send_true :
    (sendFamily true).SemiHonestWithin (Resource := Unit) (fun _ _ => noOracleWorld)
      (fun _ _ => sendFunctionality true) noSetup {1} (sendEncoding true)
      (fun _ _ _ => True) (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect isPPT_sendSimulator _ idealJoint_sendSimulator

/-- `SemiHonestWithin.mono` and `.of_within` specialize cleanly on `sendFamily true`. -/
private theorem semiHonestWithin_send_true_mono_of_within :
    (sendFamily true).SemiHonestWithin (Resource := Unit) (fun _ _ => noOracleWorld)
      (fun _ _ => sendFunctionality true) noSetup {1} (sendEncoding true)
      (fun _ _ Z => Z = trueConstEnv) (fun _ _ => 1 / 8) :=
  (semiHonestWithin_send_true.mono (fun _ _ => by norm_num)).of_within
    (fun _ r => r) (fun _ _ _ _ => trivial)

/-- `SemiHonestWithin.of_close_sim` adds the simulator distance `δ n` cleanly. -/
private theorem semiHonestWithin_send_true_close_sim :
    (sendFamily true).SemiHonestWithin (Resource := Unit) (fun _ _ => noOracleWorld)
      (fun _ _ => sendFunctionality true) noSetup {1} (sendEncoding true)
      (fun _ _ _ => True) (fun n _ => 1 / 2 ^ (n + 1)) := by
  have hid :
      Game.IndistinguishableWithin ((sendFamily true).realGame (fun _ _ => noOracleWorld)
          noSetup {1})
        ((sendFamily true).idealGame (fun _ _ => sendFunctionality true)
          noSetup {1} sendSimulator)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro _ _ Z _
    rw [ProtocolFamily.realGame_eq_idealGame idealJoint_sendSimulator, Game.advantage_self]
  exact (ProtocolFamily.SemiHonestWithin.of_close_sim (E := sendEncoding true)
    (δ := fun n => 1 / 2 ^ (n + 1)) hid isPPT_sendSimulator
    fun _ _ _ _ _ => by simp only [Game.advantage_self, zero_le]).mono
    fun n _ => by simp

/-- Recover `(sendFamily true).SemiHonestSecure` via `semiHonestSecure_of_schedule` when
admissibility holds eventually (`1 ≤ n` via `Filter.eventually_ge_atTop 1`). -/
private theorem semiHonestSecure_send_true_of_schedule :
    (sendFamily true).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => sendFunctionality true) noSetup {1} (sendEncoding true) := by
  have hconc :
      (sendFamily true).SemiHonestWithin (Resource := Unit) (fun _ _ => noOracleWorld)
        (fun _ _ => sendFunctionality true) noSetup {1} (sendEncoding true)
        (fun n _ _ => 1 ≤ n) (fun _ _ => 0) :=
    ProtocolFamily.SemiHonestWithin.of_perfect isPPT_sendSimulator _ idealJoint_sendSimulator
  exact hconc.semiHonestSecure_of_schedule
    (fun r => r = fun _ => ())
    (fun _ _ => ⟨fun _ => (), rfl, Filter.eventually_ge_atTop 1⟩)
    fun _ _ => negligible_zero

/-- Negative concrete `SemiHonestWithin` witness: `sendFamily false` fails at error `1 / 4` against
`compareEnvironment` (real and ideal advantage equals `1 / 2`). -/
private theorem not_semiHonestWithin_send_false :
    ¬ (sendFamily false).SemiHonestWithin (Resource := Unit) (fun _ _ => noOracleWorld)
      (fun _ _ => sendFunctionality false) noSetup {1} (sendEncoding false)
      (fun _ _ Z => Z = compareEnvironment) (fun _ _ => 1 / 4) := by
  rintro ⟨S, -, hind⟩
  have h := hind 0 () compareEnvironment rfl
  simp only [realGame_compareEnvironment, idealGame_compareEnvironment] at h
  have hle :
      (Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) : ℝ) ≤ (1 / 4 : ℝ) :=
    NNReal.coe_le_coe.mpr h
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hs1, hs2] at hle
  norm_num [Real.dist_eq] at hle

/-! ### 2. Discharged concrete `DDHOT` bounds & malicious separation -/

/-- `0`-error sender privacy of `ddhOTProtocol` on `(ZMod 7, 1, 7)` against a concrete
non-constant distinguisher inspecting the sender's second input message. -/
private theorem ddhOT_zmod7_sender_concrete :
    let x : ∀ _ : ℕ, (i : Fin 2) → OTIn (ZMod 7) i :=
      fun _ => Fin.cases ((1, 2) : ZMod 7 × ZMod 7) (fun _ => false)
    let D : ∀ _ : ℕ,
        ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (ZMod 7)) (DDHOTCoins 7) (ddhOTSchedule (ZMod 7)) i) ×
        ((i : Fin 2) → OTOut (ZMod 7) i) → ProbComp Bool :=
      fun _ r => pure (decide ((r.1 ⟨0, Finset.mem_singleton_self 0⟩).input.2 = 2))
    Game.advantage
      (composeOuterIdealGame (fun _ => otFunctionality (ZMod 7)) (fun _ => {0})
        (fun _ => ddhOTSenderSim (1 : ZMod 7) 7) x D 3)
      (composeOuterRealGame (fun _ => ddhOTProtocol (1 : ZMod 7) 7) (fun _ => noOracleWorld)
        (fun _ => {0}) x D 3) ≤ 0 := by
  intro x D
  exact ddhOT_sender_indistinguishableWithin (fun _ => ZMod 7) (fun _ => 1) (fun _ => 7) x
    (fun _ (_ : Unit) D' => D' = D) 3 () D rfl

/-- Distinguisher predicate ignoring the unchosen OT ciphertext coordinate on `(ZMod 7, x)`:
satisfied by any non-constant distinguisher that only inspects the public element `u` or chosen
branch. -/
private def ignoresUnchosenOTBranch
    (x : ∀ _ : ℕ, (i : Fin 2) → OTIn (ZMod 7) i) (_n : ℕ) (_r : Unit)
    (D : ℕ →
      ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (ZMod 7)) (DDHOTCoins 7) (ddhOTSchedule (ZMod 7)) i) ×
      ((i : Fin 2) → OTOut (ZMod 7) i) → ProbComp Bool) : Prop :=
  ∀ k (b : ZMod 7) (u : ZMod 7) (p₀ p₁ : ZMod 7 × ZMod 7) (c' : ZMod 7),
    let σ : Bool := x k 1
    let modReply :=
      if σ then ((p₀.1, c'), p₁) else (p₀, (p₁.1, c'))
    D k (singletonView (ddhOTReceiverViewWith (x k 1) b u (p₀, p₁)), otOutputs (x k)) =
      D k (singletonView (ddhOTReceiverViewWith (x k 1) b u modReply), otOutputs (x k))

/-- Discharged `ddhOT_receiver_indistinguishableWithin_of_reduction` on `(ZMod 7, 1, 7)` for every
distinguisher satisfying `ignoresUnchosenOTBranch`, together with a non-constant witness reading the
receiver's received public element `u`. -/
private theorem ddhOT_zmod7_receiver_discharged :
    let x : ∀ _ : ℕ, (i : Fin 2) → OTIn (ZMod 7) i :=
      fun _ => Fin.cases ((3, 5) : ZMod 7 × ZMod 7) (fun _ => true)
    let D₀ : ∀ _ : ℕ,
        ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (ZMod 7)) (DDHOTCoins 7) (ddhOTSchedule (ZMod 7)) i) ×
        ((i : Fin 2) → OTOut (ZMod 7) i) → ProbComp Bool :=
      fun _ r => pure (decide ((r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl = 0))
    ignoresUnchosenOTBranch x 0 () D₀ ∧
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => otFunctionality (ZMod 7)) (fun _ => {1})
          (fun _ => ddhOTReceiverSim (1 : ZMod 7) 7) x)
        (composeOuterRealGame (fun _ => ddhOTProtocol (1 : ZMod 7) 7) (fun _ => noOracleWorld)
          (fun _ => {1}) x)
        (ignoresUnchosenOTBranch x) (fun _ _ => 0) := by
  intro x D₀
  refine ⟨fun k b u p₀ p₁ c' => by
    dsimp only [D₀, singletonView, ddhOTReceiverViewWith]
    rfl, ?_⟩
  let WithinDDH : ℕ → Unit → (∀ _ : ℕ, ZMod 7 → ZMod 7 → ZMod 7 → ProbComp Bool) → Prop :=
    fun _ _ A => ∀ k a₁ a₂ w₁ w₂, A k a₁ a₂ w₁ = A k a₁ a₂ w₂
  have hDDH :
      Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (ddhRealExperiment 7 (1 : ZMod 7) (A k)))
        (fun A k => ProbComp.eval (ddhRandomExperiment 7 (1 : ZMod 7) (A k)))
        WithinDDH (fun _ _ => 0) := by
    intro n _ A hA
    have heq :
        ProbComp.eval (ddhRealExperiment 7 (1 : ZMod 7) (A n)) =
          ProbComp.eval (ddhRandomExperiment 7 (1 : ZMod 7) (A n)) := by
      simp only [ddhRealExperiment, ddhRandomExperiment, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
      have hinner :
          (fun c : ZMod 7 => ProbComp.eval (A n (a • 1) (b • 1) (c • 1))) =
            fun _ => ProbComp.eval (A n (a • 1) (b • 1) 0) :=
        funext fun c => congrArg ProbComp.eval (hA n (a • 1) (b • 1) (c • 1) 0)
      rw [hinner, PMF.bind_const, hA n (a • 1) (b • 1) ((a * b) • 1) 0]
    change Game.advantage (ProbComp.eval (ddhRealExperiment 7 1 (A n)))
      (ProbComp.eval (ddhRandomExperiment 7 1 (A n))) ≤ 0
    rw [heq, Game.advantage_self]
  refine ddhOT_receiver_indistinguishableWithin_of_reduction (fun _ => ZMod 7) (fun _ => 1)
    (fun _ => 7) (fun _ y => ⟨y, by simp⟩) x (ignoresUnchosenOTBranch x) WithinDDH
    (fun _ r => r) (fun _ _ => 0) hDDH fun n _ D hD k a₁ a₂ w₁ w₂ => ?_
  simp only [ddhOTReduction, ddhOTReductionOf, ddhOTReductionWithCoinsOf]
  refine congrArg (Bind.bind _) (funext fun b => congrArg (Bind.bind _) (funext fun r =>
    congrArg (Bind.bind _) (funext fun s => ?_)))
  cases hσ : x k 1
  · let e : ZMod 7 := r • 1 + s • a₁
    simpa [hσ, e] using hD k b a₁ (e, b • e + (x k 0).1) (a₂, w₁ - b • a₂ + (x k 0).2)
      (w₂ - b • a₂ + (x k 0).2)
  · let e : ZMod 7 := r • 1 + s • a₁
    simpa [hσ, e] using hD k b a₁ (a₂, w₁ - b • a₂ + (x k 0).1) (e, b • e + (x k 0).2)
      (w₂ - b • a₂ + (x k 0).1)

/-- `ddhOTUncheckedProtocol` over `ZMod 7` separates every malicious simulator below
`5 / 6 < 1 - (7 : ℝ)⁻¹` (concrete instance `(b₀, b₁) = (1, 2)` and fixed dummy simulator). -/
private theorem ddhOTUnchecked_zmod7_malicious_separation :
    let S : ∀ _ : ℕ, ProbComp (Bool × (ZMod 7 → ProbComp (ZMod 7 × ZMod 7))) :=
      fun _ => pure (false, fun _ => pure (0, 0))
    ¬ Game.IndistinguishableWithin (Adversary := Unit) (Resource := Unit)
      (fun _ _ => ProbComp.eval (ddhOTUncheckedRealGame (1 : ZMod 7) 7 1 2))
      (fun _ k => ProbComp.eval (ddhOTUncheckedIdealGame (S k)))
      (fun _ _ _ => True) (fun _ _ => (5 / 6 : ℝ≥0)) := by
  intro S
  refine ddhOTUnchecked_malicious_not_indistinguishableWithin (fun _ => ZMod 7)
    (fun _ => 1) (fun _ => 7) (fun _ => 1) (fun _ => 2) S
    (fun _ (_ : Unit) _ => True) 0 () trivial ?_
  rw [ZMod.card]
  norm_num

private abbrev sg : PrimeOrderGroupFamily := schnorrDecodableGroups.toPrimeOrderGroupFamily

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete sender-corrupting environment over `(sg, d23)` picking messages `(0, g)` and bit
`false`, and returning `true`. -/
private noncomputable def constSenderEnv :
    Environment sg.ddhOTProbFamily (fun _ => PMF.pure d23) {0} where
  choose _ d _ := pure ⟨Fin.cases (0, sg.generator d) (fun _ => false), []⟩
  guess _ _ _ _ := pure true

/-- Concrete receiver-corrupting environment over `(sg, d23)` picking messages `(0, g)` and bit
`false`, and returning `true`. -/
private noncomputable def constRecvEnv :
    Environment sg.ddhOTProbFamily (fun _ => PMF.pure d23) {1} where
  choose _ d _ := pure ⟨Fin.cases (0, sg.generator d) (fun _ => false), []⟩
  guess _ _ _ _ := pure true

/-- Concrete instantiation of all four coalition security bounds (`∅`, `{0}`, `{1}`, `Finset.univ`)
for `sg.ddhOTProbFamily` with `setup _ = PMF.pure d23`, evaluating `≤ 1 / 4` at `n = 3` for `{0}`
and `≤ 7 / 8` at `n = 4` for `{1}` against environments ignoring DDH `candidateShared`. -/
private theorem ddhOTProbFamily_d23_all_coalitions :
    let setup : ℕ → PMF sg.Desc := fun _ => PMF.pure d23
    (sg.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (sg.Carrier d)) setup ∅ sg.ddhOTEncoding
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (sg.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (sg.Carrier d)) setup {0} sg.ddhOTEncoding
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 / 2 ^ n)) ∧
    (∃ S₀, Game.advantage
      (sg.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {0} constSenderEnv 3)
      (sg.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (sg.Carrier d)) setup {0} S₀
        constSenderEnv 3) ≤ 1 / 4) ∧
    (sg.ddhOTProbFamily.SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => otFunctionality (sg.Carrier d)) setup Finset.univ sg.ddhOTEncoding
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (∃ S₁, Game.advantage
      (sg.ddhOTProbFamily.realGame (fun _ _ => noOracleWorld) setup {1} constRecvEnv 4)
      (sg.ddhOTProbFamily.idealGame (fun _ d => otFunctionality (sg.Carrier d)) setup {1} S₁
        constRecvEnv 4) ≤ 7 / 8) := by
  intro setup
  refine ⟨sg.ddhOTProbFamily_empty_semiHonestWithin setup (fun _ _ _ => True),
    sg.ddhOTProbFamily_sender_semiHonestWithin setup (fun _ _ _ => True),
    ⟨sg.ddhOTSenderSimProb, (sg.ddhOTProbFamily_sender_indistinguishableWithin setup
      (fun _ (_ : Unit) _ => True) 3 () constSenderEnv trivial).trans (by norm_num)⟩,
    sg.ddhOTProbFamily_univ_semiHonestWithin setup (fun _ _ _ => True), ?_⟩
  let WithinDDH : ℕ → Unit → sg.DDHDistinguisher → Prop :=
    fun _ _ D => ∀ n d, d ∈ (setup n).support → ∀ a₁ a₂ w₁ w₂, D n d a₁ a₂ w₁ = D n d a₁ a₂ w₂
  have hDDH : Game.IndistinguishableWithin (sg.ddhRealGame setup) (sg.ddhRandomGame setup)
      WithinDDH (fun _ _ => 0) := by
    intro n _ D hD
    have heq : sg.ddhRealGame setup D n = sg.ddhRandomGame setup D n := by
      simp only [ddhRealGame_eq, ddhRandomGame_eq, Game.withSetup, eval_ddhRealExperiment,
        eval_ddhRandomExperiment]
      refine PMF.bind_congr_on_support (setup n) _ _ fun d hd =>
        congrArg (PMF.bind _) (funext fun a =>
          congrArg (PMF.bind _) (funext fun b => ?_))
      have hinner :
          (fun c : ZMod (sg.order d) =>
            ProbComp.eval (D n d (a • sg.generator d) (b • sg.generator d) (c • sg.generator d))) =
          fun _ => ProbComp.eval (D n d (a • sg.generator d) (b • sg.generator d) 0) :=
        funext fun c => congrArg ProbComp.eval (hD n d hd _ _ _ 0)
      rw [hinner, PMF.bind_const, hD n d hd _ _ _ 0]
    rw [heq, Game.advantage_self]
  have hrecv := sg.ddhOTProbFamily_receiver_indistinguishableWithin_of_reduction setup
    (WithinOT := fun _ (_ : Unit) Z => Z = constRecvEnv) (WithinDDH := WithinDDH)
    (fun _ r => r) hDDH fun _ _ Z hZ k d hd a₁ a₂ w₁ w₂ => by
      subst hZ
      simp only [ddhOTReceiverToDDHDistinguisher, hd, ↓reduceDIte, ddhOTReductionWithCoinsOf,
        constRecvEnv]
  exact ⟨sg.ddhOTReceiverSimProb, (hrecv 4 () constRecvEnv rfl).trans (by norm_num)⟩

/-! ### 3. Discharged concrete `IKNP` bounds and `k = 0` vs `1 ≤ k` threshold -/

/-- Sampling `u : Fin 1 → Bool` and feeding `u` into `A (t, u)` reduces to drawing `b : Bool`
and passing `fun _ => b`. -/
private theorem idealGame_finOne_eq {k : ℕ}
    (A : CorrelationRobust.Adversary 1 (BitString k) Bool) :
    CorrelationRobust.idealGame A =
      (PMF.uniformOfFintype (Fin 1 → BitString k)).bind fun t =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          ProbComp.eval (A (t, fun _ => b)) := by
  simp only [CorrelationRobust.idealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  have h1 : ((PMF.uniformOfFintype (Fin 1 → Bool)).map fun u : Fin 1 → Bool => u 0) =
      PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have hfun : (fun u : Fin 1 → Bool => ProbComp.eval (A (t, u))) =
      fun u => (fun b => ProbComp.eval (A (t, fun _ => b))) (u 0) :=
    funext fun u => congrArg (fun u' => ProbComp.eval (A (t, u')))
      (funext fun i => by rw [Fin.fin_one_eq_zero i])
  rw [← h1, PMF.bind_map]
  exact congrArg (PMF.bind _) hfun

/-- For `1 ≤ k`, `atLevel (fun xs => xs.headD false) k 1` reads `s 0` on a single query, which
masks the output bit independently of `t`, giving `CorrelationRobust.advantage = 0` for every
adversary. -/
private theorem correlationRobust_headHash_one_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (A : CorrelationRobust.Adversary 1 (BitString k) Bool) :
    CorrelationRobust.advantage
      (CorrelationRobust.atLevel (fun xs => xs.headD false) k 1) A = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbit (t : Fin 1 → BitString (k' + 1)) :
      ((PMF.uniformOfFintype (BitString (k' + 1))).map
        fun s : BitString (k' + 1) => t 0 0 ^^ s 0) = PMF.uniformOfFintype Bool := by
    have h0 : ((PMF.uniformOfFintype (BitString (k' + 1))).map fun s : BitString (k' + 1) => s 0) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have hxor : (PMF.uniformOfFintype Bool).map (fun b => t 0 0 ^^ b) =
        PMF.uniformOfFintype Bool := by
      ext b
      cases t 0 0 <;> cases b <;>
        simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    rw [← hxor, ← h0, PMF.map_comp]
    rfl
  have hreal :
      CorrelationRobust.realGame
          (CorrelationRobust.atLevel (fun xs => xs.headD false) (k' + 1) 1) A =
        (PMF.uniformOfFintype (Fin 1 → BitString (k' + 1))).bind fun t =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            ProbComp.eval (A (t, fun _ => b)) := by
    simp only [CorrelationRobust.realGame, CorrelationRobust.atLevel, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    have hhead : (fun s : BitString (k' + 1) =>
        ProbComp.eval (A (t, fun j => (List.ofFn (t j + s)).headD false))) =
        fun s : BitString (k' + 1) =>
          (fun b => ProbComp.eval (A (t, fun _ => b))) (t 0 0 ^^ s 0) := by
      funext s
      refine congrArg (fun v : Fin 1 → Bool => ProbComp.eval (A (t, v))) (funext fun j => ?_)
      rw [Fin.fin_one_eq_zero j, List.ofFn_succ]
      simp only [List.headD_cons, Pi.add_apply]
      cases t 0 0 <;> cases s 0 <;> decide
    rw [← hbit t, PMF.bind_map]
    exact congrArg (PMF.bind _) hhead
  rw [CorrelationRobust.advantage, hreal, idealGame_finOne_eq, Game.advantage_self]

/-- Negative threshold boundary at `k = 0`: `atLevel (fun xs => xs.headD false) 0 1` returns
constant `false`, so an environment inspecting the first bit achieves advantage `1 / 2`. -/
private theorem correlationRobust_headHash_zero_advantage :
    CorrelationRobust.advantage
      (CorrelationRobust.atLevel (fun xs => xs.headD false) 0 1)
      (fun p => pure !(p.2 0)) = 1 / 2 := by
  have hr : CorrelationRobust.realGame
      (CorrelationRobust.atLevel (fun xs => xs.headD false) 0 1)
      (fun p => pure !(p.2 0)) = PMF.pure true := by
    simp only [CorrelationRobust.realGame, CorrelationRobust.atLevel, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.ofFn_zero, List.headD_nil, Bool.not_false,
      PMF.bind_const]
  have hi : CorrelationRobust.idealGame (fun p : (Fin 1 → BitString 0) × (Fin 1 → Bool) =>
      pure !(p.2 0)) = PMF.uniformOfFintype Bool := by
    have hbit : ((PMF.uniformOfFintype (BitString 1)).map fun u : BitString 1 => u 0) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
      ext b
      cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    simp only [CorrelationRobust.idealGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const]
    rw [← hnot, ← hbit, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [CorrelationRobust.advantage, hr, hi]
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hs1, hs2]
  norm_num [Real.dist_eq]

/-- Completely discharged concrete `iknpProtocol` (`{0}` and `{1}`) and `iknpFamily`
(`SemiHonestWithin` + asymptotic `SemiHonestSecure` via `Filter.eventually_ge_atTop 1`) checks
with zero uninstantiated assumptions. -/
private theorem iknp_headHash_discharged_concrete :
    let κ : ℕ → ℕ := id
    let m : ℕ → ℕ := fun _ => 1
    let x : ∀ _ : ℕ, (i : Fin 2) → (batchOTSpec 1 Bool).Query () i :=
      fun _ => Fin.cases (fun _ b => b) (fun _ _ => false)
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 Bool) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) 1 Bool) x)
      (composeOuterRealGame
        (fun k => iknpProtocol (CorrelationRobust.atLevel (fun xs => xs.headD false) k 1))
        (fun k => batchOTWorld (κ k) (BitString 1)) (fun _ => {0}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 Bool) (fun _ => {1})
        (fun k => iknpReceiverSim (CorrelationRobust.atLevel (fun xs => xs.headD false) k 1)) x)
      (composeOuterRealGame
        (fun k => iknpProtocol (CorrelationRobust.atLevel (fun xs => xs.headD false) k 1))
        (fun k => batchOTWorld (κ k) (BitString 1)) (fun _ => {1}) x)
      (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) ∧
    ((iknpFamily (fun xs => xs.headD false) m).SemiHonestWithin
      (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0}
      (iknpEncoding (fun xs => xs.headD false) m) (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    ((iknpFamily (fun xs => xs.headD false) m).SemiHonestWithin
      (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
      (iknpEncoding (fun xs => xs.headD false) m) (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0)) ∧
    ((iknpFamily (fun xs => xs.headD false) m).SemiHonestSecure
      (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
      (iknpEncoding (fun xs => xs.headD false) m)) := by
  intro κ m x
  have hinstCR :
      Game.IndistinguishableWithin
        (fun (A : ∀ k, CorrelationRobust.Adversary 1 (BitString (κ k)) Bool) k =>
          CorrelationRobust.realGame
            (CorrelationRobust.atLevel (fun xs => xs.headD false) k 1) (A k))
        (fun A k => CorrelationRobust.idealGame (A k))
        (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) :=
    fun k _ A hk => (correlationRobust_headHash_one_eq_zero hk (A k)).le
  have hfamCR :
      Game.IndistinguishableWithin
        (fun (D : CorrelationRobust.Distinguisher m) k =>
          CorrelationRobust.realGame
            (CorrelationRobust.atLevel (fun xs => xs.headD false) k 1) (D k))
        (fun D k => CorrelationRobust.idealGame (D k))
        (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) :=
    fun k _ D hk => (correlationRobust_headHash_one_eq_zero hk (D k)).le
  have hrecv :
      (iknpFamily (fun xs => xs.headD false) m).SemiHonestWithin
        (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding (fun xs => xs.headD false) m) (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) :=
    ⟨fun k _ => iknpReceiverSim (CorrelationRobust.atLevel (fun xs => xs.headD false) k (m k)),
      isPPT_iknpReceiverSim _ m (ComputableInPolyTime.headD false), fun k _ Z hk => by
        rw [realGame_iknp_receiver_eq, idealGame_iknp_receiver_eq]
        exact hfamCR k () (iknpReceiverToCR _ m Z) hk⟩
  exact ⟨iknp_sender_indistinguishableWithin κ m (fun _ => Bool)
      (fun k => CorrelationRobust.atLevel (fun xs => xs.headD false) k 1) x _,
    iknp_receiver_indistinguishableWithin_of_reduction κ m (fun _ => Bool)
      (fun k => CorrelationRobust.atLevel (fun xs => xs.headD false) k 1) x (fun k _ _ => 1 ≤ k)
      (fun k _ _ => 1 ≤ k) (fun _ r => r) (fun _ _ => 0) hinstCR fun _ _ _ hk => hk,
    iknpFamily_sender_semiHonestWithin (fun xs => xs.headD false) m _,
    hrecv,
    hrecv.semiHonestSecure_of_schedule (fun r => r = fun _ => ())
      (fun _ _ => ⟨fun _ => (), rfl, Filter.eventually_ge_atTop 1⟩)
      fun _ _ => negligible_zero⟩

section IKNPControlAndSeparationTests

open scoped ENNReal

-- Input-reading non-vacuity and monotonicity checks for `CorrelationRobust.WithinCRControl`.
example :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ k, CorrelationRobust.WithinCRControl (fun _ => 1) k B fun level p =>
        let t0 := if h : 0 < level then p.1 0 ⟨0, h⟩ else false
        pure (decide (0 < level) ^^ t0 ^^ p.2 0) := by
  let D : CorrelationRobust.Distinguisher (fun _ => 1) := fun level p =>
    let t0 := if h : 0 < level then p.1 0 ⟨0, h⟩ else false
    pure (decide (0 < level) ^^ t0 ^^ p.2 0)
  have hPPT : D.IsPPT := by
    have _ : ComputableInPolyTime (fun x : CorrelationRobust.Input (fun _ => 1) => x.level)
        (CorrelationRobust.encInput (fun _ => 1)) encUnary :=
      CorrelationRobust.encInput_level_polyTime (fun _ => 1) .id'
    have _ : ComputableInPolyTime
        (fun x : CorrelationRobust.Input (fun _ => 1) =>
          List.ofFn fun j : Fin 1 => List.ofFn (x.inputs j))
        (CorrelationRobust.encInput (fun _ => 1)) (encList encBits) :=
      (CorrelationRobust.encInput_inputs_polyTime (fun _ => 1) .id').of_enc_eq fun _ => rfl
    have _ : ComputableInPolyTime
        (fun x : CorrelationRobust.Input (fun _ => 1) => encBitString 1 x.outputs)
        (CorrelationRobust.encInput (fun _ => 1)) encBits :=
      CorrelationRobust.encInput_outputs_polyTime (fun _ => 1) .id'
    have _ : ComputableInPolyTime
        (fun p : (ℕ × Bool) × Bool => decide (0 < p.1.1) ^^ p.1.2 ^^ p.2)
        (encProd (encProd encUnary encBool) encBool) encBool := by realize_ppt
    have hprog : IsPPTOn (CorrelationRobust.encInput (fun _ => 1)) encBool (fun x =>
        let t0 := ((List.ofFn fun j : Fin 1 => List.ofFn (x.inputs j)).headD []).headD false
        let y0 := (encBitString 1 x.outputs).headD false
        pure (decide (0 < x.level) ^^ t0 ^^ y0)) := by
      realize_ppt
    refine hprog.congr fun x => ?_
    rcases x with ⟨level, inputs, outputs⟩
    simp only [D, encBitString, List.ofFn_succ, List.headD_cons]
    cases level with
    | zero => simp [List.ofFn_zero]
    | succ k' => simp [List.ofFn_succ]
  obtain ⟨B, hpoly, hB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hPPT
  refine ⟨⟨B.tapes + 1, B.states + 1, fun len => B.profile len + 1⟩, by fun_prop, fun k =>
    ComputesInControlTimeOn.mono (hB k) (Nat.le_succ _) (Nat.le_succ _)
      (fun _ => Nat.le_succ _)⟩

-- Input-reading non-vacuity and profile-monotonicity checks for `WithinIKNPControl`.
example :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinIKNPControl (fun xs => xs.headD false) (fun _ => 1) {1} n B
        { choose := fun k _ _ => pure
            ⟨Fin.cases (fun _ _ => false) (fun _ _ => decide (0 < k)), [decide (0 < k)]⟩
          guess := fun _ _ state r =>
            pure (state.headD false ^^
              (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl 0 false ^^ r.2 1 0) } := by
  let Z : Environment (iknpFamily (fun xs => xs.headD false) (fun _ => 1))
      (fun _ => PMF.pure ()) {1} :=
    { choose := fun k _ _ => pure
        ⟨Fin.cases (fun _ _ => false) (fun _ _ => decide (0 < k)), [decide (0 < k)]⟩
      guess := fun _ _ state r =>
        pure (state.headD false ^^
          (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl 0 false ^^ r.2 1 0) }
  let E := iknpEncoding (fun xs => xs.headD false) (fun _ => 1)
  have hPPT : Z.IsPPT E := by
    refine ⟨?_, ?_⟩
    · have hprog : IsPPTOn (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
          (fun p => pure (fun i : Fin 2 =>
            (Fin.cases (motive := fun i => E.input.Rep i)
              ([false], [false]) (fun _ => [decide (0 < p.1)]) i : E.input.Rep i),
            [decide (0 < p.1)])) := by
        realize_ppt
      refine (isPPTOn_encSupportedDesc_of_total hprog).congr fun ⟨⟨k, _⟩, _⟩ => ?_
      simp only [Z, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext ?_ rfl)
      funext i
      fin_cases i <;> rfl
    · let recv : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
      have _ : ComputableInPolyTime
          (fun y : GuessInput (iknpFamily (fun xs => xs.headD false) (fun _ => 1)) {1} =>
            E.view.rep y.secParam y.desc 1 (y.views recv))
          (encGuessInput E) encIKNPReceiverViewWords :=
        E.view.encCoalition_apply_polyTime (encGuessInput_views_polyTime E .id') recv
      have _ : ComputableInPolyTime
          (fun y : GuessInput (iknpFamily (fun xs => xs.headD false) (fun _ => 1)) {1} => y.state)
          (encGuessInput E) encBits :=
        encGuessInput_state_polyTime E .id'
      have _ : ComputableInPolyTime
          (fun y : GuessInput (iknpFamily (fun xs => xs.headD false) (fun _ => 1)) {1} =>
            E.output.rep y.secParam y.desc 1 (y.outputs 1))
          (encGuessInput E) encBits :=
        E.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime E .id') 1
      have hprog : IsPPTOn (encGuessInput E) encBool (fun y =>
          pure (y.state.headD false ^^
            (E.view.rep y.secParam y.desc 1 (y.views recv)).masked₀.headD false ^^
            (E.output.rep y.secParam y.desc 1 (y.outputs 1)).headD false)) := by
        realize_ppt
      refine hprog.congr fun y => ?_
      rcases y with ⟨k, ⟨⟩, state, views, outputs⟩
      rfl
  obtain ⟨B, hpoly, hB⟩ := exists_withinIKNPControl_of_isPPT hPPT
  refine ⟨⟨B.tapes + 1, B.states + 1, fun len => B.profile len + 1⟩, by fun_prop, fun n =>
    WithinIKNPControl.mono (Nat.le_succ _) (Nat.le_succ _) (fun _ => Nat.le_succ _) (hB n)⟩

-- Finite-control `headD` (`m = 1`) transfers, `SemiHonestSecure`, and `of_controlWithin`.
example :
    let m : ℕ → ℕ := fun _ => 1
    let hash : List Bool → Bool := fun xs => xs.headD false
    let εCR : ℕ → ControlTime.ControlProfile → ℝ≥0 := fun k _ => if 1 ≤ k then 0 else 1
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
          (fun _ => PMF.pure ()) {1})
        ((iknpFamily hash m).idealGame (fun n _ => batchOTFunctionality (m n) Bool)
          (fun _ => PMF.pure ()) {1}
          fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)))
        (WithinIKNPControl hash m {1})
        (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c d B))) ∧
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding hash m) (WithinIKNPControl hash m {1})
        (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c d B))) ∧
      ((iknpFamily hash m).SemiHonestSecure (fun n _ => batchOTWorld n (BitString (m n)))
          (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0}
          (iknpEncoding hash m) ∧
        (iknpFamily hash m).SemiHonestSecure (fun n _ => batchOTWorld n (BitString (m n)))
          (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
          (iknpEncoding hash m)) ∧
      ¬ ∀ m' : ℕ → ℕ, PolynomiallyBounded m' →
        ∃ ε' : ℕ → ControlTime.ControlProfile → ℝ≥0,
          Game.IndistinguishableWithin
            (fun (D : CorrelationRobust.Distinguisher m') k =>
              CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m' k)) (D k))
            (fun D k => CorrelationRobust.idealGame (D k))
            (CorrelationRobust.WithinCRControl m') ε' ∧
          ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
            Negligible fun k => ε' k B := by
  intro m hash εCR
  have hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k))
      (CorrelationRobust.WithinCRControl m) εCR := by
    intro k _ D _
    by_cases hk : 1 ≤ k
    · simp only [εCR, hk, ↓reduceIte]
      exact (correlationRobust_headHash_one_eq_zero hk (D k)).le
    · simp only [εCR, hk, ↓reduceIte]
      exact Game.advantage_le_one _ _
  have hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun k => εCR k B := by
    intro B _ d
    exact tendsto_const_nhds.congr'
      ((Filter.eventually_ge_atTop 1).mono fun k hk => by simp [εCR, hk])
  obtain ⟨kG1, sG1, c1, d1, hc1, hd1, h1⟩ :=
    iknpFamily_receiver_indistinguishableWithin_of_controlWithin m
      (ComputableInPolyTime.headD false)
  obtain ⟨kG2, sG2, c2, d2, hc2, hd2, h2⟩ :=
    iknpFamily_receiver_semiHonestWithin_of_controlWithin m (ComputableInPolyTime.headD false)
  refine ⟨⟨kG1, sG1, c1, d1, hc1, hd1, h1 hCR⟩,
    ⟨kG2, sG2, c2, d2, hc2, hd2, h2 hCR⟩,
    iknpSemiHonestSecure_of_controlWithin m (ComputableInPolyTime.headD false) hCR hneg,
    fun h => CorrelationRobust.not_correlationRobust_headD
      (CorrelationRobust.of_controlWithin (ComputableInPolyTime.headD false) h)⟩

end IKNPControlAndSeparationTests

/-! ### 4. Concrete empty-coalition bounds, `forgetViews` transfers, and separations -/

section EmptyCoalitionTests

open scoped ENNReal

private def wrongOutputEnc : wrongOutputFamily.Encoding where
  desc := encUnit
  input := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl Bool }
  output := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl Bool }
  view :=
    { Rep := fun _ => Bool, enc := fun _ => encBool
      rep := fun _ _ _ =>
        ⟨fun v => v.input, fun v₁ v₂ h => by ext <;> first | exact h | rfl⟩ }

private def finBits (k : ℕ) : Fin (k + 1) ↪ List Bool where
  toFun a := encUnary a.val
  inj' _ _ h := Fin.ext (encUnary.injective h)

private def leakyEnc (k : ℕ) : (leakyCorrectFamily k).Encoding where
  desc := encUnit
  input :=
    { Rep := fun _ => Fin (k + 1), enc := fun _ => finBits k
      rep := fun _ _ _ => .refl (Fin (k + 1)) }
  output :=
    { Rep := fun _ => Fin (k + 1), enc := fun _ => finBits k
      rep := fun _ _ _ => .refl (Fin (k + 1)) }
  view :=
    { Rep := fun _ => Fin (k + 1) × Fin (k + 1)
      enc := fun _ => encProd (finBits k) (finBits k)
      rep := fun _ _ i =>
        ⟨fun v => (v.input, if h : i = 1 then v.received.1 h else 0), by
          intro v₁ v₂ hv
          have hin : v₁.input = v₂.input := congrArg Prod.fst hv
          have hrc := congrArg Prod.snd hv
          ext
          · exact hin
          · cases v₁.coins; cases v₂.coins; rfl
          · refine Prod.ext (funext fun hi => ?_) ?_
            · obtain rfl := hi
              simpa using congrArg Prod.snd hv
            · cases v₁.received.2; cases v₂.received.2; rfl⟩ }

/-- `forgetViews` lifts concrete `Game.IndistinguishableWithin` and `SemiHonestWithin` across
distinct resource types (`Bool → ℕ × ℕ`) on the collapsed `k = 0` case of `leakyCorrectFamily`. -/
example :
    Game.IndistinguishableWithin
        ((leakyCorrectFamily 0).realGame (fun _ _ => noOracleWorld) noSetup ∅)
        ((leakyCorrectFamily 0).idealGame (leakyCorrectFunc 0) noSetup ∅
          (SimulatorFamily.empty (leakyCorrectFamily 0)))
        (fun _ b _ => b = true) (fun _ b => if b = true then 0 else 1) ∧
      (leakyCorrectFamily 0).SemiHonestWithin (fun _ _ => noOracleWorld) (leakyCorrectFunc 0)
        noSetup ∅ (leakyEnc 0)
        (fun _ b _ => b = true) (fun _ b => if b = true then 0 else 1) := by
  let S0 : SimulatorFamily (leakyCorrectFamily 0) {1} := leakyZeroSim 0
  have hzero : ∀ (Z : Environment (leakyCorrectFamily 0) noSetup {1}) (n : ℕ),
      (leakyCorrectFamily 0).realGame (fun _ _ => noOracleWorld) noSetup {1} Z n =
        (leakyCorrectFamily 0).idealGame (leakyCorrectFunc 0) noSetup {1} S0 Z n := by
    intro Z n
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame]
    refine PMF.bind_congr_on_support (noSetup n) _ _ fun d hd => ?_
    split_ifs with h
    swap
    · exact absurd hd h
    refine congrArg (PMF.bind (ProbComp.eval (Z.choose n d h))) (funext fun c =>
      congrArg (fun p : PMF _ => p.bind fun r => ProbComp.eval (Z.guess n d c.state r)) ?_)
    dsimp only [leakyCorrectFamily, leakyCorrectFunc]
    have hr : ∀ r₁ r₂ : ((i : ({1} : Finset (Fin 2))) →
        PartyView (m := 2) (spec := noOracleSpec) (fun _ => Fin 1) (fun _ => Unit)
          [.message 0 1 (Fin 1)] i.val) × ((i : Fin 2) → Fin 1), r₁ = r₂ := by
      rintro ⟨v₁, o₁⟩ ⟨v₂, o₂⟩
      refine Prod.ext (funext fun i => ?_) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
      refine PartyView.ext (Fin.ext (by omega))
        (by cases (v₁ i).coins; cases (v₂ i).coins; rfl)
        (Prod.ext (funext fun _ => Fin.ext (by omega)) ?_)
      cases (v₁ i).received.2; cases (v₂ i).received.2; rfl
    ext r
    have hts : ∀ (p : PMF _), p r = 1 := fun p => by
      have hs := p.tsum_coe
      rwa [tsum_eq_single r (fun y hy => (hy (hr y r)).elim)] at hs
    rw [hts, hts]
  have hI : Game.IndistinguishableWithin
      ((leakyCorrectFamily 0).realGame (fun _ _ => noOracleWorld) noSetup {1})
      ((leakyCorrectFamily 0).idealGame (leakyCorrectFunc 0) noSetup {1} S0)
      (fun n (r : ℕ × ℕ) _ => r.1 = n ∧ r.1 < r.2)
      (fun _ r => if r.1 < r.2 then 0 else 1) := by
    intro n r Z _
    simp only [hzero, Game.advantage_self]
    positivity
  refine ⟨?_, ?_⟩
  · refine (ProtocolFamily.indistinguishableWithin_empty_of_forgetViews
      (ResourceEmpty := Bool) (ResourceI := ℕ × ℕ)
      (WithinEmpty := fun _ b _ => b = true) (mapRes := fun n b => (n, if b then n + 1 else n))
      (fun n b Z hb => by simp [hb]) hI).mono fun _ b => ?_
    cases b <;> simp
  · refine (ProtocolFamily.semiHonestWithin_empty_of_forgetViews (leakyEnc 0)
      (ResourceEmpty := Bool) (ResourceI := ℕ × ℕ)
      (WithinEmpty := fun _ b _ => b = true) (mapRes := fun n b => (n, if b then n + 1 else n))
      (fun n b Z hb => by simp [hb]) hI).mono fun _ b => ?_
    cases b <;> simp

/-- Empty-coalition output marginal equations, `CloseTo` game lifts (`wrongOutputFamily` and
`leakyCorrectFamily`), sharp `1` vs `1 / 2` `SemiHonestWithin` boundary on `wrongOutputFamily`,
and `wrongOutputEnv.IsPPT`. -/
example (k : ℕ) (S : SimulatorFamily wrongOutputFamily ∅) :
    ((wrongOutputFamily.protocol 0 ()).realJoint noOracleWorld ∅
        (fun _ => true) =
      (((wrongOutputFamily.protocol 0 ()).realJoint noOracleWorld ∅
          (fun _ => true)).map Prod.snd).map
        (fun out => (fun i => isEmptyElim i, out))) ∧
      (ProbComp.eval (idealJoint (wrongOutputFunc 0 ()) ∅ (S 0 ())
          (fun _ => true)) =
        (ProbComp.eval (wrongOutputFunc 0 () (fun _ => true))).map
          (fun out => (fun i => isEmptyElim i, out))) ∧
      CloseTo (wrongOutputFamily.realGame (fun _ _ => noOracleWorld) noSetup ∅
          (wrongOutputEnv noSetup) 0)
        (wrongOutputFamily.idealGame wrongOutputFunc noSetup ∅
          (SimulatorFamily.empty wrongOutputFamily) (wrongOutputEnv noSetup) 0) 1 ∧
      wrongOutputFamily.SemiHonestWithin (fun _ _ => noOracleWorld) wrongOutputFunc noSetup ∅
        wrongOutputEnc (fun _ (_ : Unit) Z => Z.IsPPT wrongOutputEnc) (fun _ _ => 1) ∧
      (leakyCorrectFamily k).SemiHonestWithin (fun _ _ => noOracleWorld) (leakyCorrectFunc k)
        noSetup ∅ (leakyEnc k)
        (fun _ (_ : Unit) Z => Z.IsPPT (leakyEnc k)) (fun _ _ => 0) ∧
      (wrongOutputEnv noSetup).IsPPT wrongOutputEnc ∧
      ¬ wrongOutputFamily.SemiHonestWithin (fun _ _ => noOracleWorld) wrongOutputFunc noSetup ∅
        wrongOutputEnc (fun _ (_ : Unit) Z => Z.IsPPT wrongOutputEnc) (fun _ _ => 1 / 2) := by
  have hOne : ∀ {α : Type} (μ ν : PMF α), CloseTo μ ν 1 := fun μ _ =>
    closeTo_iff_tsum_tsub_le.mpr ((tsum_le_tsum fun _ => tsub_le_self).trans_eq (PMF.tsum_coe _))
  have hPPT : (wrongOutputEnv noSetup).IsPPT wrongOutputEnc := by
    refine ⟨?_, ?_⟩
    · refine (isPPTOn_encSupportedDesc_of_total
        (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
          (encOut := encProd (encDPi wrongOutputEnc.input.enc) encBits)
          (fun _ => false, ([] : List Bool))).isPPTOn).congr fun _ => ?_
      simp only [wrongOutputEnv, wrongOutputEnc, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_map]
      rfl
    · have houtputs : ComputableInPolyTime (fun y : GuessInput wrongOutputFamily ∅ =>
          fun i => wrongOutputEnc.output.rep y.secParam y.desc i (y.outputs i))
          (encGuessInput wrongOutputEnc) (encDPi wrongOutputEnc.output.enc) :=
        (encGuessInput_outputs_polyTime wrongOutputEnc .id').of_enc_eq fun _ => rfl
      have houtput : ComputableInPolyTime (fun y : GuessInput wrongOutputFamily ∅ => y.outputs 0)
          (encGuessInput wrongOutputEnc) encBool :=
        (ComputableInPolyTime.dpi_apply _ 0).comp houtputs
      exact houtput.isPPTOn.congr fun _ => rfl
  refine ⟨ProtocolFamily.realJoint_empty_eq_map_outputs _ _ _,
    ProtocolFamily.idealJoint_empty_eq_map_outputs _ _ _,
    ProtocolFamily.closeTo_emptyGame_of_output_closeTo (fun _ _ => hOne _ _) _,
    ProtocolFamily.semiHonestWithin_empty_of_output_closeTo (fun _ _ => noOracleWorld)
      wrongOutputFunc noSetup wrongOutputEnc
      (fun _ (_ : Unit) Z => Z.IsPPT wrongOutputEnc) (fun _ => 1) (fun _ _ _ => hOne _ _),
    leakyCorrectFamily_empty_semiHonestWithin_zero k noSetup (leakyEnc k)
      (fun _ (_ : Unit) Z => Z.IsPPT (leakyEnc k)),
    hPPT, ?_⟩
  rintro ⟨S', _, hind⟩
  exact Game.IndistinguishableWithin.not_of_lt 0 () (wrongOutputEnv noSetup) hPPT
    (by rw [advantage_wrongOutputFamily_empty_eq_one]; norm_num) hind

/-- `leakyCorrectFamily`: `k = 0` collapses universal `{1}` advantage (`succProbability = 1`,
advantage `0`), while `k = 1` gives universal advantage `1 / 2` refuting `1 / 3` bounds and
`leakyFixedEnv 1` (`IsPPT`) refutes `leakyZeroSim 1` at `1 / 2 < 1`. -/
example (k : ℕ) (S : SimulatorFamily (leakyCorrectFamily 0) {1})
    (S₁ : SimulatorFamily (leakyCorrectFamily 1) {1}) :
    (leakyCorrectFamily 0).realGame (fun _ _ => noOracleWorld) noSetup {1}
        (leakyCorrectEnv 0 noSetup) 0 = PMF.pure true ∧
      Game.succProbability
          ((leakyCorrectFamily 0).idealGame (leakyCorrectFunc 0) noSetup {1} S
            (leakyCorrectEnv 0 noSetup) 0) = 1 ∧
      Game.advantage
          ((leakyCorrectFamily 0).realGame (fun _ _ => noOracleWorld) noSetup {1}
            (leakyCorrectEnv 0 noSetup) 0)
          ((leakyCorrectFamily 0).idealGame (leakyCorrectFunc 0) noSetup {1} S
            (leakyCorrectEnv 0 noSetup) 0) = 0 ∧
      Game.succProbability
          ((leakyCorrectFamily 1).idealGame (leakyCorrectFunc 1) noSetup {1} S₁
            (leakyCorrectEnv 1 noSetup) 0) = 1 / 2 ∧
      Game.advantage
          ((leakyCorrectFamily 1).realGame (fun _ _ => noOracleWorld) noSetup {1}
            (leakyCorrectEnv 1 noSetup) 0)
          ((leakyCorrectFamily 1).idealGame (leakyCorrectFunc 1) noSetup {1} S₁
            (leakyCorrectEnv 1 noSetup) 0) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
          ((leakyCorrectFamily 1).realGame (fun _ _ => noOracleWorld) noSetup {1})
          ((leakyCorrectFamily 1).idealGame (leakyCorrectFunc 1) noSetup {1} S₁)
          (fun _ (_ : Unit) (_ : Environment (leakyCorrectFamily 1) noSetup {1}) => True)
          (fun _ _ => 1 / 3) ∧
      (leakyFixedEnv k noSetup).IsPPT (leakyEnc k) ∧
      ¬ Game.IndistinguishableWithin
          ((leakyCorrectFamily 1).realGame (fun _ _ => noOracleWorld) noSetup {1})
          ((leakyCorrectFamily 1).idealGame (leakyCorrectFunc 1) noSetup {1} (leakyZeroSim 1))
          (fun _ (_ : Unit) Z => Z.IsPPT (leakyEnc 1)) (fun _ _ => 1 / 2) := by
  have hPPT : ∀ j : ℕ, (leakyFixedEnv j noSetup).IsPPT (leakyEnc j) := fun j => by
    refine ⟨?_, ?_⟩
    · refine (isPPTOn_encSupportedDesc_of_total
        (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
          (encOut := encProd (encDPi (leakyEnc j).input.enc) encBits)
          (![⟨1 % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩, 0], ([] : List Bool))).isPPTOn).congr
        fun _ => ?_
      simp only [leakyFixedEnv, leakyEnc, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hviews : ComputableInPolyTime (fun y : GuessInput (leakyCorrectFamily j) {1} =>
          fun i : ({1} : Finset (Fin 2)) =>
            (leakyEnc j).view.rep y.secParam y.desc i (y.views i))
          (encGuessInput (leakyEnc j))
          (encDPi fun i : ({1} : Finset (Fin 2)) => (leakyEnc j).view.enc i) :=
        (encGuessInput_views_polyTime (leakyEnc j) .id').of_enc_eq fun _ => rfl
      let rx : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
      have hrecv : ComputableInPolyTime
          (fun y : GuessInput (leakyCorrectFamily j) {1} =>
            ((leakyEnc j).view.rep y.secParam y.desc rx.val (y.views rx)).2)
          (encGuessInput (leakyEnc j)) (finBits j) :=
        ((ComputableInPolyTime.dpi_apply _ rx).comp hviews).snd'
      exact ((ComputableInPolyTime.of_finite (encIn := finBits j)
        (fun x : Fin (j + 1) => decide (x = ⟨1 % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩))).comp
        hrecv).isPPTOn.congr fun _ => by simp [rx, leakyFixedEnv, leakyEnc]; rfl
  refine ⟨realGame_leakyCorrectEnv_eq_pure_true 0 noSetup 0,
    by simpa using idealGame_leakyCorrectEnv_succProbability 0 noSetup S 0,
    by simpa using advantage_leakyCorrectEnv_eq 0 noSetup S 0,
    by simpa [one_add_one_eq_two] using idealGame_leakyCorrectEnv_succProbability 1 noSetup S₁ 0,
    by simpa [one_add_one_eq_two] using advantage_leakyCorrectEnv_eq 1 noSetup S₁ 0,
    Game.IndistinguishableWithin.not_of_lt 0 () (leakyCorrectEnv 1 noSetup) trivial
      (by rw [advantage_leakyCorrectEnv_eq]; norm_num),
    hPPT k,
    Game.IndistinguishableWithin.not_of_lt 0 () (leakyFixedEnv 1 noSetup) (hPPT 1)
      (by rw [advantage_leakyFixedEnv_zeroSim_eq_one le_rfl]; norm_num)⟩

end EmptyCoalitionTests

end CslibFrontierTests.Crypto.MPCConcrete
