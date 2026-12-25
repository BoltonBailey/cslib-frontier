/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.GMW.Concrete
import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDHBridge
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-GMW

External-module non-vacuity and concrete round-count witnesses for
`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH` on a 2-party AND circuit and a 2-party randomized
AND circuit over any `PrimeOrderGroupFamily` `F`:

* Corrupted receiver `I = {1}` has `9` receiver-corrupted and `0` sender-corrupted OT rounds on the
  2-party AND circuit (`27` and `0` on the randomized circuit), instantiating
  `advantage_gmwDDHOTProb_le` and `advantage_gmwDDHOTProbRandomized_le`.
* Corrupted sender `I = {0}` has `0` receiver-corrupted and `9` sender-corrupted OT rounds on the
  2-party AND circuit, instantiating the unconditional statistical bound
  `advantage_gmwDDHOTProb_of_receiverRounds_empty` (`≤ 9 * (2 / 2 ^ nSec)`) and
  `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`.
* Empty coalition `I = ∅` instantiates `advantage_gmwDDHOTProb_empty` (`= 0`).
* Under `F.DDH setup`, corrupted receiver `I = {1}` instantiates both uniform strict-PPT
  asymptotic corollaries (`DDH.negligible_advantage_gmwDDHOTProb` and
  `DDH.negligible_advantage_gmwDDHOTProbRandomized`) with external `module` distinguishers
  reading jointly both parties' outputs (honest `0` and corrupted `1`) and the corrupted party's
  encoded view (`ddhOTComposedViewWords`, `encDDHOTComposedViews` — received transcript and coins)
  across parameters `(nSec, d)`.
* Concrete `GMW.Concrete` instances covering `OTBridge` (`0`-error + `g = 0` separation), `FixedDDH`
  (`receiverOracleRounds = ∅`), `RabinOT` (concrete statistical bound + `< 1` regime at `k = 36`),
  and `ProbDDH` (finite-control DDH transfers, asymptotic recovery, unconditional non-receiver /
  empty-coalition bounds, and `PrimeFieldGroups.primeFields` constant-group separation).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM
open scoped NNReal

private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

private def twoPartyMaskCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨Boolean.Op.and,
      Fin.cases (Wire.input (⟨0, by decide⟩ : Fin (2 * 1 + 1)))
        (fun _ => Wire.input (⟨2, by decide⟩ : Fin (2 * 1 + 1)))⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete witness for deterministic fair-coin DDH-GMW on `twoPartyAndCircuit` across all three
nontrivial regimes: `I = {1}` (`9` receiver rounds, `0` sender rounds), `I = {0}` (`0` receiver
rounds, `9` sender rounds, unconditional `9 * (2 / 2 ^ nSec)` bound and `Negligible`), and `I = ∅`
(exact `0` advantage). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1) :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card =
        9 ∧
    (senderOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card =
        9 ∧
    (∀ D₁, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {1}) (x nSec) (D₁ nSec) ≤
      (∑ j ∈ receiverOracleRounds {1} (gmwOT12Schedule 2 1 1 twoPartyAndCircuit),
        Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTProtocol (F.generator d) 2 1 1 twoPartyAndCircuit)
              {1} x D₁ j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTProtocol (F.generator d) 2 1 1 twoPartyAndCircuit)
              {1} x D₁ j)) nSec)) +
        (9 : ℝ≥0) * (14 / 2 ^ nSec)) ∧
    (∀ D₀ : ℕ → _,
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {0}) (x nSec) (D₀ nSec) ≤
          (9 : ℝ≥0) * (2 / 2 ^ nSec) ∧
      Negligible fun k =>
        setupSemiHonestAdvantage (setup k)
          (fun d => gmwDDHOTProbProtocol F k d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
          (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
          (fun d => gmwDDHOTProbSim F k d 2 1 1 twoPartyAndCircuit {0}) (x k) (D₀ k)) ∧
    (∀ Dₑ, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) ∅
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit ∅) (x nSec) Dₑ = 0) := by
  have hrecv1 : (receiverOracleRounds ({1} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  have hsend1 : (senderOracleRounds ({1} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 0 := by decide
  have hrecv0 : receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) = ∅ := by decide
  have hsend0 : (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  refine ⟨hrecv1, hsend0, fun D₁ => ?_, fun D₀ => ⟨?_, ?_⟩,
    advantage_gmwDDHOTProb_empty F (setup nSec) nSec 2 1 1 twoPartyAndCircuit (x nSec)⟩
  · simpa only [hrecv1, hsend1, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using
      advantage_gmwDDHOTProb_le F setup nSec 2 1 1 twoPartyAndCircuit {1} x D₁
  · simpa only [hsend0, Nat.cast_ofNat] using
      advantage_gmwDDHOTProb_of_receiverRounds_empty F (setup nSec) nSec 2 1 1 twoPartyAndCircuit
        {0} hrecv0 (x nSec) (D₀ nSec)
  · exact negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty F setup 2 1 1
      twoPartyAndCircuit {0} hrecv0 x D₀

/-- Concrete non-triviality (`< 1`) witness at admitted security parameters `nSec = 5` (`I = {0}`,
pointwise `PMF.pure d`, statistical bound `9 * (2 / 2 ^ 5) = 18 / 32 < 1`) and `nSec = 7`
(`I = {1}`, statistical slack `9 * (14 / 2 ^ 7) = 126 / 128 < 1`). -/
example (F : PrimeOrderGroupFamily) (d : F.Desc) (x : F.Desc → (i : Fin 2) → BitString 1) :
    (∀ D, setupSemiHonestAdvantage (PMF.pure d)
        (fun d' => gmwDDHOTProbProtocol F 5 d' 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
        (fun d' => gmwDDHOTProbSim F 5 d' 2 1 1 twoPartyAndCircuit {0}) x D ≤
      (9 : ℝ≥0) * (2 / 2 ^ 5)) ∧
    (9 : ℝ≥0) * (2 / 2 ^ 5) < 1 ∧
    (9 : ℝ≥0) * (14 / 2 ^ 7) < 1 := by
  have hrecv0 : receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) = ∅ := by decide
  have hsend0 : (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  refine ⟨fun D => ?_, by norm_num, by norm_num⟩
  simpa only [hsend0, Nat.cast_ofNat] using
    advantage_gmwDDHOTProb_of_receiverRounds_empty F (PMF.pure d) 5 2 1 1 twoPartyAndCircuit {0}
      hrecv0 x D

/-- Concrete witness for randomized fair-coin DDH-GMW on `twoPartyMaskCircuit` at proper coalition
`I = {1}` (`27` receiver rounds, `0` sender rounds). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1) :
    let sc₀ := gmwOT12Schedule 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))
    (receiverOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 27 ∧
    (senderOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 0 ∧
    ∀ D, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => noOracleWorld)
        (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {1}
        (fun d => gmwDDHOTProbRandomizedSim F nSec d 2 1 1 1 twoPartyMaskCircuit {1})
        (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds {1} sc₀,
        Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTRandomizedProtocol (F.generator d) 2 1 1 1 twoPartyMaskCircuit)
              {1} x D j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTRandomizedProtocol (F.generator d) 2 1 1 1 twoPartyMaskCircuit)
              {1} x D j)) nSec)) +
        (27 : ℝ≥0) * (14 / 2 ^ nSec) := by
  intro sc₀
  have hI : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hrecv : (receiverOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 27 := by decide
  have hsend : (senderOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 0 := by decide
  refine ⟨hrecv, hsend, fun D => ?_⟩
  simpa only [sc₀, hrecv, hsend, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using
    advantage_gmwDDHOTProbRandomized_le F setup nSec 2 1 1 1 twoPartyMaskCircuit hI x D

/-- Helper certifying a uniform strict-PPT distinguisher on `encDDHOTComposedGuessInput` that XORs
honest party `0`'s output bit, corrupted party `1`'s output bit, and any polynomial-time Boolean
predicate on party `1`'s encoded view `PlainViewWords`, exercising joint `(view_I, out)`
visibility across the external `module` boundary. -/
private theorem isPPTOn_xorOutputViewBit {F : PrimeOrderGroupFamily}
    {sc₀ : Schedule 2 (otSpec Bool)} {Coins₀ : Fin 2 → Type}
    (encCoins₀ : (i : Fin 2) → Coins₀ i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    {bitOfView : PlainViewWords → Bool}
    (hbit : ComputableInPolyTime bitOfView encPlainViewWords encBool) :
    IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ _ => encBitString 1)
        (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) {1})
      encBool fun y =>
        pure (xor (xor (y.outputs 0 0) (y.outputs 1 0))
          (bitOfView (ddhOTComposedViewWords F (fun _ => encBitString 1)
            (encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
            (Schedule.OuterMessageEncodings.compose
              (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier y.desc)) (fun _ => ()) sc₀ encMsg)
            1 (y.views ⟨1, by decide⟩)))) := by
  let encG := encDDHOTComposedGuessInput (F := F) (fun _ _ => encBitString 1)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) {1}
  have hout := (encDDHOTComposedGuessInput_outputs_polyTime (F := F) (fun _ _ => encBitString 1)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg)
    {1} .id').of_enc_eq
    (encD := encDPi fun _ : Fin 2 => encBitString 1)
    (g := fun y => y.outputs) fun _ => rfl
  have hbitAt : ∀ i : Fin 2, ComputableInPolyTime (fun y => y.outputs i 0) encG encBool := fun i =>
    (ComputableInPolyTime.of_finite (encIn := encBitString 1) (encOut := encBool)
      (fun v : BitString 1 => v 0)).comp
      ((ComputableInPolyTime.dpi_apply (fun _ : Fin 2 => encBitString 1) i).comp hout)
  have _ := hbitAt 0
  have _ := hbitAt 1
  have hviews := (encDDHOTComposedGuessInput_views_polyTime (F := F) (fun _ _ => encBitString 1)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ _ => encBitString 1)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg)
    {1} .id').of_enc_eq
    (encD := encPi encPlainViewWords)
    (g := fun y (i : ({1} : Finset (Fin 2))) =>
      ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (sc₀ := sc₀) encCoins₀)
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier y.desc)) (fun _ => ()) sc₀ encMsg)
        i.val (y.views i)) fun _ => rfl
  have _ := (ComputableInPolyTime.pi_apply encPlainViewWords
    (⟨1, by decide⟩ : ({1} : Finset (Fin 2)))).comp hviews
  realize_ppt

/-- External `module` non-vacuity witness for `isPPT_ddhOTProbRoundEnvProg`,
`DDH.negligible_advantage_gmwDDHOTProb`, and `DDH.negligible_advantage_gmwDDHOTProbRandomized` on
`twoPartyAndCircuit` and `twoPartyMaskCircuit` with corrupted receiver `{1}`, reading jointly both
parties' outputs (honest `0` and corrupted `1`) and the corrupted party's encoded view
(`ddhOTComposedViewWords`, `encDDHOTComposedViews`) across parameters `(nSec, d)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup) :
    let x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1 := fun nSec d i _ =>
      Fin.cases (decide (nSec % 2 = 1)) (fun _ => (F.encDesc d).headD false) i
    let D : (nSec : ℕ) → (d : F.Desc) → _ → ProbComp Bool := fun _ d r =>
      let vw := ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit))
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) _
          (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit))
        1 (r.1 ⟨1, by decide⟩)
      pure (xor (xor (r.2 0 0) (r.2 1 0)) ((vw.received.headD []).headD false))
    let DR : (nSec : ℕ) → (d : F.Desc) → _ → ProbComp Bool := fun _ d r =>
      let vw := ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (gmwOT12RandomizedCoinsEnc 2 1 1 1 twoPartyMaskCircuit))
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) _
          (gmwOT12MessageEncodings 2 (1 + 1) 1
            (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))))
        1 (r.1 ⟨1, by decide⟩)
      pure (xor (xor (r.2 0 0) (r.2 1 0)) (vw.coins.headD false))
    (Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit)
        (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {1}) (x nSec) (D nSec)) ∧
    (Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => noOracleWorld)
        (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {1}
        (fun d => gmwDDHOTProbRandomizedSim F nSec d 2 1 1 1 twoPartyMaskCircuit {1})
        (x nSec) (DR nSec)) := by
  let x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1 := fun nSec d i _ =>
    Fin.cases (decide (nSec % 2 = 1)) (fun _ => (F.encDesc d).headD false) i
  have hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin 2 => encBitString 1) := by
    refine ComputableInPolyTime.dpi fun i =>
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBitString 1)
        (fun b (_ : Fin 1) => b)).comp ?_
    fin_cases i
    · change ComputableInPolyTime (fun p : ℕ × F.Desc => decide (p.1 % 2 = 1))
        (encProd encUnary F.encDesc) encBool
      realize_ppt
    · change ComputableInPolyTime (fun p : ℕ × F.Desc => (F.encDesc p.2).headD false)
        (encProd encUnary F.encDesc) encBool
      realize_ppt
  have hD := isPPTOn_xorOutputViewBit (F := F) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
    (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit)
    (bitOfView := fun w => (w.received.headD []).headD false) (by realize_ppt)
  have hDR := isPPTOn_xorOutputViewBit (F := F)
    (gmwOT12RandomizedCoinsEnc 2 1 1 1 twoPartyMaskCircuit)
    (gmwOT12MessageEncodings 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1)))
    (bitOfView := fun w => w.coins.headD false) (by realize_ppt)
  exact ⟨DDH.negligible_advantage_gmwDDHOTProb hDDH 2 1 1 twoPartyAndCircuit {1} hx hD,
    DDH.negligible_advantage_gmwDDHOTProbRandomized hDDH 2 1 1 1 twoPartyMaskCircuit
      (by decide) hx hDR⟩

section

open CslibFrontierTests.Crypto

/-! ### Consolidated `GMW.Concrete` Regimes, Transfers, and Separations -/

/-- Concrete `OTBridge` `0`-error privacy across `gmwOT12`, `gmwOT12Randomized`, `gmwGroupOT`,
and `gmwGroupOTRandomized` on `twoPartyAndCircuit` / `twoPartyMaskCircuit` over `ZMod 5`. -/
example (x : ℕ → (i : Fin 2) → BitString 1) : True := by
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit))
        (fun _ => ({0} : Finset (Fin 2)))
        (fun _ => gmwOT12Sim 2 1 1 twoPartyAndCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun _ => gmwOT12Protocol 2 1 1 twoPartyAndCircuit)
        (fun _ => otWorld Bool) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwOT12_indistinguishableWithin 2 1 1 twoPartyAndCircuit ({0} : Finset (Fin 2)) x
      (fun _ (_ : Unit) _ => True)
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => ({0} : Finset (Fin 2)))
        (fun _ => gmwOT12RandomizedSim 2 1 1 1 twoPartyMaskCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun _ => gmwOT12RandomizedProtocol 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => otWorld Bool) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwOT12Randomized_indistinguishableWithin 2 1 1 1 twoPartyMaskCircuit
      (I := ({0} : Finset (Fin 2))) (by decide) x (fun _ (_ : Unit) _ => True)
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit))
        (fun _ => ({0} : Finset (Fin 2)))
        (fun _ => gmwGroupOTSim (1 : ZMod 5) 2 1 1 twoPartyAndCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun _ => gmwGroupOTProtocol (1 : ZMod 5) 2 1 1 twoPartyAndCircuit)
        (fun _ => otWorld (ZMod 5)) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwGroupOT_indistinguishableWithin (g := (1 : ZMod 5)) (by decide) 2 1 1 twoPartyAndCircuit
      ({0} : Finset (Fin 2)) x (fun _ (_ : Unit) _ => True)
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => ({0} : Finset (Fin 2)))
        (fun _ => gmwGroupOTRandomizedSim (1 : ZMod 5) 2 1 1 1
          twoPartyMaskCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun _ => gmwGroupOTRandomizedProtocol (1 : ZMod 5) 2 1 1 1
          twoPartyMaskCircuit)
        (fun _ => otWorld (ZMod 5)) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwGroupOTRandomized_indistinguishableWithin (g := (1 : ZMod 5)) (by decide) 2 1 1 1
      twoPartyMaskCircuit (I := ({0} : Finset (Fin 2))) (by decide) x (fun _ (_ : Unit) _ => True)
  trivial

/-- Exact `1`-advantage break on `bitOTOfGroupOT (0 : ZMod 5)` showing sharpness of `g ≠ 0`. -/
example (S : CoalitionSimulator (seqBatchOTSchedule 1 (ZMod 5)) (OTIn Bool) (fun _ => Unit)
    (OTOut Bool) ({1} : Finset (Fin 2))) :
    semiHonestAdvantage (bitOTOfGroupOT (0 : ZMod 5)) (otWorld (ZMod 5)) (otWorld Bool ())
      ({1} : Finset (Fin 2)) S bitOTZeroGenInput (bitOTZeroGenDist (ZMod 5) {1}) = 1 :=
  advantage_bitOTOfGroupOT_zero_eq_one ({1} : Finset (Fin 2)) S

/-- Refutation of `Game.IndistinguishableWithin` for `bitOTOfGroupOT (0 : ZMod 5)` below `1`. -/
example
    (S : ℕ → CoalitionSimulator (seqBatchOTSchedule 1 (ZMod 5)) (OTIn Bool) (fun _ => Unit)
      (OTOut Bool) ({1} : Finset (Fin 2))) :
    ¬ Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => otWorld Bool ()) (fun _ => ({1} : Finset (Fin 2))) S
          (fun _ => bitOTZeroGenInput))
        (composeOuterRealGame (fun _ => bitOTOfGroupOT (0 : ZMod 5))
          (fun _ => otWorld (ZMod 5)) (fun _ => ({1} : Finset (Fin 2)))
          (fun _ => bitOTZeroGenInput))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_bitOTOfGroupOT_zero_indistinguishableWithin ({1} : Finset (Fin 2)) S
    (fun _ (_ : Unit) _ => True) 0 () trivial (by norm_num)

/-- Concrete `FixedDDH` `0`-error privacy when `receiverOracleRounds = ∅` (`I = {0}`). -/
example (x : ℕ → (i : Fin 2) → BitString 1) : True := by
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit))
        (fun _ => ({0} : Finset (Fin 2)))
        (fun _ => gmwDDHOTSim (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun _ => gmwDDHOTProtocol (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit)
        (fun _ => noOracleWorld) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwDDHOT_emptyReceiver_indistinguishableWithin (g := (1 : ZMod 5)) (by decide) 5 2 1 1
      twoPartyAndCircuit ({0} : Finset (Fin 2)) (by decide) x (fun _ (_ : Unit) _ => True)
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => ({0} : Finset (Fin 2)))
        (fun _ => gmwDDHOTRandomizedSim (1 : ZMod 5) 5 2 1 1 1
          twoPartyMaskCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun _ => gmwDDHOTRandomizedProtocol (1 : ZMod 5) 5 2 1 1 1
          twoPartyMaskCircuit)
        (fun _ => noOracleWorld) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwDDHOTRandomized_emptyReceiver_indistinguishableWithin (g := (1 : ZMod 5)) (by decide) 5
      2 1 1 1 twoPartyMaskCircuit (I := ({0} : Finset (Fin 2))) (by decide) (by decide) x
      (fun _ (_ : Unit) _ => True)
  trivial

/-- Concrete `RabinOT` statistical privacy bounds on `twoPartyAndCircuit` and
`twoPartyMaskCircuit`. -/
example (x : ℕ → (i : Fin 2) → BitString 1) : True := by
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame
        (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit))
        (fun _ => ({0} : Finset (Fin 2)))
        (fun k => gmwRabinOTSim 2 1 1 k twoPartyAndCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun k => gmwRabinOTProtocol 2 1 1 k twoPartyAndCircuit)
        (fun _ => rabinOTWorld) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True)
      (fun k _ =>
        ((gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))) :=
    gmwRabinOT_indistinguishableWithin 2 1 1 twoPartyAndCircuit ({0} : Finset (Fin 2)) x
      (fun _ (_ : Unit) _ => True)
  have _ : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => ({0} : Finset (Fin 2)))
        (fun k => gmwRabinOTRandomizedSim 2 1 1 1 k twoPartyMaskCircuit ({0} : Finset (Fin 2))) x)
      (composeOuterRealGame (fun k => gmwRabinOTRandomizedProtocol 2 1 1 1 k twoPartyMaskCircuit)
        (fun _ => rabinOTWorld) (fun _ => ({0} : Finset (Fin 2))) x)
      (fun _ (_ : Unit) _ => True)
      (fun k _ =>
        ((gmwOT12Schedule 2 (1 + 1) 1
          (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))).oracleRounds : ℝ≥0) *
          Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))) :=
    gmwRabinOTRandomized_indistinguishableWithin 2 1 1 1 twoPartyMaskCircuit
      (I := ({0} : Finset (Fin 2))) (by decide) x (fun _ (_ : Unit) _ => True)
  trivial

/-- Non-trivial `< 1` regime check for `gmwRabinOT_indistinguishableWithin` on
`twoPartyAndCircuit` at repetition parameter `k = 36` (`9 * (2 * exp (-6)) < 1`). -/
example :
    ((gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-(36 : ℝ) / 6)) < 1 := by
  have hrounds : (gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds = 9 := by decide
  rw [hrounds, ← NNReal.coe_lt_coe]
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hexp6 : (27 : ℝ) ≤ Real.exp 6 := by
    have hpow : (3 : ℝ) ^ 3 ≤ (Real.exp 2) ^ 3 := by gcongr
    have hmul : Real.exp 6 = (Real.exp 2) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    linarith
  have hneg : Real.exp (-(36 : ℝ) / 6) ≤ (1 / 27 : ℝ) := by
    have heq : -(36 : ℝ) / 6 = -6 := by norm_num
    rw [heq, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp6
  have hnn : 0 ≤ 2 * Real.exp (-(36 : ℝ) / 6) := by positivity
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal _ hnn]
  linarith

/-- Concrete finite-control DDH transfers, asymptotic recovery, and unconditional sender/empty
bounds for fair-coin `ProbDDH` GMW. -/
example {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : ControlTime.ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => εDDH n b)
    {x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin 2 => encBitString 1)) : True := by
  obtain ⟨_, _, _, _, _, _, hdet⟩ :=
    gmwDDHOTProb_of_ddhControlWithin 2 1 1 twoPartyAndCircuit ({1} : Finset (Fin 2)) hx
  have _ := hdet hDDH
  obtain ⟨_, _, _, _, _, _, hrand⟩ :=
    gmwDDHOTProbRandomized_of_ddhControlWithin 2 1 1 1 twoPartyMaskCircuit
      (I := ({1} : Finset (Fin 2))) (by decide) hx
  have _ := hrand hDDH
  have _ :=
    @gmwDDHOTProb_negligible_of_controlWithin F setup εDDH hDDH hneg 2 1 1 _ twoPartyAndCircuit
      ({1} : Finset (Fin 2)) x hx
  have _ :=
    @gmwDDHOTProbRandomized_negligible_of_controlWithin F setup εDDH hDDH hneg 2 1 1 1 _
      twoPartyMaskCircuit ({0} : Finset (Fin 2)) (by decide) x hx
  have _ : Game.IndistinguishableWithin
      (gmwSetupIdealGame setup ({0} : Finset (Fin 2))
        (fun n d => gmwDDHOTProbSim F n d 2 1 1 twoPartyAndCircuit ({0} : Finset (Fin 2)))
        (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) x)
      (gmwSetupRealGame setup (fun n d => gmwDDHOTProbProtocol F n d 2 1 1 twoPartyAndCircuit)
        (fun _ => noOracleWorld) ({0} : Finset (Fin 2)) x)
      (fun _ (_ : Unit) _ => True)
      (fun nSec _ =>
        ((senderOracleRounds ({0} : Finset (Fin 2))
          (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card : ℝ≥0) * (2 / 2 ^ nSec)) :=
    gmwDDHOTProb_sender_indistinguishableWithin F setup 2 1 1 twoPartyAndCircuit
      ({0} : Finset (Fin 2)) (by decide) x (fun _ (_ : Unit) _ => True)
  have _ : Game.IndistinguishableWithin
      (gmwSetupIdealGame setup ∅
        (fun n d => gmwDDHOTProbSim F n d 2 1 1 twoPartyAndCircuit ∅)
        (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) x)
      (gmwSetupRealGame setup (fun n d => gmwDDHOTProbProtocol F n d 2 1 1 twoPartyAndCircuit)
        (fun _ => noOracleWorld) ∅ x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    gmwDDHOTProb_empty_indistinguishableWithin F setup 2 1 1 twoPartyAndCircuit x
      (fun _ (_ : Unit) _ => True)
  trivial

/-- Concrete `WithinGMWControl` inhabitant reading both parties' outputs and corrupted party `1`'s
encoded view coins across `(nSec, d)`. -/
example (F : PrimeOrderGroupFamily) :
    let D : (nSec : ℕ) → (d : F.Desc) → _ → ProbComp Bool := fun _ d r =>
      let vw := ddhOTComposedViewWords F (fun _ => encBitString 1)
        (encUnitComposedCoins (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit))
        (Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) _
          (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit))
        1 (r.1 ⟨1, by decide⟩)
      pure (xor (xor (r.2 0 0) (r.2 1 0)) (vw.coins.headD false))
    ∃ B, PolynomiallyBounded B.profile ∧
      ∀ nSec,
        WithinGMWControl F (sc₀ := gmwOT12Schedule 2 1 1 twoPartyAndCircuit)
          (fun _ => encBitString 1) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
          (fun _ => encBitString 1) (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit)
          ({1} : Finset (Fin 2)) nSec B D := by
  intro D
  have hD : IsPPTOn (encBitOTDDHOTGuessInput F (fun _ => encBitString 1)
      (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit) (fun _ => encBitString 1)
      (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit) {1}) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs) :=
    isPPTOn_xorOutputViewBit (F := F) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
      (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit) (bitOfView := fun w => w.coins.headD false)
      (by realize_ppt)
  exact ControlTime.exists_withinControlProfile_of_isPPTOn hD

-- Positive hoisted-quantifier threshold-`ε` witness for `gmwDDHOTProb_of_ddhControlWithin` on
-- `twoPartyAndCircuit` (`I = {1}`, `9` receiver-corrupted OT rounds, `0` sender-corrupted OT
-- rounds): one `(setup, εDDH)`-independent overhead tuple `(kGlue, sGlue, c, dGlue)` extracted
-- ahead of `(setup, nSec, B, δ)` yields a polynomially bounded wrapper profile `W` for every
-- polynomially bounded `B`, and gating `εT` on `(k = nSec, b.tapes, b.states, b.profile)`
-- (returning `1` outside `W`) derives `≤ 9 * δ + 126 / 2 ^ nSec < 1` whenever `8 ≤ nSec` and
-- `δ ≤ 1 / 18`.
open scoped Classical in
example (F : PrimeOrderGroupFamily)
    {x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin 2 => encBitString 1)) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (setup : ℕ → PMF F.Desc) (nSec : ℕ) (B : ControlTime.ControlProfile) (δ : ℝ≥0),
        8 ≤ nSec →
        PolynomiallyBounded B.profile →
        δ ≤ 1 / 18 →
        let W := ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B
        let εT : ℕ → ControlTime.ControlProfile → ℝ≥0 :=
          fun k b =>
            if k = nSec ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧
                ∀ m, b.profile m ≤ W.profile m then δ else 1
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          F.WithinDDHControl εT →
        let G₁ := gmwSetupIdealGame setup ({1} : Finset (Fin 2))
          (fun n d => gmwDDHOTProbSim F n d 2 1 1 twoPartyAndCircuit ({1} : Finset (Fin 2)))
          (fun _ => Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) x
        let G₂ := gmwSetupRealGame setup
          (fun n d => gmwDDHOTProbProtocol F n d 2 1 1 twoPartyAndCircuit)
          (fun _ => noOracleWorld) ({1} : Finset (Fin 2)) x
        PolynomiallyBounded W.profile ∧
          ∀ D,
            WithinGMWControl F (sc₀ := gmwOT12Schedule 2 1 1 twoPartyAndCircuit)
              (fun _ => encBitString 1) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
              (fun _ => encBitString 1) (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit)
              ({1} : Finset (Fin 2)) nSec B D →
            Game.advantage (G₁ D nSec) (G₂ D nSec) ≤ 9 * δ + 126 / 2 ^ nSec ∧
              Game.advantage (G₁ D nSec) (G₂ D nSec) < 1 := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hconc⟩ :=
    gmwDDHOTProb_of_ddhControlWithin 2 1 1 twoPartyAndCircuit ({1} : Finset (Fin 2)) hx
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, ?_⟩
  intro setup nSec B δ hn hBp hδ W εT hDDH G₁ G₂
  refine ⟨ControlTime.polynomiallyBounded_samplePrepareSteps hBp, fun D hw => ?_⟩
  have hle := hconc hDDH nSec B D hw
  have hrecv :
      (receiverOracleRounds ({1} : Finset (Fin 2))
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  have hsend :
      (senderOracleRounds ({1} : Finset (Fin 2))
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 0 := by decide
  have hε : εT nSec W = δ :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  change Game.advantage _ _ ≤ _ * εT nSec W + _ / 2 ^ nSec at hle
  rw [hrecv, hsend, hε] at hle
  norm_num at hle
  have hpow : (126 : ℝ≥0) / 2 ^ nSec ≤ (126 : ℝ≥0) / 2 ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have hmul : (9 : ℝ≥0) * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq (by norm_num)
  refine ⟨hle, hle.trans_lt ?_⟩
  exact (add_lt_add_of_le_of_lt hmul
    (hpow.trans_lt (by norm_num : (126 : ℝ≥0) / 2 ^ 8 < 1 / 2))).trans_eq (by norm_num)

/-- Negative post-`εDDH` boundary check: if `sGlue` were chosen after a state-threshold DDH bound
`εT _ b := if b.states < T then δ else 1`, picking `sGlue = T` forces `εT nSec W = 1` and makes the
9-round GMW error bound at least `9 > 1`. -/
example (T nSec : ℕ) (B : ControlTime.ControlProfile) (δ : ℝ≥0) :
    let εT : ℕ → ControlTime.ControlProfile → ℝ≥0 := fun _ b => if b.states < T then δ else 1
    let W := ControlTime.samplePrepareControlProfile 0 T 1 1 B
    (1 : ℝ≥0) <
      ((receiverOracleRounds ({1} : Finset (Fin 2))
          (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card : ℝ≥0) * εT nSec W +
        (((senderOracleRounds ({1} : Finset (Fin 2))
              (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card * 2 +
            (receiverOracleRounds ({1} : Finset (Fin 2))
              (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card * 14 : ℕ) : ℝ≥0) /
          2 ^ nSec := by
  intro εT W
  have hrecv :
      (receiverOracleRounds ({1} : Finset (Fin 2))
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  have hε : εT nSec W = 1 :=
    ite_eq_right_iff.mpr fun h => by
      dsimp only [W, ControlTime.samplePrepareControlProfile] at h
      omega
  rw [hrecv, hε]
  calc (1 : ℝ≥0) < 9 * 1 := by norm_num
    _ ≤ ((9 : ℕ) : ℝ≥0) * 1 + _ := le_self_add

/-- Constant-group `WithinDDHControl` separation instantiated on `PrimeFieldGroups.primeFields`
at `q = 5` and error floor `1 / 10 < 1 / 5`. -/
example :
    ¬ Game.IndistinguishableWithin
        (PrimeFieldGroups.primeFields.ddhRealGame fun _ => PMF.pure ⟨5, by decide⟩)
        (PrimeFieldGroups.primeFields.ddhRandomGame fun _ => PMF.pure ⟨5, by decide⟩)
        PrimeFieldGroups.primeFields.WithinDDHControl (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_ddhControlWithin_pure PrimeFieldGroups.primeFields ⟨5, by decide⟩ fun _ _ => ⟨0, by
    change (1 / 10 : ℝ≥0) < (5 : ℝ≥0)⁻¹
    norm_num⟩

/-- External-module uniform strict-PPT certificates for `ddhOTReduction`,
`roundEnvToFixedDDHDistinguisher`, `fixedDDHOTRoundEnvProg`, and
`fixedDDHOTHybridDistinguisher` (behind a dyadic draw) on `twoPartyAndCircuit`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily setup {1})
    (hZ : Z.IsPPT F.ddhOTEncoding) (E : F.DDHOTReceiverRoundEnv) (hE : E.IsPPT) : True := by
  have _ := F.isPPT_ddhOTReduction hZ
  have _ := isPPT_roundEnvToFixedDDHDistinguisher F hE
  let x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1 := fun _ _ _ _ => false
  have hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin 2 => encBitString 1) :=
    .const fun _ _ => false
  let D : DDHOTComposedDist F
      (fun d => seqOT1Schedule (F.Carrier d) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit))
      (fun _ _ => BitString 1)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit)
        (GMWOT12CoinsWith 2 1 1 twoPartyAndCircuit (GMWOT14Coins 2 1 1 twoPartyAndCircuit))
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit))
      (fun _ _ => BitString 1) {1} := fun _ d r =>
    let vw := ddhOTComposedViewWords F (fun _ => encBitString 1)
      (encUnitComposedCoins (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit))
      (Schedule.OuterMessageEncodings.compose
        (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) _
        (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit))
      1 (r.1 ⟨1, by decide⟩)
    pure (xor (xor (r.2 0 0) (r.2 1 0)) (vw.coins.headD false))
  have hD : IsPPTOn (encBitOTDDHOTGuessInput F (fun _ => encBitString 1)
      (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit) (fun _ => encBitString 1)
      (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit) {1}) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs) :=
    isPPTOn_xorOutputViewBit (F := F) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
      (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit) (bitOfView := fun w => w.coins.headD false)
      (by realize_ppt)
  have _ := isPPT_fixedDDHOTRoundEnvProg F (gmwOT12Protocol 2 1 1 twoPartyAndCircuit)
    (fun _ => encBitString 1) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
    (fun _ => encBitString 1) (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit)
    (isPPTOn_gmwOT12SampleCoins 2 1 1 twoPartyAndCircuit)
    (otBoolStepsPolyTime_gmwOT12 2 1 1 twoPartyAndCircuit) {1} hx hD 0
  have _ := isPPT_fixedDDHOTHybridDistinguisher_dyadic F (gmwOT12Protocol 2 1 1 twoPartyAndCircuit)
    (fun _ => encBitString 1) (gmwOT12CoinsEnc 2 1 1 twoPartyAndCircuit)
    (fun _ => encBitString 1) (gmwOT12MessageEncodings 2 1 1 twoPartyAndCircuit)
    (isPPTOn_gmwOT12SampleCoins 2 1 1 twoPartyAndCircuit)
    (otBoolStepsPolyTime_gmwOT12 2 1 1 twoPartyAndCircuit) {1} hx hD
  trivial

end
