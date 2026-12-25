/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.OT1N.Concrete
import CslibFrontier.Crypto.Protocols.MPC.OTCombiner
import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication
import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for OT-based MPC building blocks

Concrete evaluations and negative boundary witnesses for:
1. 1-out-of-`N` OT (`OT1N`) compatibility with `ot14Spec`/`ot14World` and branch-split checks.
2. `(2, 3)`-robust OT combiners (`AtMostOneFaulty` boundaries and leaky combiner failure).
3. Random-OT precomputation (`randomOTWorld` coupling and wrong-pad recovery failures).
4. OT-based multiplication (`otBitWidth`, truncated-width failure, Gilboa identity over primes and
   composite `ZMod 8`).
5. Fixed-group DDH-GMW concrete `receiverOracleRounds` counts (`9`, `27`, and empty coalition).
6. Concrete perturbation, Rabin-OT-hybrid, setup-averaged DDH-OT compilation, and sharpness or
   necessity separations for `bcrOT1NProtocol`.
7. Concrete security, biased-world sharpness, composition, `BitString` PPT family, and
   protocol/world separations for `otPrecompProtocol`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCOT1N

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### 1. 1-out-of-`N` OT (`OT1N`) compatibility and branch splits -/

example : ot1NSpec 4 Bool = ot14Spec ∧ @ot1NAnswer 4 Bool = ot14Answer ∧
    ot1NWorld 4 Bool = ot14World ∧ ot1NFunctionality 4 Bool = ot14World () :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    let m : Fin 3 → ZMod 5 := ![2, 4, 1]
    let r : Fin 1 → ZMod 5 := ![3]
    bcrSenderQuery 0 m r = (2, 3) ∧ bcrSenderQuery 1 m r = (2, 4) ∧
      bcrReceiverOutput 0 (bcrReceiverRealAns m 0 r) = 2 ∧
      bcrReceiverOutput 1 (bcrReceiverRealAns m 1 r) = 4 ∧
      bcrReceiverOutput 2 (bcrReceiverRealAns m 2 r) = 1 ∧
      bcrReceiverOutput 0 (bcrReceiverRealAns (![true, false] : Fin 2 → Bool) 0 Fin.elim0) = true ∧
      bcrReceiverOutput 1 (bcrReceiverRealAns (![true, false] : Fin 2 → Bool) 1 Fin.elim0) =
        false := by decide

/-! ### 2. OT Combiners: `AtMostOneFaulty` and leakage boundaries -/

example (idx : Fin 3) :
    let mode : Fin 3 → OTLeakage := fun j => if j = idx then .bothLeaky else .ideal
    AtMostOneFaulty mode ∧
      (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 2 (ZMod 7))
        (otBehaviorWorld 2 (ZMod 7) mode) (batchOTFunctionality 2 (ZMod 7)) S) := by
  intro mode
  have hfault : AtMostOneFaulty mode := fun i j hij => by
    fin_cases idx <;> fin_cases i <;> fin_cases j <;> simp [mode] at hij ⊢
  exact ⟨hfault, perfectSemiHonestPrivate_robust23OTBatchProtocol 2 (ZMod 7) mode hfault⟩

example :
    (¬ AtMostOneFaulty (Fin.cases .receiverLeaky (Fin.cases .bothLeaky (fun _ => .ideal)))) ∧
    (¬ AtMostOneFaulty (fun _ : Fin 3 => .senderLeaky)) ∧
    scLeakage .ideal .receiverLeaky = .receiverLeaky ∧
    rcLeakage .ideal .senderLeaky = .ideal ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .bothLeaky else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) := by
  refine ⟨fun h => ?_, fun h => ?_, by decide, by decide,
    senderBatchOTCombiner_leaks_to_corrupt_receiver (fun _ => .senderLeaky) rfl rfl,
    senderBatchOTCombiner_leaks_to_corrupt_receiver
      (fun b => if b then .bothLeaky else .senderLeaky) rfl rfl⟩
  · have h01 := h 0 1 (by decide)
    change OTLeakage.receiverLeaky = .ideal ∨ OTLeakage.bothLeaky = .ideal at h01
    revert h01; decide
  · have h01 := h 0 1 (by decide); simp at h01

/-! ### 3. Random-OT precomputation coupling and wrong-pad boundaries -/

private def sampleM7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 5 else 2
  | ⟨1, _⟩, bit => if bit then 6 else 1

private def sampleR7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 4 else 3
  | ⟨1, _⟩, bit => if bit then 2 else 5

private def sampleC7 : Fin 2 → Bool := fun j => decide (j = 0)
private def sampleB7 : Fin 2 → Bool := fun _ => true

example :
    let w := ProbComp.eval (randomOTWorld 2 (ZMod 7) () (fun _ => ()))
    randomOTAnswer sampleR7 sampleB7 ∈ w.support ∧
      ∀ ans ∈ w.support, ans 0 = sampleR7 → (ans 1).fst = sampleB7 →
        ((ans 1).snd ≠ fun j => ans 0 j (!(ans 1).fst j)) ∧
          let u := otPrecompMaskPayload sampleM7 (ans 0)
            (otPrecompMaskChoice sampleC7 (ans 1).fst)
          otPrecompRecover u sampleC7 (ans 1).snd 0 = (5 : ZMod 7) ∧
            otPrecompRecover u sampleC7 (ans 1).snd 1 = (1 : ZMod 7) := by
  intro w; dsimp only [w]; rw [eval_randomOTWorld, randomOTDist]
  refine ⟨(PMF.mem_support_map_iff _ _ _).mpr
    ⟨(sampleR7, sampleB7), PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
  intro ans hans h0 h1
  obtain ⟨⟨r, b⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hans
  have hr : r = sampleR7 := by simpa [randomOTAnswer] using h0
  have hb : b = sampleB7 := by simpa [randomOTAnswer] using h1
  subst hr hb
  refine ⟨fun heq => ?_, by decide, by decide⟩
  have h0' : (randomOTAnswer sampleR7 sampleB7 1).snd 0 =
      sampleR7 0 (!(randomOTAnswer sampleR7 sampleB7 1).fst 0) := congrFun heq 0
  revert h0'; decide

example :
    let u := otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7)
    otPrecompRecover u sampleC7 (fun _ => 0) 0 = (2 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun _ => 0) 0 ≠ sampleM7 0 (sampleC7 0) ∧
      otPrecompRecover u sampleC7 (fun j => sampleR7 j (!sampleB7 j)) 0 = (6 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun j => sampleR7 j (!sampleB7 j)) 0 ≠
        sampleM7 0 (sampleC7 0) := by decide

/-! ### 4. OT multiplication bit-width boundaries and Gilboa identity -/

example : otBitWidth 7 = 3 ∧ otBitWidth 17 = 5 ∧ otBitWidth 8 = 3 ∧
    (∀ bits : BitString 2, ((BitString.equivFin 2 bits : ℕ) : ZMod 7) ≠ (5 : ZMod 7)) ∧
    (let m7 : Fin 3 → ZMod 7 := ![2, 6, 1]
     let t := fun i => otMul2SenderPairs (4 : ZMod 7) m7 i (zmodToBits (5 : ZMod 7) i)
     (∑ i : Fin 3, m7 i) + (∑ i : Fin 3, t i) = (6 : ZMod 7)) ∧
    (let m8 : Fin 3 → ZMod 8 := ![1, 5, 3]
     let t := fun i => otMul2SenderPairs (4 : ZMod 8) m8 i (zmodToBits (6 : ZMod 8) i)
     (∑ i : Fin 3, m8 i) + (∑ i : Fin 3, t i) = (0 : ZMod 8)) := by decide

-- External `module` transparency check: Section-2 functionalities/protocols/simulators and
-- `shareMulFromOTSim`/`tripleFromOTMulSim` unfold cleanly without `import all`.
example (x : Fin 2 → ZMod 7) :
    otMul2Functionality 7 x = ProbComp.sampleAdditiveShares 2 (x 0 * x 1) ∧
    (∀ res ∈ ((otMul2Protocol 7).evalWith (batchOTWorld (otBitWidth 7) (ZMod 7)) x).support,
      res.2 0 + res.2 1 = x 0 * x 1) ∧
    (shareMulFromOTSim 7 ∅ (fun i => (Finset.notMem_empty _ i.property).elim)
        (fun i => (Finset.notMem_empty _ i.property).elim) =
      pure (fun i : (∅ : Finset (Fin 2)) => (Finset.notMem_empty _ i.property).elim)) ∧
    (ProbComp.eval
        (tripleFromOTMulSim 7 ∅ (fun i => (Finset.notMem_empty _ i.property).elim)
          (fun i => (Finset.notMem_empty _ i.property).elim)) =
      PMF.pure (fun i : (∅ : Finset (Fin 2)) => (Finset.notMem_empty _ i.property).elim)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro res hres
    have hpriv := congrArg (PMF.map Prod.snd)
      (perfectSemiHonestPrivate_otMul2 7 (by decide) ∅ x)
    have hmem : res.2 ∈ (((otMul2Protocol 7).realJoint
        (batchOTWorld (otBitWidth 7) (ZMod 7)) ∅ x).map Prod.snd).support := by
      rw [Protocol.realJoint, PMF.map_comp, PMF.mem_support_map_iff]
      exact ⟨res, hres, rfl⟩
    rw [← hpriv] at hmem
    simp only [idealJoint, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_const, PMF.bind_pure, otMul2Functionality,
      ProbComp.mem_support_sampleAdditiveShares_iff, Fin.sum_univ_two] at hmem
    exact hmem
  · simp only [shareMulFromOTSim, Finset.notMem_empty, ↓reduceDIte]
    congr
    funext i
    exact (Finset.notMem_empty _ i.property).elim
  · simp only [tripleFromOTMulSim, shareMulFromOTSim, Finset.notMem_empty, ↓reduceDIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    congr
    funext i
    exact (Finset.notMem_empty _ i.property).elim

/-! ### 5. Fixed-group DDH-GMW concrete `receiverOracleRounds` counts -/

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

example :
    (receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit)).card = 9 ∧
    (receiverOracleRounds ∅ (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit)) = ∅ ∧
    (receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 (1 + 1) 1
      (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1)))).card = 27 := by decide

/-! ### 6. Concrete perturbation, Rabin-OT, DDH-OT compilation, and separations -/

open scoped NNReal ENNReal

example :
    let W : ℕ → MultiOracleWorld (otSpec Bool) := fun _ => otBiasedWorld (1 / 16)
    let x : ℕ → (i : Fin 2) → (ot1NSpec 4 Bool).Query () i := fun _ => bcrZeroGenInput 2
    let D : ℕ → ((i : ({1} : Finset (Fin 2))) → PartyView ((ot1NSpec 4 Bool).Query ())
        (BCRCoins 2 Bool) (seqBatchOTSchedule 3 Bool) i) ×
        ((i : Fin 2) → (ot1NSpec 4 Bool).Answer () i) → ProbComp Bool :=
      fun _ => bcrOutBitDist 2 {1}
    Game.advantage
        (composeOuterIdealGame (fun _ => ot1NFunctionality 4 Bool) (fun _ => {1})
          (fun _ => bcrOT1NSim 2 Bool {1}) x D 0)
        (composeOuterRealGame (fun _ => bcrOT1NProtocol 2 Bool) W (fun _ => {1}) x D 0)
        ≤ 3 * Real.toNNReal ((1 / 16 : ℚ) : ℝ) ∧
      ((3 * Real.toNNReal ((1 / 16 : ℚ) : ℝ) : ℝ≥0) : ℝ) < 1 := by
  intro W x D
  refine ⟨?_, ?_⟩
  · have h := bcrOT1N_worldPerturbation_indistinguishableWithin (fun _ => 2) (fun _ => Bool) W
      (fun _ => Real.toNNReal ((1 / 16 : ℚ) : ℝ))
      (fun _ => closeTo_otWorld_otBiasedWorld)
      {1} x (fun _ (_ : Unit) _ => True)
    exact h 0 () D trivial
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ (by norm_num)]
    norm_num

example :
    (∀ op q, CloseTo (ProbComp.eval (otWorld Bool op q))
      (ProbComp.eval (otBiasedWorld (-1) op q)) 0) ∧
      (∀ op q, CloseTo (ProbComp.eval (otWorld Bool op q))
        (ProbComp.eval (otBiasedWorld 2 op q)) 2) ∧
      semiHonestAdvantage (bcrOT1NProtocol 0 Bool) (otBiasedWorld (-1))
        (ot1NFunctionality 2 Bool) {1} (bcrOT1NSim 0 Bool {1}) (bcrZeroGenInput 0)
        (bcrOutBitDist 0 {1}) = 0 ∧
      (∀ S, semiHonestAdvantage (bcrOT1NProtocol 0 Bool) (otBiasedWorld (1 / 16))
        (ot1NFunctionality 2 Bool) {1} S (bcrZeroGenInput 0)
        (bcrOutBitDist 0 {1}) = (1 / 16 : ℝ≥0)) ∧
      ((1 / 16 : ℝ≥0) = ((0 + 1 : ℕ) : ℝ≥0) * Real.toNNReal ((1 / 16 : ℚ) : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro op q
    have h0 : Real.toNNReal ((-1 : ℚ) : ℝ) = 0 := Real.toNNReal_of_nonpos (by norm_num)
    have h := closeTo_otWorld_otBiasedWorld (δ := -1) op q
    rw [h0] at h
    simpa using h
  · intro op q
    have h2 : Real.toNNReal ((2 : ℚ) : ℝ) = 2 := by ext; simp
    have h := closeTo_otWorld_otBiasedWorld (δ := 2) op q
    rw [h2] at h
    simpa using h
  · have h0 : Real.toNNReal ((-1 : ℚ) : ℝ) = 0 := Real.toNNReal_of_nonpos (by norm_num)
    rw [advantage_bcrOT1N_otBiasedWorld_eq 0 {1} (bcrOT1NSim 0 Bool {1}) (by norm_num), h0]
  · intro S
    have h16 : Real.toNNReal ((1 / 16 : ℚ) : ℝ) = 1 / 16 := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]
      norm_num
    rw [advantage_bcrOT1N_otBiasedWorld_eq 0 {1} S (by norm_num), h16]
  · have h16 : Real.toNNReal ((1 / 16 : ℚ) : ℝ) = 1 / 16 := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]
      norm_num
    rw [h16]
    norm_num

example :
    (Schedule.compose (fun _ => crepeauOTSchedule 18)
        (seqBatchOTSchedule (2 + 1) Bool)).oracleRounds = 162 ∧
      let x : ℕ → (i : Fin 2) → (ot1NSpec 4 Bool).Query () i := fun _ => bcrZeroGenInput 2
      let D : (n : ℕ) → ((i : ({1} : Finset (Fin 2))) → PartyView ((ot1NSpec 4 Bool).Query ())
          (Schedule.ComposedCoins (fun _ => CrepeauCoins 18) (BCRCoins 2 Bool)
            (seqBatchOTSchedule 3 Bool))
          (Schedule.compose (fun _ => crepeauOTSchedule 18)
            (seqBatchOTSchedule 3 Bool)) i) ×
          ((i : Fin 2) → (ot1NSpec 4 Bool).Answer () i) → ProbComp Bool :=
        fun _ r => pure (r.2 1)
      Game.advantage
          (composeOuterIdealGame (fun _ => ot1NFunctionality 4 Bool) (fun _ => {1})
            (fun _ => bcrOT1NRabinOTSim 2 18 {1}) x D 0)
          (composeOuterRealGame (fun _ => bcrOT1NRabinOTProtocol 2 18)
            (fun _ => rabinOTWorld) (fun _ => {1}) x D 0) ≤
        3 * Real.toNNReal (2 * Real.exp (-(18 : ℝ) / 6)) ∧
      ((3 * Real.toNNReal (2 * Real.exp (-(18 : ℝ) / 6)) : ℝ≥0) : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [oracleRounds_bcrOT1NRabinOTSchedule]
  · simpa using bcrOT1NRabinOT_indistinguishableWithin (fun _ => 2) (fun _ => 18) {1}
      (fun _ => bcrZeroGenInput 2) (fun _ (_ : Unit) _ => True) 0 ()
      (fun _ r => pure (r.2 1)) trivial
  · have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      linarith
    have hpos : 0 < Real.exp 3 := Real.exp_pos 3
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity)]
    have hneg : -(18 : ℝ) / 6 = -3 := by norm_num
    rw [hneg, Real.exp_neg]
    have hlt : 6 * (Real.exp 3)⁻¹ < 6 * (8 : ℝ)⁻¹ := by
      gcongr
    linarith

example :
    let εDDH : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 := fun n _ => 2 / 2 ^ n
    let B : Probability.ControlTime.ControlProfile := ⟨1, 1, fun n => n⟩
    ((bcrOT1NDDHConcreteBound {1} 2 εDDH 8 B : ℝ≥0) : ℝ) < 1 / 4 ∧
      ((bcrOT1NDDHConcreteBound {0} 2 εDDH 4 B : ℝ≥0) : ℝ) < 1 / 2 ∧
      bcrOT1NDDHConcreteBound ∅ 2 εDDH 0 B = 0 ∧
      bcrOT1NDDHConcreteBound Finset.univ 2 εDDH 0 B = 0 := by
  intro εDDH B
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [bcrOT1NDDHConcreteBound]
  · norm_num [bcrOT1NDDHConcreteBound]
  · have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    simp [bcrOT1NDDHConcreteBound, hne1, hne0]
  · have hne1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
    have hne0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
    simp [bcrOT1NDDHConcreteBound, hne1, hne0]

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {εDDH : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup' : ℕ → PMF F.Desc} {εDDH' : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup') (F.ddhRandomGame setup')
          F.WithinDDHControl εDDH' →
        Game.IndistinguishableWithin
          (gmwSetupIdealGame setup' {1} (fun nSec d => bcrOT1NDDHProbSim F nSec d 2 {1})
            (fun _ => ot1NFunctionality 4 Bool) (fun _ _ => bcrZeroGenInput 2))
          (gmwSetupRealGame setup' (fun nSec d => bcrOT1NDDHProbProtocol F nSec d 2)
            (fun _ => noOracleWorld) {1} (fun _ _ => bcrZeroGenInput 2))
          (WithinOT1NDDHControl F 2 {1})
          (fun nSec B => bcrOT1NDDHConcreteBound {1} 2 εDDH' nSec
            (Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B))) ∧
    (∃ b : Probability.ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ nSec, WithinOT1NDDHControl F 2 {1} nSec b (fun _ _ r => pure (r.2 1))) ∧
    Negligible (fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d 2)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality 4 Bool) {1}
        (fun d => bcrOT1NDDHProbSim F nSec d 2 {1}) (fun _ => bcrZeroGenInput 2)
        (fun _ r => pure (r.2 1))) ∧
    (F.DDH setup → Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d 2)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality 4 Bool) {1}
        (fun d => bcrOT1NDDHProbSim F nSec d 2 {1}) (fun _ => bcrZeroGenInput 2)
        (fun _ r => pure (r.2 1))) := by
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × F.Desc => bcrZeroGenInput 2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary F.encDesc)
      (Turing.MultiTapeTM.encDPi (bcrOT1NInEnc 2)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const _
  have hout := (encDDHOTComposedGuessInput_outputs_polyTime (F := F) (fun _ => bcrOT1NInEnc 2)
    (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule 3 Bool) (bcrOT1NCoinsEnc 2))
    (fun _ => bcrOT1NOutEnc 2)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
      (seqBatchOTSchedule 3 Bool) (bcrOT1NOuterMsgEnc 2))
    {1} .id').of_enc_eq (encD := Turing.MultiTapeTM.encDPi (bcrOT1NOutEnc 2))
    (g := fun y => y.outputs) fun _ => rfl
  have hout1 : Turing.MultiTapeTM.ComputableInPolyTime (fun y => y.outputs 1)
      (encDDHOTComposedGuessInput (F := F) (fun _ => bcrOT1NInEnc 2)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule 3 Bool) (bcrOT1NCoinsEnc 2))
        (fun _ => bcrOT1NOutEnc 2)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule 3 Bool) (bcrOT1NOuterMsgEnc 2))
        {1})
      Turing.MultiTapeTM.encBool :=
    (Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply (bcrOT1NOutEnc 2) 1).comp hout
  have hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => bcrOT1NInEnc 2)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule 3 Bool) (bcrOT1NCoinsEnc 2))
        (fun _ => bcrOT1NOutEnc 2)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule 3 Bool) (bcrOT1NOuterMsgEnc 2))
        {1})
      Turing.MultiTapeTM.encBool (fun y => pure (y.outputs 1)) := by
    realize_ppt
  refine ⟨bcrOT1NDDHProb_of_ddhControlWithin 2 {1} hx,
    Probability.ControlTime.exists_withinControlProfile_of_isPPTOn hD,
    bcrOT1NDDHProb_negligible_of_ddhControlWithin hDDH hneg 2 {1} hx hD,
    fun h => bcrOT1NDDHProb_negligible_of_ddh h 2 {1} hx hD⟩

open scoped Classical in
example (F : PrimeOrderGroupFamily) (k : ℕ) (hk : k ≤ 2) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (setup : ℕ → PMF F.Desc) (nSec : ℕ) (B : Probability.ControlTime.ControlProfile)
          (δ : ℝ≥0),
        7 ≤ nSec →
        PolynomiallyBounded B.profile →
        δ ≤ 1 / 6 →
        let W := Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B
        let εT : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
          fun n b =>
            if n = nSec ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧
                ∀ m, b.profile m ≤ W.profile m then δ else 1
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          F.WithinDDHControl εT →
        let G₁ := gmwSetupIdealGame setup {1} (fun n d => bcrOT1NDDHProbSim F n d k {1})
          (fun _ => ot1NFunctionality (k + 2) Bool) (fun _ _ => bcrZeroGenInput k)
        let G₂ := gmwSetupRealGame setup (fun n d => bcrOT1NDDHProbProtocol F n d k)
          (fun _ => noOracleWorld) {1} (fun _ _ => bcrZeroGenInput k)
        PolynomiallyBounded W.profile ∧
          ∀ D, WithinOT1NDDHControl F k {1} nSec B D →
            Game.advantage (G₁ D nSec) (G₂ D nSec) < 1 := by
  have hx : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ × F.Desc => bcrZeroGenInput k)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary F.encDesc)
      (Turing.MultiTapeTM.encDPi (bcrOT1NInEnc k)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const _
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hconc⟩ :=
    bcrOT1NDDHProb_of_ddhControlWithin (F := F) k {1} (x := fun _ _ => bcrZeroGenInput k) hx
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, ?_⟩
  intro setup nSec B δ hn hBp hδ W εT hDDH G₁ G₂
  refine ⟨Probability.ControlTime.polynomiallyBounded_samplePrepareSteps hBp, fun D hw => ?_⟩
  have hle := hconc hDDH nSec B D hw
  have hε : εT nSec W = δ :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  change Game.advantage _ _ ≤ bcrOT1NDDHConcreteBound {1} k εT nSec W at hle
  simp only [bcrOT1NDDHConcreteBound, ↓reduceIte, hε] at hle
  have hk3 : ((k + 1 : ℕ) : ℝ≥0) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hk
  have hpow : (14 : ℝ≥0) / 2 ^ nSec ≤ (14 : ℝ≥0) / 2 ^ 7 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have h1 : ((k + 1 : ℕ) : ℝ≥0) * δ ≤ 1 / 2 :=
    (mul_le_mul hk3 hδ (by positivity) (by positivity)).trans_eq (by norm_num)
  have h2 : ((k + 1 : ℕ) : ℝ≥0) * (14 / 2 ^ nSec) < 1 / 2 :=
    (mul_le_mul hk3 hpow (by positivity) (by positivity)).trans_lt (by norm_num)
  exact hle.trans_lt ((add_lt_add_of_le_of_lt h1 h2).trans_eq (by norm_num))

example :
    ¬ ∃ (S : ℕ → CoalitionSimulator (seqBatchOTSchedule 2 Bool)
        ((ot1NSpec 3 Bool).Query ()) (BCRCoins 1 Bool)
        ((ot1NSpec 3 Bool).Answer ()) {1}),
      ∀ x, Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 3 Bool) (fun _ => {1}) S
          (fun _ => x))
        (composeOuterRealGame (fun _ => bcrZeroMaskOT1NProtocol 1 Bool)
          (fun _ => otWorld Bool) (fun _ => {1}) (fun _ => x))
        (fun (_ : ℕ) (_ : Unit) D => D = fun _ => bcrZeroMaskTestDist 0 Bool)
        (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_bcrZeroMaskOT1N_indistinguishableWithin 0 Bool
    (fun _ (_ : Unit) D => D = fun _ => bcrZeroMaskTestDist 0 Bool)
    (n₀ := 0) (r₀ := ()) rfl (by norm_num)

example :
    (∀ S, semiHonestAdvantage
      ((bcrOT1NProtocol 0 Bool).compose fun _ => bitOTOfGroupOT (0 : ZMod 5))
      (otWorld (ZMod 5)) (ot1NFunctionality 2 Bool) {1} S (bcrZeroGenInput 0)
      (bcrOutBitDist 0 {1}) = 1) ∧
    ¬ ∃ (S : ℕ → CoalitionSimulator
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (ZMod 5))
          (seqBatchOTSchedule 1 Bool))
        ((ot1NSpec 2 Bool).Query ())
        (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins 0 Bool)
          (seqBatchOTSchedule 1 Bool))
        ((ot1NSpec 2 Bool).Answer ()) {1}),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 2 Bool) (fun _ => {1}) S
          (fun _ => bcrZeroGenInput 0))
        (composeOuterRealGame
          (fun _ => (bcrOT1NProtocol 0 Bool).compose fun _ => bitOTOfGroupOT (0 : ZMod 5))
          (fun _ => otWorld (ZMod 5)) (fun _ => {1}) (fun _ => bcrZeroGenInput 0))
        (fun (_ : ℕ) (_ : Unit) D => D = fun _ => bcrOutBitDist 0 {1})
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fun S => advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one 0 {1} S,
    not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin 0 {1}
      (fun _ (_ : Unit) D => D = fun _ => bcrOutBitDist 0 {1})
      (n₀ := 0) (r₀ := ()) rfl (by norm_num)⟩

example :
    ¬ ∃ (S : ℕ → CoalitionSimulator (seqBatchOTSchedule 1 Bool)
        ((ot1NSpec 2 Bool).Query ()) (BCRCoins 0 Bool) ((ot1NSpec 2 Bool).Answer ()) {1}),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 2 Bool) (fun _ => {1}) S
          (fun _ => bcrZeroGenInput 0))
        (composeOuterRealGame (fun _ => bcrOT1NProtocol 0 Bool)
          (fun _ => otBiasedWorld (1 / 16)) (fun _ => {1}) (fun _ => bcrZeroGenInput 0))
        (fun (_ : ℕ) (_ : Unit) D => D = fun _ => bcrOutBitDist 0 {1})
        (fun _ _ => (1 / 32 : ℝ≥0)) :=
  not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt 0 {1} (δ := 1 / 16) (by norm_num)
    (fun _ (_ : Unit) D => D = fun _ => bcrOutBitDist 0 {1}) (n₀ := 0) (r₀ := ()) rfl
    (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by norm_num)]; norm_num)


/-! ### 7. Concrete security, PPT family, perturbation, composition, and breaks -/

section OTPrecomputationConcrete

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

example :
    let m : Fin 2 → Bool → ZMod 3 := fun j b =>
      if j = 0 then (if b then 2 else 1) else (if b then 1 else 2)
    let r : Fin 2 → Bool → ZMod 3 := fun j b =>
      if j = 0 then (if b then 1 else 2) else (if b then 2 else 0)
    let c : Fin 2 → Bool := fun j => decide (j = 0)
    let b : Fin 2 → Bool := fun _ => false
    let x : (i : Fin 2) → (batchOTSpec 2 (ZMod 3)).Query () i := Fin.cases m fun _ => c
    otPrecompRecover (otPrecompMaskPayload m r (otPrecompMaskChoice c b)) c
        (fun j => r j (b j)) 0 = 2 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun r => (fun _ => 5) r.fst)
        ((otPrecompProtocol 2 (ZMod 3)).run x) 5 ∧
      OracleComp.IsQueryBounded (((otPrecompProtocol 2 (ZMod 3)).run x).run
        fun q => randomOTWorld 2 (ZMod 3) q.fst q.snd) 2 ∧
      (∃ res ∈ ((otPrecompProtocol 2 (ZMod 3)).evalWith (randomOTWorld 2 (ZMod 3)) x).support,
        res.2 = batchOTAnswer x ∧ res.2 1 0 = 2) ∧
      (∀ res, ((otPrecompProtocol 2 (ZMod 3)).evalWith (randomOTWorld 2 (ZMod 3)) x) res =
        ((ProbComp.eval (randomOTWorld 2 (ZMod 3) () fun _ => ())).map fun ans =>
          (fun i => match i with
            | ⟨0, _⟩ => otPrecompView0 (x 0) (ans 0) (otPrecompMaskChoice (x 1) (ans 1).1)
            | ⟨1, _⟩ => otPrecompView1 (x 1) (ans 1).1 (ans 1).2
                (otPrecompMaskPayload (x 0) (ans 0) (otPrecompMaskChoice (x 1) (ans 1).1)),
           fun i => match i with
            | ⟨0, _⟩ => ()
            | ⟨1, _⟩ => otPrecompRecover (otPrecompMaskPayload (x 0) (ans 0)
                (otPrecompMaskChoice (x 1) (ans 1).1)) (x 1) (ans 1).2)) res) := by
  intro m r c b x
  refine ⟨?_, isCostBounded_otPrecompProtocol_run 2 (ZMod 3) (fun _ => 1) (fun _ => 5) x,
    isQueryBounded_run_otPrecompProtocol 2 (ZMod 3) x, ?_, fun res => by
      rw [evalWith_otPrecompProtocol_of_world]
      rfl⟩
  · rw [otPrecompRecover_eq]
    decide
  · obtain ⟨res, hres⟩ := ((otPrecompProtocol 2 (ZMod 3)).evalWith
      (randomOTWorld 2 (ZMod 3)) x).support_nonempty
    have hEq := output_otPrecompProtocol_of_mem_support 2 (ZMod 3) x hres
    refine ⟨res, hres, hEq, ?_⟩
    rw [hEq]
    decide

example :
    let k : ℕ → ℕ := fun _ => 2
    let R : ℕ → Type := fun _ => ZMod 3
    let m : ∀ n, Fin (k n) → Bool → R n := fun _ j b =>
      if j = 0 then (if b then 2 else 1) else (if b then 1 else 2)
    let c : ∀ n, Fin (k n) → Bool := fun _ j => decide (j = 0)
    let x0 : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i := fun n =>
      Fin.cases (m n) fun _ => c n
    let mAlt : ∀ n, Fin (k n) → Bool → R n := fun _ j b =>
      if j = 0 then (if b then 2 else 0) else (if b then 1 else 2)
    let x1 : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i := fun n =>
      Fin.cases (mAlt n) fun _ => c n
    let Wbias := fun n => biasedChoiceRandomOTWorld (k n) (R n) 0 2 3
    let WithinErr : ℕ → ℕ → Unit → Prop := fun _ _ _ => True
    let Within0 : ℕ → ℕ → (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop :=
      fun _ q D => ∀ n v, (D n v).IsQueryBounded q
    let Within1 : ℕ → ℕ → (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {1}) → Prop :=
      fun _ q D => ∀ n v, (D n v).IsQueryBounded q
    let WithinCG : ℕ → ℕ → (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool)) → Prop :=
      fun _ q A => ∀ n v, (A n v).IsQueryBounded q
    let WithinCB : ℕ → ℕ → (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool) → Prop :=
      fun _ q A => ∀ n v, (A n v).IsQueryBounded q
    let WithinPR : ℕ → ℕ → (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n)) → Prop :=
      fun _ q A => ∀ n v, (A n v).IsQueryBounded q
    x0 0 ≠ x1 0 ∧
      Game.succProbability (otPrecompOutputErrorGame k R
        (fun l => randomOTWorld (k l) (R l)) x0 () 0) = 0 ∧
      Game.SuccWithin (otPrecompOutputErrorGame k R Wbias x0) WithinErr
        (fun _ _ => (1 / 6 : ℝ≥0)) ∧
      Game.succProbability (otPrecompChoiceGuessGame k R m
        (fun l => randomOTWorld (k l) (R l)) (fun _ _ => pure (fun _ => false)) 0) =
        (1 / 4 : ℝ≥0) ∧
      Game.SuccWithin (otPrecompChoiceGuessGame k R m (fun l => randomOTWorld (k l) (R l)))
        WithinCG (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      Game.succProbability (otPrecompChoiceCoordGuessGame k R m
        (fun l => randomOTWorld (k l) (R l)) (fun _ => 0) (fun _ _ => pure false) 0) =
        (1 / 2 : ℝ≥0) ∧
      Game.SuccWithin (otPrecompChoiceCoordGuessGame k R m
        (fun l => randomOTWorld (k l) (R l)) (fun _ => 0)) WithinCB (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.succProbability (otPrecompPayloadCoordGuessGame k R c
        (fun l => randomOTWorld (k l) (R l)) (fun _ => 0) (fun _ _ => pure 0) 0) =
        (1 / 3 : ℝ≥0) ∧
      Game.SuccWithin (otPrecompPayloadCoordGuessGame k R c
        (fun l => randomOTWorld (k l) (R l)) (fun _ => 0)) WithinPR (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0}
          (otPrecompSim (k n) (R n) {0}) (x0 n) (D n) n)
        (fun D n => jointRealGame (otPrecompProtocol (k n) (R n)) (Wbias n) {0} (x0 n) (D n) n)
        Within0 (fun _ _ => (1 / 6 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
          (randomOTWorld (k n) (R n)) {1} (x0 n) (D n) n)
        (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
          (randomOTWorld (k n) (R n)) {1} (x1 n) (D n) n)
        Within1 (fun _ _ => 0) := by
  intro k R m c x0 mAlt x1 Wbias WithinErr Within0 Within1 WithinCG WithinCB WithinPR
  have hbias : ∀ (n : ℕ) (op : (randomOTSpec (k n) (R n)).Op)
      (q : (s : Fin ((randomOTSpec (k n) (R n)).arity op)) →
        (randomOTSpec (k n) (R n)).Query op s),
      Probability.CloseTo (ProbComp.eval (randomOTWorld (k n) (R n) op q))
        (ProbComp.eval (Wbias n op q)) ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
    intro n op q
    cases op
    have hcl := closeTo_randomOTWorld_biasedChoice (k n) (R n) 0 2 3 q
    have hval : ENNReal.ofReal |(2 : ℝ) / 3 - 2⁻¹| = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
      have habs : |(2 : ℝ) / 3 - 2⁻¹| = ((1 / 6 : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        norm_num
      rw [habs, ENNReal.ofReal_coe_nnreal]
    have hcl' : Probability.CloseTo (ProbComp.eval (randomOTWorld (k n) (R n) () q))
        (ProbComp.eval (Wbias n () q)) (ENNReal.ofReal |(2 : ℝ) / 3 - 2⁻¹|) := by
      simpa [Wbias, show min (2 : ℕ) 3 = 2 from rfl] using hcl
    exact hcl'.mono (le_of_eq hval)
  refine ⟨?_, succProbability_otPrecompOutputErrorGame_ideal k R x0 () 0,
    otPrecompOutputError_succWithin_of_oracleCloseTo k R Wbias x0 (fun _ => 1 / 6) hbias WithinErr,
    ?_, ?_, succProbability_otPrecompChoiceCoordGuessGame m (fun _ => 0) _ 0,
    otPrecompChoiceCoordGuess_succWithin k R m (fun _ => 0) WithinCB, ?_, ?_,
    otPrecomp_indistinguishableWithin_of_oracleCloseTo k R Wbias {0} x0 (fun _ => 1 / 6)
      hbias Within0, ?_⟩
  · intro heq
    have hv := congrFun (congrFun (congrFun heq 0) 0) false
    change (1 : ZMod 3) = 0 at hv
    exact absurd hv (by decide)
  · rw [succProbability_otPrecompChoiceGuessGame]
    norm_num
  · refine (otPrecompChoiceGuess_succWithin k R m WithinCG).mono fun _ _ => ?_
    dsimp only [k]
    norm_num
  · rw [succProbability_otPrecompPayloadCoordGuessGame, ZMod.card]
    norm_num
  · refine (otPrecompPayloadCoordGuess_succWithin k R c (fun _ => 0) WithinPR).mono
      fun _ _ => ?_
    dsimp only [R]
    rw [ZMod.card]
    norm_num
  · refine otPrecomp_inputIndistinguishableWithin k R {1} x0 x1 ?_ ?_ Within1
    · intro n
      ext ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    · intro n
      funext i
      fin_cases i
      · rfl
      · funext j
        simp only [batchOTAnswer, x0, x1, m, mAlt, c]
        fin_cases j <;> decide

example :
    let k : ℕ → ℕ := fun _ => 2
    let R : ℕ → Type := fun _ => ZMod 3
    let m : ∀ n, Fin (k n) → Bool → R n := fun _ j b =>
      if j = 0 then (if b then 2 else 1) else (if b then 1 else 2)
    let c : ∀ n, Fin (k n) → Bool := fun _ j => decide (j = 0)
    let x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i := fun n =>
      Fin.cases (m n) fun _ => c n
    let Within0 : ℕ → ℕ → (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop :=
      fun _ q D => ∀ n v, (D n v).IsQueryBounded q
    let WithinErr : ℕ → ℕ → Unit → Prop := fun _ _ _ => True
    Game.IndistinguishableWithin
        (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0}
          (otPrecompSim (k n) (R n) {0}) (x n) (D n) n)
        (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
          (biasedChoiceRandomOTWorld (k n) (R n) 0 2 3) {0} (x n) (D n) n)
        Within0 (fun _ _ => (1 / 6 : ℝ≥0)) ∧
      Game.SuccWithin (otPrecompOutputErrorGame k R
        (fun n => biasedChoiceRandomOTWorld (k n) (R n) 0 2 3) x) WithinErr (fun _ _ => 0) ∧
      Game.advantage
        (jointIdealGame (batchOTFunctionality 2 (ZMod 3)) {0} (otPrecompSim 2 (ZMod 3) {0})
          (Fin.cases (m 0) fun _ _ => false) (otPrecompChoiceMaskDistinguisher 0) 0)
        (jointRealGame (otPrecompProtocol 2 (ZMod 3)) (biasedChoiceRandomOTWorld 2 (ZMod 3) 0 2 3)
          {0} (Fin.cases (m 0) fun _ _ => false) (otPrecompChoiceMaskDistinguisher 0) 0) =
        (1 / 6 : ℝ≥0) := by
  intro k R m c x Within0 WithinErr
  refine ⟨?_, otPrecompOutputError_succWithin_biasedChoice k R (fun _ => 0)
    (fun _ => 2) (fun _ => 3) x WithinErr, ?_⟩
  · have h := otPrecomp_indistinguishableWithin_biasedChoice k R (fun _ => 0)
      (fun _ => 2) (fun _ => 3) {0} x Within0
    refine h.mono fun _ _ => le_of_eq (NNReal.coe_injective ?_)
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show min (2 : ℕ) 3 = 2 from rfl]
    norm_num
    rfl
  · rw [advantage_otPrecomp_biasedChoice_eq]
    apply NNReal.coe_injective
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show min (2 : ℕ) 3 = 2 from rfl]
    norm_num
    rfl

example :
    let k : ℕ → ℕ := fun n => n + 1
    let w : ℕ → ℕ := fun n => n + 2
    let p₀ : Fin 1 → Bool → BitString 2 := fun _ _ _ => false
    let p₁ : Fin 1 → Bool → BitString 2 := fun _ _ _ => true
    let v0a := otPrecompView0 p₀ p₀ (fun _ => false)
    let v0b := otPrecompView0 p₁ p₀ (fun _ => false)
    let v1a := otPrecompView1 (fun _ => false) (fun _ => false) (fun _ _ => false) p₀
    let v1b := otPrecompView1 (fun _ => true) (fun _ => false) (fun _ _ => false) p₀
    let WithinEnv : ℕ → ℕ →
        Environment (otPrecompFamily (fun _ => 2) (fun _ => 2)) (fun _ => PMF.pure ()) {0} →
        Prop := fun _ q Z => ∀ n d hd, (Z.choose n d hd).IsQueryBounded q
    otPrecompPairsToWords p₀ ≠ otPrecompPairsToWords p₁ ∧
      (otPrecompSenderViewWords v0a : OTPrecompSenderViewWords) ≠
        otPrecompSenderViewWords v0b ∧
      (otPrecompReceiverViewWords v1a : OTPrecompReceiverViewWords) ≠
        otPrecompReceiverViewWords v1b ∧
      SimulatorFamily.IsPPT (otPrecompEncoding k w)
        (fun n _ => otPrecompSim (k n) (BitString (w n)) {0}) ∧
      (otPrecompFamily k w).SemiHonestWithin
        (fun n _ => randomOTWorld (k n) (BitString (w n)))
        (fun n _ => batchOTFunctionality (k n) (BitString (w n)))
        (fun _ => PMF.pure ()) {0} (otPrecompEncoding k w)
        (fun _ q Z => ∀ n d hd, (Z.choose n d hd).IsQueryBounded q) (fun _ _ => 0) ∧
      (otPrecompFamily k w).SemiHonestSecure
        (fun n _ => randomOTWorld (k n) (BitString (w n)))
        (fun n _ => batchOTFunctionality (k n) (BitString (w n)))
        (fun _ => PMF.pure ()) {1} (otPrecompEncoding k w) ∧
      (otPrecompFamily (fun _ => 2) (fun _ => 2)).SemiHonestWithin
        (fun _ _ => biasedChoiceRandomOTWorld 2 (BitString 2) 0 2 3)
        (fun _ _ => batchOTFunctionality 2 (BitString 2))
        (fun _ => PMF.pure ()) {0} (otPrecompEncoding (fun _ => 2) (fun _ => 2))
        WithinEnv (fun _ _ => (1 / 6 : ℝ≥0)) := by
  intro k w p₀ p₁ v0a v0b v1a v1b WithinEnv
  refine ⟨otPrecompPairsToWords_injective.ne (by decide),
    otPrecompSenderViewWords_injective.ne ?_,
    otPrecompReceiverViewWords_injective.ne ?_,
    isPPT_otPrecompSim k w {0},
    otPrecompFamily_semiHonestWithin k w (fun _ => PMF.pure ()) {0} _,
    otPrecompFamily_semiHonestSecure k w (fun _ => PMF.pure ()) {1}, ?_⟩
  · intro heq
    have := congrFun (congrFun (congrFun (congrArg PartyView.input heq) 0) false) 0
    exact absurd this (by decide)
  · intro heq
    have := congrFun (congrArg PartyView.input heq) 0
    exact absurd this (by decide)
  · have h := otPrecompFamily_biasedChoice_semiHonestWithin (fun _ => 2) (fun _ => 2)
      (fun _ => 0) (fun _ => 2) (fun _ => 3) (fun _ => PMF.pure ()) {0} WithinEnv
    refine h.mono fun _ _ => le_of_eq (NNReal.coe_injective ?_)
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show min (2 : ℕ) 3 = 2 from rfl]
    norm_num
    rfl

example :
    let k : ℕ → ℕ := fun _ => 2
    let R : ℕ → Type := fun _ => ZMod 5
    let m : ∀ n, Fin (k n) → Bool → R n := fun _ _ _ => 1
    let c : ∀ n, Fin (k n) → Bool := fun _ _ => false
    let x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i := fun n =>
      Fin.cases (m n) fun _ => c n
    let Within : ℕ → ℕ → (∀ n, JointDistinguisher
        (Schedule.compose (fun _ => batchOTToRandomOTSchedule (k n) (R n))
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Query ())
        (Schedule.ComposedCoins (fun _ => batchOTToRandomOTCoins (k n) (R n)) (fun _ => Unit)
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop :=
      fun _ q D => ∀ n v, (D n v).IsQueryBounded q
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => batchOTFunctionality (k n) (R n)) (fun _ => {0})
        (fun n => otPrecompSim (k n) (R n)) (fun n _ => batchOTToRandomOTSim (k n) (R n)) x)
      (composeRealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => batchOTWorld (k n) (R n))
        (fun n _ => batchOTToRandomOTProtocol (k n) (R n)) (fun _ => {0}) x)
      Within (fun _ _ => 0) := by
  intro k R m c x Within
  refine otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo k R
    (fun n => batchOTWorld (k n) (R n)) {0} x (fun _ => 0) ?_ Within
  intro n op q
  exact (Probability.CloseTo.refl _).mono (le_refl _)

example :
    let k : ℕ → ℕ := fun _ => 2
    let kDyn : ℕ → ℕ := fun n => n
    let R3 : ℕ → Type := fun _ => ZMod 3
    let R5 : ℕ → Type := fun _ => ZMod 5
    let m5 : ∀ n, Fin (k n) → Bool → R5 n := fun _ _ _ => 1
    let c : ∀ n, Fin (k n) → Bool := fun _ _ => false
    let x5 : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R5 n)).Query () i := fun n =>
      Fin.cases (m5 n) fun _ => c n
    let xDyn : ∀ n, (i : Fin 2) → (batchOTSpec (kDyn n) (R5 n)).Query () i := fun _ =>
      Fin.cases (fun _ _ => 1) fun _ _ => false
    let Within0 : ℕ → ℕ → (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R5 n))
        ((batchOTSpec (k n) (R5 n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R5 n)).Answer ()) {0}) → Prop :=
      fun _ q D => ∀ n v, (D n v).IsQueryBounded q
    let Within1 : ℕ → ℕ → (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R3 n))
        ((batchOTSpec (k n) (R3 n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R3 n)).Answer ()) {1}) → Prop :=
      fun _ q D => ∀ n v, (D n v).IsQueryBounded q
    let WithinErr : ℕ → ℕ → Unit → Prop := fun _ _ _ => True
    (¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R5 n))
          ((batchOTSpec (k n) (R5 n)).Query ()) (fun _ => Unit)
          ((batchOTSpec (k n) (R5 n)).Answer ()) {0}),
        ∀ c₀ : Fin (k 0) → Bool, Game.IndistinguishableWithin
          (fun D n => jointIdealGame (batchOTFunctionality (k n) (R5 n)) {0} (S n)
            (Fin.cases (m5 n) fun _ => if h : n = 0 then h ▸ c₀ else fun _ => false) (D n) n)
          (fun D n => jointRealGame (otPrecompNoChoiceMaskProtocol (k n) (R5 n))
            (randomOTWorld (k n) (R5 n)) {0}
            (Fin.cases (m5 n) fun _ => if h : n = 0 then h ▸ c₀ else fun _ => false) (D n) n)
          Within0 (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R3 n))
          ((batchOTSpec (k n) (R3 n)).Query ()) (fun _ => Unit)
          ((batchOTSpec (k n) (R3 n)).Answer ()) {1}),
        ∀ mUnsel : Fin (k 0) → R3 0,
          let mFun := fun n (j : Fin (k n)) (bit : Bool) =>
            if bit = c n j then (0 : R3 n) else
              (if h : n = 0 then h ▸ mUnsel else 0) j
          Game.IndistinguishableWithin
            (fun D n => jointIdealGame (batchOTFunctionality (k n) (R3 n)) {1} (S n)
              (Fin.cases (mFun n) fun _ => c n) (D n) n)
            (fun D n => jointRealGame (otPrecompProtocol (k n) (R3 n))
              (samePadRandomOTWorld (k n) (R3 n))
              {1} (Fin.cases (mFun n) fun _ => c n) (D n) n)
            Within1 (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R5 n))
          ((batchOTSpec (k n) (R5 n)).Query ()) (fun _ => Unit)
          ((batchOTSpec (k n) (R5 n)).Answer ()) {0}),
        ∀ c₀ : Fin (k 0) → Bool, Game.IndistinguishableWithin
          (fun D n => jointIdealGame (batchOTFunctionality (k n) (R5 n)) {0} (S n)
            (Fin.cases (m5 n) fun _ => if h : n = 0 then h ▸ c₀ else fun _ => false) (D n) n)
          (fun D n => jointRealGame (otPrecompProtocol (k n) (R5 n))
            (fixedChoiceRandomOTWorld (k n) (R5 n) (c n)) {0}
            (Fin.cases (m5 n) fun _ => if h : n = 0 then h ▸ c₀ else fun _ => false) (D n) n)
          Within0 (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      ((1 - (5 : ℝ)⁻¹) / 2 ≤ Game.succProbability (otPrecompNoSwapOutputErrorGame k R5
        (fun l => randomOTWorld (k l) (R5 l)) x5 () 0)) ∧
      (¬ Game.SuccWithin (otPrecompNoSwapOutputErrorGame k R5
        (fun l => randomOTWorld (k l) (R5 l)) x5) WithinErr (fun _ _ => (1 / 3 : ℝ≥0))) ∧
      (¬ Game.SuccWithin (otPrecompNoSwapOutputErrorGame kDyn R5
        (fun l => randomOTWorld (kDyn l) (R5 l)) xDyn) WithinErr (fun _ _ => (1 / 3 : ℝ≥0))) ∧
      Game.succProbability (otPrecompOutputErrorGame k R5
        (fun l => shiftedPadRandomOTWorld (k l) (R5 l) (fun _ => 1)) x5 () 0) = 1 ∧
      (¬ Game.SuccWithin (otPrecompOutputErrorGame k R5
        (fun l => shiftedPadRandomOTWorld (k l) (R5 l) (fun _ => 1)) x5)
        WithinErr (fun _ _ => (1 / 2 : ℝ≥0))) := by
  intro k kDyn R3 R5 m5 c x5 xDyn Within0 Within1 WithinErr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine not_otPrecompNoChoiceMask_indistinguishableWithin (ε := fun _ _ => 1 / 2)
      (n₀ := 0) (r₀ := 0) k R5 m5 Within0 ?_ (by norm_num)
    intro c₀ n v
    exact OracleComp.IsCostBounded.pure _ 0
  · refine not_otPrecomp_samePad_indistinguishableWithin (ε := fun _ _ => 1 / 2)
      (n₀ := 0) (r₀ := 0) k R3 c (fun _ _ => 0) Within1 ?_
      (by
        dsimp only [R3]
        rw [ZMod.card]
        norm_num)
    intro mUnsel n v
    exact OracleComp.IsCostBounded.pure _ 0
  · refine not_otPrecomp_fixedChoice_indistinguishableWithin (ε := fun _ _ => 1 / 2)
      (n₀ := 0) (r₀ := 0) k R5 m5 c Within0 ?_ (by norm_num)
    intro c₀ n v
    exact OracleComp.IsCostBounded.pure _ 0
  · have h := succProbability_otPrecompNoSwapOutputError_ge (n := 0) x5 () (0 : Fin (k 0))
    simpa [R5, ZMod.card] using h
  · refine not_otPrecompNoSwap_outputError_succWithin_of_lt (ε := fun _ _ => 1 / 3)
      (n₀ := 0) (r₀ := 0) k R5 x5 WithinErr (0 : Fin (k 0)) trivial
      (by
        dsimp only [R5]
        rw [ZMod.card]
        norm_num)
  · refine not_otPrecompNoSwap_outputError_succWithin_of_lt (ε := fun _ _ => 1 / 3)
      (n₀ := 1) (r₀ := 0) kDyn R5 xDyn WithinErr (0 : Fin (kDyn 1)) trivial
      (by
        dsimp only [R5]
        rw [ZMod.card]
        norm_num)
  · exact succProbability_otPrecomp_shiftedPad_outputError_eq_one (fun _ _ => 1) x5 ()
      (0 : Fin (k 0)) (by decide)
  · refine not_otPrecomp_shiftedPad_outputError_succWithin_of_lt (ε := fun _ _ => 1 / 2)
      (n₀ := 0) (r₀ := 0) k R5 (fun _ _ => 1) x5 WithinErr (0 : Fin (k 0)) (by decide) trivial
      (by norm_num)

example :
    let m0 : Fin 2 → Bool → ZMod 5 := fun _ _ => 0
    let c0 : Fin 2 → Bool := fun j => decide (j = 0)
    let b1 : Fin 2 → Bool := fun j => decide (j = 1)
    let v0 := otPrecompView0 m0 m0 c0
    let v1 := otPrecompView1 (R := ZMod 3) (fun _ => false) (fun _ => false) (fun _ => 1)
      (fun _ bit => if bit then 0 else 0)
    let out5 : (i : Fin 2) → (batchOTSpec 2 (ZMod 5)).Answer () i := Fin.cases () fun _ _ => 0
    let out3 : (i : Fin 2) → (batchOTSpec 2 (ZMod 3)).Answer () i := Fin.cases () fun _ _ => 0
    let vw0 : (i : ({0} : Finset (Fin 2))) → PartyView ((batchOTSpec 2 (ZMod 5)).Query ())
        (fun _ => Unit) (otPrecompSchedule 2 (ZMod 5)) i :=
      fun ⟨i, hi⟩ => (Finset.mem_singleton.mp hi) ▸ v0
    let vw1 : (i : ({1} : Finset (Fin 2))) → PartyView ((batchOTSpec 2 (ZMod 3)).Query ())
        (fun _ => Unit) (otPrecompSchedule 2 (ZMod 3)) i :=
      fun ⟨_, hi⟩ => (Finset.mem_singleton.mp hi).symm ▸ v1
    ProbComp.eval (otPrecompSenderMaskEqDistinguisher c0 (vw0, out5)) = PMF.pure true ∧
      ProbComp.eval (otPrecompSenderMaskEqDistinguisher (fun _ => false) (vw0, out5)) =
        PMF.pure false ∧
      ProbComp.eval (otPrecompReceiverUnselectedEqDistinguisher (k := 2) (R := ZMod 3)
        (fun _ => false) (fun _ => 2) (vw1, out3)) = PMF.pure true ∧
      ProbComp.eval (otPrecompReceiverUnselectedEqDistinguisher (k := 2) (R := ZMod 3)
        (fun _ => false) (fun _ => 1) (vw1, out3)) = PMF.pure false ∧
      ProbComp.eval (otPrecompFixedChoiceExtractDistinguisher (k := 2) (R := ZMod 5)
        b1 (fun _ => true) (vw0, out5)) = PMF.pure true ∧
      ProbComp.eval (otPrecompFixedChoiceExtractDistinguisher (k := 2) (R := ZMod 5)
        b1 c0 (vw0, out5)) = PMF.pure false := by
  intro m0 c0 b1 v0 v1 out5 out3 vw0 vw1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change PMF.pure (decide (c0 = c0)) = PMF.pure true
    exact congrArg PMF.pure (decide_eq_true rfl)
  · exact congrArg PMF.pure (decide_eq_false_iff_not.mpr fun h => by
      have hv := congrFun h 0
      exact absurd hv (by decide))
  · change PMF.pure (decide ((fun _ : Fin 2 => (0 : ZMod 3) - 1) = fun _ => (2 : ZMod 3))) =
      PMF.pure true
    exact congrArg PMF.pure (decide_eq_true (funext fun _ => by decide))
  · exact congrArg PMF.pure (decide_eq_false_iff_not.mpr fun h => by
      have hv := congrFun h 1
      revert hv
      decide)
  · exact congrArg PMF.pure (decide_eq_true (funext fun j => by fin_cases j <;> decide))
  · exact congrArg PMF.pure (decide_eq_false_iff_not.mpr fun h => by
      have hv := congrFun h 1
      revert hv
      decide)

end OTPrecomputationConcrete

end CslibFrontierTests.Crypto.MPCOT1N
