/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
import CslibFrontier.Crypto.Protocols.AnonymousToken.RandomTarget
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeftKernel
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.NormNum

/-!
# Anonymous token random-target, unlinkability, and ROM bridge tests

Consolidated concrete token-redemption boundaries, unlinkability checks, and VOLEitH/ROM
overspending and forging witnesses.
-/

set_option linter.privateModule false

/-! ## AnonymousTokenRandomTarget -/

section AnonymousTokenRandomTargetSection

namespace CslibFrontierTests.Crypto.AnonymousTokenRandomTarget

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken

private def identityCertifier : Signature.Scheme Unit Unit Bool Bool where
  keyGen := pure ((), ())
  sign := fun _ target => pure target
  verify := fun _ target signature => decide (signature = target)

-- Distinct messages may certify colliding target values. A one-call transcript permits two
-- claims, and three valid redemptions therefore pass the extracted test.
example : extractedRedemptionAccept identityCertifier () (fun _ : Fin 3 => true)
    (Function.Embedding.refl (Fin 3)) 1
    [⟨⟨0, ()⟩, true⟩, ⟨⟨1, ()⟩, true⟩, ⟨⟨2, ()⟩, true⟩] [(false, false)] = true := by
  simp [extractedRedemptionAccept, Token.valid, identityCertifier]

-- Repeating a semantic message fails even when every listed witness verifies.
example : extractedRedemptionAccept identityCertifier () (fun _ : Fin 3 => true)
    (Function.Embedding.refl (Fin 3)) 1
    [⟨⟨0, ()⟩, true⟩, ⟨⟨0, ()⟩, true⟩, ⟨⟨2, ()⟩, true⟩] [] = false := by
  simp [extractedRedemptionAccept, Token.valid, identityCertifier]

-- The reduction returns exactly the prefix required by the fixed-budget one-more game.
example : reduceRedemptions (Function.Embedding.refl (Fin 3)) 1
    (fun (_ : Unit) (_ : Fin 3 → Bool) => pure
      [⟨⟨0, ()⟩, true⟩, ⟨⟨1, ()⟩, true⟩, ⟨⟨2, ()⟩, true⟩]) () (fun _ => true) =
    pure ([⟨0, true⟩, ⟨1, true⟩] : List (Signature.PreimageClaim 3 Bool)) := by
  simp [reduceRedemptions]


end CslibFrontierTests.Crypto.AnonymousTokenRandomTarget

end AnonymousTokenRandomTargetSection

/-! ## AnonymousTokenUnlinkability -/

section AnonymousTokenUnlinkabilitySection

namespace CslibFrontierTests.Crypto.AnonymousTokenUnlinkability

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.CRTDecoupling
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTHazard
open Matrix (leftKernelDim leftKernelDim_add_rank sub_le_leftKernelDim exists_parityCheckMatrix
  parityCheck_mulVec_of_eq_zero)
open Probability
open Probability.PMF (uniformOfFintype)
open scoped Matrix ENNReal NNReal

/-- Deterministic commitment fixture packing `(nf, ctx, bal, r)` over `Fin 1 → ZMod 2`. -/
private noncomputable def testCom :
    OpeningCommitment Unit (CommitMsg ℕ ℕ) (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) (Fin 1 → ZMod 2) where
  keyGen := pure ()
  openSample := ProbComp.uniform (Fin 1 → ZMod 2)
  eval _ m r := (m, r)

/-- Trivial deterministic tag combining commitment and refund integer. -/
private def testTag (c : CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) (x : ℕ) :
    (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) × ℕ :=
  (c, x)

/-- Deterministic certifier accepting messages equal to signatures. -/
private def testSig :
    Signature.Scheme Unit Unit ((CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) × ℕ)
      ((CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) × ℕ) where
  keyGen := pure ((), ())
  sign _ m := pure m
  verify _ m s := decide (m = s)

/-- Trivial deterministic prover/simulator system emitting `()`. -/
private def testSys :
    ProverSystem Unit Unit (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) ℕ ℕ (Fin 1 → ZMod 2)
      ((CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) × ℕ) Unit where
  prove _ _ _ := pure ()
  simulate _ _ := pure ()

/-- Honest issuance-and-spend client driver that always reports `true` after completing one
pre-challenge spend and one challenge spend within balance bounds. -/
private def honestUnlinkAdversary :
    UnlinkAdversary Unit Unit ℕ (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) ℕ Unit
      ((CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) × ℕ) Unit 1 1 where
  init _ := pure ⟨(), 1, 3, 3, ()⟩
  issue _ c0 _ c1 _ := pure ⟨(c0, 0), (c1, 0), ()⟩
  choosePre _ _ := pure ⟨false, 1, ()⟩
  finalizePre _ _ _ _ cPrime _ := pure ⟨1, (cPrime, 1), ()⟩
  chooseChallenge _ _ := pure ⟨2, ()⟩
  finalizeChallenge _ _ _ _ cPrime _ := pure ⟨0, (cPrime, 0), ()⟩
  guess _ := pure true

/-- Positive execution witness: `unlinkabilityExperiment` accepts honest traffic with probability
`1` in both challenge-bit worlds (non-vacuity check). -/
example (b : Bool) :
    Game.succProbability
      (unlinkabilityExperiment testCom (pure 7) testTag testSig 10 testSys
        honestUnlinkAdversary b) = 1 := by
  have hrun :
      unlinkabilityExperiment testCom (pure 7) testTag testSig 10 testSys
        honestUnlinkAdversary b = PMF.pure true := by
    cases b <;>
      simp [unlinkabilityExperiment, unlinkOracleProgram, honestUnlinkAdversary, testCom,
        testTag, testSig, testSys, preLoopOracle, challengeLoopOracle, realProofOracle,
        validStatement, spendAdmissible, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hrun]
  simp [Game.succProbability]

/-- `balancePartitionInitAdversary` breaks `unguardedUnlinkabilityExperiment` with advantage `1`
for `bound = 5`, while `unlinkabilityExperiment` neutralizes it to advantage `0`. -/
example :
    Game.advantage
      (unguardedUnlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionInitAdversary testTag () 1 id) false)
      (unguardedUnlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionInitAdversary testTag () 1 id) true) = 1 ∧
    Game.advantage
      (unlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionInitAdversary testTag () 1 id) false)
      (unlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionInitAdversary testTag () 1 id) true) = 0 := by
  refine ⟨?_, ?_⟩
  · exact balancePartitionInit_unguarded_advantage_eq_one testCom (pure 1) testTag testSig 5 testSys
      (by omega) () 1 id (fun m => by simp [testSig])
  · exact balancePartitionInit_guarded_advantage_eq_zero testCom (pure 1) testTag testSig 5 testSys
      (by omega) () 1 id (fun m => by simp [testSig])

/-- `balancePartitionRefundAdversary` (`T₀ = T₁ = 2`, unequal pre-challenge refunds) breaks
`unguardedUnlinkabilityExperiment` with advantage `1` for `bound = 5`, while
`unlinkabilityExperiment` collapses its advantage to `0`. -/
example :
    Game.advantage
      (unguardedUnlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionRefundAdversary testTag () 1 id) false)
      (unguardedUnlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionRefundAdversary testTag () 1 id) true) = 1 ∧
    Game.advantage
      (unlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionRefundAdversary testTag () 1 id) false)
      (unlinkabilityExperiment testCom (pure 1) testTag testSig 5 testSys
        (balancePartitionRefundAdversary testTag () 1 id) true) = 0 := by
  refine ⟨?_, ?_⟩
  · exact balancePartitionRefund_unguarded_advantage_eq_one testCom (pure 1) testTag testSig 5
      testSys (by omega) () 1 id (fun m => by simp [testSig])
  · exact balancePartitionRefund_guarded_advantage_eq_zero testCom (pure 1) testTag testSig 5
      testSys (by omega) () 1 id (fun m => by simp [testSig])

/-- Instantiation of `unlinkabilityExperiment_advantage_le` and query bound
`zkDistinguisher_isQueryBounded` with `preRounds = 0` (`2 + 0 + 3 = 2 + 3`). -/
example
    (adv : UnlinkAdversary Unit Unit ℕ (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) ℕ Unit
      ((CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) × ℕ) Unit 0 3) :
    ProbOracleComp.IsQueryBounded (zkDistinguisher testCom (pure 1) testTag testSig 10 adv ())
        (2 + 3) ∧
      (Game.advantage
        (unlinkabilityExperiment testCom (pure 1) testTag testSig 10 testSys adv false)
        (unlinkabilityExperiment testCom (pure 1) testTag testSig 10 testSys adv true) : ℝ) ≤
        2 * (Game.advantage
          (multiProofZKRealGame testCom testTag testSig 10 testSys
            (zkDistinguisher testCom (pure 1) testTag testSig 10 adv))
          (multiProofZKSimGame testCom testTag testSig 10 testSys
            (zkDistinguisher testCom (pure 1) testTag testSig 10 adv)) : ℝ) +
          2 * ((2 + 3 : ℕ) : ℝ) *
            (Experiment.advantage
              (testCom.toScheme.hidingExperiment
                (unlinkHidingReduction testCom (pure 1) testTag testSig 10 testSys adv) false)
              (testCom.toScheme.hidingExperiment
                (unlinkHidingReduction testCom (pure 1) testTag testSig 10 testSys adv) true) :
                  ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using zkDistinguisher_isQueryBounded testCom (pure 1) testTag testSig 10 adv ()
  · simpa using unlinkabilityExperiment_advantage_le testCom (pure 1) testTag testSig 10 testSys adv

/-- Concrete `G8 → G8.5` setup over `qTok = 2` tokens and `IV = Fin 4`, instantiating
`crtDecouple_identicalUntilBad`, `crtDecouple_advantage_le`, and `toScheme_correct`. -/
private noncomputable def testG85Setup :
    G85Setup Unit (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) ℕ ℕ (Fin 4) 2 1 1 2 where
  Com := testCom
  msgs _ j := ⟨j.val, 1, 10⟩
  ivGen _ j := pure ⟨j.val, by omega⟩
  baseLabel _ _ _ _ := 0
  adv _ _ := pure true

example (iv : Fin 2 → Fin 4) (d r : Fin 2 → Fin 1 → ZMod 2)
    (cmult : Fin 2 → Fin 2 → Fin 1 → ZMod 2)
    (h5 : H5Query (Fin 4) 2 1 → Fin 1 → ZMod 2) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (g8Handler testG85Setup () iv d r cmult h5))
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (g85Handler testG85Setup () iv d r h5))
      (fun bad : Bool => bad = true) :=
  crtDecouple_identicalUntilBad testG85Setup () iv d r cmult h5

example :
    testCom.toScheme.Correct ∧
      (⟨1, 1, 10⟩ : CommitMsg ℕ ℕ).bumpBal ≠ ⟨1, 1, 10⟩ ∧
      (Game.advantage (g8Game testG85Setup) (g85Game testG85Setup) : ℝ) ≤
        (2 : ℝ) *
          ((Experiment.advantage
            (testCom.toScheme.hidingExperiment (badH5HidingReduction testG85Setup) false)
            (testCom.toScheme.hidingExperiment (badH5HidingReduction testG85Setup) true) : ℝ) +
            (Experiment.succProbability
              (testCom.toScheme.bindingExperiment (badH5BindingReduction testG85Setup)) : ℝ)) +
          g85IvCollisionProb testG85Setup :=
  ⟨testCom.toScheme_correct, CommitMsg.bumpBal_ne _, crtDecouple_advantage_le testG85Setup⟩

/-- Non-hiding `G8 → G8.5` distinguisher reading `r 0 = (tok 0).com.2`, querying `H5` at
`badH5Key`, and comparing the reply against `(tok 0).cmult 0`. -/
private noncomputable def testG85Distinguisher :
    Unit → (Fin 1 → CRTProofToken (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) (Fin 1) 1 1 1) →
      ProbOracleComp (H5Spec (Fin 1) 1 1 1) Bool := fun _ tok => do
  let h ← ProbOracleComp.query ⟨(tok 0).iv, 0, (tok 0).d + (tok 0).com.2⟩
  return decide ((tok 0).cmult 0 = h)

/-- Concrete `qTok = 1`, `nMult = 1`, `lam = 1`, `nMask = 1` setup pairing non-hiding `testCom`
with `testG85Distinguisher`. -/
private noncomputable def testG85AttackSetup :
    G85Setup Unit (CommitMsg ℕ ℕ × (Fin 1 → ZMod 2)) ℕ ℕ (Fin 1) 1 1 1 1 where
  Com := testCom
  msgs _ _ := ⟨0, 1, 10⟩
  ivGen _ _ := pure 0
  baseLabel _ _ _ _ := 0
  adv := testG85Distinguisher

/-- Non-vacuity check for `G8 → G8.5`: with non-hiding `testCom`, `testG85Distinguisher` separates
`g8Game testG85AttackSetup` (`1`) from `g85Game testG85AttackSetup` (`1 / 2`) with
`Game.advantage = 1 / 2` (`0 < advantage`), bounded above by `crtDecouple_advantage_le`. -/
example :
    (0 : ℝ) < (Game.advantage (g8Game testG85AttackSetup) (g85Game testG85AttackSetup) : ℝ) ∧
      (Game.advantage (g8Game testG85AttackSetup) (g85Game testG85AttackSetup) : ℝ) = 1 / 2 ∧
      (Game.advantage (g8Game testG85AttackSetup) (g85Game testG85AttackSetup) : ℝ) ≤
        (1 : ℝ) *
          ((Experiment.advantage
            (testCom.toScheme.hidingExperiment
              (badH5HidingReduction testG85AttackSetup) false)
            (testCom.toScheme.hidingExperiment
              (badH5HidingReduction testG85AttackSetup) true) : ℝ) +
            (Experiment.succProbability
              (testCom.toScheme.bindingExperiment
                (badH5BindingReduction testG85AttackSetup)) : ℝ)) +
          g85IvCollisionProb testG85AttackSetup := by
  have hx : ∀ r u : Fin 1 → ZMod 2, (r + u) + r = u := by
    intro r u
    ext i
    exact (by decide : ∀ a b : ZMod 2, a + b + a = b) (r i) (u i)
  have hzl : ∀ u : Fin 1 → ZMod 2, (fun _ : Fin 1 => (0 : ZMod 2)) + u = u := fun u =>
    zero_add u
  have hg8 : g8Game testG85AttackSetup = PMF.pure true := by
    simp only [g8Game, testG85AttackSetup, testG85Distinguisher, testCom, samplePi,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, PMF.pure_bind, Fin.isValue]
    simp only [hzl, hx, decide_true, PMF.bind_const]
  have hconst : ∀ {α : Type} (p : PMF α) (f : α → PMF Bool) (c : ℝ≥0∞),
      (∀ x, f x true = c) → (p.bind f) true = c := by
    intro α p f c hf
    simp [PMF.bind_apply, hf, ENNReal.tsum_mul_right, p.tsum_coe]
  have hcmult : ∀ a : Fin 1 → ZMod 2,
      ((uniformOfFintype (Fin 1 → Fin 1 → Fin 1 → ZMod 2)).map
        fun cm => decide (cm 0 0 = a)) true = (2 : ℝ≥0∞)⁻¹ := by
    intro a
    let e : (Fin 1 → Fin 1 → Fin 1 → ZMod 2) ≃ (Fin 1 → ZMod 2) :=
      { toFun := fun cm => cm 0 0
        invFun := fun v _ _ => v
        left_inv := fun cm => by
          ext i j k
          fin_cases i
          fin_cases j
          fin_cases k
          rfl
        right_inv := fun _ => rfl }
    have hmap := Probability.PMF.uniformOfFintype_map_equiv e
    change ((uniformOfFintype (Fin 1 → Fin 1 → Fin 1 → ZMod 2)).map
      fun cm => decide (e cm = a)) true = (2 : ℝ≥0∞)⁻¹
    rw [show (fun cm : Fin 1 → Fin 1 → Fin 1 → ZMod 2 => decide (e cm = a)) =
      (fun v => decide (v = a)) ∘ e from rfl, ← PMF.map_comp, hmap]
    simp only [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single a]
    · simp [Probability.PMF.uniformOfFintype_apply, ZMod.card]
    · intro v _ hv; simp [hv]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hg85 : g85Game testG85AttackSetup true = (2 : ℝ≥0∞)⁻¹ := by
    simp only [g85Game, g85FullRun, testG85AttackSetup, testG85Distinguisher,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp only [testCom, samplePi, StateT.run, g85HandlerP, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind, Fin.isValue]
    refine hconst _ _ _ fun _ => hconst _ _ _ fun _ => hconst _ _ _ fun _ => ?_
    simpa only [PMF.map, Function.comp_def] using hcmult _
  have hadv : (Game.advantage (g8Game testG85AttackSetup) (g85Game testG85AttackSetup) : ℝ) =
      1 / 2 := by
    rw [Game.coe_advantage, hg8]
    simp [Game.succProbability, hg85, ENNReal.toNNReal_ofNat]
    norm_num
  refine ⟨by rw [hadv]; norm_num, hadv, ?_⟩
  rw [← Nat.cast_one (R := ℝ)]
  exact crtDecouple_advantage_le testG85AttackSetup

/-- Explicit `5 × 3` matrix over `ZMod 2` whose last two rows are `row0 + row1` and
`row1 + row2`, together with its `2 × 5` surjective parity-check matrix `testH`. -/
private def testF : Matrix (Fin 5) (Fin 3) (ZMod 2) :=
  !![1, 0, 0;
     0, 1, 0;
     0, 0, 1;
     1, 1, 0;
     0, 1, 1]

/-- Surjective `2 × 5` parity-check matrix witnessing `testH * testF = 0`. -/
private def testH : Matrix (Fin 2) (Fin 5) (ZMod 2) :=
  !![1, 1, 0, 1, 0;
     0, 1, 1, 0, 1]

private lemma testH_mul_testF : testH * testF = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma testH_surjective : Function.Surjective testH.mulVecLin := by
  intro z
  refine ⟨![0, 0, 0, z 0, z 1], ?_⟩
  ext i
  fin_cases i <;> simp [testH, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Concrete `5 × 3` left-kernel witness: `testH * testF = 0`, surjective `testH.mulVecLin`,
`leftKernelDim testF ≥ 2`, uniform single-mask rejection `(2⁻¹) ^ 2`, and `nMask = 2` rejection
`(2⁻¹) ^ 4`. -/
example (w : Fin 3 → ZMod 2) :
    2 ≤ leftKernelDim testF ∧
      testH *ᵥ (testF *ᵥ w) = 0 ∧
      ((uniformOfFintype (Fin 5 → ZMod 2)).map (fun y => decide (testH *ᵥ y = 0))) true =
        (2 : ℝ≥0∞)⁻¹ ^ 2 ∧
      ((uniformOfFintype (Fin 2 → Fin 5 → ZMod 2)).map
        (fun ys => decide (∀ mask, testH *ᵥ ys mask = 0))) true = (2 : ℝ≥0∞)⁻¹ ^ 4 := by
  refine ⟨?_, parityCheck_mulVec_of_eq_zero testH_mul_testF w, ?_, ?_⟩
  · simpa using sub_le_leftKernelDim testF
  · simpa [ZMod.card] using parityCheck_uniform_zero_prob testH_surjective
  · simpa using multiMask_parityCheck_uniform_zero_prob (nMask := 2) testH_surjective

/-- Concrete `testF` kernel dimension identity and parity-check matrix existence. -/
example :
    leftKernelDim testF + testF.rank = 5 ∧
      ∃ H : Matrix (Fin (leftKernelDim testF)) (Fin 5) (ZMod 2),
        H * testF = 0 ∧ Function.Surjective H.mulVecLin :=
  ⟨leftKernelDim_add_rank testF, exists_parityCheckMatrix testF⟩

/-- Illustrative CRT parameter check for `sub_le_leftKernelDim` (`m = 312`, `n = 128` implies
`dim(ker Fᵀ) ≥ 184`). -/
example (F : Matrix (Fin 312) (Fin 128) (ZMod 2)) : 184 ≤ leftKernelDim F := by
  simpa using sub_le_leftKernelDim F

/-- Illustrative CRT parity rejection probability (`kGates = 27`, `r = 14`, `nMask = 12` gives
`2⁻¹ ^ 168`). -/
example (H : Matrix (Fin 14) (Fin 27) (ZMod 2)) (hsurj : Function.Surjective H.mulVecLin) :
    ((uniformOfFintype (Fin 12 → Fin 27 → ZMod 2)).map
      (fun ys => decide (∀ mask, H *ᵥ ys mask = 0))) true = (2 : ℝ≥0∞)⁻¹ ^ 168 := by
  simpa using multiMask_parityCheck_uniform_zero_prob (nMask := 12) hsurj

/-- Explicit `6 × 4` gate matrix over `ZMod 2` (`4`-bit prefix, `rSub = 2` redundant rows) and its
surjective `2 × 6` parity-check matrix `testH6`. -/
private def testF6 : Matrix (Fin 6) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     1, 1, 0, 0;
     0, 0, 1, 1]

/-- Surjective `2 × 6` parity-check matrix witnessing `testH6 * testF6 = 0`. -/
private def testH6 : Matrix (Fin 2) (Fin 6) (ZMod 2) :=
  !![1, 1, 0, 0, 1, 0;
     0, 0, 1, 1, 0, 1]

private lemma testH6_mul_testF6 : testH6 * testF6 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma testH6_surjective : Function.Surjective testH6.mulVecLin := by
  intro z
  refine ⟨![0, 0, 0, 0, z 0, z 1], ?_⟩
  ext i
  fin_cases i <;> simp [testH6, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma testH6_mul_sub_testF6 :
    testH6 * testF6.submatrix (Function.Embedding.refl (Fin 6)) id = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Concrete `H5` prefix distinguisher check (`crtPrefixTest_isQueryBounded`,
`crtPrefixTest_honest_true`, and `crtPrefixTest_wrong_guess_prob` at `lam = 4`, `nMask = 2`,
`rSub = 2`, `kGates = 6`). -/
example
    (L0 : Fin 6 → Fin 4 → ZMod 2) (active : Fin 6 → Bool) (maskInput : Fin 2 → Fin 4 → ZMod 2)
    (h5 : H5Query (Fin 2) 6 4 → Fin 2 → ZMod 2) :
    let sub := Function.Embedding.refl (Fin 6)
    let wP : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
    let uP : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
    let wBad : Fin 4 → ZMod 2 := ![0, 0, 0, 0]
    let tbl := honestCRTMaskTable (0 : Fin 2) L0 uP wP active testF6 maskInput h5
    let hAct : Fin 6 → Fin 2 → ZMod 2 := fun i => h5 ⟨0, sub i, tbl.activeLabel (sub i)⟩
    ProbOracleComp.IsQueryBounded (crtPrefixTest sub testH6 tbl hAct wBad) 6 ∧
      runOnHonestCRTTable sub (0 : Fin 2) L0 uP wP active testF6 maskInput h5
          (fun tbl' hA' => crtPrefixTest sub testH6 tbl' hA' wP) =
        PMF.pure true ∧
      ((uniformOfFintype (H5Query (Fin 2) 6 4 → Fin 2 → ZMod 2)).bind fun h =>
        runOnHonestCRTTable sub (0 : Fin 2) L0 uP wP active testF6 maskInput h
          (fun tbl' hA' => crtPrefixTest sub testH6 tbl' hA' wBad)) true =
        (2 : ℝ≥0∞)⁻¹ ^ 4 := by
  refine ⟨crtPrefixTest_isQueryBounded _ _ _ _ _, ?_, ?_⟩
  · exact crtPrefixTest_honest_true (Function.Embedding.refl (Fin 6)) testH6 testF6
      testH6_mul_sub_testF6 (0 : Fin 2) L0 ![0, 1, 0, 1] ![1, 0, 1, 0] active maskInput h5
  · refine crtPrefixTest_wrong_guess_prob (Function.Embedding.refl (Fin 6)) testH6 testH6_surjective
      (0 : Fin 2) L0 ![0, 1, 0, 1] ![1, 0, 1, 0] ![0, 0, 0, 0] active testF6 maskInput
      (by decide) (by decide)

/-- Strictly interior `(0, 1)` Issue-to-Spend CRT prefix break (`7 / 8 ≤ advantage`) and `6`-query
bound via `crtIssueSpendAdversary_isQueryBounded` and `crtIssueSpendAdversary_advantage_ge`. -/
example
    (L0₀ L0₁ : Fin 6 → Fin 4 → ZMod 2) (active₀ active₁ : Fin 6 → Bool)
    (maskInput₀ maskInput₁ : Fin 2 → Fin 4 → ZMod 2)
    (tbl₀ tbl₁ : CRTMaskTable (Fin 2) 6 4 2) (hAct₀ hAct₁ : Fin 6 → Fin 2 → ZMod 2) :
    let nf₀ : Fin 4 → ZMod 2 := ![0, 0, 0, 0]
    let nf₁ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
    let sub := Function.Embedding.refl (Fin 6)
    let g := crtIssueSpendGame sub (0 : Fin 2) 1 L0₀ L0₁ active₀ active₁ testF6
      maskInput₀ maskInput₁ nf₀ nf₁ (crtIssueSpendAdversary sub testH6)
    ProbOracleComp.IsQueryBounded (crtIssueSpendAdversary sub testH6 tbl₀ hAct₀ tbl₁ hAct₁ nf₁) 6 ∧
      (7 / 8 : ℝ) ≤ (Game.advantage (g false) (g true) : ℝ) := by
  refine ⟨crtIssueSpendAdversary_isQueryBounded _ _ _ _ _ _ _, ?_⟩
  have hge := crtIssueSpendAdversary_advantage_ge (Function.Embedding.refl (Fin 6)) testH6 testF6
    testH6_mul_sub_testF6 testH6_surjective
    (0 : Fin 2) 1 L0₀ L0₁ active₀ active₁ maskInput₀ maskInput₁
    (nf₀ := ![0, 0, 0, 0]) (nf₁ := ![1, 0, 0, 0]) (by decide)
  norm_num at hge
  exact hge

/-- Re-typed `6 × (2 + 2)` view of `testF6` for the Spend balance-prefix regression. -/
private def testF6_22 : Matrix (Fin 6) (Fin (2 + 2)) (ZMod 2) := testF6

private lemma testH6_mul_sub_testF6_22 :
    testH6 * testF6_22.submatrix (Function.Embedding.refl (Fin 6)) id = 0 :=
  testH6_mul_sub_testF6

/-- Strictly interior `(0, 1)` Spend-time `(t, r_lo)` prefix brute-force break (`1 / 2 ≤ advantage`)
and `2 ^ 2 * 6 = 24`-query bound via `crtSpendPrefixTest_isQueryBounded`,
`crtSpendPrefixTest_correct`, `crtSpendPrefixTest_wrong_t_le`, and
`crtSpendBalancePrefix_advantage_ge`. -/
example
    (L0 : Fin 6 → Fin (2 + 2) → ZMod 2) (active : Fin 6 → Bool)
    (maskInput : Fin 2 → Fin (2 + 2) → ZMod 2)
    (h5 : H5Query (Fin 2) 6 (2 + 2) → Fin 2 → ZMod 2) :
    let sub := Function.Embedding.refl (Fin 6)
    let t₀ : Fin 2 → ZMod 2 := ![0, 0]
    let t₁ : Fin 2 → ZMod 2 := ![1, 0]
    let rReal : Fin 2 → ZMod 2 := ![0, 1]
    let uP : Fin (2 + 2) → ZMod 2 := ![1, 1, 0, 0]
    let guesses := balancePrefixGuesses 2 2 t₀
    let tbl := honestCRTMaskTable (0 : Fin 2) L0 uP (packBalancePrefix t₀ rReal) active testF6_22
      maskInput h5
    let hAct : Fin 6 → Fin 2 → ZMod 2 := fun i => h5 ⟨0, sub i, tbl.activeLabel (sub i)⟩
    let g := crtSpendBalancePrefixGame sub testH6 (0 : Fin 2) L0 active testF6_22 maskInput t₀ t₁
      rReal
    ProbOracleComp.IsQueryBounded (crtSpendPrefixTest sub testH6 tbl hAct guesses) (4 * 6) ∧
      runOnHonestCRTTable sub (0 : Fin 2) L0 uP (packBalancePrefix t₀ rReal) active testF6_22
          maskInput h5 (fun tbl' hA' => crtSpendPrefixTest sub testH6 tbl' hA' guesses) =
        PMF.pure true ∧
      ((uniformOfFintype (H5Query (Fin 2) 6 (2 + 2) → Fin 2 → ZMod 2)).bind fun h =>
        (uniformOfFintype (Fin (2 + 2) → ZMod 2)).bind fun u =>
          runOnHonestCRTTable sub (0 : Fin 2) L0 u (packBalancePrefix t₁ rReal) active testF6_22
            maskInput h (fun tbl' hA' => crtSpendPrefixTest sub testH6 tbl' hA' guesses)) true ≤
        (1 / 2 : ℝ≥0∞) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage (g false) (g true) : ℝ) := by
  intro sub t₀ t₁ rReal uP guesses tbl hAct g
  have hne : t₀ ≠ t₁ := by
    dsimp [t₀, t₁]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq := crtSpendPrefixTest_isQueryBounded sub testH6 tbl hAct guesses
    rw [length_balancePrefixGuesses] at hq
    norm_num at hq
    exact hq
  · exact crtSpendPrefixTest_correct sub testH6 testF6_22 testH6_mul_sub_testF6_22
      (0 : Fin 2) L0 uP t₀ rReal active maskInput h5
  · have hle := crtSpendPrefixTest_wrong_t_le sub testH6 testH6_surjective
      (0 : Fin 2) L0 t₁ rReal active testF6_22 maskInput guesses
      (mem_balancePrefixGuesses_ne hne rReal)
    rw [length_balancePrefixGuesses] at hle
    refine hle.trans ?_
    norm_num
    rw [show (4 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 4 + (2 : ℝ≥0∞)⁻¹ ^ 4) * 2 =
        (2 : ℝ≥0∞) ^ 4 * (2 : ℝ≥0∞)⁻¹ ^ 4 by ring,
      ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  · have hge := crtSpendBalancePrefix_advantage_ge sub testH6 testF6_22 testH6_mul_sub_testF6_22
      testH6_surjective (0 : Fin 2) L0 active maskInput (t₀ := t₀) (t₁ := t₁) hne rReal
    norm_num at hge
    exact hge

/-- Witness-order repair (`r`-first): unqueried CRT mask views are identical across distinct
metadata (`rFirstCRTMaskView_eq`), while a witness-knowing distinguisher given `r` still achieves
advantage `≥ 15 / 16` (`rFirst_breaks_witnessKnowingZK`). -/
example
    (L0 : Fin 6 → Fin 4 → ZMod 2) (active : Fin 6 → Bool)
    (maskInputMeta : Bool → Fin 2 → Fin 4 → ZMod 2)
    (uPrefix r : Fin 4 → ZMod 2) :
    rFirstCRTMaskView (0 : Fin 2) L0 active testF6 maskInputMeta false =
        (uniformOfFintype (Fin 4 → ZMod 2)).bind (fun u =>
          rFirstDecoupledView (0 : Fin 2) (fun e => if active e then L0 e + u else L0 e)) ∧
      rFirstCRTMaskView (0 : Fin 2) L0 active testF6 maskInputMeta false =
        rFirstCRTMaskView (0 : Fin 2) L0 active testF6 maskInputMeta true ∧
      (15 / 16 : ℝ) ≤
        (Game.advantage
          (witnessKnowingRealGame (Function.Embedding.refl (Fin 6)) testH6 (0 : Fin 2) L0 uPrefix r
            active testF6 (maskInputMeta false))
          (witnessKnowingSimGame 2 (Function.Embedding.refl (Fin 6)) testH6 (0 : Fin 2) L0 uPrefix r
            active) : ℝ) := by
  refine ⟨rFirstCRTMaskView_eq_decoupled (0 : Fin 2) L0 active testF6 maskInputMeta false,
    rFirstCRTMaskView_eq (0 : Fin 2) L0 active testF6 maskInputMeta false true, ?_⟩
  have hge := rFirst_breaks_witnessKnowingZK (Function.Embedding.refl (Fin 6)) testH6 testF6
    testH6_mul_sub_testF6 testH6_surjective (0 : Fin 2) L0 uPrefix r active (maskInputMeta false)
  norm_num at hge
  exact hge

-- Strict-module `rfl` unfolding check for `@[expose]` CRT statement defs under ordinary `import`.
example
    (L0 : Fin 6 → Fin 4 → ZMod 2) (active : Fin 6 → Bool) (maskInput : Fin 2 → Fin 4 → ZMod 2)
    (h5 : H5Query (Fin 2) 6 4 → Fin 2 → ZMod 2) (uP wP : Fin 4 → ZMod 2)
    (mask : Fin 2) (e : Fin 6) :
    let sub := Function.Embedding.refl (Fin 6)
    let tbl := honestCRTMaskTable (0 : Fin 2) L0 uP wP active testF6 maskInput h5
    (tbl.dPrefix = wP + uP) ∧
      (candidateLabel tbl wP e = tbl.activeLabel e + tbl.dPrefix + wP) ∧
      (tbl.reconstruct h5 wP mask e =
        tbl.cmult mask e + h5 ⟨0, e, tbl.activeLabel e⟩ mask +
          h5 ⟨0, e, candidateLabel tbl wP e⟩ mask) ∧
      (runOnHonestCRTTable sub (0 : Fin 2) L0 uP wP active testF6 maskInput h5
          (fun t hA => crtPrefixTest sub testH6 t hA wP) =
        ProbComp.eval ((crtPrefixTest sub testH6 tbl
          (fun i => h5 ⟨0, sub i, tbl.activeLabel (sub i)⟩) wP).run fun q => pure (h5 q))) ∧
      (witnessKnowingRealGame sub testH6 (0 : Fin 2) L0 uP wP active testF6 maskInput =
        (uniformOfFintype (H5Query (Fin 2) 6 4 → Fin 2 → ZMod 2)).bind fun h =>
          runOnHonestCRTTable sub (0 : Fin 2) L0 uP wP active testF6 maskInput h
            (fun t hA => crtPrefixTest sub testH6 t hA wP)) ∧
      (witnessKnowingSimGame 2 sub testH6 (0 : Fin 2) L0 uP wP active =
        (uniformOfFintype (Fin 2 → Fin 6 → ZMod 2)).bind fun cmultSim =>
          (uniformOfFintype (Fin 4 → ZMod 2)).bind fun dSim =>
            (uniformOfFintype (H5Query (Fin 2) 6 4 → Fin 2 → ZMod 2)).bind fun h =>
              let actL : Fin 6 → Fin 4 → ZMod 2 := fun g => if active g then L0 g + uP else L0 g
              ProbComp.eval ((crtPrefixTest sub testH6 ⟨0, actL, dSim, cmultSim⟩
                (fun i => h ⟨0, sub i, actL (sub i)⟩) wP).run fun q => pure (h q))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.AnonymousTokenUnlinkability

end AnonymousTokenUnlinkabilitySection

/-! ## AnonymousTokenROBridge -/

section AnonymousTokenROBridgeSection

namespace CslibFrontierTests.Crypto.AnonymousTokenROBridge

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open Cslib.OracleComp (IsCostBounded)
open scoped ENNReal NNReal

/-- Projection relation `w 0 = stmt` on 2-bit witnesses. -/
private def toyRel (stmt : Bool) (w : BitString 2) : Bool :=
  decide (w 0 = stmt)

/-- Linear MAC pre-message: prover's bit-0 keys `pCols j 0` per VOLE tree depth `j : Fin d`. -/
private def toyMkPreMsg {d rowLen : ℕ} [NeZero rowLen] (pCols : Fin d → BitString rowLen)
    (_ _ : BitString rowLen) : Fin d → Bool :=
  fun j => pCols j 0

/-- Linear VOLE check: verifies `qCols j 0 ^^ (Δ_j && dCorr 0) = preMsg j ^^ (Δ_j && stmt)` for
every `j : Fin d`. -/
private def toyCheckRel {d rowLen : ℕ} [NeZero rowLen] (stmt : Bool)
    (qCols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : Fin d → Bool) (delta : Fin (2 ^ d)) : Bool :=
  decide (∀ j : Fin d,
    xor (qCols j 0) ((BitString.equivFin d).symm delta j && dCorr 0) =
      xor (preMsg j) ((BitString.equivFin d).symm delta j && stmt))

private theorem xor_mac_bit_eq (p b u s : Bool) :
    xor (xor p (b && u)) (b && xor s u) = xor p (b && s) := by
  cases p <;> cases b <;> cases u <;> cases s <;> decide

private theorem bit_eq_of_xor_mac_neq {p q b u d0 s : Bool}
    (hneq : xor d0 u ≠ s)
    (heq : xor (xor q (b && u)) (b && d0) = xor p (b && s)) :
    b = xor p q := by
  cases p <;> cases q <;> cases b <;> cases u <;> cases d0 <;> cases s <;> simp_all

private theorem toyCheckRel_complete {d rowLen : ℕ} [NeZero rowLen] (stmt : Bool)
    (w : BitString rowLen) (hw : w 0 = stmt) (pCols : Fin d → BitString rowLen)
    (u : BitString rowLen) (delta : Fin (2 ^ d)) :
    toyCheckRel stmt
      (fun j => pCols j + fun k => (BitString.equivFin d).symm delta j * u k)
      (w + u) (toyMkPreMsg pCols u (w + u)) delta = true := by
  unfold toyCheckRel toyMkPreMsg
  refine decide_eq_true fun j => ?_
  simpa [Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and, hw] using
    xor_mac_bit_eq (pCols j 0) ((BitString.equivFin d).symm delta j) (u 0) stmt

private theorem toyCheckRel_sound_error {d rowLen : ℕ} [NeZero rowLen]
    (decWit : BitString rowLen → BitString 2)
    (hdec0 : ∀ x, decWit x 0 = x 0) :
    VOLEITHSoundnessError (d := d) (rowLen := rowLen) decWit id toyRel toyCheckRel
      ((1 : ℝ≥0) / (2 ^ d : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hfalse
  let pCols := (FAEST.convertExpandedRows d rows).columns
  let u := (FAEST.convertExpandedRows d rows).u
  let delta₀ : Fin (2 ^ d) := BitString.equivFin d fun j => xor (preMsg j) (pCols j 0)
  have hneq0 : xor (dCorr 0) (u 0) ≠ stmt := by
    simp only [toyRel, hdec0, Pi.add_apply, Bool.add_eq_xor, decide_eq_false_iff_not] at hfalse
    exact hfalse
  have hsub :
      {delta : Fin (2 ^ d) |
        toyCheckRel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns
          dCorr preMsg delta = true} ⊆ {delta₀} := by
    intro delta hmem
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hmem ⊢
    simp only [toyCheckRel, decide_eq_true_eq] at hmem
    apply (BitString.equivFin d).symm.injective
    funext j
    have hj := hmem j
    have hcorr := FAEST.convertExpandedRows_correlation rows delta j
    have hj0 : (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns j 0 =
        xor (pCols j 0) ((BitString.equivFin d).symm delta j && u 0) := by
      have h0 := congrFun hcorr 0
      simpa [pCols, u, Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and] using h0
    rw [hj0] at hj
    have hbit := bit_eq_of_xor_mac_neq hneq0 hj
    change (BitString.equivFin d).symm delta j =
      (BitString.equivFin d).symm (BitString.equivFin d fun j => xor (preMsg j) (pCols j 0)) j
    rw [Equiv.symm_apply_apply]
    exact hbit
  calc
    (PMF.uniformOfFintype (Fin (2 ^ d))).toOuterMeasure
        {delta : Fin (2 ^ d) |
          toyCheckRel stmt
            (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns
            dCorr preMsg delta = true}
      ≤ (PMF.uniformOfFintype (Fin (2 ^ d))).toOuterMeasure {delta₀} :=
          MeasureTheory.OuterMeasure.mono _ hsub
    _ = (((1 : ℝ≥0) / (2 ^ d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
          simp [PMF.uniformOfFintype_apply, Fintype.card_fin]

private theorem voleithKSBound_lt_one_of {d comLen Q_leaf Q_FS k num e : ℕ} {ε_rel : ℝ≥0}
    (hk : Q_leaf * (Q_leaf + 2 ^ d * Q_FS) ≤ 2 ^ k) (hcomp : k + 2 ≤ comLen)
    (h2 : Q_FS * num * 4 < 3 * 2 ^ e) (hε : ε_rel = (num : ℝ≥0) / (2 ^ e : ℝ≥0)) :
    (voleithKSBound d comLen Q_leaf Q_FS ε_rel : ℝ≥0∞) < 1 := by
  rw [ENNReal.coe_lt_one_iff]
  subst hε
  unfold voleithKSBound
  have hc : 2 ≤ comLen := by omega
  have h1 : Q_leaf * (Q_leaf + 2 ^ d * Q_FS) ≤ 2 ^ (comLen - 2) :=
    hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : (2 ^ comLen : ℝ≥0) = 4 * ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
    have hnat : 2 ^ comLen = 4 * 2 ^ (comLen - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hc]
    have hcast : ((2 ^ comLen : ℕ) : ℝ≥0) = 4 * ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
      exact_mod_cast hnat
    simpa [Nat.cast_pow] using hcast
  have hnum : ((Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0))) /
      (2 ^ comLen : ℝ≥0) ≤ 1 / 4 := by
    rw [hpow, div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (pow_pos (by decide) _)))]
    have hc1 : (Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0)) ≤
        ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
      have h1' : ((Q_leaf * (Q_leaf + 2 ^ d * Q_FS) : ℕ) : ℝ≥0) ≤
          ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := by
        exact_mod_cast h1
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h1'
    calc
      (Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0))
        ≤ ((2 ^ (comLen - 2) : ℕ) : ℝ≥0) := hc1
      _ = (1 / 4 : ℝ≥0) * (4 * ((2 ^ (comLen - 2) : ℕ) : ℝ≥0)) := by ring
  have hfs : (Q_FS : ℝ≥0) * ((num : ℝ≥0) / (2 ^ e : ℝ≥0)) < 3 / 4 := by
    have hden_pos : (0 : ℝ≥0) < (2 ^ e : ℝ≥0) := pow_pos (by norm_num) _
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    have hcast : ((Q_FS * num * 4 : ℕ) : ℝ≥0) < ((3 * 2 ^ e : ℕ) : ℝ≥0) := by exact_mod_cast h2
    have hlt4 : (Q_FS : ℝ≥0) * (num : ℝ≥0) * 4 < (3 : ℝ≥0) * (2 ^ e : ℝ≥0) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    have h4 : (0 : ℝ≥0) < 4 := by norm_num
    calc
      (Q_FS : ℝ≥0) * (num : ℝ≥0)
        = ((Q_FS : ℝ≥0) * (num : ℝ≥0) * 4) / 4 := by ring
      _ < ((3 : ℝ≥0) * (2 ^ e : ℝ≥0)) / 4 := div_lt_div_of_pos_right hlt4 h4
      _ = 3 / 4 * (2 ^ e : ℝ≥0) := by ring
  calc
    ((Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0))) / (2 ^ comLen : ℝ≥0) +
        (Q_FS : ℝ≥0) * ((num : ℝ≥0) / (2 ^ e : ℝ≥0))
      < (1 / 4 : ℝ≥0) + 3 / 4 := add_lt_add_of_le_of_lt hnum hfs
    _ = 1 := by norm_num


/-- Deterministic toy signature scheme certifying `Bool` targets by equality. -/
private def toySig : Signature.Scheme Unit Unit Bool Bool where
  keyGen := pure ((), ())
  sign _ t := pure t
  verify _ t sig := decide (t = sig)

private def tokTarget (_ : Bool) (o : BitString 2) : Bool := o 0

private def tokCheckRel {d : ℕ} (stmt : Bool × Bool) :
    (Fin d → BitString 2) → BitString 2 → (Fin d → Bool) → Fin (2 ^ d) → Bool :=
  toyCheckRel stmt.2

private theorem tokCheckRel_sound_error {d : ℕ} :
    VOLEITHSoundnessError (d := d) (rowLen := 2) (id : BitString 2 → BitString 2)
      id (romTokenRel tokTarget) tokCheckRel ((1 : ℝ≥0) / (2 ^ d : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hfalse
  simp only [romTokenRel, tokTarget] at hfalse
  have hfalse' : toyRel stmt.2 (dCorr + (FAEST.convertExpandedRows d rows).u) = false := hfalse
  exact toyCheckRel_sound_error (d := d) (rowLen := 2) id (fun _ => rfl) stmt.2 rows dCorr preMsg
    hfalse'

/-- Concrete `AnonymousToken.Basic` unextracted ROM adversary making `1` signing query, `8` `H_leaf`
queries, and `1` `H_FS` query. -/
private def toyROMTokenAdversary :
    Unit → ProbOracleComp
      (ROMTokenSpec Bool Bool 3 2 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool) (Fin (2 ^ 3)) Bool)
      (Token Bool (BitString 2) Bool) := fun _ => do
  let prf ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftRight
      (spec₁ := ROMTokenSignSpec Bool Bool 3 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool) Bool)
      (voleithProveLeafFS (id : BitString 2 → BitString 2) id id toyMkPreMsg
        0 (1 : ℕ) (fun _ => 0) (false, true) (fun _ => true)))
  let _ ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftLeft
      (spec₂ := VOLEITHROSpec 3 2 128 2 (Bool × Bool) (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)
        (Fin (2 ^ 3)))
      (OracleComp.query (⟨false, true, prf⟩ : ROMTokenRequest Bool Bool 3 128 2 (Fin (2 ^ 3)) ℕ
        (Fin 3 → Bool))))
  return ⟨⟨false, fun _ => true⟩, true⟩

private theorem toyROMTokenAdversary_req_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (toyROMTokenAdversary pk) 1 := by
  unfold toyROMTokenAdversary
  change IsCostBounded _ _ (0 + (1 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
    (fun _ => le_rfl)).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
    (IsCostBounded.liftLeft (cost₁ := fun _ => 1) (cost := Sum.elim (fun _ => 1) (fun _ => 0))
      (IsCostBounded.query _) fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMTokenAdversary_leaf_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      (toyROMTokenAdversary pk) 8 := by
  unfold toyROMTokenAdversary
  change IsCostBounded _ _ (2 ^ 3 + (0 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight
      (isCostBounded_leaf_voleithProveLeafFS id id id toyMkPreMsg 0 (1 : ℕ) (fun _ => 0)
        (false, true) (fun _ => true))
      fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMTokenAdversary_fs_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
      (toyROMTokenAdversary pk) 1 := by
  unfold toyROMTokenAdversary
  change IsCostBounded _ _ (1 + (0 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight
      (isCostBounded_fs_voleithProveLeafFS id id id toyMkPreMsg 0 (1 : ℕ) (fun _ => 0)
        (false, true) (fun _ => true))
      fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

/-- Straight-line extracted forger preserves the `1`-signing-query bound. -/
example (pk : Unit) :
    (extractedForgerOfROM (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
      id id id tokCheckRel toyROMTokenAdversary pk).IsQueryBounded 1 :=
  extractedForgerOfROM_isQueryBounded id id id tokCheckRel toyROMTokenAdversary
    toyROMTokenAdversary_req_bound pk

/-- Concrete `AnonymousToken.Basic` ROM-to-extracted and end-to-end EUF-CMA + binding +
straight-line extraction reductions with `voleithKSBound < 1`. -/
example :
    (romUnextractedTokenExperiment id id tokCheckRel toySig tokTarget
        toyROMTokenAdversary).succProbability ≤
      (toySig.eufCmaExperiment (targetForger tokTarget
          (extractedForgerOfROM id id id tokCheckRel toyROMTokenAdversary))).succProbability +
        (bindingExperiment toySig tokTarget
          (extractedForgerOfROM id id id tokCheckRel toyROMTokenAdversary)).succProbability +
        voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) ∧
    (voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) : ℝ≥0∞) <
      1 := by
  refine ⟨unextractedTokenExperiment_succProbability_le id id id toySig tokTarget tokCheckRel
    tokCheckRel_sound_error toyROMTokenAdversary toyROMTokenAdversary_req_bound
    toyROMTokenAdversary_leaf_bound toyROMTokenAdversary_fs_bound, ?_⟩
  exact voleithKSBound_lt_one_of (d := 3) (comLen := 128) (Q_leaf := 8 + 1 * (2 ^ 3 - 1))
    (Q_FS := 1 + 1) (k := 10) (num := 1) (e := 3) (ε_rel := (1 : ℝ≥0) / (2 ^ 3 : ℝ≥0))
    (by decide) (by decide) (by decide) (by simp)

example :
    (romUnextractedTokenExperiment id id tokCheckRel toySig tokTarget
        toyROMTokenAdversary).succProbability ≤
      (extractedExperiment toySig tokTarget
        (extractedForgerOfROM id id id tokCheckRel toyROMTokenAdversary)).succProbability +
        voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) :=
  unextractedTokenExperiment_succProbability_le_extracted id id id toySig tokTarget tokCheckRel
    tokCheckRel_sound_error toyROMTokenAdversary toyROMTokenAdversary_req_bound
    toyROMTokenAdversary_leaf_bound toyROMTokenAdversary_fs_bound

/-- Positive-probability (`= 1`) forging adversary on `AnonymousToken.Basic`: obtains a valid
signature on `false` via VOLEitH proof verification on `message = false`, then outputs a valid
forged token on `message = true` exploiting the target collision `tokTarget true 0 = false`. -/
private def toyROMTokenForgingAdversary :
    Unit → ProbOracleComp
      (ROMTokenSpec Bool Bool 3 2 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool) (Fin (2 ^ 3)) Bool)
      (Token Bool (BitString 2) Bool) := fun _ => do
  let prf ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftRight
      (spec₁ := ROMTokenSignSpec Bool Bool 3 128 2 (Fin (2 ^ 3)) ℕ (Fin 3 → Bool) Bool)
      (voleithProveLeafFS (id : BitString 2 → BitString 2) id id toyMkPreMsg
        0 (1 : ℕ) (fun _ => 0) (false, false) (fun _ => false)))
  let msig ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftLeft
      (spec₂ := VOLEITHROSpec 3 2 128 2 (Bool × Bool) (Fin (2 ^ 3)) ℕ (Fin 3 → Bool)
        (Fin (2 ^ 3)))
      (OracleComp.query (⟨false, false, prf⟩ : ROMTokenRequest Bool Bool 3 128 2 (Fin (2 ^ 3)) ℕ
        (Fin 3 → Bool))))
  return ⟨⟨true, fun _ => false⟩, msig.getD true⟩

private theorem toyROMTokenForgingAdversary_req_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (toyROMTokenForgingAdversary pk) 1 := by
  unfold toyROMTokenForgingAdversary
  change IsCostBounded _ _ (0 + (1 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
    (fun _ => le_rfl)).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
    (IsCostBounded.liftLeft (cost₁ := fun _ => 1) (cost := Sum.elim (fun _ => 1) (fun _ => 0))
      (IsCostBounded.query _) fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMTokenForgingAdversary_leaf_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      (toyROMTokenForgingAdversary pk) 8 := by
  unfold toyROMTokenForgingAdversary
  change IsCostBounded _ _ (2 ^ 3 + (0 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight
      (isCostBounded_leaf_voleithProveLeafFS id id id toyMkPreMsg 0 (1 : ℕ) (fun _ => 0)
        (false, false) (fun _ => false))
      fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMTokenForgingAdversary_fs_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
      (toyROMTokenForgingAdversary pk) 1 := by
  unfold toyROMTokenForgingAdversary
  change IsCostBounded _ _ (1 + (0 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight
      (isCostBounded_fs_voleithProveLeafFS id id id toyMkPreMsg 0 (1 : ℕ) (fun _ => 0)
        (false, false) (fun _ => false))
      fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMTokenForgingAdversary_succ :
    (romUnextractedTokenExperiment id id tokCheckRel toySig tokTarget
      toyROMTokenForgingAdversary).succProbability = 1 := by
  have heval :
      ProbComp.eval (romUnextractedTokenExperiment id id tokCheckRel toySig tokTarget
        toyROMTokenForgingAdversary) = PMF.pure true := by
    simp only [romUnextractedTokenExperiment, runROMUnextractedToken,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.eval_runState, verifyGatedHandlerProg_eval,
      show ProbComp.eval toySig.keyGen = PMF.pure ((), ()) from by simp [toySig]]
    rw [PMF.map_eq_pure_iff]
    rintro run hmem
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨tok_out, roEnd, msgsEnd⟩, hmem, hmk⟩ := hmem
    rw [PMF.mem_support_pure_iff] at hmk
    subst hmk
    unfold toyROMTokenForgingAdversary at hmem
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨prf, roSt₁, msgs₁⟩, hprove_mem, hrest⟩ := hmem
    rw [runWith_verifyGatedHandler_liftRight, PMF.mem_support_map_iff] at hprove_mem
    obtain ⟨⟨prf', roSt₁'⟩, hprove', hpair⟩ := hprove_mem
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    obtain ⟨hver, _, _⟩ := voleithProveLeafFS_verify_of_fresh (id : BitString 2 → BitString 2)
      id id toyMkPreMsg tokCheckRel 0 (1 : ℕ) (fun _ => 0) (false, false) (fun _ => false)
      (fun pCols u delta => toyCheckRel_complete false _ rfl pCols u delta)
      ([], []) (by simp) (by simp) hprove'
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith,
      OracleComp.runWith_sumHandler_liftRight, OracleComp.runWith_eq_run_interpret,
      OracleComp.liftLeft_query, OracleComp.run_interpret_query] at hrest
    simp only [verifyGatedHandler, ROMTokenRequest.stmt] at hrest
    rw [hver] at hrest
    simp only [PMF.pure_bind, ↓reduceIte, romTokenAcceptReal, toySig,
      ProbComp.eval_freeMMap, ProbComp.eval_pure, PMF.pure_map,
      ProbOracleComp.runWith_pure] at hrest
    change _ ∈ (PMF.pure _).support at hrest
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
    obtain ⟨rfl, rfl, rfl⟩ := hrest
    dsimp only
    decide
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Non-vacuous probability-`1` reduction check on `AnonymousToken.Basic`: `1 ≤ eufCma + binding +
voleithKSBound` with `voleithKSBound < 1`. -/
example :
    1 ≤
      (toySig.eufCmaExperiment (targetForger tokTarget
          (extractedForgerOfROM id id id tokCheckRel
            toyROMTokenForgingAdversary))).succProbability +
        (bindingExperiment toySig tokTarget
          (extractedForgerOfROM id id id tokCheckRel toyROMTokenForgingAdversary)).succProbability +
        voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) ∧
    (voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) : ℝ≥0∞) <
      1 := by
  refine ⟨?_, ?_⟩
  · simpa only [toyROMTokenForgingAdversary_succ] using
      unextractedTokenExperiment_succProbability_le id id id toySig tokTarget tokCheckRel
        tokCheckRel_sound_error toyROMTokenForgingAdversary
        toyROMTokenForgingAdversary_req_bound toyROMTokenForgingAdversary_leaf_bound
        toyROMTokenForgingAdversary_fs_bound
  · exact voleithKSBound_lt_one_of (d := 3) (comLen := 128) (Q_leaf := 8 + 1 * (2 ^ 3 - 1))
      (Q_FS := 1 + 1) (k := 10) (num := 1) (e := 3) (ε_rel := (1 : ℝ≥0) / (2 ^ 3 : ℝ≥0))
      (by decide) (by decide) (by decide) (by simp)

/-- Generic VOLE-MAC check compiler turning any decidable `Rel` into a `1 / 2 ^ d`-sound
check predicate over `FAEST.convertExpandedRows`. -/
private abbrev macPreMsg (d rowLen : ℕ) :=
  (Fin d → BitString rowLen) × BitString rowLen

private def macCheckRel {d rowLen : ℕ} {Stmt Wit : Type}
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool)
    (stmt : Stmt) (qCols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : macPreMsg d rowLen) (delta : Fin (2 ^ d)) : Bool :=
  Rel stmt (decWit preMsg.2) &&
    decide (∀ (j : Fin d) (k : Fin rowLen),
      xor (qCols j k) ((BitString.equivFin d).symm delta j && dCorr k) =
        xor (preMsg.1 j k) ((BitString.equivFin d).symm delta j && preMsg.2 k))

private theorem macCheckRel_sound_error {d rowLen : ℕ} {Stmt Wit : Type}
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool) :
    VOLEITHSoundnessError (d := d) (rowLen := rowLen) decWit id Rel
      (macCheckRel decWit Rel) ((1 : ℝ≥0) / (2 ^ d : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hfalse
  let pCols := (FAEST.convertExpandedRows d rows).columns
  let u := (FAEST.convertExpandedRows d rows).u
  by_cases hclaim : Rel stmt (decWit preMsg.2) = false
  · have hemp :
        {delta : Fin (2 ^ d) |
          macCheckRel decWit Rel stmt
            (FAEST.convertExpandedRows d (FAEST.verifierRows rows (id delta))).columns
            dCorr preMsg delta = true} = ∅ := by
      ext delta
      simp [macCheckRel, hclaim]
    rw [hemp]
    simp
  · have hclaim_t : Rel stmt (decWit preMsg.2) = true := Bool.eq_true_of_not_eq_false hclaim
    have hvec_ne : dCorr + u ≠ preMsg.2 := by
      intro heq
      rw [heq] at hfalse
      exact absurd hfalse (by simp [hclaim_t])
    have hk : ∃ k : Fin rowLen, xor (dCorr k) (u k) ≠ preMsg.2 k := by
      by_contra hall
      apply hvec_ne
      funext k
      by_contra hnk
      exact hall ⟨k, by simpa [Pi.add_apply, Bool.add_eq_xor] using hnk⟩
    obtain ⟨k₀, hk₀⟩ := hk
    let delta₀ : Fin (2 ^ d) := BitString.equivFin d fun j => xor (preMsg.1 j k₀) (pCols j k₀)
    have hsub :
        {delta : Fin (2 ^ d) |
          macCheckRel decWit Rel stmt
            (FAEST.convertExpandedRows d (FAEST.verifierRows rows (id delta))).columns
            dCorr preMsg delta = true} ⊆ {delta₀} := by
      intro delta hmem
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hmem ⊢
      simp only [macCheckRel, Bool.and_eq_true, decide_eq_true_eq] at hmem
      apply (BitString.equivFin d).symm.injective
      funext j
      have hj := hmem.2 j k₀
      have hcorr := FAEST.convertExpandedRows_correlation rows delta j
      have hjk₀ : (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns j k₀ =
          xor (pCols j k₀) ((BitString.equivFin d).symm delta j && u k₀) := by
        simpa [pCols, u, Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and] using congrFun hcorr k₀
      simp only [id_eq] at hj
      rw [hjk₀] at hj
      have hbit := bit_eq_of_xor_mac_neq hk₀ hj
      change (BitString.equivFin d).symm delta j =
        (BitString.equivFin d).symm (BitString.equivFin d fun j =>
          xor (preMsg.1 j k₀) (pCols j k₀)) j
      rw [Equiv.symm_apply_apply]
      exact hbit
    calc
      (PMF.uniformOfFintype (Fin (2 ^ d))).toOuterMeasure
          {delta : Fin (2 ^ d) |
            macCheckRel decWit Rel stmt
              (FAEST.convertExpandedRows d (FAEST.verifierRows rows (id delta))).columns
              dCorr preMsg delta = true}
        ≤ (PMF.uniformOfFintype (Fin (2 ^ d))).toOuterMeasure {delta₀} :=
            MeasureTheory.OuterMeasure.mono _ hsub
      _ = (((1 : ℝ≥0) / (2 ^ d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
            simp [PMF.uniformOfFintype_apply, Fintype.card_fin]

private theorem xor_add_self {n : ℕ} (w u : BitString n) : w + u + u = w := by
  funext k
  simp only [Pi.add_apply, Bool.add_eq_xor]
  cases w k <;> cases u k <;> decide

private theorem macCheckRel_complete {d rowLen : ℕ} {Stmt Wit : Type}
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool)
    (stmt : Stmt) (w : BitString rowLen) (hw : Rel stmt (decWit w) = true)
    (pCols : Fin d → BitString rowLen) (u : BitString rowLen) (delta : Fin (2 ^ d)) :
    macCheckRel decWit Rel stmt
      (fun j => pCols j + fun k => (BitString.equivFin d).symm delta j * u k)
      (w + u) (pCols, w + u + u) delta = true := by
  simp only [macCheckRel, xor_add_self, hw, Bool.true_and, decide_eq_true_eq]
  intro j k
  simpa [Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and] using
    xor_mac_bit_eq (pCols j k) ((BitString.equivFin d).symm delta j) (u k) (w k)

private def consTestComNat (nf ctx : Bool) (amt : ℕ) (_op : Bool) : Bool × Bool × ℕ :=
  (nf, ctx, amt)

private def consTestComScheme :
    Crypto.Commitment.Scheme Unit (Bool × Bool × ℕ) (Bool × Bool × ℕ) Bool where
  keyGen := pure ()
  commit _ := fun ⟨nf, ctx, t⟩ => pure (consTestComNat nf ctx t false, false)
  verify _ := fun ⟨nf, ctx, t⟩ c o => decide (consTestComNat nf ctx t o = c)
  nontrivial_msg := ⟨(false, false, 0), (false, false, 1), by decide⟩

private def consTestSig :
    Signature.Scheme Unit Unit ((Bool × Bool × ℕ) × ℕ) ((Bool × Bool × ℕ) × ℕ) where
  keyGen := pure ((), ())
  sign _ m := pure m
  verify _ m sig := decide (m = sig)

/-- Witness decoder supporting both `.issue` (`x 0 = false`) and `.spend` (`x 0 = true`). -/
private def consDualDecWit (x : BitString 2) :
    ROMConservationWitness Bool Bool ((Bool × Bool × ℕ) × ℕ) :=
  if x 0 then
    .spend ⟨5, false, 0, ((false, false, if x 1 then 5 else 0), 0), true, 0, false⟩
  else
    .issue ⟨x 1, false⟩

private def consIssueQ5 : ROMConservationQuery Bool Bool (Bool × Bool × ℕ) :=
  .issue ⟨false, 5, (false, false, 5)⟩

private def consSpendQ5 : ROMConservationQuery Bool Bool (Bool × Bool × ℕ) :=
  .spend ⟨false, false, 5, 0, (true, false, 0)⟩

/-- Direct `.issue`, `.spend`, nullifier-replay rejection, and non-overspending check on
`consDualDecWit` and `romAcceptQuery`. -/
example :
    romConservationRel consTestComNat Prod.mk consTestSig ⟨(), consIssueQ5⟩
        (consDualDecWit fun _ => false) = true ∧
    romConservationRel consTestComNat Prod.mk consTestSig ⟨(), consSpendQ5⟩
        (consDualDecWit fun _ => true) = true ∧
    romAcceptQuery [consIssueQ5] consSpendQ5 = true ∧
    romAcceptQuery [consIssueQ5, consSpendQ5] consSpendQ5 = false ∧
    romIssuedAmount [consIssueQ5, consSpendQ5] false = 5 ∧
    romSpentDebit [consIssueQ5, consSpendQ5] false = 5 := by
  decide

private def consMkPreMsg (pCols : Fin 3 → BitString 2) (u dCorr : BitString 2) :
    macPreMsg 3 2 :=
  (pCols, dCorr + u)

private def consIssueQ1 : ROMConservationQuery Bool Bool (Bool × Bool × ℕ) :=
  .issue ⟨false, 1, (false, false, 1)⟩

private def consIssueStmt1 : ROMConservationStmt Unit Bool Bool (Bool × Bool × ℕ) :=
  ⟨(), consIssueQ1⟩

private noncomputable def toyROMConsAdversary :
    Unit → ProbOracleComp (ROMConservationSpec Bool Bool (Bool × Bool × ℕ) 3 2 128 2 Unit
      (Fin (2 ^ 3)) ℕ (macPreMsg 3 2) (Fin (2 ^ 3)) ((Bool × Bool × ℕ) × ℕ)) Bool := fun _ => do
  let prf ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftRight
      (spec₁ := ROMConservationIssuerSpec Bool Bool (Bool × Bool × ℕ) 3 128 2 (Fin (2 ^ 3)) ℕ
        (macPreMsg 3 2) ((Bool × Bool × ℕ) × ℕ))
      (voleithProveLeafFS (id : BitString 2 → BitString 2) id id consMkPreMsg 0 (1 : ℕ)
        (fun _ => 0) consIssueStmt1 (fun _ => false)))
  let _ ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftLeft
      (spec₂ := VOLEITHROSpec 3 2 128 2
        (ROMConservationStmt Unit Bool Bool (Bool × Bool × ℕ)) (Fin (2 ^ 3)) ℕ (macPreMsg 3 2)
        (Fin (2 ^ 3)))
      (OracleComp.query ⟨consIssueQ1, prf⟩))
  return false

private theorem toyROMConsAdversary_req_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (toyROMConsAdversary pk) 1 := by
  unfold toyROMConsAdversary
  change IsCostBounded _ _ (0 + (1 + 0))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
    (fun _ => le_rfl)).bind fun _ => ?_
  exact (IsCostBounded.liftRight
    (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
    (IsCostBounded.liftLeft (cost₁ := fun _ => 1) (cost := Sum.elim (fun _ => 1) (fun _ => 0))
      (IsCostBounded.query _) fun _ => le_rfl)
    fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMConsAdversary_leaf_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      (toyROMConsAdversary pk) 8 := by
  unfold toyROMConsAdversary
  change IsCostBounded _ _ (2 ^ 3 + (0 + 0))
  refine IsCostBounded.bind ?_ fun _ => ?_
  · exact IsCostBounded.liftRight
      (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      (IsCostBounded.liftRight (cost := Sum.elim (fun _ => 0) voleithLeafCost)
        (isCostBounded_leaf_voleithProveLeafFS (id : BitString 2 → BitString 2) id id
          consMkPreMsg 0 (1 : ℕ) (fun _ => 0) consIssueStmt1 (fun _ => false))
        fun _ => le_rfl)
      fun _ => le_rfl
  · exact (IsCostBounded.liftRight
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
      fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

private theorem toyROMConsAdversary_fs_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
      (toyROMConsAdversary pk) 1 := by
  unfold toyROMConsAdversary
  change IsCostBounded _ _ (1 + (0 + 0))
  refine IsCostBounded.bind ?_ fun _ => ?_
  · exact IsCostBounded.liftRight
      (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
      (IsCostBounded.liftRight (cost := Sum.elim (fun _ => 0) voleithFSCost)
        (isCostBounded_fs_voleithProveLeafFS (id : BitString 2 → BitString 2) id id
          consMkPreMsg 0 (1 : ℕ) (fun _ => 0) consIssueStmt1 (fun _ => false))
        fun _ => le_rfl)
      fun _ => le_rfl
  · exact (IsCostBounded.liftRight
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
      fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0

/-- Extracted conservation adversary preserves the `1`-query bound. -/
example (pk : Unit) :
    (extractedAdversaryOfROM (d := 3) (sdLen := 2) (comLen := 128) (rowLen := 2)
      id consDualDecWit id
      (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
      toyROMConsAdversary pk).IsQueryBounded 1 :=
  extractedAdversaryOfROM_isQueryBounded id consDualDecWit id
    (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
    toyROMConsAdversary toyROMConsAdversary_req_bound pk

/-- Concrete `AnonymousToken.Conservation` ROM-to-extracted and end-to-end EUF-CMA + commitment
binding + straight-line extraction reductions using `consTestComScheme`. -/
example :
    (romUnextractedConservationExperiment id id Prod.mk
        (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
        consTestSig toyROMConsAdversary).succProbability ≤
      (Conservation.extractedConservationExperiment consTestComNat Prod.mk consTestSig
        (extractedAdversaryOfROM id consDualDecWit id
          (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
          toyROMConsAdversary)).succProbability +
        voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) :=
  unextractedConservationExperiment_succProbability_le_extracted id consDualDecWit id consTestComNat
    Prod.mk consTestSig
    (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
    (macCheckRel_sound_error consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
    toyROMConsAdversary toyROMConsAdversary_req_bound toyROMConsAdversary_leaf_bound
    toyROMConsAdversary_fs_bound

example :
    (romUnextractedConservationExperiment id id Prod.mk
        (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
        consTestSig toyROMConsAdversary).succProbability ≤
      (consTestSig.eufCmaExperiment (targetForger (Credit.target consTestComNat Prod.mk)
          (Conservation.noteForger consTestComNat Prod.mk consTestSig
            (extractedAdversaryOfROM id consDualDecWit id
              (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
              toyROMConsAdversary)))).succProbability +
        (consTestComScheme.bindingExperiment
          (Conservation.commitmentBindingReduction consTestComNat consTestSig
            (extractedAdversaryOfROM id consDualDecWit id
              (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
              toyROMConsAdversary))).succProbability +
        voleithKSBound 3 128 (8 + 1 * (2 ^ 3 - 1)) (1 + 1) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) :=
  unextractedConservationExperiment_succProbability_le_prod_mk id consDualDecWit id consTestComNat
    consTestComScheme (fun _ _ _ _ _ _ => rfl) consTestSig
    (macCheckRel consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
    (macCheckRel_sound_error consDualDecWit (romConservationRel consTestComNat Prod.mk consTestSig))
    toyROMConsAdversary toyROMConsAdversary_req_bound toyROMConsAdversary_leaf_bound
    toyROMConsAdversary_fs_bound

/-- Colliding commitment ignoring balance amounts (`(nf, ctx, 0)`), enabling overspending in the
unextracted ROM game when `issue 1` and `spend 5` share `(false, false, 0)`. -/
private def consCollidingCom (nf ctx : Bool) (_amt : ℕ) (_op : Bool) : Bool × Bool × ℕ :=
  (nf, ctx, 0)

private def consCollidingComScheme :
    Crypto.Commitment.Scheme Unit (Bool × Bool × ℕ) (Bool × Bool × ℕ) Bool where
  keyGen := pure ()
  commit _ := fun ⟨nf, ctx, t⟩ => pure (consCollidingCom nf ctx t false, false)
  verify _ := fun ⟨nf, ctx, t⟩ c o => decide (consCollidingCom nf ctx t o = c)
  nontrivial_msg := ⟨(false, false, 0), (false, false, 1), by decide⟩

private def consCollidingIssueQ : ROMConservationQuery Bool Bool (Bool × Bool × ℕ) :=
  .issue ⟨false, 1, (false, false, 0)⟩

private def consCollidingSpendQ : ROMConservationQuery Bool Bool (Bool × Bool × ℕ) :=
  .spend ⟨false, false, 5, 0, (true, false, 0)⟩

private def consCollidingIssueStmt : ROMConservationStmt Unit Bool Bool (Bool × Bool × ℕ) :=
  ⟨(), consCollidingIssueQ⟩

private def consCollidingSpendStmt : ROMConservationStmt Unit Bool Bool (Bool × Bool × ℕ) :=
  ⟨(), consCollidingSpendQ⟩

/-- Positive-probability (`= 1`) unextracted ROM conservation adversary: issues `amount = 1` at
`iv = 1`, verifies the issued certificate `((false, false, 0), 0)`, and spends `debit = 5` at
`iv = 2` against `consCollidingCom` (`1 + 0 < 5`). -/
private noncomputable def toyROMConsOverspendAdversary :
    Unit → ProbOracleComp (ROMConservationSpec Bool Bool (Bool × Bool × ℕ) 3 2 128 2 Unit
      (Fin (2 ^ 3)) ℕ (macPreMsg 3 2) (Fin (2 ^ 3)) ((Bool × Bool × ℕ) × ℕ)) Bool := fun _ => do
  let prf₁ ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftRight
      (spec₁ := ROMConservationIssuerSpec Bool Bool (Bool × Bool × ℕ) 3 128 2 (Fin (2 ^ 3)) ℕ
        (macPreMsg 3 2) ((Bool × Bool × ℕ) × ℕ))
      (voleithProveLeafFS (id : BitString 2 → BitString 2) id id consMkPreMsg 0 (1 : ℕ)
        (fun _ => 0) consCollidingIssueStmt (fun _ => false)))
  let msig₁ ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftLeft
      (spec₂ := VOLEITHROSpec 3 2 128 2
        (ROMConservationStmt Unit Bool Bool (Bool × Bool × ℕ)) (Fin (2 ^ 3)) ℕ (macPreMsg 3 2)
        (Fin (2 ^ 3)))
      (OracleComp.query ⟨consCollidingIssueQ, prf₁⟩))
  if msig₁ == some ((false, false, 0), 0) then
    let prf₂ ← OracleComp.liftRight (spec₁ := unifSpec)
      (OracleComp.liftRight
        (spec₁ := ROMConservationIssuerSpec Bool Bool (Bool × Bool × ℕ) 3 128 2 (Fin (2 ^ 3)) ℕ
          (macPreMsg 3 2) ((Bool × Bool × ℕ) × ℕ))
        (voleithProveLeafFS (id : BitString 2 → BitString 2) id id consMkPreMsg 0 (2 : ℕ)
          (fun _ => 0) consCollidingSpendStmt (fun j => decide (j = 0))))
    let _ ← OracleComp.liftRight (spec₁ := unifSpec)
      (OracleComp.liftLeft
        (spec₂ := VOLEITHROSpec 3 2 128 2
          (ROMConservationStmt Unit Bool Bool (Bool × Bool × ℕ)) (Fin (2 ^ 3)) ℕ (macPreMsg 3 2)
          (Fin (2 ^ 3)))
        (OracleComp.query ⟨consCollidingSpendQ, prf₂⟩))
    return false
  else
    return false

private theorem toyROMConsOverspendAdversary_req_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (toyROMConsOverspendAdversary pk) 2 := by
  unfold toyROMConsOverspendAdversary
  change IsCostBounded _ _ (0 + (1 + 1))
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
    (fun _ => le_rfl)).bind fun _ => ?_
  refine (IsCostBounded.liftRight
    (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
    (IsCostBounded.liftLeft (cost₁ := fun _ => 1) (cost := Sum.elim (fun _ => 1) (fun _ => 0))
      (IsCostBounded.query _) fun _ => le_rfl)
    fun _ => le_rfl).bind fun msig₁ => ?_
  by_cases h : msig₁ == some ((false, false, 0), 0)
  · simp only [h, ↓reduceIte]
    change IsCostBounded _ _ (0 + (1 + 0))
    refine (IsCostBounded.liftRight
      (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
      (fun _ => le_rfl)).bind fun _ => ?_
    exact (IsCostBounded.liftRight
      (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (IsCostBounded.liftLeft (cost₁ := fun _ => 1) (cost := Sum.elim (fun _ => 1) (fun _ => 0))
        (IsCostBounded.query _) fun _ => le_rfl)
      fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact OracleComp.IsCostBounded.mono (IsCostBounded.pure _ 0) (Nat.zero_le 1)

private theorem toyROMConsOverspendAdversary_leaf_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      (toyROMConsOverspendAdversary pk) 16 := by
  unfold toyROMConsOverspendAdversary
  change IsCostBounded _ _ (2 ^ 3 + (0 + 8))
  refine IsCostBounded.bind ?_ fun _ => ?_
  · exact IsCostBounded.liftRight
      (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      (IsCostBounded.liftRight (cost := Sum.elim (fun _ => 0) voleithLeafCost)
        (isCostBounded_leaf_voleithProveLeafFS (id : BitString 2 → BitString 2) id id
          consMkPreMsg 0 (1 : ℕ) (fun _ => 0) consCollidingIssueStmt (fun _ => false))
        fun _ => le_rfl)
      fun _ => le_rfl
  · refine (IsCostBounded.liftRight
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
      fun _ => le_rfl).bind fun msig₁ => ?_
    by_cases h : msig₁ == some ((false, false, 0), 0)
    · simp only [h, ↓reduceIte]
      change IsCostBounded _ _ (2 ^ 3 + (0 + 0))
      refine IsCostBounded.bind ?_ fun _ => ?_
      · exact IsCostBounded.liftRight
          (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
          (IsCostBounded.liftRight (cost := Sum.elim (fun _ => 0) voleithLeafCost)
            (isCostBounded_leaf_voleithProveLeafFS (id : BitString 2 → BitString 2) id id
              consMkPreMsg 0 (2 : ℕ) (fun _ => 0) consCollidingSpendStmt
              (fun j => decide (j = 0)))
            fun _ => le_rfl)
          fun _ => le_rfl
      · exact (IsCostBounded.liftRight
          (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
          fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact OracleComp.IsCostBounded.mono (IsCostBounded.pure _ 0) (Nat.zero_le 8)

private theorem toyROMConsOverspendAdversary_fs_bound (pk : Unit) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
      (toyROMConsOverspendAdversary pk) 2 := by
  unfold toyROMConsOverspendAdversary
  change IsCostBounded _ _ (1 + (0 + 1))
  refine IsCostBounded.bind ?_ fun _ => ?_
  · exact IsCostBounded.liftRight
      (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
      (IsCostBounded.liftRight (cost := Sum.elim (fun _ => 0) voleithFSCost)
        (isCostBounded_fs_voleithProveLeafFS (id : BitString 2 → BitString 2) id id
          consMkPreMsg 0 (1 : ℕ) (fun _ => 0) consCollidingIssueStmt (fun _ => false))
        fun _ => le_rfl)
      fun _ => le_rfl
  · refine (IsCostBounded.liftRight
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
      fun _ => le_rfl).bind fun msig₁ => ?_
    by_cases h : msig₁ == some ((false, false, 0), 0)
    · simp only [h, ↓reduceIte]
      change IsCostBounded _ _ (1 + (0 + 0))
      refine IsCostBounded.bind ?_ fun _ => ?_
      · exact IsCostBounded.liftRight
          (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost))
          (IsCostBounded.liftRight (cost := Sum.elim (fun _ => 0) voleithFSCost)
            (isCostBounded_fs_voleithProveLeafFS (id : BitString 2 → BitString 2) id id
              consMkPreMsg 0 (2 : ℕ) (fun _ => 0) consCollidingSpendStmt
              (fun j => decide (j = 0)))
            fun _ => le_rfl)
          fun _ => le_rfl
      · exact (IsCostBounded.liftRight
          (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
          fun _ => le_rfl).bind fun _ => IsCostBounded.pure _ 0
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact OracleComp.IsCostBounded.mono (IsCostBounded.pure _ 0) (Nat.zero_le 1)

private theorem toyROMConsOverspendAdversary_succ :
    (romUnextractedConservationExperiment id id Prod.mk
      (macCheckRel consDualDecWit (romConservationRel consCollidingCom Prod.mk consTestSig))
      consTestSig toyROMConsOverspendAdversary).succProbability = 1 := by
  have heval :
      ProbComp.eval (romUnextractedConservationExperiment id id Prod.mk
        (macCheckRel consDualDecWit (romConservationRel consCollidingCom Prod.mk consTestSig))
        consTestSig toyROMConsOverspendAdversary) = PMF.pure true := by
    simp only [romUnextractedConservationExperiment, runROMUnextractedConservation,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.eval_runState, verifyGatedHandlerProg_eval,
      show ProbComp.eval consTestSig.keyGen = PMF.pure ((), ()) from by simp [consTestSig]]
    rw [PMF.map_eq_pure_iff]
    rintro run hmem
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨ctx_out, roEnd, accEnd⟩, hmem, hmk⟩ := hmem
    rw [PMF.mem_support_pure_iff] at hmk
    subst hmk
    unfold toyROMConsOverspendAdversary at hmem
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨prf₁, roSt₁, acc₁⟩, hprove₁_mem, hrest₁⟩ := hmem
    rw [runWith_verifyGatedHandler_liftRight, PMF.mem_support_map_iff] at hprove₁_mem
    obtain ⟨⟨prf₁', roSt₁'⟩, hprove₁', hpair₁⟩ := hprove₁_mem
    simp only [Prod.mk.injEq] at hpair₁
    obtain ⟨rfl, rfl, rfl⟩ := hpair₁
    obtain ⟨hver₁, hiv₁_leaf, hiv₁_fs⟩ := voleithProveLeafFS_verify_of_fresh
      (id : BitString 2 → BitString 2) id id consMkPreMsg
      (macCheckRel consDualDecWit (romConservationRel consCollidingCom Prod.mk consTestSig))
      0 (1 : ℕ) (fun _ => 0) ⟨(), consCollidingIssueQ⟩ (fun _ => false)
      (fun pCols u delta => by
        simpa [consMkPreMsg, id_eq] using
          macCheckRel_complete consDualDecWit
            (romConservationRel consCollidingCom Prod.mk consTestSig)
            ⟨(), consCollidingIssueQ⟩ (fun _ => false) (by decide) pCols u delta)
      ([], []) (by simp) (by simp) hprove₁'
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith,
      OracleComp.runWith_sumHandler_liftRight, OracleComp.runWith_eq_run_interpret,
      OracleComp.liftLeft_query, OracleComp.run_interpret_query] at hrest₁
    rw [verifyGatedHandler] at hrest₁
    dsimp only at hrest₁
    rw [hver₁] at hrest₁
    simp only [PMF.pure_bind, ↓reduceIte, romConsAcceptReal, romAcceptQuery, consTestSig,
      ROMConservationQuery.signedMessage, consCollidingIssueQ, ProbComp.eval_freeMMap,
      ProbComp.eval_pure, PMF.pure_map, List.nil_append] at hrest₁
    rw [show (some ((false, false, 0), 0) == some ((false, false, 0), 0)) = true from by decide]
      at hrest₁
    simp only [↓reduceIte] at hrest₁
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hrest₁
    obtain ⟨⟨prf₂, roSt₂, acc₂⟩, hprove₂_mem, hrest₂⟩ := hrest₁
    rw [runWith_verifyGatedHandler_liftRight, PMF.mem_support_map_iff] at hprove₂_mem
    obtain ⟨⟨prf₂', roSt₂'⟩, hprove₂', hpair₂⟩ := hprove₂_mem
    simp only [Prod.mk.injEq] at hpair₂
    obtain ⟨rfl, rfl, rfl⟩ := hpair₂
    have hiv₂_leaf : ∀ e ∈ roSt₁'.1, e.1.iv ≠ (2 : ℕ) := fun e he => by
      rcases hiv₁_leaf e he with h | h <;> simp_all
    have hiv₂_fs : ∀ e ∈ roSt₁'.2, e.1.iv ≠ (2 : ℕ) := fun e he => by
      rcases hiv₁_fs e he with h | h <;> simp_all
    obtain ⟨hver₂, _, _⟩ := voleithProveLeafFS_verify_of_fresh
      (id : BitString 2 → BitString 2) id id consMkPreMsg
      (macCheckRel consDualDecWit (romConservationRel consCollidingCom Prod.mk consTestSig))
      0 (2 : ℕ) (fun _ => 0) ⟨(), consCollidingSpendQ⟩ (fun j => decide (j = 0))
      (fun pCols u delta => by
        simpa [consMkPreMsg, id_eq] using
          macCheckRel_complete consDualDecWit
            (romConservationRel consCollidingCom Prod.mk consTestSig)
            ⟨(), consCollidingSpendQ⟩ (fun j => decide (j = 0)) (by decide) pCols u delta)
      roSt₁' hiv₂_leaf hiv₂_fs hprove₂'
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith,
      OracleComp.runWith_sumHandler_liftRight, OracleComp.runWith_eq_run_interpret,
      OracleComp.liftLeft_query, OracleComp.run_interpret_query] at hrest₂
    simp only [verifyGatedHandler] at hrest₂
    simp only [consTestSig] at hver₂
    rw [hver₂] at hrest₂
    have hacc2 : romAcceptQuery [consCollidingIssueQ] consCollidingSpendQ = true := by decide
    simp only [consCollidingIssueQ] at hacc2
    simp only [PMF.pure_bind, ↓reduceIte, romConsAcceptReal, hacc2,
      ProbComp.eval_freeMMap, ProbComp.eval_pure, PMF.pure_map,
      ProbOracleComp.runWith_pure] at hrest₂
    change _ ∈ (PMF.pure _).support at hrest₂
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest₂
    obtain ⟨rfl, rfl, rfl⟩ := hrest₂
    dsimp only
    decide
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Non-vacuous probability-`1` overspending bound on `AnonymousToken.Conservation` under the
colliding commitment `consCollidingCom`: `1 ≤ eufCma + binding + voleithKSBound` with
`voleithKSBound < 1`. -/
example :
    1 ≤
      (consTestSig.eufCmaExperiment (targetForger (Credit.target consCollidingCom Prod.mk)
          (Conservation.noteForger consCollidingCom Prod.mk consTestSig
            (extractedAdversaryOfROM id consDualDecWit id
              (macCheckRel consDualDecWit
                (romConservationRel consCollidingCom Prod.mk consTestSig))
              toyROMConsOverspendAdversary)))).succProbability +
        (consCollidingComScheme.bindingExperiment
          (Conservation.commitmentBindingReduction consCollidingCom consTestSig
            (extractedAdversaryOfROM id consDualDecWit id
              (macCheckRel consDualDecWit
                (romConservationRel consCollidingCom Prod.mk consTestSig))
              toyROMConsOverspendAdversary))).succProbability +
        voleithKSBound 3 128 (16 + 2 * (2 ^ 3 - 1)) (2 + 2) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) ∧
    (voleithKSBound 3 128 (16 + 2 * (2 ^ 3 - 1)) (2 + 2) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) :
        ℝ≥0∞) < 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [toyROMConsOverspendAdversary_succ] using
      unextractedConservationExperiment_succProbability_le_prod_mk id consDualDecWit id
        consCollidingCom consCollidingComScheme (fun _ _ _ _ _ _ => rfl) consTestSig
        (macCheckRel consDualDecWit (romConservationRel consCollidingCom Prod.mk consTestSig))
        (macCheckRel_sound_error consDualDecWit
          (romConservationRel consCollidingCom Prod.mk consTestSig))
        toyROMConsOverspendAdversary toyROMConsOverspendAdversary_req_bound
        toyROMConsOverspendAdversary_leaf_bound toyROMConsOverspendAdversary_fs_bound
  · exact voleithKSBound_lt_one_of (d := 3) (comLen := 128) (Q_leaf := 16 + 2 * (2 ^ 3 - 1))
      (Q_FS := 2 + 2) (k := 12) (num := 1) (e := 3) (ε_rel := (1 : ℝ≥0) / (2 ^ 3 : ℝ≥0))
      (by decide) (by decide) (by decide) (by simp)


end CslibFrontierTests.Crypto.AnonymousTokenROBridge

end AnonymousTokenROBridgeSection
