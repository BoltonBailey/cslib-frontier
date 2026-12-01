/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/
module

import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT

/-!
# Tests for `CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime`

Checks total decoders, malformed-word decoding boundaries, concrete `WordOpeningCommitment`,
`WordProverSystem`, and `WordUnlinkAdversary` PPT fixtures, nonvacuity of `WordMultiProofZK`, and
end-to-end instantiations of `zkDistinguisherWord`, `unlinkHidingReductionWord`, and
`negligible_unlinkabilityWordGame_of_wordMultiProofZK`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenUnlinkabilityPolyTime

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Total decoder round-trips and malformed-word boundaries -/

private def sampleCommitMsg : CommitMsg (List Bool) (List Bool) :=
  ⟨[true, false], [false, true], 5⟩

private def sampleIssueStmt : IssueStmt (List Bool) (List Bool) :=
  ⟨[true], [false, true], 1⟩

private def sampleSpendStmt : SpendStmt (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨[true], [false], [true, true], 2, [false, false]⟩

private def sampleIssueWit : IssueWit (List Bool) (List Bool) :=
  ⟨[true, false], [false]⟩

private def sampleSpendWit : SpendWit (List Bool) (List Bool) (List Bool) :=
  ⟨3, [true], 1, [false], [false, false], 2, [true, false]⟩

private def sampleSimNote : SimNote (List Bool) :=
  ⟨[true, false], 4, 1⟩

private def samplePauseResult : WordPauseResult :=
  ⟨sampleCommitMsg, ⟨[false], [false, true], 0⟩,
    .pre ⟨true, [true], [false], sampleSimNote, ⟨[false], 2, 0⟩, false, 1, [true], [false], 3, 0⟩⟩

example : commitMsgDecoder.decode (encCommitMsg sampleCommitMsg) = sampleCommitMsg :=
  commitMsgDecoder.decode_enc sampleCommitMsg

example : issueStmtDecoder.decode (encIssueStmt sampleIssueStmt) = sampleIssueStmt :=
  issueStmtDecoder.decode_enc sampleIssueStmt

example : spendStmtDecoder.decode (encSpendStmt sampleSpendStmt) = sampleSpendStmt :=
  spendStmtDecoder.decode_enc sampleSpendStmt

example :
    proofStatementDecoder.decode (encProofStatement (.issue sampleIssueStmt)) =
      .issue sampleIssueStmt :=
  proofStatementDecoder.decode_enc _

example :
    proofStatementDecoder.decode (encProofStatement (.spend sampleSpendStmt)) =
      .spend sampleSpendStmt :=
  proofStatementDecoder.decode_enc _

example : issueWitDecoder.decode (encIssueWit sampleIssueWit) = sampleIssueWit :=
  issueWitDecoder.decode_enc sampleIssueWit

example : spendWitDecoder.decode (encSpendWit sampleSpendWit) = sampleSpendWit :=
  spendWitDecoder.decode_enc sampleSpendWit

example :
    proofWitnessDecoder.decode (encProofWitness (.issue sampleIssueWit)) =
      .issue sampleIssueWit :=
  proofWitnessDecoder.decode_enc _

example :
    proofWitnessDecoder.decode (encProofWitness (.spend sampleSpendWit)) =
      .spend sampleSpendWit :=
  proofWitnessDecoder.decode_enc _

example :
    proofQueryDecoder.decode (encProofQuery ⟨.issue sampleIssueStmt, .issue sampleIssueWit⟩) =
      ⟨.issue sampleIssueStmt, .issue sampleIssueWit⟩ :=
  proofQueryDecoder.decode_enc _

example :
    let out : InitOutput (List Bool) (List Bool) (List Bool) :=
      ⟨[true], [false], 1, 2, [true, false]⟩
    initOutputDecoder.decode (encInitOutput out) = out :=
  initOutputDecoder.decode_enc _

example :
    let resp : IssueResp (List Bool) (List Bool) := ⟨[true], [false], [true, true]⟩
    issueRespDecoder.decode (encIssueResp resp) = resp :=
  issueRespDecoder.decode_enc _

example :
    let choice : PreSpendChoice (List Bool) := ⟨true, 2, [false]⟩
    preSpendChoiceDecoder.decode (encPreSpendChoice choice) = choice :=
  preSpendChoiceDecoder.decode_enc _

example :
    let resp : SpendResp (List Bool) (List Bool) := ⟨1, [true], [false, true]⟩
    spendRespDecoder.decode (encSpendResp resp) = resp :=
  spendRespDecoder.decode_enc _

example :
    let choice : ChallengeChoice (List Bool) := ⟨1, [true, false]⟩
    challengeChoiceDecoder.decode (encChallengeChoice choice) = choice :=
  challengeChoiceDecoder.decode_enc _

example : simNoteDecoder.decode (encSimNote sampleSimNote) = sampleSimNote :=
  simNoteDecoder.decode_enc sampleSimNote

example (v : WordContIssue0) :
    wordContIssue0Decoder.decode (encWordContIssue0 v) = v :=
  wordContIssue0Decoder.decode_enc v

example (v : WordContIssue1) :
    wordContIssue1Decoder.decode (encWordContIssue1 v) = v :=
  wordContIssue1Decoder.decode_enc v

example (v : WordContPre) :
    wordContPreDecoder.decode (encWordContPre v) = v :=
  wordContPreDecoder.decode_enc v

example (v : WordContChal) :
    wordContChalDecoder.decode (encWordContChal v) = v :=
  wordContChalDecoder.decode_enc v

-- Encoded continuation branch payloads and branch tags match the prior tuple layout bit-for-bit,
-- including unary-encoded round counters `v.i` and `v.j`.
example (v : WordContIssue0) :
    encWordSimContinuation (.issue0 v) =
      false :: encPair encBool (encPair encBits (encPair encBits (encPair encNat (encPair encNat
        (encPair encBits encBits))))) (v.b, v.pk, v.ctx, v.t0, v.t1, v.st, v.nf0) :=
  rfl

example (v : WordContIssue1) :
    encWordSimContinuation (.issue1 v) =
      true :: false :: encPair encBool (encPair encBits (encPair encBits (encPair encNat
        (encPair encNat (encPair encBits (encPair encBits (encPair encBits
          (encPair encBits encBits))))))))
        (v.b, v.pk, v.ctx, v.t0, v.t1, v.st, v.nf0, v.c0, v.pi0, v.nf1) :=
  rfl

example (v : WordContPre) :
    encWordSimContinuation (.pre v) =
      true :: true :: false :: encPair encBool (encPair encBits (encPair encBits
        (encPair encSimNote (encPair encSimNote (encPair encBool (encPair encNat (encPair encBits
          (encPair encBits (encPair encNat encUnary)))))))))
        (v.b, v.pk, v.ctx, v.note0, v.note1, v.cClient, v.d, v.st, v.nfPrime, v.tPrime, v.i) :=
  rfl

example (v : WordContChal) :
    encWordSimContinuation (.chal v) =
      true :: true :: true :: false :: encPair encBits (encPair encBits (encPair encSimNote
        (encPair encNat (encPair encNat (encPair encBits (encPair encNat (encPair encBits
          (encPair encNat encUnary))))))))
        (v.pk, v.ctx, v.noteAct, v.balOther, v.refOther, v.st, v.d, v.nfPrime, v.tPrime, v.j) :=
  rfl

example (r : Bool) :
    encWordSimContinuation (.done r) = true :: true :: true :: true :: encBool r :=
  rfl

example (c : WordSimContinuation) :
    wordSimContinuationDecoder.decode (encWordSimContinuation c) = c :=
  wordSimContinuationDecoder.decode_enc c

example : ComputableInPolyTime (fun v : WordContIssue1 => v.c0) encWordContIssue1 encBits := by
  fun_prop

example : ComputableInPolyTime (fun v : WordContPre => v.i) encWordContPre encUnary := by
  fun_prop

example : ComputableInPolyTime (fun v : WordContChal => v.j) encWordContChal encUnary := by
  fun_prop

example :
    let st : WordUnlinkHidingState := ⟨[true], [false], true, 2, .done false⟩
    wordUnlinkHidingStateDecoder.decode (encWordUnlinkHidingState st) = st :=
  wordUnlinkHidingStateDecoder.decode_enc _

example :
    wordPauseResultDecoder.decode (encWordPauseResult samplePauseResult) =
      samplePauseResult :=
  wordPauseResultDecoder.decode_enc samplePauseResult

-- Total decoding on malformed empty and truncated words remains well-defined.
example :
    (commitMsgDecoder.decode []).bal = 0 ∧
      (issueStmtDecoder.decode [true]).t = 0 ∧
      (preSpendChoiceDecoder.decode []).debit = 0 := by
  decide

/-! ### 2. Concrete PPT commitment, signature, prover, and adversary fixtures -/

private def constCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure []
  eval _ _ _ _ := []
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by polytime

private def echoCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure []
  eval _ _ msg _ := msg
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def trivialSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ sig := decide (sig = [])
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const [])
  verify_sign _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def zeroBound (_ _ : ℕ) : ℕ := 0

private theorem computableInPolyTime_zeroBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => zeroBound p.1 p.2) encNatPair encUnary := by
  unfold zeroBound
  polytime

private theorem zeroBound_sigVerify :
    ∀ n pk msg sig, trivialSig.verify pk msg sig = true →
      sig.length ≤ zeroBound n (pk.length + msg.length) := by
  intro n pk msg sig hsig
  simp [trivialSig] at hsig
  simp [hsig, zeroBound]

private def constTag (_ : ℕ) (_ : List Bool) (_ : ℕ) : List Bool := []

private theorem computableInPolyTime_constTag :
    ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => constTag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits := by
  unfold constTag
  polytime

private def constBound (_ : ℕ) : ℕ := 2

private theorem computableInPolyTime_constBound :
    ComputableInPolyTime constBound encUnary encNat := by
  unfold constBound
  polytime

private def constNfGen (_ : ℕ) : ProbComp (List Bool) := pure []

private theorem isPPTOn_constNfGen : IsPPTOn encUnary encBits constNfGen := by
  unfold constNfGen
  ppt

private def constRounds (_ : ℕ) : ℕ := 1

private theorem computableInPolyTime_constRounds :
    ComputableInPolyTime constRounds encUnary encUnary := by
  unfold constRounds
  polytime

private def trivialProverSys : WordProverSystem where
  prove _ _ _ _ := pure []
  simulate _ _ _ := pure []
  prove_ppt := by ppt
  simulate_ppt := by ppt

private theorem negligible_zero_fn : Negligible (fun _ : ℕ => (0 : ℝ≥0)) := by
  intro c
  simp

private theorem constCom_computationalHiding :
    CommitmentScheme.ComputationalHiding constCom.toCommitmentScheme constCom.keyDist := by
  intro A _
  refine negligible_of_le negligible_zero_fn fun n => ?_
  have hGame :
      constCom.toCommitmentScheme.hidingGame constCom.keyDist A false n =
        constCom.toCommitmentScheme.hidingGame constCom.keyDist A true n := by
    simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
      WordOpeningCommitment.toCommitmentScheme, constCom]
  simp [Game.advantage, hGame]

private theorem wordMultiProofZK_trivialProverSys
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) :
    WordMultiProofZK Com tag S bound trivialProverSys := by
  intro D _
  have hOra (n : ℕ) (ck : List Bool) :
      proofWordOracle Com tag S bound trivialProverSys true n ck =
        proofWordOracle Com tag S bound trivialProverSys false n ck := by
    funext req
    simp [proofWordOracle, trivialProverSys, WordProverSystem.prover]
  have hEq (n : ℕ) :
      multiProofZKWordGame Com tag S bound trivialProverSys D true n =
        multiProofZKWordGame Com tag S bound trivialProverSys D false n := by
    simp [multiProofZKWordGame, hOra]
  refine negligible_of_le negligible_zero_fn fun n => ?_
  simp [Game.advantage, hEq n]

private def trivialAdv : WordUnlinkAdversary where
  init _ _ := pure (encInitOutput ⟨[], [], 1, 1, []⟩)
  issue _ _ _ _ _ _ := pure (encIssueResp ⟨[], [], []⟩)
  choosePre _ _ _ := pure (encPreSpendChoice ⟨false, 0, []⟩)
  finalizePre _ _ _ _ _ _ _ := pure (encSpendResp ⟨0, [], []⟩)
  chooseChallenge _ _ _ := pure (encChallengeChoice ⟨0, []⟩)
  finalizeChallenge _ _ _ _ _ _ _ := pure (encSpendResp ⟨0, [], []⟩)
  guess _ _ := pure false

private theorem isPPT_trivialAdv : trivialAdv.IsPPT where
  init := by unfold trivialAdv; ppt
  issue := by unfold trivialAdv; ppt
  choosePre := by unfold trivialAdv; ppt
  finalizePre := by unfold trivialAdv; ppt
  chooseChallenge := by unfold trivialAdv; ppt
  finalizeChallenge := by unfold trivialAdv; ppt
  guess := by unfold trivialAdv; ppt
  exists_state_growth := by
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · intro n i st out hout
      dsimp only [trivialAdv] at hout
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      rw [preSpendChoiceDecoder.decode_enc]
      simp
    · intro n i st nf d c' pi out hout
      dsimp only [trivialAdv] at hout
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      rw [spendRespDecoder.decode_enc]
      simp
    · intro n j st out hout
      dsimp only [trivialAdv] at hout
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      rw [challengeChoiceDecoder.decode_enc]
      simp
    · intro n j st nf d c' pi out hout
      dsimp only [trivialAdv] at hout
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      rw [spendRespDecoder.decode_enc]
      simp

/-! ### 3. Nonvacuity of `WordMultiProofZK` -/

private def leakWitnessSys : WordProverSystem where
  prove _ _ _ witWord := pure (true :: witWord)
  simulate _ _ _ := pure []
  prove_ppt := by ppt
  simulate_ppt := by ppt

private def leakStmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool) :=
  .issue ⟨[], encCommitMsg ⟨[], [], 1⟩, 1⟩

private def leakWit : ProofWitness (List Bool) (List Bool) (List Bool) :=
  .issue ⟨[], []⟩

private def leakReq : List Bool :=
  encProofQuery ⟨leakStmt, leakWit⟩

private def leakTakeLen : ℕ :=
  max (encOption encBits (some [])).length
    (encOption encBits (some (true :: encProofWitness leakWit))).length

private def leakWitnessDist : ℕ → List Bool → WordOracleComp Unit Bool := fun _ _ => do
  let resp ← List.take leakTakeLen <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), leakReq)
  return decide (resp = [true])

private theorem isOraclePPT_leakWitnessDist : IsOraclePPT encBool leakWitnessDist := by
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take leakTakeLen <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), leakReq)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const leakReq)
      (ComputableInPolyTime.const leakTakeLen)
  have hret : ComputableInPolyTime
      (fun resp : List Bool => decide (resp = [true])) encBits encBool :=
    ComputableInPolyTime.decide_eq' .id' (.const [true])
  simpa only [leakWitnessDist, bind_pure_comp] using (hq.map hret).isOraclePPT

/-- **`WordMultiProofZK` is nonvacuous**: a prover that prepends `true` to the witness word on
valid statements can be distinguished from a simulator that outputs `[]` with advantage `1`. -/
private theorem not_wordMultiProofZK_leakWitness :
    ¬ WordMultiProofZK echoCom constTag trivialSig constBound leakWitnessSys := by
  intro hzk
  have hneg := hzk leakWitnessDist isOraclePPT_leakWitnessDist
  have hdec : proofQueryDecoder.decode leakReq = ⟨leakStmt, leakWit⟩ := by
    unfold leakReq
    exact proofQueryDecoder.decode_enc ⟨leakStmt, leakWit⟩
  have hreal (n : ℕ) :
      multiProofZKWordGame echoCom constTag trivialSig constBound leakWitnessSys
          leakWitnessDist true n = PMF.pure false := by
    have htake :
        List.take leakTakeLen (true :: true :: (encSum encIssueWit encSpendWit)
            (proofWitnessEquivSum (ProofWitness.issue ⟨[], []⟩))) =
          true :: true :: (encSum encIssueWit encSpendWit)
            (proofWitnessEquivSum (ProofWitness.issue ⟨[], []⟩)) := by
      refine List.take_of_length_le ?_
      simp [leakTakeLen, encOption, encBits, encProofWitness, leakWit]
    have hmid :
        multiProofZKWordGame echoCom constTag trivialSig constBound leakWitnessSys
            leakWitnessDist true n =
          PMF.pure (decide (List.take leakTakeLen (true :: true ::
            (encSum encIssueWit encSpendWit)
              (proofWitnessEquivSum (ProofWitness.issue ⟨[], []⟩))) = [true])) := by
      simp [multiProofZKWordGame, echoCom, leakWitnessDist, leakWitnessSys, proofWordOracle,
        hdec, validStatement, leakStmt, leakWit, constBound,
        WordOpeningCommitment.openingCommitment, WordProverSystem.prover]
    rw [hmid, htake]
    simp
  have hsim (n : ℕ) :
      multiProofZKWordGame echoCom constTag trivialSig constBound leakWitnessSys
          leakWitnessDist false n = PMF.pure true := by
    simp [multiProofZKWordGame, echoCom, leakWitnessDist, leakWitnessSys, proofWordOracle,
      hdec, validStatement, leakStmt, leakWit, constBound,
      WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
      leakTakeLen, encOption, encBits]
  have hadv (n : ℕ) :
      Game.advantage
          (multiProofZKWordGame echoCom constTag trivialSig constBound leakWitnessSys
            leakWitnessDist true n)
          (multiProofZKWordGame echoCom constTag trivialSig constBound leakWitnessSys
            leakWitnessDist false n) = 1 := by
    simp [Game.advantage, Game.succProbability, hreal, hsim]
  have hneg1 : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    simpa [hadv] using hneg
  exact not_negligible_const one_ne_zero hneg1

/-! ### 4. Reduction certificates and unconditional concrete unlinkability -/

example :
    IsOraclePPT encBool
      (zkDistinguisherWord constCom constNfGen constTag trivialSig constBound zeroBound
        constRounds constRounds trivialAdv) :=
  isOraclePPT_zkDistinguisherWord constCom constNfGen isPPTOn_constNfGen constTag
    computableInPolyTime_constTag trivialSig zeroBound computableInPolyTime_zeroBound
    zeroBound_sigVerify constBound computableInPolyTime_constBound
    zeroBound computableInPolyTime_zeroBound
    constRounds constRounds computableInPolyTime_constRounds computableInPolyTime_constRounds
    trivialAdv isPPT_trivialAdv

example (isReal : Bool) (n : ℕ) :
    multiProofZKWordGame constCom constTag trivialSig constBound trivialProverSys
        (zkDistinguisherWord constCom constNfGen constTag trivialSig constBound zeroBound
          constRounds constRounds trivialAdv) isReal n =
      if isReal then
        multiProofZKRealGame (constCom.openingCommitment n) (constTag n) (trivialSig.toScheme n)
          (constBound n) (trivialProverSys.prover n)
          (zkDistinguisher (constCom.openingCommitment n) (constNfGen n) (constTag n)
            (trivialSig.toScheme n) (constBound n)
            (trivialAdv.toTyped (constRounds n) (constRounds n) n))
      else
        multiProofZKSimGame (constCom.openingCommitment n) (constTag n) (trivialSig.toScheme n)
          (constBound n) (trivialProverSys.prover n)
          (zkDistinguisher (constCom.openingCommitment n) (constNfGen n) (constTag n)
            (trivialSig.toScheme n) (constBound n)
            (trivialAdv.toTyped (constRounds n) (constRounds n) n)) :=
  eval_multiProofZKWordGame_eq constCom constNfGen constTag trivialSig constBound trivialProverSys
    zeroBound (fun _ _ _ _ pi h => by
      simp only [trivialProverSys, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
      simp [h, zeroBound])
    (fun _ _ _ pi h => by
      simp only [trivialProverSys, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
      simp [h, zeroBound])
    (fun _ _ _ _ => le_rfl) constRounds constRounds trivialAdv isReal n

example :
    (unlinkHidingReductionWord constCom constTag trivialSig constBound trivialProverSys
        constNfGen constRounds constRounds trivialAdv).IsPPT :=
  isPPT_unlinkHidingReductionWord constCom constTag computableInPolyTime_constTag trivialSig
    constBound computableInPolyTime_constBound trivialProverSys constNfGen isPPTOn_constNfGen
    constRounds constRounds computableInPolyTime_constRounds computableInPolyTime_constRounds
    trivialAdv isPPT_trivialAdv

example (n : ℕ) :
    ((2 + constRounds n + constRounds n : ℕ) : ℝ) *
        (Experiment.advantage
          ((constCom.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (constCom.openingCommitment n) (constNfGen n) (constTag n)
              (trivialSig.toScheme n) (constBound n) (trivialProverSys.prover n)
              (trivialAdv.toTyped (constRounds n) (constRounds n) n)) false)
          ((constCom.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (constCom.openingCommitment n) (constNfGen n) (constTag n)
              (trivialSig.toScheme n) (constBound n) (trivialProverSys.prover n)
              (trivialAdv.toTyped (constRounds n) (constRounds n) n)) true) : ℝ) =
      ((dyadicSize (2 + constRounds n + constRounds n) : ℕ) : ℝ) *
        (Game.advantage
          (constCom.toCommitmentScheme.hidingGame constCom.keyDist
            (unlinkHidingReductionWord constCom constTag trivialSig constBound trivialProverSys
              constNfGen constRounds constRounds trivialAdv) false n)
          (constCom.toCommitmentScheme.hidingGame constCom.keyDist
            (unlinkHidingReductionWord constCom constTag trivialSig constBound trivialProverSys
              constNfGen constRounds constRounds trivialAdv) true n) : ℝ) :=
  advantage_hidingGame_unlinkHidingReductionWord_eq constCom constTag trivialSig constBound
    trivialProverSys constNfGen constRounds constRounds trivialAdv n

example (n : ℕ) :
    (Game.advantage
      (unlinkabilityWordGame constCom constNfGen constTag trivialSig constBound trivialProverSys
        constRounds constRounds trivialAdv false n)
      (unlinkabilityWordGame constCom constNfGen constTag trivialSig constBound trivialProverSys
        constRounds constRounds trivialAdv true n) : ℝ) ≤
    2 * (Game.advantage
        (multiProofZKWordGame constCom constTag trivialSig constBound trivialProverSys
          (zkDistinguisherWord constCom constNfGen constTag trivialSig constBound zeroBound
            constRounds constRounds trivialAdv) true n)
        (multiProofZKWordGame constCom constTag trivialSig constBound trivialProverSys
          (zkDistinguisherWord constCom constNfGen constTag trivialSig constBound zeroBound
            constRounds constRounds trivialAdv) false n) : ℝ) +
      2 * ((dyadicSize (2 + constRounds n + constRounds n) : ℕ) : ℝ) *
        (Game.advantage
          (constCom.toCommitmentScheme.hidingGame constCom.keyDist
            (unlinkHidingReductionWord constCom constTag trivialSig constBound trivialProverSys
              constNfGen constRounds constRounds trivialAdv) false n)
          (constCom.toCommitmentScheme.hidingGame constCom.keyDist
            (unlinkHidingReductionWord constCom constTag trivialSig constBound trivialProverSys
              constNfGen constRounds constRounds trivialAdv) true n) : ℝ) :=
  unlinkabilityWordGame_advantage_le constCom constNfGen constTag trivialSig constBound
    trivialProverSys zeroBound
    (fun _ _ _ _ pi h => by
      simp only [trivialProverSys, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
      simp [h, zeroBound])
    (fun _ _ _ pi h => by
      simp only [trivialProverSys, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
      simp [h, zeroBound])
    (fun _ _ _ _ => le_rfl) constRounds constRounds trivialAdv n

example :
    Negligible (fun n =>
      Game.advantage
        (unlinkabilityWordGame constCom constNfGen constTag trivialSig constBound trivialProverSys
          constRounds constRounds trivialAdv false n)
        (unlinkabilityWordGame constCom constNfGen constTag trivialSig constBound trivialProverSys
          constRounds constRounds trivialAdv true n)) :=
  negligible_unlinkabilityWordGame_of_wordMultiProofZK
    constCom constNfGen isPPTOn_constNfGen constTag computableInPolyTime_constTag trivialSig
    ⟨zeroBound, computableInPolyTime_zeroBound, zeroBound_sigVerify⟩
    constBound computableInPolyTime_constBound trivialProverSys
    constRounds constRounds computableInPolyTime_constRounds computableInPolyTime_constRounds
    (wordMultiProofZK_trivialProverSys constCom constTag trivialSig constBound)
    constCom_computationalHiding
    trivialAdv isPPT_trivialAdv

example (bound bal ref d : List Bool → ℕ)
    (hb : ComputableInPolyTime bound encBits encNat)
    (hbal : ComputableInPolyTime bal encBits encNat)
    (href : ComputableInPolyTime ref encBits encNat)
    (hd : ComputableInPolyTime d encBits encNat) :
    ComputableInPolyTime (fun g => spendAdmissible (bound g) (bal g) (ref g) (d g))
      encBits encBool := by
  fun_prop

end CslibFrontierTests.Crypto.AnonymousTokenUnlinkabilityPolyTime
