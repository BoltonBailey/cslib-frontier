/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.DraftCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.DraftROBridge`

Defines the word-level unextracted draft-issuer ROM game
(`romUnextractedDraftConservationWordGame`), proves exact `PMF` equivalence between
`extractedDraftAdversaryWordOfROM` and `DraftROBridge.extractedDraftAdversaryOfROM`
(`eval_runWith_romDraftToExtracted_eq`), and derives the conditional single-repetition transfer
bound `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`
(not the cited end-to-end VOLE-ACT security theorem: as `accept_le_of_soundnessError` shows, at
constant `d`, any statement with a non-witness in the image of `decWit` is accepted with
probability at most `2 ^ d * ε_rel n` for every prover; multi-repetition soundness remains open
under #7068).

## Main definitions

* `romUnextractedDraftConservationHandlerWord`, `runROMUnextractedDraftConservationWord`,
  `romUnextractedDraftConservationWordGame`: word-level unextracted ROM draft-issuer game.

## Main results

* `eval_runWith_romDraftToExtracted_eq`: exact `PMF` law equality equating
  `(extractedDraftAdversaryWordOfROM ... A).toTyped` with `extractedDraftAdversaryOfROM` on any
  external draft-issuer oracle whose supported replies fit within `replyBound n`.
* `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`:
  conditional single-repetition transfer bound from
  `IssuerBridge.negligible_extractedDraftConservationWordGame` into
  `neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n`.
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE IssuerBridge
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

public section

/-! ### 1. Word-level unextracted ROM draft-issuer game -/

/-- Word-level random-oracle and draft-issuer handler for the unextracted anonymous-token
draft-issuer conservation experiment. -/
@[expose] noncomputable def romUnextractedDraftConservationHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ((op : ROMWordOp × List Bool) →
      WordVOLETraceState d ×
        ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState →
      ProbComp (List Bool ×
        (WordVOLETraceState d ×
          ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)))
  | ⟨.sign, arg⟩, ⟨roSt, srv⟩ =>
      let qTyped := wordROMDraftQueryToTyped d (comLen n) (rowLen n)
        (wordROMDraftQueryDecoder.decode arg)
      match romDraftGate (bound n) keys.1 qTyped srv with
      | none => do
          let out ← romDraftBypass (Sig := List Bool) (policy.policy n ck) qTyped srv
          pure (encROMDraftReplyFor qTyped out.1, (roSt, out.2))
      | some (stmt, _) => do
          let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
            normDraftStmt checkRel n ck (encWordROMDraftStmt stmt)
            (match wordROMDraftQueryDecoder.decode arg with
              | .agreeIssue _ _ => ⟨[], [], [], [], []⟩
              | .issue r => r.proof
              | .spend r => r.proof)
            roSt
          if vRes.1 = true then do
            let out ← romDraftAcceptReal Prod.mk
              (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
              keys qTyped srv
            pure (encROMDraftReplyFor qTyped out.1, (vRes.2, out.2))
          else
            pure (encROMDraftReplyFor qTyped (romDraftReject qTyped), (vRes.2, srv))
  | ⟨.leaf, arg⟩, ⟨roSt, srv⟩ => do
      let outSt ← memoizeLeafWord d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1
      pure (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), srv))
  | ⟨.fs, arg⟩, ⟨roSt, srv⟩ => do
      let outSt ← memoizeFSWord d comLen rowLen chalLen normDraftStmt n
        (wordFSQueryDecoder.decode arg) roSt.2
      pure (outSt.1, ((roSt.1, outSt.2), srv))

/-- Execute a word-level draft-issuer ROM adversary `A` against
`romUnextractedDraftConservationHandlerWord` at commitment key `ck` and security parameter `n`. -/
@[expose] noncomputable def runROMUnextractedDraftConservationWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let pst₀ ← (policy.policy n ck).init
  let ⟨targetCtx, _, finalSrv⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S policy bound n ck keys)).run (([], []), ⟨pst₀, [], [], []⟩)
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := finalSrv.accepted }

/-- Word-level unextracted anonymous-token draft-issuer conservation game in the random oracle
model: samples commitment key `ck ← BitString.sampleList n`, runs
`runROMUnextractedDraftConservationWord`, and checks `romConservationAccept`. -/
@[expose] noncomputable def romUnextractedDraftConservationWordGame
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S policy bound A n ck
  pure (romConservationAccept run)

/-! ### 2. Exact PMF correspondences and conditional single-repetition transfer bound -/

private theorem eval_voleithVerifyWord_draftStmt_eq
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck : List Bool)
    (stmt : ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt) :
    PMF.map
        (fun x : Bool × WordVOLETraceState d =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.2))
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normDraftStmt checkRel n ck (encWordROMDraftStmt stmt) prf roSt).eval =
      (((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          stmt (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
          Protocols.VOLE.voleithMemoizeProg).run
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt)).eval := by
  have hv := eval_voleithVerifyWord_eq wordROMDraftStmtDecoder d sdLen comLen rowLen
    chalLen expand chalToIdx checkRel n ck (encWordROMDraftStmt stmt) prf roSt hs
  have hstmt : wordROMDraftStmtDecoder.decode (encWordROMDraftStmt stmt) = stmt :=
    wordROMDraftStmtDecoder.decode_enc stmt
  have hfun : (fun s => encWordROMDraftStmt s) = ⇑encWordROMDraftStmt := rfl
  rw [hstmt, hfun] at hv
  exact hv

private noncomputable def romUnextractedDraftTypedStep
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ROMWordOp × List Bool →
      StateT
        (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
          (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
          (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftServerState (List Bool) (List Bool) (List Bool) PolicyState)
        PMF (List Bool) :=
  fun q s =>
    ProbOracleComp.runWith
      (fun qT stT => ProbComp.eval
        ((romDraftOracleProg (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          (bound n) keys qT).run stT))
      (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q) s

private theorem eval_runROMUnextractedDraftConservation_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) (bound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedDraftConservationWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      S policy bound A n ck).eval =
    (runROMUnextractedDraftConservation (wordExpandBit sdLen rowLen expand n)
      (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
      (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
      (Conservation.pairScheme S Conservation.wordTag n) (policy.policy n ck) (bound n)
      (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  unfold runROMUnextractedDraftConservationWord runROMUnextractedDraftConservation
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hmem
  refine PMF.bind_congr_on_support ((policy.policy n ck).init).eval _ _ fun pst₀ _ => ?_
  simp only [romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte, romDraftAdversaryToTyped,
    WordROMDraftConservationAdversary.atKey]
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  have hBisim := runWith_romVOLEWord_bisim wordROMDraftStmtDecoder
    d sdLen comLen rowLen chalLen n
    (fun q s => (romUnextractedDraftConservationHandlerWord d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel S policy bound n ck keys q s).eval)
    (romUnextractedDraftTypedStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel S policy
      bound n ck keys)
    (fun arg roSt srv hs a roSt' srv' ha => by
      dsimp only [romUnextractedDraftConservationHandlerWord] at ha
      cases hgate : romDraftGate (bound n) keys.1
          (wordROMDraftQueryToTyped d (comLen n) (rowLen n) (wordROMDraftQueryDecoder.decode arg))
          srv with
      | none =>
        rw [hgate] at ha
        supp_cases ha
        exact hs
      | some sp =>
        rw [hgate] at ha
        supp_cases ha [apply_ite ProbComp.eval]
        all_goals
          exact (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
            normDraftStmt normDraftStmt_idem checkRel n ck _ _ roSt hs ‹_›).1)
    (fun arg roSt srv hs => by
      dsimp only [romUnextractedDraftTypedStep]
      simp only [romUnextractedDraftConservationHandlerWord, romDraftWordToTypedHandler,
        romDraftOracleProg, Protocols.VOLE.verifyGatedHandlerProg, StateT.run,
        repWordVOLETraceState, runWith_norm, pmf_norm]
      set qWord := wordROMDraftQueryDecoder.decode arg
      set qTyped := wordROMDraftQueryToTyped d (comLen n) (rowLen n) qWord
      cases hgate : romDraftGate (bound n) keys.1 qTyped srv with
      | none =>
        simp only [repWordVOLETraceState, pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
      | some sp =>
        let prf : WordVOLEITHProof := match qWord with
          | .agreeIssue _ _ => ⟨[], [], [], [], []⟩
          | .issue r => r.proof
          | .spend r => r.proof
        have hprfEq : sp.2 = wordProofToTyped d (comLen n) (rowLen n) prf := by
          cases hq : qWord with
          | agreeIssue _ _ =>
            simp only [qTyped, hq, wordROMDraftQueryToTyped, romDraftGate] at hgate
            cases hgate
          | issue r =>
            simp only [qTyped, hq, wordROMDraftQueryToTyped, romDraftGate] at hgate
            cases hpen : srv.pending[r.ticket]? with
            | none => simp [hpen] at hgate
            | some ag =>
              rw [hpen] at hgate
              dsimp only at hgate
              split_ifs at hgate
              simpa only [prf, hq] using congrArg Prod.snd (Option.some.inj hgate).symm
          | spend r =>
            simp only [qTyped, hq, wordROMDraftQueryToTyped, romDraftGate] at hgate
            split_ifs at hgate
            simpa only [prf, hq] using congrArg Prod.snd (Option.some.inj hgate).symm
        dsimp only
        rw [hprfEq]
        have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel n ck sp.1 prf roSt hs
        dsimp only [repWordVOLETraceState, StateT.run] at hv
        rw [ProbComp.eval_bind, ProbComp.eval_bind, ← hv]
        simp only [pmf_norm, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun vRes => ?_)
        split_ifs <;> simp only [pmf_norm, Prod.map, id_eq, repWordVOLETraceState])
    (fun _ _ _ => by simp only [romUnextractedDraftConservationHandlerWord, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def])
    (fun _ _ _ => by
      simp only [romUnextractedDraftConservationHandlerWord, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map, Function.comp_def]
      rfl)
    (fun _ _ _ => by
      dsimp only [romUnextractedDraftTypedStep]
      simp only [romDraftWordToTypedHandler, romDraftOracleProg,
        Protocols.VOLE.verifyGatedHandlerProg, StateT.run, runWith_norm, pmf_norm,
        Function.comp_def, PMF.map])
    (fun _ _ _ => by
      dsimp only [romUnextractedDraftTypedStep]
      simp only [romDraftWordToTypedHandler, romDraftOracleProg,
        Protocols.VOLE.verifyGatedHandlerProg, StateT.run, runWith_norm, pmf_norm,
        Function.comp_def, PMF.map])
    (A n (encWordPair (keys.1, ck))) ⟨pst₀, [], [], []⟩
  have hmap := congrArg
    (PMF.map fun x : List Bool × _ × _ =>
      ({ publicKey := keys.1, targetCtx := x.1, acceptedQueries := x.2.2.accepted } :
        ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool))) hBisim
  unfold romUnextractedDraftTypedStep at hmap
  rw [PMF.map_comp] at hmap
  simpa only [StateT.run, ProbComp.eval_pure, PMF.map, Function.comp_def, Prod.map, id_eq] using
    hmap

private noncomputable def romDraftToExtractedLhsStep {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ) (n : ℕ) (ck pk : List Bool)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State)) :
    ROMWordOp × List Bool →
      StateT
        ((WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State)
        PMF (List Bool) :=
  fun q ⟨⟨roSt, sh⟩, extSt⟩ =>
    PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
      (ProbOracleComp.runWith
        (fun r ext => ProbOracleComp.runWith oracle
          (encDraftReplyFor (draftQueryDecoder.decode r.2) <$>
            ProbOracleComp.query (draftQueryDecoder.decode r.2)) ext)
        (romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound (n, encWordPair (pk, ck)) q (roSt, sh)) extSt)

private noncomputable def romDraftToExtractedRhsStep {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound : ℕ → ℕ) (n : ℕ) (ck pk : List Bool)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State)) :
    ROMWordOp × List Bool →
      StateT
        ((Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
            (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State)
        PMF (List Bool) :=
  fun q ⟨⟨roSt, sh⟩, extSt⟩ =>
    ProbOracleComp.runWith
      (fun qTyped s =>
        PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consDraftToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
              (bound n) pk qTyped).run s.1) s.2))
      (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n q) ((roSt, sh), extSt)

/-- Straight-line witness decoding matches `extractWitnessFromTrace` under `wordConsDecWitBit`. -/
private theorem wordROMConservationWitness_extract_eq (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (n : ℕ)
    (roSt : WordVOLETraceState d) (prf : WordVOLEITHProof) :
    wordROMConservationWitnessDecoder.decode
        (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1 prf) =
      Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n)
        (repWordVOLETraceState d sdLen comLen rowLen chalLen
          wordROMDraftStmtDecoder.decode n roSt).1
        (wordProofToTyped d (comLen n) (rowLen n) prf) := by
  simpa only [repWordVOLETraceState, Protocols.VOLE.extractWitnessFromTrace,
    wordDecWitBit, wordConsDecWitBit, encBitString_apply] using
    congrArg wordROMConservationWitnessDecoder.decode
      (extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand decWit n roSt.1 prf)

/-- Shared rejected-query bisimulation and invariant-preservation step used by the early-rejection
branches of `eval_runWith_romDraftToExtracted_eq`. -/
private theorem draftRejectBranch_bisim {State β : Type} (enc : β ↪ List Bool)
    {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ} {n : ℕ}
    {roSt : WordVOLETraceState d}
    {sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool)} {s : State}
    {oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State)}
    {extInvNext : State → Prop} (hsMono : extInvNext s)
    (hroInv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt) :
    PMF.map (fun x => (x.1.1,
        (repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
          x.1.2.1, x.1.2.2), x.2))
      (ProbOracleComp.runWith
        (fun (r : Unit × List Bool) ext =>
          PMF.map (Prod.map (encDraftReplyFor (draftQueryDecoder.decode r.2)) id)
            (oracle (draftQueryDecoder.decode r.2) ext))
        (pure (encSilentOption enc none, roSt, sh)) s) =
      PMF.map (fun x => (encSilentOption enc x.1.1, x.1.2, x.2))
        (ProbOracleComp.runWith oracle
          (pure (none, repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt, sh)) s) ∧
    ∀ a ro' sh' ext', (a, (ro', sh'), ext') ∈ (PMF.map (fun x => (x.1.1, x.1.2, x.2))
        (ProbOracleComp.runWith
          (fun (r : Unit × List Bool) ext =>
            PMF.map (Prod.map (encDraftReplyFor (draftQueryDecoder.decode r.2)) id)
              (oracle (draftQueryDecoder.decode r.2) ext))
          (pure (encSilentOption enc none, roSt, sh)) s)).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n ro' ∧
        extInvNext ext' :=
  ⟨by simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def],
    fun _ _ _ _ hm => by
      supp_cases hm [runWith_norm, pmf_norm]
      exact ⟨hroInv, hsMono⟩⟩

/-- Shared verify-extract-reply bisimulation and invariant-preservation step used by both the
`.issue` and `.spend` branches of `eval_runWith_romDraftToExtracted_eq`. -/
private theorem draftVerifyBranch_bisim {State W β : Type} {encβ : β ↪ List Bool} (D : Decoder encβ)
    {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {replyBound n : ℕ} {ck : List Bool}
    {stmt : ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool)}
    {prf : WordVOLEITHProof} {roSt : WordVOLETraceState d}
    {sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool)} {s : State}
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    {extInvNext : State → Prop} (hsMono : extInvNext s)
    (hroInv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt)
    (extract : ROMConservationWitness (List Bool) (List Bool) (List Bool) → Option W)
    (mkQ : W → DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (runQ : W → ProbOracleComp (draftReply (List Bool)) (Option β))
    (mkCons : β → List ℕ)
    (mkAcc : β → ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (hReply : ∀ w,
      PMF.map (Prod.map (encDraftReplyFor (mkQ w)) id) (oracle (mkQ w) s) =
      PMF.map (Prod.map (encSilentOption encβ) id) (ProbOracleComp.runWith oracle (runQ w) s))
    (hStep : ∀ w ans s', (ans, s') ∈ (ProbOracleComp.runWith oracle (runQ w) s).support →
      extInvNext s' ∧ (encSilentOption encβ ans).length ≤ replyBound)
    {onOkL : WordVOLETraceState d →
      FunctionOracleComp Unit
        (List Bool ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)))}
    (hOkL : ∀ ro', onOkL ro' =
      match extract (wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1 prf)) with
      | none => pure (encSilentOption encβ none, (ro', sh))
      | some w =>
          draftExtractQueryWord D d replyBound (encDraftQuery (mkQ w))
            (encSilentOption encβ none) ro' sh mkCons mkAcc)
    {rhs : Bool × Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) →
      PMF (List Bool ×
        (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
            (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool)) × State)}
    (hRhs : ∀ vResT,
      match extract (Protocols.VOLE.extractWitnessFromTrace
          (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt).1
          (wordProofToTyped d (comLen n) (rowLen n) prf)) with
      | none => rhs vResT = PMF.map (fun x => (encSilentOption encβ x.1.1, x.1.2, x.2))
          (ProbOracleComp.runWith oracle (pure (none, (vResT.2, sh))) s)
      | some w => ∃ contR,
          (∀ ans, contR ans = match ans with
            | none => pure (none, (vResT.2, sh))
            | some val => pure (some val, (vResT.2,
                { sh with consumed := mkCons val, accepted := sh.accepted ++ [mkAcc val] }))) ∧
          rhs vResT = PMF.map (fun x => (encSilentOption encβ x.1.1, x.1.2, x.2))
            (ProbOracleComp.runWith oracle
              (if vResT.1 = true then runQ w >>= contR else pure (none, (vResT.2, sh))) s)) :
    ((voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftStmt
        checkRel n ck (encWordROMDraftStmt stmt) prf roSt).eval.bind fun vRes =>
          PMF.map (fun x => (x.1.1,
              (repWordVOLETraceState d sdLen comLen rowLen chalLen
                wordROMDraftStmtDecoder.decode n x.1.2.1, x.1.2.2), x.2))
            (ProbOracleComp.runWith
              (fun (r : Unit × List Bool) ext =>
                PMF.map (Prod.map (encDraftReplyFor (draftQueryDecoder.decode r.2)) id)
                  (oracle (draftQueryDecoder.decode r.2) ext))
              (if vRes.1 = true then onOkL vRes.2
                else pure (encSilentOption encβ none, (vRes.2, sh))) s)) =
      ((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
          stmt (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
        Protocols.VOLE.voleithMemoizeProg
        (repWordVOLETraceState d sdLen comLen rowLen chalLen
          wordROMDraftStmtDecoder.decode n roSt)).eval.bind rhs ∧
      ∀ a ro' sh' ext', (a, (ro', sh'), ext') ∈
        ((voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftStmt
          checkRel n ck (encWordROMDraftStmt stmt) prf roSt).eval.bind fun vRes =>
            PMF.map (fun x => (x.1.1, x.1.2, x.2))
              (ProbOracleComp.runWith
                (fun (r : Unit × List Bool) ext =>
                  PMF.map (Prod.map (encDraftReplyFor (draftQueryDecoder.decode r.2)) id)
                    (oracle (draftQueryDecoder.decode r.2) ext))
                (if vRes.1 = true then onOkL vRes.2
                  else pure (encSilentOption encβ none, (vRes.2, sh))) s)).support →
        WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n ro' ∧
          extInvNext ext' := by
  let lhs := fun vRes : Bool × WordVOLETraceState d =>
    ProbOracleComp.runWith
      (fun (r : Unit × List Bool) ext =>
        PMF.map (Prod.map (encDraftReplyFor (draftQueryDecoder.decode r.2)) id)
          (oracle (draftQueryDecoder.decode r.2) ext))
      (if vRes.1 = true then onOkL vRes.2
        else pure (encSilentOption encβ none, (vRes.2, sh))) s
  have hStepOne : ∀ vRes,
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n vRes.2 →
      PMF.map (fun x => (x.1.1,
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n x.1.2.1, x.1.2.2), x.2)) (lhs vRes) =
        rhs (vRes.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
          wordROMDraftStmtDecoder.decode n vRes.2) ∧
      ∀ a ro' sh' ext', ((a, ro', sh'), ext') ∈ (lhs vRes).support →
        WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n ro' ∧ extInvNext ext' := by
    intro vRes hro1
    have hR := hRhs (vRes.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
      wordROMDraftStmtDecoder.decode n vRes.2)
    dsimp only [lhs]
    by_cases hok : vRes.1 = true
    · simp only [hok, ↓reduceIte, hOkL vRes.2]
      rw [hok] at hR
      rw [← wordROMConservationWitness_extract_eq d sdLen comLen rowLen chalLen expand
        decWit n roSt prf] at hR
      cases he : extract _ with
      | none =>
        simp only [he] at hR
        rw [hR]
        refine ⟨by simp only [runWith_norm, pmf_norm], fun _ _ _ _ hm => ?_⟩
        supp_cases hm [runWith_norm]
        exact ⟨hro1, hsMono⟩
      | some w =>
        simp only [he] at hR
        obtain ⟨contR, hcontR, hReq⟩ := hR
        rw [hReq]
        simp only [↓reduceIte, draftExtractQueryWord, runWith_norm]
        rw [draftQueryDecoder.decode_enc, hReply w]
        simp only [pmf_norm, PMF.map, Function.comp_def, Prod.map, id_eq]
        refine ⟨?_, fun a ro' sh' ext' hm => ?_⟩
        · refine PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hm => ?_
          have hlen := (hStep w ans s' hm).2
          dsimp only
          rw [List.take_of_length_le hlen, (Decoder.option D).decode_enc, hcontR ans]
          cases ans <;> simp only [runWith_norm, pmf_norm]
        · supp_cases hm with ⟨⟨ans, _⟩, hm, hcont⟩
          obtain ⟨hs', hlen⟩ := hStep w ans _ hm
          dsimp only at hcont
          rw [List.take_of_length_le hlen, (Decoder.option D).decode_enc] at hcont
          cases ans with
          | none =>
            supp_cases hcont [runWith_norm]
            exact ⟨hro1, hs'⟩
          | some _ =>
            supp_cases hcont [runWith_norm]
            exact ⟨hro1, hs'⟩
    · refine ⟨?_, fun _ _ _ _ hm => ?_⟩
      · split at hR
        · rw [hR]
          simp only [eq_false hok, ite_false, runWith_norm, pmf_norm]
        · obtain ⟨_, _, hReq⟩ := hR
          rw [hReq]
          simp only [eq_false hok, ite_false, runWith_norm, pmf_norm]
      · simp only [eq_false hok, ite_false] at hm
        supp_cases hm [runWith_norm]
        exact ⟨hro1, hsMono⟩
  have hv := eval_voleithVerifyWord_draftStmt_eq d sdLen comLen rowLen chalLen expand
    chalToIdx checkRel n ck stmt prf roSt hroInv
  dsimp only [StateT.run] at hv
  constructor
  · rw [← hv]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun vRes hvMem => ?_
    have hro1 := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
      normDraftStmt normDraftStmt_idem checkRel n ck _ prf roSt hroInv hvMem).1
    simpa only [lhs, PMF.map, Function.comp_def] using (hStepOne vRes hro1).1
  · intro a ro' sh' ext' hm
    supp_cases hm with ⟨vRes, hvMem, ⟨⟨⟨_, _, _⟩, _⟩, hcont, rfl, ⟨rfl, rfl⟩, rfl⟩⟩
    have hro1 := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
      normDraftStmt normDraftStmt_idem checkRel n ck _ prf roSt hroInv hvMem).1
    exact (hStepOne vRes hro1).2 _ _ _ _ hcont

/-- Exact simulation equality at bit-string word instances: for any query-bounded
`WordROMDraftConservationAdversary` `A` and any external `DraftQuery` oracle whose supported
replies along invariant states fit within `replyBound n`, running
`(extractedDraftAdversaryWordOfROM ... A).toTyped n ck pk` against `oracle` has the exact same
joint `PMF` law as running `DraftROBridge.extractedDraftAdversaryOfROM ...` against `oracle`. -/
theorem eval_runWith_romDraftToExtracted_eq {State : Type}
    {d : ℕ} {sdLen comLen rowLen chalLen pkBound : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {bound replyBound : ℕ → ℕ}
    {A : WordROMDraftConservationAdversary} {n : ℕ} {ck pk : List Bool}
    (hpkLen : pk.length ≤ pkBound n)
    {Q argDecBound : ℕ}
    (hAqb : (A n (encWordPair (pk, ck))).IsQueryBounded Q)
    (hAql : (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q))
    (hArgDec : ∀ w : List Bool, w.length ≤ Q →
      (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode w)).length ≤ argDecBound)
    (oracle : (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → State → PMF (draftReply (List Bool) q × State))
    (extInv : ℕ → State → Prop) (extSt : State)
    (hExtInit : extInv 0 extSt)
    (hExtMono : ∀ k s, extInv k s → extInv (k + 1) s)
    (hExtAgree : ∀ k ctx hint s ans s', k < Q → extInv k s →
      (encProd encBits encBits (ctx, hint)).length ≤ argDecBound →
      (ans, s') ∈ (oracle (.agreeIssue ctx hint) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encIssueAgreement ans).length ≤ replyBound n)
    (hExtIssue : ∀ k ireq s ans s', k < Q → extInv k s →
      ireq.commitment.length ≤ argDecBound →
      (ans, s') ∈ (oracle (.issue ireq) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encBits ans).length ≤ replyBound n)
    (hExtSpend : ∀ k sreq s ans s', k < Q → extInv k s →
      (encProd encBits (encProd encBits (encProd encNat encBits))
        (sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment)).length ≤ argDecBound →
      (ans, s') ∈ (oracle (.spend sreq) s).support →
      extInv (k + 1) s' ∧ (encSilentOption encSpendReply ans).length ≤ replyBound n) :
    ProbOracleComp.runWith oracle
      ((extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A).toTyped n ck pk) extSt =
    ProbOracleComp.runWith oracle
      (extractedDraftAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck) (bound n)
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      extSt := by
  simp only [WordDraftAdversary.toTyped, extractedDraftAdversaryWordOfROM,
    extractedDraftAdversaryOfROM, romDraftAdversaryToTypedBounded, hpkLen, ↓reduceIte,
    romDraftAdversaryToTyped, WordROMDraftConservationAdversary.atKey,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret]
  have hBisim := runWith_romVOLEWord_bisim_of_budget wordROMDraftStmtDecoder
    d sdLen comLen rowLen chalLen n Q
    (romDraftToExtractedLhsStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      bound replyBound n ck pk oracle)
    (romDraftToExtractedRhsStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      bound n ck pk oracle)
    extInv hExtMono (fun k arg roSt sh s hk hargLen hroInv hsInv => ?_)
    (fun _ _ _ _ => by simp only [romDraftToExtractedLhsStep, romDraftVOLEHandlerWord,
      romVOLEHandlerWordWith, runWith_norm, pmf_norm, PMF.map, Function.comp_def])
    (fun _ _ _ _ => by simp only [romDraftToExtractedLhsStep, romDraftVOLEHandlerWord,
      romVOLEHandlerWordWith, runWith_norm, pmf_norm, PMF.map, Function.comp_def]; rfl)
    (fun _ _ _ _ => by simp only [romDraftToExtractedRhsStep, romDraftWordToTypedHandler,
      consDraftToExtractedInner, StateT.run, runWith_norm, pmf_norm, PMF.map, Function.comp_def])
    (fun _ _ _ _ => by simp only [romDraftToExtractedRhsStep, romDraftWordToTypedHandler,
      consDraftToExtractedInner, StateT.run, runWith_norm, pmf_norm, PMF.map, Function.comp_def])
    hAqb hAql ⟨[], [], []⟩ extSt hExtInit
  · unfold romDraftToExtractedLhsStep romDraftToExtractedRhsStep at hBisim
    simpa only [StateT.run, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
      congrArg (PMF.map fun x : List Bool × _ => (x.1, x.2.2)) hBisim
  · have hqdec := hArgDec arg hargLen
    let repRo := repWordVOLETraceState d sdLen comLen rowLen chalLen
      wordROMDraftStmtDecoder.decode n roSt
    simp only [romDraftToExtractedLhsStep, romDraftToExtractedRhsStep, romDraftVOLEHandlerWord,
      romVOLEHandlerWordWith, draftSignBranchWord, romDraftWordToTypedHandler,
      wordPairDecoder.decode_enc]
    cases hq : wordROMDraftQueryDecoder.decode arg with
    | agreeIssue ctx hint =>
      rw [hq, length_encWordROMDraftQuery_agreeIssue] at hqdec
      simp only [draftAgreeBranchWord, wordROMDraftQueryToTyped, consDraftToExtractedInner,
        StateT.run, runWith_norm, pmf_norm, PMF.map, Function.comp_def]
      rw [draftQueryDecoder.decode_enc]
      simp only [encDraftReplyFor, pmf_norm, Prod.map, id_eq, encROMDraftReplyFor]
      refine ⟨PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hm => ?_, fun _ _ _ s' hm => ?_⟩
      · have hlen := (hExtAgree k ctx hint s ans s' hk hsInv (by omega) hm).2
        dsimp only [draftReply] at ans hlen ⊢
        rw [List.take_of_length_le hlen, (Decoder.option issueAgreementDecoder).decode_enc]
        cases ans <;> rfl
      · supp_cases hm with ⟨⟨ans, s'⟩, hm, rfl, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hroInv, (hExtAgree k ctx hint s ans s' hk hsInv (by omega) hm).1⟩
    | issue ireq =>
      rw [hq, length_encWordROMDraftQuery_issue] at hqdec
      simp only [draftIssueBranchWord, wordROMDraftQueryToTyped, consDraftToExtractedInner,
        encROMDraftReplyFor, StateT.run, runWith_norm, pmf_norm]
      rcases hpen : sh.pending[ireq.ticket]? with _ | agreed <;> simp only
      · exact draftRejectBranch_bisim encBits (hExtMono k _ hsInv) hroInv
      · split_ifs with hcond
        · simp only [draftVerifyStep, wordDraftStmt, runWith_norm, pmf_norm, PMF.map_bind]
          let mkI (w : ROMIssueWitness (List Bool) (List Bool)) :=
            DraftIssueRequest.mk ireq.ticket ireq.commitment w.nullifier w.opening
          refine draftVerifyBranch_bisim Decoder.bits (decWit := decWit) oracle
            (hExtMono k _ hsInv) hroInv (fun | .issue w => some w | .spend _ => none)
            (fun w => .issue (mkI w))
            (fun w => ProbOracleComp.query (spec := draftReply (List Bool)) (.issue (mkI w)))
            (fun _ => ireq.ticket :: sh.consumed)
            (fun _ => .issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)
            (fun _ => congrArg _ (ProbOracleComp.runWith_query ..).symm)
            (fun _ ans s' hm => hExtIssue k _ s ans s' hk hsInv
              (by enc_len [mkI, encWordROMDraftIssueRequest_apply] at hqdec ⊢)
              (ProbOracleComp.runWith_query .. ▸ hm)) (fun _ => ?_) fun _ => ?_
          · dsimp only [draftIssueExtractWord]
            cases wordROMConservationWitnessDecoder.decode _ <;> rfl
          · cases Protocols.VOLE.extractWitnessFromTrace (Seed := List Bool) (IV := List Bool)
              (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n) repRo.1
              (wordProofToTyped d (comLen n) (rowLen n) ireq.proof) with
            | spend _ => simp only [ite_self]
            | issue _ => exact ⟨_, fun ans => by cases ans <;> rfl, rfl⟩
        · exact draftRejectBranch_bisim encBits (hExtMono k _ hsInv) hroInv
    | spend sreq =>
      rw [hq, length_encWordROMDraftQuery_spend] at hqdec
      simp only [draftSpendBranchWord, wordROMDraftQueryToTyped, consDraftToExtractedInner,
        encROMDraftReplyFor, StateT.run, runWith_norm, pmf_norm]
      split_ifs with hcond
      · simp only [draftVerifyStep, wordDraftStmt, runWith_norm, pmf_norm, PMF.map_bind]
        let mkS (w : ROMSpendWitness (List Bool) (List Bool) (List Bool)) :=
          DraftSpendRequest.mk sreq.ctx sreq.nullifier sreq.debit sreq.changeCommitment
            w.oldCredit w.oldOpening w.oldRefund w.signature w.newNullifier w.newCredit w.newOpening
        refine draftVerifyBranch_bisim spendReplyDecoder (decWit := decWit) oracle
          (hExtMono k _ hsInv) hroInv (fun | .issue _ => none | .spend w => some w)
          (fun w => .spend (mkS w))
          (fun w => ProbOracleComp.query (spec := draftReply (List Bool)) (.spend (mkS w)))
          (fun _ => sh.consumed) (fun rep => .spend ⟨sreq.ctx, sreq.nullifier, sreq.debit,
            rep.refund, sreq.changeCommitment⟩)
          (fun _ => congrArg _ (ProbOracleComp.runWith_query ..).symm)
          (fun _ ans s' hm => hExtSpend k _ s ans s' hk hsInv
            (by enc_len [mkS, encWordROMDraftSpendRequest_apply] at hqdec ⊢)
            (ProbOracleComp.runWith_query .. ▸ hm)) (fun _ => ?_) fun _ => ?_
        · dsimp only [draftSpendExtractWord]
          cases wordROMConservationWitnessDecoder.decode _ <;> rfl
        · cases Protocols.VOLE.extractWitnessFromTrace (Seed := List Bool) (IV := List Bool)
            (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n) repRo.1
            (wordProofToTyped d (comLen n) (rowLen n) sreq.proof) with
          | issue _ => simp only [ite_self]
          | spend _ => exact ⟨_, fun ans => by cases ans <;> rfl, rfl⟩
      · exact draftRejectBranch_bisim encSpendReply (hExtMono k _ hsInv) hroInv

/-- Conditional single-repetition transfer bound (not the cited end-to-end VOLE-ACT security
theorem): if `S` is EUF-CMA, `H` is collision resistant and poly-time, `policy` and `bound` are
efficient, the VOLE parameters are poly-time with negligible `2 ^ (-comLen n)`, the
single-repetition check has `VOLEITHSoundnessError` `ε_rel`, and the `IsOraclePPT` word-level
draft-issuer ROM adversary `A` makes at most `m_proof n` proof-carrying queries (`.issue`/`.spend`,
charging `0` to `.agreeIssue`) and `Q_FS n` Fiat–Shamir queries (with leaf-query and polynomial
total-query caps derived uniformly from `hA` and `S.keyGen_ppt`), then
`romUnextractedDraftConservationWordGame` advantage is bounded by
`neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n` for a negligible function `neg`. The bound is
informative when `((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n < 1`; as `accept_le_of_soundnessError`
shows, at constant depth `d`, any statement with a non-witness in the image of `decWit` is
accepted with probability at most `2 ^ d * ε_rel n` for every prover. Multi-repetition soundness
remains open under #7068. -/
theorem romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    {PolicyState : Type} {encP : PolicyState ↪ List Bool}
    (policy : WordIssuerPolicy PolicyState encP) {policyGrowth : ℕ → List Bool → ℕ}
    (hpolicy : policy.IsPPT policyGrowth)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible fun n => (2 ^ comLen n)⁻¹)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck,
      Protocols.VOLE.VOLEITHSoundnessError (wordConsDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (romDraftConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) (bound n))
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
        (ε_rel n))
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A)
    (m_proof Q_FS : ℕ → ℕ)
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romDraftWordVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedDraftConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S policy bound A n).eval ≤
        neg n + ((Q_FS n + m_proof n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨dc, dd, hdecBound⟩ :=
    wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  let pkBound (n : ℕ) := cpk * (n + 1) ^ dpk
  let Q (n : ℕ) := qC * (n + (2 * pkBound n + 2 * n + 2) + 2) ^ qD
  let argDecBound (n : ℕ) := dc * (Q n + 1) ^ dd
  have hQPolyB : PolyBounded (fun n : ℕ => n) Q := by
    dsimp only [Q, pkBound]
    growth_poly
  obtain ⟨pStep, replyBound, hreplyPoly, hStepAll⟩ :=
    IssuerBridge.draftIssuerOracle_reply_polyBound S policy hpolicy Q argDecBound hQPolyB
      (by dsimp only [argDecBound, Q, pkBound]; growth_poly)
  have hQPoly : PolynomiallyBounded Q := polynomiallyBounded_iff_le.mpr hQPolyB.exists_le
  have hpkBound n pk sk (hm : (pk, sk) ∈ (S.keyGen n).eval.support) : pk.length ≤ pkBound n :=
    (by enc_len : pk.length ≤ (encProd encBits encBits (pk, sk)).length).trans
      (by simpa only [encUnary_apply, List.length_replicate] using hpkRaw n (pk, sk) hm)
  let m' (n : ℕ) := min (m_proof n) (Q n)
  let qFS' (n : ℕ) := min (Q_FS n) (Q n)
  have hMinPoly (f : ℕ → ℕ) : PolynomiallyBounded (fun n => min (f n) (Q n)) := by
    obtain ⟨c, e, hQle⟩ := polynomiallyBounded_iff_le.mp hQPoly
    exact polynomiallyBounded_iff_le.mpr ⟨c, e, fun n => (Nat.min_le_right _ _).trans (hQle n)⟩
  let Aext := extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit
    chalToIdx checkRel bound replyBound A
  have hAext : IsOraclePPT encBits Aext :=
    isOraclePPT_extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen
      hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel bound
      hbound replyBound hreplyPoly A hA
  refine ⟨fun n =>
      Game.succProbability (extractedDraftConservationWordGame S H policy bound Aext n).eval +
        voleithComSlack d comLen Q qFS' m' n,
    (negligible_extractedDraftConservationWordGame S hS H hH hHCR policy hpolicy bound hbound
      Aext hAext).add_fun
      (negligible_voleithComSlack d hcomNeg (hMinPoly m_proof) hQPoly (hMinPoly Q_FS)),
    fun n => ?_⟩
  refine (succProbability_le_add_of_ennreal (PMF.apply_ne_top _ _) (a := _)
    (b := ((qFS' n + m' n : ℕ) : ℝ≥0) * ε_rel n) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _))) zero_le))
  dsimp only [voleithComSlack]
  rw [← voleithKSBound_eq_slack_add d (comLen n) (Q n) (qFS' n) (m' n) (ε_rel n)]
  dsimp only [romUnextractedDraftConservationWordGame, extractedDraftConservationWordGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_apply_le_add_const_on_support _ true fun ck hckMem => ?_
  let com := Conservation.wordNoteCom H n ck
  let Spair := Conservation.pairScheme S Conservation.wordTag n
  let pol := policy.policy n ck
  let Atyped := romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck
  have hckLen : ck.length ≤ n :=
    (BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList _ ▸ hckMem)).le
  have hAQ pk (hpkL : pk.length ≤ pkBound n) :
      (A n (encWordPair (pk, ck))).IsQueryBounded (Q n) ∧
        (A n (encWordPair (pk, ck))).QueriesSatisfy (fun q => q.2.length ≤ Q n) :=
    have hQle : qC * (n + (encWordPair (pk, ck)).length + 2) ^ qD ≤ Q n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encWordPair]) _)
    ⟨(hqb n _).1.mono hQle, (hqb n _).2.mono fun _ h => h.trans hQle⟩
  have hcb := isCostBounded_romDraftAdversaryToTypedBounded_of_queryBounded d sdLen comLen rowLen
    chalLen pkBound (A := A) (Q := Q) (m_proof := m_proof) (Q_FS := Q_FS) n ck
    (fun pk hpkL => (hAQ pk hpkL).1) (fun pk _ => hm n pk ck) (fun pk _ => hfs n pk ck)
  have hMain := unextractedDraftConservationExperiment_succProbability_le_extracted
    (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
    (wordChalToIdxBit d chalLen chalToIdx n) com Prod.mk Spair pol
    (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
    (bound := bound n) (hSound n ck) Atyped (m_proof := m' n) (Q_leaf := Q n) (Q_FS := qFS' n)
    (fun pk => (hcb pk).1) (fun pk => (hcb pk).2.1) (fun pk => (hcb pk).2.2)
  have hLhsEq := congrArg (fun p => (PMF.map romConservationAccept p) true)
    (eval_runROMUnextractedDraftConservation_eq d sdLen comLen rowLen chalLen pkBound
      expand chalToIdx checkRel S policy bound A n ck (hpkBound n))
  have hBoundEnn := ENNReal.coe_le_coe.mpr hMain
  simp only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    romUnextractedDraftConservationExperiment, ProbComp.eval_map] at hBoundEnn
  rw [← hLhsEq] at hBoundEnn
  refine hBoundEnn.trans_eq (congrArg (· + _) (congrArg (fun p : PMF Bool => p true) ?_))
  unfold extractedDraftConservationExperiment runExtractedDraftConservation
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState]
  refine congrArg (PMF.map extractedDraftConservationAccept)
    (PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
      PMF.bind_congr_on_support _ _ _ fun pst₀ hpst₀ => ?_)
  have hpkL := hpkBound n keys.1 keys.2 hkeys
  obtain ⟨hAqb, hAql⟩ := hAQ keys.1 hpkL
  let hS := hStepAll n keys.1 keys.2 ck pst₀ hkeys hckLen hpst₀
  congr 1
  exact (eval_runWith_romDraftToExtracted_eq hpkL hAqb hAql
    (fun w _ => (hdecBound w).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encBits_apply]) _)))
    (fun q st => ((draftIssuerOracle com Prod.mk Spair pol (bound n) keys q).run st).eval)
    (fun k ist => (encP ist.policyState).length ≤ (encP pst₀).length + k * pStep n ∧
      ist.pending.length ≤ k)
    ⟨pst₀, [], [], []⟩ ⟨by simp, by simp⟩
    (fun k _ ⟨h1, h2⟩ => ⟨by nlinarith [Nat.succ_mul k (pStep n)], by omega⟩)
    (fun k _ _ _ _ _ hk ⟨h1, h2⟩ => (hS k _ hk h1 h2).1 _ _ _ _ _ _)
    (fun k _ _ _ _ hk ⟨h1, h2⟩ => (hS k _ hk h1 h2).2.1 _ _ _ _ _)
    (fun k _ _ _ _ hk ⟨h1, h2⟩ => (hS k _ hk h1 h2).2.2 _ _ _ _ _)).symm

end

end Cslib.Crypto.AnonymousToken
