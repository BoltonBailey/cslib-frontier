/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.Basic`

Realizes the straight-line `AnonymousToken.Basic` VOLEitH token extraction reduction
(`extractedForgerWordOfROM`) in word-level strict oracle PPT
(`isOraclePPT_extractedForgerWordOfROM`), proves exact `PMF` equivalence with
`ROBridge.extractedForgerOfROM` (`eval_runWith_romToExtracted_eq`), and derives the conditional
single-repetition bound
`romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError` (not the
cited end-to-end VOLE-ACT security theorem: as `accept_le_of_soundnessError` shows, at constant
`d`, any statement with a non-witness in the image of `decWit` is accepted with probability at most
`2 ^ d * ε_rel n` for every prover; multi-repetition soundness remains open under #7068).
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

@[expose] public section

/-- Word-level issuance request paired with a VOLE-in-the-head proof of opening knowledge. -/
structure WordROMTokenRequest where
  /-- Requested token message word. -/
  message : List Bool
  /-- Target digest word for the blind/unextracted issuance query. -/
  target : List Bool
  /-- Word-level VOLEitH opening proof attached to the issuance query. -/
  proof : WordVOLEITHProof

/-- Binary encoding of `WordROMTokenRequest`. -/
dec_structure encWordROMTokenRequest wordROMTokenRequestDecoder : WordROMTokenRequest where
  message : Decoder.bits,
  target : Decoder.bits,
  proof : wordVOLEITHProofDecoder

/-- Statement word `(message, target)` associated to a word-level token issuance request. -/
def wordTokenStmt (r : WordROMTokenRequest) : List Bool :=
  encWordPair (r.message, r.target)

/-- Typed `ROMTokenRequest` view of a word-level token issuance request. -/
def wordROMTokenRequestToTyped (d comLen rowLen : ℕ) (r : WordROMTokenRequest) :
    ROMTokenRequest (List Bool) (List Bool)
      d comLen rowLen (List Bool) (List Bool) (List Bool) where
  message := r.message
  target := r.target
  proof := wordProofToTyped d comLen rowLen r.proof

/-- Word-level oracle-PPT adversary against the VOLE-in-the-head unextracted token experiment,
taking `(n, encWordPair (pk, ck))` and issuing `ROMWordOp` queries (`sign`, `leaf`, `fs`). -/
abbrev WordROMTokenAdversary :=
  ℕ → List Bool →
    Probability.FunctionOracleComp ROMWordOp (Token (List Bool) (List Bool) (List Bool))

/-- Fix the commitment key `ck` in a word-level unextracted token adversary's input. -/
def WordROMTokenAdversary.atKey (A : WordROMTokenAdversary) (ck : List Bool) :
    WordROMTokenAdversary :=
  fun n spk => A n (encWordPair (spk, ck))

end

public section

/-- Simulate a single `ROMWordOp` query into the typed `ROMTokenSpec` interface. -/
private noncomputable abbrev tokenWordToTypedHandler (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ) :=
  romWordToTypedHandler
    (SignSpec := ROMTokenSignSpec (List Bool) (List Bool) d (comLen n) (rowLen n)
      (List Bool) (List Bool) (List Bool) (List Bool))
    d sdLen comLen rowLen chalLen (Decoder.pair Decoder.bits Decoder.bits).decode
    (fun arg => wordROMTokenRequestToTyped d (comLen n) (rowLen n)
      (wordROMTokenRequestDecoder.decode arg))
    (fun _ => encSilentOption encBits) n

/-- Bounded-key wrapper around `romWordToTypedHandler` simulation yielding uniform `∀ pk` query
costs for `ROBridge.unextractedTokenExperiment_succProbability_le`. -/
noncomputable def romTokenAdversaryToTypedBounded (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMTokenAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMTokenSpec (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (Token (List Bool) (List Bool) (List Bool)) :=
  if pk.length ≤ pkBound n ∧ ck.length ≤ n then
    ProbOracleComp.simulate (tokenWordToTypedHandler d sdLen comLen rowLen chalLen n)
      (A n (encWordPair (pk, ck)))
  else pure { payload := { message := [], opening := [] }, signature := [] }

/-- Signature branch of the word-level VOLEitH token handler `romVOLEHandlerWord`. -/
private noncomputable def tokenSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (caller : ℕ × List Bool) (reqWord : List Bool) (roSt : WordVOLETraceState d) :
    Probability.FunctionOracleComp Unit (List Bool × WordVOLETraceState d) :=
  let r := wordROMTokenRequestDecoder.decode reqWord
  let normStmt := fun w => encWordPair ((Decoder.pair Decoder.bits Decoder.bits).decode w)
  let ck := ((Decoder.pair Decoder.bits Decoder.bits).decode caller.2).2
  do
    let vRes ← ProbOracleComp.sample
      (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normStmt checkRel
        caller.1 ck (wordTokenStmt r) r.proof roSt)
    if vRes.1 = true then do
      let openStar :=
        extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit caller.1 roSt.1 r.proof
      let cap := sigCap caller.1 ck r.message openStar
      let payload := encWordPayload { message := r.message, opening := openStar }
      let sig ← List.take cap <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), payload)
      pure (encSilentOption encBits (some sig), vRes.2)
    else
      pure (encSilentOption encBits none, vRes.2)

/-- Word-level `romVOLEHandlerWord` implementation backing
`isOraclePPT_extractedForgerWordOfROM`. -/
private noncomputable def extractedForgerWordOfROMImpl (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (A : WordROMTokenAdversary) : WordExtractedForgerOf (List Bool) :=
  let normStmt := fun w => encWordPair ((Decoder.pair Decoder.bits Decoder.bits).decode w)
  fun n inp =>
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt
            (tokenSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
              sigCap) (n, inp)))
        (A n inp)).run ([], [])

/-- Word-level straight-line VOLE-in-the-head extractor wrapping `extractedForgerOfROM`:
translates a `WordROMTokenAdversary` into a `WordExtractedForgerOf (List Bool)` over signing
oracle `Unit` with `sigCap` reply truncation. -/
noncomputable def extractedForgerWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (A : WordROMTokenAdversary) : WordExtractedForgerOf (List Bool) :=
  fun n inp =>
    let ck := ((Decoder.pair Decoder.bits Decoder.bits).decode inp).2
    let Atyped : List Bool →
        ProbOracleComp
          (ROMTokenSpec (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
          (Token (List Bool) (List Bool) (List Bool)) :=
      fun _ => ProbOracleComp.simulate (tokenWordToTypedHandler d sdLen comLen rowLen chalLen n)
        (A n inp)
    ProbOracleComp.simulate
      (fun payload : Payload (List Bool) (List Bool) =>
        List.take (sigCap n ck payload.message payload.opening) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encWordPayload payload))
      (extractedForgerOfROM
        (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) Atyped [])

end

@[expose] public section

private theorem runWith_extractedForgerWordOfROMImpl_eq {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (A : WordROMTokenAdversary) (n : ℕ) (inp : List Bool) (s0 : State) :
    ProbOracleComp.runWith oracle
      (extractedForgerWordOfROMImpl d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigCap A n inp) s0 =
    ProbOracleComp.runWith oracle
      (extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigCap A n inp) s0 := by
  let encPairBB := Decoder.bits.pair Decoder.bits
  let ck := (encPairBB.decode inp).2
  dsimp only [extractedForgerWordOfROMImpl, extractedForgerWordOfROM, extractedForgerOfROM]
  refine runWith_romVOLEHandlerWord_eq_simulate encPairBB d sdLen comLen rowLen chalLen n
    (tokenSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel sigCap)
    (fun arg => wordROMTokenRequestToTyped d (comLen n) (rowLen n)
      (wordROMTokenRequestDecoder.decode arg))
    (fun _ => encSilentOption encBits)
    (fun p => List.take (sigCap n ck p.message p.opening) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encWordPayload p))
    (romToExtractedInner (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
      (wordChalToIdxBit d chalLen chalToIdx n)
      (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck))
    (fun _ _ => rfl) oracle inp (fun arg roSt st hs _ roSt' _ ha => ?_)
    (fun arg roSt st hs => ?_) (A n inp) s0
  · supp_cases ha [tokenSignBranchWord, runWith_norm] with ⟨vRes, hvRes, hcont⟩
    have hsup := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
      (fun w => encWordPair (encPairBB.decode w))
      (fun w => congrArg encWordPair (encPairBB.decode_enc _)) checkRel n _ _ _ roSt hs hvRes).1
    split_ifs at hcont <;> supp_cases hcont [runWith_norm] <;> exact hsup
  · have hv := eval_voleithVerifyWord_enc_eq encPairBB d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel n ck ((wordROMTokenRequestDecoder.decode arg).message,
        (wordROMTokenRequestDecoder.decode arg).target)
      (wordROMTokenRequestDecoder.decode arg).proof roSt hs
    dsimp only [tokenSignBranchWord, romToExtractedInner, wordTokenStmt,
      wordROMTokenRequestToTyped, ROMTokenRequest.stmt, StateT.run, repWordVOLETraceState,
      encPairBB, ck] at hv ⊢
    simp only [runWith_norm, pmf_norm]
    rw [← hv]
    simp only [pmf_norm]
    peel_binds vRes
    by_cases hok : vRes.1 = true
    · simp only [hok, ↓reduceIte, runWith_norm, pmf_norm]
      rw [← extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand decWit n roSt.1
        (wordROMTokenRequestDecoder.decode arg).proof]
    · simp only [eq_false hok, ite_false, runWith_norm, pmf_norm]

/-- Straight-line extraction of any efficient `WordROMTokenAdversary` preserves `IsOraclePPT`
into `WordExtractedForgerOf (List Bool)`. -/
theorem isOraclePPT_extractedForgerWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (decWit : ℕ → List Bool → List Bool)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × (Fin d → List Bool) ×
            List Bool × List Bool × List Bool =>
          checkRel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (encProd encUnary (encProd encBits (encProd encBits
          (encProd (encPi encBits) encVOLECheckTail)))) encBool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (hsigCap :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool => sigCap p.1 p.2.1 p.2.2.1 p.2.2.2)
        encTargetArgs encUnary)
    {A : WordROMTokenAdversary} (hA : Probability.IsOraclePPT encWordToken A) :
    Probability.IsOraclePPT encWordToken
      (extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        sigCap A) := by
  let encPairBB := Decoder.pair Decoder.bits Decoder.bits
  let normStmt := fun w => encWordPair (encPairBB.decode w)
  have hnormStmt : ComputableInPolyTime normStmt encBits encBits := by
    realize_ppt [normStmt, encPairBB]
  let signBranch :=
    tokenSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel sigCap
  let encSignIn := encProd encParamInput (encProd encBits (encWordVOLETraceState d))
  let encOut := encProd encBits (encWordVOLETraceState d)
  have hcheckRelAssoc :
      ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
            List Bool × List Bool × List Bool =>
          checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        (encProd encParamInput (encProd encBits
          (encProd (encWordCols d) (encProd encBits (encProd encBits encBits))))) encBool := by
    realize_ppt
  have hsignBranch :
      IsOraclePPTOn encSignIn encOut fun x => signBranch x.1 x.2.1 x.2.2 := by
    have _ := isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
      hnormStmt hcheckRelAssoc
    have _ := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen hexpand
      hdecWit
    realize_ppt [signBranch, tokenSignBranchWord, wordTokenStmt]
  let signStmt : (ℕ × List Bool) → List Bool → List Bool := fun _ reqWord =>
    wordTokenStmt (wordROMTokenRequestDecoder.decode reqWord)
  let signPrf : List Bool → WordVOLEITHProof := fun reqWord =>
    (wordROMTokenRequestDecoder.decode reqWord).proof
  let signGrowth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normStmt caller.1
      (signStmt caller reqWord) (signPrf reqWord)
  have hsignGrowth :
      PolyBounded (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
        fun p => signGrowth p.1 p.2 :=
    polyBounded_voleithVerifyWordGrowth d hsdLen hcomLen hrowLen hchalLen hnormStmt
      signStmt (by realize_ppt [signStmt, wordTokenStmt]) signPrf (by realize_ppt [signPrf])
  have himpl : Probability.IsOraclePPT encWordToken
      (extractedForgerWordOfROMImpl d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        sigCap A) :=
    isOraclePPT_run_romVOLEHandlerWord d sdLen comLen rowLen chalLen
      hsdLen hcomLen hrowLen hchalLen hnormStmt
      (fun w => congrArg encWordPair (encPairBB.decode_enc _))
      hsignBranch signGrowth hsignGrowth (fun caller reqWord roSt hInv res hres => by
        supp_cases hres [signBranch, tokenSignBranchWord, OracleComp.support,
          ProbOracleComp.support_sample]
        all_goals
          exact voleithVerifyWord_support_growth d sdLen comLen rowLen chalLen expand
            chalToIdx normStmt (fun w => congrArg encWordPair (encPairBB.decode_enc _)) checkRel
            caller.1 ((encPairBB.decode caller.2).2) (signStmt caller reqWord) (signPrf reqWord)
            roSt hInv ‹_›) hA
  exact himpl.congr fun n inp State oracle s0 =>
    runWith_extractedForgerWordOfROMImpl_eq oracle d sdLen comLen rowLen chalLen expand decWit
      chalToIdx checkRel sigCap A n inp s0

/-!
### 3b. `AnonymousToken.Basic` PMF correspondence and unextracted ROM security
-/


/-- Word-level stateful oracle handler for the unextracted anonymous-token issuance game,
answering `.sign`, `.leaf`, and `.fs` queries against `WordVOLETraceState d × List (List Bool)`. -/
noncomputable def romUnextractedTokenHandlerWord (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ) (expand : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (n : ℕ) (ck sk : List Bool)
    (q : ROMWordOp × List Bool) :
    StateT (WordVOLETraceState d × List (List Bool)) ProbComp (List Bool) :=
  verifyGatedHandlerWord (Decoder.bits.pair Decoder.bits)
    (Resp := ROMTokenSignSpec (List Bool) (List Bool) d (comLen n) (rowLen n)
      (List Bool) (List Bool) (List Bool) (List Bool))
    d sdLen comLen rowLen chalLen expand chalToIdx checkRel
    (fun arg => wordROMTokenRequestToTyped d (comLen n) (rowLen n)
      (wordROMTokenRequestDecoder.decode arg))
    (fun _ => encSilentOption encBits)
    (fun arg _ =>
      let r := wordROMTokenRequestDecoder.decode arg
      some ((r.message, r.target), r.proof))
    (fun _ msgs => pure (none, msgs)) (fun _ => none)
    (fun req msgs => (S.sign sk req.target).map fun sig => (some sig, msgs ++ [req.message]))
    n ck q

/-- Execute a word-level adversary `A` against `romUnextractedTokenHandlerWord` at commitment key
`ck` and security parameter `n`. -/
noncomputable def runROMUnextractedTokenWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMTokenExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let ⟨output, _, signedMessages⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedTokenHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S n ck keys.2)).run (([], []), [])
  pure { publicKey := keys.1, output := output, signedMessages := signedMessages }

/-- Word-level unextracted anonymous-token unforgeability game in the random oracle model:
samples commitment key `ck ← BitString.sampleList n`, runs `runROMUnextractedTokenWord`, and
checks `romTokenAccept` against `wordPayloadTarget H n ck`. -/
noncomputable def romUnextractedTokenWordGame (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (A : WordROMTokenAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedTokenWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S A n ck
  pure (romTokenAccept (S.toScheme n) (wordPayloadTarget H n ck) run)


private theorem eval_runROMUnextractedToken_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool)
    (hck : ck.length ≤ n)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedTokenWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S A n ck).eval =
      (runROMUnextractedToken
        (wordExpandBit sdLen rowLen expand n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (S.toScheme n)
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  dsimp only [runROMUnextractedTokenWord, runROMUnextractedToken, WordSignatureScheme.toScheme]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  peel_binds keys
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 keys_mem
  rw [romTokenAdversaryToTypedBounded]
  simp only [hpkLen, hck, and_self, ↓reduceIte]
  have hBisim := eval_runState_verifyGatedHandlerWord_eq (Decoder.bits.pair Decoder.bits)
    (Resp := ROMTokenSignSpec (List Bool) (List Bool) d (comLen n) (rowLen n)
      (List Bool) (List Bool) (List Bool) (List Bool))
    d sdLen comLen rowLen chalLen expand chalToIdx checkRel
    (fun arg => wordROMTokenRequestToTyped d (comLen n) (rowLen n)
      (wordROMTokenRequestDecoder.decode arg))
    (fun _ => encSilentOption encBits) n ck
    (fun arg _ =>
      let r := wordROMTokenRequestDecoder.decode arg
      some ((r.message, r.target), r.proof))
    (fun req _ => some (req.stmt, req.proof)) (fun _ _ => rfl)
    (fun _ msgs => pure (none, msgs)) (fun _ => none)
    (romTokenAcceptReal (S.toScheme n) keys)
    (A n (encWordPair (keys.1, ck))) []
  have hBisim' := congrArg (PMF.map fun res : Token (List Bool) (List Bool) (List Bool) × _ × _ =>
    ({ publicKey := keys.1, output := res.1, signedMessages := res.2.2 } :
      ROMTokenExecution (List Bool) (List Bool) (List Bool) (List Bool))) hBisim
  rw [PMF.map_comp] at hBisim'
  unfold romUnextractedTokenHandlerWord
  unfold romTokenAcceptReal at hBisim' ⊢
  simpa only [WordSignatureScheme.toScheme, PMF.map, Function.comp_def, Prod.map, id_eq] using
    hBisim'

private theorem eval_runWith_romToExtracted_eq {State : Type}
    (oracle : Payload (List Bool) (List Bool) → StateT State PMF (List Bool))
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (A : WordROMTokenAdversary) (n : ℕ) (ck pk : List Bool) (s0 : State)
    (hpk : pk.length ≤ pkBound n) (hck : ck.length ≤ n)
    (hsigBound : ∀ p st sig st', (sig, st') ∈ (oracle p st).support →
      sig.length ≤ sigCap n ck p.message p.opening) :
    ProbOracleComp.runWith oracle
      (WordExtractedForgerOf.toTyped Decoder.bits
        ((extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel sigCap A).atKey ck) n pk) s0 =
    ProbOracleComp.runWith oracle
      (extractedForgerOfROM
        (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      s0 := by
  simp only [WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    extractedForgerWordOfROM, (Decoder.bits.pair Decoder.bits).decode_enc, runWith_norm]
  have hA :
      extractedForgerOfROM (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (fun _ : List Bool => ProbOracleComp.simulate
          (tokenWordToTypedHandler d sdLen comLen rowLen chalLen n)
          (A n (encWordPair (pk, ck)))) ([] : List Bool) =
      extractedForgerOfROM (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk := by
    simp only [extractedForgerOfROM, romTokenAdversaryToTypedBounded, hpk, hck, and_self,
      ↓reduceIte]
  rw [hA]
  congr 1
  funext payload st
  simp only [(payloadDecoderOf Decoder.bits).decode_enc, pmf_norm, PMF.map, Function.comp_def]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨sig, st'⟩ hs => ?_).trans (PMF.bind_pure _)
  simp only [Prod.map, id_eq, List.take_of_length_le (hsigBound payload st sig st' hs)]


private theorem eval_extractedTokenExperiment_romToExtracted_eq
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (hpkBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool) (hck : ck.length ≤ n) :
    (extractedExperiment (S.toScheme n) (wordPayloadTarget H n ck)
      (WordExtractedForgerOf.toTyped Decoder.bits
        ((extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel
          (fun n' ck' msg' op' => sigBound n' (wordPayloadTarget H n' ck' msg' op').length)
          A).atKey ck) n)).eval =
      (extractedExperiment (S.toScheme n) (wordPayloadTarget H n ck)
        (extractedForgerOfROM (wordExpandBit sdLen rowLen expand n)
          (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
          (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck))).eval :=
  by
  let sigCap : ℕ → List Bool → List Bool → List Bool → ℕ :=
    fun n' ck' msg' op' => sigBound n' (wordPayloadTarget H n' ck' msg' op').length
  unfold extractedExperiment runExtracted
  simp only [WordSignatureScheme.toScheme, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runLog, ProbOracleComp.eval_runState]
  refine congrArg (PMF.map (extractedAccept (S.toScheme n) (wordPayloadTarget H n ck))) ?_
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hpkLen := hpkBound n keys.1 keys.2 hkeys
  congr 1
  simpa only [ProbComp.eval_map] using eval_runWith_romToExtracted_eq
    (fun q state => ((fun r => (r, state ++ [(q, r)])) <$>
      S.sign keys.2 (wordPayloadTarget H n ck q.message q.opening)).eval)
    d sdLen comLen rowLen chalLen pkBound expand decWit chalToIdx checkRel sigCap A n ck
    keys.1 [] hpkLen hck (fun p st sig st' hs => by
      supp_cases hs
      exact hsigBound n keys.1 keys.2 hkeys _ _ ‹_›)

/-- Conditional single-repetition transfer bound (not the cited end-to-end VOLE-ACT security
theorem): if `S` is EUF-CMA, `H` is collision resistant and poly-time, the VOLE parameters are
poly-time with negligible `2 ^ (-comLen n)`, the single-repetition check has
`VOLEITHSoundnessError` `ε_rel`, and the `IsOraclePPT` word-level ROM adversary `A` makes at most
`m n` signing queries, `Q_leaf n` leaf queries, and `Q_FS n` Fiat–Shamir queries (each
polynomially bounded), then `romUnextractedTokenWordGame` advantage is bounded by
`neg n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n` for a negligible function `neg`. The bound is
informative when `((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n < 1`; as `accept_le_of_soundnessError`
shows, at constant depth `d`, any statement with a non-witness in the image of `decWit` is
accepted with probability at most `2 ^ d * ε_rel n` for every prover. Multi-repetition soundness
remains open under #7068. -/
theorem romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible (fun n => ((2 : ℝ≥0) ^ comLen n)⁻¹))
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (decWit : ℕ → List Bool → List Bool)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × (Fin d → List Bool) ×
            List Bool × List Bool × List Bool =>
          checkRel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (encProd encUnary (encProd encBits (encProd encBits
          (encProd (encPi encBits) encVOLECheckTail)))) encBool)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck, Protocols.VOLE.VOLEITHSoundnessError
      (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
      (romTokenRel (wordPayloadTarget H n ck))
      (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) (ε_rel n))
    (A : WordROMTokenAdversary) (hA : Probability.IsOraclePPT encWordToken A)
    (m Q_leaf Q_FS : ℕ → ℕ)
    (hmPoly : PolynomiallyBounded m) (hQleafPoly : PolynomiallyBounded Q_leaf)
    (hQFSPoly : PolynomiallyBounded Q_FS)
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .sign)) (A n (encWordPair (pk, ck))) (m n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedTokenWordGame d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          S H A n).eval ≤ neg n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨pkBound, hpkBound⟩ := exists_keyGen_pk_length_bound S
  let sigCap := fun n ck msg op => sigBound n (wordPayloadTarget H n ck msg op).length
  have hsigCap : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => sigCap p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTargetArgs encUnary := by
    realize_ppt [sigCap, wordPayloadTarget, encTargetArgs, encTargetArgsOf]
  let F := extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
    checkRel sigCap A
  have hFPPT : Probability.IsOraclePPT encWordToken F :=
    isOraclePPT_extractedForgerWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
      hchalLen expand hexpand decWit hdecWit chalToIdx hchalToIdx checkRel hcheckRel sigCap
      hsigCap hA
  have hExtNeg :
      Negligible (fun n => Game.succProbability (ProbComp.eval (extractedTokenWordGame S H F n))) :=
    negligible_extractedTokenWordGame S hS H hH hHCR F hFPPT
  have hqCost (n : ℕ) (ck pk : List Bool) :=
    isCostBounded_romWordToTypedBounded d sdLen comLen rowLen chalLen
      (Decoder.pair Decoder.bits Decoder.bits).decode
      (fun arg => wordROMTokenRequestToTyped d (comLen n) (rowLen n)
        (wordROMTokenRequestDecoder.decode arg))
      (fun _ => encSilentOption encBits) n (guard := pk.length ≤ pkBound n ∧ ck.length ≤ n)
      { payload := { message := [], opening := [] }, signature := [] }
      (A n (encWordPair (pk, ck)))
      (signCostIn := romWordOpCost .sign) (signCostOut := fun _ => 1)
      (fun _ => by simp [romWordOpCost])
      (fun _ => hm n pk ck) (fun _ => hleaf n pk ck) (fun _ => hfs n pk ck)
  refine ⟨fun n =>
      Game.succProbability (extractedTokenWordGame S H F n).eval +
        voleithComSlack d comLen Q_leaf Q_FS m n,
    hExtNeg.add_fun (negligible_voleithComSlack d hcomNeg hmPoly hQleafPoly hQFSPoly), fun n => ?_⟩
  refine succProbability_le_add_of_ennreal (PMF.apply_ne_top _ _) ?_
  dsimp only [voleithComSlack]
  rw [← voleithKSBound_eq_slack_add d (comLen n) (Q_leaf n) (Q_FS n) (m n) (ε_rel n)]
  dsimp only [romUnextractedTokenWordGame]
  rw [ProbComp.eval_bind, eval_extractedTokenWordGame_eq S H F n]
  refine Cslib.Probability.PMF.bind_apply_le_add_const_on_support _ true fun ck hckMem => ?_
  have hckLen : ck.length ≤ n :=
    (BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList _ ▸ hckMem)).le
  have hMain := unextractedTokenExperiment_succProbability_le_extracted
    (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
    (wordChalToIdxBit d chalLen chalToIdx n) (S.toScheme n) (wordPayloadTarget H n ck)
    (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) (hSound n ck)
    (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
    (m := m n) (Q_leaf := Q_leaf n) (Q_FS := Q_FS n)
    (fun pk => (hqCost n ck pk).1) (fun pk => (hqCost n ck pk).2.1)
    (fun pk => (hqCost n ck pk).2.2)
  have hLhsEq := congrArg
    (fun p => (PMF.map (romTokenAccept (S.toScheme n) (wordPayloadTarget H n ck)) p) true)
    (eval_runROMUnextractedToken_eq d sdLen comLen rowLen chalLen pkBound expand chalToIdx
      checkRel S A n ck hckLen (hpkBound n))
  have hExtEq := eval_extractedTokenExperiment_romToExtracted_eq S H sigBound
    (fun m pk sk hk => hsigBound m (pk, sk) hk) d sdLen comLen rowLen chalLen pkBound hpkBound
    expand decWit chalToIdx checkRel A n ck hckLen
  have hBoundEnn := ENNReal.coe_le_coe.mpr hMain
  simp only [Experiment.succProbability, Game.succProbability, ENNReal.coe_add,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), romUnextractedTokenExperiment,
    ProbComp.eval_map] at hBoundEnn
  rw [← hLhsEq, ← hExtEq] at hBoundEnn
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def] using hBoundEnn


end

end Cslib.Crypto.AnonymousToken
