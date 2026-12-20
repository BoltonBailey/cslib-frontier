/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftROBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridgePolyTime.Core
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Core Encodings, Extractor, and PPT Certificate for `AnonymousToken.DraftROBridge`

Defines the bit-string encodings, total decoders, typed lift, sharp proof-query cost
(`romDraftWordVerifyCost`), straight-line word-level extractor (`extractedDraftAdversaryWordOfROM`),
and uniform strict oracle-PPT certificate (`isOraclePPT_extractedDraftAdversaryWordOfROM`) for the
unextracted ROM draft-issuer bridge (`AnonymousToken.DraftROBridge`).
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE IssuerBridge
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

@[expose] public section

/-! ### 1. Encodings, decoders, and typed lift for draft ROM queries -/

section DraftEncodings

/-- Binary encoding and total decoder for `ROMDraftSpendStatement` over bit-string words. -/
dec_structure encROMDraftSpendStatement romDraftSpendStatementDecoder :
    ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) where
  ctx : Decoder.bits, nullifier : Decoder.bits, debit : Decoder.nat,
  changeCommitment : Decoder.bits

attribute [fun_prop] encROMDraftSpendStatement_ctx_polyTime
  encROMDraftSpendStatement_nullifier_polyTime encROMDraftSpendStatement_debit_polyTime
  encROMDraftSpendStatement_changeCommitment_polyTime encROMDraftSpendStatement_mk_polyTime

/-- Equivalence between `ROMDraftQueryStmt` and the tagged sum of issue/spend statements. -/
def romDraftQueryStmtEquiv :
    ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) ≃
      ROMIssueStatement (List Bool) (List Bool) ⊕
        ROMDraftSpendStatement (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue q => .inl q
    | .spend q => .inr q
  invFun
    | .inl q => .issue q
    | .inr q => .spend q
  left_inv q := by cases q <;> rfl
  right_inv s := by cases s <;> rfl

/-- Tagged sum encoding of `ROMDraftQueryStmt` over bit-string words. -/
abbrev encWordROMDraftQueryStmt :
    ROMDraftQueryStmt (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romDraftQueryStmtEquiv.toEmbedding.trans
    (encSum encROMIssueStatement encROMDraftSpendStatement)

/-- Total decoder for `encWordROMDraftQueryStmt`. -/
def wordROMDraftQueryStmtDecoder : Decoder encWordROMDraftQueryStmt :=
  (Decoder.sum romIssueStatementDecoder romDraftSpendStatementDecoder).map
    romDraftQueryStmtEquiv.symm romDraftQueryStmtEquiv romDraftQueryStmtEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Binary encoding and total decoder for `ROMDraftStmt` over bit-string words. -/
dec_structure encWordROMDraftStmt wordROMDraftStmtDecoder :
    ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  publicKey : Decoder.bits, query : wordROMDraftQueryStmtDecoder

attribute [fun_prop] encWordROMDraftStmt_publicKey_polyTime
  encWordROMDraftStmt_query_polyTime encWordROMDraftStmt_mk_polyTime

/-- Word-encoded agreed-ticket issuance request for the unextracted ROM draft-issuer game. -/
structure WordROMDraftIssueRequest where
  /-- Sequential index of the out-of-band agreement ticket. -/
  ticket : ℕ
  /-- Commitment to `(nullifier, agreed.ctx, agreed.amount, opening)`. -/
  commitment : List Bool
  /-- Word-level VOLEitH proof for the agreed issuance statement. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding and total decoder for `WordROMDraftIssueRequest`. -/
dec_structure encWordROMDraftIssueRequest wordROMDraftIssueRequestDecoder :
    WordROMDraftIssueRequest where
  ticket : Decoder.nat, commitment : Decoder.bits, proof : wordVOLEITHProofDecoder

attribute [fun_prop] encWordROMDraftIssueRequest_ticket_polyTime
  encWordROMDraftIssueRequest_commitment_polyTime encWordROMDraftIssueRequest_proof_polyTime
  encWordROMDraftIssueRequest_mk_polyTime

/-- Word-encoded pre-refund spend request for the unextracted ROM draft-issuer game. -/
structure WordROMDraftSpendRequest where
  /-- Issuer context bound into input and change notes. -/
  ctx : List Bool
  /-- Spent input nullifier revealed publicly to prevent double-spending. -/
  nullifier : List Bool
  /-- Publicly debited credit amount. -/
  debit : ℕ
  /-- Fresh change commitment. -/
  changeCommitment : List Bool
  /-- Word-level VOLEitH proof for the pre-refund spend statement. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding and total decoder for `WordROMDraftSpendRequest`. -/
dec_structure encWordROMDraftSpendRequest wordROMDraftSpendRequestDecoder :
    WordROMDraftSpendRequest where
  ctx : Decoder.bits, nullifier : Decoder.bits, debit : Decoder.nat,
  changeCommitment : Decoder.bits, proof : wordVOLEITHProofDecoder

attribute [fun_prop] encWordROMDraftSpendRequest_ctx_polyTime
  encWordROMDraftSpendRequest_nullifier_polyTime encWordROMDraftSpendRequest_debit_polyTime
  encWordROMDraftSpendRequest_changeCommitment_polyTime
  encWordROMDraftSpendRequest_proof_polyTime encWordROMDraftSpendRequest_mk_polyTime

/-- Word-encoded query submitted on the `.sign` channel of the unextracted ROM draft-issuer game.
-/
inductive WordROMDraftQuery where
  /-- Out-of-band issuance balance negotiation under `ctx` with policy hint `hint`. -/
  | agreeIssue (ctx hint : List Bool)
  /-- Agreed-ticket issuance submission with VOLEitH proof. -/
  | issue (req : WordROMDraftIssueRequest)
  /-- Pre-refund spend submission with VOLEitH proof. -/
  | spend (req : WordROMDraftSpendRequest)
  deriving DecidableEq

/-- Equivalence between `WordROMDraftQuery` and a nested sum for encoding and total decoding. -/
def wordROMDraftQueryEquiv :
    WordROMDraftQuery ≃
      (List Bool × List Bool) ⊕ (WordROMDraftIssueRequest ⊕ WordROMDraftSpendRequest) where
  toFun
    | .agreeIssue ctx hint => .inl (ctx, hint)
    | .issue req => .inr (.inl req)
    | .spend req => .inr (.inr req)
  invFun
    | .inl p => .agreeIssue p.1 p.2
    | .inr (.inl req) => .issue req
    | .inr (.inr req) => .spend req
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with p | req | req <;> rfl

/-- Sum encoding of `WordROMDraftQuery` over bit-string words. -/
abbrev encWordROMDraftQuery : WordROMDraftQuery ↪ List Bool :=
  wordROMDraftQueryEquiv.toEmbedding.trans
    (encSum (encProd encBits encBits)
      (encSum encWordROMDraftIssueRequest encWordROMDraftSpendRequest))

/-- Total decoder for `encWordROMDraftQuery`. -/
def wordROMDraftQueryDecoder : Decoder encWordROMDraftQuery :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
      (Decoder.sum wordROMDraftIssueRequestDecoder wordROMDraftSpendRequestDecoder)).map
    wordROMDraftQueryEquiv.symm wordROMDraftQueryEquiv wordROMDraftQueryEquiv.left_inv
    (fun s => by rcases s with p | req | req <;> rfl)

/-- Lift a `WordROMDraftQuery` into a typed `ROMDraftQuery`. -/
def wordROMDraftQueryToTyped (d comLen rowLen : ℕ) :
    WordROMDraftQuery →
      ROMDraftQuery (List Bool) (List Bool) (List Bool) d comLen rowLen
        (List Bool) (List Bool) (List Bool) (List Bool)
  | .agreeIssue ctx hint => .agreeIssue ctx hint
  | .issue req => .issue ⟨req.ticket, req.commitment, wordProofToTyped d comLen rowLen req.proof⟩
  | .spend req =>
      .spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
        wordProofToTyped d comLen rowLen req.proof⟩

/-- Encode each dependent `romDraftReply` variant as an encoded option word. -/
def encROMDraftReplyFor {d comLen rowLen : ℕ} :
    (q : ROMDraftQuery (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool) (List Bool)) →
      romDraftReply (List Bool) q → List Bool
  | .agreeIssue _ _, r => encSilentOption encIssueAgreement r
  | .issue _, r => encSilentOption encBits r
  | .spend _, r => encSilentOption encSpendReply r

/-- Canonical encoded `ROMDraftStmt` associated with issuer public key `pk` and query statement `q`.
-/
private def wordDraftStmt (pk : List Bool)
    (q : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)) : List Bool :=
  encWordROMDraftStmt ⟨pk, q⟩

/-- Canonical bit-string normalizer for `ROMDraftStmt`: decode via `wordROMDraftStmtDecoder` and
re-encode. -/
private def normDraftStmt (w : List Bool) : List Bool :=
  encWordROMDraftStmt (wordROMDraftStmtDecoder.decode w)

/-- Uniform word-level unextracted ROM draft-issuer credit-conservation adversary. -/
abbrev WordROMDraftConservationAdversary :=
  ℕ → List Bool → FunctionOracleComp ROMWordOp (List Bool)

/-- Fix the commitment-key component `ck` of a word-level draft-issuer ROM adversary. -/
def WordROMDraftConservationAdversary.atKey (A : WordROMDraftConservationAdversary)
    (ck : List Bool) : ℕ → List Bool → FunctionOracleComp ROMWordOp (List Bool) :=
  fun n pk => A n (encWordPair (pk, ck))

/-- Sharp verification query cost on `ROMWordOp × List Bool` for draft-issuer ROM adversaries:
charges `0` to `.agreeIssue`, `.leaf`, and `.fs`, and `1` to proof-carrying `.issue`/`.spend`. -/
def romDraftWordVerifyCost (q : ROMWordOp × List Bool) : ℕ :=
  match q.1 with
  | .sign =>
    match wordROMDraftQueryDecoder.decode q.2 with
    | .agreeIssue _ _ => 0
    | .issue _ => 1
    | .spend _ => 1
  | .leaf => 0
  | .fs => 0

/-- Translate a typed `ROMDraftConservationSpec` oracle into the word-level
`ROMWordOp × List Bool` interface. -/
noncomputable def romDraftWordToTypedHandler
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  romWordToTypedHandler d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode
    (fun arg => wordROMDraftQueryToTyped d (comLen n) (rowLen n)
      (wordROMDraftQueryDecoder.decode arg))
    encROMDraftReplyFor n q

/-- Simulate a `WordROMDraftConservationAdversary` against a typed `ROMDraftConservationSpec`. -/
noncomputable def romDraftAdversaryToTyped
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  ProbOracleComp.simulate (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n)
    (A.atKey ck n pk)

/-- Length-gated wrapper around `romDraftAdversaryToTyped` returning `[]` (making zero queries)
when `pk.length > pkBound n`, giving uniform query bounds across all public keys `pk`. -/
noncomputable def romDraftAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
        (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
        (List Bool) (List Bool))
      (List Bool) :=
  if pk.length ≤ pkBound n then
    romDraftAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk
  else
    pure []

/-- Standalone verification subcomputation for `draftIssueBranchWord` and `draftSpendBranchWord`. -/
private noncomputable def draftVerifyStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck stmt : List Bool) (prf : WordVOLEITHProof) (roSt : WordVOLETraceState d) :
    ProbComp (Bool × WordVOLETraceState d) :=
  voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normDraftStmt checkRel
    n ck stmt prf roSt

/-- `.agreeIssue` branch of `extractedDraftAdversaryWordOfROM`: forwards to the external
`DraftQuery` oracle with `replyBound n` truncation, canonically re-encodes the decoded option
reply, and appends accepted agreements to `sh.pending`. -/
private noncomputable def draftAgreeBranchWord (d : ℕ) (replyBound : ℕ → ℕ)
    (n : ℕ) (ctx hint : List Bool)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) := do
  let resp ← List.take (replyBound n) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encDraftQuery (.agreeIssue ctx hint))
  let dec := (Decoder.option issueAgreementDecoder).decode resp
  let sh' := match dec with
    | none => st.2
    | some ag => { st.2 with pending := st.2.pending ++ [⟨ctx, ag.amount⟩] }
  pure (encSilentOption encIssueAgreement dec, (st.1, sh'))

/-- Shared query-truncate-decode-update step used by both `draftIssueExtractWord` and
`draftSpendExtractWord`. -/
private noncomputable def draftExtractQueryWord {β : Type} {encβ : β ↪ List Bool}
    (D : Decoder encβ) (d : ℕ) (rBound : ℕ) (qWord noneReply : List Bool)
    (roSt' : WordVOLETraceState d)
    (sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool))
    (mkCons : β → List ℕ)
    (mkAcc : β → ROMConservationQuery (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) := do
  let resp ← List.take rBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)
  match (Decoder.option D).decode resp with
  | none => pure (noneReply, (roSt', sh))
  | some v =>
      pure (encSilentOption encβ (some v),
        (roSt', { sh with consumed := mkCons v, accepted := sh.accepted ++ [mkAcc v] }))

/-- Post-verification witness extraction and oracle forwarding for `draftIssueBranchWord`. -/
private noncomputable def draftIssueExtractWord (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (req : WordROMDraftIssueRequest) (agreed : AgreedTicket (List Bool))
    (tr₁ : WordLeafTrace d)
    (sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool))
    (roSt' : WordVOLETraceState d) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let witBits := extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n tr₁ req.proof
  match wordROMConservationWitnessDecoder.decode witBits with
  | .issue w =>
      draftExtractQueryWord Decoder.bits d (replyBound n)
        (encDraftQuery (.issue ⟨req.ticket, req.commitment, w.nullifier, w.opening⟩))
        (encSilentOption encBits none) roSt' sh (fun _ => req.ticket :: sh.consumed)
        (fun _ => .issue ⟨agreed.ctx, agreed.amount, req.commitment⟩)
  | .spend _ => pure (encSilentOption encBits none, (roSt', sh))

/-- `.issue` branch of `extractedDraftAdversaryWordOfROM`: checks `sh.pending`, `sh.consumed`, and
`1 ≤ agreed.amount < bound n`, runs `draftVerifyStep`, extracts the witness straight-line, and
forwards valid `.issue` requests with `replyBound n` truncation. -/
private noncomputable def draftIssueBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (n : ℕ) (pk ck : List Bool) (req : WordROMDraftIssueRequest)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let (roSt, sh) := st
  match sh.pending[req.ticket]? with
  | none => pure (encSilentOption encBits none, (roSt, sh))
  | some agreed =>
      if req.ticket ∉ sh.consumed ∧ 1 ≤ agreed.amount ∧ agreed.amount < bound n then do
        let vRes ← ProbOracleComp.sample
          (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
            n ck (wordDraftStmt pk (.issue ⟨agreed.ctx, agreed.amount, req.commitment⟩))
            req.proof roSt)
        if vRes.1 = true then
          draftIssueExtractWord d sdLen comLen rowLen expand decWit replyBound n req agreed
            roSt.1 sh vRes.2
        else
          pure (encSilentOption encBits none, (vRes.2, sh))
      else
        pure (encSilentOption encBits none, (roSt, sh))

/-- Post-verification witness extraction and oracle forwarding for `draftSpendBranchWord`. -/
private noncomputable def draftSpendExtractWord (d : ℕ) (sdLen comLen rowLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (req : WordROMDraftSpendRequest)
    (tr₁ : WordLeafTrace d)
    (sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool))
    (roSt' : WordVOLETraceState d) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let witBits := extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n tr₁ req.proof
  match wordROMConservationWitnessDecoder.decode witBits with
  | .issue _ => pure (encSilentOption encSpendReply none, (roSt', sh))
  | .spend w =>
      draftExtractQueryWord spendReplyDecoder d (replyBound n)
        (encDraftQuery (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment,
          w.oldCredit, w.oldOpening, w.oldRefund, w.signature,
          w.newNullifier, w.newCredit, w.newOpening⟩))
        (encSilentOption encSpendReply none) roSt' sh (fun _ => sh.consumed)
        (fun rep => .spend ⟨req.ctx, req.nullifier, req.debit, rep.refund, req.changeCommitment⟩)

/-- `.spend` branch of `extractedDraftAdversaryWordOfROM`: checks `req.debit < bound n` and
nullifier freshness against `sh.accepted`, runs `draftVerifyStep`, extracts the witness
straight-line, and forwards valid `.spend` requests with `replyBound n` truncation. -/
private noncomputable def draftSpendBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (n : ℕ) (pk ck : List Bool) (req : WordROMDraftSpendRequest)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let (roSt, sh) := st
  if req.debit < bound n && !romHasSpentNullifier sh.accepted req.ctx req.nullifier then do
    let vRes ← ProbOracleComp.sample
      (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
        n ck (wordDraftStmt pk (.spend ⟨req.ctx, req.nullifier, req.debit, req.changeCommitment⟩))
        req.proof roSt)
    if vRes.1 = true then
      draftSpendExtractWord d sdLen comLen rowLen expand decWit replyBound n req roSt.1 sh vRes.2
    else
      pure (encSilentOption encSpendReply none, (vRes.2, sh))
  else
    pure (encSilentOption encSpendReply none, (roSt, sh))

/-- `.sign` channel dispatcher for `romDraftVOLEHandlerWord`. -/
private noncomputable def draftSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (arg : List Bool)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  let keys := wordPairDecoder.decode caller.2
  match wordROMDraftQueryDecoder.decode arg with
  | .agreeIssue ctx hint => draftAgreeBranchWord d replyBound caller.1 ctx hint st
  | .issue req =>
      draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound caller.1 keys.1 keys.2 req st
  | .spend req =>
      draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound caller.1 keys.1 keys.2 req st

/-- Word-level stateful oracle handler for `extractedDraftAdversaryWordOfROM`, simulating
`H_leaf` and `H_FS` locally via `romVOLEHandlerWordWith` and handling `.sign` via
`draftSignBranchWord`. -/
private noncomputable def romDraftVOLEHandlerWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : ROMWordOp × List Bool)
    (st : WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool ×
        (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))) :=
  romVOLEHandlerWordWith d sdLen comLen rowLen chalLen normDraftStmt
    (draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      bound replyBound)
    caller req st

/-- Decode a truncated external word-oracle reply into the dependent `draftReply` type. -/
def decodeDraftReply :
    (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) →
    List Bool → draftReply (List Bool) q
  | .agreeIssue _ _, raw => (Decoder.option issueAgreementDecoder).decode raw
  | .issue _, raw => (Decoder.option Decoder.bits).decode raw
  | .spend _, raw => (Decoder.option spendReplyDecoder).decode raw

/-- `decodeDraftReply` is a left inverse to `encDraftReplyFor`. -/
theorem decodeDraftReply_encDraftReplyFor
    (q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ans : draftReply (List Bool) q) :
    decodeDraftReply q (encDraftReplyFor q ans) = ans := by
  cases q <;> exact (Decoder.option _).decode_enc ans

/-- Word-level `romDraftVOLEHandlerWord` implementation backing
`isOraclePPT_extractedDraftAdversaryWordOfROM`. -/
private noncomputable def extractedDraftAdversaryWordOfROMImpl
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) : WordDraftAdversary :=
  fun n keysWord =>
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romDraftVOLEHandlerWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
            bound replyBound (n, keysWord)))
        (A n keysWord)).run (([], []), ⟨[], [], []⟩)

/-- Word-level straight-line extracted `IssuerBridge.WordDraftAdversary` wrapping
`extractedDraftAdversaryOfROM`: lifts `A n keysWord` via `romDraftWordToTypedHandler`, invokes
`extractedDraftAdversaryOfROM`, and truncates/decodes each external draft-issuer reply via
`replyBound`. -/
noncomputable def extractedDraftAdversaryWordOfROM
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) : WordDraftAdversary :=
  fun n keysWord =>
    let (pk, ck) := wordPairDecoder.decode keysWord
    let Atyped : List Bool →
        ProbOracleComp
          (ROMDraftConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n)
            (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n))
            (List Bool) (List Bool))
          (List Bool) :=
      fun _ => ProbOracleComp.simulate (romDraftWordToTypedHandler d sdLen comLen rowLen chalLen n)
        (A n keysWord)
    ProbOracleComp.simulate
      (fun q : DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
          (List Bool) =>
        (fun raw => decodeDraftReply q (List.take (replyBound n) raw)) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encDraftQuery q))
      (extractedDraftAdversaryOfROM
        (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
        (bound n) Atyped pk)

end DraftEncodings

end

public section

/-- Binary encoding of `ROMDraftShadowState` over bit-string words. -/
private enc_structure encWordROMDraftShadowState :
    ROMDraftShadowState (List Bool) (List Bool) (List Bool) where
  pending : (encList encAgreedTicket), consumed : (encList encNat),
  accepted : (encList encWordROMConservationQuery)

attribute [local fun_prop] encWordROMDraftShadowState_pending_polyTime
  encWordROMDraftShadowState_consumed_polyTime encWordROMDraftShadowState_accepted_polyTime
  encWordROMDraftShadowState_mk_polyTime

/-- `normDraftStmt` is idempotent. -/
private theorem normDraftStmt_idem (w : List Bool) :
    normDraftStmt (normDraftStmt w) = normDraftStmt w := by
  dsimp only [normDraftStmt]
  rw [wordROMDraftStmtDecoder.decode_enc]

/-- Length of an encoded `.agreeIssue` draft ROM query word. -/
theorem length_encWordROMDraftQuery_agreeIssue (ctx hint : List Bool) :
    (encWordROMDraftQuery (.agreeIssue ctx hint)).length =
      (encProd encBits encBits (ctx, hint)).length + 1 := rfl

/-- Length of an encoded `.issue` draft ROM query word. -/
theorem length_encWordROMDraftQuery_issue (req : WordROMDraftIssueRequest) :
    (encWordROMDraftQuery (.issue req)).length = (encWordROMDraftIssueRequest req).length + 2 := rfl

/-- Length of an encoded `.spend` draft ROM query word. -/
theorem length_encWordROMDraftQuery_spend (req : WordROMDraftSpendRequest) :
    (encWordROMDraftQuery (.spend req)).length = (encWordROMDraftSpendRequest req).length + 2 := rfl

private theorem length_encWordROMDraftStmt_issue (pk : List Bool)
    (st : ROMIssueStatement (List Bool) (List Bool)) :
    (wordDraftStmt pk (.issue st)).length =
      2 * pk.length + 1 + ((encROMIssueStatement st).length + 1) := by
  simp only [wordDraftStmt, encWordROMDraftStmt_apply, length_encProd, encBits_apply,
    encWordROMDraftQueryStmt, romDraftQueryStmtEquiv, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inl, List.length_cons]

private theorem length_encWordROMDraftStmt_spend (pk : List Bool)
    (st : ROMDraftSpendStatement (List Bool) (List Bool) (List Bool)) :
    (wordDraftStmt pk (.spend st)).length =
      2 * pk.length + 1 + ((encROMDraftSpendStatement st).length + 1) := by
  simp only [wordDraftStmt, encWordROMDraftStmt_apply, length_encProd, encBits_apply,
    encWordROMDraftQueryStmt, romDraftQueryStmtEquiv, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons]

private theorem length_encWordROMConservationQuery_issue
    (st : ROMIssueStatement (List Bool) (List Bool)) :
    (encWordROMConservationQuery (.issue st)).length = (encROMIssueStatement st).length + 1 := rfl

private theorem length_encWordROMConservationQuery_spend
    (st : ROMSpendStatement (List Bool) (List Bool) (List Bool)) :
    (encWordROMConservationQuery (.spend st)).length = (encROMSpendStatement st).length + 1 := rfl

/-- Query-budget transfer for `romDraftAdversaryToTypedBounded` when a uniform total query bound
`Q n` holds on supported inputs `pk.length ≤ pkBound n`: automatically clamps `m_proof n` and
`Q_FS n` by `Q n` and derives the `Q n` leaf-query bound. -/
theorem isCostBounded_romDraftAdversaryToTypedBounded_of_queryBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    {A : WordROMDraftConservationAdversary} {Q m_proof Q_FS : ℕ → ℕ}
    (n : ℕ) (ck : List Bool)
    (hAQ : ∀ pk, pk.length ≤ pkBound n → (A n (encWordPair (pk, ck))).IsQueryBounded (Q n))
    (hm : ∀ pk, pk.length ≤ pkBound n → OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) romDraftWordVerifyCost) (A n (encWordPair (pk, ck))) (m_proof n))
    (hfs : ∀ pk, pk.length ≤ pkBound n → OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n))
    (pk : List Bool) :
    OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim romDraftVerifyCost (fun _ => 0)))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (min (m_proof n) (Q n)) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q n) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (romDraftAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (min (Q_FS n) (Q n)) := by
  have hOfQB : ∀ (c : ROMWordOp × List Bool → ℕ), (∀ q, c q ≤ 1) →
      pk.length ≤ pkBound n →
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) (A n (encWordPair (pk, ck))) (Q n) :=
    fun c hc hpkL => by
      simpa using ((hAQ pk hpkL).mul_of_le (c := 1) (cost' := Sum.elim (fun _ => 0) c)
        fun q => by cases q <;> simp [hc])
  refine isCostBounded_romWordToTypedBounded d sdLen comLen rowLen chalLen
    wordROMDraftStmtDecoder.decode
    (fun arg => wordROMDraftQueryToTyped d (comLen n) (rowLen n)
      (wordROMDraftQueryDecoder.decode arg))
    encROMDraftReplyFor n (guard := pk.length ≤ pkBound n) [] (A n (encWordPair (pk, ck)))
    (signCostIn := romDraftWordVerifyCost) (signCostOut := romDraftVerifyCost)
    (fun arg => by
      dsimp only [romDraftWordVerifyCost]
      cases wordROMDraftQueryDecoder.decode arg <;>
        simp [wordROMDraftQueryToTyped, romDraftVerifyCost])
    (fun hpkL => (le_total (m_proof n) (Q n)).elim
      (fun h => by simpa only [min_eq_left h] using hm pk hpkL)
      (fun h => by
        simpa only [min_eq_right h] using hOfQB romDraftWordVerifyCost (fun ⟨op, arg⟩ => by
          cases op <;> simp [romDraftWordVerifyCost]
          cases wordROMDraftQueryDecoder.decode arg <;> simp) hpkL))
    (hOfQB (romWordOpCost .leaf) (fun ⟨op, _⟩ => by cases op <;> simp [romWordOpCost]))
    (fun hpkL => (le_total (Q_FS n) (Q n)).elim
      (fun h => by simpa only [min_eq_left h] using hfs pk hpkL)
      (fun h => by
        simpa only [min_eq_right h] using
          hOfQB (romWordOpCost .fs) (fun ⟨op, _⟩ => by cases op <;> simp [romWordOpCost]) hpkL))

/-! ### 2. Polynomial-time and oracle-PPT proofs for `extractedDraftAdversaryWordOfROM` -/

private theorem computableInPolyTime_normDraftStmt :
    ComputableInPolyTime normDraftStmt encBits encBits :=
  ComputableInPolyTime.encoding_comp wordROMDraftStmtDecoder.computableInPolyTime

private theorem computableInPolyTime_wordDraftStmt {α : Type} {encIn : α ↪ List Bool}
    {pk : α → List Bool} {q : α → ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)}
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hq : ComputableInPolyTime q encIn encWordROMDraftQueryStmt) :
    ComputableInPolyTime (fun a => wordDraftStmt (pk a) (q a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (encWordROMDraftStmt_mk_polyTime hpk hq)

private theorem computableInPolyTime_romDraftQueryStmt_issue {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMIssueStatement (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMIssueStatement) :
    ComputableInPolyTime (fun a => ROMDraftQueryStmt.issue (q a))
      encIn encWordROMDraftQueryStmt := by
  have hsymm : ComputableInPolyTime romDraftQueryStmtEquiv.symm
      (encSum encROMIssueStatement encROMDraftSpendStatement) encWordROMDraftQueryStmt :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInl _ _).comp hq)

private theorem computableInPolyTime_romDraftQueryStmt_spend {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMDraftSpendStatement (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMDraftSpendStatement) :
    ComputableInPolyTime (fun a => ROMDraftQueryStmt.spend (q a))
      encIn encWordROMDraftQueryStmt := by
  have hsymm : ComputableInPolyTime romDraftQueryStmtEquiv.symm
      (encSum encROMIssueStatement encROMDraftSpendStatement) encWordROMDraftQueryStmt :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInr _ _).comp hq)

private theorem computableInPolyTime_romConsQuery_issue {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMIssueStatement (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMIssueStatement) :
    ComputableInPolyTime (fun a => ROMConservationQuery.issue (q a))
      encIn encWordROMConservationQuery := by
  have hsymm : ComputableInPolyTime romConservationQueryEquiv.symm
      (encSum encROMIssueStatement encROMSpendStatement) encWordROMConservationQuery :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInl _ _).comp hq)

private theorem computableInPolyTime_romConsQuery_spend {α : Type} {encIn : α ↪ List Bool}
    {q : α → ROMSpendStatement (List Bool) (List Bool) (List Bool)}
    (hq : ComputableInPolyTime q encIn encROMSpendStatement) :
    ComputableInPolyTime (fun a => ROMConservationQuery.spend (q a))
      encIn encWordROMConservationQuery := by
  have hsymm : ComputableInPolyTime romConservationQueryEquiv.symm
      (encSum encROMIssueStatement encROMSpendStatement) encWordROMConservationQuery :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  exact hsymm.comp ((ComputableInPolyTime.sumInr _ _).comp hq)

private theorem computableInPolyTime_draftQueryEquiv_symm :
    ComputableInPolyTime draftQueryEquiv.symm
      (encSum (encProd encBits encBits) (encSum encDraftIssueRequest encDraftSpendRequest))
      encDraftQuery :=
  ComputableInPolyTime.of_eq fun s => by rcases s with _ | _ | _ <;> rfl

attribute [local fun_prop] computableInPolyTime_draftQueryEquiv_symm

private theorem computableInPolyTime_draftQuery_agreeIssue {α : Type} {encIn : α ↪ List Bool}
    {ctx hint : α → List Bool}
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hhint : ComputableInPolyTime hint encIn encBits) :
    ComputableInPolyTime
      (fun a => (DraftQuery.agreeIssue (ctx a) (hint a) :
        DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      encIn encDraftQuery := by
  change ComputableInPolyTime (fun a => draftQueryEquiv.symm (Sum.inl (ctx a, hint a)))
    encIn encDraftQuery
  realize_ppt

private theorem computableInPolyTime_draftQuery_issue {α : Type} {encIn : α ↪ List Bool}
    {req : α → DraftIssueRequest (List Bool) (List Bool) (List Bool)}
    (hreq : ComputableInPolyTime req encIn encDraftIssueRequest) :
    ComputableInPolyTime
      (fun a => (DraftQuery.issue (req a) :
        DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      encIn encDraftQuery := by
  change ComputableInPolyTime (fun a => draftQueryEquiv.symm (Sum.inr (Sum.inl (req a))))
    encIn encDraftQuery
  realize_ppt

private theorem computableInPolyTime_draftQuery_spend {α : Type} {encIn : α ↪ List Bool}
    {req : α → DraftSpendRequest (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hreq : ComputableInPolyTime req encIn encDraftSpendRequest) :
    ComputableInPolyTime
      (fun a => (DraftQuery.spend (req a) :
        DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      encIn encDraftQuery := by
  change ComputableInPolyTime (fun a => draftQueryEquiv.symm (Sum.inr (Sum.inr (req a))))
    encIn encDraftQuery
  realize_ppt

private theorem computableInPolyTime_romHasSpentNullifier :
    ComputableInPolyTime
      (fun p : List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
          List Bool × List Bool =>
        romHasSpentNullifier p.1 p.2.1 p.2.2)
      (encProd (encList encWordROMConservationQuery) (encProd encBits encBits)) encBool := by
  let ETy := List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
    List Bool × List Bool
  let encETy : ETy ↪ List Bool :=
    encProd (encList encWordROMConservationQuery) (encProd encBits encBits)
  let testNull : ETy → ROMConservationQuery (List Bool) (List Bool) (List Bool) → Bool :=
    fun q r => match r with
      | .issue _ => false
      | .spend s => decide (s.ctx = q.2.1 ∧ s.nullifier = q.2.2)
  have hsum : ComputableInPolyTime
      (fun p : ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool) =>
        romConservationQueryEquiv p.2)
      (encProd encETy encWordROMConservationQuery)
      (encSum encROMIssueStatement encROMSpendStatement) :=
    (ComputableInPolyTime.of_eq (f := romConservationQueryEquiv)
      (encOut := encSum encROMIssueStatement encROMSpendStatement) fun _ => rfl).comp (.snd _ _)
  have hspend : ComputableInPolyTime
      (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
          ROMSpendStatement (List Bool) (List Bool) (List Bool) =>
        decide (x.2.ctx = x.1.1.2.1 ∧ x.2.nullifier = x.1.1.2.2))
      (encProd (encProd encETy encWordROMConservationQuery) encROMSpendStatement) encBool := by
    let encSp := encProd (encProd encETy encWordROMConservationQuery) encROMSpendStatement
    have h1 := ComputableInPolyTime.decide_eq'
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.2.ctx) encSp encBits)
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.1.1.2.1) encSp encBits)
    have h2 := ComputableInPolyTime.decide_eq'
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.2.nullifier) encSp encBits)
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ETy × ROMConservationQuery (List Bool) (List Bool) (List Bool)) ×
            ROMSpendStatement (List Bool) (List Bool) (List Bool) => x.1.1.2.2) encSp encBits)
    refine (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun x => ?_
    simp [Bool.decide_and]
  have htest : ComputableInPolyTime (fun p : ETy × _ => testNull p.1 p.2)
      (encProd encETy encWordROMConservationQuery) encBool :=
    (ComputableInPolyTime.sumElimWithInput hsum (ComputableInPolyTime.const false)
      hspend).of_enc_eq fun x => by cases x.2 <;> rfl
  exact (ComputableInPolyTime.anyWithInput (encA := encWordROMConservationQuery)
    (.fst _ _) htest).of_enc_eq
    fun ⟨reqs, _⟩ => congrArg (fun f => encBool (reqs.any f)) (funext fun r => by cases r <;> rfl)

attribute [local fun_prop] computableInPolyTime_normDraftStmt computableInPolyTime_wordDraftStmt
  computableInPolyTime_romDraftQueryStmt_issue computableInPolyTime_romDraftQueryStmt_spend
  computableInPolyTime_romConsQuery_issue computableInPolyTime_romConsQuery_spend
  computableInPolyTime_draftQuery_agreeIssue computableInPolyTime_draftQuery_issue
  computableInPolyTime_draftQuery_spend computableInPolyTime_romHasSpentNullifier
  computableInPolyTime_canonicalizeFSQuery

private theorem isPPTOn_draftVerifyStep
    (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {expand : ℕ → List Bool → List Bool}
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool) :
    IsPPTOn
      (encProd encParamInput (encProd encBits (encProd encWordVOLEITHProof
        (encWordVOLETraceState d))))
      (encProd encBool (encWordVOLETraceState d))
      (fun p =>
        draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have hcheckRel' : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool =>
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool :=
    hcheckRel.of_enc_eq fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl
  have _ := isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
    computableInPolyTime_normDraftStmt hcheckRel'
  realize_ppt [draftVerifyStep]

private theorem isOraclePPTOn_romDraftWitnessCases {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {w : α → ROMConservationWitness (List Bool) (List Bool) (List Bool)}
    {fIssue : α → ROMIssueWitness (List Bool) (List Bool) → FunctionOracleComp Unit β}
    {fSpend : α → ROMSpendWitness (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit β}
    (hw : ComputableInPolyTime w encIn encWordROMConservationWitness)
    (hi : IsOraclePPTOn (encProd encIn encROMIssueWitness) encOut fun p => fIssue p.1 p.2)
    (hs : IsOraclePPTOn (encProd encIn encROMSpendWitness) encOut fun p => fSpend p.1 p.2) :
    IsOraclePPTOn encIn encOut (fun a => match w a with
      | .issue wi => fIssue a wi
      | .spend ws => fSpend a ws) := by
  have hsum : ComputableInPolyTime (fun a => romConservationWitnessEquiv (w a)) encIn
      (encSum encROMIssueWitness encROMSpendWitness) :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encOut := encSum encROMIssueWitness encROMSpendWitness) fun _ => rfl).comp hw
  exact (IsOraclePPTOn.sumElim hsum hi hs).of_eq fun a => by cases w a <;> rfl

private theorem isOraclePPTOn_draftAgreeBranchWord (d : ℕ) (replyBound : ℕ → ℕ)
    (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd (encProd encBits encBits)
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftAgreeBranchWord d replyBound p.1.1 p.2.1.1 p.2.1.2 p.2.2) := by
  have _ := (Decoder.option issueAgreementDecoder).computableInPolyTime
  realize_ppt [draftAgreeBranchWord]

private theorem isOraclePPTOn_draftIssueBranchWord (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {expand decWit : ℕ → List Bool → List Bool}
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {replyBound : ℕ → ℕ} (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftIssueRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p =>
        let keys := wordPairDecoder.decode p.1.2
        draftIssueBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound p.1.1 keys.1 keys.2 p.2.1 p.2.2) := by
  let encSt := encProd (encWordVOLETraceState d) encWordROMDraftShadowState
  let encA := encProd encParamInput (encProd encWordROMDraftIssueRequest encSt)
  let encB := encProd encA encAgreedTicket
  have _ := isPPTOn_draftVerifyStep d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx hcheckRel
  have _ := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen hexpand
    hdecWit
  have _ : ComputableInPolyTime (fun p : _ × WordROMDraftIssueRequest × _ =>
      p.2.2.2.pending[p.2.1.ticket]?) encA (encSilentOption encAgreedTicket) :=
    ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  have _ : ComputableInPolyTime (fun q : _ × AgreedTicket (List Bool) => decide (1 ≤ q.2.amount))
      encB encBool := (ComputableInPolyTime.binary_lt' (input := encB) (left := fun _ => 0)
    (right := fun q => q.2.amount) (ComputableInPolyTime.const 0) (by realize_ppt)).of_enc_eq
    fun q => by cases q.2.amount <;> simp
  have _ := ComputableInPolyTime.binary_lt' (input := encB) (left := fun q => q.2.amount)
    (right := fun q => bound q.1.1.1) (by realize_ppt) (by realize_ppt)
  have _ : IsOraclePPTOn (Operation := Unit) (encProd encUnary (encProd encWordROMDraftIssueRequest
      (encProd encAgreedTicket (encProd (encWordLeafTrace d) encSt)))) (encProd encBits encSt)
      (fun r => draftIssueExtractWord d sdLen comLen rowLen expand decWit replyBound r.1 r.2.1
        r.2.2.1 r.2.2.2.1 r.2.2.2.2.2 r.2.2.2.2.1) := by
    dsimp only [draftIssueExtractWord]
    exact isOraclePPTOn_romDraftWitnessCases (by realize_ppt)
      (by realize_ppt [draftExtractQueryWord]) (by realize_ppt)
  realize_ppt [draftIssueBranchWord]

private theorem isOraclePPTOn_draftSpendBranchWord (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {expand decWit : ℕ → List Bool → List Bool}
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {replyBound : ℕ → ℕ} (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encWordROMDraftSpendRequest
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p =>
        let keys := wordPairDecoder.decode p.1.2
        draftSpendBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          bound replyBound p.1.1 keys.1 keys.2 p.2.1 p.2.2) := by
  let encSt := encProd (encWordVOLETraceState d) encWordROMDraftShadowState
  have _ := isPPTOn_draftVerifyStep d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx hcheckRel
  have _ := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen hexpand
    hdecWit
  have _ := ComputableInPolyTime.binary_lt' (left := fun p => p.2.1.debit)
    (input := encProd encParamInput (encProd encWordROMDraftSpendRequest encSt))
    (right := fun p => bound p.1.1) (by realize_ppt) (by realize_ppt)
  have _ : IsOraclePPTOn (Operation := Unit) (encProd encUnary (encProd encWordROMDraftSpendRequest
      (encProd (encWordLeafTrace d) encSt))) (encProd encBits encSt) (fun r => draftSpendExtractWord
        d sdLen comLen rowLen expand decWit replyBound r.1 r.2.1 r.2.2.1 r.2.2.2.2 r.2.2.2.1) := by
    dsimp only [draftSpendExtractWord]
    exact isOraclePPTOn_romDraftWitnessCases (by realize_ppt) (by realize_ppt)
      (by realize_ppt [draftExtractQueryWord])
  realize_ppt [draftSpendBranchWord]

private theorem isOraclePPTOn_draftSignBranchWord (d : ℕ) {sdLen comLen rowLen chalLen : ℕ → ℕ}
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    {expand decWit : ℕ → List Bool → List Bool}
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encNat)
    {replyBound : ℕ → ℕ} (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encBits
        (encProd (encWordVOLETraceState d) encWordROMDraftShadowState)))
      (encProd encBits (encProd (encWordVOLETraceState d) encWordROMDraftShadowState))
      (fun p => draftSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        bound replyBound p.1 p.2.1 p.2.2) := by
  let encSt := encProd (encWordVOLETraceState d) encWordROMDraftShadowState
  have hprep {X : Type} (encX : X ↪ List Bool) : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × _) × X => (p.1.1, p.2, p.1.2.2))
      (encProd (encProd encParamInput (encProd encBits encSt)) encX)
      (encProd encParamInput (encProd encX encSt)) := by realize_ppt
  exact (IsOraclePPTOn.sumElim
    ((ComputableInPolyTime.of_eq (f := wordROMDraftQueryEquiv) fun _ => rfl).comp
      (wordROMDraftQueryDecoder.computableInPolyTime.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
    ((isOraclePPTOn_draftAgreeBranchWord d replyBound hreplyBound).preprocess (hprep _))
    (IsOraclePPTOn.sumElimSnd
      ((isOraclePPTOn_draftIssueBranchWord d hsdLen hcomLen hrowLen hchalLen hexpand hdecWit
        hchalToIdx hcheckRel hbound hreplyBound).preprocess (hprep _))
      ((isOraclePPTOn_draftSpendBranchWord d hsdLen hcomLen hrowLen hchalLen hexpand hdecWit
        hchalToIdx hcheckRel hbound hreplyBound).preprocess (hprep _)))).of_eq fun p => by
    dsimp only [draftSignBranchWord, Function.comp_def]
    cases wordROMDraftQueryDecoder.decode p.2.1 <;> rfl

/-- Polynomial constants controlling `.sign`-branch state growth in
`isOraclePPT_extractedDraftAdversaryWordOfROM`. -/
private structure DraftROPolyConsts where
  qC : ℕ
  qD : ℕ
  pc : ℕ
  pd : ℕ
  dc : ℕ
  dd : ℕ
  rC : ℕ
  rD : ℕ
  agC : ℕ
  agD : ℕ
  spC : ℕ
  spD : ℕ
  sdC : ℕ
  sdD : ℕ
  comC : ℕ
  comD : ℕ
  chC : ℕ
  chD : ℕ
  fsC : ℕ
  fsD : ℕ

private def DraftROPolyConsts.Q (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.qC * (a.1 + a.2.length + 2) ^ B.qD

private def DraftROPolyConsts.pDecMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.pc * ((encParamInput a).length + 1) ^ B.pd

private def DraftROPolyConsts.qDecMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.dc * (B.Q a + 1) ^ B.dd

private def DraftROPolyConsts.rbMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.rC * ((encParamInput a).length + 1) ^ B.rD

private def DraftROPolyConsts.agMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.agC * (B.rbMax a + 1) ^ B.agD

private def DraftROPolyConsts.spMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.spC * (B.rbMax a + 1) ^ B.spD

private def DraftROPolyConsts.ticketMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * B.qDecMax a + 2 * B.agMax a + 4

private def DraftROPolyConsts.stmtMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  2 * B.pDecMax a + 4 * B.ticketMax a + 4 * B.qDecMax a + 24

private def DraftROPolyConsts.sdMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.sdC * ((encParamInput a).length + 1) ^ B.sdD

private def DraftROPolyConsts.comMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.comC * ((encParamInput a).length + 1) ^ B.comD

private def DraftROPolyConsts.chMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.chC * ((encParamInput a).length + 1) ^ B.chD

private def DraftROPolyConsts.fsOutMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  B.fsC * (2 * (encParamInput a).length + 16 * (B.stmtMax a + B.qDecMax a) + 65) ^ B.fsD

private def DraftROPolyConsts.verMax (B : DraftROPolyConsts) (d : ℕ) (a : ℕ × List Bool) : ℕ :=
  2 ^ d * (2 * (2 * (2 * B.qDecMax a + 2 * B.qDecMax a + 4 * 2 ^ d + 12) +
    2 * (2 * B.sdMax a + 2 * B.comMax a + 2) + 2) + 1) * 2 +
  (2 * (2 * B.fsOutMax a + 2 * B.chMax a + 2) + 1) * 2

private def DraftROPolyConsts.shStepMax (B : DraftROPolyConsts) (a : ℕ × List Bool) : ℕ :=
  8 * (B.ticketMax a + B.qDecMax a + B.spMax a + 16)

private def DraftROPolyConsts.signMaxOut (B : DraftROPolyConsts) (d : ℕ)
    (a : ℕ × List Bool) : ℕ :=
  2 * B.verMax d a + 2 * B.shStepMax a + 16

private theorem DraftROPolyConsts.polyBounded_signMaxOut (B : DraftROPolyConsts) (d : ℕ) :
    PolyBounded (fun a : ℕ × List Bool => (encParamInput a).length)
      (fun a => B.signMaxOut d a) := by
  dsimp only [DraftROPolyConsts.signMaxOut, DraftROPolyConsts.verMax,
    DraftROPolyConsts.shStepMax, DraftROPolyConsts.fsOutMax, DraftROPolyConsts.chMax,
    DraftROPolyConsts.comMax, DraftROPolyConsts.sdMax, DraftROPolyConsts.stmtMax,
    DraftROPolyConsts.ticketMax, DraftROPolyConsts.spMax, DraftROPolyConsts.agMax,
    DraftROPolyConsts.rbMax, DraftROPolyConsts.qDecMax, DraftROPolyConsts.pDecMax,
    DraftROPolyConsts.Q]
  growth_poly

private theorem draftRO_replyDec_le {β : Type} {encβ : β ↪ List Bool} (D : Decoder encβ)
    {C Ddeg rBound rMax : ℕ}
    (hdecB : ∀ w : List Bool, (encSilentOption encβ ((Decoder.option D).decode w)).length ≤
      C * ((encBits w).length + 1) ^ Ddeg)
    (hrb : rBound ≤ rMax) {raw : List Bool} {val : β}
    (hdec : (Decoder.option D).decode (raw.take rBound) = some val) :
    (encSilentOption encβ (some val)).length ≤ C * (rMax + 1) ^ Ddeg := by
  rw [← hdec]
  refine (hdecB _).trans ?_
  gcongr C * ?_ ^ Ddeg
  have htake := List.length_take_le rBound raw
  enc_len [encBits_apply]

/-- Bundled polynomial length certificates for VOLEitH parameters and FS canonicalization. -/
private structure DraftROCerts (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (B : DraftROPolyConsts) where
  hsd : ∀ n, (encUnary (sdLen n)).length ≤ B.sdC * ((encUnary n).length + 1) ^ B.sdD
  hcom : ∀ n, (encUnary (comLen n)).length ≤ B.comC * ((encUnary n).length + 1) ^ B.comD
  hch : ∀ n, (encUnary (chalLen n)).length ≤ B.chC * ((encUnary n).length + 1) ^ B.chD
  hfs : ∀ p : ℕ × WordFSQuery,
    (encWordFSQuery (canonicalizeFSQuery d (comLen p.1) (rowLen p.1) normDraftStmt p.2)).length
      ≤ B.fsC * ((encProd encUnary encWordFSQuery p).length + 1) ^ B.fsD

/-- Shared verify-extract-query support and state-growth step used by both `.issue` and `.spend`
branches of `isOraclePPT_extractedDraftAdversaryWordOfROM`. -/
private theorem draftRO_verifyExtract_support {β : Type} {encβ : β ↪ List Bool} (D : Decoder encβ)
    {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {B : DraftROPolyConsts} (C : DraftROCerts d sdLen comLen rowLen chalLen B)
    {a : ℕ × List Bool} {roSt : WordVOLETraceState d}
    {sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool)}
    (hroInv : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt a.1 roSt)
    (hpendMem : ∀ t ∈ sh.pending, (encAgreedTicket t).length ≤ B.ticketMax a)
    {qStmt : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)}
    {prf : WordVOLEITHProof} {noneReply : List Bool}
    {onOk : WordVOLETraceState d →
      FunctionOracleComp Unit
        (List Bool ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)))}
    {res : List Bool ×
      (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool))}
    (hres : res ∈ OracleComp.support (do
      let vRes ← ProbOracleComp.sample
        (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          a.1 (wordPairDecoder.decode a.2).2 (wordDraftStmt (wordPairDecoder.decode a.2).1 qStmt)
          prf roSt)
      if vRes.1 = true then onOk vRes.2 else pure (noneReply, (vRes.2, sh))))
    {rBound : ℕ} (mkCons : β → List ℕ)
    (mkAcc : β → ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (hMatch : ∀ ro', onOk ro' = pure (noneReply, (ro', sh)) ∨
      ∃ qBits, onOk ro' = draftExtractQueryWord D d rBound qBits noneReply ro' sh mkCons mkAcc)
    (hstmt : (wordDraftStmt (wordPairDecoder.decode a.2).1 qStmt).length ≤ B.stmtMax a)
    (hprf : (encWordVOLEITHProof prf).length ≤ B.qDecMax a)
    (hDelta : ∀ (raw : List Bool) (v : β), (Decoder.option D).decode (raw.take rBound) = some v →
      2 * (encList encNat (mkCons v)).length +
          2 * (encWordROMConservationQuery (mkAcc v)).length + 2 ≤
        2 * (encList encNat sh.consumed).length + B.shStepMax a) :
    (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt a.1 res.2.1 ∧
      ∀ t ∈ res.2.2.pending, (encAgreedTicket t).length ≤ B.ticketMax a) ∧
    (encWordVOLEWithState d encWordROMDraftShadowState res.2).length ≤
      (encWordVOLEWithState d encWordROMDraftShadowState (roSt, sh)).length +
        B.signMaxOut d a := by
  supp_cases hres [OracleComp.support, ProbOracleComp.support_sample, draftVerifyStep]
    with ⟨vRes, hvMem, hcont⟩
  obtain ⟨hroInv', hroLen'⟩ := voleithVerifyWord_support_growth d sdLen comLen rowLen chalLen
    expand chalToIdx normDraftStmt normDraftStmt_idem checkRel a.1 (wordPairDecoder.decode a.2).2
    (wordDraftStmt (wordPairDecoder.decode a.2).1 qStmt) prf roSt hroInv hvMem
  have hparam : ∀ (f : ℕ → ℕ) (c Ddeg : ℕ),
      (∀ n, (encUnary (f n)).length ≤ c * ((encUnary n).length + 1) ^ Ddeg) →
      f a.1 ≤ c * ((encParamInput a).length + 1) ^ Ddeg := fun f c Ddeg hf =>
    (by simpa [encUnary_apply] using hf a.1 : f a.1 ≤ _).trans (by
      gcongr
      dsimp only [encParamInput]
      enc_len [encUnary_apply])
  have hfsA : (encWordFSQuery (canonicalizeFSQuery d (comLen a.1) (rowLen a.1) normDraftStmt
      ⟨wordDraftStmt (wordPairDecoder.decode a.2).1 qStmt, prf.iv, prf.coms, prf.dCorr,
        prf.preMsg⟩)).length ≤ B.fsOutMax a :=
    (C.hfs (a.1, ⟨_, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩)).trans (by
      dsimp only [DraftROPolyConsts.fsOutMax, encParamInput]
      gcongr B.fsC * ?_ ^ B.fsD
      enc_len [encWordFSQuery_apply, encWordVOLEITHProof_apply, encUnary_apply] at hprf ⊢)
  have hvg : voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normDraftStmt a.1
      (wordDraftStmt (wordPairDecoder.decode a.2).1 qStmt) prf ≤ B.verMax d a := by
    have hsdA := hparam sdLen B.sdC B.sdD C.hsd
    have hcomA := hparam comLen B.comC B.comD C.hcom
    have hchA := hparam chalLen B.chC B.chD C.hch
    have hopen : (encList encBits prf.openKeys).length ≤ B.qDecMax a := by
      enc_len [encWordVOLEITHProof_apply] at hprf ⊢
    have hiv : prf.iv.length ≤ B.qDecMax a := by
      enc_len [encWordVOLEITHProof_apply] at hprf ⊢
    dsimp only [voleithVerifyWordGrowth, DraftROPolyConsts.verMax, DraftROPolyConsts.sdMax,
      DraftROPolyConsts.comMax, DraftROPolyConsts.chMax]
    gcongr
  have hroBound : (encWordVOLETraceState d vRes.2).length ≤
      (encWordVOLETraceState d roSt).length + B.verMax d a :=
    hroLen'.trans (Nat.add_le_add_left hvg _)
  have hkeep : (WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt a.1 vRes.2 ∧
        ∀ t ∈ sh.pending, (encAgreedTicket t).length ≤ B.ticketMax a) ∧
      (encWordVOLEWithState d encWordROMDraftShadowState (vRes.2, sh)).length ≤
        (encWordVOLEWithState d encWordROMDraftShadowState (roSt, sh)).length +
          B.signMaxOut d a := by
    refine ⟨⟨hroInv', hpendMem⟩, ?_⟩
    dsimp only [encWordVOLEWithState, DraftROPolyConsts.signMaxOut]
    enc_len at hroBound ⊢
  rcases hcont with ⟨_, hcont⟩ | ⟨_, rfl⟩
  · rcases hMatch vRes.2 with hEq | ⟨qBits, hqEq⟩
    · rw [hEq] at hcont
      supp_cases hcont [OracleComp.support]
      exact hkeep
    · rw [hqEq] at hcont
      dsimp only [draftExtractQueryWord] at hcont
      supp_cases hcont [OracleComp.support] with ⟨_, ⟨raw, _, rfl⟩, hfin⟩
      cases hdec : (Decoder.option D).decode (raw.take rBound) with
      | none =>
        rw [hdec] at hfin
        supp_cases hfin [OracleComp.support]
        exact hkeep
      | some v =>
        rw [hdec] at hfin
        supp_cases hfin [OracleComp.support]
        have hD := hDelta raw v hdec
        have happ := length_encList_append_singleton encWordROMConservationQuery sh.accepted
          (mkAcc v)
        refine ⟨⟨hroInv', hpendMem⟩, ?_⟩
        dsimp only [encWordVOLEWithState, DraftROPolyConsts.signMaxOut]
        enc_len [encWordROMDraftShadowState_apply] at hroBound ⊢
  · exact hkeep

private theorem runWith_draftVerifyExtract_sim {State W β : Type} {encβ : β ↪ List Bool}
    (D : Decoder encβ) (oracle : Unit × List Bool → StateT State PMF (List Bool))
    {d : ℕ} {sdLen comLen rowLen chalLen : ℕ → ℕ}
    {expand decWit : ℕ → List Bool → List Bool} {chalToIdx : ℕ → List Bool → Fin (2 ^ d)}
    {checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool}
    {rBound n : ℕ} {ck pk : List Bool}
    {qStmt : ROMDraftQueryStmt (List Bool) (List Bool) (List Bool)}
    {prf : WordVOLEITHProof} {roSt : WordVOLETraceState d}
    {sh : ROMDraftShadowState (List Bool) (List Bool) (List Bool)} {st : State}
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt)
    (extract : ROMConservationWitness (List Bool) (List Bool) (List Bool) → Option W)
    (mkQ : W → DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (runQ : W → ProbOracleComp (draftReply (List Bool)) (Option β))
    (mkCons : β → List ℕ)
    (mkAcc : β → ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (hRunQ : ∀ w, ProbOracleComp.runWith
      (fun q s => (oracle ((), encDraftQuery q) s).bind fun x =>
        PMF.pure (decodeDraftReply q (List.take rBound x.1), x.2)) (runQ w) st =
      (oracle ((), encDraftQuery (mkQ w)) st).bind fun x =>
        PMF.pure ((Decoder.option D).decode (List.take rBound x.1), x.2))
    {lhsK : Bool × WordVOLETraceState d →
      FunctionOracleComp Unit
        (List Bool ×
          (WordVOLETraceState d × ROMDraftShadowState (List Bool) (List Bool) (List Bool)))}
    {rhsK : Bool × Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) →
      ProbOracleComp (draftReply (List Bool))
        (Option β ×
          (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
            (ROMDraftStmt (List Bool) (List Bool) (List Bool) (List Bool))
            (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          ROMDraftShadowState (List Bool) (List Bool) (List Bool)))}
    (hLhsF : ∀ ro', lhsK (false, ro') = pure (encSilentOption encβ none, (ro', sh)))
    (hRhsF : ∀ ro', rhsK (false, ro') = pure (none, (ro', sh)))
    (hLhsT : ∀ ro', lhsK (true, ro') =
      match extract (wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1 prf)) with
      | none => pure (encSilentOption encβ none, (ro', sh))
      | some w => draftExtractQueryWord D d rBound (encDraftQuery (mkQ w))
          (encSilentOption encβ none) ro' sh mkCons mkAcc)
    (hRhsT : ∀ ro',
      match extract (Protocols.VOLE.extractWitnessFromTrace
          (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt).1
          (wordProofToTyped d (comLen n) (rowLen n) prf)) with
      | none => rhsK (true, ro') = pure (none, (ro', sh))
      | some w => ∃ k : Option β → ProbOracleComp (draftReply (List Bool)) _,
          rhsK (true, ro') = (runQ w >>= k) ∧ k none = pure (none, (ro', sh)) ∧
          ∀ v, k (some v) = pure (some v, (ro',
            { sh with consumed := mkCons v, accepted := sh.accepted ++ [mkAcc v] }))) :
    PMF.map (fun x => (x.1.1,
        repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
          x.1.2.1,
        x.1.2.2, x.2))
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.sample
          (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
            n ck (wordDraftStmt pk qStmt) prf roSt) >>= lhsK) st) =
    PMF.map (fun x => (encSilentOption encβ x.1.1, x.1.2.1, x.1.2.2, x.2))
      (ProbOracleComp.runWith
        (fun q s => ProbOracleComp.runWith oracle
          ((fun raw => decodeDraftReply q (List.take rBound raw)) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), encDraftQuery q)) s)
        (ProbOracleComp.sample
          ((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
            (wordChalToIdxBit d chalLen chalToIdx n)
            (wordVOLECheckRelBit d rowLen chalLen encWordROMDraftStmt checkRel n ck)
            ⟨pk, qStmt⟩ (wordProofToTyped d (comLen n) (rowLen n) prf)).runState
            Protocols.VOLE.voleithMemoizeProg
            (repWordVOLETraceState d sdLen comLen rowLen chalLen wordROMDraftStmtDecoder.decode n
              roSt)) >>= rhsK) st) ∧
    ∀ a roSt' sh' st', ((a, roSt', sh'), st') ∈
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.sample
          (draftVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
            n ck (wordDraftStmt pk qStmt) prf roSt) >>= lhsK) st).support →
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt' := by
  constructor
  · have hv := eval_voleithVerifyWord_enc_eq wordROMDraftStmtDecoder d sdLen comLen rowLen chalLen
      expand chalToIdx checkRel n ck ⟨pk, qStmt⟩ prf roSt hs
    have hwit : wordROMConservationWitnessDecoder.decode
        (extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit n roSt.1 prf) =
        Protocols.VOLE.extractWitnessFromTrace (wordExpandBit sdLen rowLen expand n)
          (wordConsDecWitBit rowLen decWit n) (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMDraftStmtDecoder.decode n roSt).1 (wordProofToTyped d (comLen n) (rowLen n)
              prf) := by
      simpa only [repWordVOLETraceState, Protocols.VOLE.extractWitnessFromTrace, wordDecWitBit,
        wordConsDecWitBit, encBitString_apply] using
        congrArg wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand decWit n roSt.1 prf)
    dsimp only [draftVerifyStep, wordDraftStmt, StateT.run] at hv ⊢
    simp only [runWith_norm, pmf_norm]
    rw [← hv]
    simp only [pmf_norm, PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ok, ro'⟩ _ => ?_
    cases ok with
    | false => simp only [hLhsF, hRhsF, runWith_norm, pmf_norm]
    | true =>
      have hR := hRhsT (repWordVOLETraceState d sdLen comLen rowLen chalLen
        wordROMDraftStmtDecoder.decode n ro')
      rw [hLhsT, hwit]
      cases he : extract _ with
      | none =>
        rw [he] at hR
        simp only [hR, runWith_norm, pmf_norm]
      | some w' =>
        rw [he] at hR
        obtain ⟨k, hkEq, hkNone, hkSome⟩ := hR
        simp only [hkEq, draftExtractQueryWord, runWith_norm, pmf_norm, PMF.map,
          Function.comp_def, Prod.map, id_eq]
        rw [hRunQ w']
        simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨raw, _⟩ _ => ?_
        cases (Decoder.option D).decode (raw.take rBound) <;>
          simp only [hkNone, hkSome, runWith_norm, pmf_norm]
  · intro a roSt' sh' st' ha
    supp_cases ha [draftVerifyStep, runWith_norm] with ⟨⟨ok, ro'⟩, hvMem, hcont⟩
    have hV := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
      normDraftStmt normDraftStmt_idem checkRel n ck _ prf roSt hs hvMem).1
    cases ok with
    | false =>
      rw [hLhsF] at hcont
      supp_cases hcont [runWith_norm]
      exact hV
    | true =>
      rw [hLhsT] at hcont
      split at hcont
      · supp_cases hcont [runWith_norm]
        exact hV
      · supp_cases hcont [draftExtractQueryWord, runWith_norm] with ⟨⟨raw, _⟩, _, hfin⟩
        cases hdec : (Decoder.option D).decode raw <;> (
          simp only [hdec] at hfin
          supp_cases hfin [runWith_norm]
          exact hV)

private theorem runWith_extractedDraftAdversaryWordOfROMImpl_eq {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (bound replyBound : ℕ → ℕ)
    (A : WordROMDraftConservationAdversary) (n : ℕ) (keysWord : List Bool) (extSt : State) :
    ProbOracleComp.runWith oracle
      (extractedDraftAdversaryWordOfROMImpl d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A n keysWord) extSt =
    ProbOracleComp.runWith oracle
      (extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A n keysWord) extSt := by
  dsimp only [extractedDraftAdversaryWordOfROMImpl, extractedDraftAdversaryWordOfROM,
    extractedDraftAdversaryOfROM, romDraftVOLEHandlerWord, romDraftWordToTypedHandler]
  apply runWith_romVOLEHandlerWordWith_eq_simulate wordROMDraftStmtDecoder
  · exact fun _ _ _ => rfl
  intro arg ⟨ro₁, ro₂⟩ sh st hs
  have hPure {r : List Bool} (a : List Bool) (roSt' sh' st') (ha : ((a, roSt', sh'), st') ∈
      (ProbOracleComp.runWith oracle (pure (r, (ro₁, ro₂), sh)) st).support) :
      WordTraceLenInv d sdLen comLen rowLen chalLen normDraftStmt n roSt' := by
    supp_cases ha [runWith_norm]
    exact hs
  let DQ := DraftQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
  dsimp only [draftSignBranchWord]
  rcases wordROMDraftQueryDecoder.decode arg with ⟨ctx, hint⟩ | ireq | sreq <;>
    dsimp only [wordROMDraftQueryToTyped, consDraftToExtractedInner, encROMDraftReplyFor,
      StateT.run]
  · refine ⟨?_, fun _ _ _ _ ha => by
      supp_cases ha [draftAgreeBranchWord, runWith_norm]
      exact hs⟩
    simp only [draftAgreeBranchWord, decodeDraftReply, runWith_norm, pmf_norm, PMF.map,
      Function.comp_def, Prod.map, id_eq]
    refine congrArg (PMF.bind _) (funext fun ⟨raw, _⟩ => ?_)
    cases (Decoder.option issueAgreementDecoder).decode (raw.take (replyBound n)) <;> rfl
  · dsimp only [draftIssueBranchWord]
    rcases sh.pending[ireq.ticket]? with _ | agreed
    on_goal 2 =>
      dsimp only
      split_ifs
      · let q : ROMIssueWitness (List Bool) (List Bool) → DQ :=
          fun w => .issue ⟨ireq.ticket, ireq.commitment, w.nullifier, w.opening⟩
        refine runWith_draftVerifyExtract_sim Decoder.bits oracle (decWit := decWit)
          (rBound := replyBound n) (sh := sh) hs (fun | .issue w => some w | .spend _ => none) q
          (fun w => ProbOracleComp.query (q w)) (fun _ => ireq.ticket :: sh.consumed)
          (fun _ => .issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩)
          (fun _ => ProbOracleComp.runWith_query ..) (fun _ => rfl) (fun _ => rfl) (fun _ => by
            dsimp only [draftIssueExtractWord]
            cases wordROMConservationWitnessDecoder.decode _ <;> rfl) fun _ => by
              cases Protocols.VOLE.extractWitnessFromTrace (Seed := List Bool) (IV := List Bool)
                _ _ _ _ with | spend _ => rfl | issue _ => exact ⟨_, rfl, rfl, fun _ => rfl⟩
    all_goals exact ⟨by simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def], hPure⟩
  · dsimp only [draftSpendBranchWord]
    split_ifs
    · let q : ROMSpendWitness (List Bool) (List Bool) (List Bool) → DQ :=
        fun w => .spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, sreq.changeCommitment, w.oldCredit,
          w.oldOpening, w.oldRefund, w.signature, w.newNullifier, w.newCredit, w.newOpening⟩
      refine runWith_draftVerifyExtract_sim spendReplyDecoder oracle (decWit := decWit)
        (rBound := replyBound n) (sh := sh) hs (fun | .issue _ => none | .spend w => some w) q
        (fun w => ProbOracleComp.query (q w)) (fun _ => sh.consumed)
        (fun r => .spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, r.refund, sreq.changeCommitment⟩)
        (fun _ => ProbOracleComp.runWith_query ..) (fun _ => rfl) (fun _ => rfl) (fun _ => by
          dsimp only [draftSpendExtractWord]
          cases wordROMConservationWitnessDecoder.decode _ <;> rfl) fun _ => by
            cases Protocols.VOLE.extractWitnessFromTrace (Seed := List Bool) (IV := List Bool)
              _ _ _ _ with | issue _ => rfl | spend _ => exact ⟨_, rfl, rfl, fun _ => rfl⟩
    · exact ⟨by simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def], hPure⟩

open DraftROPolyConsts in
/-- Straight-line extraction of any efficient `WordROMDraftConservationAdversary` preserves
`IsOraclePPT` into `IssuerBridge.WordDraftAdversary`. -/
theorem isOraclePPT_extractedDraftAdversaryWordOfROM
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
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
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (replyBound : ℕ → ℕ) (hreplyBound : ComputableInPolyTime replyBound encUnary encUnary)
    (A : WordROMDraftConservationAdversary) (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (extractedDraftAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel bound replyBound A) := by
  refine IsOraclePPT.congr ?_ fun _ _ _ oracle _ =>
    runWith_extractedDraftAdversaryWordOfROMImpl_eq oracle ..
  obtain ⟨⟨qC, qD, hqb⟩, ⟨pc, pd, hkeysBound⟩, ⟨dc, dd, hdecBound⟩⟩ := And.intro hA.query_bounds
    (And.intro wordPairDecoder.computableInPolyTime.polyBounded_length.exists_le
      wordROMDraftQueryDecoder.computableInPolyTime.polyBounded_length.exists_le)
  obtain ⟨⟨rC, rD, hrbBound⟩, ⟨agC, agD, hagBound⟩, ⟨spC, spD, hspBound⟩⟩ := And.intro
    hreplyBound.polyBounded_length.exists_le (And.intro
      (Decoder.option issueAgreementDecoder).computableInPolyTime.polyBounded_length.exists_le
      (Decoder.option spendReplyDecoder).computableInPolyTime.polyBounded_length.exists_le)
  obtain ⟨⟨sdC, sdD, hsdBound⟩, ⟨comC, comD, hcomBound⟩, ⟨chC, chD, hchBound⟩⟩ := And.intro
    hsdLen.polyBounded_length.exists_le
    (And.intro hcomLen.polyBounded_length.exists_le hchalLen.polyBounded_length.exists_le)
  obtain ⟨fsC, fsD, hfsBound⟩ := (computableInPolyTime_canonicalizeFSQuery (d := d)
    (encIn := encProd encUnary encWordFSQuery) (comLen := fun p => comLen p.1) (q := Prod.snd)
    (rowLen := fun p => rowLen p.1) (by realize_ppt) (by realize_ppt)
    computableInPolyTime_normDraftStmt (by realize_ppt)).polyBounded_length.exists_le
  let B : DraftROPolyConsts :=
    ⟨qC, qD, pc, pd, dc, dd, rC, rD, agC, agD, spC, spD, sdC, sdD, comC, comD, chC, chD, fsC, fsD⟩
  let C : DraftROCerts d sdLen comLen rowLen chalLen B := ⟨hsdBound, hcomBound, hchBound, hfsBound⟩
  refine isOraclePPT_run_romVOLEHandlerWordWith_of_budget (encσ := encWordROMDraftShadowState)
    d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen hchalLen computableInPolyTime_normDraftStmt
    normDraftStmt_idem ⟨[], [], []⟩ (isOraclePPTOn_draftSignBranchWord d hsdLen hcomLen hrowLen
      hchalLen hexpand hdecWit hchalToIdx hcheckRel hbound hreplyBound) hA (fun a => B.Q a) (by
      dsimp only [Q, encParamInput]
      fun_prop)
    (fun a => (hqb a.1 a.2).1) (fun a => (hqb a.1 a.2).2)
    (fun a _ sh => ∀ t ∈ sh.pending, (encAgreedTicket t).length ≤ B.ticketMax a)
    (fun _ _ h => by cases h) (fun _ _ _ h => h) (B.signMaxOut d) (B.polyBounded_signMaxOut d)
    fun a _ arg roSt sh _ hargLen hroInv hpendMem out roSt' sh' hres => ?_
  have hkeep0 := And.intro (And.intro hroInv hpendMem)
    (Nat.le_add_right (encWordVOLEWithState d encWordROMDraftShadowState (roSt, sh)).length
      (B.signMaxOut d a))
  have hpow {c k m n : ℕ} (h : m ≤ n) := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)
  have hrbA : replyBound a.1 ≤ B.rbMax a := (by simpa [encUnary_apply] using hrbBound a.1 :
      _ ≤ _).trans (hpow (by enc_len [encParamInput, encUnary_apply]))
  have hpkLen : (wordPairDecoder.decode a.2).1.length ≤ B.pDecMax a := (by enc_len [encWordPair] :
      _ ≤ (encWordPair _).length).trans ((hkeysBound a.2).trans
    (hpow (by enc_len [encParamInput, encBits_apply])))
  have hqdec : (encWordROMDraftQuery (wordROMDraftQueryDecoder.decode arg)).length ≤ B.qDecMax a :=
    (hdecBound arg).trans (hpow (by enc_len [encBits_apply]))
  dsimp only [draftSignBranchWord] at hres
  rcases hq : wordROMDraftQueryDecoder.decode arg with ⟨ctx, hint⟩ | ireq | sreq
  · rw [hq, length_encWordROMDraftQuery_agreeIssue] at hqdec
    supp_cases hres [hq, draftAgreeBranchWord, OracleComp.support]
      with ⟨_, ⟨raw, _, rfl⟩, rfl, rfl, rfl⟩
    cases hdec : (Decoder.option issueAgreementDecoder).decode (raw.take (replyBound a.1)) with
    | none => exact hkeep0
    | some ag =>
      have hagLen : _ ≤ B.agMax a := draftRO_replyDec_le _ hagBound hrbA hdec
      have htick : (encAgreedTicket ⟨ctx, ag.amount⟩).length ≤ B.ticketMax a := by
        enc_len [ticketMax, encAgreedTicket_apply, encIssueAgreement_apply] at hqdec hagLen ⊢
      have happ := length_encList_append_singleton encAgreedTicket sh.pending ⟨ctx, ag.amount⟩
      refine ⟨⟨hroInv, fun t ht => (List.mem_append.1 ht).elim (hpendMem t)
        fun h => List.mem_singleton.1 h ▸ htick⟩, ?_⟩
      enc_len [encWordVOLEWithState, signMaxOut, shStepMax, encWordROMDraftShadowState_apply]
  on_goal 1 =>
    rw [hq, length_encWordROMDraftQuery_issue] at hqdec
    simp only [hq, draftIssueBranchWord] at hres
    rcases hpen : sh.pending[ireq.ticket]? with _ | agreed <;> simp only [hpen] at hres
    on_goal 2 =>
      have htickA := hpendMem agreed (List.mem_of_getElem? hpen)
      split_ifs at hres
      · refine draftRO_verifyExtract_support Decoder.bits C hroInv hpendMem hres
          (rBound := replyBound a.1) (fun _ => ireq.ticket :: sh.consumed)
          (fun _ => .issue ⟨agreed.ctx, agreed.amount, ireq.commitment⟩) (fun _ => by
            dsimp only [draftIssueExtractWord]
            cases wordROMConservationWitnessDecoder.decode _ <;>
              first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
          (by enc_len [length_encWordROMDraftStmt_issue, stmtMax, encROMIssueStatement_apply,
            encAgreedTicket_apply, encWordROMDraftIssueRequest_apply] at htickA hqdec ⊢)
          (by enc_len [encWordROMDraftIssueRequest_apply] at hqdec ⊢) fun _ _ _ => by
            enc_len [length_encWordROMConservationQuery_issue, shStepMax,
              encROMIssueStatement_apply, encAgreedTicket_apply,
              encWordROMDraftIssueRequest_apply] at htickA hqdec ⊢
  on_goal 3 =>
    rw [hq, length_encWordROMDraftQuery_spend] at hqdec
    simp only [hq, draftSpendBranchWord] at hres
    split_ifs at hres
    · refine draftRO_verifyExtract_support spendReplyDecoder C hroInv hpendMem hres
        (rBound := replyBound a.1) (fun _ => sh.consumed)
        (fun rep => .spend ⟨sreq.ctx, sreq.nullifier, sreq.debit, rep.refund,
          sreq.changeCommitment⟩) (fun _ => by
            dsimp only [draftSpendExtractWord]
            cases wordROMConservationWitnessDecoder.decode _ <;>
              first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        (by enc_len [length_encWordROMDraftStmt_spend, stmtMax, encROMDraftSpendStatement_apply,
          encWordROMDraftSpendRequest_apply] at hqdec ⊢)
        (by enc_len [encWordROMDraftSpendRequest_apply] at hqdec ⊢) fun raw rep hdec => by
          have hspLen : _ ≤ B.spMax a := draftRO_replyDec_le _ hspBound hrbA hdec
          enc_len [length_encWordROMConservationQuery_spend, shStepMax,
            encROMSpendStatement_apply, encSpendReply_apply,
            encWordROMDraftSpendRequest_apply] at hqdec hspLen ⊢
  all_goals
    supp_cases hres [OracleComp.support]
    exact hkeep0

end

end Cslib.Crypto.AnonymousToken
