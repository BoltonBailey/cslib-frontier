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
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.Conservation`

Realizes the straight-line `AnonymousToken.Conservation` VOLEitH conservation extraction
reduction (`extractedAdversaryWordOfROM`) in word-level strict oracle PPT
(`isOraclePPT_extractedAdversaryWordOfROM`), proves exact `PMF` equivalence with
`ROBridge.extractedAdversaryOfROM` (`eval_runWith_romConsToExtracted_eq`), and derives the
conditional single-repetition bound
`romUnextractedConservationWordGame_succProbability_le_negligible_add_of_soundnessError` (not
the cited end-to-end VOLE-ACT security theorem: as `accept_le_of_soundnessError` shows, at constant
`d`, any statement with a non-witness in the image of `decWit` is accepted with probability at most
`2 ^ d * ε_rel n` for every prover; multi-repetition soundness remains open under #7068).
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

@[expose] public section

/-! ## Section 4: `AnonymousToken.Conservation` ROM bridge -/

section ConservationEncodings

/-- Binary encoding of a public ROM issuance statement. -/
enc_structure encROMIssueStatement : ROMIssueStatement (List Bool) (List Bool) where
  ctx : encBits, amount : encNat, commitment : encBits

/-- Binary encoding of a public ROM spend statement. -/
enc_structure encROMSpendStatement :
    ROMSpendStatement (List Bool) (List Bool) (List Bool) where
  ctx : encBits, nullifier : encBits, debit : encNat, refund : encNat,
  changeCommitment : encBits

/-- Binary encoding of a secret ROM issuance witness. -/
enc_structure encROMIssueWitness : ROMIssueWitness (List Bool) (List Bool) where
  nullifier : encBits, opening : encBits

/-- Binary encoding of a secret ROM spend witness. -/
enc_structure encROMSpendWitness :
    ROMSpendWitness (List Bool) (List Bool) (List Bool) where
  oldCredit : encNat, oldOpening : encBits, oldRefund : encNat, signature : encBits,
  newNullifier : encBits, newCredit : encNat, newOpening : encBits

end ConservationEncodings

attribute [fun_prop] encROMIssueStatement_ctx_polyTime encROMIssueStatement_amount_polyTime
  encROMIssueStatement_commitment_polyTime encROMIssueStatement_mk_polyTime
attribute [fun_prop] encROMSpendStatement_ctx_polyTime encROMSpendStatement_nullifier_polyTime
  encROMSpendStatement_debit_polyTime encROMSpendStatement_refund_polyTime
  encROMSpendStatement_changeCommitment_polyTime encROMSpendStatement_mk_polyTime
attribute [fun_prop] encROMIssueWitness_nullifier_polyTime encROMIssueWitness_opening_polyTime
  encROMIssueWitness_mk_polyTime
attribute [fun_prop] encROMSpendWitness_oldCredit_polyTime encROMSpendWitness_oldOpening_polyTime
  encROMSpendWitness_oldRefund_polyTime encROMSpendWitness_signature_polyTime
  encROMSpendWitness_newNullifier_polyTime encROMSpendWitness_newCredit_polyTime
  encROMSpendWitness_newOpening_polyTime encROMSpendWitness_mk_polyTime

/-- Total decoder for `encROMIssueStatement`. -/
def romIssueStatementDecoder : Decoder encROMIssueStatement :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).map
    (fun (ctx, amt, com) => ⟨ctx, amt, com⟩)
    (fun r => (r.ctx, r.amount, r.commitment))
    (fun _ => rfl)
    (fun (ctx, amt, com) => (encROMIssueStatement_apply ⟨ctx, amt, com⟩).symm)

/-- Total decoder for `encROMSpendStatement`. -/
def romSpendStatementDecoder : Decoder encROMSpendStatement :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.nat Decoder.bits)))).map
    (fun (ctx, nf, deb, ref, cc) => ⟨ctx, nf, deb, ref, cc⟩)
    (fun r => (r.ctx, r.nullifier, r.debit, r.refund, r.changeCommitment))
    (fun _ => rfl)
    (fun (ctx, nf, deb, ref, cc) => (encROMSpendStatement_apply ⟨ctx, nf, deb, ref, cc⟩).symm)

/-- Equivalence between `ROMConservationQuery` and the tagged sum of issue/spend statements. -/
def romConservationQueryEquiv :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) ≃
      ROMIssueStatement (List Bool) (List Bool) ⊕
        ROMSpendStatement (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue q => .inl q
    | .spend q => .inr q
  invFun
    | .inl q => .issue q
    | .inr q => .spend q
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Tagged sum encoding of `ROMConservationQuery` on bit strings. -/
abbrev encWordROMConservationQuery :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romConservationQueryEquiv.toEmbedding.trans
    (encSum encROMIssueStatement encROMSpendStatement)

/-- Total decoder for `encWordROMConservationQuery`. -/
def wordROMConservationQueryDecoder : Decoder encWordROMConservationQuery :=
  (Decoder.sum romIssueStatementDecoder romSpendStatementDecoder).map
    romConservationQueryEquiv.symm romConservationQueryEquiv romConservationQueryEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Total decoder for `encROMIssueWitness`. -/
def romIssueWitnessDecoder : Decoder encROMIssueWitness :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun (nf, op) => ⟨nf, op⟩)
    (fun w => (w.nullifier, w.opening))
    (fun _ => rfl)
    (fun (nf, op) => (encROMIssueWitness_apply ⟨nf, op⟩).symm)

/-- Total decoder for `encROMSpendWitness`. -/
def romSpendWitnessDecoder : Decoder encROMSpendWitness :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
        Decoder.bits)))))).map
    (fun (oc, oo, oref, sig, nnf, nc, no) => ⟨oc, oo, oref, sig, nnf, nc, no⟩)
    (fun w => (w.oldCredit, w.oldOpening, w.oldRefund, w.signature, w.newNullifier,
      w.newCredit, w.newOpening))
    (fun _ => rfl)
    (fun (oc, oo, oref, sig, nnf, nc, no) =>
      (encROMSpendWitness_apply ⟨oc, oo, oref, sig, nnf, nc, no⟩).symm)

/-- Equivalence between `ROMConservationWitness` and the tagged sum of issue/spend witnesses. -/
def romConservationWitnessEquiv :
    ROMConservationWitness (List Bool) (List Bool) (List Bool) ≃
      ROMIssueWitness (List Bool) (List Bool) ⊕
        ROMSpendWitness (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue w => .inl w
    | .spend w => .inr w
  invFun
    | .inl w => .issue w
    | .inr w => .spend w
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w <;> rfl

/-- Tagged sum encoding of `ROMConservationWitness` on bit strings. -/
abbrev encWordROMConservationWitness :
    ROMConservationWitness (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  romConservationWitnessEquiv.toEmbedding.trans
    (encSum encROMIssueWitness encROMSpendWitness)

/-- Total decoder for `encWordROMConservationWitness`. -/
def wordROMConservationWitnessDecoder : Decoder encWordROMConservationWitness :=
  (Decoder.sum romIssueWitnessDecoder romSpendWitnessDecoder).map
    romConservationWitnessEquiv.symm romConservationWitnessEquiv
    romConservationWitnessEquiv.left_inv
    (fun s => by cases s <;> rfl)

/-- Binary encoding of `ROMConservationStmt` pairing a public key and a conservation query. -/
enc_structure encWordROMConservationStmt :
    ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  publicKey : encBits, query : encWordROMConservationQuery

attribute [fun_prop] encWordROMConservationStmt_publicKey_polyTime
  encWordROMConservationStmt_query_polyTime encWordROMConservationStmt_mk_polyTime

/-- Total decoder for `encWordROMConservationStmt`. -/
def wordROMConservationStmtDecoder : Decoder encWordROMConservationStmt :=
  (Decoder.pair Decoder.bits wordROMConservationQueryDecoder).map
    (fun (pk, q) => ⟨pk, q⟩)
    (fun s => (s.publicKey, s.query))
    (fun _ => rfl)
    (fun (pk, q) => (encWordROMConservationStmt_apply ⟨pk, q⟩).symm)

/-- Word-encoded client request for the unextracted ROM conservation game, pairing a public
query with an arbitrary-length `WordVOLEITHProof`. -/
structure WordROMConservationRequest where
  /-- Public issue or spend query visible to the issuer. -/
  query : ROMConservationQuery (List Bool) (List Bool) (List Bool)
  /-- Word-level VOLEitH proof for `⟨pk, query⟩`. -/
  proof : WordVOLEITHProof
  deriving DecidableEq

/-- Binary encoding of `WordROMConservationRequest`. -/
enc_structure encWordROMConservationRequest : WordROMConservationRequest where
  query : encWordROMConservationQuery, proof : encWordVOLEITHProof

attribute [fun_prop] encWordROMConservationRequest_query_polyTime
  encWordROMConservationRequest_proof_polyTime encWordROMConservationRequest_mk_polyTime

/-- Total decoder for `encWordROMConservationRequest`. -/
def wordROMConservationRequestDecoder : Decoder encWordROMConservationRequest :=
  (Decoder.pair wordROMConservationQueryDecoder wordVOLEITHProofDecoder).map
    (fun (q, prf) => ⟨q, prf⟩)
    (fun r => (r.query, r.proof))
    (fun _ => rfl)
    (fun (q, prf) => (encWordROMConservationRequest_apply ⟨q, prf⟩).symm)

/-- Lift a `WordROMConservationRequest` into a typed `ROMConservationRequest`. -/
def wordROMConservationRequestToTyped (d comLen rowLen : ℕ)
    (r : WordROMConservationRequest) :
    ROMConservationRequest (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool) where
  query := r.query
  proof := wordProofToTyped d comLen rowLen r.proof

/-- Canonical encoded `ROMConservationStmt` associated with issuer key `pk` and query `q`. -/
def wordConsStmt (pk : List Bool)
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool)) : List Bool :=
  encWordROMConservationStmt ⟨pk, q⟩

/-- Target commitment committed/certified by a public `ROMConservationQuery`. -/
def wordConsTargetCom :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) → List Bool
  | .issue q => q.commitment
  | .spend q => q.changeCommitment

/-- Target refund balance signed upon accepting a public `ROMConservationQuery`. -/
def wordConsTargetRefund :
    ROMConservationQuery (List Bool) (List Bool) (List Bool) → ℕ
  | .issue _ => 0
  | .spend q => q.refund

/-- Target commitment associated with an extracted `Conservation.Request`. -/
private def wordExtractedReqTargetCom :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → List Bool
  | .issue r => r.commitment
  | .spend r => r.changeCommitment

/-- Target refund associated with an extracted `Conservation.Request`. -/
def wordExtractedReqTargetRefund :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) → ℕ
  | .issue _ => 0
  | .spend r => r.refund

/-- Convert `(query, witness)` directly into an extracted `Conservation.Request`, agreeing
with `romConservationToExtractedRequest` on every proof. -/
def wordConsReqToExtracted
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (wit : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  match q with
  | .issue qi =>
    match wit with
    | .issue wi => .issue ⟨qi.ctx, qi.amount, qi.commitment, wi.nullifier, wi.opening⟩
    | .spend _ => .issue ⟨qi.ctx, qi.amount, qi.commitment, [], []⟩
  | .spend qs =>
    match wit with
    | .spend ws =>
      .spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund, qs.changeCommitment,
        ws.oldCredit, ws.oldOpening, ws.oldRefund, ws.signature,
        ws.newNullifier, ws.newCredit, ws.newOpening⟩
    | .issue _ =>
      .spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund, qs.changeCommitment,
        0, [], 0, [], [], 0, []⟩

private theorem wordConsReqToExtracted_eq {d comLen rowLen : ℕ}
    (req : ROMConservationRequest (List Bool) (List Bool) (List Bool) d comLen rowLen
      (List Bool) (List Bool) (List Bool))
    (wit : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    wordConsReqToExtracted req.query wit = romConservationToExtractedRequest req wit := by
  rcases req with ⟨q, prf⟩
  cases q <;> cases wit <;> rfl

/-- Decode bit-string witnesses from `rowLen n`-bit VOLE rows via a total bit-word decoder. -/
def wordConsDecWitBit (rowLen : ℕ → ℕ) (decWit : ℕ → List Bool → List Bool) (n : ℕ) :
    BitString (rowLen n) → ROMConservationWitness (List Bool) (List Bool) (List Bool) :=
  fun bs => wordROMConservationWitnessDecoder.decode (decWit n (List.ofFn bs))

/-- Uniform word-level unextracted ROM credit-conservation adversary. -/
abbrev WordROMConservationAdversary :=
  ℕ → List Bool → FunctionOracleComp ROMWordOp (List Bool)

/-- Fix the commitment-key component `ck` of a word-level conservation adversary. -/
def WordROMConservationAdversary.atKey (A : WordROMConservationAdversary) (ck : List Bool) :
    ℕ → List Bool → FunctionOracleComp ROMWordOp (List Bool) :=
  fun n pk => A n (encWordPair (pk, ck))

end

public section

/-- Translate a typed `ROMConservationSpec` oracle into the word-level `ROMWordOp × List Bool`
interface. -/
private noncomputable def romConsWordToTypedHandler
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (n : ℕ)
    (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (ROMConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  match q.1 with
  | .sign =>
    let r := wordROMConservationRequestDecoder.decode q.2
    (encSilentOption encBits) <$>
      ProbOracleComp.query
        (Sum.inl (wordROMConservationRequestToTyped d (comLen n) (rowLen n) r))
  | .leaf =>
    let ql := (wordLeafQueryDecoder d).decode q.2
    (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
      encProd encBits encBits
        (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
      ProbOracleComp.query (Sum.inr (Sum.inl ql))
  | .fs =>
    let qfs := wordFSQueryDecoder.decode q.2
    let qTyped := wordFSQueryToTyped d (comLen n) (rowLen n)
      wordROMConservationStmtDecoder.decode qfs
    encBitString (chalLen n) <$> ProbOracleComp.query (Sum.inr (Sum.inr qTyped))

/-- Simulate a `WordROMConservationAdversary` against a typed `ROMConservationSpec` oracle. -/
private noncomputable def romConsAdversaryToTyped
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  ProbOracleComp.simulate (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n)
    (A.atKey ck n pk)

/-- Length-gated wrapper around `romConsAdversaryToTyped` that outputs `[]` (making zero queries)
when `pk.length > pkBound n`, giving uniform query bounds across all public keys `pk`. -/
noncomputable def romConsAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMConservationSpec (List Bool) (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  if pk.length ≤ pkBound n then
    romConsAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk
  else
    pure []

end

public section

private theorem isCostBounded_romConsAdversaryToTypedBounded
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    {A : WordROMConservationAdversary} {m Q_leaf Q_FS : ℕ → ℕ}
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .sign)) (A n (encWordPair (pk, ck))) (m n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n))
    (n : ℕ) (ck pk : List Bool) :
    OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (m n) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q_leaf n) ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q_FS n) := by
  by_cases hlen : pk.length ≤ pkBound n
  · dsimp only [romConsAdversaryToTypedBounded]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)]
    have hsim (costIn : ROMWordOp × List Bool → ℕ) (costOut : _ → ℕ)
        (hstep : ∀ q, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costOut)
          (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q) (costIn q))
        {bound : ℕ}
        (hA : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costIn)
          (A.atKey ck n pk) bound) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costOut)
          (romConsAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk) bound := by
      dsimp only [romConsAdversaryToTyped]
      exact ProbOracleComp.isCostBounded_simulate hstep hA
    refine ⟨hsim _ _ (fun q => ?_) (hm n pk ck),
        hsim _ _ (fun q => ?_) (hleaf n pk ck),
        hsim _ _ (fun q => ?_) (hfs n pk ck)⟩
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simpa [romConsWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff] using
          (ProbOracleComp.isCostBounded_query _ _).mono (by simp)
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simpa [romConsWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff,
          Protocols.VOLE.voleithLeafCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithLeafCost])
    · rcases q with ⟨op, arg⟩
      cases op <;>
        simpa [romConsWordToTypedHandler, romWordOpCost, OracleComp.isCostBounded_map_iff,
          Protocols.VOLE.voleithFSCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithFSCost])
  · have hfalse : (pk.length ≤ pkBound n) = False := eq_false hlen
    dsimp only [romConsAdversaryToTypedBounded]
    simp only [hfalse, ite_false]
    exact ⟨OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _⟩

private theorem computableInPolyTime_romConsQueryElim {γ δ : Type} {encIn : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    (q : γ → ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (left : γ → ROMIssueStatement (List Bool) (List Bool) → δ)
    (right : γ → ROMSpendStatement (List Bool) (List Bool) (List Bool) → δ)
    (hq : ComputableInPolyTime q encIn encWordROMConservationQuery)
    (hl : ComputableInPolyTime (fun p : γ × ROMIssueStatement (List Bool) (List Bool) =>
      left p.1 p.2) (encProd encIn encROMIssueStatement) encOut)
    (hr : ComputableInPolyTime (fun p : γ × ROMSpendStatement (List Bool) (List Bool) (List Bool) =>
      right p.1 p.2) (encProd encIn encROMSpendStatement) encOut) :
    ComputableInPolyTime (fun x => match q x with
      | .issue qi => left x qi
      | .spend qs => right x qs) encIn encOut := by
  have hsum : ComputableInPolyTime (fun x => romConservationQueryEquiv (q x)) encIn
      (encSum encROMIssueStatement encROMSpendStatement) :=
    (ComputableInPolyTime.of_eq (f := romConservationQueryEquiv)
      (encOut := encSum encROMIssueStatement encROMSpendStatement) fun _ => rfl).comp hq
  refine (ComputableInPolyTime.sumElimWithInput hsum hl hr).of_enc_eq fun x => ?_
  cases q x <;> rfl

private theorem computableInPolyTime_romConsWitnessElim {γ δ : Type} {encIn : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    (w : γ → ROMConservationWitness (List Bool) (List Bool) (List Bool))
    (left : γ → ROMIssueWitness (List Bool) (List Bool) → δ)
    (right : γ → ROMSpendWitness (List Bool) (List Bool) (List Bool) → δ)
    (hw : ComputableInPolyTime w encIn encWordROMConservationWitness)
    (hl : ComputableInPolyTime (fun p : γ × ROMIssueWitness (List Bool) (List Bool) =>
      left p.1 p.2) (encProd encIn encROMIssueWitness) encOut)
    (hr : ComputableInPolyTime (fun p : γ × ROMSpendWitness (List Bool) (List Bool) (List Bool) =>
      right p.1 p.2) (encProd encIn encROMSpendWitness) encOut) :
    ComputableInPolyTime (fun x => match w x with
      | .issue wi => left x wi
      | .spend ws => right x ws) encIn encOut := by
  have hsum : ComputableInPolyTime (fun x => romConservationWitnessEquiv (w x)) encIn
      (encSum encROMIssueWitness encROMSpendWitness) :=
    (ComputableInPolyTime.of_eq (f := romConservationWitnessEquiv)
      (encOut := encSum encROMIssueWitness encROMSpendWitness) fun _ => rfl).comp hw
  refine (ComputableInPolyTime.sumElimWithInput hsum hl hr).of_enc_eq fun x => ?_
  cases w x <;> rfl

private theorem computableInPolyTime_wordConsTargetCom :
    ComputableInPolyTime wordConsTargetCom encWordROMConservationQuery encBits := by
  refine (computableInPolyTime_romConsQueryElim id (fun _ qi => qi.commitment)
    (fun _ qs => qs.changeCommitment) ComputableInPolyTime.id'
    (encROMIssueStatement_commitment_polyTime (.snd _ _))
    (encROMSpendStatement_changeCommitment_polyTime (.snd _ _))).of_enc_eq fun q => by
      cases q <;> rfl

private theorem computableInPolyTime_wordConsTargetRefund :
    ComputableInPolyTime wordConsTargetRefund encWordROMConservationQuery encNat := by
  refine (computableInPolyTime_romConsQueryElim id (fun _ _ => 0)
    (fun _ qs => qs.refund) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0)
    (encROMSpendStatement_refund_polyTime (.snd _ _))).of_enc_eq fun q => by
      cases q <;> rfl

private theorem computableInPolyTime_wordConsReqToExtracted :
    ComputableInPolyTime
      (fun p : ROMConservationQuery (List Bool) (List Bool) (List Bool) ×
          ROMConservationWitness (List Bool) (List Bool) (List Bool) =>
        wordConsReqToExtracted p.1 p.2)
      (encProd encWordROMConservationQuery encWordROMConservationWitness)
      Conservation.encWordRequest := by
  have hreqSymm : ComputableInPolyTime Conservation.requestEquiv.symm
      Conservation.encRequestSum Conservation.encWordRequest :=
    ComputableInPolyTime.of_eq fun s => by cases s <;> rfl
  refine (computableInPolyTime_romConsQueryElim Prod.fst
    (fun p qi =>
      match p.2 with
      | .issue wi =>
        Conservation.Request.issue ⟨qi.ctx, qi.amount, qi.commitment, wi.nullifier, wi.opening⟩
      | .spend _ =>
        Conservation.Request.issue ⟨qi.ctx, qi.amount, qi.commitment, [], []⟩)
    (fun p qs =>
      match p.2 with
      | .spend ws =>
        Conservation.Request.spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund,
          qs.changeCommitment, ws.oldCredit, ws.oldOpening, ws.oldRefund, ws.signature,
          ws.newNullifier, ws.newCredit, ws.newOpening⟩
      | .issue _ =>
        Conservation.Request.spend ⟨qs.ctx, qs.nullifier, qs.debit, qs.refund,
          qs.changeCommitment, 0, [], 0, [], [], 0, []⟩)
    (.fst _ _) ?_ ?_).of_enc_eq fun ⟨q, w⟩ => by cases q <;> cases w <;> rfl
  · refine (computableInPolyTime_romConsWitnessElim (fun x => Prod.snd x.1)
      (fun x wi => Conservation.requestEquiv.symm (Sum.inl
        ⟨x.2.ctx, x.2.amount, x.2.commitment, wi.nullifier, wi.opening⟩))
      (fun x _ => Conservation.requestEquiv.symm (Sum.inl
        ⟨x.2.ctx, x.2.amount, x.2.commitment, [], []⟩))
      (by fun_prop) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨p, qi⟩ => by
      cases p.2 <;> rfl
  · refine (computableInPolyTime_romConsWitnessElim (fun x => Prod.snd x.1)
      (fun x _ => Conservation.requestEquiv.symm (Sum.inr
        ⟨x.2.ctx, x.2.nullifier, x.2.debit, x.2.refund, x.2.changeCommitment,
          0, [], 0, [], [], 0, []⟩))
      (fun x ws => Conservation.requestEquiv.symm (Sum.inr
        ⟨x.2.ctx, x.2.nullifier, x.2.debit, x.2.refund, x.2.changeCommitment,
          ws.oldCredit, ws.oldOpening, ws.oldRefund, ws.signature,
          ws.newNullifier, ws.newCredit, ws.newOpening⟩))
      (by fun_prop) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨p, qs⟩ => by
      cases p.2 <;> rfl

end

public section

/-- Canonical bit-string normalizer for `ROMConservationStmt`: decode via the total statement
decoder and re-encode. -/
private def normConsStmt : List Bool → List Bool :=
  fun w => encWordROMConservationStmt (wordROMConservationStmtDecoder.decode w)

private theorem computableInPolyTime_normConsStmt :
    ComputableInPolyTime normConsStmt encBits encBits :=
  ComputableInPolyTime.encoding_comp wordROMConservationStmtDecoder.computableInPolyTime

private theorem computableInPolyTime_wordConsStmt {α : Type} {encIn : α ↪ List Bool}
    {pk : α → List Bool} {q : α → ROMConservationQuery (List Bool) (List Bool) (List Bool)}
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hq : ComputableInPolyTime q encIn encWordROMConservationQuery) :
    ComputableInPolyTime (fun a => wordConsStmt (pk a) (q a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (encWordROMConservationStmt_mk_polyTime hpk hq)

attribute [local fun_prop] computableInPolyTime_normConsStmt computableInPolyTime_wordConsStmt
  computableInPolyTime_canonicalizeFSQuery

private theorem normConsStmt_idem (w : List Bool) :
    normConsStmt (normConsStmt w) = normConsStmt w := by
  dsimp only [normConsStmt]
  rw [wordROMConservationStmtDecoder.decode_enc]

/-- Standalone verification subcomputation factored out of `consSignBranchWord` so PPT proofs
compose without unfolding `voleithVerifyWord`. -/
private noncomputable def consVerifyStep (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (keysWord arg : List Bool) (roSt : WordVOLETraceState d) :
    ProbComp (Bool × WordVOLETraceState d) :=
  voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normConsStmt checkRel
    n ((Decoder.bits.pair Decoder.bits).decode keysWord).2
    (wordConsStmt ((Decoder.bits.pair Decoder.bits).decode keysWord).1
      (wordROMConservationRequestDecoder.decode arg).query)
    (wordROMConservationRequestDecoder.decode arg).proof roSt

private theorem isOraclePPTOn_consVerifyStep
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encProd encUnary encBits) encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encProd encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        (encProd encBits (encProd encBits encBits))))) encBool) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encBits (encWordVOLETraceState d)))
      (encProd encBool (encWordVOLETraceState d))
      (fun p => ProbOracleComp.sample
        (consVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          (Prod.fst p.1) (Prod.snd p.1) (Prod.fst p.2) (Prod.snd p.2))) := by
  have hcheckRel' : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
          List Bool × List Bool × List Bool =>
        checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        (encProd encBits (encProd encBits encBits))))) encBool :=
    hcheckRel.of_enc_eq fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl
  have hraw := (isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
    computableInPolyTime_normConsStmt hcheckRel').isOraclePPTOn (Operation := Unit)
  realize_ppt [consVerifyStep]

/-- Word-level verification, witness extraction, and oracle forwarding branch for
`extractedAdversaryWordOfROM`. -/
private noncomputable def consSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (param : ℕ × List Bool) (arg : List Bool) (roSt : WordVOLETraceState d) :
    FunctionOracleComp Unit (List Bool × WordVOLETraceState d) := do
  let vRes ← ProbOracleComp.sample
    (consVerifyStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      param.1 param.2 arg roSt)
  if vRes.1 = true then
    let r := wordROMConservationRequestDecoder.decode arg
    let witBits := extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit
      param.1 roSt.1 r.proof
    let wit := wordROMConservationWitnessDecoder.decode witBits
    let extReq := wordConsReqToExtracted r.query wit
    let cap := sigBound param.1
      (Conservation.wordTag (wordConsTargetCom r.query) (wordConsTargetRefund r.query)).length
    let resp ← List.take (cap + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), Conservation.encWordRequest extReq)
    pure (resp, vRes.2)
  else
    pure (encSilentOption encBits none, vRes.2)

private theorem isOraclePPTOn_consSignBranchWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      (encProd encUnary encBits) encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encProd encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encParamInput (encProd encBits (encWordVOLETraceState d)))
      (encProd encBits (encWordVOLETraceState d))
      (fun p => consSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound p.1 (Prod.fst p.2) (Prod.snd p.2)) := by
  have hver := isOraclePPTOn_consVerifyStep d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
    hchalLen expand hexpand chalToIdx hchalToIdx checkRel hcheckRel
  have hwit := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen
    hexpand hdecWit
  have hreq := computableInPolyTime_wordConsReqToExtracted
  have htag := Conservation.computableInPolyTime_wordTag
  have hcom := computableInPolyTime_wordConsTargetCom
  have href := computableInPolyTime_wordConsTargetRefund
  realize_ppt [consSignBranchWord]

private abbrev consSignStmt (caller : ℕ × List Bool) (arg : List Bool) : List Bool :=
  wordConsStmt ((Decoder.bits.pair Decoder.bits).decode caller.2).1
    (wordROMConservationRequestDecoder.decode arg).query

private abbrev consSignPrf (arg : List Bool) : WordVOLEITHProof :=
  (wordROMConservationRequestDecoder.decode arg).proof

private abbrev consSignGrowth (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (caller : ℕ × List Bool) (arg : List Bool) : ℕ :=
  voleithVerifyWordGrowth d sdLen comLen rowLen chalLen normConsStmt caller.1
    (consSignStmt caller arg) (consSignPrf arg)

private theorem polyBounded_consSignGrowth
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary) :
    PolyBounded (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
      (fun p => consSignGrowth d sdLen comLen rowLen chalLen p.1 p.2) :=
  polyBounded_voleithVerifyWordGrowth d hsdLen hcomLen hrowLen hchalLen
    computableInPolyTime_normConsStmt consSignStmt (by realize_ppt [consSignStmt])
    consSignPrf (by realize_ppt [consSignPrf])

/-- Word-level straight-line extracted `Conservation.WordExtractedAdversary` compiled from a
`WordROMConservationAdversary`. -/
noncomputable def extractedAdversaryWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (A : WordROMConservationAdversary) : Conservation.WordExtractedAdversary :=
  fun n keysWord =>
    let onSign := consSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
      checkRel sigBound
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen normConsStmt onSign (n, keysWord)))
        (A n keysWord)).run ([], [])

/-- Straight-line extraction of any efficient `WordROMConservationAdversary` preserves
`IsOraclePPT` into `Conservation.WordExtractedAdversary`. -/
theorem isOraclePPT_extractedAdversaryWordOfROM
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand decWit : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      (encProd encUnary encBits) encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      (encProd encUnary encBits) (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel : ComputableInPolyTime
      (fun ⟨⟨n, ck⟩, stmt, cols, uVec, preMsg, chal⟩ =>
        checkRel n ck stmt cols uVec preMsg chal)
      (encProd encParamInput (encProd encBits (encProd (encWordCols d)
        encVOLECheckTail))) encBool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) encNatPair encUnary)
    (A : WordROMConservationAdversary) (hA : IsOraclePPT encBits A) :
    IsOraclePPT encBits
      (extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound A) := by
  have honSign := isOraclePPTOn_consSignBranchWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx
    checkRel hcheckRel sigBound hsigBound
  have hgrowth := polyBounded_consSignGrowth d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen
  refine isOraclePPT_run_romVOLEHandlerWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen computableInPolyTime_normConsStmt normConsStmt_idem honSign
    (consSignGrowth d sdLen comLen rowLen chalLen) hgrowth ?_ hA
  intro caller reqWord roSt hinv res hmem
  supp_cases hmem [consSignBranchWord, consVerifyStep, OracleComp.support,
    ProbOracleComp.support_sample]
  all_goals
    exact voleithVerifyWord_support_growth d sdLen comLen rowLen chalLen expand chalToIdx
      normConsStmt normConsStmt_idem checkRel caller.1
      ((Decoder.bits.pair Decoder.bits).decode caller.2).2
      (wordConsStmt ((Decoder.bits.pair Decoder.bits).decode caller.2).1
        (wordROMConservationRequestDecoder.decode reqWord).query)
      (wordROMConservationRequestDecoder.decode reqWord).proof roSt hinv ‹_›

/-- Word-level random-oracle and signing handler for the unextracted anonymous-token
conservation experiment. -/
noncomputable def romUnextractedConservationHandlerWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ((op : ROMWordOp × List Bool) →
      WordVOLETraceState d ×
        List (ROMConservationQuery (List Bool) (List Bool) (List Bool)) →
      ProbComp (List Bool ×
        (WordVOLETraceState d ×
          List (ROMConservationQuery (List Bool) (List Bool) (List Bool)))))
  | ⟨.sign, arg⟩, ⟨roSt, accepted⟩ => do
      let r := wordROMConservationRequestDecoder.decode arg
      let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
        normConsStmt checkRel n ck (wordConsStmt keys.1 r.query) r.proof roSt
      if vRes.1 = true then do
        let out ← romConsAcceptReal Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n) keys
          (wordROMConservationRequestToTyped d (comLen n) (rowLen n) r) accepted
        pure (encSilentOption encBits out.1, (vRes.2, out.2))
      else
        pure (encSilentOption encBits none, (vRes.2, accepted))
  | ⟨.leaf, arg⟩, ⟨roSt, accepted⟩ => do
      let outSt ← memoizeLeafWord d sdLen comLen n
        ((wordLeafQueryDecoder d).decode arg) roSt.1
      pure (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), accepted))
  | ⟨.fs, arg⟩, ⟨roSt, accepted⟩ => do
      let outSt ← memoizeFSWord d comLen rowLen chalLen normConsStmt n
        (wordFSQueryDecoder.decode arg) roSt.2
      pure (outSt.1, ((roSt.1, outSt.2), accepted))

/-- Execute a word-level conservation adversary `A` against
`romUnextractedConservationHandlerWord` at commitment key `ck` and security parameter `n`. -/
noncomputable def runROMUnextractedConservationWord
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let ⟨targetCtx, _, acceptedQueries⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S n ck keys)).run (([], []), [])
  pure { publicKey := keys.1, targetCtx := targetCtx, acceptedQueries := acceptedQueries }

/-- Word-level unextracted anonymous-token conservation game in the random oracle model:
samples commitment key `ck ← BitString.sampleList n`, runs `runROMUnextractedConservationWord`,
and checks `romConservationAccept`. -/
noncomputable def romUnextractedConservationWordGame
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMConservationAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S A n ck
  pure (romConservationAccept run)

end

public section

private theorem list_take_succ_encOption {cap : ℕ} {opt : Option (List Bool)}
    (hopt : ∀ sig, opt = some sig → sig.length ≤ cap) :
    List.take (cap + 1) (encSilentOption encBits opt) = encSilentOption encBits opt := by
  refine List.take_of_length_le ?_
  cases opt with
  | none => simp [encSilentOption]
  | some sig =>
      have hlen := hopt sig rfl
      simp [encSilentOption, encBits_apply]
      omega

private theorem wordExtractedReqTargetCom_wordConsReqToExtracted
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (w : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    wordExtractedReqTargetCom (wordConsReqToExtracted q w) = wordConsTargetCom q := by
  cases q <;> cases w <;> rfl

private theorem wordExtractedReqTargetRefund_wordConsReqToExtracted
    (q : ROMConservationQuery (List Bool) (List Bool) (List Bool))
    (w : ROMConservationWitness (List Bool) (List Bool) (List Bool)) :
    wordExtractedReqTargetRefund (wordConsReqToExtracted q w) = wordConsTargetRefund q := by
  cases q <;> cases w <;> rfl

private theorem eval_voleithVerifyWord_consStmt_eq
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck pk arg : List Bool) (roSt : WordVOLETraceState d)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normConsStmt n roSt) :
    PMF.map
        (fun x : Bool × WordVOLETraceState d =>
          (x.1, repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMConservationStmtDecoder.decode n x.2))
        (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normConsStmt checkRel n ck
          (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query)
          (wordROMConservationRequestDecoder.decode arg).proof roSt).eval =
      (((Protocols.VOLE.voleithVerifyROM (wordExpandBit sdLen rowLen expand n)
          (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
          { publicKey := pk, query := (wordROMConservationRequestDecoder.decode arg).query }
          (wordProofToTyped d (comLen n) (rowLen n)
            (wordROMConservationRequestDecoder.decode arg).proof)).runState
          Protocols.VOLE.voleithMemoizeProg).run
          (repWordVOLETraceState d sdLen comLen rowLen chalLen
            wordROMConservationStmtDecoder.decode n roSt)).eval := by
  have hv := eval_voleithVerifyWord_eq wordROMConservationStmtDecoder d sdLen comLen rowLen
    chalLen expand chalToIdx checkRel n ck
    (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query)
    (wordROMConservationRequestDecoder.decode arg).proof roSt hs
  have hstmt :
      wordROMConservationStmtDecoder.decode
        (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query) =
      { publicKey := pk, query := (wordROMConservationRequestDecoder.decode arg).query } := by
    dsimp only [wordConsStmt]
    exact wordROMConservationStmtDecoder.decode_enc _
  have hfun : (fun s => encWordROMConservationStmt s) = ⇑encWordROMConservationStmt := rfl
  rw [hstmt, hfun] at hv
  exact hv

private noncomputable def romUnextractedConsTypedStep
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (n : ℕ) (ck : List Bool) (keys : List Bool × List Bool) :
    ROMWordOp × List Bool →
      StateT
        (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
          (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
          (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
          List (ROMConservationQuery (List Bool) (List Bool) (List Bool)))
        PMF (List Bool) :=
  fun q s =>
    ProbOracleComp.runWith
      (fun qT stT => ProbComp.eval
        (Protocols.VOLE.verifyGatedHandlerProg
          (Resp := ROMConservationIssuerSpec (List Bool) (List Bool) (List Bool) d
            (comLen n) (rowLen n) (List Bool) (List Bool) (List Bool) (List Bool))
          (wordExpandBit sdLen rowLen expand n) (wordChalToIdxBit d chalLen chalToIdx n)
          (fun req _ => some ({ publicKey := keys.1, query := req.query }, req.proof))
          (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
          (fun _ acc => pure (none, acc)) (fun _ => none)
          (romConsAcceptReal Prod.mk (Conservation.pairScheme S Conservation.wordTag n) keys)
          qT stT))
      (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q) s

private theorem eval_runROMUnextractedConservation_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedConservationWord d sdLen comLen rowLen chalLen expand chalToIdx checkRel
      S A n ck).eval =
    (runROMUnextractedConservation (wordExpandBit sdLen rowLen expand n)
      (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
      (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
      (Conservation.pairScheme S Conservation.wordTag n)
      (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  unfold runROMUnextractedConservationWord runROMUnextractedConservation
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support (S.keyGen n).eval _ _ fun keys hmem => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hmem
  simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte, romConsAdversaryToTyped,
    WordROMConservationAdversary.atKey]
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  have hBisim := runWith_romVOLEWord_bisim wordROMConservationStmtDecoder
    d sdLen comLen rowLen chalLen n
    (fun q s => (romUnextractedConservationHandlerWord d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel S n ck keys q s).eval)
    (romUnextractedConsTypedStep d sdLen comLen rowLen chalLen expand chalToIdx checkRel S n ck
      keys)
    (fun arg roSt accepted hs a roSt' accepted' ha => by
      supp_cases ha [romUnextractedConservationHandlerWord, apply_ite ProbComp.eval]
      all_goals
        exact (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          normConsStmt normConsStmt_idem checkRel n ck
          (wordConsStmt keys.1 (wordROMConservationRequestDecoder.decode arg).query)
          (wordROMConservationRequestDecoder.decode arg).proof roSt hs ‹_›).1)
    (fun arg roSt accepted hs => by
      dsimp only [romUnextractedConsTypedStep]
      simp only [romUnextractedConservationHandlerWord, romConsWordToTypedHandler,
        wordROMConservationRequestToTyped, repWordVOLETraceState, runWith_norm, pmf_norm]
      dsimp only [Protocols.VOLE.verifyGatedHandlerProg]
      have hv := eval_voleithVerifyWord_consStmt_eq d sdLen comLen rowLen chalLen expand
        chalToIdx checkRel n ck keys.1 arg roSt hs
      dsimp only [repWordVOLETraceState] at hv
      rw [ProbComp.eval_bind, ← hv]
      simp only [pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun vRes => ?_)
      split_ifs <;> simp only [pmf_norm, Prod.map, id_eq, repWordVOLETraceState])
    (fun _ _ _ => by simp only [romUnextractedConservationHandlerWord, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def])
    (fun _ _ _ => by
      simp only [romUnextractedConservationHandlerWord, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def]
      rfl)
    (fun _ _ _ => by
      dsimp only [romUnextractedConsTypedStep]
      simp only [romConsWordToTypedHandler, Protocols.VOLE.verifyGatedHandlerProg, StateT.run,
        runWith_norm, pmf_norm, Function.comp_def, PMF.map])
    (fun _ _ _ => by
      dsimp only [romUnextractedConsTypedStep]
      simp only [romConsWordToTypedHandler, Protocols.VOLE.verifyGatedHandlerProg, StateT.run,
        runWith_norm, pmf_norm, Function.comp_def, PMF.map])
    (A n (encWordPair (keys.1, ck))) []
  have hmap := congrArg
    (PMF.map fun x : List Bool × _ × _ =>
      ({ publicKey := keys.1, targetCtx := x.1, acceptedQueries := x.2.2 } :
        ROMConservationExecution (List Bool) (List Bool) (List Bool) (List Bool))) hBisim
  unfold romUnextractedConsTypedStep at hmap
  rw [PMF.map_comp] at hmap
  simpa only [ProbComp.eval_pure, PMF.map, Function.comp_def, Prod.map, id_eq] using hmap

private noncomputable def romConsToExtractedLhsStep {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (ck pk : List Bool)
    (oracle : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      State → PMF (Option (List Bool) × State)) :
    ROMWordOp × List Bool → StateT (WordVOLETraceState d × State) PMF (List Bool) :=
  fun q ⟨roSt, st⟩ =>
    PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
      (ProbOracleComp.runWith
        (fun r ext => ProbOracleComp.runWith oracle
          (⇑(encSilentOption encBits) <$>
            ProbOracleComp.query (Conservation.wordRequestDecoder.decode r.2)) ext)
        (romVOLEHandlerWord d sdLen comLen rowLen chalLen normConsStmt
          (consSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
            sigBound) (n, encWordPair (pk, ck)) q roSt) st)

private noncomputable def romConsToExtractedRhsStep {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (n : ℕ) (ck pk : List Bool)
    (oracle : Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      State → PMF (Option (List Bool) × State)) :
    ROMWordOp × List Bool →
      StateT (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (ROMConservationStmt (List Bool) (List Bool) (List Bool) (List Bool))
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) × State) PMF (List Bool) :=
  fun q ⟨roSt, st⟩ =>
    ProbOracleComp.runWith
      (fun qTyped s =>
        PMF.map (fun x => (x.1.1, (x.1.2, x.2)))
          (ProbOracleComp.runWith oracle
            ((consToExtractedInner (wordExpandBit sdLen rowLen expand n)
              (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
              pk qTyped).run s.1) s.2))
      (romConsWordToTypedHandler d sdLen comLen rowLen chalLen n q) (roSt, st)

private theorem romConsToExtractedLhsStep_inv {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ) (expand decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ) (n : ℕ) (ck pk : List Bool)
    (oracle :
      Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        State → PMF (Option (List Bool) × State))
    (arg : List Bool) (roSt : WordVOLETraceState d) (st : State)
    (hs : WordTraceLenInv d sdLen comLen rowLen chalLen normConsStmt n roSt)
    (a : List Bool) (roSt' : WordVOLETraceState d) (st' : State)
    (ha : (a, roSt', st') ∈ (romConsToExtractedLhsStep d sdLen comLen rowLen chalLen expand decWit
      chalToIdx checkRel sigBound n ck pk oracle (.sign, arg) (roSt, st)).support) :
    WordTraceLenInv d sdLen comLen rowLen chalLen normConsStmt n roSt' := by
  dsimp only [romConsToExtractedLhsStep] at ha
  have hdecPair : (Decoder.bits.pair Decoder.bits).decode (encWordPair (pk, ck)) = (pk, ck) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (pk, ck)
  supp_cases ha [romVOLEHandlerWord, consSignBranchWord, consVerifyStep, hdecPair,
    runWith_norm] with ⟨⟨⟨_, ro1⟩, _⟩, ⟨vRes, hvMem, hfin⟩, -, hro1, -⟩
  dsimp only at hro1
  subst hro1
  have hV := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
    normConsStmt normConsStmt_idem checkRel n ck
    (wordConsStmt pk (wordROMConservationRequestDecoder.decode arg).query)
    (wordROMConservationRequestDecoder.decode arg).proof roSt hs hvMem).1
  split_ifs at hfin <;> supp_cases hfin [runWith_norm] <;> exact hV

private theorem eval_runWith_romConsToExtracted_eq {State : Type}
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (A : WordROMConservationAdversary) (n : ℕ) (ck pk : List Bool)
    (hpkLen : pk.length ≤ pkBound n)
    (oracle :
      Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
        State → PMF (Option (List Bool) × State))
    (horacle :
      ∀ req st sig st',
        (some sig, st') ∈ (oracle req st).support →
        sig.length ≤ sigBound n
          (Conservation.wordTag (wordExtractedReqTargetCom req)
            (wordExtractedReqTargetRefund req)).length)
    (extSt : State) :
    ProbOracleComp.runWith oracle
      ((extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound A).toTyped n ck pk) extSt =
    ProbOracleComp.runWith oracle
      (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
        (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      extSt := by
  dsimp only [Conservation.WordExtractedAdversary.toTyped, extractedAdversaryWordOfROM,
    extractedAdversaryOfROM]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret]
  simp only [romConsAdversaryToTypedBounded, hpkLen, ↓reduceIte, romConsAdversaryToTyped,
    WordROMConservationAdversary.atKey]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate]
  have hdecPair : (Decoder.bits.pair Decoder.bits).decode (encWordPair (pk, ck)) = (pk, ck) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (pk, ck)
  have hBisim := runWith_romVOLEWord_bisim wordROMConservationStmtDecoder
    d sdLen comLen rowLen chalLen n
    (romConsToExtractedLhsStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      sigBound n ck pk oracle)
    (romConsToExtractedRhsStep d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      n ck pk oracle)
    (fun arg roSt st hs a roSt' st' ha =>
      romConsToExtractedLhsStep_inv d sdLen comLen rowLen chalLen expand decWit chalToIdx
        checkRel sigBound n ck pk oracle arg roSt st hs a roSt' st' ha)
    (fun arg roSt st hs => by
      dsimp only [romConsToExtractedLhsStep, romConsToExtractedRhsStep]
      simp only [romVOLEHandlerWord, consSignBranchWord, consVerifyStep, romConsWordToTypedHandler,
        consToExtractedInner, StateT.run, wordROMConservationRequestToTyped, repWordVOLETraceState,
        Prod.map, id_eq, hdecPair, runWith_norm, pmf_norm]
      have hv := eval_voleithVerifyWord_consStmt_eq d sdLen comLen rowLen chalLen expand
        chalToIdx checkRel n ck pk arg roSt hs
      dsimp only [repWordVOLETraceState, StateT.run] at hv
      rw [← hv]
      simp only [pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun vRes => ?_)
      by_cases hok : vRes.1 = true
      · simp only [hok, ↓reduceIte, runWith_norm, pmf_norm, Function.comp_def,
          Conservation.wordRequestDecoder.decode_enc]
        have hwit := congrArg wordROMConservationWitnessDecoder.decode
          (extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand decWit n roSt.1
            (wordROMConservationRequestDecoder.decode arg).proof)
        rw [← wordConsReqToExtracted_eq ⟨_, _⟩ _, hwit]
        refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
        rw [list_take_succ_encOption fun sig hsig => ?_]
        rw [show p = (some sig, p.2) from Prod.ext hsig rfl] at hp
        simpa only [wordExtractedReqTargetCom_wordConsReqToExtracted,
          wordExtractedReqTargetRefund_wordConsReqToExtracted] using horacle _ st sig p.2 hp
      · simp only [eq_false hok, ite_false, runWith_norm, pmf_norm])
    (fun _ _ _ => runWith_romVOLEHandlerWord_leaf _ _ _ _ _)
    (fun _ _ _ => runWith_romVOLEHandlerWord_fs _ _ _ _ _)
    (fun _ _ _ => by
      dsimp only [romConsToExtractedRhsStep]
      simp only [romConsWordToTypedHandler, consToExtractedInner, StateT.run, runWith_norm,
        pmf_norm, Function.comp_def, PMF.map])
    (fun _ _ _ => by
      dsimp only [romConsToExtractedRhsStep]
      simp only [romConsWordToTypedHandler, consToExtractedInner, StateT.run, runWith_norm,
        pmf_norm, Function.comp_def, PMF.map])
    (A n (encWordPair (pk, ck))) extSt
  unfold romConsToExtractedLhsStep romConsToExtractedRhsStep at hBisim
  rw [← hBisim]
  simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  rfl

private theorem eval_extractedConservationExperiment_romConsToExtracted_eq
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand decWit : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (S : WordSignatureScheme)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support →
        sig.length ≤ sigBound n msg.length)
    (H : List Bool → List Bool → List Bool)
    (A : WordROMConservationAdversary) (n : ℕ) (ck : List Bool)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    ProbComp.eval (Conservation.extractedConservationExperiment
        (Conservation.wordNoteCom H n ck) Prod.mk (Conservation.pairScheme S Conservation.wordTag n)
        ((extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel sigBound A).toTyped n ck)) =
      ProbComp.eval (Conservation.extractedConservationExperiment
        (Conservation.wordNoteCom H n ck) Prod.mk (Conservation.pairScheme S Conservation.wordTag n)
        (extractedAdversaryOfROM (wordExpandBit sdLen rowLen expand n)
          (wordConsDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
          (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck))) := by
  unfold Conservation.extractedConservationExperiment Conservation.runExtractedConservation
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
  refine congrArg (PMF.map Conservation.extractedConservationAccept) ?_
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hkeys
  congr 1
  exact eval_runWith_romConsToExtracted_eq d sdLen comLen rowLen chalLen pkBound
    expand decWit chalToIdx checkRel sigBound A n ck keys.1 hpkLen
    (fun req st => ProbComp.eval ((ProbOracleComp.logOracle
      (Conservation.extractedIssuerOracle (Conservation.wordNoteCom H n ck) Prod.mk
        (Conservation.pairScheme S Conservation.wordTag n) keys) req).run st))
    (fun req st sig st' hsupp => by
      rw [ProbOracleComp.logOracle_run] at hsupp
      dsimp only [Conservation.extractedIssuerOracle] at hsupp
      split_ifs at hsupp with hacc
      · simp only [ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hsupp
        rcases hsupp with ⟨r, hr, hEq1, _⟩
        subst hEq1
        simp only [Option.some.injEq, exists_eq_right] at hr
        cases req with
        | issue ir =>
          simpa [Conservation.Request.signedMessage, Conservation.pairScheme,
            wordExtractedReqTargetCom, wordExtractedReqTargetRefund] using
            hsigBound n keys.1 keys.2 hkeys _ sig hr
        | spend sr =>
          simpa [Conservation.Request.signedMessage, Conservation.pairScheme,
            wordExtractedReqTargetCom, wordExtractedReqTargetRefund] using
            hsigBound n keys.1 keys.2 hkeys _ sig hr
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
        cases hsupp.1)
    []

/-- Conditional single-repetition transfer bound (not the cited end-to-end VOLE-ACT security
theorem): if `S` is EUF-CMA, `H` is collision resistant and poly-time, the VOLE parameters are
poly-time with negligible `2 ^ (-comLen n)`, the single-repetition check has
`VOLEITHSoundnessError` `ε_rel`, and the `IsOraclePPT` word-level ROM adversary `A` makes at most
`m n` signing queries, `Q_leaf n` leaf queries, and `Q_FS n` Fiat–Shamir queries (each
polynomially bounded), then `romUnextractedConservationWordGame` advantage is bounded by
`neg n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n` for a negligible function `neg`. The bound is
informative when `((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n < 1`; as `accept_le_of_soundnessError`
shows, at constant depth `d`, any statement with a non-witness in the image of `decWit` is
accepted with probability at most `2 ^ d * ε_rel n` for every prover. Multi-repetition soundness
remains open under #7068. -/
theorem romUnextractedConservationWordGame_succProbability_le_negligible_add_of_soundnessError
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
        (romConservationRel (Conservation.wordNoteCom H n ck) Prod.mk
          (Conservation.pairScheme S Conservation.wordTag n))
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (ε_rel n))
    (A : WordROMConservationAdversary) (hA : IsOraclePPT encBits A)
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
        (romUnextractedConservationWordGame d sdLen comLen rowLen chalLen expand chalToIdx
          checkRel S A n).eval ≤ neg n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨sigBound, hsigBound, hsigBoundLen⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨pkBound, hpkBound⟩ := exists_keyGen_pk_length_bound S
  let Aext :=
    extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
      sigBound A
  have hAext : IsOraclePPT encBits Aext :=
    isOraclePPT_extractedAdversaryWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
      hchalLen expand decWit hexpand hdecWit chalToIdx hchalToIdx checkRel hcheckRel sigBound
      hsigBound A hA
  have hcb := isCostBounded_romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound
    hm hleaf hfs
  have hExtNeg :
      Negligible (fun n => Game.succProbability
        (ProbComp.eval (Conservation.extractedConservationWordGame S H Aext n))) :=
    Conservation.negligible_extractedConservationWordGame S hS H hH hHCR Aext hAext
  refine ⟨fun n =>
      Game.succProbability (Conservation.extractedConservationWordGame S H Aext n).eval +
        voleithComSlack d comLen Q_leaf Q_FS m n,
    hExtNeg.add_fun (negligible_voleithComSlack d hcomNeg hmPoly hQleafPoly hQFSPoly), fun n => ?_⟩
  refine succProbability_le_add_of_ennreal (PMF.apply_ne_top _ _) ?_
  dsimp only [voleithComSlack]
  rw [← voleithKSBound_eq_slack_add d (comLen n) (Q_leaf n) (Q_FS n) (m n) (ε_rel n)]
  dsimp only [romUnextractedConservationWordGame, Conservation.extractedConservationWordGame]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_apply_le_add_const_on_support _ true fun ck _ => ?_
  have hMain := unextractedConservationExperiment_succProbability_le_extracted
    (wordExpandBit sdLen rowLen expand n) (wordConsDecWitBit rowLen decWit n)
    (wordChalToIdxBit d chalLen chalToIdx n) (Conservation.wordNoteCom H n ck) Prod.mk
    (Conservation.pairScheme S Conservation.wordTag n)
    (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
    (hSound n ck)
    (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
    (m := m n) (Q_leaf := Q_leaf n) (Q_FS := Q_FS n)
    (fun pk => (hcb n ck pk).1) (fun pk => (hcb n ck pk).2.1) (fun pk => (hcb n ck pk).2.2)
  have hLhsEq :
      ((ProbComp.eval (runROMUnextractedConservationWord d sdLen comLen rowLen chalLen
        expand chalToIdx checkRel S A n ck)).map romConservationAccept) true =
      (romUnextractedConservationExperiment (wordExpandBit sdLen rowLen expand n)
        (wordChalToIdxBit d chalLen chalToIdx n) Prod.mk
        (wordVOLECheckRelBit d rowLen chalLen encWordROMConservationStmt checkRel n ck)
        (Conservation.pairScheme S Conservation.wordTag n)
        (romConsAdversaryToTypedBounded d sdLen comLen rowLen chalLen
          pkBound A n ck)).eval true := by
    dsimp only [romUnextractedConservationExperiment]
    rw [eval_runROMUnextractedConservation_eq d sdLen comLen rowLen chalLen pkBound
      expand chalToIdx checkRel S A n ck (hpkBound n),
      ProbComp.eval_map]
  have hExtEq := eval_extractedConservationExperiment_romConsToExtracted_eq d sdLen
    comLen rowLen chalLen pkBound expand decWit chalToIdx checkRel sigBound S
    (fun n pk sk h => hsigBoundLen n (pk, sk) h) H A n ck (hpkBound n)
  have hBoundEnn := ENNReal.coe_le_coe.mpr hMain
  simp only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hBoundEnn
  rwa [← hLhsEq, ← hExtEq] at hBoundEnn

end

end Cslib.Crypto.AnonymousToken
