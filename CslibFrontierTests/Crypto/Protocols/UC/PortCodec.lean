/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Scheme
import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
import CslibFrontier.Crypto.Computational.Kilian.MicaliRaw
import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
import CslibFrontier.Crypto.Computational.TCRSignature.ManyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token
import CslibFrontier.Crypto.Protocols.AnonymousToken.RandomTargetPolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.PPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption

/-!
# Tests for `PortCodec` generators and bit-for-bit encoded-word preservation

Exercises `dec_structure`, `dec_inductive`, `port_equiv`, and `WordPort.{ofDecoder, ofEquiv}`, and
checks non-tautological universal bit-for-bit encoded-word equalities against the pre-migration
literal match tables and right-nested `encProd` / `encSum` layouts across UC and migrated public
cryptographic encodings (ordinary `import`, no `import all`).
-/

public section

namespace CslibFrontierTests.Crypto.Protocols.UC.PortCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-- Sample record exercising `dec_structure`. -/
structure SampleRec where
  /-- Boolean flag. -/
  flag : Bool
  /-- Optional bit payload. -/
  payload : Option (List Bool)
  /-- Unary count. -/
  count : ℕ
  deriving DecidableEq

/-- Encoding of `SampleRec` exercising `dec_structure`. -/
dec_structure encSampleRec decSampleRec : SampleRec where
  flag : Decoder.bool, payload : (Decoder.option Decoder.bits), count : Decoder.unary

private inductive SampleTag | off | on deriving DecidableEq

private port_equiv sampleTagEquiv : SampleTag ≃ Bool where
  | .off <=> false
  | .on <=> true

example (r : SampleRec) (t : SampleTag) :
    (WordCodec.ofDecoder decSampleRec).enc r =
      encProd encBool (encProd (encSilentOption encBits) encUnary) (r.flag, r.payload, r.count) ∧
    (WordPort.ofEquiv sampleTagEquiv .bool sampleTagEquiv .bool).query t =
      encBool (match t with | .off => false | .on => true) :=
  ⟨rfl, by cases t <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: CoinTossing -/

example (i : Fin 2) (x : CoinTossInput) (r : Option CoinTossOutput)
    (bq : CoinTossBackdoor) (br : Option CoinTossStatus) :
    coinTossPartyPort.query (i, x) =
      encProd (encFinEnum (Fin 2)) encBool (i, match x with | .toss => false | .query => true) ∧
    coinTossPartyPort.reply r =
      encSilentOption (encSilentOption encBool) (r.map fun | .abort => none | .coin b => some b) ∧
    coinTossBackPort.query bq = encSilentOption (encSum encBool encBool) (match bq with
      | .query => none | .deliver0 => some (.inl false) | .deliver1 => some (.inl true)
      | .abort0 => some (.inr false) | .abort1 => some (.inr true)) ∧
    coinTossBackPort.reply br = encSilentOption
      (encProd encBool (encProd encBool (encSilentOption encBool)))
      (br.map fun st => (st.started0, st.started1, st.coin)) :=
  ⟨by cases x <;> rfl, by rcases r with _ | (_ | _) <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl⟩

example (nq : CoinTossNetQ) (nr : CoinTossNetR) (i : Fin 2) (ci : CommitmentInput)
    (cb : CommitmentBackdoor) (co : Option CommitmentOutput) :
    coinTossRealNetPort.query (.inr (.inl nq)) =
      true :: false :: encSilentOption (encSum encBool encBool) (match nq with
        | .readBit => none | .deliverBit b => some (.inl b)
        | .abort0 => some (.inr false) | .abort1 => some (.inr true)) ∧
    coinTossRealNetPort.reply (.inr (.inl nr)) =
      true :: false :: encSilentOption (encSilentOption encBool) (match nr with
        | .ack => none | .bitMsg o => some o) ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (i, ci)))) =
      true :: true :: false :: encProd (encFinEnum (Fin 2)) (encSum encBool encBool)
        (i, match ci with | .commit b => .inl b | .openCom => .inr false | .query => .inr true) ∧
    coinTossRealNetPort.query (.inr (.inr (.inr cb))) =
      true :: true :: true :: encSilentOption encBool (match cb with
        | .query => none | .deliverCommit => some false | .deliverOpen => some true) ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr co))) =
      true :: true :: true :: encSilentOption (encSilentOption encBool)
        (co.map fun | .receipt => none | .opened b => some b) :=
  ⟨by cases nq <;> rfl, by cases nr <;> rfl, by cases ci <;> rfl,
   by cases cb <;> rfl, by rcases co with _ | (_ | _) <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: OTPSecureChannel -/

example (q₁ : SmtInput) (q₂ : AuthInput) (q₃ : AuthBackdoor) (q₄ : SmtBackdoor) (r₄ : SmtStatus)
    (q₅ : KeBackdoor) :
    smtIn.query q₁ = encSilentOption encBits (match q₁ with | .recv => none | .send m => some m) ∧
    authIn.query q₂ = encSilentOption encBits (match q₂ with | .recv => none | .send w => some w) ∧
    authBack.query q₃ = encBool (match q₃ with | .leak => false | .release => true) ∧
    smtBack.query q₄ = encSilentOption encBool (match q₄ with
      | .status => none | .arm => some false | .deliver => some true) ∧
    smtBack.reply r₄ = encProd encBool (encProd encBool encBool)
      (r₄.submitted, r₄.live, r₄.receiverActive) ∧
    keBack.query q₅ = encSilentOption (encSum encBool encBits) (match q₅ with
      | .status => none
      | .deliver i => some (.inl (decide (i = 1)))
      | .setKey k => some (.inr k)) :=
  ⟨by cases q₁ <;> rfl, by cases q₂ <;> rfl, by cases q₃ <;> rfl,
   by cases q₄ <;> rfl, rfl, by cases q₅ <;> rfl⟩

/-! ### `dec_inductive` smoke test and non-tautological preservation: UCSignature -/

/-- Sample inductive type exercising `dec_inductive`. -/
inductive SampleMsg
  | ping | send (tag : Bool) (data : List Bool) | ack
  deriving DecidableEq

/-- Encoded sample message exercising `dec_inductive`. -/
dec_inductive encSampleMsg decSampleMsg sampleMsgEquiv : SampleMsg where
  | ping | send : Decoder.bool, Decoder.bits | ack

example (m : SampleMsg) :
    encSampleMsg (sampleMsgEquiv.symm (sampleMsgEquiv m)) = encSampleMsg m ∧
    encSampleMsg .ping = [false] ∧
    encSampleMsg (.send true [false]) = [true, false, true, true, false, false] ∧
    encSampleMsg .ack = [true, true] :=
  ⟨by simp, rfl, rfl, rfl⟩

example (q : SigInput) (r : SigOutput) (t : SigNetQ) (bq : SigBackQ) (br : SigBackR)
    (slots : SigSlots) :
    sigIOPort.query q = encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
      (encSum (encProd encBits (encProd encBits encBits)) encUnit)))) (match q with
        | .keyGen => .inl () | .pollKey => .inr (.inl ())
        | .sign msg => .inr (.inr (.inl msg)) | .pollSign => .inr (.inr (.inr (.inl ())))
        | .verify pk msg sig => .inr (.inr (.inr (.inr (.inl (pk, msg, sig)))))
        | .pollVerify => .inr (.inr (.inr (.inr (.inr ()))))) ∧
    sigIOPort.reply r = encSum encBits (encSum encBits encBool) (match r with
      | .key pk => .inl pk | .signature sig => .inr (.inl sig)
      | .verified ok => .inr (.inr ok)) ∧
    sigTickPort.query t = encSum encUnit (encSum encUnit encUnit) (match t with
      | .tickKeyGen => .inl () | .tickSign => .inr (.inl ())
      | .tickVerify => .inr (.inr ())) ∧
    sigBackPort.query bq = encSum encUnit (encSum encBits (encSum encUnit (encSum encBits
      (encSum encUnit encBool)))) (match bq with
        | .pollKeyGen => .inl () | .deliverKeyGen pk => .inr (.inl pk)
        | .pollSign => .inr (.inr (.inl ())) | .deliverSign sig => .inr (.inr (.inr (.inl sig)))
        | .pollVerify => .inr (.inr (.inr (.inr (.inl ()))))
        | .deliverVerify ok => .inr (.inr (.inr (.inr (.inr ok))))) ∧
    sigBackPort.reply br = encSum encBool (encSum (encSilentOption encBits)
      (encSum (encSilentOption (encProd encBits (encProd encBits encBits))) encUnit)) (match br with
        | .keyGenPending pending => .inl pending | .signPending msg => .inr (.inl msg)
        | .verifyPending req => .inr (.inr (.inl req)) | .ack => .inr (.inr (.inr ()))) ∧
    encSigSlots slots = encProd encBool
      (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
      (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
        (encSilentOption encBool))))
      (slots.keyGenPending, slots.pendingSign, slots.sigOut, slots.pendingVerify,
        slots.verifyOut) :=
  ⟨by cases q <;> rfl, by cases r <;> rfl, by cases t <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl, rfl⟩

/-! ### Non-tautological encoded-word preservation: AuthenticatedEncryption and PKE -/

example (q : AEInput) (nq : AENetQ) (p : AEBackPending) (bq : AEBackQ) (br : AEBackR) :
    aeInputPort.query q = encSum encBits encUnit (match q with
      | .send m => .inl m | .poll => .inr ()) ∧
    aeNetPort.query nq = encSum encUnit (encSum encBits encUnit) (match nq with
      | .deliverSend => .inl () | .deliverRecv c => .inr (.inl c)
      | .getKey => .inr (.inr ())) ∧
    encAEBackPending p = encSum encUnary encBits (match p with
      | .leakage len => .inl len | .plaintext m => .inr m) ∧
    aeBackPort.query bq = encSum encUnit
      (encSum encBits (encProd encBits (encSilentOption encBits)))
      (match bq with
        | .readPendingSend => .inl () | .deliverSend c => .inr (.inl c)
        | .deliverRecv c m? => .inr (.inr (c, m?))) ∧
    aeBackPort.reply br = encSum (encSilentOption encAEBackPending) encUnit (match br with
      | .pendingSend p? => .inl p? | .ack => .inr ()) :=
  ⟨by cases q <;> rfl, by cases nq <;> rfl, by cases p <;> rfl,
   by cases bq <;> rfl, by cases br <;> rfl⟩

example (q : PKEInput) (r : PKEOutput) (nq : PKENetQ) (p0 : PKEBackPending0)
    (bq : PKEBackQ) (br : PKEBackR) :
    pkeInputPort.query q = encSum encUnit (encSum (encProd encBits encBits)
      (encSum encBits encUnit)) (match q with
        | .keyGen => .inl () | .encrypt pk m => .inr (.inl (pk, m))
        | .decrypt c => .inr (.inr (.inl c)) | .poll => .inr (.inr (.inr ()))) ∧
    pkeInputPort.reply r = encSum encBits (encSum encBits (encSilentOption encBits)) (match r with
      | .publicKey pk => .inl pk | .ciphertext c => .inr (.inl c)
      | .plaintext m? => .inr (.inr m?)) ∧
    pkeNetPort.query nq = encBool (match nq with | .deliver0 => false | .deliver1 => true) ∧
    encPKEBackPending0 p0 = encSum encUnit (encSum encBits encUnit) (match p0 with
      | .keyGen => .inl () | .decrypt c => .inr (.inl c)
      | .decryptRecorded => .inr (.inr ())) ∧
    pkeBackPort.query bq = encSum encUnit (encSum encUnit (encSum encBits
      (encSum encBits (encSilentOption encBits)))) (match bq with
        | .readPending0 => .inl () | .readPending1 => .inr (.inl ())
        | .deliverKeyGen pk => .inr (.inr (.inl pk))
        | .deliverEncrypt c => .inr (.inr (.inr (.inl c)))
        | .deliverDecrypt m? => .inr (.inr (.inr (.inr m?)))) ∧
    pkeBackPort.reply br = encSum (encSilentOption encPKEBackPending0)
      (encSum (encSilentOption (encProd encBits encBits)) encUnit) (match br with
        | .pending0 p? => .inl p? | .pending1 p? => .inr (.inl p?)
        | .ack => .inr (.inr ())) :=
  ⟨by cases q <;> rfl, by cases r <;> rfl, by cases nq <;> rfl,
   by cases p0 <;> rfl, by cases bq <;> rfl, by cases br <;> rfl⟩

/-! ### Non-tautological encoded-word preservation: JointStateSignature and ROCommitment -/

example (m : ℕ) [NeZero m] (x : SubSessionInput (Fin m) SigInput) (t : JucNetQ m)
    (b : SubSessionBackdoor (Fin m) SigBackQ) :
    (jucIOPort m).query x = encProd (encFinEnum (Fin m)) sigIOPort.query (x.ssid, x.input) ∧
    (jucTickPort m).query t = encSum (encProd (encFinEnum (Fin m)) encUnit)
      (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) encUnit)) (match t with
        | .key j => .inl (j, ()) | .submit i j => .inr (i, j, ())) ∧
    (jucBackPort m).query b = encProd (encFinEnum (Fin m)) sigBackPort.query (b.ssid, b.query) :=
  ⟨rfl, by cases t <;> rfl, rfl⟩

example (rq : ROCommitQuery) (v : ℕ) (nq : ROCommitNetQ) (nr : ROCommitNetR) :
    roQueryPort.query rq = encProd encBool encNat rq ∧
    roQueryPort.reply v = encNat v ∧
    roCommitRawNetPort.query nq = encSum encBool (encSum encNat encROCommitQuery) (match nq with
      | .readCommit => .inl false | .readOpen => .inl true
      | .deliverCommit c => .inr (.inl c) | .deliverOpen o => .inr (.inr o)) ∧
    roCommitRawNetPort.reply nr =
      encSilentOption (encSum (encSilentOption encNat) (encSilentOption encROCommitQuery))
        (match nr with
        | .ack => none | .commitMsg c => some (.inl c) | .openMsg o => some (.inr o)) :=
  ⟨rfl, rfl, by cases nq <;> rfl, by cases nr <;> rfl⟩

/-! ### Bit-for-bit wire-layout preservation: `AnonymousToken.UnlinkabilityPolyTime.Encoding` -/

section Unlinkability

open Cslib.Crypto.AnonymousToken.Unlinkability

example (cm : CommitMsg (List Bool) (List Bool))
    (is : IssueStmt (List Bool) (List Bool))
    (ss : SpendStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (iw : IssueWit (List Bool) (List Bool))
    (sw : SpendWit (List Bool) (List Bool) (List Bool))
    (pq : ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    encCommitMsg cm = encProd encBits (encProd encBits encNat) (cm.nf, cm.ctx, cm.bal) ∧
    encIssueStmt is = encProd encBits (encProd encBits encNat) (is.ctx, is.c, is.t) ∧
    encSpendStmt ss =
      encProd encBits (encProd encBits (encProd encBits (encProd encNat encBits)))
        (ss.pk, ss.ctx, ss.nf, ss.d, ss.cPrime) ∧
    encIssueWit iw = encProd encBits encBits (iw.nf, iw.r) ∧
    encSpendWit sw =
      encProd encNat (encProd encBits (encProd encNat (encProd encBits
        (encProd encBits (encProd encNat encBits)))))
        (sw.t, sw.r, sw.x, sw.s, sw.nfPrime, sw.tPrime, sw.rPrime) ∧
    encProofQuery pq = encProd encProofStatement encProofWitness (pq.stmt, pq.wit) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (io : InitOutput (List Bool) (List Bool) (List Bool))
    (ir : IssueResp (List Bool) (List Bool))
    (pc : PreSpendChoice (List Bool))
    (sr : SpendResp (List Bool) (List Bool))
    (cc : ChallengeChoice (List Bool))
    (sn : SimNote (List Bool)) :
    encInitOutput io =
      encProd encBits (encProd encBits (encProd encNat (encProd encNat encBits)))
        (io.pk, io.ctx, io.t0, io.t1, io.st) ∧
    encIssueResp ir = encProd encBits (encProd encBits encBits) (ir.s0, ir.s1, ir.st) ∧
    encPreSpendChoice pc = encProd encBool (encProd encNat encBits) (pc.client, pc.debit, pc.st) ∧
    encSpendResp sr = encProd encNat (encProd encBits encBits) (sr.refund, sr.sig, sr.st) ∧
    encChallengeChoice cc = encProd encNat encBits (cc.debit, cc.st) ∧
    encSimNote sn = encProd encBits (encProd encNat encNat) (sn.nf, sn.bal, sn.ref) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (c0 : WordContIssue0) (c1 : WordContIssue1) (cp : WordContPre) (cc : WordContChal)
    (cont : WordSimContinuation) (hs : WordUnlinkHidingState) (pr : WordPauseResult) :
    encWordContIssue0 c0 =
      encProd encBool (encProd encBits (encProd encBits (encProd encNat
        (encProd encNat (encProd encBits encBits)))))
        (c0.b, c0.pk, c0.ctx, c0.t0, c0.t1, c0.st, c0.nf0) ∧
    encWordContIssue1 c1 =
      encProd encBool (encProd encBits (encProd encBits (encProd encNat (encProd encNat
        (encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits))))))))
        (c1.b, c1.pk, c1.ctx, c1.t0, c1.t1, c1.st, c1.nf0, c1.c0, c1.pi0, c1.nf1) ∧
    encWordContPre cp =
      encProd encBool (encProd encBits (encProd encBits (encProd encSimNote (encProd encSimNote
        (encProd encBool (encProd encNat (encProd encBits (encProd encBits
          (encProd encNat encUnary)))))))))
        (cp.b, cp.pk, cp.ctx, cp.note0, cp.note1, cp.cClient, cp.d, cp.st, cp.nfPrime,
          cp.tPrime, cp.i) ∧
    encWordContChal cc =
      encProd encBits (encProd encBits (encProd encSimNote (encProd encNat (encProd encNat
        (encProd encBits (encProd encNat (encProd encBits (encProd encNat encUnary))))))))
        (cc.pk, cc.ctx, cc.noteAct, cc.balOther, cc.refOther, cc.st, cc.d, cc.nfPrime,
          cc.tPrime, cc.j) ∧
    encWordSimContinuation cont =
      encSum encWordContIssue0 (encSum encWordContIssue1
        (encSum encWordContPre (encSum encWordContChal encBool)))
        (match cont with
        | .issue0 v => .inl v
        | .issue1 v => .inr (.inl v)
        | .pre v => .inr (.inr (.inl v))
        | .chal v => .inr (.inr (.inr (.inl v)))
        | .done r => .inr (.inr (.inr (.inr r)))) ∧
    encWordUnlinkHidingState hs =
      encProd encBits (encProd encBits (encProd encBool (encProd encUnary encWordSimContinuation)))
        (hs.ck, hs.dummyNf, hs.b, hs.hop, hs.cont) ∧
    encWordPauseResult pr =
      encProd encCommitMsg (encProd encCommitMsg encWordSimContinuation)
        (pr.msgReal, pr.msgDummy, pr.cont) :=
  ⟨rfl, rfl, rfl, rfl, by cases cont <;> rfl, rfl, rfl⟩

end Unlinkability

/-! ### Bit-for-bit wire-layout preservation: remaining migrated public Crypto structures -/

example (c : Cslib.Crypto.AnonymousToken.ACTMQ.WordClawClaim)
    (ti : Cslib.Crypto.AnonymousToken.WordTargetsInput)
    (req : Cslib.Crypto.AnonymousToken.WordROMTokenRequest)
    (ws : Cslib.Crypto.CamenischLysyanskayaSig.WordSig)
    (pbs : Cslib.Crypto.PrimeOrderGroupFamily.PbsSignatureWord)
    (mp : Cslib.Crypto.MicaliProof)
    (dq : Cslib.Crypto.DDHOracleQuery) :
    Cslib.Crypto.AnonymousToken.ACTMQ.encWordClawClaim c =
      encProd encBits (encProd encBits encBits) (c.message, c.opening, c.preimage) ∧
    Cslib.Crypto.AnonymousToken.encWordTargetsInput ti =
      encProd encBits (encList encBits) (ti.pk, ti.targets) ∧
    Cslib.Crypto.AnonymousToken.encWordROMTokenRequest req =
      encProd encBits (encProd encBits Cslib.Crypto.AnonymousToken.encWordVOLEITHProof)
        (req.message, req.target, req.proof) ∧
    Cslib.Crypto.CamenischLysyanskayaSig.encWordSig ws =
      encProd encBits (encProd encBits encBits) (ws.a, ws.b, ws.c) ∧
    Cslib.Crypto.PrimeOrderGroupFamily.encPbsSignatureWord pbs =
      encProd encBits (encProd encBits (encProd encBits encBits))
        (pbs.rho, pbs.omega, pbs.sigma, pbs.delta) ∧
    Cslib.Crypto.encMicaliProof mp =
      encProd encBits Cslib.Crypto.encKilianResponse (mp.root, mp.response) ∧
    Cslib.Crypto.encDDHOracleQuery dq = encProd encBits encBits (dq.base, dq.target) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section MigratedPublic

open Cslib.Crypto.AnonymousToken Cslib.Crypto.Protocols.UC.UCPKEInternal Cslib.Crypto.TCRSignature

example (d n : ℕ) (fq : WordFSQuery) (vp : WordVOLEITHProof)
    (lq : Cslib.Crypto.Protocols.VOLE.LeafQuery d (List Bool) (List Bool))
    (sr : ACTSpendResult) (iv : ACTIssueView n) (sv : ACTSpendView) (cs : CorePKEState)
    (ts : TraceStep) (st : TcrSavedState) :
    encWordFSQuery fq = encProd encBits (encProd encBits (encProd (encList encBits)
      (encProd encBits encBits))) (fq.stmt, fq.iv, fq.coms, fq.dCorr, fq.preMsg) ∧
    encWordVOLEITHProof vp = encProd encBits (encProd (encList encBits) (encProd encBits
      (encProd encBits (encList encBits)))) (vp.iv, vp.coms, vp.dCorr, vp.preMsg, vp.openKeys) ∧
    encWordLeafQuery d lq = encProd encBits (encProd encBits (encFinEnum (Fin (2 ^ d))))
      (lq.seed, lq.iv, lq.index) ∧
    encACTSpendResult sr = encProd encNat encNat (sr.noteId, sr.refund) ∧
    encACTIssueView n iv = encProd encNat (encProd (encFinEnum (Fin (n + 1))) (encProd encBits
      (encProd encNat (encSilentOption encBool))))
      (iv.reqId, iv.client, iv.ctx, iv.amt, iv.decision) ∧
    encACTSpendView sv = encProd encNat (encProd encBits (encProd encNat
      (encSilentOption (encSilentOption encNat)))) (sv.sid, sv.ctx, sv.debit, sv.decision) ∧
    encCorePKEState cs = encProd encBool (encProd (encSilentOption encPKEPending0)
      (encProd (encSilentOption encPKEReady0) (encProd (encSilentOption (encProd encBits encBits))
        (encProd (encSilentOption pkeInputPort.reply) (encProd encUnary encFirstWriteTable)))))
      (cs.keyInstalled, cs.pending0, cs.ready0, cs.pending1, cs.ready1, cs.encCount, cs.table) ∧
    encTraceStep ts = encProd encBool (encProd encBits encBits) (ts.coin, ts.hashKey, ts.ots) ∧
    encTcrSavedState st = encProd encBool (encProd (encProd encBits encBits) (encProd encBool
      (encProd encUnary (encList encTraceStep))))
      (st.active, st.keys, st.coinAtSlot, st.remSteps, st.preTrace) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MigratedPublic

/-- `WordInterface.isOraclePPTOn_lowerWith_optionCases` and
`WordInterface.isOraclePPTOn_lowerWith_optionCases2` accept empty payload types (`Empty`) without
requiring a default inhabitant. -/
example :
    (IsOraclePPTOn encUnit encUnit fun _ : Unit =>
      ProbOracleComp.lowerWith WordInterface.empty 0
        ((none : Option Empty).elim (pure ()) fun e => e.elim)) ∧
    (IsOraclePPTOn encUnit encUnit fun _ : Unit =>
      ProbOracleComp.lowerWith WordInterface.empty 0
        ((none : Option Empty).elim (pure ()) fun e =>
          (none : Option Empty).elim (pure ()) fun _ => e.elim)) := by
  have hnone : ComputableInPolyTime (fun _ : Unit => (none : Option Empty)) encUnit
      (encSilentOption (encFinite Empty)) := .const none
  have hpure : IsOraclePPTOn (Operation := WordInterface.empty.Channel) encUnit encUnit
      fun _ : Unit => ProbOracleComp.lowerWith WordInterface.empty 0 (pure ()) :=
    WordInterface.empty.isOraclePPTOn_lowerWith_pure (.const ())
  refine ⟨WordInterface.empty.isOraclePPTOn_lowerWith_optionCases (encFinite Empty) hnone ?_ hpure,
    WordInterface.empty.isOraclePPTOn_lowerWith_optionCases2 (encFinite Empty) (encFinite Empty)
      hnone hnone ?_ hpure⟩
  · exact (WordInterface.empty.isOraclePPTOn_lowerWith_pure (lim := fun _ => 0)
      (ComputableInPolyTime.of_finite (encIn := encProd encUnit (encFinite Empty))
        fun p : Unit × Empty => p.2.elim)).congr fun p _ _ _ => p.2.elim
  · exact (WordInterface.empty.isOraclePPTOn_lowerWith_pure (lim := fun _ => 0)
      (ComputableInPolyTime.of_finite
        (encIn := encProd encUnit (encProd (encFinite Empty) (encFinite Empty)))
        fun p : Unit × Empty × Empty => p.2.1.elim)).congr fun p _ _ _ => p.2.1.elim

end CslibFrontierTests.Crypto.Protocols.UC.PortCodec

end
