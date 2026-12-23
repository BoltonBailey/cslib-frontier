/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridKEX
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Selfie
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for TLS 1.3 PQ/T Hybrid and Selfie Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord`) efficiency certificates for every explicit security
reduction defined in `Selfie.lean` and `HybridKEX.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.SelfieEncCtx`: fixed-parameter encoding and
  primitive-PPT context for `PSKHandshakeScheme` anti-reflection reductions.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.TLS13HybridEncCtx`: fixed-parameter encoding,
  `sampleExp`, and primitive-PPT context for `TLS13HybridScheme` Dual-PRF hybrid reductions.

## Main results

* Strict-PPT and strict oracle-PPT certificates for the Selfie reflection counterexample and all 4
  identity-bound anti-reflection reductions (`isPPTOn_selfieReflectionMitm_phase1`,
  `isPPTOn_selfieReflectionMitm_phase2`, `isPPTOn_selfieKeyEqDistinguisher`,
  `isPPTOn_selfieToCRHF`, `isOraclePPTOn_selfieToFkPRF`, `isPPTOn_selfieToMACChoose`,
  `isPPTOn_selfieToMACGuess`).
* Strict-PPT and strict oracle-PPT certificates for all 16 active 1-RTT PQ/T hybrid reductions
  (`isPPTOn_hybridFSCont`, `isPPTOn_hybridFSIdealCont`, `isPPTOn_hybridBindCont`,
  `isOraclePPTOn_hybridToSigForger`, `isPPTOn_hybridToCVCRHF`, `isPPTOn_hybridToBindCRHF`,
  `isPPTOn_hybridToPQKEM`, `isOraclePPTOn_hybridToDualPRFLeft`, `isPPTOn_hybridToDDH`,
  `isOraclePPTOn_hybridToDualPRFRight`, `isOraclePPTOn_hybridToHsExpandPRF`,
  `isPPTOn_hybridFSToMsExtractKDF`, `isOraclePPTOn_hybridFSToApExpandPRF`,
  `isPPTOn_hybridBindToFkKDF`, `isPPTOn_hybridBindToMACChoose`, `isPPTOn_hybridBindToMACGuess`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Structure Encodings -/

section Encodings

variable {Id PQPK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}

/-- Polynomial-time encoding of `PSKClientHello`. -/
enc_structure encPSKClientHello (encR : R ↪ List Bool) : PSKClientHello R where
  clientRandom : encR

/-- Polynomial-time encoding of `PSKServerHello`. -/
enc_structure encPSKServerHello (encR : R ↪ List Bool) : PSKServerHello R where
  serverRandom : encR

/-- Polynomial-time encoding of `PSKServerFlight`. -/
enc_structure encPSKServerFlight (encR : R ↪ List Bool) (encK : K ↪ List Bool) :
    PSKServerFlight R K where
  sh : (encPSKServerHello encR), finished : encK

/-- Polynomial-time encoding of `SelfiePhase1Out`. -/
enc_structure encSelfiePhase1Out (encId : Id ↪ List Bool) (encR : R ↪ List Bool)
    (encSt₁ : St₁ ↪ List Bool) : SelfiePhase1Out Id R St₁ where
  declaredClient : encId, ch' : (encPSKClientHello encR), state : encSt₁

/-- Polynomial-time encoding of `PSKHandshakeScheme.SelfieMACState`. -/
enc_structure encSelfieMACState (encD : D ↪ List Bool) (encK : K ↪ List Bool) :
    PSKHandshakeScheme.SelfieMACState D K where
  thC : encD, finished : encK

/-- Polynomial-time encoding of `KEM.Challenge`. -/
enc_structure encKEMChallengeStruct (encPK : PQPK ↪ List Bool) (encCT : PQCT ↪ List Bool)
    (encSS : PQSS ↪ List Bool) : KEM.Challenge PQPK PQCT PQSS where
  pk : encPK, ct : encCT, key : encSS

/-- Polynomial-time encoding of `HybridClientHello`. -/
enc_structure encHybridClientHello (encPQPK : PQPK ↪ List Bool) (encG : G ↪ List Bool)
    (encR : R ↪ List Bool) : HybridClientHello PQPK G R where
  clientRandom : encR, pqPK : encPQPK, tradShare : encG

/-- Polynomial-time encoding of `HybridServerHello`. -/
enc_structure encHybridServerHello (encPQCT : PQCT ↪ List Bool) (encG : G ↪ List Bool)
    (encR : R ↪ List Bool) : HybridServerHello PQCT G R where
  serverRandom : encR, pqCT : encPQCT, tradShare : encG

/-- Polynomial-time encoding of `HybridServerFlight`. -/
enc_structure encHybridServerFlight (encPQCT : PQCT ↪ List Bool) (encG : G ↪ List Bool)
    (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encK : K ↪ List Bool) : HybridServerFlight PQCT G R Aux Sig K where
  sh : (encHybridServerHello encPQCT encG encR), ee : encAux, cert : encAux,
  certVerify : encSig, finished : encK

/-- Polynomial-time encoding of `HybridCVTranscript`. -/
enc_structure encHybridCVTranscript (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool) :
    HybridCVTranscript PQPK PQCT G R Aux where
  ch : (encHybridClientHello encPQPK encG encR),
  sh : (encHybridServerHello encPQCT encG encR),
  ee : encAux, cert : encAux

/-- Polynomial-time encoding of `HybridFinTranscript`. -/
enc_structure encHybridFinTranscript (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool)
    (encSig : Sig ↪ List Bool) : HybridFinTranscript PQPK PQCT G R Aux Sig where
  cv : (encHybridCVTranscript encPQPK encPQCT encG encR encAux), certVerify : encSig

/-- Polynomial-time encoding of `HybridFullTranscript`. -/
enc_structure encHybridFullTranscript (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    HybridFullTranscript PQPK PQCT G R Aux Sig K where
  fin : (encHybridFinTranscript encPQPK encPQCT encG encR encAux encSig), finished : encK

/-- Polynomial-time encoding of `TLS13HybridScheme.HybridMatchedInput`. -/
enc_structure encHybridMatchedInput (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) (encSK : SK ↪ List Bool)
    (encSt₂ : St₂ ↪ List Bool) :
    TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ where
  state : encSt₂, sk : encSK,
  serverTranscript : (encHybridFullTranscript encPQPK encPQCT encG encR encAux encSig encK),
  clientTranscript : (encHybridFullTranscript encPQPK encPQCT encG encR encAux encSig encK),
  sigValid : encBool, finishedKey : encK, derivedHandshake : encK

/-- Polynomial-time encoding of `TLS13HybridScheme.HybridBindMACState`. -/
enc_structure encHybridBindMACState (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encSt₁ : St₁ ↪ List Bool) :
    TLS13HybridScheme.HybridBindMACState PQPK PQCT G R Sig St₁ where
  ch : (encHybridClientHello encPQPK encG encR),
  sh : (encHybridServerHello encPQCT encG encR),
  sig : encSig, st₁ : encSt₁

end Encodings

/-! ### 2. Fixed-Parameter Selfie Anti-Reflection PPT Certificates -/

/-- Fixed-parameter encoding and primitive-PPT context for a `PSKHandshakeScheme`. -/
structure SelfieEncCtx {Id R K D : Type} [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
    (S : PSKHandshakeScheme Id R K D) (St₁ : Type) where
  /-- Encoding of endpoint identities. -/
  encId : Id ↪ List Bool
  /-- Encoding of handshake nonces. -/
  encR : R ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags. -/
  encK : K ↪ List Bool
  /-- Encoding of transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of adversary phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Strict-PPT uniform nonce sampler. -/
  hUnifR : IsPPTOn encUnit encR (fun _ => ProbComp.uniform R)
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK (fun _ => ProbComp.uniform K)
  /-- Poly-time transcript-dependent `Finished`-key derivation `deriveFinKey`. -/
  hDeriveFinKey : ComputableInPolyTime (fun (k, d) => S.deriveFinKey k d) (encProd encK encD) encK
  /-- Poly-time `Finished` MAC. -/
  hMac : ComputableInPolyTime (fun (k, d) => S.mac k d) (encProd encK encD) encK
  /-- Poly-time transcript hash `S.hash`. -/
  hHash : ComputableInPolyTime S.hash encByteList encD
  /-- Poly-time identity-bound transcript byte encoding `encodeTranscript true`. -/
  hEncodeBound : ComputableInPolyTime
    (fun (cId, sId, ch, sh) => S.encodeTranscript true cId sId ch sh)
    (encProd encId (encProd encId (encProd (encPSKClientHello encR) (encPSKServerHello encR))))
    encByteList

section SelfieCerts

variable {Id R K D St₁ : Type} [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  {S : PSKHandshakeScheme Id R K D} (ctx : SelfieEncCtx S St₁)

/-- `PSKClientHello` encoding shorthand for `ctx`. -/
abbrev SelfieEncCtx.encCH := encPSKClientHello ctx.encR
/-- `PSKServerFlight` encoding shorthand for `ctx`. -/
abbrev SelfieEncCtx.encFl := encPSKServerFlight ctx.encR ctx.encK
/-- `SelfiePhase1Out` encoding shorthand for `ctx`. -/
abbrev SelfieEncCtx.encP1 := encSelfiePhase1Out ctx.encId ctx.encR ctx.encSt₁
/-- `SelfieMACState` encoding shorthand for `ctx`. -/
abbrev SelfieEncCtx.encMS := encSelfieMACState ctx.encD ctx.encK

/-- **Strict-PPT certificate for `selfieReflectionMitm` phase 1**. -/
theorem isPPTOn_selfieReflectionMitm_phase1 (selfId : Id) :
    IsPPTOn ctx.encCH (encSelfiePhase1Out ctx.encId ctx.encR encUnit)
      ((selfieReflectionMitm (R := R) (K := K) selfId).phase1) := by
  realize_ppt [selfieReflectionMitm]

/-- **Strict-PPT certificate for `selfieReflectionMitm` phase 2**. -/
theorem isPPTOn_selfieReflectionMitm_phase2 (selfId : Id) :
    IsPPTOn (encProd encUnit ctx.encFl) ctx.encFl
      (fun (st, fl) => (selfieReflectionMitm (R := R) (K := K) selfId).phase2 st fl) := by
  realize_ppt [selfieReflectionMitm]

/-- **Strict-PPT certificate for `selfieKeyEqDistinguisher`**. -/
theorem isPPTOn_selfieKeyEqDistinguisher [DecidableEq K] :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool
      (fun (kS, kC) => selfieKeyEqDistinguisher kS kC) := by
  realize_ppt [selfieKeyEqDistinguisher]

/-- **Strict-PPT certificate for `selfieToCRHF`**. -/
theorem isPPTOn_selfieToCRHF
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (hP1 : IsPPTOn ctx.encCH ctx.encP1 M.phase1)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) ctx.encFl (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.selfieToCRHF selfId intendedPeer M) := by
  realize_ppt [PSKHandshakeScheme.selfieToCRHF]

/-- **Strict oracle-PPT certificate for `selfieToFkPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_selfieToFkPRF [DecidableEq K] [DecidableEq D]
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (hP1 : IsPPTOn ctx.encCH ctx.encP1 M.phase1)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) ctx.encFl (fun (st₁, fl) => M.phase2 st₁ fl))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op D fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encD (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.selfieToFkPRF selfId intendedPeer M)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  simp only [PSKHandshakeScheme.selfieToFkPRF, PSKHandshakeScheme.transcriptHash,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure]
  realize_ppt

/-- **Strict-PPT certificate for `selfieToMACChoose`**. -/
theorem isPPTOn_selfieToMACChoose
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (hP1 : IsPPTOn ctx.encCH ctx.encP1 M.phase1)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) ctx.encFl (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encMS)
      (fun _ => S.selfieToMACChoose selfId intendedPeer M) := by
  realize_ppt [PSKHandshakeScheme.selfieToMACChoose, PSKHandshakeScheme.transcriptHash]

/-- **Strict-PPT certificate for `selfieToMACGuess`**. -/
theorem isPPTOn_selfieToMACGuess :
    IsPPTOn (encProd ctx.encMS ctx.encK) (encProd ctx.encD ctx.encK)
      (fun (st, fin) => PSKHandshakeScheme.selfieToMACGuess st fin) := by
  realize_ppt [PSKHandshakeScheme.selfieToMACGuess]

end SelfieCerts

/-! ### 3. Fixed-Parameter TLS 1.3 PQ/T Hybrid PPT Reduction Certificates -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a
`TLS13HybridScheme`. Byte lists use `Turing.MultiTapeTM.encByteList`. -/
structure TLS13HybridEncCtx {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig : Type} {q : ℕ}
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (sampleExp : ProbComp (ZMod q)) (St₁ St₂ : Type) where
  /-- Encoding of PQ KEM public keys. -/
  encPQPK : PQPK ↪ List Bool
  /-- Encoding of PQ KEM secret keys. -/
  encPQSK : PQSK ↪ List Bool
  /-- Encoding of PQ KEM ciphertexts. -/
  encPQCT : PQCT ↪ List Bool
  /-- Encoding of PQ KEM shared secrets. -/
  encPQSS : PQSS ↪ List Bool
  /-- Encoding of classical group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of handshake nonces. -/
  encR : R ↪ List Bool
  /-- Encoding of `EncryptedExtensions` / `Certificate` payloads. -/
  encAux : Aux ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags. -/
  encK : K ↪ List Bool
  /-- Encoding of transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of server verification keys. -/
  encPK : PK ↪ List Bool
  /-- Encoding of server signing keys. -/
  encSK : SK ↪ List Bool
  /-- Encoding of signatures. -/
  encSig : Sig ↪ List Bool
  /-- Encoding of adversary phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Encoding of adversary phase-2 state. -/
  encSt₂ : St₂ ↪ List Bool
  /-- Strict-PPT fair-coin-realizable scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp (fun _ => sampleExp)
  /-- Strict-PPT uniform nonce sampler. -/
  hUnifR : IsPPTOn encUnit encR (fun _ => ProbComp.uniform R)
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK (fun _ => ProbComp.uniform K)
  /-- Strict-PPT PQ KEM key generation. -/
  hPQKeyGen : IsPPTOn encUnit (encProd encPQPK encPQSK) (fun _ => S.pqKEM.keyGen)
  /-- Strict-PPT PQ KEM encapsulation. -/
  hPQEncaps : IsPPTOn encPQPK (encProd encPQCT encPQSS) S.pqKEM.encaps
  /-- Poly-time scalar multiplication in `ZMod q` (`(x, y) ↦ x * y`). -/
  hMulExp : ComputableInPolyTime (fun (x, y) => x * y) (encProd encExp encExp) encExp
  /-- Poly-time group scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun (y, X) => y • X) (encProd encExp encG) encG
  /-- Poly-time hybrid `extractHybrid derivedEarly`. -/
  hExtractHybrid : ComputableInPolyTime
    (fun (ssPQ, z) => S.extractHybrid S.derivedEarly ssPQ z) (encProd encPQSS encG) encK
  /-- Poly-time `extractZero`. -/
  hExtractZero : ComputableInPolyTime S.extractZero encK encK
  /-- Poly-time RFC 8446 §4.4.4 `deriveFinishedKey`. -/
  hDeriveFinishedKey : ComputableInPolyTime S.deriveFinishedKey encK encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encTLS13Label encD)) encK
  /-- Poly-time `hsHash`. -/
  hHsHash : ComputableInPolyTime (fun (ch, sh) => S.hsHash ch sh)
    (encProd (encHybridClientHello encPQPK encG encR) (encHybridServerHello encPQCT encG encR)) encD
  /-- Poly-time `cvSignMsg`. -/
  hCVSignMsg : ComputableInPolyTime S.cvSignMsg
    (encHybridCVTranscript encPQPK encPQCT encG encR encAux) encByteList
  /-- Poly-time `finHash`. -/
  hFinHash : ComputableInPolyTime S.finHash
    (encHybridFinTranscript encPQPK encPQCT encG encR encAux encSig) encD
  /-- Poly-time `apHash`. -/
  hApHash : ComputableInPolyTime S.apHash
    (encHybridFullTranscript encPQPK encPQCT encG encR encAux encSig encK) encD
  /-- Poly-time `encodeCVTranscript`. -/
  hEncodeCV : ComputableInPolyTime S.wire.encodeCVTranscript
    (encHybridCVTranscript encPQPK encPQCT encG encR encAux) encByteList
  /-- Poly-time `encodeFinTranscript`. -/
  hEncodeFin : ComputableInPolyTime S.wire.encodeFinTranscript
    (encHybridFinTranscript encPQPK encPQCT encG encR encAux encSig) encByteList
  /-- Poly-time `Finished` MAC. -/
  hMac : ComputableInPolyTime (fun (k, d) => S.mac k d) (encProd encK encD) encK
  /-- Strict-PPT signature key generation. -/
  hSigKeyGen : IsPPTOn encUnit (encProd encPK encSK) (fun _ => S.sigKeyGen)
  /-- Strict-PPT signing algorithm. -/
  hSigSign : IsPPTOn (encProd encSK encByteList) encSig (fun (sk, m) => S.sigSign sk m)
  /-- Poly-time signature verification. -/
  hSigVerify : ComputableInPolyTime (fun (pk, m, σ) => S.sigVerify pk m σ)
    (encProd encPK (encProd encByteList encSig)) encBool

section HybridCerts

variable {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}

private enc_structure encTLS13KeySchedule (encK : K ↪ List Bool) : TLS13KeySchedule K where
  earlySecret : encK, derivedEarly : encK, handshakeSecret : encK,
  clientHandshakeTrafficSecret : encK, serverHandshakeTrafficSecret : encK,
  serverFinishedKey : encK, derivedHandshake : encK, masterSecret : encK,
  clientAppTrafficSecret : encK, serverAppTrafficSecret : encK

variable {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  {S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig}
  {sampleExp : ProbComp (ZMod q)}
  (ctx : TLS13HybridEncCtx S sampleExp St₁ St₂)

/-- Hybrid `ClientHello` encoding shorthand for `ctx`. -/
abbrev TLS13HybridEncCtx.encCH := encHybridClientHello ctx.encPQPK ctx.encG ctx.encR
/-- Hybrid `ServerFlight` encoding shorthand for `ctx`. -/
abbrev TLS13HybridEncCtx.encFl :=
  encHybridServerFlight ctx.encPQCT ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK
/-- `HybridMatchedInput` encoding shorthand for `ctx`. -/
abbrev TLS13HybridEncCtx.encMI :=
  encHybridMatchedInput ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK
    ctx.encSK ctx.encSt₂
/-- `HybridBindMACState` encoding shorthand for `ctx`. -/
abbrev TLS13HybridEncCtx.encMS :=
  encHybridBindMACState ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encSig ctx.encSt₁
/-- `KEM.Challenge` encoding shorthand for `ctx`. -/
abbrev TLS13HybridEncCtx.encPQChal :=
  encKEMChallengeStruct ctx.encPQPK ctx.encPQCT ctx.encPQSS
/-- Forward-secrecy adversary phase-3 input encoding `(st₂, sk, out)` for `ctx`. -/
abbrev TLS13HybridEncCtx.encFSPhase3In :=
  encProd ctx.encSt₂ (encProd ctx.encSK (encOption (encProd ctx.encK ctx.encK)))

private abbrev encHStage :=
  encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encR (encProd ctx.encR
    (encProd ctx.encPQPK (encProd ctx.encPQCT (encProd ctx.encG
      (encProd ctx.encG (encProd ctx.encK ctx.encK))))))))

/-- **Strict-PPT certificate for `hybridFSCont`**. -/
theorem isPPTOn_hybridFSCont [DecidableEq K]
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.hybridFSCont A) := by
  realize_ppt [TLS13HybridScheme.hybridFSCont]

/-- **Strict-PPT certificate for `hybridFSIdealCont`**. -/
theorem isPPTOn_hybridFSIdealCont [DecidableEq K]
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.hybridFSIdealCont A) := by
  realize_ppt [TLS13HybridScheme.hybridFSIdealCont]

/-- **Strict-PPT certificate for `hybridBindCont`**. -/
theorem isPPTOn_hybridBindCont [DecidableEq K] [DecidableEq D] :
    IsPPTOn ctx.encMI encBool S.hybridBindCont := by
  realize_ppt [TLS13HybridScheme.hybridBindCont]

private theorem isPPTOn_hybridRunMatchedInput
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encHStage ctx) (encOption ctx.encMI)
      (fun (pk, sk, rC, rS, pqPK, pqCT, X, Y, fk, dHS) =>
        S.hybridRunMatchedInput M pk sk rC rS pqPK pqCT X Y fk dHS) := by
  let mk (p : (PK × SK × K × K) × (HybridClientHello PQPK G R ×
      HybridCVTranscript PQPK PQCT G R Aux × HybridFullTranscript PQPK PQCT G R Aux Sig K) ×
      (HybridServerFlight PQCT G R Aux Sig K × St₂)) :
      ProbComp (Option (TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂)) :=
    let tCV_C : HybridCVTranscript PQPK PQCT G R Aux :=
      ⟨p.2.1.1, p.2.2.1.sh, p.2.2.1.ee, p.2.2.1.cert⟩
    if tCV_C ≠ p.2.1.2.1 then return none
    else return some ⟨p.2.2.2, p.1.2.1, p.2.1.2.2,
      ⟨⟨tCV_C, p.2.2.1.certVerify⟩, p.2.2.1.finished⟩,
      S.sigVerify p.1.1 (S.cvSignMsg tCV_C) p.2.2.1.certVerify, p.1.2.2.1, p.1.2.2.2⟩
  have hMk : IsPPTOn
      (encProd (encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encK ctx.encK)))
        (encProd (encProd ctx.encCH
            (encProd (encHybridCVTranscript ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux)
              (encHybridFullTranscript ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux
                ctx.encSig ctx.encK)))
          (encProd ctx.encFl ctx.encSt₂)))
      (encOption ctx.encMI) (fun p => mk p) := by
    dsimp only [mk]
    realize_ppt
  have hCore : IsPPTOn
      (encProd (encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encK ctx.encK)))
        (encProd ctx.encCH (encHybridServerHello ctx.encPQCT ctx.encG ctx.encR)))
      (encOption ctx.encMI)
      (fun p => M.phase1 p.1.1 p.2.1 >>= fun p₁ =>
        if p₁.1 ≠ p.2.1 then return none
        else
          let tCV_S : HybridCVTranscript PQPK PQCT G R Aux :=
            ⟨p.2.1, p.2.2, S.serverEE, S.serverCert⟩
          S.sigSign p.1.2.1 (S.cvSignMsg tCV_S) >>= fun sig =>
            let fin := S.mac p.1.2.2.1 (S.finHash ⟨tCV_S, sig⟩)
            M.phase2 p₁.2 ⟨p.2.2, S.serverEE, S.serverCert, sig, fin⟩ >>= fun p₂ =>
              mk (p.1, (p.2.1, tCV_S, ⟨⟨tCV_S, sig⟩, fin⟩), p₂)) := by
    refine IsPPTOn.bind_with (by realize_ppt)
      (IsPPTOn.ite (by realize_ppt) (by realize_ppt)
        (IsPPTOn.bind_with (by realize_ppt) (IsPPTOn.bind_with (by realize_ppt) ?_)))
    exact hMk.preprocess (by realize_ppt)
  refine (hCore.preprocess
    (prepare := fun (pk, sk, rC, rS, pqPK, pqCT, X, Y, fk, dHS) =>
      ((pk, sk, fk, dHS), (⟨rC, pqPK, X⟩, ⟨rS, pqCT, Y⟩)))
    (by realize_ppt)).congr fun ⟨_, _, _, _, _, _, _, _, _, _⟩ => ?_
  simp only [TLS13HybridScheme.hybridRunMatchedInput, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨ch', st₁⟩ => ?_)
  split_ifs
  · rfl
  · simp only [ProbComp.eval_bind]
    exact congrArg _ (funext fun sig => congrArg _ (funext fun ⟨_, _⟩ => rfl))

private theorem isPPTOn_hybridRunMatchedStage_env
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    {Env : Type} (encEnv : Env ↪ List Bool)
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : Env → TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn (encProd encEnv ctx.encMI) encBool (fun (e, inp) => cont e inp)) :
    IsPPTOn (encProd encEnv (encHStage ctx)) encBool
      (fun (e, pk, sk, rC, rS, pqPK, pqCT, X, Y, fk, dHS) =>
        S.hybridRunMatchedStage M (cont e) pk sk rC rS pqPK pqCT X Y fk dHS) := by
  have := isPPTOn_hybridRunMatchedInput ctx M hP1 hP2
  realize_ppt [TLS13HybridScheme.hybridRunMatchedStage]

private theorem isPPTOn_hybridRunMatchedStage
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encHStage ctx) encBool
      (fun (pk, sk, rC, rS, pqPK, pqCT, X, Y, fk, dHS) =>
        S.hybridRunMatchedStage M cont pk sk rC rS pqPK pqCT X Y fk dHS) := by
  have := isPPTOn_hybridRunMatchedStage_env ctx encUnit M hP1 hP2 (fun _ => cont) (by realize_ppt)
  realize_ppt

/-- **Strict-PPT certificate for `hybridToPQKEM`**. -/
theorem isPPTOn_hybridToPQKEM
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn ctx.encPQChal encBool (S.hybridToPQKEM sampleExp M cont) := by
  have := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  realize_ppt [TLS13HybridScheme.hybridToPQKEM]

/-- **Strict oracle-PPT certificate for `hybridToDualPRFLeft`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_hybridToDualPRFLeft
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.hybridToDualPRFLeft sampleExp M cont)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  simp only [TLS13HybridScheme.hybridToDualPRFLeft, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query]
  realize_ppt

/-- **Strict-PPT certificate for `hybridToDDH`**. -/
theorem isPPTOn_hybridToDDH
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.hybridToDDH M cont X Y Z) := by
  have := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  realize_ppt [TLS13HybridScheme.hybridToDDH]

/-- **Strict oracle-PPT certificate for `hybridToDualPRFRight`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_hybridToDualPRFRight
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op PQSS fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encPQSS (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.hybridToDualPRFRight sampleExp M cont)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  simp only [TLS13HybridScheme.hybridToDualPRFRight, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query]
  realize_ppt

/-- **Strict oracle-PPT certificate for `hybridToHsExpandPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_hybridToHsExpandPRF
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (TLS13Label × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encTLS13Label ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.hybridToHsExpandPRF sampleExp M cont)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  simp only [TLS13HybridScheme.hybridToHsExpandPRF, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query]
  realize_ppt

/-- **Strict-PPT certificate for `hybridFSToMsExtractKDF`**. -/
theorem isPPTOn_hybridFSToMsExtractKDF
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq K]
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => A.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => A.phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encK encBool (S.hybridFSToMsExtractKDF sampleExp A) := by
  have := isPPTOn_hybridRunMatchedStage_env ctx ctx.encK A.toHybridMitm hP1 hP2
    (fun ms inp =>
      if inp.sigValid && decide (inp.clientTranscript.finished =
          S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none)
    (by realize_ppt)
  realize_ppt [TLS13HybridScheme.hybridFSToMsExtractKDF]

/-- **Strict oracle-PPT certificate for `hybridFSToApExpandPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_hybridFSToApExpandPRF
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq K]
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => A.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => A.phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (TLS13Label × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encTLS13Label ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.hybridFSToApExpandPRF sampleExp A)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_hybridRunMatchedInput ctx A.toHybridMitm hP1 hP2
  have hOpt {α : Type} (o : Option α)
      (a : ProbOracleComp (fun _ : TLS13Label × D => K) Bool)
      (f : α → ProbOracleComp (fun _ : TLS13Label × D => K) Bool) :
      c.toWord (fun _ => maxReply) (fun _ => decK) (o.elim a f) =
        o.elim (c.toWord (fun _ => maxReply) (fun _ => decK) a)
          (fun x => c.toWord (fun _ => maxReply) (fun _ => decK) (f x)) := by
    cases o <;> rfl
  unfold TLS13HybridScheme.hybridFSToApExpandPRF
  option_match_to_elim
  simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_pure,
    OracleCodec.toWord_query, hOpt, apply_ite (c.toWord (fun _ => maxReply) (fun _ => decK))]
  realize_ppt

/-- **Strict oracle-PPT certificate for `hybridToSigForger`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_hybridToSigForger
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (List Byte) fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery encByteList (encProd opEncoding encBits))
    (decSig : List Bool → Sig)
    (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig) (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPK (encProd encByteList ctx.encSig) (fun pk =>
      c.toWord (fun _ => maxReply) (fun _ => decSig) (S.hybridToSigForger sampleExp M pk)) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  simp only [TLS13HybridScheme.hybridToSigForger, TLS13HybridScheme.clientInit,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure]
  realize_ppt

private theorem isPPTOn_hybridServerRespond :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encR (encProd ctx.encExp ctx.encCH)))
      (encProd ctx.encFl
        (encProd
          (encHybridFullTranscript ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux
            ctx.encSig ctx.encK)
          (encTLS13KeySchedule ctx.encK)))
      (fun (sk, rS, y, ch') => S.serverRespond sk rS y ch') := by
  realize_ppt [TLS13HybridScheme.serverRespond, TLS13HybridScheme.deriveKeySchedule]

/-- **Strict-PPT certificate for `hybridToCVCRHF`**. -/
theorem isPPTOn_hybridToCVCRHF
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.hybridToCVCRHF sampleExp M) := by
  have := isPPTOn_hybridServerRespond ctx
  realize_ppt [TLS13HybridScheme.hybridToCVCRHF, TLS13HybridScheme.clientInit]

/-- **Strict-PPT certificate for `hybridToBindCRHF`**. -/
theorem isPPTOn_hybridToBindCRHF
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.hybridToBindCRHF sampleExp M) := by
  have := isPPTOn_hybridServerRespond ctx
  realize_ppt [TLS13HybridScheme.hybridToBindCRHF, TLS13HybridScheme.clientInit]

/-- **Strict-PPT certificate for `hybridBindToFkKDF`**. -/
theorem isPPTOn_hybridBindToFkKDF
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq K] [DecidableEq D]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn ctx.encK encBool (S.hybridBindToFkKDF sampleExp M) := by
  have := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 S.hybridBindCont (isPPTOn_hybridBindCont ctx)
  realize_ppt [TLS13HybridScheme.hybridBindToFkKDF]

/-- **Strict-PPT certificate for `hybridBindToMACChoose`**. -/
theorem isPPTOn_hybridBindToMACChoose
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encMS)
      (fun _ => S.hybridBindToMACChoose sampleExp M) := by
  realize_ppt [TLS13HybridScheme.hybridBindToMACChoose]

/-- **Strict-PPT certificate for `hybridBindToMACGuess`**. -/
theorem isPPTOn_hybridBindToMACGuess
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encProd ctx.encMS ctx.encK) (encProd ctx.encD ctx.encK)
      (fun (st, fin) => S.hybridBindToMACGuess M st fin) := by
  realize_ppt [TLS13HybridScheme.hybridBindToMACGuess]

end HybridCerts

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
