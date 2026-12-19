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

* Strict-PPT certificates for the Selfie reflection counterexample and all 4 identity-bound
  anti-reflection reductions (`isPPTOn_selfieReflectionMitm_phase1`,
  `isPPTOn_selfieReflectionMitm_phase2`, `isPPTOn_selfieKeyEqDistinguisher`,
  `isPPTOn_selfieToCRHF`, `isPPTOn_selfieToFkKDF`, `isPPTOn_selfieToMACChoose`,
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

variable {Id PQPK PQCT PQSS G R Aux K PK SK Sig St₁ St₂ : Type}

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
enc_structure encSelfieMACState (encR : R ↪ List Bool) (encSt₁ : St₁ ↪ List Bool) :
    PSKHandshakeScheme.SelfieMACState R St₁ where
  ch : (encPSKClientHello encR), shS : (encPSKServerHello encR), st₁ : encSt₁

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
  /-- Poly-time `Finished`-key derivation `deriveFinKey`. -/
  hDeriveFinKey : ComputableInPolyTime S.deriveFinKey encK encK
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
abbrev SelfieEncCtx.encMS := encSelfieMACState ctx.encR ctx.encSt₁

private theorem computable_selfieTranscriptHashTrue :
    ComputableInPolyTime (fun (cId, sId, ch, sh) => S.transcriptHash true cId sId ch sh)
      (encProd ctx.encId (encProd ctx.encId (encProd ctx.encCH (encPSKServerHello ctx.encR))))
      ctx.encD := by
  have := ctx.hHash
  have := ctx.hEncodeBound
  unfold PSKHandshakeScheme.transcriptHash
  realize_ppt

/-- **Strict-PPT certificate for `selfieReflectionMitm` phase 1**. -/
theorem isPPTOn_selfieReflectionMitm_phase1 (selfId : Id) :
    IsPPTOn ctx.encCH (encSelfiePhase1Out ctx.encId ctx.encR encUnit)
      ((selfieReflectionMitm (R := R) (K := K) selfId).phase1) := by
  unfold selfieReflectionMitm
  realize_ppt

/-- **Strict-PPT certificate for `selfieReflectionMitm` phase 2**. -/
theorem isPPTOn_selfieReflectionMitm_phase2 (selfId : Id) :
    IsPPTOn (encProd encUnit ctx.encFl) ctx.encFl
      (fun (st, fl) => (selfieReflectionMitm (R := R) (K := K) selfId).phase2 st fl) := by
  unfold selfieReflectionMitm
  realize_ppt

/-- **Strict-PPT certificate for `selfieKeyEqDistinguisher`**. -/
theorem isPPTOn_selfieKeyEqDistinguisher [DecidableEq K] :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool
      (fun (kS, kC) => selfieKeyEqDistinguisher kS kC) := by
  unfold selfieKeyEqDistinguisher
  realize_ppt

/-- **Strict-PPT certificate for `selfieToCRHF`**. -/
theorem isPPTOn_selfieToCRHF
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (hP1 : IsPPTOn ctx.encCH ctx.encP1 M.phase1)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) ctx.encFl (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.selfieToCRHF selfId intendedPeer M) := by
  have := ctx.hUnifK
  have := ctx.hUnifR
  have := ctx.hDeriveFinKey
  have := ctx.hMac
  have := ctx.hHash
  have := ctx.hEncodeBound
  unfold PSKHandshakeScheme.selfieToCRHF
  realize_ppt

/-- **Strict-PPT certificate for `selfieToFkKDF`**. -/
theorem isPPTOn_selfieToFkKDF [DecidableEq K] [DecidableEq D]
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (hP1 : IsPPTOn ctx.encCH ctx.encP1 M.phase1)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) ctx.encFl (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn ctx.encK encBool (S.selfieToFkKDF selfId intendedPeer M) := by
  have := ctx.hUnifR
  have := ctx.hMac
  have := computable_selfieTranscriptHashTrue ctx
  unfold PSKHandshakeScheme.selfieToFkKDF
  realize_ppt

/-- **Strict-PPT certificate for `selfieToMACChoose`**. -/
theorem isPPTOn_selfieToMACChoose
    (selfId : Id) (M : SelfieMitm Id R K St₁)
    (hP1 : IsPPTOn ctx.encCH ctx.encP1 M.phase1) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encMS) (fun _ => S.selfieToMACChoose selfId M) := by
  have := ctx.hUnifR
  have := computable_selfieTranscriptHashTrue ctx
  unfold PSKHandshakeScheme.selfieToMACChoose
  realize_ppt

/-- **Strict-PPT certificate for `selfieToMACGuess`**. -/
theorem isPPTOn_selfieToMACGuess
    (selfId intendedPeer : Id) (M : SelfieMitm Id R K St₁)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) ctx.encFl (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encProd ctx.encMS ctx.encK) (encProd ctx.encD ctx.encK)
      (fun (st, fin) => S.selfieToMACGuess selfId intendedPeer M st fin) := by
  have := computable_selfieTranscriptHashTrue ctx
  unfold PSKHandshakeScheme.selfieToMACGuess
  realize_ppt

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

private structure HybridStageArgs (PQPK PQCT G R K PK SK : Type) where
  pk : PK
  sk : SK
  rC : R
  rS : R
  pqPK : PQPK
  pqCT : PQCT
  shareC : G
  shareS : G
  fk : K
  dHS : K

private enc_structure encHybridStageArgs
    (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encK : K ↪ List Bool) (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    HybridStageArgs PQPK PQCT G R K PK SK where
  pk : encPK, sk : encSK, rC : encR, rS : encR, pqPK : encPQPK, pqCT : encPQCT,
  shareC : encG, shareS : encG, fk : encK, dHS : encK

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
  encHybridStageArgs ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encK ctx.encPK ctx.encSK

private theorem computable_hybridSmul :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

/-- **Strict-PPT certificate for `hybridFSCont`**. -/
theorem isPPTOn_hybridFSCont [DecidableEq K]
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.hybridFSCont A) := by
  have := ctx.hExtractZero
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  unfold TLS13HybridScheme.hybridFSCont
  realize_ppt

/-- **Strict-PPT certificate for `hybridFSIdealCont`**. -/
theorem isPPTOn_hybridFSIdealCont [DecidableEq K]
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.hybridFSIdealCont A) := by
  have := ctx.hUnifK
  have := ctx.hFinHash
  have := ctx.hMac
  unfold TLS13HybridScheme.hybridFSIdealCont
  realize_ppt

/-- **Strict-PPT certificate for `hybridBindCont`**. -/
theorem isPPTOn_hybridBindCont [DecidableEq K] [DecidableEq D] :
    IsPPTOn ctx.encMI encBool S.hybridBindCont := by
  have := ctx.hFinHash
  have := ctx.hMac
  unfold TLS13HybridScheme.hybridBindCont
  realize_ppt

private def hybridRunMatchedInputArgs
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (a : HybridStageArgs PQPK PQCT G R K PK SK) :
    ProbComp (Option (TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂)) :=
  S.hybridRunMatchedInput M a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS

private def hybridMkMatchedOpt
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (x : HybridStageArgs PQPK PQCT G R K PK SK ×
      HybridCVTranscript PQPK PQCT G R Aux ×
      HybridFullTranscript PQPK PQCT G R Aux Sig K ×
      HybridServerFlight PQCT G R Aux Sig K × St₂) :
    Option (TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂) :=
  let (a, tCV_S, tFull_S, flightC, st₂) := x
  let tCV_C : HybridCVTranscript PQPK PQCT G R Aux :=
    ⟨⟨a.rC, a.pqPK, a.shareC⟩, flightC.sh, flightC.ee, flightC.cert⟩
  if tCV_C ≠ tCV_S then none
  else
    let tFin_C : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
    some ⟨st₂, a.sk, tFull_S, ⟨tFin_C, flightC.finished⟩,
      S.sigVerify a.pk (S.cvSignMsg tCV_C) flightC.certVerify, a.fk, a.dHS⟩

private theorem isPPTOn_hybridRunMatchedInput
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encHStage ctx) (encOption ctx.encMI) (hybridRunMatchedInputArgs S M) := by
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := ctx.hSigSign
  have := ctx.hSigVerify
  have hMkOpt : ComputableInPolyTime (hybridMkMatchedOpt S)
      (encProd (encHStage ctx)
        (encProd (encHybridCVTranscript ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux)
          (encProd (encHybridFullTranscript ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux
            ctx.encSig ctx.encK)
            (encProd ctx.encFl ctx.encSt₂))))
      (encOption ctx.encMI) := by
    unfold hybridMkMatchedOpt
    realize_ppt
  have heq : hybridRunMatchedInputArgs S M = (fun a => do
      let ch : HybridClientHello PQPK G R := ⟨a.rC, a.pqPK, a.shareC⟩
      let (ch', st₁) ← M.phase1 a.pk ch
      if ch' ≠ ch then pure none
      else
        let sh : HybridServerHello PQCT G R := ⟨a.rS, a.pqCT, a.shareS⟩
        let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
        let sig ← S.sigSign a.sk (S.cvSignMsg tCV_S)
        let tFin_S : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_S, sig⟩
        let fin := S.mac a.fk (S.finHash tFin_S)
        let tFull_S : HybridFullTranscript PQPK PQCT G R Aux Sig K := ⟨tFin_S, fin⟩
        let (flightC, st₂) ← M.phase2 st₁ ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
        pure (hybridMkMatchedOpt S (a, tCV_S, tFull_S, flightC, st₂))) := by
    funext a
    simp only [hybridRunMatchedInputArgs, TLS13HybridScheme.hybridRunMatchedInput,
      hybridMkMatchedOpt]
    refine congrArg (Bind.bind _) (funext fun p₁ => ?_)
    split_ifs
    · rfl
    · refine congrArg (Bind.bind _) (funext fun sig =>
        congrArg (Bind.bind _) (funext fun p₂ => ?_))
      split_ifs <;> rfl
  rw [heq]
  realize_ppt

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
      (fun (e, a) => S.hybridRunMatchedStage M (cont e)
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := by
  have := isPPTOn_hybridRunMatchedInput ctx M hP1 hP2
  have heq : (fun (e, a) => S.hybridRunMatchedStage M (cont e)
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) =
      (fun (e, a) => do
        match ← hybridRunMatchedInputArgs S M a with
        | none => return false
        | some inp => cont e inp) := rfl
  rw [heq]
  realize_ppt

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
      (fun a => S.hybridRunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := by
  have hEnv := isPPTOn_hybridRunMatchedStage_env ctx encUnit M hP1 hP2 (fun _ => cont)
    (by realize_ppt)
  realize_ppt

private def hybridRunMatchedStageArgs
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (a : HybridStageArgs PQPK PQCT G R K PK SK) : Experiment :=
  S.hybridRunMatchedStage M cont a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS

private theorem isPPTOn_hybridRunMatchedStageArgs
    [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encHStage ctx) encBool (hybridRunMatchedStageArgs S M cont) :=
  isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont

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
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := ctx.hMulExp
  have := computable_hybridSmul ctx
  have := ctx.hExtractHybrid
  have := ctx.hHsHash
  have := ctx.hExpand
  have hStage := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : S.hybridToPQKEM sampleExp M cont = (fun chal => do
      let (pk, sk) ← S.sigKeyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let X := x • S.g
      let Y := y • S.g
      let hs := S.extractHybrid S.derivedEarly chal.key ((x * y) • S.g)
      let thHs := S.hsHash ⟨rC, chal.pk, X⟩ ⟨rS, chal.ct, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, chal.pk, chal.ct, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      S.hybridRunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := ctx.hMulExp
  have := computable_hybridSmul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have hStage := isPPTOn_hybridRunMatchedStageArgs ctx M hP1 hP2 cont hCont
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.hybridToDualPRFLeft sampleExp M cont)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
      let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let X := x • S.g
      let Y := y • S.g
      let hs ← c.queryWord (fun _ => maxReply) (fun _ => decK) ((x * y) • S.g)
      let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      ProbOracleComp.sample (hybridRunMatchedStageArgs S M cont a)) := by
    funext _
    simp only [TLS13HybridScheme.hybridToDualPRFLeft, hybridRunMatchedStageArgs,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hUnifR
  have := ctx.hExtractHybrid
  have := ctx.hHsHash
  have := ctx.hExpand
  have hStage := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : (fun (X, Y, Z) => S.hybridToDDH M cont X Y Z) = (fun (X, Y, Z) => do
      let (pk, sk) ← S.sigKeyGen
      let pqKeys ← S.pqKEM.keyGen
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let enc ← S.pqKEM.encaps pqKeys.1
      let hs := S.extractHybrid S.derivedEarly enc.2 Z
      let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      S.hybridRunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have hStage := isPPTOn_hybridRunMatchedStageArgs ctx M hP1 hP2 cont hCont
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.hybridToDualPRFRight sampleExp M cont)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
      let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let X := x • S.g
      let Y := y • S.g
      let hs ← c.queryWord (fun _ => maxReply) (fun _ => decK) enc.2
      let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      ProbOracleComp.sample (hybridRunMatchedStageArgs S M cont a)) := by
    funext _
    simp only [TLS13HybridScheme.hybridToDualPRFRight, hybridRunMatchedStageArgs,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have hStage := isPPTOn_hybridRunMatchedStageArgs ctx M hP1 hP2 cont hCont
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.hybridToHsExpandPRF sampleExp M cont)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
      let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let X := x • S.g
      let Y := y • S.g
      let thHs := S.hsHash ⟨rC, pqKeys.1, X⟩ ⟨rS, enc.1, Y⟩
      let sHTS ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.sHsTraffic, thHs)
      let dHS ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.derived, S.emptyHash)
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, X, Y, S.expand sHTS .finished S.emptyHash, dHS⟩
      ProbOracleComp.sample (hybridRunMatchedStageArgs S M cont a)) := by
    funext _
    simp only [TLS13HybridScheme.hybridToHsExpandPRF, hybridRunMatchedStageArgs,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := ctx.hUnifK
  have := computable_hybridSmul ctx
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  let cont : K → TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ → Experiment :=
    fun ms inp =>
      if inp.sigValid && decide (inp.clientTranscript.finished =
          S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none
  have hCont : IsPPTOn (encProd ctx.encK ctx.encMI) encBool (fun (ms, inp) => cont ms inp) := by
    dsimp only [cont]
    realize_ppt
  have hStage := isPPTOn_hybridRunMatchedStage_env ctx ctx.encK A.toHybridMitm hP1 hP2 cont hCont
  have heq : S.hybridFSToMsExtractKDF sampleExp A = (fun ms => do
      let (pk, sk) ← S.sigKeyGen
      let pqKeys ← S.pqKEM.keyGen
      let enc ← S.pqKEM.encaps pqKeys.1
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let sHTS ← $ᵗ K
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, x • S.g, y • S.g,
          S.expand sHTS .finished S.emptyHash, S.earlySecret⟩
      S.hybridRunMatchedStage A.toHybridMitm (cont ms)
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := ctx.hUnifK
  have := computable_hybridSmul ctx
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_hybridRunMatchedInput ctx A.toHybridMitm hP1 hP2
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.hybridFSToApExpandPRF sampleExp A)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
      let enc ← ProbOracleComp.sample (S.pqKEM.encaps pqKeys.1)
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let sHTS ← ProbOracleComp.sample ($ᵗ K)
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, x • S.g, y • S.g,
          S.expand sHTS .finished S.emptyHash, S.earlySecret⟩
      match ← ProbOracleComp.sample (hybridRunMatchedInputArgs S A.toHybridMitm a) with
      | none => return false
      | some inp =>
        if inp.sigValid && decide (inp.clientTranscript.finished =
            S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
          let thAp := S.apHash inp.clientTranscript
          let kc ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.cApTraffic, thAp)
          let ks ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.sApTraffic, thAp)
          ProbOracleComp.sample (A.phase3 inp.state inp.sk (some (kc, ks)))
        else
          ProbOracleComp.sample (A.phase3 inp.state inp.sk none)) := by
    funext _
    simp only [TLS13HybridScheme.hybridFSToApExpandPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun _ =>
              congrArg (Bind.bind _) (funext fun _ =>
                congrArg (Bind.bind _) (funext fun _ =>
                  congrArg (Bind.bind _) (funext fun _ =>
                    congrArg (Bind.bind _) (funext fun inp => ?_)))))))))
    cases inp with
    | none => rfl
    | some inp =>
      simp only [apply_ite (c.toWord _ _), OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_sample]
  rw [heq]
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
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have := ctx.hSmul2
  have := ctx.hExtractHybrid
  have := ctx.hHsHash
  have := ctx.hExpand
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  have heq : (fun pk : PK =>
        c.toWord (fun _ => maxReply) (fun _ => decSig) (S.hybridToSigForger sampleExp M pk)) =
      (fun pk => do
        let pqKeys ← ProbOracleComp.sample S.pqKEM.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let rC ← ProbOracleComp.sample ($ᵗ R)
        let rS ← ProbOracleComp.sample ($ᵗ R)
        let ch := S.clientInit rC pqKeys.1 x
        let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
        let enc ← ProbOracleComp.sample (S.pqKEM.encaps ch'.pqPK)
        let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, y • S.g⟩
        let tCV_S : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
        let sig ← c.queryWord (fun _ => maxReply) (fun _ => decSig) (S.cvSignMsg tCV_S)
        let tFin_S : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_S, sig⟩
        let hs := S.extractHybrid S.derivedEarly enc.2 (y • ch'.tradShare)
        let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
        let fk := S.expand sHTS .finished S.emptyHash
        let fin := S.mac fk (S.finHash tFin_S)
        let flightS : HybridServerFlight PQCT G R Aux Sig K :=
          ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
        let (flightC, _) ← ProbOracleComp.sample (M.phase2 st₁ flightS)
        let tCV_C : HybridCVTranscript PQPK PQCT G R Aux :=
          ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        return (S.cvSignMsg tCV_C, flightC.certVerify)) := by
    funext pk
    simp only [TLS13HybridScheme.hybridToSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold TLS13HybridScheme.clientInit
  realize_ppt

private noncomputable def hybridServerRespondPair
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (sk : SK) (rS : R) (y : ZMod q) (ch' : HybridClientHello PQPK G R) :
    ProbComp (HybridServerFlight PQCT G R Aux Sig K ×
      HybridFullTranscript PQPK PQCT G R Aux Sig K) := do
  let enc ← S.pqKEM.encaps ch'.pqPK
  let sh : HybridServerHello PQCT G R := ⟨rS, enc.1, y • S.g⟩
  let tCV : HybridCVTranscript PQPK PQCT G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV)
  let tFin : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV, sig⟩
  let hs := S.extractHybrid S.derivedEarly enc.2 (y • ch'.tradShare)
  let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin)
  return (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, ⟨tFin, fin⟩)

private theorem isPPTOn_hybridServerRespondPair :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encR (encProd ctx.encExp ctx.encCH)))
      (encProd ctx.encFl
        (encHybridFullTranscript ctx.encPQPK ctx.encPQCT ctx.encG ctx.encR ctx.encAux
          ctx.encSig ctx.encK))
      (fun (sk, rS, y, ch') => hybridServerRespondPair S sk rS y ch') := by
  have := ctx.hPQEncaps
  have := computable_hybridSmul ctx
  have := ctx.hSmul2
  have := ctx.hExtractHybrid
  have := ctx.hHsHash
  have := ctx.hExpand
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := ctx.hSigSign
  unfold hybridServerRespondPair
  realize_ppt

/-- **Strict-PPT certificate for `hybridToCVCRHF`**. -/
theorem isPPTOn_hybridToCVCRHF
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.hybridToCVCRHF sampleExp M) := by
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have := ctx.hEncodeCV
  have := isPPTOn_hybridServerRespondPair ctx
  have hProg : IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => do
      let (pk, sk) ← S.sigKeyGen
      let pqKeys ← S.pqKEM.keyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let ch : HybridClientHello PQPK G R := ⟨rC, pqKeys.1, x • S.g⟩
      let (ch', st₁) ← M.phase1 pk ch
      let (flightS, tS) ← hybridServerRespondPair S sk rS y ch'
      let (flightC, _) ← M.phase2 st₁ flightS
      let tCV_C : HybridCVTranscript PQPK PQCT G R Aux :=
        ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)) := by
    realize_ppt
  refine hProg.congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridToCVCRHF, TLS13HybridScheme.serverRespond,
    TLS13HybridScheme.clientInit, TLS13HybridScheme.deriveKeySchedule, hybridServerRespondPair,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have := ctx.hEncodeCV
  have := ctx.hEncodeFin
  have := isPPTOn_hybridServerRespondPair ctx
  have hProg : IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => do
      let (pk, sk) ← S.sigKeyGen
      let pqKeys ← S.pqKEM.keyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let ch : HybridClientHello PQPK G R := ⟨rC, pqKeys.1, x • S.g⟩
      let (ch', st₁) ← M.phase1 pk ch
      let (flightS, tS) ← hybridServerRespondPair S sk rS y ch'
      let (flightC, _) ← M.phase2 st₁ flightS
      let tCV_C : HybridCVTranscript PQPK PQCT G R Aux :=
        ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      let tFin_C : HybridFinTranscript PQPK PQCT G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      if tCV_C ≠ tS.fin.cv then
        return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
      else
        return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)) := by
    realize_ppt
  refine hProg.congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridToBindCRHF, TLS13HybridScheme.serverRespond,
    TLS13HybridScheme.clientInit, TLS13HybridScheme.deriveKeySchedule, hybridServerRespondPair,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr!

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
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have hStage := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 S.hybridBindCont
    (isPPTOn_hybridBindCont ctx)
  have heq : S.hybridBindToFkKDF sampleExp M = (fun fk => do
      let (pk, sk) ← S.sigKeyGen
      let pqKeys ← S.pqKEM.keyGen
      let enc ← S.pqKEM.encaps pqKeys.1
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let a : HybridStageArgs PQPK PQCT G R K PK SK :=
        ⟨pk, sk, rC, rS, pqKeys.1, enc.1, x • S.g, y • S.g, fk, S.earlySecret⟩
      S.hybridRunMatchedStage M S.hybridBindCont
        a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `hybridBindToMACChoose`**. -/
theorem isPPTOn_hybridBindToMACChoose
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encMS)
      (fun _ => S.hybridBindToMACChoose sampleExp M) := by
  have := ctx.hSigKeyGen
  have := ctx.hPQKeyGen
  have := ctx.hPQEncaps
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_hybridSmul ctx
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hSigSign
  unfold TLS13HybridScheme.hybridBindToMACChoose
  realize_ppt

/-- **Strict-PPT certificate for `hybridBindToMACGuess`**. -/
theorem isPPTOn_hybridBindToMACGuess
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encProd ctx.encMS ctx.encK) (encProd ctx.encD ctx.encK)
      (fun (st, fin) => S.hybridBindToMACGuess M st fin) := by
  have := ctx.hFinHash
  unfold TLS13HybridScheme.hybridBindToMACGuess
  realize_ppt

end HybridCerts

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
