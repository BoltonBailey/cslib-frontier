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
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseXX
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for TLS 1.3 and Noise XX Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord`) efficiency certificates for every explicit security
reduction defined in `CslibFrontier.Crypto.Protocols.Handshake.TLS13Core` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseXX`, parameterized by an explicit fair-coin
exponent sampler `sampleExp : ProbComp (ZMod q)`, together with concrete odd-prime non-vacuity
witnesses (`G = ZMod 7`, `q = 7`, using `ProbComp.sampleModNat` + `isPPTOn_sampleModNat` +
`closeTo_uniform_sampleModNat`) verifying joint satisfiability of the encoding, sampling, and
`CloseTo` hypotheses on an odd prime-order group.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13EncCtx`: fixed-parameter encoding, `sampleExp`, and
  primitive-PPT context for TLS 1.3 reductions.
* `Cslib.Crypto.Protocols.Handshake.NoiseXXEncCtx`: fixed-parameter encoding, `sampleExp`, and
  primitive-PPT context for Noise XX reductions.

## Main results

* Strict-PPT and strict oracle-PPT certificates for all 14 TLS 1.3 reductions
  (`isPPTOn_tls13FSCont`, `isPPTOn_tls13FSIdealCont`, `isPPTOn_tls13BindCont`,
  `isOraclePPTOn_tls13ToSigForger`, `isPPTOn_tls13ToCVCRHF`, `isPPTOn_tls13ToBindCRHF`,
  `isPPTOn_tls13ToDDH`, `isPPTOn_tls13ToHsExtractKDF`,
  `isOraclePPTOn_tls13ToHsExpandPRF`, `isPPTOn_tls13FSToMsExtractKDF`,
  `isOraclePPTOn_tls13FSToApExpandPRF`, `isPPTOn_tls13BindToFkKDF`,
  `isPPTOn_tls13BindToMACChoose`, `isPPTOn_tls13BindToMACGuess`).
* Strict-PPT and strict oracle-PPT certificates for all 8 parameterized Noise XX reductions
  (`isPPTOn_noiseXXFSToDDH`, `isPPTOn_noiseXXFSToEeKDF`, `isOraclePPTOn_noiseXXFSToEsPRF`,
  `isOraclePPTOn_noiseXXFSToSePRF`, `isPPTOn_noiseXXFSToSplitKDF`,
  `isPPTOn_noiseXXKCIToDDH`, `isOraclePPTOn_noiseXXKCIToDualPRF`,
  `isPPTOn_noiseXXKCIToAEADForge`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Structure/inductive encodings and word-oracle query helper -/

private theorem isOraclePPTOn_queryWord_const {Op Q R : Type} [DecidableEq Op] [Finite Op]
    (c : OracleCodec Op Q fun _ => R) {opEncoding : Op ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (hEncQ : ComputableInPolyTime c.encodeQuery encQ (encProd opEncoding encBits))
    {decR : List Bool → R} (hDecR : ComputableInPolyTime decR encBits encR) (maxReply : ℕ) :
    IsOraclePPTOn encQ encR (c.queryWord (fun _ => maxReply) (fun _ => decR)) :=
  IsOraclePPTOn.queryWord c (opEncoding := opEncoding) hEncQ
    (ComputableInPolyTime.const maxReply) (by realize_ppt)

section Encodings

variable {G R Aux K D PK SK Sig St₁ St₂ CTStatic CTEmpty : Type} {q : ℕ}

/-- Polynomial-time encoding of `TLS13Label`. -/
abbrev encTLS13Label : TLS13Label ↪ List Bool :=
  encFinEnum TLS13Label

/-- Polynomial-time encoding of `TLS13ClientHello`. -/
enc_structure encTLS13ClientHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ClientHello G R where
  clientRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerHello`. -/
enc_structure encTLS13ServerHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ServerHello G R where
  serverRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerFlight`. -/
enc_structure encTLS13ServerFlight (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13ServerFlight G R Aux Sig K where
  sh : (encTLS13ServerHello encG encR), ee : encAux, cert : encAux,
  certVerify : encSig, finished : encK

/-- Polynomial-time encoding of `TLS13CVTranscript`. -/
enc_structure encTLS13CVTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) :
    TLS13CVTranscript G R Aux where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  ee : encAux, cert : encAux

/-- Polynomial-time encoding of `TLS13FinTranscript`. -/
enc_structure encTLS13FinTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) :
    TLS13FinTranscript G R Aux Sig where
  cv : (encTLS13CVTranscript encG encR encAux), certVerify : encSig

/-- Polynomial-time encoding of `TLS13FullTranscript`. -/
enc_structure encTLS13FullTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13FullTranscript G R Aux Sig K where
  fin : (encTLS13FinTranscript encG encR encAux encSig), finished : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13MatchedInput`. -/
enc_structure encTLS13MatchedInput (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool)
    (encSK : SK ↪ List Bool) (encSt₂ : St₂ ↪ List Bool) :
    TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ where
  state : encSt₂, sk : encSK,
  serverTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  clientTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  sigValid : encBool, finishedKey : encK, derivedHandshake : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13BindMACState`. -/
enc_structure encTLS13BindMACState (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encSt₁ : St₁ ↪ List Bool) :
    TLS13Scheme.TLS13BindMACState G R Sig St₁ where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  sig : encSig, st₁ : encSt₁

/-- Polynomial-time encoding of `NoiseXXMsg1`. -/
enc_structure encNoiseXXMsg1 (encG : G ↪ List Bool) :
    NoiseXXMsg1 G where
  ephemeral : encG

/-- Polynomial-time encoding of `NoiseXXMsg2`. -/
enc_structure encNoiseXXMsg2 (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg2 G CTStatic CTEmpty where
  ephemeral : encG, encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXMsg3`. -/
enc_structure encNoiseXXMsg3 (encS : CTStatic ↪ List Bool) (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg3 CTStatic CTEmpty where
  encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXTranscript`. -/
enc_structure encNoiseXXTranscript (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXTranscript G CTStatic CTEmpty where
  msg1 : (encNoiseXXMsg1 encG), msg2 : (encNoiseXXMsg2 encG encS encE),
  msg3 : (encNoiseXXMsg3 encS encE)

/-- Polynomial-time encoding of `NoiseXXScheme.NoiseXXFSView`. -/
enc_structure encNoiseXXFSView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXScheme.NoiseXXFSView G q K D CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp,
  transcript : (encNoiseXXTranscript encG encS encE),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

/-- Polynomial-time encoding of a DDH group-element triple `(X, Y, Z)`: right-nested `encProd`
framing `X` via `encG`, then framing `Y` via `encG`, followed by unframed trailing `Z` via
`encG`. -/
abbrev encDDHTriple (encG : G ↪ List Bool) : (G × G × G) ↪ List Bool :=
  encProd encG (encProd encG encG)

/-- Polynomial-time encoding of a 4-argument nonce-bearing `NonceCipher` input `(k, x, ad, n)`:
right-nested `encProd` framing key `k` (`encK`), then payload or ciphertext `x` (`encX`), then
associated data `ad` (`encD`), followed by unframed trailing binary nonce `n` (`encNat`). -/
abbrev encAEADNonceIn {X : Type} (encK : K ↪ List Bool) (encX : X ↪ List Bool)
    (encD : D ↪ List Bool) : (K × X × D × ℕ) ↪ List Bool :=
  encProd encK (encProd encX (encProd encD encNat))

end Encodings

/-! ### 2. Fixed-parameter TLS 1.3 PPT reduction certificates -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a `TLS13Scheme`.
Byte lists use the canonical raw big-endian `Turing.MultiTapeTM.encByteList`. -/
structure TLS13EncCtx {G R Aux K D PK SK Sig : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
    (S : TLS13Scheme G q R Aux K D PK SK Sig) (sampleExp : ProbComp (ZMod q))
    (St₁ St₂ : Type) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of handshake nonces. -/
  encR : R ↪ List Bool
  /-- Encoding of `EncryptedExtensions`/`Certificate` payloads. -/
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
  /-- Poly-time arbitrary scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun (y, X) => y • X) (encProd encExp encG) encG
  /-- Poly-time `extractDH derivedEarly`. -/
  hExtractDH : ComputableInPolyTime (fun z : G => S.extractDH S.derivedEarly z) encG encK
  /-- Poly-time `extractZero`. -/
  hExtractZero : ComputableInPolyTime S.extractZero encK encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encTLS13Label encD)) encK
  /-- Poly-time `hsHash`. -/
  hHsHash : ComputableInPolyTime
    (fun (ch, sh) => S.hsHash ch sh)
    (encProd (encTLS13ClientHello encG encR) (encTLS13ServerHello encG encR)) encD
  /-- Poly-time `cvSignMsg`. -/
  hCVSignMsg : ComputableInPolyTime S.cvSignMsg
    (encTLS13CVTranscript encG encR encAux) encByteList
  /-- Poly-time `finHash`. -/
  hFinHash : ComputableInPolyTime S.finHash
    (encTLS13FinTranscript encG encR encAux encSig) encD
  /-- Poly-time `apHash`. -/
  hApHash : ComputableInPolyTime S.apHash
    (encTLS13FullTranscript encG encR encAux encSig encK) encD
  /-- Poly-time `encodeCVTranscript`. -/
  hEncodeCV : ComputableInPolyTime S.wire.encodeCVTranscript
    (encTLS13CVTranscript encG encR encAux) encByteList
  /-- Poly-time `encodeFinTranscript`. -/
  hEncodeFin : ComputableInPolyTime S.wire.encodeFinTranscript
    (encTLS13FinTranscript encG encR encAux encSig) encByteList
  /-- Poly-time `Finished` MAC. -/
  hMac : ComputableInPolyTime (fun (k, d) => S.mac k d) (encProd encK encD) encK
  /-- Strict-PPT signature key generation. -/
  hSigKeyGen : IsPPTOn encUnit (encProd encPK encSK) (fun _ => S.sigKeyGen)
  /-- Strict-PPT signing algorithm. -/
  hSigSign : IsPPTOn (encProd encSK encByteList) encSig (fun (sk, m) => S.sigSign sk m)
  /-- Poly-time signature verification. -/
  hSigVerify : ComputableInPolyTime (fun (pk, m, σ) => S.sigVerify pk m σ)
    (encProd encPK (encProd encByteList encSig)) encBool

section TLS13Certs

variable {G R Aux K D PK SK Sig St₁ St₂ : Type}

private structure TLS13StageArgs (G R K PK SK : Type) where
  pk : PK
  sk : SK
  rC : R
  rS : R
  shareC : G
  shareS : G
  fk : K
  dHS : K

private enc_structure encTLS13StageArgs
    (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encK : K ↪ List Bool) (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    TLS13StageArgs G R K PK SK where
  pk : encPK, sk : encSK, rC : encR, rS : encR,
  shareC : encG, shareS : encG, fk : encK, dHS : encK

variable {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]
  {S : TLS13Scheme G q R Aux K D PK SK Sig} {sampleExp : ProbComp (ZMod q)}
  (ctx : TLS13EncCtx S sampleExp St₁ St₂)

/-- ClientHello encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encCH := encTLS13ClientHello ctx.encG ctx.encR
/-- ServerFlight encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encFl := encTLS13ServerFlight ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK
/-- MatchedInput encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encMI :=
  encTLS13MatchedInput ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK ctx.encSK ctx.encSt₂
/-- BindMACState encoding shorthand for `ctx`. -/
abbrev TLS13EncCtx.encMS :=
  encTLS13BindMACState ctx.encG ctx.encR ctx.encSig ctx.encSt₁
/-- Forward-secrecy adversary phase-3 input encoding `(st₂, sk, out)` for `ctx`: right-nested
`encProd` framing `st₂` (`ctx.encSt₂`), then framing `sk` (`ctx.encSK`), followed by unframed
trailing `encOption (encProd ctx.encK ctx.encK)` (`encSilentOption`: empty word `[]` for `none`,
leading tag bit `true :: w` for `some (k₁, k₂)` where `w` frames `k₁` via `ctx.encK` before
unframed trailing `k₂` via `ctx.encK`). -/
abbrev TLS13EncCtx.encFSPhase3In :=
  encProd ctx.encSt₂ (encProd ctx.encSK (encOption (encProd ctx.encK ctx.encK)))
/-- Stage-arguments encoding shorthand for `ctx`. -/
private abbrev encStage :=
  encTLS13StageArgs ctx.encG ctx.encR ctx.encK ctx.encPK ctx.encSK

private theorem computable_tls13Smul :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

/-- **Strict-PPT certificate for `tls13FSCont`**. -/
theorem isPPTOn_tls13FSCont [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.tls13FSCont A) := by
  have := ctx.hExtractZero
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  unfold TLS13Scheme.tls13FSCont
  realize_ppt

/-- **Strict-PPT certificate for `tls13FSIdealCont`**. -/
theorem isPPTOn_tls13FSIdealCont [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encMI encBool (S.tls13FSIdealCont A) := by
  have := ctx.hUnifK
  have := ctx.hFinHash
  have := ctx.hMac
  unfold TLS13Scheme.tls13FSIdealCont
  realize_ppt

/-- **Strict-PPT certificate for `tls13BindCont`**. -/
theorem isPPTOn_tls13BindCont [DecidableEq K] [DecidableEq D] :
    IsPPTOn ctx.encMI encBool S.tls13BindCont := by
  have := ctx.hFinHash
  have := ctx.hMac
  unfold TLS13Scheme.tls13BindCont
  realize_ppt

private def tls13RunMatchedInputArgs
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (a : TLS13StageArgs G R K PK SK) :
    ProbComp (Option (TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂)) :=
  S.tls13RunMatchedInput M a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS

private def tls13MkMatchedOpt
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (x : TLS13StageArgs G R K PK SK × TLS13CVTranscript G R Aux ×
      TLS13FullTranscript G R Aux Sig K × TLS13ServerFlight G R Aux Sig K × St₂) :
    Option (TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂) :=
  let (a, tCV_S, tFull_S, flightC, st₂) := x
  let tCV_C : TLS13CVTranscript G R Aux := ⟨⟨a.rC, a.shareC⟩, flightC.sh, flightC.ee, flightC.cert⟩
  if tCV_C ≠ tCV_S then none
  else
    let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
    some ⟨st₂, a.sk, tFull_S, ⟨tFin_C, flightC.finished⟩,
      S.sigVerify a.pk (S.cvSignMsg tCV_C) flightC.certVerify, a.fk, a.dHS⟩

private theorem isPPTOn_tls13RunMatchedInput
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encStage ctx) (encOption ctx.encMI)
      (tls13RunMatchedInputArgs S M) := by
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := ctx.hSigSign
  have := ctx.hSigVerify
  have hMkOpt : ComputableInPolyTime (tls13MkMatchedOpt S)
      (encProd (encStage ctx)
        (encProd (encTLS13CVTranscript ctx.encG ctx.encR ctx.encAux)
          (encProd (encTLS13FullTranscript ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK)
            (encProd ctx.encFl ctx.encSt₂))))
      (encOption ctx.encMI) := by
    unfold tls13MkMatchedOpt
    realize_ppt
  have heq : tls13RunMatchedInputArgs S M = (fun a => do
      let ch : TLS13ClientHello G R := ⟨a.rC, a.shareC⟩
      let (ch', st₁) ← M.phase1 a.pk ch
      if ch' ≠ ch then pure none
      else
        let sh : TLS13ServerHello G R := ⟨a.rS, a.shareS⟩
        let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
        let sig ← S.sigSign a.sk (S.cvSignMsg tCV_S)
        let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
        let fin := S.mac a.fk (S.finHash tFin_S)
        let tFull_S : TLS13FullTranscript G R Aux Sig K := ⟨tFin_S, fin⟩
        let (flightC, st₂) ← M.phase2 st₁ ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
        pure (tls13MkMatchedOpt S (a, tCV_S, tFull_S, flightC, st₂))) := by
    funext a
    simp only [tls13RunMatchedInputArgs, TLS13Scheme.tls13RunMatchedInput, tls13MkMatchedOpt]
    refine congrArg (Bind.bind _) (funext fun p₁ => ?_)
    split_ifs
    · rfl
    · refine congrArg (Bind.bind _) (funext fun sig =>
        congrArg (Bind.bind _) (funext fun p₂ => ?_))
      split_ifs <;> rfl
  rw [heq]
  realize_ppt

private theorem isPPTOn_tls13RunMatchedStage_env
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    {Env : Type} (encEnv : Env ↪ List Bool)
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : Env → TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn (encProd encEnv ctx.encMI) encBool (fun (e, inp) => cont e inp)) :
    IsPPTOn (encProd encEnv (encStage ctx)) encBool
      (fun (e, a) => S.tls13RunMatchedStage M (cont e)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := by
  have := isPPTOn_tls13RunMatchedInput ctx M hP1 hP2
  have heq : (fun (e, a) => S.tls13RunMatchedStage M (cont e)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) =
      (fun (e, a) => do
        match ← tls13RunMatchedInputArgs S M a with
        | none => return false
        | some inp => cont e inp) := rfl
  rw [heq]
  realize_ppt

private theorem isPPTOn_tls13RunMatchedStage
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encStage ctx) encBool
      (fun a => S.tls13RunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := by
  have hEnv := isPPTOn_tls13RunMatchedStage_env ctx encUnit M hP1 hP2 (fun _ => cont)
    (by realize_ppt)
  realize_ppt

/-- **Strict-PPT certificate for `tls13ToDDH`**. -/
theorem isPPTOn_tls13ToDDH
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.tls13ToDDH M cont X Y Z) := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifR
  have := ctx.hExtractDH
  have := ctx.hHsHash
  have := ctx.hExpand
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : (fun (X, Y, Z) => S.tls13ToDDH M cont X Y Z) = (fun (X, Y, Z) => do
      let (pk, sk) ← S.sigKeyGen
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let hs := S.extractDH S.derivedEarly Z
      let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      S.tls13RunMatchedStage M cont a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `tls13ToHsExtractKDF`**. -/
theorem isPPTOn_tls13ToHsExtractKDF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont) :
    IsPPTOn ctx.encK encBool (S.tls13ToHsExtractKDF sampleExp M cont) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : S.tls13ToHsExtractKDF sampleExp M cont = (fun hs => do
      let (pk, sk) ← S.sigKeyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let X := x • S.g
      let Y := y • S.g
      let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
      let sHTS := S.expand hs .sHsTraffic thHs
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, X, Y, S.expand sHTS .finished S.emptyHash,
          S.expand hs .derived S.emptyHash⟩
      S.tls13RunMatchedStage M cont a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `tls13ToHsExpandPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_tls13ToHsExpandPRF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl))
    (cont : TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hCont : IsPPTOn ctx.encMI encBool cont)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (TLS13Label × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encTLS13Label ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.tls13ToHsExpandPRF sampleExp M cont)) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hHsHash
  have := ctx.hExpand
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.tls13ToHsExpandPRF sampleExp M cont)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let X := x • S.g
      let Y := y • S.g
      let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
      let sHTS ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.sHsTraffic, thHs)
      let dHS ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.derived, S.emptyHash)
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, X, Y, S.expand sHTS .finished S.emptyHash, dHS⟩
      ProbOracleComp.sample (S.tls13RunMatchedStage M cont
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS)) := by
    funext _
    simp only [TLS13Scheme.tls13ToHsExpandPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `tls13FSToMsExtractKDF`**. -/
theorem isPPTOn_tls13FSToMsExtractKDF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => A.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => A.phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool (fun (st₂, sk, out) => A.phase3 st₂ sk out)) :
    IsPPTOn ctx.encK encBool (S.tls13FSToMsExtractKDF sampleExp A) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := ctx.hUnifK
  have := computable_tls13Smul ctx
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  let cont : K → TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment :=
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
  have hStage := isPPTOn_tls13RunMatchedStage_env ctx ctx.encK A.toTLS13Mitm hP1 hP2 cont hCont
  have heq : S.tls13FSToMsExtractKDF sampleExp A = (fun ms => do
      let (pk, sk) ← S.sigKeyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let sHTS ← $ᵗ K
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, x • S.g, y • S.g, S.expand sHTS .finished S.emptyHash, S.earlySecret⟩
      S.tls13RunMatchedStage A.toTLS13Mitm (cont ms)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `tls13FSToApExpandPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_tls13FSToApExpandPRF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq K]
    (A : TLS13Scheme.TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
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
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.tls13FSToApExpandPRF sampleExp A)) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := ctx.hUnifK
  have := computable_tls13Smul ctx
  have := ctx.hExpand
  have := ctx.hFinHash
  have := ctx.hApHash
  have := ctx.hMac
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have := isPPTOn_tls13RunMatchedInput ctx A.toTLS13Mitm hP1 hP2
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.tls13FSToApExpandPRF sampleExp A)) = (fun _ => do
      let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
      let x ← ProbOracleComp.sample sampleExp
      let y ← ProbOracleComp.sample sampleExp
      let rC ← ProbOracleComp.sample ($ᵗ R)
      let rS ← ProbOracleComp.sample ($ᵗ R)
      let sHTS ← ProbOracleComp.sample ($ᵗ K)
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, x • S.g, y • S.g, S.expand sHTS .finished S.emptyHash, S.earlySecret⟩
      match ← ProbOracleComp.sample (tls13RunMatchedInputArgs S A.toTLS13Mitm a) with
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
    simp only [TLS13Scheme.tls13FSToApExpandPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun _ =>
              congrArg (Bind.bind _) (funext fun _ =>
                congrArg (Bind.bind _) (funext fun inp => ?_)))))))
    cases inp with
    | none => rfl
    | some inp =>
      simp only [apply_ite (c.toWord _ _), OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_sample]
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `tls13ToSigForger`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_tls13ToSigForger
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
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
      c.toWord (fun _ => maxReply) (fun _ => decSig) (S.tls13ToSigForger sampleExp M pk)) := by
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hSmul2
  have := ctx.hExtractDH
  have := ctx.hHsHash
  have := ctx.hExpand
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := isOraclePPTOn_queryWord_const c hEncQ hDecSig maxReply
  have heq : (fun pk : PK =>
        c.toWord (fun _ => maxReply) (fun _ => decSig) (S.tls13ToSigForger sampleExp M pk)) =
      (fun pk => do
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let rC ← ProbOracleComp.sample ($ᵗ R)
        let rS ← ProbOracleComp.sample ($ᵗ R)
        let ch := S.clientInit rC x
        let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
        let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
        let tCV_S : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
        let sig ← c.queryWord (fun _ => maxReply) (fun _ => decSig) (S.cvSignMsg tCV_S)
        let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
        let hs := S.extractDH S.derivedEarly (y • ch'.ephemeralShare)
        let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
        let fk := S.expand sHTS .finished S.emptyHash
        let fin := S.mac fk (S.finHash tFin_S)
        let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
        let (flightC, _) ← ProbOracleComp.sample (M.phase2 st₁ flightS)
        let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        return (S.cvSignMsg tCV_C, flightC.certVerify)) := by
    funext pk
    simp only [TLS13Scheme.tls13ToSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold TLS13Scheme.clientInit
  realize_ppt

private noncomputable def serverRespondPair (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (sk : SK) (rS : R) (y : ZMod q) (ch' : TLS13ClientHello G R) :
    ProbComp (TLS13ServerFlight G R Aux Sig K × TLS13FullTranscript G R Aux Sig K) := do
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let tCV : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV)
  let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, sig⟩
  let hs := S.extractDH S.derivedEarly (y • ch'.ephemeralShare)
  let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
  let fk := S.expand sHTS .finished S.emptyHash
  let fin := S.mac fk (S.finHash tFin)
  return (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, ⟨tFin, fin⟩)

private theorem isPPTOn_serverRespondPair :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encR (encProd ctx.encExp ctx.encCH)))
      (encProd ctx.encFl
        (encTLS13FullTranscript ctx.encG ctx.encR ctx.encAux ctx.encSig ctx.encK))
      (fun (sk, rS, y, ch') => serverRespondPair S sk rS y ch') := by
  have := computable_tls13Smul ctx
  have := ctx.hSmul2
  have := ctx.hExtractDH
  have := ctx.hHsHash
  have := ctx.hExpand
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hMac
  have := ctx.hSigSign
  unfold serverRespondPair
  realize_ppt

/-- **Strict-PPT certificate for `tls13ToCVCRHF`**. -/
theorem isPPTOn_tls13ToCVCRHF
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.tls13ToCVCRHF sampleExp M) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hEncodeCV
  have := isPPTOn_serverRespondPair ctx
  have hProg : IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => do
      let (pk, sk) ← S.sigKeyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
      let (ch', st₁) ← M.phase1 pk ch
      let (flightS, tS) ← serverRespondPair S sk rS y ch'
      let (flightC, _) ← M.phase2 st₁ flightS
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)) := by
    realize_ppt
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToCVCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, serverRespondPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- **Strict-PPT certificate for `tls13ToBindCRHF`**. -/
theorem isPPTOn_tls13ToBindCRHF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => S.tls13ToBindCRHF sampleExp M) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hEncodeCV
  have := ctx.hEncodeFin
  have := isPPTOn_serverRespondPair ctx
  have hProg : IsPPTOn encUnit (encProd encByteList encByteList) (fun _ => do
      let (pk, sk) ← S.sigKeyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
      let (ch', st₁) ← M.phase1 pk ch
      let (flightS, tS) ← serverRespondPair S sk rS y ch'
      let (flightC, _) ← M.phase2 st₁ flightS
      let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      if tCV_C ≠ tS.fin.cv then
        return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
      else
        return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)) := by
    realize_ppt
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToBindCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, serverRespondPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  congr!

/-- **Strict-PPT certificate for `tls13BindToFkKDF`**. -/
theorem isPPTOn_tls13BindToFkKDF
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq K] [DecidableEq D]
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn ctx.encK encBool (S.tls13BindToFkKDF sampleExp M) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 S.tls13BindCont
    (isPPTOn_tls13BindCont ctx)
  have heq : S.tls13BindToFkKDF sampleExp M = (fun fk => do
      let (pk, sk) ← S.sigKeyGen
      let x ← sampleExp
      let y ← sampleExp
      let rC ← $ᵗ R
      let rS ← $ᵗ R
      let a : TLS13StageArgs G R K PK SK :=
        ⟨pk, sk, rC, rS, x • S.g, y • S.g, fk, S.earlySecret⟩
      S.tls13RunMatchedStage M S.tls13BindCont
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `tls13BindToMACChoose`**. -/
theorem isPPTOn_tls13BindToMACChoose
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP1 : IsPPTOn (encProd ctx.encPK ctx.encCH) (encProd ctx.encCH ctx.encSt₁)
      (fun (pk, ch) => M.phase1 pk ch)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encMS) (fun _ => S.tls13BindToMACChoose sampleExp M) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hUnifR
  have := computable_tls13Smul ctx
  have := ctx.hCVSignMsg
  have := ctx.hFinHash
  have := ctx.hSigSign
  unfold TLS13Scheme.tls13BindToMACChoose
  realize_ppt

/-- **Strict-PPT certificate for `tls13BindToMACGuess`**. -/
theorem isPPTOn_tls13BindToMACGuess
    (M : TLS13Scheme.TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encFl) (encProd ctx.encFl ctx.encSt₂)
      (fun (st₁, fl) => M.phase2 st₁ fl)) :
    IsPPTOn (encProd ctx.encMS ctx.encK) (encProd ctx.encD ctx.encK)
      (fun (st, tag) => S.tls13BindToMACGuess M st tag) := by
  have := ctx.hFinHash
  unfold TLS13Scheme.tls13BindToMACGuess
  realize_ppt

end TLS13Certs

/-! ### 3. Fixed-parameter `Noise_XX` PPT reduction certificates -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a `NoiseXXScheme`
using `Cslib.Crypto.NonceCipher`. -/
structure NoiseXXEncCtx {G K D CTStatic CTEmpty : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    (S : NoiseXXScheme G q K D CTStatic CTEmpty) (sampleExp : ProbComp (ZMod q))
    (St₁ : Type) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of symmetric keys. -/
  encK : K ↪ List Bool
  /-- Encoding of handshake digests. -/
  encD : D ↪ List Bool
  /-- Encoding of encrypted static-key ciphertexts. -/
  encS : CTStatic ↪ List Bool
  /-- Encoding of encrypted empty-payload ciphertexts. -/
  encE : CTEmpty ↪ List Bool
  /-- Encoding of KCI adversary phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Strict-PPT fair-coin-realizable scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp (fun _ => sampleExp)
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK (fun _ => ProbComp.uniform K)
  /-- Poly-time arbitrary scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time `hkdf2`. -/
  hHkdf2 : ComputableInPolyTime (fun p : K × G => S.hkdf2 p.1 p.2)
    (encProd encK encG) (encProd encK encK)
  /-- Poly-time `splitOp`. -/
  hSplitOp : ComputableInPolyTime S.splitOp encK (encProd encK encK)
  /-- Poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime (fun p : D × G => S.mixHashOp p.1 (S.encodeGroup p.2))
    (encProd encD encG) encD
  /-- Poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime (fun p : D × CTStatic => S.mixHashOp p.1 (S.encodeCTStatic p.2))
    (encProd encD encS) encD
  /-- Poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime (fun p : D × CTEmpty => S.mixHashOp p.1 (S.encodeCTEmpty p.2))
    (encProd encD encE) encD
  /-- Poly-time `aeadStatic.encrypt` (`NonceCipher.encrypt`). -/
  hEncStatic : ComputableInPolyTime (fun (k, pt, ad, n) => S.aeadStatic.encrypt k pt ad n)
    (encAEADNonceIn encK encG encD) encS
  /-- Poly-time `aeadStatic.decrypt` (`NonceCipher.decrypt`). -/
  hDecStatic : ComputableInPolyTime (fun (k, ct, ad, n) => S.aeadStatic.decrypt k ct ad n)
    (encAEADNonceIn encK encS encD) (encOption encG)
  /-- Poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime (fun (k, ad, n) => S.aeadEmpty.encrypt k () ad n)
    (encProd encK (encProd encD encNat)) encE
  /-- Poly-time `aeadEmpty.decrypt.isSome`. -/
  hDecEmpty : ComputableInPolyTime (fun (k, ct, ad, n) => (S.aeadEmpty.decrypt k ct ad n).isSome)
    (encAEADNonceIn encK encE encD) encBool

section NoiseXXCerts

variable {G K D CTStatic CTEmpty St₁ : Type}

private enc_structure encNoiseSymmetricState
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    NoiseSymmetricState K D where
  chainingKey : encK, handshakeHash : encD

variable {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
  {S : NoiseXXScheme G q K D CTStatic CTEmpty} {sampleExp : ProbComp (ZMod q)}
  (ctx : NoiseXXEncCtx S sampleExp St₁)

/-- Forward-secrecy view encoding shorthand for `ctx`. -/
abbrev NoiseXXEncCtx.encFS :=
  encNoiseXXFSView ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encS ctx.encE
private abbrev encTr := encNoiseXXTranscript ctx.encG ctx.encS ctx.encE
/-- Noise message-2 encoding shorthand for `ctx`. -/
abbrev NoiseXXEncCtx.encM2 := encNoiseXXMsg2 ctx.encG ctx.encS ctx.encE
/-- Noise message-3 encoding shorthand for `ctx`. -/
abbrev NoiseXXEncCtx.encM3 := encNoiseXXMsg3 ctx.encS ctx.encE

private theorem computable_noiseSmul :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

private theorem isPPTOn_noiseUnifKK :
    IsPPTOn encUnit (encProd ctx.encK ctx.encK) (fun _ => ProbComp.uniform (K × K)) := by
  have hPair : IsPPTOn encUnit (encProd ctx.encK ctx.encK) (fun _ => do
      let a ← $ᵗ K
      let b ← $ᵗ K
      return (a, b)) := by
    have := ctx.hUnifK
    realize_ppt
  refine hPair.congr fun _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_prod]
  simp only [← _root_.PMF.bind_pure_comp, Function.comp_def]

private def noisePrefix (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (sR : ZMod q) (eIPub eRPub : G) (kEE : K) : CTStatic × D :=
  let h₁ := S.mixHashOp S.initHash (S.encodeGroup eIPub)
  let h₂ := S.mixHashOp h₁ (S.encodeGroup eRPub)
  let ctSR := S.aeadStatic.encrypt kEE (sR • S.g) h₂ 0
  let h₄ := S.mixHashOp h₂ (S.encodeCTStatic ctSR)
  (ctSR, h₄)

private def noiseMid (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (sI : ZMod q) (h₄ : D) (kES : K) : CTEmpty × CTStatic × D :=
  let ctP₂ := S.aeadEmpty.encrypt kES () h₄ 0
  let h₆ := S.mixHashOp h₄ (S.encodeCTEmpty ctP₂)
  let ctSI := S.aeadStatic.encrypt kES (sI • S.g) h₆ 1
  let h₇ := S.mixHashOp h₆ (S.encodeCTStatic ctSI)
  (ctP₂, ctSI, h₇)

private def noiseTail (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (h₇ : D) (ckSE kSE : K) : CTEmpty × D × K × K :=
  let ctP₃ := S.aeadEmpty.encrypt kSE () h₇ 0
  let h₉ := S.mixHashOp h₇ (S.encodeCTEmpty ctP₃)
  (ctP₃, h₉, S.splitOp ckSE)

private theorem computable_noisePrefix :
    ComputableInPolyTime
      (fun (sR, eIPub, eRPub, kEE) => noisePrefix S sR eIPub eRPub kEE)
      (encProd ctx.encExp (encProd ctx.encG (encProd ctx.encG ctx.encK)))
      (encProd ctx.encS ctx.encD) := by
  have := computable_noiseSmul ctx
  have := ctx.hMixHashG
  have := ctx.hMixHashS
  have := ctx.hEncStatic
  unfold noisePrefix
  realize_ppt

private theorem computable_noiseMid :
    ComputableInPolyTime
      (fun (sI, h₄, kES) => noiseMid S sI h₄ kES)
      (encProd ctx.encExp (encProd ctx.encD ctx.encK))
      (encProd ctx.encE (encProd ctx.encS ctx.encD)) := by
  have := computable_noiseSmul ctx
  have := ctx.hMixHashS
  have := ctx.hMixHashE
  have := ctx.hEncStatic
  have := ctx.hEncEmpty
  unfold noiseMid
  realize_ppt

private theorem computable_noiseTail :
    ComputableInPolyTime
      (fun (h₇, ckSE, kSE) => noiseTail S h₇ ckSE kSE)
      (encProd ctx.encD (encProd ctx.encK ctx.encK))
      (encProd ctx.encE (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := ctx.hSplitOp
  have := ctx.hMixHashE
  have := ctx.hEncEmpty
  unfold noiseTail
  realize_ppt

private theorem computable_noiseMid_snd :
    ComputableInPolyTime
      (fun (sI, h₄, kES) => (noiseMid S sI h₄ kES).2)
      (encProd ctx.encExp (encProd ctx.encD ctx.encK))
      (encProd ctx.encS ctx.encD) := by
  have := computable_noiseMid ctx
  realize_ppt

private theorem computable_noiseTail_snd :
    ComputableInPolyTime
      (fun (h₇, ckSE, kSE) => (noiseTail S h₇ ckSE kSE).2)
      (encProd ctx.encD (encProd ctx.encK ctx.encK))
      (encProd ctx.encD (encProd ctx.encK ctx.encK)) := by
  have := computable_noiseTail ctx
  realize_ppt

private theorem computable_buildFromEE :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        S.buildFromEE sI sR eIPub eRPub ckEE kEE)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG (encProd ctx.encK ctx.encK)))))
      (encProd (encTr ctx) (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := ctx.hSmul2
  have := ctx.hHkdf2
  have := computable_noisePrefix ctx
  have := computable_noiseMid ctx
  have := computable_noiseMid_snd ctx
  have := computable_noiseTail ctx
  have := computable_noiseTail_snd ctx
  have heq : (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        S.buildFromEE sI sR eIPub eRPub ckEE kEE) =
      (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        let (ctSR, h₄) := noisePrefix S sR eIPub eRPub kEE
        let (ckES, kES) := S.hkdf2 ckEE (sR • eIPub)
        let (ctP₂, ctSI, h₇) := noiseMid S sI h₄ kES
        let (ckSE, kSE) := S.hkdf2 ckES (sI • eRPub)
        let (ctP₃, h₉, keys) := noiseTail S h₇ ckSE kSE
        (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, h₉, keys)) := rfl
  rw [heq]
  realize_ppt

private theorem computable_buildFromEE_snd :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, ckEE, kEE) =>
        (S.buildFromEE sI sR eIPub eRPub ckEE kEE).2)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG (encProd ctx.encK ctx.encK)))))
      (encProd ctx.encD (encProd ctx.encK ctx.encK)) := by
  have := computable_buildFromEE ctx
  realize_ppt

private theorem computable_buildFromES :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, kEE, ckES, kES) =>
        S.buildFromES sI sR eIPub eRPub kEE ckES kES)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG (encProd ctx.encK (encProd ctx.encK ctx.encK))))))
      (encProd (encTr ctx) (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := ctx.hSmul2
  have := ctx.hHkdf2
  have := computable_noisePrefix ctx
  have := computable_noiseMid ctx
  have := computable_noiseMid_snd ctx
  have := computable_noiseTail ctx
  have := computable_noiseTail_snd ctx
  have heq : (fun (sI, sR, eIPub, eRPub, kEE, ckES, kES) =>
        S.buildFromES sI sR eIPub eRPub kEE ckES kES) =
      (fun (sI, sR, eIPub, eRPub, kEE, ckES, kES) =>
        let (ctSR, h₄) := noisePrefix S sR eIPub eRPub kEE
        let (ctP₂, ctSI, h₇) := noiseMid S sI h₄ kES
        let (ckSE, kSE) := S.hkdf2 ckES (sI • eRPub)
        let (ctP₃, h₉, keys) := noiseTail S h₇ ckSE kSE
        (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, h₉, keys)) := rfl
  rw [heq]
  realize_ppt

private theorem computable_buildFromSE :
    ComputableInPolyTime
      (fun (sI, sR, eIPub, eRPub, kEE, kES, ckSE, kSE) =>
        S.buildFromSE sI sR eIPub eRPub kEE kES ckSE kSE)
      (encProd ctx.encExp (encProd ctx.encExp
        (encProd ctx.encG (encProd ctx.encG
          (encProd ctx.encK (encProd ctx.encK (encProd ctx.encK ctx.encK)))))))
      (encProd (encTr ctx) (encProd ctx.encD (encProd ctx.encK ctx.encK))) := by
  have := computable_noisePrefix ctx
  have := computable_noiseMid ctx
  have := computable_noiseMid_snd ctx
  have := computable_noiseTail ctx
  have := computable_noiseTail_snd ctx
  have heq : (fun (sI, sR, eIPub, eRPub, kEE, kES, ckSE, kSE) =>
        S.buildFromSE sI sR eIPub eRPub kEE kES ckSE kSE) =
      (fun (sI, sR, eIPub, eRPub, kEE, kES, ckSE, kSE) =>
        let (ctSR, h₄) := noisePrefix S sR eIPub eRPub kEE
        let (ctP₂, ctSI, h₇) := noiseMid S sI h₄ kES
        let (ctP₃, h₉, keys) := noiseTail S h₇ ckSE kSE
        (⟨⟨eIPub⟩, ⟨eRPub, ctSR, ctP₂⟩, ⟨ctSI, ctP₃⟩⟩, h₉, keys)) := rfl
  rw [heq]
  realize_ppt

private theorem computable_resp1FromScalar :
    ComputableInPolyTime
      (fun (sR, eA, eRPub) => S.resp1FromScalar sR eA eRPub)
      (encProd ctx.encExp (encProd ctx.encExp ctx.encG))
      (encProd ctx.encM2 (encProd (encNoiseSymmetricState ctx.encK ctx.encD) ctx.encK)) := by
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := ctx.hHkdf2
  have := ctx.hMixHashG
  have := ctx.hMixHashS
  have := ctx.hMixHashE
  have := ctx.hEncStatic
  have := ctx.hEncEmpty
  unfold NoiseXXScheme.resp1FromScalar NoiseXXScheme.mixKey NoiseXXScheme.mixHash
    NoiseXXScheme.initState
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSToDDH`** (both real and ideal branches). -/
theorem isPPTOn_noiseXXFSToDDH
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) (ideal : Bool) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.noiseXXFSToDDH sampleExp A ideal X Y Z) := by
  have := ctx.hSampleExp
  have := isPPTOn_noiseUnifKK ctx
  have := ctx.hHkdf2
  have := computable_buildFromEE ctx
  have := computable_buildFromEE_snd ctx
  cases ideal
  all_goals
    unfold NoiseXXScheme.noiseXXFSToDDH
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSToEeKDF`** (both real and ideal branches). -/
theorem isPPTOn_noiseXXFSToEeKDF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) (ideal : Bool) :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool (S.noiseXXFSToEeKDF sampleExp A ideal) := by
  have := ctx.hSampleExp
  have := isPPTOn_noiseUnifKK ctx
  have := computable_noiseSmul ctx
  have := computable_buildFromEE ctx
  cases ideal
  all_goals
    unfold NoiseXXScheme.noiseXXFSToEeKDF
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXFSToEsPRF`** (both real and ideal branches) via
`Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXFSToEsPRF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToEsPRF sampleExp A ideal)) := by
  have := ctx.hSampleExp
  have := ctx.hUnifK
  have := isPPTOn_noiseUnifKK ctx
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := computable_buildFromES ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  cases ideal
  · have heq : (fun _ : Unit =>
          c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToEsPRF sampleExp A false)) =
        (fun _ => do
          let sI ← ProbOracleComp.sample sampleExp
          let sR ← ProbOracleComp.sample sampleExp
          let eI ← ProbOracleComp.sample sampleExp
          let eR ← ProbOracleComp.sample sampleExp
          let kEE ← ProbOracleComp.sample ($ᵗ K)
          let (ckES, kES) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sR • (eI • S.g))
          let (tr, h, keys) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
          ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)) := by
      funext _
      simp only [NoiseXXScheme.noiseXXFSToEsPRF, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query]
    rw [heq]
    realize_ppt
  · have heq : (fun _ : Unit =>
          c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToEsPRF sampleExp A true)) =
        (fun _ => do
          let sI ← ProbOracleComp.sample sampleExp
          let sR ← ProbOracleComp.sample sampleExp
          let eI ← ProbOracleComp.sample sampleExp
          let eR ← ProbOracleComp.sample sampleExp
          let kEE ← ProbOracleComp.sample ($ᵗ K)
          let (ckES, kES) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sR • (eI • S.g))
          let (tr, h, _) := S.buildFromES sI sR (eI • S.g) (eR • S.g) kEE ckES kES
          let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
          ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)) := by
      funext _
      simp only [NoiseXXScheme.noiseXXFSToEsPRF, ↓reduceIte, OracleCodec.toWord_bind,
        OracleCodec.toWord_sample, OracleCodec.toWord_query]
    rw [heq]
    realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXFSToSePRF`** (both real and ideal branches) via
`Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXFSToSePRF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToSePRF sampleExp A ideal)) := by
  have := ctx.hSampleExp
  have := ctx.hUnifK
  have := isPPTOn_noiseUnifKK ctx
  have := computable_noiseSmul ctx
  have := ctx.hSmul2
  have := computable_buildFromSE ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  cases ideal
  · have heq : (fun _ : Unit =>
          c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToSePRF sampleExp A false)) =
        (fun _ => do
          let sI ← ProbOracleComp.sample sampleExp
          let sR ← ProbOracleComp.sample sampleExp
          let eI ← ProbOracleComp.sample sampleExp
          let eR ← ProbOracleComp.sample sampleExp
          let kEE ← ProbOracleComp.sample ($ᵗ K)
          let kES ← ProbOracleComp.sample ($ᵗ K)
          let (ckSE, kSE) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sI • (eR • S.g))
          let (tr, h, keys) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
          ProbOracleComp.sample (A ⟨sI, sR, tr, h, keys⟩)) := by
      funext _
      simp only [NoiseXXScheme.noiseXXFSToSePRF, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query]
    rw [heq]
    realize_ppt
  · have heq : (fun _ : Unit =>
          c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXFSToSePRF sampleExp A true)) =
        (fun _ => do
          let sI ← ProbOracleComp.sample sampleExp
          let sR ← ProbOracleComp.sample sampleExp
          let eI ← ProbOracleComp.sample sampleExp
          let eR ← ProbOracleComp.sample sampleExp
          let kEE ← ProbOracleComp.sample ($ᵗ K)
          let kES ← ProbOracleComp.sample ($ᵗ K)
          let (ckSE, kSE) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (sI • (eR • S.g))
          let (tr, h, _) := S.buildFromSE sI sR (eI • S.g) (eR • S.g) kEE kES ckSE kSE
          let kRand ← ProbOracleComp.sample ($ᵗ (K × K))
          ProbOracleComp.sample (A ⟨sI, sR, tr, h, kRand⟩)) := by
      funext _
      simp only [NoiseXXScheme.noiseXXFSToSePRF, ↓reduceIte, OracleCodec.toWord_bind,
        OracleCodec.toWord_sample, OracleCodec.toWord_query]
    rw [heq]
    realize_ppt

/-- **Strict-PPT certificate for `noiseXXFSToSplitKDF`**. -/
theorem isPPTOn_noiseXXFSToSplitKDF
    (A : NoiseXXScheme.NoiseXXFSAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFS encBool A) :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool (S.noiseXXFSToSplitKDF sampleExp A) := by
  have := ctx.hSampleExp
  have := ctx.hUnifK
  have := computable_noiseSmul ctx
  have := computable_buildFromSE ctx
  unfold NoiseXXScheme.noiseXXFSToSplitKDF
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXKCIToDDH`**. -/
theorem isPPTOn_noiseXXKCIToDDH [DecidableEq G]
    (A : NoiseXXScheme.NoiseXXKCIAdversary G q CTStatic CTEmpty St₁)
    (hP1 : IsPPTOn (encProd ctx.encG ctx.encExp) (encProd ctx.encExp ctx.encSt₁)
      (fun (sI, sR) => A.phase1 sI sR))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encM2) ctx.encM3
      (fun (st₁, m₂) => A.phase2 st₁ m₂)) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.noiseXXKCIToDDH sampleExp A X Y Z) := by
  have := ctx.hSampleExp
  have := ctx.hHkdf2
  have := ctx.hMixHashS
  have := ctx.hDecStatic
  have := ctx.hDecEmpty
  have := computable_resp1FromScalar ctx
  unfold NoiseXXScheme.noiseXXKCIToDDH NoiseXXScheme.mixKey NoiseXXScheme.mixHash
  realize_ppt

/-- **Strict oracle-PPT certificate for `noiseXXKCIToDualPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_noiseXXKCIToDualPRF [DecidableEq G]
    (A : NoiseXXScheme.NoiseXXKCIAdversary G q CTStatic CTEmpty St₁)
    (hP1 : IsPPTOn (encProd ctx.encG ctx.encExp) (encProd ctx.encExp ctx.encSt₁)
      (fun (sI, sR) => A.phase1 sI sR))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encM2) ctx.encM3
      (fun (st₁, m₂) => A.phase2 st₁ m₂))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op K fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encK (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXKCIToDualPRF sampleExp A)) := by
  have := ctx.hSampleExp
  have := computable_noiseSmul ctx
  have := ctx.hMixHashS
  have := ctx.hDecStatic
  have := ctx.hDecEmpty
  have := computable_resp1FromScalar ctx
  have := isOraclePPTOn_queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit =>
        c.toWord (fun _ => maxReply) (fun _ => decKK) (S.noiseXXKCIToDualPRF sampleExp A)) =
      (fun _ => do
        let sI ← ProbOracleComp.sample sampleExp
        let sR ← ProbOracleComp.sample sampleExp
        let eR ← ProbOracleComp.sample sampleExp
        let (eA, st₁) ← ProbOracleComp.sample (A.phase1 (sI • S.g) sR)
        let (msg₂, st₆, kES) := S.resp1FromScalar sR eA (eR • S.g)
        let msg₃ ← ProbOracleComp.sample (A.phase2 st₁ msg₂)
        match S.aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 with
        | none => return false
        | some sIPub =>
          if sIPub ≠ sI • S.g then
            return false
          else
            let st₇ := S.mixHash st₆ (S.encodeCTStatic msg₃.encStatic)
            let (_, kSE) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) st₇.chainingKey
            return (S.aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome) := by
    funext _
    simp only [NoiseXXScheme.noiseXXKCIToDualPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun msg₃ => ?_)))))
    cases S.aeadStatic.decrypt _ msg₃.encStatic _ 1
    · rfl
    · simp only [apply_ite (c.toWord _ _), OracleCodec.toWord_bind,
        OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold NoiseXXScheme.mixHash
  realize_ppt

/-- **Strict-PPT certificate for `noiseXXKCIToAEADForge`**. -/
theorem isPPTOn_noiseXXKCIToAEADForge
    (A : NoiseXXScheme.NoiseXXKCIAdversary G q CTStatic CTEmpty St₁)
    (hP1 : IsPPTOn (encProd ctx.encG ctx.encExp) (encProd ctx.encExp ctx.encSt₁)
      (fun (sI, sR) => A.phase1 sI sR))
    (hP2 : IsPPTOn (encProd ctx.encSt₁ ctx.encM2) ctx.encM3
      (fun (st₁, m₂) => A.phase2 st₁ m₂)) :
    IsPPTOn encUnit (encProd ctx.encD ctx.encE)
      (fun _ => S.noiseXXKCIToAEADForge sampleExp A) := by
  have := ctx.hSampleExp
  have := computable_noiseSmul ctx
  have := ctx.hMixHashS
  have := computable_resp1FromScalar ctx
  unfold NoiseXXScheme.noiseXXKCIToAEADForge NoiseXXScheme.mixHash
  realize_ppt

end NoiseXXCerts

/-! ### 4. Concrete odd-prime non-vacuity witness (`G = ZMod 7`, `q = 7`) -/

open scoped ENNReal NNReal

private abbrev encZMod7 : ZMod 7 ↪ List Bool :=
  encFinEnum (Fin 7)

private noncomputable def zmod7SampleExp (w : ℕ) : ProbComp (ZMod 7) :=
  (Nat.cast : ℕ → ZMod 7) <$> ProbComp.sampleModNat w 7

private theorem computable_natCast_zmod7 :
    ComputableInPolyTime (Nat.cast : ℕ → ZMod 7) encNat encZMod7 := by
  have hmod : ComputableInPolyTime (fun x : ℕ => x % 7) encNat encNat := by realize_ppt
  have hunary : ComputableInPolyTime (fun x : ℕ => x % 7) encNat encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hmod (.const 6) (fun x => by omega)
  exact ((ComputableInPolyTime.unary_finMod (by decide : 0 < 7) encZMod7).comp
    hunary).of_enc_eq fun x => congrArg encZMod7 <| Fin.ext <| by
      change ZMod.val (x : ZMod 7) = (x % 7) % 7
      rw [ZMod.val_natCast, Nat.mod_mod]

private theorem isPPTOn_zmod7SampleExp (w : ℕ) :
    IsPPTOn encUnit encZMod7 (fun _ => zmod7SampleExp w) :=
  (isPPTOn_sampleModNat (input := encUnit) (width := fun _ => w) (modulus := fun _ => 7)
    (.const w) (.const 7)).map computable_natCast_zmod7

private theorem closeTo_zmod7SampleExp (w : ℕ) :
    CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval (zmod7SampleExp w))
      (((7 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) := by
  simpa only [zmod7SampleExp, ProbComp.eval_map,
    ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    Nat.cast_ofNat] using closeTo_uniform_sampleModNat w 7

private def zmod7EffByte (x : ZMod 7) : Byte := ⟨x.val, lt_trans x.val_lt (by decide)⟩

private theorem zmod7EffByte_injective : Function.Injective zmod7EffByte := fun _ _ h =>
  ZMod.val_injective 7 (Fin.mk.inj h)

private def tls13ZMod7EffScheme :
    TLS13Scheme (ZMod 7) 7 Bool Unit Bool Bool Unit Unit Bool where
  g := 1
  earlySecret := false
  emptyHash := false
  extractDH _ z := decide (z = 1)
  extractZero k := k
  expand k _ d := xor k d
  hash bs := decide (bs.length % 2 = 1)
  digestBytes d := [if d then 1 else 0]
  digestBytes_injective a b h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  mac fk d := xor fk d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure m.isEmpty
  sigVerify _ m σ := decide (σ = m.isEmpty)
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch => [if ch.clientRandom then 1 else 0, zmod7EffByte ch.ephemeralShare]
      encodeSH := fun sh => [if sh.serverRandom then 1 else 0, zmod7EffByte sh.ephemeralShare]
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => [if k then 1 else 0]
      encodeCH_injective := fun a b h => by
        cases a
        cases b
        rename_i r₁ g₁ r₂ g₂
        simp only [List.cons.injEq, and_true] at h
        have hr : r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
        exact congrArg₂ TLS13ClientHello.mk hr (zmod7EffByte_injective h.2)
      encodeSH_injective := fun a b h => by
        cases a
        cases b
        rename_i r₁ g₁ r₂ g₂
        simp only [List.cons.injEq, and_true] at h
        have hr : r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
        exact congrArg₂ TLS13ServerHello.mk hr (zmod7EffByte_injective h.2)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

private def noiseZMod7EffScheme :
    NoiseXXScheme (ZMod 7) 7 Bool Bool (ZMod 7) Bool where
  g := 1
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.length % 2 = 1))
  hkdf2 ck dh := (xor ck (decide (dh = 1)), ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad n =>
        pt + (if k then 1 else 0) + (if ad then 2 else 0) + (if n = 1 then 4 else 0)
      decrypt := fun k ct ad n =>
        some (ct - (if k then 1 else 0) - (if ad then 2 else 0) - (if n = 1 then 4 else 0)) }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [zmod7EffByte x]
  encodeCTStatic c := [zmod7EffByte c]
  encodeCTEmpty c := [if c then 1 else 0]

private instance : Finite (TLS13ClientHello (ZMod 7) Bool) :=
  Finite.of_injective (fun c => (c.clientRandom, c.ephemeralShare)) fun a b h => by
    cases a
    cases b
    simpa using h

private instance : Finite (TLS13ServerHello (ZMod 7) Bool) :=
  Finite.of_injective (fun s => (s.serverRandom, s.ephemeralShare)) fun a b h => by
    cases a
    cases b
    simpa using h

private instance : Finite (TLS13CVTranscript (ZMod 7) Bool Unit) :=
  Finite.of_injective (fun t => (t.ch, t.sh)) fun a b h => by
    cases a
    cases b
    simpa using h

private instance : Finite (TLS13FinTranscript (ZMod 7) Bool Unit Bool) :=
  Finite.of_injective (fun t => (t.cv, t.certVerify)) fun a b h => by
    cases a
    cases b
    simpa using h

private instance : Finite (TLS13FullTranscript (ZMod 7) Bool Unit Bool Bool) :=
  Finite.of_injective (fun t => (t.fin, t.finished)) fun a b h => by
    cases a
    cases b
    simpa using h

private def tls13ZMod7Ctx (w : ℕ) :
    TLS13EncCtx tls13ZMod7EffScheme (zmod7SampleExp w) Unit Unit where
  encG := encZMod7
  encExp := encZMod7
  encR := encBool
  encAux := encUnit
  encK := encBool
  encD := encBool
  encPK := encUnit
  encSK := encUnit
  encSig := encBool
  encSt₁ := encUnit
  encSt₂ := encUnit
  hSampleExp := isPPTOn_zmod7SampleExp w
  hUnifR := isPPTOn_uniform_bool encUnit
  hUnifK := isPPTOn_uniform_bool encUnit
  hSmul2 := ComputableInPolyTime.of_finite _
  hExtractDH := ComputableInPolyTime.of_finite _
  hExtractZero := ComputableInPolyTime.of_finite _
  hExpand := ComputableInPolyTime.of_finite _
  hHsHash := ComputableInPolyTime.of_finite _
  hCVSignMsg := ComputableInPolyTime.of_finite _
  hFinHash := ComputableInPolyTime.of_finite _
  hApHash := ComputableInPolyTime.of_finite _
  hEncodeCV := ComputableInPolyTime.of_finite _
  hEncodeFin := ComputableInPolyTime.of_finite _
  hMac := ComputableInPolyTime.of_finite _
  hSigKeyGen := by realize_ppt [tls13ZMod7EffScheme]
  hSigSign := by
    have _ : ComputableInPolyTime (List.isEmpty (α := Byte)) encByteList encBool :=
      ComputableInDegree.computableInPolyTime
        (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))
    realize_ppt [tls13ZMod7EffScheme]
  hSigVerify := by
    have _ : ComputableInPolyTime (List.isEmpty (α := Byte)) encByteList encBool :=
      ComputableInDegree.computableInPolyTime
        (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))
    realize_ppt [tls13ZMod7EffScheme]

private def noiseZMod7Ctx (w : ℕ) :
    NoiseXXEncCtx noiseZMod7EffScheme (zmod7SampleExp w) Unit where
  encG := encZMod7
  encExp := encZMod7
  encK := encBool
  encD := encBool
  encS := encZMod7
  encE := encBool
  encSt₁ := encUnit
  hSampleExp := isPPTOn_zmod7SampleExp w
  hUnifK := isPPTOn_uniform_bool encUnit
  hSmul2 := ComputableInPolyTime.of_finite _
  hHkdf2 := ComputableInPolyTime.of_finite _
  hSplitOp := ComputableInPolyTime.of_finite _
  hMixHashG := ComputableInPolyTime.of_finite _
  hMixHashS := ComputableInPolyTime.of_finite _
  hMixHashE := ComputableInPolyTime.of_finite _
  hEncStatic := by
    let f : Bool × ZMod 7 × Bool × Bool → ZMod 7 := fun (k, pt, ad, b) =>
      pt + (if k then 1 else 0) + (if ad then 2 else 0) + (if b then 4 else 0)
    have hf : ComputableInPolyTime f
        (encProd encBool (encProd encZMod7 (encProd encBool encBool)))
        encZMod7 := ComputableInPolyTime.of_finite f
    have hproj : ComputableInPolyTime
        (fun (k, pt, ad, n) => (k, pt, ad, decide (n = 1)))
        (encAEADNonceIn encBool encZMod7 encBool)
        (encProd encBool (encProd encZMod7 (encProd encBool encBool))) := by
      realize_ppt
    exact (hf.comp hproj).of_enc_eq fun ⟨k, pt, ad, n⟩ => by simp [f, noiseZMod7EffScheme]
  hDecStatic := by
    let f : Bool × ZMod 7 × Bool × Bool → Option (ZMod 7) := fun (k, ct, ad, b) =>
      some (ct - (if k then 1 else 0) - (if ad then 2 else 0) - (if b then 4 else 0))
    have hf : ComputableInPolyTime f
        (encProd encBool (encProd encZMod7 (encProd encBool encBool)))
        (encOption encZMod7) := ComputableInPolyTime.of_finite f
    have hproj : ComputableInPolyTime
        (fun (k, ct, ad, n) => (k, ct, ad, decide (n = 1)))
        (encAEADNonceIn encBool encZMod7 encBool)
        (encProd encBool (encProd encZMod7 (encProd encBool encBool))) := by
      realize_ppt
    exact (hf.comp hproj).of_enc_eq fun ⟨k, ct, ad, n⟩ => by simp [f, noiseZMod7EffScheme]
  hEncEmpty := by realize_ppt [noiseZMod7EffScheme]
  hDecEmpty := by
    have heq : (fun (k, ct, ad, n) => (noiseZMod7EffScheme.aeadEmpty.decrypt k ct ad n).isSome) =
        fun (k, ct, ad, n) => decide (ct = xor k (xor (decide (n = 1)) ad)) := by
      funext ⟨k, ct, ad, n⟩
      simp only [noiseZMod7EffScheme]
      split_ifs with h <;> simp [h]
    rw [heq]
    realize_ppt

private def zmod7PairCodec : OracleCodec Unit (ZMod 7) fun _ => Bool × Bool where
  encodeQuery x := ((), encZMod7 x)
  decodeQuery req :=
    if h : req.2.length < 7 then
      if req.2 = List.replicate req.2.length true then some ⟨req.2.length, h⟩ else none
    else none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    have henc : encZMod7 x = List.replicate x.val true := encFinEnum_fin_apply (count := 7) x
    constructor
    · intro h
      split_ifs at h with hlt hrep
      · obtain rfl := Option.some.inj h
        exact Prod.ext rfl (henc.trans hrep.symm)
    · rintro ⟨_, rfl⟩
      simp only [henc, List.length_replicate, x.val_lt, ↓reduceDIte, ↓reduceIte]
      rfl
  encodeReply _ := ⟨fun p => [p.1, p.2], fun a b h => by
    cases a
    cases b
    simpa using h⟩

private def decBoolPair (w : List Bool) : Bool × Bool :=
  (w.getD 0 false, w.getD 1 false)

/-- Concrete odd-prime non-vacuity witness instantiating `TLS13EncCtx`, `NoiseXXEncCtx`,
`isPPTOn_sampleModNat`, `closeTo_uniform_sampleModNat`, `OracleCodec.toWord` +
`OracleCodec.run_functionOracle_toWord`, and both forward-secrecy headline theorems on prime-order
`G = ZMod 7`, `q = 7`, `K = Bool`. -/
private example (w : ℕ) :
    IsPPTOn (encDDHTriple (tls13ZMod7Ctx w).encG) encBool
      (fun (X, Y, Z) => tls13ZMod7EffScheme.tls13ToDDH
        ⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩
        tls13ZMod7EffScheme.tls13BindCont X Y Z) ∧
    IsPPTOn (tls13ZMod7Ctx w).encK encBool
      (tls13ZMod7EffScheme.tls13ToHsExtractKDF (zmod7SampleExp w)
        ⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩
        tls13ZMod7EffScheme.tls13BindCont) ∧
    IsPPTOn (encDDHTriple (noiseZMod7Ctx w).encG) encBool
      (fun (X, Y, Z) => noiseZMod7EffScheme.noiseXXFSToDDH (zmod7SampleExp w)
        (fun _ => pure false) false X Y Z) ∧
    IsOraclePPTOn encUnit encBool (fun _ =>
      zmod7PairCodec.toWord (fun _ => 2) (fun _ => decBoolPair)
        (noiseZMod7EffScheme.noiseXXFSToEsPRF (zmod7SampleExp w) (fun _ => pure false) false)) ∧
    (∀ oracle : ZMod 7 → ProbComp (Bool × Bool),
      ProbComp.eval ((zmod7PairCodec.toWord (fun _ => 2) (fun _ => decBoolPair)
        (noiseZMod7EffScheme.noiseXXFSToEsPRF (zmod7SampleExp w) (fun _ => pure false) false)).run
        (zmod7PairCodec.functionOracle oracle)) =
      ProbComp.eval ((noiseZMod7EffScheme.noiseXXFSToEsPRF (zmod7SampleExp w)
        (fun _ => pure false) false).run oracle)) ∧
    (∃ bound : ℝ≥0,
      Experiment.advantage
        (tls13ZMod7EffScheme.tls13FSExperiment
          ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩, fun _ _ _ => pure false⟩ false)
        (tls13ZMod7EffScheme.tls13FSExperiment
          ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩, fun _ _ _ => pure false⟩ true) ≤
        bound) ∧
    (∃ bound : ℝ≥0,
      Experiment.advantage
        (noiseZMod7EffScheme.noiseXXFSExperiment (fun _ => pure false) false)
        (noiseZMod7EffScheme.noiseXXFSExperiment (fun _ => pure false) true) ≤ bound) := by
  have hbi : Function.Bijective fun c : ZMod 7 => c • (1 : ZMod 7) :=
    ⟨fun _ _ h => by simpa using h, fun y => ⟨y, by simp⟩⟩
  refine ⟨
    isPPTOn_tls13ToDDH (tls13ZMod7Ctx w) _ (by realize_ppt) (by realize_ppt) _
      (isPPTOn_tls13BindCont (tls13ZMod7Ctx w)),
    isPPTOn_tls13ToHsExtractKDF (tls13ZMod7Ctx w) _ (by realize_ppt) (by realize_ppt) _
      (isPPTOn_tls13BindCont (tls13ZMod7Ctx w)),
    isPPTOn_noiseXXFSToDDH (noiseZMod7Ctx w) _ (by realize_ppt) false,
    isOraclePPTOn_noiseXXFSToEsPRF (noiseZMod7Ctx w) _ (by realize_ppt) false encUnit
      zmod7PairCodec (ComputableInPolyTime.of_finite _) decBoolPair
      (by realize_ppt [decBoolPair]) 2,
    fun oracle => zmod7PairCodec.run_functionOracle_toWord oracle
      (fun _ _ _ => le_rfl) (fun _ ⟨_, _⟩ => rfl) _,
    ⟨_, tls13ZMod7EffScheme.tls13_forwardSecrecy_adv_le hbi (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) _⟩,
    ⟨_, noiseZMod7EffScheme.noiseXX_forwardSecrecy_adv_le hbi (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) _⟩⟩

end Cslib.Crypto.Protocols.Handshake
