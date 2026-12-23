/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Intermediate Coupled RFC 9458 OHTTP Relay-Obliviousness Reduction and Uniform PPT Certificates

This module proves an **intermediate concrete six-hop coupled RFC 9458 Relay-Obliviousness
reduction bound** (`ohttpRelay_adv_le`) for `ohttpRelayExperiment` (defined in
`CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity`), where the response AEAD key and nonce are
derived from the HPKE Base exporter secret and `salt = enc || response_nonce` via `respKdf`
(after M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Section 4.4;
locator not verified).

The six-hop reduction composes:
1. KEM `IND-CCA` (`HPKE.kemIndCcaExperiment`) via `ohttpRelayKemRed`;
2. Phase-1 challenge-encapsulation guessing loss `2 * q₁ * γ`;
3. Combined HPKE request key-schedule + exporter KDF `PRF` (`HPKE.kdfPrfExperiment` on
   `ohttpCombinedKs`) via `ohttpRelayHpkeKdfRed`;
4. Response HKDF `PRF` keyed by the independent exporter secret on `salt = enc || response_nonce`
   (`HPKE.kdfPrfExperiment` on `respKdf`) via `ohttpRelayRespKdfRed`;
5. Request one-time AEAD `IND-CCA2` (`HPKE.aeadIndCcaExperiment`) via `ohttpRelayReqAeadRed`;
6. Response one-query AEAD `IND-CPA-AD` (`NonceCipher.cpaExperiment` via `adCPACodec`) via
   `ohttpRelayRespCpaRed`.

## Scope and model boundaries

`ohttpRelay_adv_le` is a fixed-instance concrete advantage inequality (`Experiment.advantage ...
≤ ...`) over word-level `KEM`, KDF, and `NonceCipher` abstractions (matching
`CslibFrontier/Crypto/Protocols/HPKE/BaseSecurity.lean`), not an end-to-end asymptotic `Negligible`
security theorem instantiated from named hardness assumptions in
`manual/programs-crypto-and-probability/assumptions.md` (which do not yet include asymptotic
versions of `HPKE.kemIndCcaExperiment`, pair-output `HPKE.kdfPrfExperiment`, or
`HPKE.aeadIndCcaExperiment`). Every explicit reduction carries a uniform `n : ℕ`-indexed strict-PPT
/ strict oracle-PPT certificate (`IsPPTOn` / `IsOraclePPTOn` / `IsOraclePPT` on unary `n`, with
`ComputableInPolyTime · encUnary encUnary` runtime length caps), avoiding `encUnit`-collapsed
constant clocks; `isOraclePPT_ohttpRelayRespCpaRed` directly discharges `NonceCipher.INDCPAAD`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.ohttpCombinedKs`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSampleReqAndExp`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSampleRespKN`: combined HPKE request+exporter schedule and
  independent samplers matching `HPKE.kdfPrfExperiment`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayHpkeKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayReqAeadRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayRespCpaRed`: explicit concrete reductions for all five
  cryptographic hops of RFC 9458 Relay-Obliviousness.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpRelay_adv_le`: intermediate six-hop concrete coupled
  Relay-Obliviousness reduction bound.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayHpkeKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpRelayReqAeadRed_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayReqAeadRed_guess`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayRespCpaRed`: uniform `n`-indexed strict-PPT
  and strict oracle-PPT efficiency certificates for every reduction.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.3, 4.4,
  and 8 (locator not verified).
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 5.3 and 6.1 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 9.5 and 12.7.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Combined schedule, shared lazy Phase-2 simulation, and explicit reductions -/

/-- Combined HPKE request key-schedule and exporter derivation: pairs the framed request
`(key, nonce)` tuple with `expKs ss info` to match `HPKE.kdfPrfExperiment`. -/
@[expose] def ohttpCombinedKs
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (ss info : List Bool) : List Bool × List Bool :=
  (encProd encBits encBits (reqKs ss info), expKs ss info)

/-- Independent combined sampler pairing a fresh request `(key, nonce)` with an independent
exporter secret. -/
@[expose] noncomputable def ohttpSampleReqAndExp
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool)) : ProbComp (List Bool × List Bool) := do
  let rkn ← sampleReqKN
  let es ← sampleExpSec
  return (encProd encBits encBits rkn, es)

/-- Independent response key/nonce pair sampler `sampleRespKey × sampleRespNonce`. -/
@[expose] noncomputable def ohttpSampleRespKN
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) :
    ProbComp (List Bool × List Bool) := do
  let k ← sampleRespKey
  let n ← sampleRespNonce
  return (k, n)

private structure LazyPhase2Ctx where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  ctReq : List Bool
  rknKey : List Bool
  rknNonce : List Bool
  advState : List Bool
  rn : List Bool
  ctResp : List Bool
  deriving DecidableEq

private enc_structure encLazyPhase2Ctx : LazyPhase2Ctx where
  sk : encBits, encStar : encBits, infoStar : encBits, aadStar : encBits, ctReq : encBits,
  rknKey : encBits, rknNonce : encBits, advState : encBits, rn : encBits, ctResp : encBits

/-- Local stateful Phase-2 handler used after the combined HPKE KDF-PRF hop: rejects the challenge
request, uses `ctx.(rknKey, rknNonce)` on `(enc*, info*)`, caches fresh `sampleReqKN` samples on
`q.enc = enc* ∧ q.info ≠ info*`, and falls back to `hpkeBaseOpenFn` otherwise. -/
private noncomputable def lazyPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ctx : LazyPhase2Ctx) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decHPKEBaseQuery.decode req.2
    if q == ⟨ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReq⟩ then
      pure ([], cache)
    else if q.enc == ctx.encStar then
      if q.info == ctx.infoStar then
        pure (encSilentOption encBits (aead.decrypt ctx.rknKey q.ct q.aad ctx.rknNonce), cache)
      else do
        let (raw, cache') ←
          cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleReqKN) q.info cache
        let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        return (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2), cache')
    else
      pure (hpkeBasePhase1Oracle E reqKs aead ctx.sk req, cache)

/-- Closed `ProbComp` Phase-2 execution using `lazyPhase2Handler`. -/
private noncomputable def ohttpLazyPhase2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : OHTTPRelayAdv) (ctx : LazyPhase2Ctx) : ProbComp Bool :=
  Prod.fst <$>
    ((A.guess ⟨ctx.advState, ctx.encStar, ctx.ctReq, ctx.rn, ctx.ctResp⟩).runState
      (lazyPhase2Handler E reqKs sampleReqKN aead ctx)).run []

/-- Stateless KEM-CCA oracle handler simulating `OpenBase` for `ohttpRelayKemRed`. -/
private def relayKemRedHandler
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (encStar ssChal : List Bool) (forbid : Option HPKEBaseQuery)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEBaseQuery.decode req.2
  if some q == forbid then pure []
  else if q.enc == encStar then
    let kn := reqKs ssChal q.info
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else do
    let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), q.enc)
    match (Decoder.option Decoder.bits).decode raw with
    | none => pure []
    | some ss =>
      let kn := reqKs ss q.info
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))

/-- **Explicit KEM `IND-CCA` reduction** for coupled RFC 9458 Relay-Obliviousness (hidden-bit XOR
distinguisher): embeds `ch = (pk, enc*, ss_chal)` into both request encapsulation and exporter
derivation, simulating `OpenBase` via the external KEM decapsulation oracle. -/
noncomputable def ohttpRelayKemRed
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (ssLen : ℕ)
    (A : OHTTPRelayAdv) (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let choice ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (relayKemRedHandler reqKs aead ssLen ch.ct ch.key none))
    (A.choose ch.pk)
  let guess ←
    if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
      let rkn := reqKs ch.key choice.info
      let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
      let expSec := expKs ch.key choice.info
      let rn ← ProbOracleComp.sample sampleRN
      let respKN := respKdf expSec (encProd encBits encBits (ch.ct, rn))
      let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (relayKemRedHandler reqKs aead ssLen ch.ct ch.key
            (some ⟨ch.ct, choice.info, choice.aad, ctReq⟩)))
        (A.guess ⟨choice.state, ch.ct, ctReq, rn, ctResp⟩)
    else
      pure false
  return guess ^^ b

/-- Phase-2 oracle handler for `ohttpRelayHpkeKdfRed`, forwarding `q.enc = encStar` queries to the
external combined HPKE KDF-PRF oracle. -/
private def relayHpkeKdfPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (combCap : ℕ) (sk encStar infoStar aadStar ctReq : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEBaseQuery.decode req.2
  if q == ⟨encStar, infoStar, aadStar, ctReq⟩ then pure []
  else if q.enc == encStar then do
    let raw ← List.take combCap <$> ProbOracleComp.query ((), q.info)
    let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
    pure (encSilentOption encBits (aead.decrypt rkn.1 q.ct q.aad rkn.2))
  else
    pure (hpkeBasePhase1Oracle E reqKs aead sk req)

/-- **Explicit combined HPKE KDF `PRF` reduction** for coupled RFC 9458 Relay-Obliviousness
(hidden-bit XOR distinguisher): queries the external KDF-PRF oracle at `choice.info` to obtain
both the request `(key, nonce)` and `exporter_secret`, derives response keys via `respKdf`, and
forwards Phase-2 queries on `enc*` to the same KDF-PRF oracle. -/
noncomputable def ohttpRelayHpkeKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (combCap : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  let guess ←
    if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
      let encOut ← ProbOracleComp.sample (E.encaps keys.1)
      let raw ← List.take combCap <$> ProbOracleComp.query ((), choice.info)
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
      let rn ← ProbOracleComp.sample sampleRN
      let respKN := respKdf both.2 (encProd encBits encBits (encOut.1, rn))
      let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (relayHpkeKdfPhase2Handler E reqKs aead combCap keys.2 encOut.1 choice.info choice.aad
            ctReq))
        (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩)
    else
      pure false
  return guess ^^ b

/-- **Explicit response HKDF `PRF` reduction** for coupled RFC 9458 Relay-Obliviousness (hidden-bit
XOR distinguisher): simulates request encapsulation and Phase 2 with independent `sampleReqKN` and
makes one query to the external `respKdf` PRF oracle at
`salt = encProd encBits encBits (enc*, rn*)`. -/
noncomputable def ohttpRelayRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (respKnCap : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  let guess ←
    if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
      let encOut ← ProbOracleComp.sample (E.encaps keys.1)
      let rkn ← ProbOracleComp.sample sampleReqKN
      let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
      let rn ← ProbOracleComp.sample sampleRN
      let raw ← List.take respKnCap <$>
        ProbOracleComp.query ((), encProd encBits encBits (encOut.1, rn))
      let respKN := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      ProbOracleComp.sample (ohttpLazyPhase2 E reqKs sampleReqKN aead A
        ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, choice.state, rn, ctResp⟩)
    else
      pure false
  return guess ^^ b

private structure RelayReqAeadState where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  advState : List Bool
  rn : List Bool
  ctResp : List Bool
  okResp : Bool
  deriving DecidableEq

private dec_structure encRelayReqAeadState decRelayReqAeadState : RelayReqAeadState where
  sk : Decoder.bits, encStar : Decoder.bits, infoStar : Decoder.bits, aadStar : Decoder.bits,
  advState : Decoder.bits, rn : Decoder.bits, ctResp : Decoder.bits, okResp : Decoder.bool

private noncomputable def relayReqAeadPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (st : RelayReqAeadState) (ctReq : List Bool) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  fun cache =>
    let q := decHPKEBaseQuery.decode req.2
    if q == ⟨st.encStar, st.infoStar, st.aadStar, ctReq⟩ then
      pure ([], cache)
    else if q.enc == st.encStar then
      if q.info == st.infoStar then do
        let raw ← List.take (q.ct.length + pad + 1) <$>
          ProbOracleComp.query ((), encProd encBits encBits (q.aad, q.ct))
        return (raw, cache)
      else do
        let (raw, cache') ← ProbOracleComp.sample
          (cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleReqKN) q.info
            cache)
        let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        return (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2), cache')
    else
      pure (hpkeBasePhase1Oracle E reqKs aead st.sk req, cache)

/-- **Explicit request one-time AEAD `IND-CCA2` reduction** for coupled RFC 9458
Relay-Obliviousness: embeds the AEAD challenge into the request ciphertext while sealing `resp₀`
under independent `(sampleRN, sampleRespKey, sampleRespNonce)` and lazily sampling request keys for
other `info` values in Phase 2. -/
noncomputable def ohttpRelayReqAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → List Bool → Bool) (pad : ℕ)
    (A : OHTTPRelayAdv) : AEADCCAAdv where
  choose := do
    let keys ← E.keyGen
    let choice ← (A.choose keys.1).run fun req =>
      pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
    let encOut ← E.encaps keys.1
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey choice.resp₀ [] respNonce
    return ⟨choice.req₀, choice.req₁, choice.aad,
      encRelayReqAeadState ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state, rn, ctResp,
        validResp choice.resp₀ choice.resp₁⟩⟩
  guess state ctReq := do
    let st := decRelayReqAeadState.decode state
    if st.okResp then
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (relayReqAeadPhase2Handler E reqKs sampleReqKN aead pad st ctReq))
        (A.guess ⟨st.advState, st.encStar, ctReq, st.rn, st.ctResp⟩)).run []
      return res.1
    else
      return false

/-- **Explicit 1-query response AEAD `IND-CPA-AD` reduction** for coupled RFC 9458
Relay-Obliviousness (adapted via `NonceCipher.adCPACodec`): encrypts `choice.req₁` under
independent `sampleReqKN`, submits `(choice.resp₀, choice.resp₁, [], respNonce)` to the response
AEAD CPA oracle, and runs `ohttpLazyPhase2`. -/
noncomputable def ohttpRelayRespCpaRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (ctPad : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← ProbOracleComp.sample (E.encaps keys.1)
    let rkn ← ProbOracleComp.sample sampleReqKN
    let ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
    let rn ← ProbOracleComp.sample sampleRN
    let respNonce ← ProbOracleComp.sample sampleRespNonce
    let raw ← List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1) <$>
      ProbOracleComp.query
        ((), delimit choice.resp₀ ++ delimit choice.resp₁ ++ delimit [] ++ respNonce)
    match (Decoder.option Decoder.bits).decode raw with
    | none => return false
    | some ctResp =>
      ProbOracleComp.sample (ohttpLazyPhase2 E reqKs sampleReqKN aead A
        ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, choice.state, rn, ctResp⟩)
  else
    return false

/-! ### 2. Intermediate hybrids and per-hop distribution equations -/

private def relayH1Phase1Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk encStar ssRand : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decHPKEBaseQuery.decode req.2
  if q.enc == encStar then
    let kn := reqKs ssRand q.info
    encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
  else
    hpkeBasePhase1Oracle E reqKs aead sk req

private noncomputable def relayH1Phase2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) (sk encStar ssRand : List Bool)
    (choice : OHTTPRelayChoice) : Experiment := do
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let rkn := reqKs ssRand choice.info
    let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
    let expSec := expKs ssRand choice.info
    let rn ← sampleRN
    let respKN := respKdf expSec (encProd encBits encBits (encStar, rn))
    let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
    (A.guess ⟨choice.state, encStar, ctReq, rn, ctResp⟩).run fun req =>
      let q := decHPKEBaseQuery.decode req.2
      if q == ⟨encStar, choice.info, choice.aad, ctReq⟩ then pure []
      else pure (relayH1Phase1Oracle E reqKs aead sk encStar ssRand req)
  else
    return false

private noncomputable def relayH1All
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let ssRand ← sampleSS
  let encOut ← E.encaps keys.1
  let choice ← (A.choose keys.1).run fun req =>
    pure (relayH1Phase1Oracle E reqKs aead keys.2 encOut.1 ssRand req)
  relayH1Phase2 E reqKs expKs respKdf aead sampleRN validReq validResp A b keys.2 encOut.1 ssRand
    choice

private noncomputable def relayH1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let ssRand ← sampleSS
  let encOut ← E.encaps keys.1
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  relayH1Phase2 E reqKs expKs respKdf aead sampleRN validReq validResp A b keys.2 encOut.1 ssRand
    choice

private noncomputable def relayH2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn ← sampleReqKN
    let expSec ← sampleExpSec
    let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
    let rn ← sampleRN
    let respKN := respKdf expSec (encProd encBits encBits (encOut.1, rn))
    let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
    ohttpLazyPhase2 E reqKs sampleReqKN aead A
      ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, choice.state, rn, ctResp⟩
  else
    return false

private noncomputable def relayH3
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (bReq bResp : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn ← sampleReqKN
    let ctReq := aead.encrypt rkn.1 (if bReq then choice.req₁ else choice.req₀) choice.aad rkn.2
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey (if bResp then choice.resp₁ else choice.resp₀) [] respNonce
    ohttpLazyPhase2 E reqKs sampleReqKN aead A
      ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, choice.state, rn, ctResp⟩
  else
    return false

private theorem eval_relayKemRedHandler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (sk encStar ssChal : List Bool) (forbid : Option HPKEBaseQuery) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun r =>
        if r.2 == encStar then PMF.pure []
        else PMF.pure (encSilentOption encBits (E.decaps sk r.2)))
      (relayKemRedHandler reqKs aead ssLen encStar ssChal forbid req) =
    PMF.pure
      (if some (decHPKEBaseQuery.decode req.2) == forbid then []
       else relayH1Phase1Oracle E reqKs aead sk encStar ssChal req) := by
  dsimp only [relayKemRedHandler, relayH1Phase1Oracle]
  set q := decHPKEBaseQuery.decode req.2
  split_ifs with hforb henc
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · simp only [runWith_norm, pmf_norm, henc, Bool.false_eq_true, ↓reduceIte,
      take_encSilentOption_of_le encBits (hSSLen sk q.enc),
      (Decoder.option Decoder.bits).decode_enc]
    cases hdec : E.decaps sk q.enc <;>
      simp [hpkeBasePhase1Oracle, hpkeBaseOpenFn, q, hdec, OracleComp.evalWith_pure]

private theorem eval_relayKemRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (kemIndCcaExperiment E sampleSS
        (ohttpRelayKemRed reqKs expKs respKdf aead sampleRN validReq validResp ssLen A) bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then
            relayH1All E sampleSS reqKs expKs respKdf aead sampleRN validReq validResp A b
          else
            ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A b)).map
          fun g => g ^^ b := by
  cases bit <;>
    simp only [kemIndCcaExperiment, ohttpRelayKemRed, relayH1All, ohttpRelayExperiment,
      relayH1Phase2, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  · pmf_swap with b
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    have hite : ∀ {α β : Type} (p : PMF α) (c : Bool) (f : α → PMF β) (d : PMF β),
        (if c then p.bind f else d) = p.bind fun a => if c then f a else d := by
      intro _ _ p c f d; cases c <;> simp [PMF.bind_const]
    conv_rhs => simp only [hite, PMF.map_bind]
    rw [PMF.bind_comm (OracleComp.evalWith _ (A.choose keys.1))]
    refine PMF.bind_congr_on_support _ _ _ fun encOut henc => ?_
    have hEq (req : Unit × List Bool) :
        relayH1Phase1Oracle E reqKs aead keys.2 encOut.1 encOut.2 req =
          hpkeBasePhase1Oracle E reqKs aead keys.2 req := by
      dsimp only [relayH1Phase1Oracle]
      split_ifs with hq
      · simp [eq_of_beq hq, hpkeBasePhase1Oracle, hpkeBaseOpenFn, hCorr keys hkeys encOut henc]
      · rfl
    congr 1
    · congr 2
      funext req
      rw [eval_relayKemRedHandler E reqKs aead hSSLen, ← hEq req]
      rfl
    · funext choice
      cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
      · simp [PMF.map]
      · simp only [↓reduceIte, PMF.map]
        refine congrArg (PMF.bind _) (funext fun rn => ?_)
        congr 1
        congr 2
        funext req
        rw [eval_relayKemRedHandler E reqKs aead hSSLen]
        simp [hpkeBasePhase2Oracle, hpkeBasePhase1Oracle, hEq]
  · pmf_swap with b keys ssRand encOut
    congr 1
    · congr 2
      funext req
      rw [eval_relayKemRedHandler E reqKs aead hSSLen]
      rfl
    · funext choice
      cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
      · simp [PMF.map]
      · simp only [↓reduceIte, PMF.map, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun rn => ?_)
        congr 1
        congr 2
        funext req
        rw [eval_relayKemRedHandler E reqKs aead hSSLen]
        simp [apply_ite PMF.pure]

private theorem advantage_relayH1All_relayH1_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) {q₁ : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (b : Bool) :
    Experiment.advantage
        (relayH1All E sampleSS reqKs expKs respKdf aead sampleRN validReq validResp A b)
        (relayH1 E sampleSS reqKs expKs respKdf aead sampleRN validReq validResp A b) ≤
      (q₁ : ℝ≥0) * γ := by
  simp only [Experiment.advantage, relayH1All, relayH1, ProbComp.eval_bind]
  peel_binds keys ssRand
  have hbad (req : Unit × List Bool) :
      (∑' encOut : List Bool × List Bool,
        (ProbComp.eval (E.encaps keys.1)) encOut *
          if decide ((decHPKEBaseQuery.decode req.2).enc = encOut.1) then (1 : ENNReal) else 0) ≤
        (γ : ENNReal) := by
    rw [← Probability.PMF.map_apply_true]
    ennreal_to_real
    simpa only [ProbComp.eval_map, eq_comm] using
      hEncGuess keys keys_mem (decHPKEBaseQuery.decode req.2).enc
  have hrun := Game.run_bind_le_of_stateless (ProbComp.eval (E.encaps keys.1))
    (fun encOut => relayH1Phase1Oracle E reqKs aead keys.2 encOut.1 ssRand)
    (hpkeBasePhase1Oracle E reqKs aead keys.2)
    (fun encOut req => decide ((decHPKEBaseQuery.decode req.2).enc = encOut.1))
    (fun encOut choice =>
      ProbComp.eval (relayH1Phase2 E reqKs expKs respKdf aead sampleRN validReq validResp A b
        keys.2 encOut.1 ssRand choice))
    (hQ₁ keys.1)
    (fun encOut req hfalse => by
      simp [relayH1Phase1Oracle, beq_eq_false_iff_ne.mpr (by simpa using hfalse)])
    hbad true
  have hadv := Game.advantage_le_of_apply_le (by finiteness) hrun.1 hrun.2
  ennreal_to_real at hadv
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hadv)

/-- Strip the challenge `infoStar` entry and project away the unused exporter secret component from
each combined HPKE KDF cache entry. -/
private def stripExpCache (infoStar : List Bool) (c : List (List Bool × List Bool)) :
    List (List Bool × List Bool) :=
  (c.filter fun e => e.1 != infoStar).map fun e =>
    (e.1, ((Decoder.pair Decoder.bits Decoder.bits).decode e.2).1)

private theorem stripExpCache_cons_of_ne {infoStar k w : List Bool} (hne : k ≠ infoStar)
    (c : List (List Bool × List Bool)) :
    stripExpCache infoStar ((k, w) :: c) =
      (k, ((Decoder.pair Decoder.bits Decoder.bits).decode w).1) :: stripExpCache infoStar c := by
  have hb : (k != infoStar) = true := by simp [bne_iff_ne, hne]
  simp [stripExpCache, hb]

private theorem lookup_stripExpCache {infoStar q : List Bool} (hne : q ≠ infoStar)
    (c : List (List Bool × List Bool)) :
    (stripExpCache infoStar c).lookup q =
      (c.lookup q).map fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = infoStar
    · have hb : (hd.1 != infoStar) = false := by simp [h1]
      have hq : (q == hd.1) = false := beq_eq_false_iff_ne.mpr (h1 ▸ hne)
      simp only [stripExpCache, List.filter_cons, hb, List.lookup, hq]
      exact ih
    · rw [show hd = (hd.1, hd.2) from rfl, stripExpCache_cons_of_ne h1]
      simp only [List.lookup]
      by_cases h2 : q == hd.1
      · simp [h2]
      · simp only [h2]
        exact ih

private theorem hpkeKdfPhase2_cache_inv
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {reqKs : List Bool → List Bool → List Bool × List Bool}
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {combCap : ℕ}
    (hCombSupp : ∀ rkn ∈ (ProbComp.eval sampleReqKN).support,
      ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (encProd encBits encBits rkn, es)).length ≤ combCap)
    {sk encStar infoStar aadStar ctReq wStar : List Bool}
    (req : Unit × List Bool) (c : List (List Bool × List Bool))
    (hinv : (∀ e ∈ c, e.2.length ≤ combCap) ∧ c.lookup infoStar = some wStar)
    (a : List Bool) (c' : List (List Bool × List Bool))
    (hmem : (a, c') ∈ (ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec))
        r.2 s)
      (relayHpkeKdfPhase2Handler E reqKs aead combCap sk encStar infoStar aadStar ctReq req)
      c).support) :
    (∀ e ∈ c', e.2.length ≤ combCap) ∧ c'.lookup infoStar = some wStar := by
  dsimp only [relayHpkeKdfPhase2Handler] at hmem
  split_ifs at hmem with h1 h2 <;> simp only [runWith_norm, pmf_norm] at hmem
  · supp_cases hmem
    exact hinv
  · simp only [cachedDistOracle, ↓reduceIte, Cslib.memoize, ohttpSampleReqAndExp,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm] at hmem
    cases hlook : c.lookup (decHPKEBaseQuery.decode req.2).info with
    | some w =>
      simp only [hlook, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      have hne : (decHPKEBaseQuery.decode req.2).info ≠ infoStar := fun heq => by
        simp [heq, hinv.2] at hlook
      simp only [hlook, pmf_norm] at hmem
      supp_cases hmem with ⟨rkn', hrkn', es', hes', _, rfl⟩
      exact ⟨List.forall_mem_cons.mpr ⟨hCombSupp rkn' hrkn' es' hes', hinv.1⟩, by
        simp [List.lookup, beq_eq_false_iff_ne.mpr hne.symm, hinv.2]⟩
  · supp_cases hmem
    exact hinv

private theorem hpkeKdfPhase2_bisim
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {reqKs : List Bool → List Bool → List Bool × List Bool}
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {combCap : ℕ}
    (hCombSupp : ∀ rkn ∈ (ProbComp.eval sampleReqKN).support,
      ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (encProd encBits encBits rkn, es)).length ≤ combCap)
    {sk encStar infoStar aadStar ctReq advState rn ctResp esStar : List Bool}
    {rknStar : List Bool × List Bool}
    (htakeStar : List.take combCap
        (encProd encBits encBits (encProd encBits encBits rknStar, esStar)) =
      encProd encBits encBits (encProd encBits encBits rknStar, esStar))
    (req : Unit × List Bool) (c : List (List Bool × List Bool))
    (hinv : (∀ e ∈ c, e.2.length ≤ combCap) ∧
      c.lookup infoStar =
        some (encProd encBits encBits (encProd encBits encBits rknStar, esStar))) :
    (ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec))
        r.2 s)
      (relayHpkeKdfPhase2Handler E reqKs aead combCap sk encStar infoStar aadStar ctReq req)
      c).map (fun p => (p.1, stripExpCache infoStar p.2)) =
    ProbComp.eval (lazyPhase2Handler E reqKs sampleReqKN aead
      ⟨sk, encStar, infoStar, aadStar, ctReq, rknStar.1, rknStar.2, advState, rn, ctResp⟩
      req (stripExpCache infoStar c)) := by
  dsimp only [relayHpkeKdfPhase2Handler, lazyPhase2Handler]
  rcases hq : decHPKEBaseQuery.decode req.2 with ⟨qe, qi, qa, qc⟩
  dsimp only
  split_ifs with h1 h2 h3
  · simp [runWith_norm, pmf_norm]
  · simp only [runWith_norm, cachedDistOracle, ↓reduceIte, Cslib.memoize, eq_of_beq h3, hinv.2,
      htakeStar, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, pmf_norm]
  · have hne : qi ≠ infoStar := fun h => h3 (beq_iff_eq.mpr h)
    simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      ohttpSampleReqAndExp, lookup_stripExpCache hne, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
    cases hcl : c.lookup qi with
    | some w =>
      have hlen := hinv.1 _ (List.mem_of_lookup_eq_some hcl)
      simp [List.take_of_length_le hlen]
    | none =>
      simp only [Option.map_none, pmf_norm, stripExpCache_cons_of_ne hne]
      refine PMF.bind_congr_on_support _ _ _ fun rkn' hrkn' => ?_
      rw [PMF.bind_congr_on_support _ _ (fun _ =>
        PMF.pure (encSilentOption encBits (aead.decrypt rkn'.1 qc qa rkn'.2),
          (qi, encProd encBits encBits rkn') :: stripExpCache infoStar c)) fun es' hes' => by
        rw [List.take_of_length_le (hCombSupp rkn' hrkn' es' hes')]
        simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc], PMF.bind_const]
      simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · simp [runWith_norm, pmf_norm]

private theorem eval_relayHpkeKdf
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validReq validResp : List Bool → List Bool → Bool)
    {combCap : ℕ}
    (hCombCap : ∀ ss info,
      (encProd encBits encBits (ohttpCombinedKs reqKs expKs ss info)).length ≤ combCap)
    (hCombSupp : ∀ rkn ∈ (ProbComp.eval sampleReqKN).support,
      ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (encProd encBits encBits rkn, es)).length ≤ combCap)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment (ohttpCombinedKs reqKs expKs) sampleSS
        (ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        (ohttpRelayHpkeKdfRed E reqKs respKdf aead sampleRN validReq validResp combCap A) bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then
            relayH2 E reqKs sampleReqKN sampleExpSec respKdf aead sampleRN validReq validResp A b
          else
            relayH1 E sampleSS reqKs expKs respKdf aead sampleRN validReq validResp A b)).map
          fun g => g ^^ b := by
  cases bit
  · simp only [kdfPrfExperiment, ohttpRelayHpkeKdfRed, relayH1, relayH1Phase2, relayH1Phase1Oracle,
      ohttpCombinedKs, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval, runWith_norm, pmf_norm]
    pmf_swap with b keys ss choice
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [PMF.bind_const, PMF.map]
    · simp only [↓reduceIte, runWith_norm, pmf_norm]
      have htake (info : List Bool) := List.take_of_length_le (hCombCap ss info)
      simp only [ohttpCombinedKs] at htake
      simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      peel_binds encOut rn
      congr 1
      congr 2
      funext req
      dsimp only [relayHpkeKdfPhase2Handler]
      split_ifs <;> simp only [runWith_norm, pmf_norm, htake,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hpkeBasePhase1Oracle]
  · simp only [kdfPrfExperiment, ohttpRelayHpkeKdfRed, relayH2, ohttpLazyPhase2, ↓reduceIte,
      ProbOracleComp.eval_runState, eval_cachedSamplerOracle, ProbComp.eval_uniform,
      ohttpSampleReqAndExp, runWith_norm, pmf_norm]
    pmf_swap with b keys choice
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [runWith_norm]
    · simp only [↓reduceIte, runWith_norm, cachedDistOracle, Cslib.memoize, List.lookup_nil,
        pmf_norm]
      peel_binds encOut rknStar esStar
      have htakeStar := List.take_of_length_le (hCombSupp rknStar rknStar_mem esStar esStar_mem)
      simp only [htakeStar, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      let wStar := encProd encBits encBits (encProd encBits encBits rknStar, esStar)
      peel_binds rn
      set ctReq := aead.encrypt rknStar.1
        (if b then choice.req₁ else choice.req₀) choice.aad rknStar.2
      set respKN := respKdf esStar (encProd encBits encBits (encOut.1, rn))
      set ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      let ctx : LazyPhase2Ctx :=
        ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rknStar.1, rknStar.2,
          choice.state, rn, ctResp⟩
      have hbisim := ProbOracleComp.runWith_map_fst_of_invariant _
        (fun req c => ProbComp.eval (lazyPhase2Handler E reqKs sampleReqKN aead ctx req c))
        (stripExpCache choice.info)
        (fun c => (∀ e ∈ c, e.2.length ≤ combCap) ∧ c.lookup choice.info = some wStar)
        (hpkeKdfPhase2_cache_inv hCombSupp)
        (hpkeKdfPhase2_bisim hCombSupp htakeStar)
        (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩) [(choice.info, wStar)]
        ⟨fun e he => by
          rw [List.mem_singleton.mp he]
          exact hCombSupp rknStar rknStar_mem esStar esStar_mem, by simp⟩
      have hstrip : stripExpCache choice.info [(choice.info, wStar)] = [] := by
        simp [stripExpCache]
      rw [hstrip] at hbisim
      simpa only [ProbOracleComp.eval_runState, cachedDistOracle, Cslib.memoize,
        ohttpSampleReqAndExp, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ↓reduceIte,
        PMF.map, Function.comp_def, pmf_norm] using congrArg (PMF.map fun g => g ^^ b) hbisim

private theorem eval_relayRespKdf
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) {respKnCap : ℕ}
    (hRespKnCap : ∀ es salt, (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
        (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpRelayRespKdfRed E reqKs sampleReqKN aead sampleRN validReq validResp respKnCap A)
        bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then
            relayH3 E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
              validReq validResp A b b
          else
            relayH2 E reqKs sampleReqKN sampleExpSec respKdf aead sampleRN
              validReq validResp A b)).map fun g => g ^^ b := by
  cases bit
  · simp only [kdfPrfExperiment, ohttpRelayRespKdfRed, relayH2, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_uniform, runWith_norm, pmf_norm]
    pmf_swap with b keys choice
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [PMF.bind_const, PMF.map]
    · simp only [↓reduceIte, runWith_norm, pmf_norm]
      pmf_swap with encOut rkn es rn
      have htake := List.take_of_length_le (hRespKnCap es (encProd encBits encBits (encOut.1, rn)))
      simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, PMF.map,
        Function.comp_def]
  · simp only [kdfPrfExperiment, ohttpRelayRespKdfRed, relayH3, ohttpSampleRespKN, ↓reduceIte,
      ProbOracleComp.eval_runState, eval_cachedSamplerOracle, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    pmf_swap with b keys choice
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [PMF.map]
    · simp only [↓reduceIte, runWith_norm, cachedDistOracle, Cslib.memoize, List.lookup_nil,
        pmf_norm]
      refine congrArg (PMF.bind _) (funext fun encOut =>
        congrArg (PMF.bind _) (funext fun rkn =>
          congrArg (PMF.bind _) (funext fun rn =>
            PMF.bind_congr_on_support _ _ _ fun k hk =>
              PMF.bind_congr_on_support _ _ _ fun n hn => ?_)))
      have htake := List.take_of_length_le (hRespKnSupp k hk n hn)
      simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, PMF.map,
        Function.comp_def]

private theorem eval_relayReqAead
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (aeadIndCcaExperiment aead sampleReqKN validReq
        (ohttpRelayReqAeadRed E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
          validResp pad A) bit) =
      ProbComp.eval (relayH3 E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
        validReq validResp A bit false) := by
  simp only [aeadIndCcaExperiment, ohttpRelayReqAeadRed, relayH3, ohttpLazyPhase2,
    decRelayReqAeadState.decode_enc, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap with keys choice
  cases hvr : validReq choice.req₀ choice.req₁ <;> cases hvs : validResp choice.resp₀ choice.resp₁
  · simp [PMF.bind_const]
  · simp [PMF.bind_const]
  · simp [PMF.bind_const]
  · simp only [↓reduceIte, Bool.and_true, runWith_norm, pmf_norm]
    pmf_swap with encOut rkn rn respKey respNonce
    set ctReq := aead.encrypt rkn.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn.2
    set ctResp := aead.encrypt respKey choice.resp₀ [] respNonce
    have hstep (req : Unit × List Bool) (cache : List (List Bool × List Bool)) :
        (ProbOracleComp.runWith
          (fun r (s : Unit) => PMF.pure
            ((let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
              if p == (choice.aad, ctReq) then []
              else encSilentOption encBits (aead.decrypt rkn.1 p.2 p.1 rkn.2)), s))
          (relayReqAeadPhase2Handler E reqKs sampleReqKN aead pad
            ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state, rn, ctResp, true⟩
            ctReq req cache) ()).map (fun z => (z.1.1, z.1.2)) =
        ProbComp.eval (lazyPhase2Handler E reqKs sampleReqKN aead
          ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, choice.state, rn,
            ctResp⟩ req cache) := by
      dsimp only [relayReqAeadPhase2Handler, lazyPhase2Handler]
      rcases hq : decHPKEBaseQuery.decode req.2 with ⟨qe, qi, qa, qc⟩
      dsimp only
      split_ifs with h1 h2 h3
      · simp [runWith_norm]
      · have hne : ((qa, qc) == (choice.aad, ctReq)) = false :=
          beq_eq_false_iff_ne.mpr fun hp => h1 (by cases hp; simp [eq_of_beq h2, eq_of_beq h3])
        simp only [runWith_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hne,
          Bool.false_eq_true, ↓reduceIte,
          take_encSilentOption_of_le encBits (hPtLen rkn.1 qc qa rkn.2), pmf_norm]
      · simp [runWith_norm, pmf_norm]
      · simp [runWith_norm]
    have hbisim := ProbOracleComp.runWith_map_fst_of_invariant
      (fun req cache => (ProbOracleComp.runWith
        (fun r (s : Unit) => PMF.pure
          ((let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
            if p == (choice.aad, ctReq) then []
            else encSilentOption encBits (aead.decrypt rkn.1 p.2 p.1 rkn.2)), s))
        (relayReqAeadPhase2Handler E reqKs sampleReqKN aead pad
          ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state, rn, ctResp, true⟩
          ctReq req cache) ()).map fun z => (z.1.1, z.1.2))
      (fun req cache => ProbComp.eval (lazyPhase2Handler E reqKs sampleReqKN aead
        ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, choice.state, rn,
          ctResp⟩ req cache))
      id (fun _ => True)
      (fun _ _ _ _ _ _ => trivial)
      (fun req cache _ => by
        change (PMF.map id _) = _
        rw [PMF.map_id]
        exact hstep req cache)
      (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩) [] trivial
    change _ = (ProbComp.eval (((A.guess _).runState _).run [])).bind _
    rw [ProbOracleComp.eval_runState]
    simpa only [ProbOracleComp.runWith_pure_state, StateT.run, PMF.map, Function.comp_def,
      Prod.mk.eta, id_eq, pmf_norm] using hbisim

private theorem eval_relayRespCpa
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool)
    (validRN : List Bool → Bool) {ctPad : ℕ}
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRN n = true)
    (hCtPad : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ m n,
      (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (aead.cpaExperiment sampleRespKey validResp validRN
        (adCPACodec.adapt (ohttpRelayRespCpaRed E reqKs sampleReqKN aead sampleRN sampleRespNonce
          validReq validResp ctPad A)) bit) =
      ProbComp.eval (relayH3 E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
        validReq validResp A true bit) := by
  rw [NonceCipher.eval_cpaExperiment]
  simp_rw [adCPACodec.runWith_adapt]
  cases bit <;>
    simp only [ohttpRelayRespCpaRed, relayH3, Bool.false_eq_true, ↓reduceIte, runWith_norm,
      pmf_norm] <;>
    (pmf_swap with keys choice;
     cases hvr : validReq choice.req₀ choice.req₁ <;>
       cases hvs : validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, pmf_norm, PMF.map, PMF.bind_const];
     peel_binds respKey encOut rkn rn respNonce;
     have hdecQ : adCPACodec.decodeQuery
         ((), delimit choice.resp₀ ++ delimit choice.resp₁ ++ delimit [] ++ respNonce) =
         some (⟨choice.resp₀, choice.resp₁⟩, [], respNonce) := by
       rw [adCPACodec.decodeQuery_eq_some_iff]
       rfl
     rw [adCPACodec.functionOracle_stateT_of_some _ hdecQ]
     have htake0 : List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1)
         (encSilentOption encBits (some (aead.encrypt respKey choice.resp₀ [] respNonce))) =
         encSilentOption encBits (some (aead.encrypt respKey choice.resp₀ [] respNonce)) :=
       take_encSilentOption_of_le encBits (fun _ h => by
         cases h
         exact (hCtPad respKey respKey_mem choice.resp₀ respNonce).trans
           (Nat.add_le_add_right (Nat.le_max_left _ _) _))
     have htake1 : List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1)
         (encSilentOption encBits (some (aead.encrypt respKey choice.resp₁ [] respNonce))) =
         encSilentOption encBits (some (aead.encrypt respKey choice.resp₁ [] respNonce)) :=
       take_encSilentOption_of_le encBits (fun _ h => by
         cases h
         exact (hCtPad respKey respKey_mem choice.resp₁ respNonce).trans
           (Nat.add_le_add_right (Nat.le_max_right _ _) _))
     simp only [NonceCipher.cpaOracle, hvs, hRNValid respNonce respNonce_mem, List.not_mem_nil,
       not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, MessagePair.select,
       Bool.cond_false, Bool.cond_true, adCPACodec, pmf_norm, htake0, htake1,
       (Decoder.option Decoder.bits).decode_enc, runWith_norm, Bool.true_and])

/-- **Intermediate six-hop concrete coupled OHTTP Relay-Obliviousness reduction:** bounds the
distinguishing advantage of any adaptive active Relay adversary `A` (with Phase-1/Phase-2 Gateway
`OpenBase` decryption oracles) against `ohttpRelayExperiment` at a fixed instance (step after
RFC 9458 Section 4.4; not an asymptotic `Negligible` theorem) by:
1. `2 * Adv_KEM-CCA(ohttpRelayKemRed)`
2. `+ 2 * q₁ * γ` (Phase-1 challenge encapsulation guessing loss)
3. `+ 2 * Adv_KDF-PRF(ohttpRelayHpkeKdfRed)` (HPKE request key-schedule + exporter PRF)
4. `+ 2 * Adv_KDF-PRF(ohttpRelayRespKdfRed)` (response HKDF PRF on `salt = enc || response_nonce`)
5. `+ Adv_AEAD-CCA(ohttpRelayReqAeadRed)` (request one-time AEAD `IND-CCA2`)
6. `+ Adv_AEAD-CPA(ohttpRelayRespCpaRed)` (response 1-query AEAD `IND-CPA-AD`). -/
theorem ohttpRelay_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (validRespNonce : List Bool → Bool)
    (A : OHTTPRelayAdv) {q₁ ssLen combCap respKnCap pad ctPad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hCombCap : ∀ ss info,
      (encProd encBits encBits (ohttpCombinedKs reqKs expKs ss info)).length ≤ combCap)
    (hCombSupp : ∀ rkn ∈ (ProbComp.eval sampleReqKN).support,
      ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (encProd encBits encBits rkn, es)).length ≤ combCap)
    (hRespKnCap : ∀ es salt, (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtPad : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ m n,
      (aead.encrypt k m [] n).length ≤ m.length + ctPad) :
    Experiment.advantage
        (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A false)
        (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS
            (ohttpRelayKemRed reqKs expKs respKdf aead sampleRN validReq validResp ssLen A) false)
          (kemIndCcaExperiment E sampleSS
            (ohttpRelayKemRed reqKs expKs respKdf aead sampleRN validReq validResp ssLen A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment (ohttpCombinedKs reqKs expKs) sampleSS
            (ohttpSampleReqAndExp sampleReqKN sampleExpSec)
            (ohttpRelayHpkeKdfRed E reqKs respKdf aead sampleRN validReq validResp combCap A) false)
          (kdfPrfExperiment (ohttpCombinedKs reqKs expKs) sampleSS
            (ohttpSampleReqAndExp sampleReqKN sampleExpSec)
            (ohttpRelayHpkeKdfRed E reqKs respKdf aead sampleRN validReq validResp combCap A) true) +
        2 * Experiment.advantage
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpRelayRespKdfRed E reqKs sampleReqKN aead sampleRN validReq validResp respKnCap A)
            false)
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpRelayRespKdfRed E reqKs sampleReqKN aead sampleRN validReq validResp respKnCap A)
            true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleReqKN validReq
            (ohttpRelayReqAeadRed E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
              validResp pad A) false)
          (aeadIndCcaExperiment aead sampleReqKN validReq
            (ohttpRelayReqAeadRed E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
              validResp pad A) true) +
        Experiment.advantage
          (aead.cpaExperiment sampleRespKey validResp validRespNonce
            (adCPACodec.adapt (ohttpRelayRespCpaRed E reqKs sampleReqKN aead sampleRN
              sampleRespNonce validReq validResp ctPad A)) false)
          (aead.cpaExperiment sampleRespKey validResp validRespNonce
            (adCPACodec.adapt (ohttpRelayRespCpaRed E reqKs sampleReqKN aead sampleRN
              sampleRespNonce validReq validResp ctPad A)) true) := by
  let gReal b := ProbComp.eval
    (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A b)
  let gH1All b := ProbComp.eval
    (relayH1All E sampleSS reqKs expKs respKdf aead sampleRN validReq validResp A b)
  let gH1 b := ProbComp.eval
    (relayH1 E sampleSS reqKs expKs respKdf aead sampleRN validReq validResp A b)
  let gH2 b := ProbComp.eval
    (relayH2 E reqKs sampleReqKN sampleExpSec respKdf aead sampleRN validReq validResp A b)
  let gH3 b₁ b₂ := ProbComp.eval
    (relayH3 E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
      validReq validResp A b₁ b₂)
  have hHop15 : Game.advantage (gH1All false) (gH1All true) ≤
      2 * (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) := by
    refine le_trans ?_ (le_of_eq (by ring :
      (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) + (q₁ : ℝ≥0) * γ = _))
    game_trans [gH1 false, gH1 true] using
      [advantage_relayH1All_relayH1_le E sampleSS reqKs expKs respKdf aead sampleRN
          validReq validResp A hQ₁ hEncGuess false,
        le_rfl,
        advantage_relayH1All_relayH1_le E sampleSS reqKs expKs respKdf aead sampleRN
          validReq validResp A hQ₁ hEncGuess true]
  have hHop3 : Game.advantage (gH3 false false) (gH3 true true) ≤
      Game.advantage (gH3 false false) (gH3 true false) +
      Game.advantage (gH3 true false) (gH3 true true) := by
    game_trans [gH3 true false] using [le_rfl, le_rfl]
  simp only [Experiment.advantage,
    eval_relayKemRed E hCorr sampleSS reqKs expKs respKdf aead sampleRN validReq validResp
      hSSLen A false,
    eval_relayKemRed E hCorr sampleSS reqKs expKs respKdf aead sampleRN validReq validResp
      hSSLen A true,
    eval_relayHpkeKdf E sampleSS reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
      validReq validResp hCombCap hCombSupp A false,
    eval_relayHpkeKdf E sampleSS reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
      validReq validResp hCombCap hCombSupp A true,
    eval_relayRespKdf E reqKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce validReq validResp hRespKnCap hRespKnSupp A false,
    eval_relayRespKdf E reqKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce validReq validResp hRespKnCap hRespKnSupp A true,
    eval_relayReqAead E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
      validReq validResp hPtLen A false,
    eval_relayReqAead E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
      validReq validResp hPtLen A true,
    eval_relayRespCpa E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
      validReq validResp validRespNonce hRNValid hCtPad A false,
    eval_relayRespCpa E reqKs sampleReqKN aead sampleRN sampleRespKey sampleRespNonce
      validReq validResp validRespNonce hRNValid hCtPad A true,
    Bool.false_eq_true, ↓reduceIte]
  simpa only [add_assoc] using (Game.advantage_le_two_mul_uniform_bool_xor gReal gH1All).trans
    (add_le_add le_rfl (hHop15.trans (add_le_add le_rfl
      ((Game.advantage_le_two_mul_uniform_bool_xor gH1 gH2).trans
        (add_le_add le_rfl ((Game.advantage_le_two_mul_uniform_bool_xor gH2
          (fun b => gH3 b b)).trans (add_le_add le_rfl hHop3)))))))

/-! ### 3. Uniform `n`-indexed strict-PPT and strict oracle-PPT certificates -/

private theorem isPPTOn_relayPhase1
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsPPTOn encKeyPairInput encOHTTPRelayChoice
      (fun p => ((A p.1).choose p.2.1).run fun req =>
        pure (hpkeBasePhase1Oracle (E p.1) (reqKs p.1) (aead p.1) p.2.2 req)) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hReqKs hDec
  exact hChoose.on.isPPTOn_run (operationEncoding := encUnit)
    (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.1)) (by realize_ppt)
    (hO1.comp (g := fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
      ((p.1.1, p.1.2.2), p.2)) (by realize_ppt)).isPPTOn

private theorem cachedReqKNCache_cons_le
    {sampleReqKN : ProbComp (List Bool × List Bool)} {reqKnCap : ℕ}
    (hSupp : ∀ kn ∈ (ProbComp.eval sampleReqKN).support,
      (encProd encBits encBits kn).length ≤ reqKnCap)
    {req : Unit × List Bool} {cache : List (List Bool × List Bool)}
    {res : List Bool × List (List Bool × List Bool)}
    (hmemC : res ∈ (ProbComp.eval (cachedSamplerOracle (fun _ => true)
      (encProd encBits encBits <$> sampleReqKN) (decHPKEBaseQuery.decode req.2).info
      cache)).support) :
    res.2 = cache ∨ ∃ e, res.2 = e :: cache ∧
      (encProd encBits encBits e).length ≤ 2 * req.2.length + 1 + reqKnCap := by
  rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
  · exact Or.inl heq
  · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      hfresh, ProbComp.eval_map, pmf_norm] at hmemC
    supp_cases hmemC with ⟨kn', hkn', rfl⟩
    set w := encProd encBits encBits kn'
    refine Or.inr ⟨((decHPKEBaseQuery.decode req.2).info, w), rfl, ?_⟩
    have hinfoLe : (decHPKEBaseQuery.decode req.2).info.length ≤ req.2.length :=
      (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
    have hwLe : w.length ≤ reqKnCap := hSupp kn' hkn'
    enc_len [hinfoLe, hwLe]

private theorem isPPTOn_ohttpLazyPhase2
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsPPTOn (encProd encUnary encLazyPhase2Ctx) encBool
      (fun p => ohttpLazyPhase2 (E p.1) (reqKs p.1) (sampleReqKN p.1) (aead p.1) (A p.1) p.2) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hReqKs hDec
  obtain ⟨cKN, dKN, hReqKnLen⟩ := hSampleReqKN.length_le
  have hSampleEnc : IsPPTOn encUnary encBits (fun n => encProd encBits encBits <$> sampleReqKN n) :=
    hSampleReqKN.map (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
  have hHandler : IsPPTOn
      (encHandlerCall (encProd encUnary encLazyPhase2Ctx) encUnit
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        lazyPhase2Handler (E caller.1) (reqKs caller.1) (sampleReqKN caller.1) (aead caller.1)
          caller.2 req cache) := by
    dsimp only [encHandlerCall]
    unfold lazyPhase2Handler
    realize_ppt
  have hRun : IsPPTOn (encProd encUnary encLazyPhase2Ctx)
      (encProd encBool (encList (encProd encBits encBits)))
      (fun p =>
        (((A p.1).guess ⟨p.2.advState, p.2.encStar, p.2.ctReq, p.2.rn, p.2.ctResp⟩).runState
          (lazyPhase2Handler (E p.1) (reqKs p.1) (sampleReqKN p.1) (aead p.1) p.2)).run []) := by
    refine hGuess.run_interpret_preprocess_of_cons_le
      (input := encProd encUnary encLazyPhase2Ctx) (operationEncoding := encUnit)
      (entryEncoding := encProd encBits encBits)
      (handler := fun p req cache =>
        lazyPhase2Handler (E p.1) (reqKs p.1) (sampleReqKN p.1) (aead p.1) p.2 req cache)
      (prepare := fun p : ℕ × LazyPhase2Ctx =>
        (p.1, ⟨p.2.advState, p.2.encStar, p.2.ctReq, p.2.rn, p.2.ctResp⟩))
      (entryBound := fun p w => 2 * w.length + 1 + cKN * (p.1 + 1) ^ dKN)
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro p req cache result hres
    dsimp only [lazyPhase2Handler] at hres
    split_ifs at hres with h1 h2 h3
    · supp_cases hres; exact Or.inl rfl
    · supp_cases hres; exact Or.inl rfl
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
      supp_cases hres with ⟨res, hmemC, rfl⟩
      exact cachedReqKNCache_cons_le (res := res)
        (fun kn hkn => by simpa [encUnary_apply] using hReqKnLen p.1 kn hkn) hmemC
    · supp_cases hres; exact Or.inl rfl
  unfold ohttpLazyPhase2
  exact hRun.map (.fst encBool _)

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayKemRed`** over an `n : ℕ`-indexed
primitive, shared-secret length bound, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayKemRed
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool))
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (ssLen : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hSsLen : ComputableInPolyTime ssLen encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encKEMChallengeBits) encBool
      (fun p => ohttpRelayKemRed (reqKs p.1) (expKs p.1) (respKdf p.1) (aead p.1) (sampleRN p.1)
        (validReq p.1) (validResp p.1) (ssLen p.1) (A p.1) p.2) := by
  let encH := encProd (encProd (encProd encUnary encBits) encBits)
    (encSilentOption encHPKEBaseQuery)
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encH encUnit) encBits
      (fun p : (((ℕ × List Bool) × List Bool) × Option HPKEBaseQuery) × (Unit × List Bool) =>
        relayKemRedHandler (reqKs p.1.1.1.1) (aead p.1.1.1.1) (ssLen p.1.1.1.1)
          p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall, encH]
    unfold relayKemRedHandler
    realize_ppt
  have hPhase1 : IsOraclePPTOn (encProd encUnary encKEMChallengeBits) encOHTTPRelayChoice
      (fun p => OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (relayKemRedHandler (reqKs p.1) (aead p.1) (ssLen p.1) p.2.ct p.2.key none))
        ((A p.1).choose p.2.pk)) :=
    hChoose.on.interpret_preprocess_open (input := encProd encUnary encKEMChallengeBits)
      (operationEncoding := encUnit) (prepare := fun p => (p.1, p.2.pk)) (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (ℕ × KEM.Challenge (List Bool) (List Bool) (List Bool)) ×
          (Unit × List Bool) => ((((p.1.1, p.1.2.ct), p.1.2.key), none), p.2))
        (by dsimp only [encStatelessHandlerCall, encH]; realize_ppt))
  let encP2 := encProd
    (encProd (encProd (encProd encUnary encKEMChallengeBits) encBool) encOHTTPRelayChoice) encBits
  let prepP2 : (((ℕ × KEM.Challenge (List Bool) (List Bool) (List Bool)) × Bool) ×
      OHTTPRelayChoice) × List Bool → ℕ × OHTTPRelayChallenge := fun p =>
    let rkn := reqKs p.1.1.1.1 p.1.1.1.2.key p.1.2.info
    let ctReq := (aead p.1.1.1.1).encrypt rkn.1
      (if p.1.1.2 then p.1.2.req₁ else p.1.2.req₀) p.1.2.aad rkn.2
    let respKN := respKdf p.1.1.1.1 (expKs p.1.1.1.1 p.1.1.1.2.key p.1.2.info)
      (encProd encBits encBits (p.1.1.1.2.ct, p.2))
    let ctResp := (aead p.1.1.1.1).encrypt respKN.1
      (if p.1.1.2 then p.1.2.resp₁ else p.1.2.resp₀) [] respKN.2
    (p.1.1.1.1, ⟨p.1.2.state, p.1.1.1.2.ct, ctReq, p.2, ctResp⟩)
  have hPhase2 : IsOraclePPTOn encP2 encBool (fun p =>
      let rkn := reqKs p.1.1.1.1 p.1.1.1.2.key p.1.2.info
      let ctReq := (aead p.1.1.1.1).encrypt rkn.1
        (if p.1.1.2 then p.1.2.req₁ else p.1.2.req₀) p.1.2.aad rkn.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (relayKemRedHandler (reqKs p.1.1.1.1) (aead p.1.1.1.1) (ssLen p.1.1.1.1)
            p.1.1.1.2.ct p.1.1.1.2.key (some ⟨p.1.1.1.2.ct, p.1.2.info, p.1.2.aad, ctReq⟩)))
        ((A (prepP2 p).1).guess (prepP2 p).2)) :=
    hGuess.interpret_preprocess_open (input := encP2) (operationEncoding := encUnit)
      (prepare := prepP2) (by dsimp only [encP2, prepP2]; realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : ((((ℕ × KEM.Challenge (List Bool) (List Bool) (List Bool)) × Bool) ×
            OHTTPRelayChoice) × List Bool) × (Unit × List Bool) =>
          let rkn := reqKs p.1.1.1.1.1 p.1.1.1.1.2.key p.1.1.2.info
          let ctReq := (aead p.1.1.1.1.1).encrypt rkn.1
            (if p.1.1.1.2 then p.1.1.2.req₁ else p.1.1.2.req₀) p.1.1.2.aad rkn.2
          ((((p.1.1.1.1.1, p.1.1.1.1.2.ct), p.1.1.1.1.2.key),
            some ⟨p.1.1.1.1.2.ct, p.1.1.2.info, p.1.1.2.aad, ctReq⟩), p.2))
        (by dsimp only [encStatelessHandlerCall, encH, encP2]; realize_ppt))
  dsimp only [encP2, prepP2] at hPhase2
  unfold ohttpRelayKemRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayHpkeKdfRed`** over an `n : ℕ`-indexed
primitive, output-cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayHpkeKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool))
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (combCap : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCombCap : ComputableInPolyTime combCap encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayHpkeKdfRed (E n) (reqKs n) (respKdf n) (aead n) (sampleRN n)
        (validReq n) (validResp n) (combCap n) (A n)) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hReqKs hDec
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  let encH := encProd
    (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits) encBits
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encH encUnit) encBits
      (fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
          (Unit × List Bool) =>
        relayHpkeKdfPhase2Handler (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
          (combCap p.1.1.1.1.1.1) p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall, encH]
    unfold relayHpkeKdfPhase2Handler
    realize_ppt
  let encP2 := encProd (encProd (encProd (encProd
    (encProd (encProd encUnary encBits) encOHTTPRelayChoice) encBits) encBits) encBits) encBits
  have hPhase2 : IsOraclePPTOn encP2 encBool
      (fun p : (((((ℕ × List Bool) × OHTTPRelayChoice) × List Bool) × List Bool) × List Bool) ×
          List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (relayHpkeKdfPhase2Handler (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1)
              (aead p.1.1.1.1.1.1) (combCap p.1.1.1.1.1.1) p.1.1.1.1.1.2 p.1.1.1.2
              p.1.1.1.1.2.info p.1.1.1.1.2.aad p.1.1.2))
          ((A p.1.1.1.1.1.1).guess ⟨p.1.1.1.1.2.state, p.1.1.1.2, p.1.1.2, p.1.2, p.2⟩)) :=
    hGuess.interpret_preprocess_open (input := encP2) (operationEncoding := encUnit)
      (prepare := fun p : (((((ℕ × List Bool) × OHTTPRelayChoice) × List Bool) × List Bool) ×
          List Bool) × List Bool =>
        (p.1.1.1.1.1.1, ⟨p.1.1.1.1.2.state, p.1.1.1.2, p.1.1.2, p.1.2, p.2⟩))
      (by dsimp only [encP2]; realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : ((((((ℕ × List Bool) × OHTTPRelayChoice) × List Bool) × List Bool) ×
            List Bool) × List Bool) × (Unit × List Bool) =>
          ((((((p.1.1.1.1.1.1.1, p.1.1.1.1.1.1.2), p.1.1.1.1.2), p.1.1.1.1.1.2.info),
            p.1.1.1.1.1.2.aad), p.1.1.1.2), p.2))
        (by dsimp only [encStatelessHandlerCall, encH, encP2]; realize_ppt))
  dsimp only [encP2] at hPhase2
  unfold ohttpRelayHpkeKdfRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayRespKdfRed`** over an `n : ℕ`-indexed
primitive, cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayRespKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool))
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (respKnCap : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hRespKnCap : ComputableInPolyTime respKnCap encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayRespKdfRed (E n) (reqKs n) (sampleReqKN n) (aead n) (sampleRN n)
        (validReq n) (validResp n) (respKnCap n) (A n)) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  have hPhase2 := isPPTOn_ohttpLazyPhase2 E reqKs sampleReqKN aead A
    hDecaps hReqKs hSampleReqKN hDec hGuess
  unfold ohttpRelayRespKdfRed
  realize_ppt

/-- **Uniform strict-PPT certificate for `ohttpRelayReqAeadRed.choose`** over an `n : ℕ`-indexed
primitive, padding schedule, and adversary family. -/
theorem isPPTOn_ohttpRelayReqAeadRed_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → List Bool → Bool) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsPPTOn encUnary encAEADChoice (fun n =>
      (ohttpRelayReqAeadRed (E n) (reqKs n) (sampleReqKN n) (aead n) (sampleRN n)
        (sampleRespKey n) (sampleRespNonce n) (validResp n) (pad n) (A n)).choose) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  unfold ohttpRelayReqAeadRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayReqAeadRed.guess`** over an
`n : ℕ`-indexed primitive, padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayReqAeadRed_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → List Bool → Bool) (pad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => (ohttpRelayReqAeadRed (E p.1) (reqKs p.1) (sampleReqKN p.1) (aead p.1)
        (sampleRN p.1) (sampleRespKey p.1) (sampleRespNonce p.1) (validResp p.1) (pad p.1)
        (A p.1)).guess p.2.1 p.2.2) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hReqKs hDec
  obtain ⟨cKN, dKN, hReqKnLen⟩ := hSampleReqKN.length_le
  have hSampleEnc : IsPPTOn encUnary encBits (fun n => encProd encBits encBits <$> sampleReqKN n) :=
    hSampleReqKN.map (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
  let encCaller := encProd (encProd encUnary encRelayReqAeadState) encBits
  have hHandler : IsOraclePPTOn
      (encHandlerCall encCaller encUnit (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        relayReqAeadPhase2Handler (E caller.1.1) (reqKs caller.1.1) (sampleReqKN caller.1.1)
          (aead caller.1.1) (pad caller.1.1) caller.1.2 caller.2 req cache) := by
    dsimp only [encHandlerCall, encCaller]
    unfold relayReqAeadPhase2Handler
    realize_ppt
  have hRun : IsOraclePPTOn encCaller (encProd encBool (encList (encProd encBits encBits)))
      (fun p =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (relayReqAeadPhase2Handler (E p.1.1) (reqKs p.1.1) (sampleReqKN p.1.1)
              (aead p.1.1) (pad p.1.1) p.1.2 p.2))
          ((A p.1.1).guess
            ⟨p.1.2.advState, p.1.2.encStar, p.2, p.1.2.rn, p.1.2.ctResp⟩)).run []) := by
    refine hGuess.run_interpret_preprocess_open_of_cons_le
      (input := encCaller) (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
      (handler := fun caller req cache =>
        relayReqAeadPhase2Handler (E caller.1.1) (reqKs caller.1.1) (sampleReqKN caller.1.1)
          (aead caller.1.1) (pad caller.1.1) caller.1.2 caller.2 req cache)
      (prepare := fun p : (ℕ × RelayReqAeadState) × List Bool =>
        (p.1.1, ⟨p.1.2.advState, p.1.2.encStar, p.2, p.1.2.rn, p.1.2.ctResp⟩))
      (entryBound := fun p w => 2 * w.length + 1 + cKN * (p.1.1 + 1) ^ dKN)
      (by dsimp only [encCaller]; realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro caller req cache result hres
    dsimp only [relayReqAeadPhase2Handler] at hres
    split_ifs at hres with h1 h2 h3
    · supp_cases hres; exact Or.inl rfl
    · supp_cases hres; exact Or.inl rfl
    · supp_cases hres with ⟨res, hmemC, rfl⟩
      change res ∈ OracleComp.support (ProbOracleComp.sample _) at hmemC
      rw [ProbOracleComp.support_sample] at hmemC
      exact cachedReqKNCache_cons_le (res := res)
        (fun kn hkn => by simpa [encUnary_apply] using hReqKnLen caller.1.1 kn hkn) hmemC
    · supp_cases hres; exact Or.inl rfl
  dsimp only [encCaller] at hRun
  unfold ohttpRelayReqAeadRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayRespCpaRed`** over an `n : ℕ`-indexed
primitive, padding schedule, and adversary family. Composes directly with `NonceCipher.INDCPAAD`. -/
theorem isOraclePPT_ohttpRelayRespCpaRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespNonce : ℕ → ProbComp (List Bool))
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCtPad : ComputableInPolyTime ctPad encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayRespCpaRed (E n) (reqKs n) (sampleReqKN n) (aead n) (sampleRN n)
        (sampleRespNonce n) (validReq n) (validResp n) (ctPad n) (A n)) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  have hPhase2 := isPPTOn_ohttpLazyPhase2 E reqKs sampleReqKN aead A
    hDecaps hReqKs hSampleReqKN hDec hGuess
  unfold ohttpRelayRespCpaRed
  realize_ppt

end Cslib.Crypto.Protocols.OHTTP
