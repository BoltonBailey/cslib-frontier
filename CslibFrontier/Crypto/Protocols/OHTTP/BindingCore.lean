/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Intermediate Selective Shared-Exporter-Secret OHTTP Binding Reduction and Uniform PPT Certificates

This module provides an **intermediate fixed-instance concrete step** (after M. Thomson and
C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4 and 8; locator not
verified) formalizing a simplified selective, shared-exporter-secret Request-Response Binding game
(`ohttpSelectiveSharedExpBindingExperiment`), a five-hop concrete reduction bound
(`ohttpSelectiveSharedExpBinding_succProb_le`), and uniform `n : ℕ`-indexed strict-PPT / strict
oracle-PPT certificates for all five explicit reductions. Asymptotic response-layer binding from
`PseudorandomFunctionOn` + `NonceCipher.CiphertextIntegrity` and the defensive missing-`enc`-in-salt
counterexample live in `CslibFrontier.Crypto.Protocols.OHTTP.Binding`.

## Scope and model boundaries

`ohttpSelectiveSharedExpBindingExperiment` and `ohttpSelectiveSharedExpBinding_succProb_le` are an
**intermediate step**, NOT full RFC 9458 Request-Response Binding:

1. **Selective static challenge:** `infoStar` and `honestResp` are fixed statically before key
   generation rather than chosen adaptively by the adversary.
2. **No request ciphertext or joint key schedule:** `OHTTPBindingInput` exposes only
   `(pk, encStar, rnStar, ctHonest)` with no `reqKs` and no challenge request ciphertext `ctReq`.
   Consequently, the KDF hop uses isolated `ohttpExpAsPair expKs` rather than the coupled
   `ohttpCombinedKs reqKs expKs` schedule.
3. **No Gateway `OpenBase` / `E.decaps` oracle (shared-`expSec` cross-request oracle):** the
   experiment discards the Gateway secret key `keys.2` and answers cross-request queries
   `q.enc ≠ encStar` via `ohttpSharedExpBindingCrossOracle`, which reuses the target's own
   `expSec := expKs ss* infoStar` instead of calling `E.decaps keys.2 q.enc`. Consequently, the KEM
   hop uses KEM `IND-CPA` (`KEM.cpaExperiment`) rather than KEM `IND-CCA`.
4. **Concrete bound paired with uniform `n`-indexed PPT certificates:**
   `ohttpSelectiveSharedExpBinding_succProb_le` is a fixed-instance concrete bound (not an
   asymptotic `Negligible` theorem from named assumptions in `assumptions.md`). All five explicit
   reductions carry uniform `n : ℕ`-indexed strict-PPT / oracle-PPT certificates (`IsPPTOn` /
   `IsOraclePPT` on unary `n`), avoiding `encUnit`-collapsed constant clocks; in particular,
   `isOraclePPT_ohttpSelectiveBindingSameCiRed` and `isOraclePPT_ohttpSelectiveBindingFreshCiRed`
   directly discharge `NonceCipher.CiphertextIntegrity`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingInput`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingQuery`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingForgery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSharedExpBindingCrossOracle`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveSharedExpBindingExperiment`: selective,
  shared-exporter-secret, no-`ctReq`, no-decapsulation-oracle intermediate binding game and
  cross-request oracle.
* `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingFreshCiRed`: explicit reductions for all five
  hops of the intermediate step.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveSharedExpBinding_succProb_le`: intermediate five-hop
  concrete bound for `ohttpSelectiveSharedExpBindingExperiment`.
* `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpSelectiveBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingFreshCiRed`: uniform `n`-indexed
  strict-PPT / oracle-PPT certificates for all five reductions (the two CI certificates directly
  discharge `NonceCipher.CiphertextIntegrity`).

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4 and 8
  (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.2 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Intermediate selective shared-exporter-secret binding game and reductions -/

/-- Public input handed to an adversary in `ohttpSelectiveSharedExpBindingExperiment`: Gateway
public key `pk`, target request encapsulation `encStar`, honest target response nonce `rnStar`, and
honest response ciphertext `ctHonest`. Does not include the challenge request ciphertext `ctReq`. -/
structure OHTTPBindingInput where
  /-- Gateway public key `pk`. -/
  pk : List Bool
  /-- Target request encapsulation `enc*`. -/
  encStar : List Bool
  /-- Target honest response nonce `rn*`. -/
  rnStar : List Bool
  /-- Target honest response ciphertext `ctHonest`. -/
  ctHonest : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPBindingInput`. -/
enc_structure encOHTTPBindingInput : OHTTPBindingInput where
  pk : encBits, encStar : encBits, rnStar : encBits, ctHonest : encBits

/-- Cross-request response oracle query `(enc, rn, resp)` in Request-Response Binding. -/
structure OHTTPBindingQuery where
  /-- Request encapsulation `enc'` (must differ from target `enc*`). -/
  enc : List Bool
  /-- Response nonce `rn'`. -/
  rn : List Bool
  /-- Response plaintext `resp'`. -/
  resp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `OHTTPBindingQuery`. -/
dec_structure encOHTTPBindingQuery decOHTTPBindingQuery : OHTTPBindingQuery where
  enc : Decoder.bits, rn : Decoder.bits, resp : Decoder.bits

/-- Candidate response forgery `(rn, ct)` targeting the request `enc*`. -/
structure OHTTPBindingForgery where
  /-- Candidate response nonce `rn`. -/
  rn : List Bool
  /-- Candidate response AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPBindingForgery`. -/
enc_structure encOHTTPBindingForgery : OHTTPBindingForgery where
  rn : encBits, ct : encBits

/-- Shared-exporter-secret cross-request response oracle for the intermediate binding step: on a
query `(enc', rn', resp')` with `enc' ≠ encStar` and `validResp resp' = true`, derives response keys
from the target's shared `expSec` (without calling `E.decaps`) and
`salt = encProd encBits encBits (enc', rn')`, returning `some (aead.encrypt k resp' [] n)`. -/
@[expose] def ohttpSharedExpBindingCrossOracle
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool) (expSec encStar : List Bool)
    (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc != encStar && validResp q.resp then
    let kn := respKdf expSec (encProd encBits encBits (q.enc, q.rn))
    encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    []

/-- **Intermediate selective, shared-exporter-secret binding experiment** (step after RFC 9458
Sections 4.4 and 8; not full RFC 9458 Request-Response Binding): with static `(infoStar,
honestResp)`, generates `(pk, sk)`, discards `sk` (no `OpenBase` or `E.decaps` oracle), encapsulates
`(enc*, ss*)` with no `ctReq`, derives `expSec := expKs ss* infoStar`, computes `ctHonest` at
`(enc*, rn*)`, answers cross-request queries `enc' ≠ enc*` under the target's shared `expSec` via
`ohttpSharedExpBindingCrossOracle`, and accepts `some cand` iff `(cand.rn, cand.ct) ≠ (rn*,
ctHonest)` and `cand.ct` decrypts under `respKdf expSec (encProd encBits encBits (enc*, cand.rn))`.
-/
@[expose] noncomputable def ohttpSelectiveSharedExpBindingExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let expSec := expKs encOut.2 infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec (encProd encBits encBits (encOut.1, rnStar))
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpSharedExpBindingCrossOracle respKdf aead validResp expSec encOut.1 req)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (encOut.1, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

/-- **Explicit KEM `IND-CPA` reduction** for `ohttpSelectiveSharedExpBindingExperiment`: embeds
`ch = (pk, enc*, ss)` into exporter derivation and runs `ohttpSharedExpBindingCrossOracle` and the
forgery check. -/
noncomputable def ohttpSelectiveBindingKemRed
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let expSec := expKs ch.key infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec (encProd encBits encBits (ch.ct, rnStar))
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨ch.pk, ch.ct, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpSharedExpBindingCrossOracle respKdf aead validResp expSec ch.ct req)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (ch.ct, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

/-- Exporter KDF lifted to `List Bool → List Bool → List Bool × List Bool` for
`kdfPrfExperiment`. -/
@[expose] def ohttpExpAsPair (expKs : List Bool → List Bool → List Bool)
    (ss info : List Bool) : List Bool × List Bool :=
  (expKs ss info, [])

/-- Independent exporter sampler lifted to pair form for `kdfPrfExperiment`. -/
@[expose] noncomputable def ohttpSampleExpAsPair (sampleExpSec : ProbComp (List Bool)) :
    ProbComp (List Bool × List Bool) :=
  (fun es => (es, [])) <$> sampleExpSec

/-- **Explicit 1-query HPKE exporter KDF `PRF` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`. -/
noncomputable def ohttpSelectiveBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool) (expCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let raw ← List.take expCap <$> ProbOracleComp.query ((), infoStar)
  let expSec := ((Decoder.pair Decoder.bits Decoder.bits).decode raw).1
  let rnStar ← ProbOracleComp.sample sampleRN
  let respKN := respKdf expSec (encProd encBits encBits (encOut.1, rnStar))
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← ProbOracleComp.sample ((A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpSharedExpBindingCrossOracle respKdf aead validResp expSec encOut.1 req))
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (encOut.1, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

private def bindingRespKdfHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool) (respKnCap : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc != encStar && validResp q.resp then do
    let raw ← List.take respKnCap <$>
      ProbOracleComp.query ((), encProd encBits encBits (q.enc, q.rn))
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    return encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    pure []

/-- **Explicit response HKDF `PRF` reduction** for `ohttpSelectiveSharedExpBindingExperiment`:
queries the external `respKdf` PRF oracle on `salt = encProd encBits encBits (enc*, rn*)`, on every
admissible cross-request query `enc' ≠ enc*`, and on the candidate forgery salt `(enc*, cand.rn)`.
-/
noncomputable def ohttpSelectiveBindingRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (honestResp : List Bool) (respKnCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let rawStar ← List.take respKnCap <$>
    ProbOracleComp.query ((), encProd encBits encBits (encOut.1, rnStar))
  let knStar := (Decoder.pair Decoder.bits Decoder.bits).decode rawStar
  let ctHonest := aead.encrypt knStar.1 honestResp [] knStar.2
  let out ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (bindingRespKdfHandler aead validResp respKnCap encOut.1))
    (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else do
      let rawCand ← List.take respKnCap <$>
        ProbOracleComp.query ((), encProd encBits encBits (encOut.1, cand.rn))
      let knCand := (Decoder.pair Decoder.bits Decoder.bits).decode rawCand
      return (aead.decrypt knCand.1 cand.ct [] knCand.2).isSome

/-- Local lazy cross-request handler over independent `(sampleRespKey, sampleRespNonce)`. -/
private noncomputable def lazyCrossOracleHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (encStar : List Bool) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decOHTTPBindingQuery.decode req.2
    if q.enc != encStar && validResp q.resp then do
      let (raw, cache') ← cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (encProd encBits encBits (q.enc, q.rn)) cache
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      return (encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2)), cache')
    else
      pure ([], cache)

private noncomputable def runLazyCross
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (inp : OHTTPBindingInput) : ProbComp (Option OHTTPBindingForgery) :=
  Prod.fst <$>
    ((A inp).runState
      (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar)).run []

/-- **Explicit 1-query same-nonce `NonceCipher.ciGame` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`: encrypts `honestResp` once via the `INT-CTXT`
encryption oracle at `respNonce*`, simulates cross-request queries locally with independent cached
keys, and outputs `⟨cand.ct, [], respNonce*⟩` when `cand.rn = rn*` and `cand.ct ≠ ctHonest`. -/
noncomputable def ohttpSelectiveBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) (ctCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let respNonce ← ProbOracleComp.sample sampleRespNonce
  let rawCt ← List.take (ctCap + 1) <$>
    ProbOracleComp.query ((), encEncQuery encBits encBits encBits ⟨honestResp, [], respNonce⟩)
  match (Decoder.option Decoder.bits).decode rawCt with
  | none => return none
  | some ctHonest =>
    let out ← ProbOracleComp.sample
      (runLazyCross aead sampleRespKey sampleRespNonce validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
    match out with
    | none => return none
    | some cand =>
      if cand.rn == rnStar && cand.ct != ctHonest then
        return some ⟨cand.ct, [], respNonce⟩
      else
        return none

/-- **Explicit 0-query fresh-nonce `NonceCipher.ciGame` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`: generates the honest response locally under independent
`(respKey*, respNonce*)`, simulates cross-request queries locally, and whenever `cand.rn ≠ rn*`,
samples a fresh `respNonceCand` and outputs `⟨cand.ct, [], respNonceCand⟩` against the external
`INT-CTXT` key. -/
noncomputable def ohttpSelectiveBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let respKeyStar ← ProbOracleComp.sample sampleRespKey
  let respNonceStar ← ProbOracleComp.sample sampleRespNonce
  let ctHonest := aead.encrypt respKeyStar honestResp [] respNonceStar
  let out ← ProbOracleComp.sample
    (runLazyCross aead sampleRespKey sampleRespNonce validResp A
      ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
  match out with
  | none => return none
  | some cand =>
    if cand.rn != rnStar then do
      let respNonceCand ← ProbOracleComp.sample sampleRespNonce
      return some ⟨cand.ct, [], respNonceCand⟩
    else
      return none

/-! ### 2. Concrete 5-hop proof of `ohttpSelectiveSharedExpBinding_succProb_le` -/

private noncomputable def bindingIdealGame
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let rnStar ← sampleRN
  let kStar ← sampleRespKey
  let nStar ← sampleRespNonce
  let ctHonest := aead.encrypt kStar honestResp [] nStar
  let out ← runLazyCross aead sampleRespKey sampleRespNonce validResp A
    ⟨keys.1, encOut.1, rnStar, ctHonest⟩
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else if cand.rn == rnStar then
      return (aead.decrypt kStar cand.ct [] nStar).isSome
    else do
      let kCand ← sampleRespKey
      let nCand ← sampleRespNonce
      return (aead.decrypt kCand cand.ct [] nCand).isSome

private theorem encProd_bits_ne_of_fst_ne {a₁ b₁ a₂ b₂ : List Bool} (h : a₁ ≠ a₂) :
    encProd encBits encBits (a₁, b₁) ≠ encProd encBits encBits (a₂, b₂) :=
  fun heq => h (congrArg Prod.fst ((encProd encBits encBits).injective heq))

private theorem eval_ohttpBindingKemRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (E.cpaExperiment sampleSS
        (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A)
        false) =
      ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment E expKs respKdf aead sampleRN
        validResp infoStar honestResp A) := by
  simp [KEM.cpaExperiment, ohttpSelectiveBindingKemRed, ohttpSelectiveSharedExpBindingExperiment,
    pmf_norm]

private theorem eval_ohttpBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (infoStar honestResp : List Bool) {expCap respKnCap : ℕ}
    (hExpCap : ∀ ss, (encProd encBits encBits (expKs ss infoStar, [])).length ≤ expCap)
    (hExpSupp : ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (es, [])).length ≤ expCap)
    (hRespKnCap : ∀ es salt, (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS
        (ohttpSampleExpAsPair sampleExpSec)
        (ohttpSelectiveBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp
          expCap A) bit) =
      ProbComp.eval (if bit then
        kdfPrfExperiment respKdf sampleExpSec
          (ohttpSampleRespKN sampleRespKey sampleRespNonce)
          (ohttpSelectiveBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false
      else
        E.cpaExperiment sampleSS
          (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A)
          true) := by
  cases bit
  · simp only [kdfPrfExperiment, ohttpExpAsPair, ohttpSelectiveBindingExpKdfRed, KEM.cpaExperiment,
      ohttpSelectiveBindingKemRed, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with keys encOut ss
    have htake := List.take_of_length_le (hExpCap ss)
    simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    peel_binds rnStar out
    cases out with
    | none => simp [runWith_norm]
    | some cand =>
      dsimp only
      split_ifs <;> simp [runWith_norm]
  · simp only [kdfPrfExperiment, ohttpSampleExpAsPair, ohttpSelectiveBindingExpKdfRed,
      ohttpSelectiveBindingRespKdfRed, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState,
      eval_cachedSamplerOracle, cachedDistOracle, Cslib.memoize, List.lookup_nil,
      runWith_norm, pmf_norm]
    pmf_hoist (ProbComp.eval sampleExpSec)
    peel_binds es keys encOut
    have htakeExp := List.take_of_length_le (hExpSupp es es_mem)
    have htakeKN (salt : List Bool) := List.take_of_length_le (hRespKnCap es salt)
    simp only [htakeExp, htakeKN, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    peel_binds rnStar
    congr 1
    · congr 2
      funext req
      dsimp only [bindingRespKdfHandler, ohttpSharedExpBindingCrossOracle]
      split_ifs <;> simp only [runWith_norm, pmf_norm, htakeKN,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · funext out
      cases out with
      | none => simp [runWith_norm]
      | some cand =>
        dsimp only
        split_ifs <;> simp only [runWith_norm, pmf_norm, htakeKN,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]

private theorem lazyCross_cache_inv
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRespKey sampleRespNonce : ProbComp (List Bool)} {validResp : List Bool → Bool}
    {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    {encStar : List Bool} (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encProd encBits encBits (encStar, rn)) ∧
      e.2.length ≤ respKnCap)
    (a : List Bool) (cache' : List (List Bool × List Bool))
    (hmem : (a, cache') ∈ (ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce
      validResp encStar req cache)).support) :
    ∀ e ∈ cache', (∀ rn, e.1 ≠ encProd encBits encBits (encStar, rn)) ∧
      e.2.length ≤ respKnCap := by
  dsimp only [lazyCrossOracleHandler] at hmem
  split_ifs at hmem with hcond
  · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hne : (decOHTTPBindingQuery.decode req.2).enc ≠ encStar := hcond.1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_cachedSamplerOracle, cachedDistOracle,
      ↓reduceIte, Cslib.memoize, ohttpSampleRespKN, ProbComp.eval_map, pmf_norm] at hmem
    cases hcl : cache.lookup (encProd encBits encBits
        ((decOHTTPBindingQuery.decode req.2).enc, (decOHTTPBindingQuery.decode req.2).rn)) with
    | some w =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem with ⟨k, hk, n, hn, _, rfl⟩
      exact List.forall_mem_cons.mpr
        ⟨⟨fun rn => encProd_bits_ne_of_fst_ne hne, hRespKnSupp k hk n hn⟩, hinv⟩
  · simp only [ProbComp.eval_pure] at hmem
    supp_cases hmem
    exact hinv

private theorem lazyCross_handler_bisim
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRespKey sampleRespNonce : ProbComp (List Bool)} {validResp : List Bool → Bool}
    {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    {encStar rnStar wStar : List Bool} (req : Unit × List Bool)
    (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encProd encBits encBits (encStar, rn)) ∧
      e.2.length ≤ respKnCap) :
    (ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp encStar
      req cache)).map
        (fun p => (p.1, p.2 ++ [(encProd encBits encBits (encStar, rnStar), wStar)])) =
    ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$>
          ohttpSampleRespKN sampleRespKey sampleRespNonce)) r.2 s)
      (bindingRespKdfHandler aead validResp respKnCap encStar req)
      (cache ++ [(encProd encBits encBits (encStar, rnStar), wStar)]) := by
  dsimp only [lazyCrossOracleHandler, bindingRespKdfHandler]
  rcases hq : decOHTTPBindingQuery.decode req.2 with ⟨qe, qr, qm⟩
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hsaltNe : (encProd encBits encBits (qe, qr) ==
        encProd encBits encBits (encStar, rnStar)) = false :=
      beq_eq_false_iff_ne.mpr (encProd_bits_ne_of_fst_ne hcond.1)
    simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      ohttpSampleRespKN, List.lookup_append, List.lookup, hsaltNe, Option.or_none,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    cases hcl : cache.lookup (encProd encBits encBits (qe, qr)) with
    | some w => simp [List.take_of_length_le (hinv _ (List.mem_of_lookup_eq_some hcl)).2]
    | none =>
      simp only [pmf_norm, List.cons_append]
      peel_binds k n
      rw [List.take_of_length_le (hRespKnSupp k k_mem n n_mem)]
  · simp [runWith_norm]

private theorem eval_ohttpBindingRespKdfRed_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
        (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpSelectiveBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) =
      ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce
        validResp honestResp A) := by
  simp only [kdfPrfExperiment, ohttpSelectiveBindingRespKdfRed, bindingIdealGame, runLazyCross,
    ohttpSampleRespKN, ↓reduceIte, ProbOracleComp.eval_runState, eval_cachedSamplerOracle,
    cachedDistOracle, Cslib.memoize, List.lookup_nil, runWith_norm, pmf_norm]
  peel_binds keys encOut rnStar kStar nStar
  have htakeStar := List.take_of_length_le (hRespKnSupp kStar kStar_mem nStar nStar_mem)
  simp only [htakeStar, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  let wStar := encProd encBits encBits (kStar, nStar)
  let saltStar := encProd encBits encBits (encOut.1, rnStar)
  let ctHonest := aead.encrypt kStar honestResp [] nStar
  let inv : List (List Bool × List Bool) → Prop :=
    fun c => ∀ e ∈ c, (∀ rn, e.1 ≠ encProd encBits encBits (encOut.1, rn)) ∧ e.2.length ≤ respKnCap
  have hbisim := ProbOracleComp.runWith_map_state_of_invariant _ _
    (fun c => c ++ [(saltStar, wStar)]) inv
    (lazyCross_cache_inv (aead := aead) (validResp := validResp) hRespKnSupp)
    (lazyCross_handler_bisim (aead := aead) (validResp := validResp) hRespKnSupp)
    (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩) [] (by simp [inv])
  simp only [List.nil_append, cachedDistOracle, Cslib.memoize, ohttpSampleRespKN,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ↓reduceIte, pmf_norm] at hbisim
  rw [← hbisim, PMF.bind_map]
  simp only [Function.comp_def]
  peel_binds res
  have hresInv : inv res.2 := ProbOracleComp.runWith_invariant _ inv
    (lazyCross_cache_inv hRespKnSupp) _ [] (by simp [inv]) res.1 res.2 res_mem
  cases hcand : res.1 with
  | none => simp [runWith_norm, pmf_norm]
  | some cand =>
    dsimp only
    have hnone := List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 cand.rn
    split_ifs with hEq hSame
    · simp [runWith_norm, pmf_norm]
    · rw [eq_of_beq hSame] at hnone
      simp only [runWith_norm, pmf_norm, List.lookup_append, eq_of_beq hSame, hnone, List.lookup,
        beq_self_eq_true, Option.none_or, htakeStar, wStar, saltStar,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · have hsaltNe : (encProd encBits encBits (encOut.1, cand.rn) == saltStar) = false :=
        beq_eq_false_iff_ne.mpr fun h =>
          hSame (beq_iff_eq.mpr (congrArg Prod.snd ((encProd encBits encBits).injective h)))
      simp only [runWith_norm, pmf_norm, List.lookup_append, hnone, List.lookup, hsaltNe,
        Option.none_or]
      peel_binds kC nC
      rw [List.take_of_length_le (hRespKnSupp kC kC_mem nC nC_mem)]
      simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]

private theorem eval_ohttpBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp validRespNonce : List Bool → Bool) (honestResp : List Bool) {ctCap : ℕ}
    (hHonestValid : validResp honestResp = true)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtCap : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ n,
      (aead.encrypt k honestResp [] n).length ≤ ctCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpSelectiveBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
          honestResp ctCap A)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
      (ProbComp.eval sampleRN).bind fun rnStar =>
      (ProbComp.eval sampleRespKey).bind fun kStar =>
      (ProbComp.eval sampleRespNonce).bind fun nStar =>
      let ctHonest := aead.encrypt kStar honestResp [] nStar
      (ProbComp.eval (runLazyCross aead sampleRespKey sampleRespNonce validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)).bind fun out =>
      PMF.pure (match out with
        | none => false
        | some cand =>
          cand.rn == rnStar && cand.ct != ctHonest &&
            (aead.decrypt kStar cand.ct [] nStar).isSome) := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpSelectiveBindingSameCiRed, runWith_norm, pmf_norm]
  pmf_swap with keys encOut rnStar
  peel_binds kStar nStar
  rw [encQueryCodec.functionOracle_stateT_of_some _
    ((encQueryCodec.decodeQuery_eq_some_iff
      ((), encEncQuery encBits encBits encBits ⟨honestResp, [], nStar⟩)
      ⟨honestResp, [], nStar⟩).mpr rfl)]
  have htake := take_encSilentOption_some_of_le (hCtCap kStar kStar_mem nStar)
  simp only [NonceCipher.intCtxtOracle, hHonestValid, hRNValid nStar nStar_mem, List.not_mem_nil,
    not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, encQueryCodec, pmf_norm, htake,
    (Decoder.option Decoder.bits).decode_enc, runWith_norm]
  peel_binds out
  cases out with
  | none => simp [runWith_norm]
  | some cand =>
    by_cases h1 : cand.rn == rnStar && cand.ct != aead.encrypt kStar honestResp [] nStar
    · have hneCt : cand.ct ≠ aead.encrypt kStar honestResp [] nStar :=
        bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h1).2
      simp [h1, hRNValid nStar nStar_mem, hneCt, runWith_norm]
    · simp [h1, runWith_norm]

private theorem eval_ohttpBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp validRespNonce : List Bool → Bool) (honestResp : List Bool)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpSelectiveBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
          honestResp A)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
      (ProbComp.eval sampleRN).bind fun rnStar =>
      (ProbComp.eval sampleRespKey).bind fun kStar =>
      (ProbComp.eval sampleRespNonce).bind fun nStar =>
      let ctHonest := aead.encrypt kStar honestResp [] nStar
      (ProbComp.eval (runLazyCross aead sampleRespKey sampleRespNonce validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn != rnStar then
          (ProbComp.eval sampleRespKey).bind fun kCand =>
          (ProbComp.eval sampleRespNonce).bind fun nCand =>
            PMF.pure (aead.decrypt kCand cand.ct [] nCand).isSome
        else
          PMF.pure false := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpSelectiveBindingFreshCiRed, runWith_norm, pmf_norm]
  pmf_swap with keys encOut rnStar
  conv_lhs => rw [PMF.bind_comm]
  peel_binds kStar
  pmf_swap with nStar out
  cases out with
  | none => simp [PMF.bind_const]
  | some cand =>
    by_cases hne : cand.rn != rnStar
    · simp only [hne, ↓reduceIte, runWith_norm, pmf_norm]
      peel_binds kCand nCand
      simp [hRNValid nCand nCand_mem]
    · simp [hne, PMF.bind_const]

/-- **Intermediate 5-hop concrete selective, shared-exporter-secret binding bound** (step after
RFC 9458 Sections 4.4 and 8; not full RFC 9458 Request-Response Binding: static `(infoStar,
honestResp)`, no `reqKs`/`ctReq`, no Gateway `OpenBase` or `E.decaps` oracle, shared `expSec`
cross-request oracle): bounds the forgery probability in `ohttpSelectiveSharedExpBindingExperiment`
by:
1. KEM `IND-CPA` advantage of `ohttpSelectiveBindingKemRed`
2. `+` isolated HPKE exporter KDF-PRF advantage of `ohttpSelectiveBindingExpKdfRed`
3. `+` response HKDF-PRF advantage of `ohttpSelectiveBindingRespKdfRed` on `salt = (enc, rn)`
4. `+` 1-query same-nonce AEAD `INT-CTXT` forging probability of `ohttpSelectiveBindingSameCiRed`
5. `+` 0-query fresh-nonce AEAD `INT-CTXT` forging probability of
   `ohttpSelectiveBindingFreshCiRed`. -/
theorem ohttpSelectiveSharedExpBinding_succProb_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp validRespNonce : List Bool → Bool) (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    {expCap respKnCap ctCap : ℕ}
    (hExpCap : ∀ ss, (encProd encBits encBits (expKs ss infoStar, [])).length ≤ expCap)
    (hExpSupp : ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (es, [])).length ≤ expCap)
    (hRespKnCap : ∀ es salt, (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hHonestValid : validResp honestResp = true)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtCap : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ n,
      (aead.encrypt k honestResp [] n).length ≤ ctCap) :
    Game.succProbability (ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment E expKs respKdf
        aead sampleRN validResp infoStar honestResp A)) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS
            (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp
              A) false)
          (E.cpaExperiment sampleSS
            (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp
              A) true) +
        Experiment.advantage
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpSelectiveBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp
              expCap A) false)
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpSelectiveBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp
              expCap A) true) +
        Experiment.advantage
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpSelectiveBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A)
            false)
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpSelectiveBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A)
            true) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpSelectiveBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
            honestResp ctCap A))) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpSelectiveBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
            honestResp A))) := by
  let g0 := ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment E expKs respKdf aead sampleRN
    validResp infoStar honestResp A)
  let g1 := ProbComp.eval (E.cpaExperiment sampleSS
    (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true)
  let g2 := ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
    (ohttpSampleRespKN sampleRespKey sampleRespNonce)
    (ohttpSelectiveBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
  let g3 := ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce
    validResp honestResp A)
  let sameCI := ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
    (ohttpSelectiveBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
      honestResp ctCap A))
  let freshCI := ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
    (ohttpSelectiveBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
      honestResp A))
  have hIdealLe : Game.succProbability g3 ≤
      Game.succProbability sameCI + Game.succProbability freshCI := by
    rw [show sameCI = _ from eval_ohttpBindingSameCiRed E aead sampleRN sampleRespKey
        sampleRespNonce validResp validRespNonce honestResp hHonestValid hRNValid hCtCap A,
      show freshCI = _ from eval_ohttpBindingFreshCiRed E aead sampleRN sampleRespKey
        sampleRespNonce validResp validRespNonce honestResp hRNValid A]
    simp only [g3, bindingIdealGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_add_on_support _ fun keys _ =>
      Game.succProbability_bind_le_add_on_support _ fun encOut _ =>
      Game.succProbability_bind_le_add_on_support _ fun rnStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun kStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun nStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun out _ => ?_
    cases out with
    | none => simp
    | some cand =>
      by_cases hEq : (cand.rn, cand.ct) == (rnStar, aead.encrypt kStar honestResp [] nStar)
      · simp [hEq, Game.succProbability_pure_false]
      · by_cases hSame : cand.rn == rnStar
        · have hneCt : (cand.ct != aead.encrypt kStar honestResp [] nStar) = true :=
            bne_iff_ne.mpr fun hc => hEq (by simp [eq_of_beq hSame, hc])
          simp [hEq, hSame, hneCt]
        · simp [hEq, hSame, bne, Game.succProbability_pure_false, PMF.map, Function.comp_def]
  have h01 := Game.succProbability_le_add_of_advantage_le (g₀ := g0) (g₁ := g1) le_rfl
  have h12 := Game.succProbability_le_add_of_advantage_le (g₀ := g1) (g₁ := g2) le_rfl
  have h23 := Game.succProbability_le_add_of_advantage_le (g₀ := g2) (g₁ := g3) le_rfl
  simp only [Experiment.advantage, eval_ohttpBindingKemRed E sampleSS expKs respKdf aead
      sampleRN validResp infoStar honestResp A,
    eval_ohttpBindingExpKdfRed E sampleSS sampleExpSec expKs respKdf aead sampleRN
      sampleRespKey sampleRespNonce validResp infoStar honestResp hExpCap hExpSupp hRespKnCap A
      false,
    eval_ohttpBindingExpKdfRed E sampleSS sampleExpSec expKs respKdf aead sampleRN
      sampleRespKey sampleRespNonce validResp infoStar honestResp hExpCap hExpSupp hRespKnCap A
      true,
    eval_ohttpBindingRespKdfRed_true E sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce validResp honestResp hRespKnSupp A,
    Bool.false_eq_true, ↓reduceIte]
  calc Game.succProbability g0
      ≤ Game.succProbability g1 + Game.advantage g0 g1 := h01
    _ ≤ (Game.succProbability g2 + Game.advantage g1 g2) + Game.advantage g0 g1 :=
      add_le_add h12 le_rfl
    _ ≤ ((Game.succProbability g3 + Game.advantage g2 g3) + Game.advantage g1 g2) +
        Game.advantage g0 g1 := add_le_add (add_le_add h23 le_rfl) le_rfl
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hIdealLe le_rfl) le_rfl) le_rfl).trans_eq
      (by dsimp only [g0, g1, g2, g3, sameCI, freshCI]; ring)

/-! ### 3. Uniform `n`-indexed strict-PPT and strict oracle-PPT certificates -/

private theorem ohttpSharedExpBindingCrossOracle_polyTime
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        ohttpSharedExpBindingCrossOracle (respKdf p.1.1) (aead p.1.1) (validResp p.1.1)
          p.1.2.1 p.1.2.2 p.2)
      (encProd (encKeyedInput encBits) (encProd encUnit encBits)) encBits := by
  unfold ohttpSharedExpBindingCrossOracle
  realize_ppt

private theorem isPPTOn_runLazyCross
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsPPTOn (encProd encUnary encOHTTPBindingInput) (encSilentOption encOHTTPBindingForgery)
      (fun p => runLazyCross (aead p.1) (sampleRespKey p.1) (sampleRespNonce p.1)
        (validResp p.1) (A p.1) p.2) := by
  have hSampleKN : IsPPTOn encUnary encBits
      (fun n => encProd encBits encBits <$>
        ohttpSampleRespKN (sampleRespKey n) (sampleRespNonce n)) := by
    unfold ohttpSampleRespKN
    realize_ppt
  obtain ⟨cKN, dKN, hKNLen⟩ := hSampleKN.length_le
  unfold runLazyCross
  refine (hA.run_interpret_preprocess_of_cons_le
    (input := encProd encUnary encOHTTPBindingInput) (operationEncoding := encUnit)
    (entryEncoding := encProd encBits encBits)
    (handler := fun p req cache =>
      lazyCrossOracleHandler (aead p.1) (sampleRespKey p.1) (sampleRespNonce p.1)
        (validResp p.1) p.2.encStar req cache)
    (prepare := id) (entryBound := fun p w => 6 * w.length + 10 + cKN * (p.1 + 1) ^ dKN)
    (by realize_ppt)
    (by
      dsimp only [encHandlerCall]
      unfold lazyCrossOracleHandler
      realize_ppt)
    (.const []) (by growth_poly) ?_).map (.fst (encSilentOption encOHTTPBindingForgery) _)
  intro p req cache result hres
  dsimp only [lazyCrossOracleHandler] at hres
  split_ifs at hres with hcond
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
    supp_cases hres with ⟨res, hmemC, rfl⟩
    rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
    · exact Or.inl heq
    · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
        hfresh, pmf_norm] at hmemC
      supp_cases hmemC with ⟨kn, hkn, rfl⟩
      set w := encProd encBits encBits kn
      set q := decOHTTPBindingQuery.decode req.2
      refine Or.inr ⟨(encProd encBits encBits (q.enc, q.rn), w), rfl, ?_⟩
      have hqEnc : q.enc.length ≤ req.2.length := Cslib.Encoding.length_undelimit_le _
      have hqRn : q.rn.length ≤ req.2.length :=
        (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
      have hwLe : w.length ≤ cKN * (p.1 + 1) ^ dKN := by
        simpa [encBits_apply, encUnary_apply] using hKNLen p.1 w
          ((ProbComp.eval_map _ _).symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨kn, hkn, rfl⟩)
      enc_len [hqEnc, hqRn, hwLe]
  · supp_cases hres
    exact Or.inl rfl

private theorem isPPTOn_ohttpSharedExpBindingCrossRun
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsPPTOn (encProd (encProd (encProd encUnary encOHTTPBindingInput) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : ((ℕ × OHTTPBindingInput) × List Bool) × List Bool =>
        (A p.1.1.1 p.1.1.2).run fun req =>
          pure (ohttpSharedExpBindingCrossOracle (respKdf p.1.1.1) (aead p.1.1.1)
            (validResp p.1.1.1) p.1.2 p.2 req)) :=
  hA.isPPTOn_run
    (input := encProd (encProd (encProd encUnary encOHTTPBindingInput) encBits) encBits)
    (operationEncoding := encUnit) (prepare := fun p => p.1.1) (by realize_ppt)
    ((ohttpSharedExpBindingCrossOracle_polyTime respKdf aead validResp hRespKdf hEnc
      hValidResp).comp
      (g := fun p : (((ℕ × OHTTPBindingInput) × List Bool) × List Bool) × (Unit × List Bool) =>
        ((p.1.1.1.1, p.1.1.2, p.1.2), p.2)) (by realize_ppt)).isPPTOn

/-- **Uniform strict-PPT certificate for `ohttpSelectiveBindingKemRed`** over an `n : ℕ`-indexed
primitive, static challenge schedule, and adversary family. -/
theorem isPPTOn_ohttpSelectiveBindingKemRed
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (validResp : ℕ → List Bool → Bool)
    (infoStar honestResp : ℕ → List Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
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
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hInfoStar : ComputableInPolyTime infoStar encUnary encBits)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsPPTOn (encProd encUnary encKEMChallengeBits) encBool
      (fun p => ohttpSelectiveBindingKemRed (expKs p.1) (respKdf p.1) (aead p.1) (sampleRN p.1)
        (validResp p.1) (infoStar p.1) (honestResp p.1) (A p.1) p.2) := by
  have hRun := isPPTOn_ohttpSharedExpBindingCrossRun respKdf aead validResp A hRespKdf hEnc
    hValidResp hA
  unfold ohttpSelectiveBindingKemRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingExpKdfRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpSelectiveBindingExpKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (validResp : ℕ → List Bool → Bool)
    (infoStar honestResp : ℕ → List Bool) (expCap : ℕ → ℕ)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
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
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hInfoStar : ComputableInPolyTime infoStar encUnary encBits)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hExpCap : ComputableInPolyTime expCap encUnary encUnary)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingExpKdfRed (E n) (respKdf n) (aead n) (sampleRN n) (validResp n)
        (infoStar n) (honestResp n) (expCap n) (A n)) := by
  have hRun := isPPTOn_ohttpSharedExpBindingCrossRun respKdf aead validResp A hRespKdf hEnc
    hValidResp hA
  unfold ohttpSelectiveBindingExpKdfRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingRespKdfRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpSelectiveBindingRespKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (validResp : ℕ → List Bool → Bool)
    (honestResp : ℕ → List Bool) (respKnCap : ℕ → ℕ)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hRespKnCap : ComputableInPolyTime respKnCap encUnary encUnary)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingRespKdfRed (E n) (aead n) (sampleRN n) (validResp n) (honestResp n)
        (respKnCap n) (A n)) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall (encProd encUnary encBits) encUnit)
      encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        bindingRespKdfHandler (aead p.1.1) (validResp p.1.1) (respKnCap p.1.1) p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold bindingRespKdfHandler
    realize_ppt
  let encP := encProd (encProd (encProd (encProd (encProd encUnary encBits)
    (encProd encBits encBits)) (encProd encBits encBits)) encBits) encBits
  have hRun : IsOraclePPTOn encP (encSilentOption encOHTTPBindingForgery)
      (fun p : ((((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool)) ×
          List Bool) × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (bindingRespKdfHandler (aead p.1.1.1.1.1) (validResp p.1.1.1.1.1)
              (respKnCap p.1.1.1.1.1) p.1.1.2.1))
          (A p.1.1.1.1.1 ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
            (aead p.1.1.1.1.1).encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1
              (honestResp p.1.1.1.1.1) []
              ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩)) :=
    hA.interpret_preprocess_open (input := encP) (operationEncoding := encUnit)
      (prepare := fun p : ((((ℕ × List Bool) × (List Bool × List Bool)) ×
          (List Bool × List Bool)) × List Bool) × List Bool =>
        (p.1.1.1.1.1, ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
          (aead p.1.1.1.1.1).encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1
            (honestResp p.1.1.1.1.1) []
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩))
      (by dsimp only [encP]; realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (((((ℕ × List Bool) × (List Bool × List Bool)) ×
            (List Bool × List Bool)) × List Bool) × List Bool) × (Unit × List Bool) =>
          ((p.1.1.1.1.1.1, p.1.1.1.2.1), p.2))
        (by dsimp only [encStatelessHandlerCall, encP]; realize_ppt))
  dsimp only [encP] at hRun
  unfold ohttpSelectiveBindingRespKdfRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingSameCiRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. Composes directly with
`NonceCipher.CiphertextIntegrity`. -/
theorem isOraclePPT_ohttpSelectiveBindingSameCiRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) (fun n _ =>
      ohttpSelectiveBindingSameCiRed (E n) (aead n) (sampleRN n) (sampleRespKey n)
        (sampleRespNonce n) (validResp n) (honestResp n) (ctCap n) (A n)) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce validResp A
    hEnc hSampleRespKey hSampleRespNonce hValidResp hA
  unfold ohttpSelectiveBindingSameCiRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingFreshCiRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. Composes directly with
`NonceCipher.CiphertextIntegrity`. -/
theorem isOraclePPT_ohttpSelectiveBindingFreshCiRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) (fun n _ =>
      ohttpSelectiveBindingFreshCiRed (E n) (aead n) (sampleRN n) (sampleRespKey n)
        (sampleRespNonce n) (validResp n) (honestResp n) (A n)) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce validResp A
    hEnc hSampleRespKey hSampleRespNonce hValidResp hA
  unfold ohttpSelectiveBindingFreshCiRed
  realize_ppt

end Cslib.Crypto.Protocols.OHTTP
