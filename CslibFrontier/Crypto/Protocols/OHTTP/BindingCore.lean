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
# OHTTP Request-Response Binding: Concrete Full-Stack Reduction and PPT Certificates

This module formalizes the concrete full-stack **Request-Response Binding** game and tight five-hop
reduction for Oblivious HTTP (M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January
2024, Sections 4.4 and 8; locator not verified). Asymptotic response-layer binding from
`PseudorandomFunctionOn` + `NonceCipher.CiphertextIntegrity` and the defensive missing-`enc`-in-salt
counterexample live in `CslibFrontier.Crypto.Protocols.OHTTP.Binding`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingInput`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingQuery`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingForgery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingCrossOracle`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingExperiment`: concrete full-stack Request-Response Binding
  game and cross-request oracle.
* `Cslib.Crypto.Protocols.OHTTP.ohttpBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingFreshCiRed`: explicit reductions for all five hops.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpBinding_succProb_le`: tight five-hop concrete Request-Response
  Binding bound.
* `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingFreshCiRed`: strict-PPT / oracle-PPT
  certificates for all five concrete reductions.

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

/-! ### 1. Concrete full-stack Request-Response Binding game and reductions -/

/-- Public input handed to a Request-Response Binding adversary: Gateway public key `pk`, target
request encapsulation `encStar`, honest target response nonce `rnStar`, and honest response
ciphertext `ctHonest`. -/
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

/-- Cross-request response oracle: on a query `(enc', rn', resp')` with `enc' ≠ encStar` and
`validResp resp' = true`, derives response keys from `salt = encProd encBits encBits (enc', rn')`
and returns `some (aead.encrypt k resp' [] n)`. -/
@[expose] def ohttpBindingCrossOracle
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

/-- **Concrete full-stack OHTTP Request-Response Binding experiment:** generates `(pk, sk)`,
encapsulates `enc*` and `ss*`, derives `expSec := expKs ss* infoStar`, computes honest response
`ctHonest` at `(enc*, rn*)`, grants adaptive cross-request oracle access for `enc' ≠ enc*`, and
accepts `some cand` iff `(cand.rn, cand.ct) ≠ (rn*, ctHonest)` and `cand.ct` decrypts under
`respKdf expSec (encProd encBits encBits (enc*, cand.rn))`. -/
@[expose] noncomputable def ohttpBindingExperiment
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
    pure (ohttpBindingCrossOracle respKdf aead validResp expSec encOut.1 req)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (encOut.1, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

/-- **Explicit KEM `IND-CPA` reduction** for Request-Response Binding: embeds `ch = (pk, enc*, ss)`
into exporter derivation and runs `ohttpBindingExperiment`'s cross-request oracle and forgery
check. -/
noncomputable def ohttpBindingKemRed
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
    pure (ohttpBindingCrossOracle respKdf aead validResp expSec ch.ct req)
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

/-- **Explicit 1-query HPKE exporter KDF `PRF` reduction** for Request-Response Binding. -/
noncomputable def ohttpBindingExpKdfRed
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
    pure (ohttpBindingCrossOracle respKdf aead validResp expSec encOut.1 req))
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

/-- **Explicit response HKDF `PRF` reduction** for Request-Response Binding: queries the external
`respKdf` PRF oracle on `salt = encProd encBits encBits (enc*, rn*)`, on every admissible
cross-request query `enc' ≠ enc*`, and on the candidate forgery salt `(enc*, cand.rn)`. -/
noncomputable def ohttpBindingRespKdfRed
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

/-- **Explicit 1-query same-nonce `NonceCipher.ciGame` reduction** for Request-Response Binding:
encrypts `honestResp` once via the `INT-CTXT` encryption oracle at `respNonce*`, simulates
cross-request queries locally with independent cached keys, and outputs `⟨cand.ct, [], respNonce*⟩`
when `cand.rn = rn*` and `cand.ct ≠ ctHonest`. -/
noncomputable def ohttpBindingSameCiRed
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

/-- **Explicit 0-query fresh-nonce `NonceCipher.ciGame` reduction** for Request-Response Binding:
generates the honest response locally under independent `(respKey*, respNonce*)`, simulates
cross-request queries locally, and whenever `cand.rn ≠ rn*`, samples a fresh `respNonceCand` and
outputs `⟨cand.ct, [], respNonceCand⟩` against the external `INT-CTXT` key. -/
noncomputable def ohttpBindingFreshCiRed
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

/-! ### 2. Concrete 5-hop proof of `ohttpBinding_succProb_le` -/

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
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) false) =
      ProbComp.eval (ohttpBindingExperiment E expKs respKdf aead sampleRN validResp
        infoStar honestResp A) := by
  simp [KEM.cpaExperiment, ohttpBindingKemRed, ohttpBindingExperiment, pmf_norm]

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
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
        bit) =
      ProbComp.eval (if bit then
        kdfPrfExperiment respKdf sampleExpSec
          (ohttpSampleRespKN sampleRespKey sampleRespNonce)
          (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false
      else
        E.cpaExperiment sampleSS
          (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true) := by
  cases bit
  · simp only [kdfPrfExperiment, ohttpExpAsPair, ohttpBindingExpKdfRed, KEM.cpaExperiment,
      ohttpBindingKemRed, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with keys encOut ss
    have htake := List.take_of_length_le (hExpCap ss)
    simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    peel_binds rnStar out
    cases out with
    | none => simp [runWith_norm]
    | some cand =>
      dsimp only
      split_ifs <;> simp [runWith_norm]
  · simp only [kdfPrfExperiment, ohttpSampleExpAsPair, ohttpBindingExpKdfRed,
      ohttpBindingRespKdfRed, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState,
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
      dsimp only [bindingRespKdfHandler, ohttpBindingCrossOracle]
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
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) =
      ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce
        validResp honestResp A) := by
  simp only [kdfPrfExperiment, ohttpBindingRespKdfRed, bindingIdealGame, runLazyCross,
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
        (ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp
          ctCap A)) =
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
  simp only [ohttpBindingSameCiRed, runWith_norm, pmf_norm]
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
        (ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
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
  simp only [ohttpBindingFreshCiRed, runWith_norm, pmf_norm]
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

/-- **Concrete 5-hop OHTTP Request-Response Binding reduction:** bounds the forgery probability of
any cross-request adversary `A` against `ohttpBindingExperiment` tightly by:
1. KEM `IND-CPA` advantage of `ohttpBindingKemRed`
2. `+` HPKE exporter KDF-PRF advantage of `ohttpBindingExpKdfRed`
3. `+` response HKDF-PRF advantage of `ohttpBindingRespKdfRed` on `salt = enc || response_nonce`
4. `+` 1-query same-nonce AEAD `INT-CTXT` forging probability of `ohttpBindingSameCiRed`
5. `+` 0-query fresh-nonce AEAD `INT-CTXT` forging probability of `ohttpBindingFreshCiRed`. -/
theorem ohttpBinding_succProb_le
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
    Game.succProbability (ProbComp.eval (ohttpBindingExperiment E expKs respKdf aead sampleRN
        validResp infoStar honestResp A)) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS
            (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) false)
          (E.cpaExperiment sampleSS
            (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true) +
        Experiment.advantage
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
            false)
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
            true) +
        Experiment.advantage
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp
            ctCap A))) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
            honestResp A))) := by
  let g0 := ProbComp.eval
    (ohttpBindingExperiment E expKs respKdf aead sampleRN validResp infoStar honestResp A)
  let g1 := ProbComp.eval (E.cpaExperiment sampleSS
    (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true)
  let g2 := ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
    (ohttpSampleRespKN sampleRespKey sampleRespNonce)
    (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
  let g3 := ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce
    validResp honestResp A)
  let sameCI := ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
    (ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp
      ctCap A))
  let freshCI := ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
    (ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp A))
  have hIdealLe : Game.succProbability g3 ≤
      Game.succProbability sameCI + Game.succProbability freshCI := by
    rw [show sameCI = _ from eval_ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce
        validResp validRespNonce honestResp hHonestValid hRNValid hCtCap A,
      show freshCI = _ from eval_ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce
        validResp validRespNonce honestResp hRNValid A]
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
  have hAdv01 : Game.advantage g0 g1 = Experiment.advantage
      (E.cpaExperiment sampleSS
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) false)
      (E.cpaExperiment sampleSS
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true) := by
    simp only [Experiment.advantage, g0, g1, eval_ohttpBindingKemRed]
  have hAdv12 : Game.advantage g1 g2 = Experiment.advantage
      (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A) false)
      (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
        true) := by
    simp only [Experiment.advantage, g1, g2,
      eval_ohttpBindingExpKdfRed E sampleSS sampleExpSec expKs respKdf aead sampleRN sampleRespKey
        sampleRespNonce validResp infoStar honestResp hExpCap hExpSupp hRespKnCap A false,
      eval_ohttpBindingExpKdfRed E sampleSS sampleExpSec expKs respKdf aead sampleRN sampleRespKey
        sampleRespNonce validResp infoStar honestResp hExpCap hExpSupp hRespKnCap A true,
      Bool.false_eq_true, ↓reduceIte]
  have hAdv23 : Game.advantage g2 g3 = Experiment.advantage
      (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
      (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) := by
    simp only [Experiment.advantage, g2, g3,
      eval_ohttpBindingRespKdfRed_true E sampleExpSec respKdf aead sampleRN sampleRespKey
        sampleRespNonce validResp honestResp hRespKnSupp A]
  rw [hAdv01] at h01
  rw [hAdv12] at h12
  rw [hAdv23] at h23
  calc Game.succProbability g0
      ≤ Game.succProbability g1 + _ := h01
    _ ≤ (Game.succProbability g2 + _) + _ := add_le_add h12 le_rfl
    _ ≤ ((Game.succProbability g3 + _) + _) + _ := add_le_add (add_le_add h23 le_rfl) le_rfl
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hIdealLe le_rfl) le_rfl) le_rfl).trans_eq (by ring)

/-! ### 3. Direct strict-PPT and strict oracle-PPT certificates for concrete reductions -/

private theorem ohttpBindingCrossOracle_polyTime
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool)
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hValidResp : ComputableInPolyTime validResp encBits encBool) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (Unit × List Bool) =>
        ohttpBindingCrossOracle respKdf aead validResp p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) (encProd encUnit encBits)) encBits := by
  unfold ohttpBindingCrossOracle
  realize_ppt

private theorem isPPTOn_runLazyCross
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) {respKnCap : ℕ}
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSampleRespKey : IsPPTOn encUnit encBits (fun _ => sampleRespKey))
    (hSampleRespNonce : IsPPTOn encUnit encBits (fun _ => sampleRespNonce))
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery)
      (runLazyCross aead sampleRespKey sampleRespNonce validResp A) := by
  have hSampleKN : IsPPTOn encUnit encBits
      (fun _ => encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce) := by
    unfold ohttpSampleRespKN
    realize_ppt
  have hHandler : IsPPTOn
      (encHandlerCall encOHTTPBindingInput encUnit (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨inp, req, cache⟩ =>
        lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar req
          cache) := by
    dsimp only [encHandlerCall]
    unfold lazyCrossOracleHandler
    realize_ppt
  have hRun : IsPPTOn encOHTTPBindingInput
      (encProd (encSilentOption encOHTTPBindingForgery) (encList (encProd encBits encBits)))
      (fun inp =>
        ((A inp).runState
          (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar)).run
            []) := by
    refine hA.run_interpret_preprocess_of_cons_le (input := encOHTTPBindingInput)
      (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
      (handler := fun inp req cache =>
        lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar req cache)
      (prepare := id) (entryBound := fun _ w => 6 * w.length + 10 + respKnCap)
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro inp req cache result hres
    dsimp only [lazyCrossOracleHandler] at hres
    split_ifs at hres with hcond
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
      supp_cases hres with ⟨res, hmemC, rfl⟩
      rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
      · exact Or.inl heq
      · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
          hfresh, ohttpSampleRespKN, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
          pmf_norm] at hmemC
        supp_cases hmemC with ⟨k, hk, n, hn, rfl⟩
        set w := encProd encBits encBits (k, n)
        set q := decOHTTPBindingQuery.decode req.2
        refine Or.inr ⟨(encProd encBits encBits (q.enc, q.rn), w), rfl, ?_⟩
        have hqEnc : q.enc.length ≤ req.2.length := Cslib.Encoding.length_undelimit_le _
        have hqRn : q.rn.length ≤ req.2.length :=
          (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
        have hwLe : w.length ≤ respKnCap := hRespKnSupp k hk n hn
        enc_len [hqEnc, hqRn, hwLe]
    · supp_cases hres
      exact Or.inl rfl
  unfold runLazyCross
  exact hRun.map (.fst (encSilentOption encOHTTPBindingForgery) _)

private theorem isPPTOn_ohttpBindingCrossRun
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn (encProd (encProd encOHTTPBindingInput encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : (OHTTPBindingInput × List Bool) × List Bool =>
        (A p.1.1).run fun req =>
          pure (ohttpBindingCrossOracle respKdf aead validResp p.1.2 p.2 req)) :=
  hA.isPPTOn_run (input := encProd (encProd encOHTTPBindingInput encBits) encBits)
    (operationEncoding := encUnit) (prepare := fun p => p.1.1) (by realize_ppt)
    ((ohttpBindingCrossOracle_polyTime respKdf aead validResp hRespKdf hEnc hValidResp).comp
      (g := fun p : ((OHTTPBindingInput × List Bool) × List Bool) × (Unit × List Bool) =>
        ((p.1.1.2, p.1.2), p.2)) (by realize_ppt)).isPPTOn

/-- **Strict-PPT certificate for `ohttpBindingKemRed`.** -/
theorem isPPTOn_ohttpBindingKemRed
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hExpKs : ComputableInPolyTime (fun p : List Bool × List Bool => expKs p.1 p.2)
      (encProd encBits encBits) encBits)
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn encKEMChallengeBits encBool
      (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) := by
  have hRun := isPPTOn_ohttpBindingCrossRun respKdf aead validResp A hRespKdf hEnc hValidResp hA
  unfold ohttpBindingKemRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingExpKdfRed`.** -/
theorem isOraclePPTOn_ohttpBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool) (expCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit encBool
      (fun _ => ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp
        expCap A) := by
  have hRun := isPPTOn_ohttpBindingCrossRun respKdf aead validResp A hRespKdf hEnc hValidResp hA
  unfold ohttpBindingExpKdfRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingRespKdfRed`.** -/
theorem isOraclePPTOn_ohttpBindingRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (honestResp : List Bool) (respKnCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit encBool
      (fun _ => ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encBits encUnit) encBits
      (fun p : List Bool × (Unit × List Bool) =>
        bindingRespKdfHandler aead validResp respKnCap p.1 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold bindingRespKdfHandler
    realize_ppt
  have hRun : IsOraclePPTOn
      (encProd (encProd (encProd (encProd encUnit (encProd encBits encBits))
        (encProd encBits encBits)) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : (((Unit × (List Bool × List Bool)) × (List Bool × List Bool)) × List Bool) ×
          List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (bindingRespKdfHandler aead validResp respKnCap p.1.1.2.1))
          (A ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
            aead.encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1 honestResp []
              ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩)) :=
    hA.interpret_preprocess_open
      (input := encProd (encProd (encProd (encProd encUnit (encProd encBits encBits))
        (encProd encBits encBits)) encBits) encBits)
      (operationEncoding := encUnit)
      (prepare := fun p : (((Unit × (List Bool × List Bool)) × (List Bool × List Bool)) ×
          List Bool) × List Bool =>
        ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
          aead.encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1 honestResp []
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩)
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : ((((Unit × (List Bool × List Bool)) × (List Bool × List Bool)) ×
            List Bool) × List Bool) × (Unit × List Bool) => (p.1.1.1.2.1, p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold ohttpBindingRespKdfRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingSameCiRed`.** -/
theorem isOraclePPTOn_ohttpBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ} (ctCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hSampleRespKey : IsPPTOn encUnit encBits (fun _ => sampleRespKey))
    (hSampleRespNonce : IsPPTOn encUnit encBits (fun _ => sampleRespNonce))
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit (encSilentOption (encForgery encBits encBits encBits))
      (fun _ => ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
        honestResp ctCap A) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce validResp A
    hEnc hSampleRespKey hSampleRespNonce hRespKnSupp hValidResp hA
  unfold ohttpBindingSameCiRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingFreshCiRed`.** -/
theorem isOraclePPTOn_ohttpBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ}
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hSampleRespKey : IsPPTOn encUnit encBits (fun _ => sampleRespKey))
    (hSampleRespNonce : IsPPTOn encUnit encBits (fun _ => sampleRespNonce))
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit (encSilentOption (encForgery encBits encBits encBits))
      (fun _ => ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
        honestResp A) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce validResp A
    hEnc hSampleRespKey hSampleRespNonce hRespKnSupp hValidResp hA
  unfold ohttpBindingFreshCiRed
  realize_ppt

end Cslib.Crypto.Protocols.OHTTP
