/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# OHTTP Relay-Obliviousness, Two-Client Unlinkability, and Target Anonymity

This module formalizes word-level security games and certified concrete reductions for Oblivious
HTTP (M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 2, 4,
and 8; locator not verified), composing `CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity`,
`CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA`, and `CslibFrontier.Tactic.GameHop`:

1. **Modular Relay-Obliviousness (`ohttpRelayIndepRespExperiment`, `ohttpRelayIndepResp_adv_le`):**
   Given an active malicious Relay with adaptive Gateway `OpenBase` decryption oracle access
   (excluding the challenge request) and an independent response key/nonce, Relay-Obliviousness
   reduces directly to `HPKE.hpkeBaseIndCca2Experiment` (via `ohttpRelayToHpkeBaseRed`) plus
   1-query `NonceCipher.cpaExperiment` adapted through `adCPACodec` (via `ohttpRelayToRespCpaRed`),
   paired with uniform `n : ℕ`-indexed strict oracle-PPT certificates
   (`isOraclePPT_ohttpRelayToHpkeBaseRed_choose`, `isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess`,
   `isOraclePPT_ohttpRelayToRespCpaRed`, where `isOraclePPT_ohttpRelayToRespCpaRed` directly
   discharges `NonceCipher.INDCPAAD`).
   The coupled RFC 9458 reduction (including HPKE exporter and `salt = enc || response_nonce`
   HKDF hops) builds on these records in `CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled`.
2. **Two-Client Relay Unlinkability (`ohttpRelayUnlinkExperiment`, `ohttpRelayUnlink_adv_le`):**
   An active malicious Relay observing two clients' encapsulated request-response sessions cannot
   distinguish `(id₀ ↦ (req₀, resp₀), id₁ ↦ (req₁, resp₁))` from the swapped assignment, proved via
   a 2-hybrid reduction (`game_trans`) to single-session `ohttpRelayExperiment` with uniform
   `n : ℕ`-indexed strict oracle-PPT certificates (`ohttpRelayUnlinkRed₀`, `ohttpRelayUnlinkRed₁`).
3. **Target Anonymity & Defensive Leakage Counterexample (`ohttpTargetAnonExperiment`,
   `ohttpTargetAnonSwapExperiment`, `ohttpTargetAnon_advantage_eq_zero`,
   `ohttpTargetAnonSwap_advantage_eq_zero`, `ohttpTargetAnon_broken_of_leaked_clientId`):**
   A malicious Target/Gateway holding `sk` learns zero information linking a decrypted request to
   its originating client when the honest Relay strips client identities (and shuffles concurrent
   requests). Conversely, if client identity leaks into the request header/info, an explicit Target
   adversary achieves exact advantage `1`.

## Scope and model boundaries

The Relay-Obliviousness and Unlinkability advantage inequalities (`ohttpRelayIndepResp_adv_le`,
`ohttpRelayUnlink_adv_le`) are fixed-instance concrete reduction bounds (`Experiment.advantage ...
≤ ...`) over word-level `KEM`, KDF, and `NonceCipher` abstractions (matching
`CslibFrontier/Crypto/Protocols/HPKE/BaseSecurity.lean`). All four explicit reductions carry seven
uniform `n : ℕ`-indexed strict oracle-PPT phase certificates (`choose`/`guess` for each of the three
two-phase reductions plus `ohttpRelayToRespCpaRed`, concluding `IsOraclePPT` / `IsOraclePPTOn` on
unary `n`), avoiding `encUnit`-collapsed constant clocks and composing directly with uniform
asymptotic assumptions such as `NonceCipher.INDCPAAD`. Request-response binding
(`CslibFrontier/Crypto/Protocols/OHTTP/Binding.lean`), coupled RFC 9458 Relay reductions
(`CslibFrontier/Crypto/Protocols/OHTTP/RelayCoupled.lean`), and single-stream AEAD-layer Chunked
OHTTP security (`CslibFrontier/Crypto/Protocols/OHTTP/ChunkedSecurity.lean`) live in sibling
modules.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayChallenge`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayAdv`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayIndepRespExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayExperiment`: Relay-Obliviousness records and games.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayToHpkeBaseRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayToRespCpaRed`: explicit HPKE Base IND-CCA and response
  AEAD CPA reductions for `ohttpRelayIndepRespExperiment`.
* `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayUnlinkChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayUnlinkChallenge`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayUnlinkAdv`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlinkExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlinkRed₀`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlinkRed₁`: two-client Relay Unlinkability game and
  reductions.
* `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonSwapExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonLeakedExperiment`: Target Anonymity games and
  missing-stripping counterexample experiment.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayIndepResp_adv_le`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayToHpkeBaseRed_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayToRespCpaRed`: modular Relay-Obliviousness
  concrete reduction and uniform `n`-indexed oracle-PPT certificates (the response CPA certificate
  directly discharges `NonceCipher.INDCPAAD`).
* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlink_adv_le`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayUnlinkRed₀_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayUnlinkRed₀_guess`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayUnlinkRed₁_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayUnlinkRed₁_guess`: two-client Relay
  Unlinkability concrete reduction and uniform `n`-indexed oracle-PPT certificates.
* `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnon_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonSwap_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnon_broken_of_leaked_clientId`: Target Anonymity
  theorems and missing-stripping counterexample.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 2, 4.3–4.4,
  and 8 (locator not verified).
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Section 6.1 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 5.5 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.NonceCipher (adCPACodec encValidPairInput)
open scoped NNReal

/-! ### 1. Records, encodings, and Relay-Obliviousness games -/

/-- Phase-1 challenge choice of an OHTTP Relay-Obliviousness adversary. -/
structure OHTTPRelayChoice where
  /-- Left challenge request plaintext (`bit = false`). -/
  req₀ : List Bool
  /-- Right challenge request plaintext (`bit = true`). -/
  req₁ : List Bool
  /-- Left challenge response plaintext (`bit = false`). -/
  resp₀ : List Bool
  /-- Right challenge response plaintext (`bit = true`). -/
  resp₁ : List Bool
  /-- OHTTP header-bound HPKE `info`. -/
  info : List Bool
  /-- Request AEAD associated data (`[]` in RFC 9458). -/
  aad : List Bool
  /-- Adversary state forwarded from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayChoice`. -/
enc_structure encOHTTPRelayChoice : OHTTPRelayChoice where
  req₀ : encBits, req₁ : encBits, resp₀ : encBits, resp₁ : encBits,
  info : encBits, aad : encBits, state : encBits

/-- Phase-2 challenge transcript delivered to an OHTTP Relay-Obliviousness adversary. -/
structure OHTTPRelayChallenge where
  /-- Saved Phase-1 adversary state. -/
  state : List Bool
  /-- Encapsulated HPKE KEM ciphertext `enc*`. -/
  enc : List Bool
  /-- Encapsulated request AEAD ciphertext `ctReq*`. -/
  ctReq : List Bool
  /-- Gateway random `response_nonce*`. -/
  responseNonce : List Bool
  /-- Encapsulated response AEAD ciphertext `ctResp*`. -/
  ctResp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayChallenge`. -/
enc_structure encOHTTPRelayChallenge : OHTTPRelayChallenge where
  state : encBits, enc : encBits, ctReq : encBits, responseNonce : encBits, ctResp : encBits

/-- Two-stage adaptive malicious Relay adversary for OHTTP Relay-Obliviousness, granted Gateway
`OpenBase` decryption oracle access in both phases (excluding the challenge request in Phase 2). -/
structure OHTTPRelayAdv where
  /-- Phase 1: given Gateway `pk` and `OpenBase` oracle, output `OHTTPRelayChoice`. -/
  choose : List Bool → FunctionOracleComp Unit OHTTPRelayChoice
  /-- Phase 2: given `OHTTPRelayChallenge` and `OpenBase` oracle (excluding challenge), guess. -/
  guess : OHTTPRelayChallenge → FunctionOracleComp Unit Bool

/-- Modular Relay-Obliviousness experiment with independent response key/nonce: request uses real
HPKE Base `(E, reqKs, aead)` with adaptive Phase-1/Phase-2 `OpenBase` oracles, while response uses
fresh `respKey ← sampleRespKey`, `rn ← sampleRN`, `respNonce ← sampleRespNonce`. -/
@[expose] noncomputable def ohttpRelayIndepRespExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn.2
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey (if bit then choice.resp₁ else choice.resp₀) [] respNonce
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
      pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req)
  else
    return false

/-- **Coupled RFC 9458 Relay-Obliviousness experiment:** request is sealed with HPKE Base
`(E, reqKs, aead)`, exporter secret `expSec := expKs ss* info`, response keys are derived via
`respKdf expSec (encProd encBits encBits (enc*, rn*))`, and response is sealed with `aead` under
empty AAD, with adaptive Phase-1/Phase-2 Gateway `OpenBase` decryption oracles. -/
@[expose] noncomputable def ohttpRelayExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn.2
    let expSec := expKs encOut.2 choice.info
    let rn ← sampleRN
    let respKN := respKdf expSec (encProd encBits encBits (encOut.1, rn))
    let ctResp := aead.encrypt respKN.1 (if bit then choice.resp₁ else choice.resp₀) [] respKN.2
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
      pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req)
  else
    return false

/-! ### 2. Modular Relay-Obliviousness reduction (HPKE Base IND-CCA + Response AEAD CPA) -/

private structure RelayToHpkeState where
  resp₀ : List Bool
  resp₁ : List Bool
  advState : List Bool
  deriving DecidableEq

private dec_structure encRelayToHpkeState decRelayToHpkeState : RelayToHpkeState where
  resp₀ : Decoder.bits, resp₁ : Decoder.bits, advState : Decoder.bits

/-- Explicit reduction from `ohttpRelayIndepRespExperiment` (request hop) directly to
`HPKE.hpkeBaseIndCca2Experiment`: forwards both Phase-1 and Phase-2 `OpenBase` queries verbatim
and encrypts `resp₀` locally under independent `(sampleRN, sampleRespKey, sampleRespNonce)`. -/
noncomputable def ohttpRelayToHpkeBaseRed
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv) : HPKEBaseCCAAdv where
  choose pk := do
    let choice ← A.choose pk
    return ⟨choice.req₀, choice.req₁, choice.info, choice.aad,
      encRelayToHpkeState ⟨choice.resp₀, choice.resp₁, choice.state⟩⟩
  guess state encStar ctReq := do
    let st := decRelayToHpkeState.decode state
    if validResp st.resp₀ st.resp₁ then
      let rn ← ProbOracleComp.sample sampleRN
      let respKey ← ProbOracleComp.sample sampleRespKey
      let respNonce ← ProbOracleComp.sample sampleRespNonce
      let ctResp := aead.encrypt respKey st.resp₀ [] respNonce
      A.guess ⟨st.advState, encStar, ctReq, rn, ctResp⟩
    else
      return false

/-- Explicit 1-query reduction from `ohttpRelayIndepRespExperiment` (response hop) directly to
word-level `NonceCipher.cpaExperiment` via `adCPACodec`: generates Gateway keys and HPKE Base
request encryption locally, queries the response CPA oracle once on `(resp₀, resp₁, [], respNonce)`,
and simulates both phases of `OpenBase` locally. -/
noncomputable def ohttpRelayToRespCpaRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (ctPad : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← ProbOracleComp.sample (E.encaps keys.1)
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
    let rn ← ProbOracleComp.sample sampleRN
    let respNonce ← ProbOracleComp.sample sampleRespNonce
    let raw ← List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1) <$>
      ProbOracleComp.query ((), delimit choice.resp₀ ++ delimit choice.resp₁ ++ delimit [] ++
        respNonce)
    match (Decoder.option Decoder.bits).decode raw with
    | none => return false
    | some ctResp =>
      ProbOracleComp.sample ((A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
        pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req))
  else
    return false

private noncomputable def relayIndepRespMid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey choice.resp₀ [] respNonce
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
      pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req)
  else
    return false

private theorem eval_ohttpRelayToHpkeBaseRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (hpkeBaseIndCca2Experiment E reqKs aead validReq
        (ohttpRelayToHpkeBaseRed aead sampleRN sampleRespKey sampleRespNonce validResp A) bit) =
      ProbComp.eval (if bit then
          relayIndepRespMid E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq validResp A
        else
          ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
            validReq validResp A false) := by
  cases bit <;>
    simp only [hpkeBaseIndCca2Experiment, ohttpRelayToHpkeBaseRed, relayIndepRespMid,
      ohttpRelayIndepRespExperiment, decRelayToHpkeState.decode_enc, Bool.false_eq_true,
      ↓reduceIte, runWith_norm, pmf_norm] <;>
    refine congrArg (PMF.bind _) (funext fun keys =>
      congrArg (PMF.bind _) (funext fun choice => ?_)) <;>
    cases validReq choice.req₀ choice.req₁ <;> cases validResp choice.resp₀ choice.resp₁ <;>
    simp [runWith_norm, pmf_norm, PMF.map, PMF.bind_const]

private theorem eval_ohttpRelayToRespCpaRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (validRespNonce : List Bool → Bool)
    {ctPad : ℕ}
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtPad : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ m n,
      (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (aead.cpaExperiment sampleRespKey validResp validRespNonce
        (adCPACodec.adapt (ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespNonce
          validReq validResp ctPad A)) bit) =
      ProbComp.eval (if bit then
          ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
            validReq validResp A true
        else
          relayIndepRespMid E reqKs aead sampleRN sampleRespKey sampleRespNonce
            validReq validResp A) := by
  rw [NonceCipher.eval_cpaExperiment]
  simp_rw [adCPACodec.runWith_adapt]
  cases bit <;>
    simp only [ohttpRelayToRespCpaRed, ohttpRelayIndepRespExperiment, relayIndepRespMid,
      Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm] <;>
    (pmf_swap with keys choice;
     cases hvr : validReq choice.req₀ choice.req₁ <;>
       cases hvs : validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, pmf_norm, PMF.map, PMF.bind_const];
     peel_binds respKey encOut rn respNonce;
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

/-- **Modular OHTTP Relay-Obliviousness reduction (HPKE Base IND-CCA + Response AEAD CPA):**
under independent response keys, the Relay's distinguishing advantage in
`ohttpRelayIndepRespExperiment` is bounded by the Base-mode HPKE `IND-CCA2` advantage of
`ohttpRelayToHpkeBaseRed` plus the 1-query response AEAD `IND-CPA-AD` advantage of
`ohttpRelayToRespCpaRed`. -/
theorem ohttpRelayIndepResp_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (validRespNonce : List Bool → Bool)
    {ctPad : ℕ}
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtPad : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ m n,
      (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayAdv) :
    Experiment.advantage
        (ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
          validReq validResp A false)
        (ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
          validReq validResp A true) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment E reqKs aead validReq
            (ohttpRelayToHpkeBaseRed aead sampleRN sampleRespKey sampleRespNonce validResp A) false)
          (hpkeBaseIndCca2Experiment E reqKs aead validReq
            (ohttpRelayToHpkeBaseRed aead sampleRN sampleRespKey sampleRespNonce validResp A) true) +
        Experiment.advantage
          (aead.cpaExperiment sampleRespKey validResp validRespNonce
            (adCPACodec.adapt (ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespNonce
              validReq validResp ctPad A)) false)
          (aead.cpaExperiment sampleRespKey validResp validRespNonce
            (adCPACodec.adapt (ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespNonce
              validReq validResp ctPad A)) true) := by
  simp only [Experiment.advantage,
    eval_ohttpRelayToHpkeBaseRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp A false,
    eval_ohttpRelayToHpkeBaseRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp A true,
    eval_ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp validRespNonce hRNValid hCtPad A false,
    eval_ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp validRespNonce hRNValid hCtPad A true,
    Bool.false_eq_true, ↓reduceIte]
  exact Game.advantage_triangle _ _ _

/-! ### 3. Uniform `n`-indexed PPT efficiency certificates for modular Relay-Obliviousness -/

/-- Uniform polynomial-time computability of the HPKE Base Phase-1 decryption oracle
`hpkeBasePhase1Oracle` over a security-parameter-indexed family `(E, reqKs, aead)`. -/
theorem ohttpHpkePhase1Oracle_polyTime
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        hpkeBasePhase1Oracle (E p.1.1) (reqKs p.1.1) (aead p.1.1) p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encProd encUnit encBits)) encBits := by
  have heq :
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        hpkeBasePhase1Oracle (E p.1.1) (reqKs p.1.1) (aead p.1.1) p.1.2 p.2) =
      (fun p =>
        let q := decHPKEBaseQuery.decode p.2.2
        encSilentOption encBits (match (E p.1.1).decaps p.1.2 q.enc with
          | none => none
          | some ss =>
            let kn := reqKs p.1.1 ss q.info
            (aead p.1.1).decrypt kn.1 q.ct q.aad kn.2)) := by
    funext ⟨⟨n, sk⟩, req⟩
    simp only [hpkeBasePhase1Oracle, hpkeBaseOpenFn]
    cases (E n).decaps sk (decHPKEBaseQuery.decode req.2).enc <;> rfl
  rw [heq]
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayToHpkeBaseRed.choose`** over an
`n : ℕ`-indexed primitive and adversary family. -/
theorem isOraclePPT_ohttpRelayToHpkeBaseRed_choose
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → List Bool → Bool) (A : ℕ → OHTTPRelayAdv)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsOraclePPT encHPKEBaseChoice (fun n pk =>
      (ohttpRelayToHpkeBaseRed (aead n) (sampleRN n) (sampleRespKey n) (sampleRespNonce n)
        (validResp n) (A n)).choose pk) := by
  unfold ohttpRelayToHpkeBaseRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayToHpkeBaseRed.guess`** over an
`n : ℕ`-indexed primitive and adversary family. -/
theorem isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → List Bool → Bool) (A : ℕ → OHTTPRelayAdv)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encTripleBits) encBool
      (fun p => (ohttpRelayToHpkeBaseRed (aead p.1) (sampleRN p.1) (sampleRespKey p.1)
        (sampleRespNonce p.1) (validResp p.1) (A p.1)).guess p.2.1 p.2.2.1 p.2.2.2) := by
  unfold ohttpRelayToHpkeBaseRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayToRespCpaRed`** over an `n : ℕ`-indexed
primitive, padding schedule, and adversary family. Composes directly with `NonceCipher.INDCPAAD`. -/
theorem isOraclePPT_ohttpRelayToRespCpaRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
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
    (hKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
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
      ohttpRelayToRespCpaRed (E n) (reqKs n) (aead n) (sampleRN n) (sampleRespNonce n)
        (validReq n) (validResp n) (ctPad n) (A n)) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hKs hDec
  have hPhase1 : IsPPTOn encKeyPairInput encOHTTPRelayChoice
      (fun p => ((A p.1).choose p.2.1).run fun req =>
        pure (hpkeBasePhase1Oracle (E p.1) (reqKs p.1) (aead p.1) p.2.2 req)) :=
    hChoose.on.isPPTOn_run (operationEncoding := encUnit)
      (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.1)) (by realize_ppt)
      (hO1.comp (g := fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        ((p.1.1, p.1.2.2), p.2)) (by realize_ppt)).isPPTOn
  have hO2 : ComputableInPolyTime
      (fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
          (Unit × List Bool) =>
        hpkeBasePhase2Oracle (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
          p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd
        (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
          encBits)
        (encProd encUnit encBits)) encBits := by
    have heq :
        (fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
            (Unit × List Bool) =>
          hpkeBasePhase2Oracle (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
            p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) =
        (fun p =>
          let q := decHPKEBaseQuery.decode p.2.2
          if q == ⟨p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2⟩ then []
          else hpkeBasePhase1Oracle (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
            p.1.1.1.1.1.2 p.2) := rfl
    rw [heq]
    realize_ppt
  have hPhase2 : IsPPTOn
      (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
        encOHTTPRelayChallenge)
      encBool
      (fun p => ((A p.1.1.1.1.1).guess p.2).run fun req =>
        pure (hpkeBasePhase2Oracle (E p.1.1.1.1.1) (reqKs p.1.1.1.1.1) (aead p.1.1.1.1.1)
          p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.ctReq req)) :=
    hGuess.isPPTOn_run
      (input := encProd
        (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
        encOHTTPRelayChallenge)
      (operationEncoding := encUnit)
      (prepare := fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) ×
          OHTTPRelayChallenge => (p.1.1.1.1.1, p.2))
      (by realize_ppt)
      (hO2.comp (g := fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) ×
          OHTTPRelayChallenge) × (Unit × List Bool) =>
        ((((((p.1.1.1.1.1.1, p.1.1.1.1.1.2), p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.1.2.ctReq),
          p.2)) (by realize_ppt)).isPPTOn
  unfold ohttpRelayToRespCpaRed
  realize_ppt

/-! ### 4. Two-Client Relay Unlinkability -/

/-- Phase-1 challenge choice of a two-client OHTTP Relay Unlinkability adversary. -/
structure OHTTPRelayUnlinkChoice where
  /-- Client-0 (in world `false`) / Client-1 (in world `true`) request. -/
  req₀ : List Bool
  /-- Client-1 (in world `false`) / Client-0 (in world `true`) request. -/
  req₁ : List Bool
  /-- Response paired with `req₀`. -/
  resp₀ : List Bool
  /-- Response paired with `req₁`. -/
  resp₁ : List Bool
  /-- Common OHTTP request `info`. -/
  info : List Bool
  /-- Common request AAD (`[]` in RFC 9458). -/
  aad : List Bool
  /-- Saved Phase-1 adversary state. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayUnlinkChoice`. -/
enc_structure encOHTTPRelayUnlinkChoice : OHTTPRelayUnlinkChoice where
  req₀ : encBits, req₁ : encBits, resp₀ : encBits, resp₁ : encBits,
  info : encBits, aad : encBits, state : encBits

/-- Phase-2 transcript of two concurrent OHTTP client sessions observed by the Relay. -/
structure OHTTPRelayUnlinkChallenge where
  /-- Saved adversary state. -/
  state : List Bool
  /-- Client 0 encapsulated session `(enc₀, ctReq₀, rn₀, ctResp₀)`. -/
  session₀ : OHTTPRelayChallenge
  /-- Client 1 encapsulated session `(enc₁, ctReq₁, rn₁, ctResp₁)`. -/
  session₁ : OHTTPRelayChallenge
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayUnlinkChallenge`. -/
enc_structure encOHTTPRelayUnlinkChallenge : OHTTPRelayUnlinkChallenge where
  state : encBits, session₀ : encOHTTPRelayChallenge, session₁ : encOHTTPRelayChallenge

/-- Two-stage adaptive Relay Unlinkability adversary observing two clients' sessions. -/
structure OHTTPRelayUnlinkAdv where
  /-- Phase 1: given Gateway `pk` and `OpenBase` oracle, output `OHTTPRelayUnlinkChoice`. -/
  choose : List Bool → FunctionOracleComp Unit OHTTPRelayUnlinkChoice
  /-- Phase 2: given both sessions and `OpenBase` oracle excluding both challenge requests,
  guess. -/
  guess : OHTTPRelayUnlinkChallenge → FunctionOracleComp Unit Bool

/-- Phase-2 Gateway decryption oracle excluding TWO challenge requests `q₀` and `q₁`. -/
@[expose] def ohttpUnlinkPhase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk : List Bool) (q₀ q₁ : HPKEBaseQuery) (req : Unit × List Bool) : List Bool :=
  let q := decHPKEBaseQuery.decode req.2
  if q == q₀ || q == q₁ then []
  else encSilentOption encBits (hpkeBaseOpenFn E reqKs aead sk q)

/-- **Two-Client OHTTP Relay Unlinkability experiment:** in world `false`, Client 0 sends
`(req₀, resp₀)` and Client 1 sends `(req₁, resp₁)`; in world `true`, their sessions are swapped
so Client 0 sends `(req₁, resp₁)` and Client 1 sends `(req₀, resp₀)`. The Relay has adaptive
Gateway `OpenBase` decryption oracle access excluding both challenge requests. -/
@[expose] noncomputable def ohttpRelayUnlinkExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayUnlinkAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let enc₀ ← E.encaps keys.1
    let rkn₀ := reqKs enc₀.2 choice.info
    let ctReq₀ := aead.encrypt rkn₀.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn₀.2
    let rn₀ ← sampleRN
    let respKN₀ := respKdf (expKs enc₀.2 choice.info) (encProd encBits encBits (enc₀.1, rn₀))
    let ctResp₀ := aead.encrypt respKN₀.1 (if bit then choice.resp₁ else choice.resp₀) [] respKN₀.2
    let enc₁ ← E.encaps keys.1
    let rkn₁ := reqKs enc₁.2 choice.info
    let ctReq₁ := aead.encrypt rkn₁.1 (if bit then choice.req₀ else choice.req₁) choice.aad rkn₁.2
    let rn₁ ← sampleRN
    let respKN₁ := respKdf (expKs enc₁.2 choice.info) (encProd encBits encBits (enc₁.1, rn₁))
    let ctResp₁ := aead.encrypt respKN₁.1 (if bit then choice.resp₀ else choice.resp₁) [] respKN₁.2
    (A.guess ⟨choice.state, ⟨[], enc₀.1, ctReq₀, rn₀, ctResp₀⟩,
        ⟨[], enc₁.1, ctReq₁, rn₁, ctResp₁⟩⟩).run fun req =>
      pure (ohttpUnlinkPhase2Oracle E reqKs aead keys.2
        ⟨enc₀.1, choice.info, choice.aad, ctReq₀⟩ ⟨enc₁.1, choice.info, choice.aad, ctReq₁⟩ req)
  else
    return false

private structure UnlinkRedState where
  pk : List Bool
  req₁ : List Bool
  resp₁ : List Bool
  info : List Bool
  aad : List Bool
  advState : List Bool
  deriving DecidableEq

private dec_structure encUnlinkRedState decUnlinkRedState : UnlinkRedState where
  pk : Decoder.bits, req₁ : Decoder.bits, resp₁ : Decoder.bits,
  info : Decoder.bits, aad : Decoder.bits, advState : Decoder.bits

private def filterQueryHandler (pad : ℕ) (forbid : HPKEBaseQuery) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEBaseQuery.decode req.2
  if q == forbid then pure []
  else List.take (q.ct.length + pad + 1) <$> ProbOracleComp.query req

/-- Explicit reduction for Hop 1 of Two-Client Relay Unlinkability (switching Client 0 from
`(req₀, resp₀)` to `(req₁, resp₁)` while simulating Client 1 with `(req₁, resp₁)` locally). -/
noncomputable def ohttpRelayUnlinkRed₀
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (pad : ℕ) (A : OHTTPRelayUnlinkAdv) : OHTTPRelayAdv where
  choose pk := do
    let choice ← A.choose pk
    return ⟨choice.req₀, choice.req₁, choice.resp₀, choice.resp₁, choice.info, choice.aad,
      encUnlinkRedState ⟨pk, choice.req₁, choice.resp₁, choice.info, choice.aad, choice.state⟩⟩
  guess ch := do
    let st := decUnlinkRedState.decode ch.state
    let enc₁ ← ProbOracleComp.sample (E.encaps st.pk)
    let rkn₁ := reqKs enc₁.2 st.info
    let ctReq₁ := aead.encrypt rkn₁.1 st.req₁ st.aad rkn₁.2
    let rn₁ ← ProbOracleComp.sample sampleRN
    let respKN₁ := respKdf (expKs enc₁.2 st.info) (encProd encBits encBits (enc₁.1, rn₁))
    let ctResp₁ := aead.encrypt respKN₁.1 st.resp₁ [] respKN₁.2
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (filterQueryHandler pad ⟨enc₁.1, st.info, st.aad, ctReq₁⟩))
      (A.guess ⟨st.advState, ⟨[], ch.enc, ch.ctReq, ch.responseNonce, ch.ctResp⟩,
        ⟨[], enc₁.1, ctReq₁, rn₁, ctResp₁⟩⟩)

/-- Explicit reduction for Hop 2 of Two-Client Relay Unlinkability (switching Client 1 from
`(req₀, resp₀)` to `(req₁, resp₁)` while simulating Client 0 with `(req₁, resp₁)` locally). -/
noncomputable def ohttpRelayUnlinkRed₁
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (pad : ℕ) (A : OHTTPRelayUnlinkAdv) : OHTTPRelayAdv where
  choose pk := do
    let choice ← A.choose pk
    return ⟨choice.req₀, choice.req₁, choice.resp₀, choice.resp₁, choice.info, choice.aad,
      encUnlinkRedState ⟨pk, choice.req₁, choice.resp₁, choice.info, choice.aad, choice.state⟩⟩
  guess ch := do
    let st := decUnlinkRedState.decode ch.state
    let enc₀ ← ProbOracleComp.sample (E.encaps st.pk)
    let rkn₀ := reqKs enc₀.2 st.info
    let ctReq₀ := aead.encrypt rkn₀.1 st.req₁ st.aad rkn₀.2
    let rn₀ ← ProbOracleComp.sample sampleRN
    let respKN₀ := respKdf (expKs enc₀.2 st.info) (encProd encBits encBits (enc₀.1, rn₀))
    let ctResp₀ := aead.encrypt respKN₀.1 st.resp₁ [] respKN₀.2
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (filterQueryHandler pad ⟨enc₀.1, st.info, st.aad, ctReq₀⟩))
      (A.guess ⟨st.advState, ⟨[], enc₀.1, ctReq₀, rn₀, ctResp₀⟩,
        ⟨[], ch.enc, ch.ctReq, ch.responseNonce, ch.ctResp⟩⟩)

private noncomputable def relayUnlinkMid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayUnlinkAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let enc₀ ← E.encaps keys.1
    let rkn₀ := reqKs enc₀.2 choice.info
    let ctReq₀ := aead.encrypt rkn₀.1 choice.req₁ choice.aad rkn₀.2
    let rn₀ ← sampleRN
    let respKN₀ := respKdf (expKs enc₀.2 choice.info) (encProd encBits encBits (enc₀.1, rn₀))
    let ctResp₀ := aead.encrypt respKN₀.1 choice.resp₁ [] respKN₀.2
    let enc₁ ← E.encaps keys.1
    let rkn₁ := reqKs enc₁.2 choice.info
    let ctReq₁ := aead.encrypt rkn₁.1 choice.req₁ choice.aad rkn₁.2
    let rn₁ ← sampleRN
    let respKN₁ := respKdf (expKs enc₁.2 choice.info) (encProd encBits encBits (enc₁.1, rn₁))
    let ctResp₁ := aead.encrypt respKN₁.1 choice.resp₁ [] respKN₁.2
    (A.guess ⟨choice.state, ⟨[], enc₀.1, ctReq₀, rn₀, ctResp₀⟩,
        ⟨[], enc₁.1, ctReq₁, rn₁, ctResp₁⟩⟩).run fun req =>
      pure (ohttpUnlinkPhase2Oracle E reqKs aead keys.2
        ⟨enc₀.1, choice.info, choice.aad, ctReq₀⟩ ⟨enc₁.1, choice.info, choice.aad, ctReq₁⟩ req)
  else
    return false

private theorem eval_filterQueryHandler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (sk : List Bool) (q₀ q₁ : HPKEBaseQuery) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun r => PMF.pure (hpkeBasePhase2Oracle E reqKs aead sk q₀.enc q₀.info q₀.aad q₀.ct r)))
      (filterQueryHandler pad q₁ req) =
    PMF.pure (ohttpUnlinkPhase2Oracle E reqKs aead sk q₀ q₁ req) := by
  rcases q₀ with ⟨e₀, i₀, a₀, c₀⟩
  dsimp only [filterQueryHandler, hpkeBasePhase2Oracle, ohttpUnlinkPhase2Oracle]
  set q := decHPKEBaseQuery.decode req.2
  have hOpenLen :
      ∀ m, hpkeBaseOpenFn E reqKs aead sk q = some m → m.length ≤ q.ct.length + pad := by
    intro m hm
    simp only [hpkeBaseOpenFn, Option.bind_eq_some_iff] at hm
    obtain ⟨ss, _, hdec⟩ := hm
    exact hPtLen _ _ _ _ _ hdec
  by_cases h1 : q == q₁
  · simp [h1, OracleComp.evalWith_pure]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.or_false, runWith_norm, pmf_norm]
    by_cases h0 : q == ⟨e₀, i₀, a₀, c₀⟩
    · simp [q, h0]
    · simp only [q, h0, Bool.false_eq_true, ↓reduceIte, take_encSilentOption_of_le encBits hOpenLen]

private theorem eval_ohttpRelayUnlinkRed₀
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : OHTTPRelayUnlinkAdv) (bit : Bool) :
    ProbComp.eval (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp
        (ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN pad A) bit) =
      ProbComp.eval (if bit then
          relayUnlinkMid E reqKs expKs respKdf aead sampleRN validReq validResp A
        else
          ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A
            false) := by
  cases bit <;>
    simp only [ohttpRelayExperiment, ohttpRelayUnlinkRed₀, relayUnlinkMid,
      ohttpRelayUnlinkExperiment, decUnlinkRedState.decode_enc, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, pmf_norm] <;>
    (refine congrArg (PMF.bind _) (funext fun keys =>
       congrArg (PMF.bind _) (funext fun choice => ?_));
     cases validReq choice.req₀ choice.req₁ <;> cases validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, pmf_norm];
     refine congrArg (PMF.bind _) (funext fun enc₀ =>
       congrArg (PMF.bind _) (funext fun rn₀ =>
         congrArg (PMF.bind _) (funext fun enc₁ =>
           congrArg (PMF.bind _) (funext fun rn₁ => ?_))));
     congr 1; congr 1; funext req
     exact eval_filterQueryHandler E reqKs aead hPtLen keys.2
       ⟨enc₀.1, choice.info, choice.aad, _⟩ ⟨enc₁.1, choice.info, choice.aad, _⟩ req)

private theorem eval_ohttpRelayUnlinkRed₁
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : OHTTPRelayUnlinkAdv) (bit : Bool) :
    ProbComp.eval (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp
        (ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN pad A) bit) =
      ProbComp.eval (if bit then
          relayUnlinkMid E reqKs expKs respKdf aead sampleRN validReq validResp A
        else
          ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A
            true) := by
  cases bit <;>
    simp only [ohttpRelayExperiment, ohttpRelayUnlinkRed₁, relayUnlinkMid,
      ohttpRelayUnlinkExperiment, decUnlinkRedState.decode_enc, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, pmf_norm] <;>
    (pmf_swap with keys choice;
     cases validReq choice.req₀ choice.req₁ <;> cases validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, pmf_norm];
     pmf_hoist (ProbComp.eval (E.encaps keys.1));
     conv_lhs => rw [PMF.bind_comm]
     pmf_swap with enc₀ enc₁;
     conv_lhs => rw [PMF.bind_comm]
     pmf_swap with rn₀ rn₁;
     congr 1; congr 1; funext req
     rw [eval_filterQueryHandler E reqKs aead hPtLen keys.2
       ⟨enc₁.1, choice.info, choice.aad, _⟩ ⟨enc₀.1, choice.info, choice.aad, _⟩ req]
     simp only [ohttpUnlinkPhase2Oracle, Bool.or_comm])

/-- **Two-Client OHTTP Relay Unlinkability reduction:** distinguishing swapped two-client sessions
reduces via 2-hybrid game hop (`game_trans`) to two single-session `ohttpRelayExperiment` calls. -/
theorem ohttpRelayUnlink_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : OHTTPRelayUnlinkAdv) :
    Experiment.advantage
        (ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A false)
        (ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN validReq validResp A true) ≤
      Experiment.advantage
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp
            (ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN pad A) false)
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp
            (ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN pad A) true) +
        Experiment.advantage
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp
            (ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN pad A) false)
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN validReq validResp
            (ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN pad A) true) := by
  simp only [Experiment.advantage,
    eval_ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN validReq validResp hPtLen A false,
    eval_ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN validReq validResp hPtLen A true,
    eval_ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN validReq validResp hPtLen A false,
    eval_ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN validReq validResp hPtLen A true,
    Bool.false_eq_true, ↓reduceIte]
  game_trans [ProbComp.eval
    (relayUnlinkMid E reqKs expKs respKdf aead sampleRN validReq validResp A)]
    using [le_rfl, le_rfl]

private theorem isOraclePPTOn_filterQuery_guess (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayUnlinkAdv)
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd (encProd encUnary encHPKEBaseQuery) encOHTTPRelayUnlinkChallenge) encBool
      (fun p : (ℕ × HPKEBaseQuery) × OHTTPRelayUnlinkChallenge =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (filterQueryHandler (pad p.1.1) p.1.2))
          ((A p.1.1).guess p.2)) := by
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd encUnary encHPKEBaseQuery) encUnit) encBits
      (fun p : (ℕ × HPKEBaseQuery) × (Unit × List Bool) =>
        filterQueryHandler (pad p.1.1) p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold filterQueryHandler
    realize_ppt
  exact hGuess.interpret_preprocess_open (operationEncoding := encUnit)
    (prepare := fun p : (ℕ × HPKEBaseQuery) × OHTTPRelayUnlinkChallenge => (p.1.1, p.2))
    (by realize_ppt)
    (hHandler.preprocess
      (prepare := fun p : ((ℕ × HPKEBaseQuery) × OHTTPRelayUnlinkChallenge) × (Unit × List Bool) =>
        (p.1.1, p.2))
      (by dsimp only [encStatelessHandlerCall]; realize_ppt))

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₀.choose`** over an
`n : ℕ`-indexed primitive, padding schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayUnlinkRed₀_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayUnlinkAdv)
    (hChoose : IsOraclePPT encOHTTPRelayUnlinkChoice (fun n pk => (A n).choose pk)) :
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₀ (E n) (reqKs n) (expKs n) (respKdf n) (aead n) (sampleRN n)
        (pad n) (A n)).choose pk) := by
  unfold ohttpRelayUnlinkRed₀
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₀.guess`** over an
`n : ℕ`-indexed primitive, padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayUnlinkRed₀_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayUnlinkAdv)
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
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
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (ohttpRelayUnlinkRed₀ (E p.1) (reqKs p.1) (expKs p.1) (respKdf p.1) (aead p.1)
        (sampleRN p.1) (pad p.1) (A p.1)).guess p.2) := by
  have hInterp := isOraclePPTOn_filterQuery_guess pad A hPad hGuess
  unfold ohttpRelayUnlinkRed₀
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₁.choose`** over an
`n : ℕ`-indexed primitive, padding schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayUnlinkRed₁_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayUnlinkAdv)
    (hChoose : IsOraclePPT encOHTTPRelayUnlinkChoice (fun n pk => (A n).choose pk)) :
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₁ (E n) (reqKs n) (expKs n) (respKdf n) (aead n) (sampleRN n)
        (pad n) (A n)).choose pk) := by
  unfold ohttpRelayUnlinkRed₁
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₁.guess`** over an
`n : ℕ`-indexed primitive, padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayUnlinkRed₁_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayUnlinkAdv)
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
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
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (ohttpRelayUnlinkRed₁ (E p.1) (reqKs p.1) (expKs p.1) (respKdf p.1) (aead p.1)
        (sampleRN p.1) (pad p.1) (A p.1)).guess p.2) := by
  have hInterp := isOraclePPTOn_filterQuery_guess pad A hPad hGuess
  unfold ohttpRelayUnlinkRed₁
  dsimp only
  realize_ppt

/-! ### 5. Target Anonymity & Defensive Missing-Stripping Counterexample -/

/-- Honest OHTTP Relay forwarding function: strips client network identity `clientId` and emits
only the encapsulated request `(info, enc, ctReq)`. -/
@[expose] def honestRelayForward (_clientId info enc ctReq : List Bool) :
    List Bool × List Bool × List Bool :=
  (info, enc, ctReq)

/-- **Target Anonymity experiment (single request):** a malicious Gateway/Target holds `(pk, sk)`
(so it can decrypt every request!), chooses a request `req` and two candidate client identities
`id₀, id₁`, and receives the honest Relay's forwarded `(info, enc, ctReq)` sent by client `id_b`
with `id_b` stripped. -/
-- negative-witness: exempt (unconditionally information-theoretic advantage = 0 for every adversary and component; missing-stripping breakage is witnessed by ohttpTargetAnon_broken_of_leaked_clientId)
@[expose] noncomputable def ohttpTargetAnonExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (id₀ id₁ info aad req : List Bool)
    (T : List Bool → List Bool → (List Bool × List Bool × List Bool) → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let rkn := reqKs encOut.2 info
  let ctReq := aead.encrypt rkn.1 req aad rkn.2
  let forwarded := honestRelayForward (if bit then id₁ else id₀) info encOut.1 ctReq
  T keys.1 keys.2 forwarded

/-- **Target Anonymity (single-request client unlinkability):** even an unbounded malicious Target
holding the gateway secret key `sk` has **exact advantage `0`** linking an honest Relay-forwarded
OHTTP request to client `id₀` versus `id₁`. -/
theorem ohttpTargetAnon_advantage_eq_zero
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (id₀ id₁ info aad req : List Bool)
    (T : List Bool → List Bool → (List Bool × List Bool × List Bool) → ProbComp Bool) :
    Experiment.advantage
      (ohttpTargetAnonExperiment E reqKs aead id₀ id₁ info aad req T false)
      (ohttpTargetAnonExperiment E reqKs aead id₀ id₁ info aad req T true) = 0 := by
  have heq :
      ohttpTargetAnonExperiment E reqKs aead id₀ id₁ info aad req T false =
        ohttpTargetAnonExperiment E reqKs aead id₀ id₁ info aad req T true := by
    simp [ohttpTargetAnonExperiment, honestRelayForward]
  simp [Experiment.advantage, heq]

/-- **Target Anonymity experiment (two-client shuffled forwarding):** Client 0 sends `req₀` and
Client 1 sends `req₁` (world `false`) versus swapped (world `true`); the honest Relay strips
identities and delivers the pair in uniformly random order (`coin ← ProbComp.uniform Bool`) to
the malicious Target holding `(pk, sk)`. -/
-- negative-witness: exempt (unconditionally information-theoretic advantage = 0 for every adversary and component; missing-stripping breakage is witnessed by ohttpTargetAnon_broken_of_leaked_clientId)
@[expose] noncomputable def ohttpTargetAnonSwapExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (info aad req₀ req₁ : List Bool)
    (T : List Bool → List Bool →
      ((List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool)) → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let enc₀ ← E.encaps keys.1
  let rkn₀ := reqKs enc₀.2 info
  let ct₀ := aead.encrypt rkn₀.1 (if bit then req₁ else req₀) aad rkn₀.2
  let enc₁ ← E.encaps keys.1
  let rkn₁ := reqKs enc₁.2 info
  let ct₁ := aead.encrypt rkn₁.1 (if bit then req₀ else req₁) aad rkn₁.2
  let coin ← ProbComp.uniform Bool
  let pair := if coin then ((info, enc₁.1, ct₁), (info, enc₀.1, ct₀))
              else ((info, enc₀.1, ct₀), (info, enc₁.1, ct₁))
  T keys.1 keys.2 pair

/-- **Two-Client Target Anonymity (information-theoretic):** when the honest Relay strips client
identities and forwards concurrent requests in uniformly shuffled order, an unbounded malicious
Target holding `sk` has **exact advantage `0`** linking decrypted requests `(req₀, req₁)` back to
clients `(0, 1)`. -/
theorem ohttpTargetAnonSwap_advantage_eq_zero
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (info aad req₀ req₁ : List Bool)
    (T : List Bool → List Bool →
      ((List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool)) → ProbComp Bool) :
    Experiment.advantage
      (ohttpTargetAnonSwapExperiment E reqKs aead info aad req₀ req₁ T false)
      (ohttpTargetAnonSwapExperiment E reqKs aead info aad req₀ req₁ T true) = 0 := by
  have heq :
      ProbComp.eval (ohttpTargetAnonSwapExperiment E reqKs aead info aad req₀ req₁ T false) =
        ProbComp.eval (ohttpTargetAnonSwapExperiment E reqKs aead info aad req₀ req₁ T true) := by
    simp only [ohttpTargetAnonSwapExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    peel_binds keys
    conv_lhs => rw [PMF.bind_comm]
    peel_binds enc₀ enc₁
    ext b
    simp [PMF.bind_apply, add_comm]
  simp [Experiment.advantage, heq]

/-- Weakened OHTTP Target Anonymity experiment where client identity `id_b` leaks into the
forwarded header/info field (`encProd encBits encBits (id_b, info)`). -/
@[expose] noncomputable def ohttpTargetAnonLeakedExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (id₀ id₁ info aad req : List Bool)
    (T : List Bool → List Bool → (List Bool × List Bool × List Bool) → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let leakedInfo := encProd encBits encBits (if bit then id₁ else id₀, info)
  let encOut ← E.encaps keys.1
  let rkn := reqKs encOut.2 leakedInfo
  let ctReq := aead.encrypt rkn.1 req aad rkn.2
  T keys.1 keys.2 (leakedInfo, encOut.1, ctReq)

/-- **Defensive Target Anonymity counterexample:** if client identity leaks into the forwarded
header/info (violating RFC 9458 metadata stripping), a trivial deterministic Target distinguisher
breaks client unlinkability for any `id₀ ≠ id₁` with **exact advantage `1`**. -/
theorem ohttpTargetAnon_broken_of_leaked_clientId
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {id₀ id₁ : List Bool} (hne : id₀ ≠ id₁) (info aad req : List Bool) :
    let T : List Bool → List Bool → (List Bool × List Bool × List Bool) → ProbComp Bool :=
      fun _ _ fwd => pure (fwd.1 == encProd encBits encBits (id₁, info))
    Experiment.advantage
      (ohttpTargetAnonLeakedExperiment E reqKs aead id₀ id₁ info aad req T false)
      (ohttpTargetAnonLeakedExperiment E reqKs aead id₀ id₁ info aad req T true) = 1 := by
  intro T
  have hneq : (encProd encBits encBits (id₀, info) == encProd encBits encBits (id₁, info)) =
      false :=
    beq_eq_false_iff_ne.mpr fun h => hne (congrArg Prod.fst ((encProd encBits encBits).injective h))
  have h0 :
      ProbComp.eval (ohttpTargetAnonLeakedExperiment E reqKs aead id₀ id₁ info aad req T false) =
        PMF.pure false := by
    simp only [ohttpTargetAnonLeakedExperiment, T, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, hneq, PMF.bind_const]
  have h1 :
      ProbComp.eval (ohttpTargetAnonLeakedExperiment E reqKs aead id₀ id₁ info aad req T true) =
        PMF.pure true := by
    simp only [ohttpTargetAnonLeakedExperiment, T, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, beq_self_eq_true, PMF.bind_const]
  simp only [Experiment.advantage, h0, h1, Game.advantage]
  ext
  simp [PMF.pure_apply]

end Cslib.Crypto.Protocols.OHTTP
