/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Intermediate Concrete Single-Shot Auth-Mode HPKE Reductions and PPT Certificates

This module builds on `CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity` to provide an
**intermediate concrete single-shot reduction layer** for Auth-mode Hybrid Public Key Encryption
(IRTF RFC 9180, Sections 4, 4.1, 5.1.3, and 6.1; Alwen, Blanchet, Hauck, Kiltz, Lipp, and Riepel,
EUROCRYPT 2021, Sections 3 and 6, locator not verified): fixed-instance `NNReal` concrete
advantage / forgery bounds paired with direct strict-PPT / strict oracle-PPT reduction efficiency
certificates:

1. **Auth-mode Insider-`IND-CCA2` (`hpkeAuth_indCca2_adv_le`):** defines `AuthKEM`,
   `AuthKEM.CorrectOn`, and the two-stage chosen-sender Insider-CCA games
   (`hpkeAuthIndCca2Experiment`, `authKemInsiderCcaExperiment`), where the challenger generates only
   `(pkR, skR) ← K.keyGen` and the adversary adaptively chooses the challenge sender keypair
   `(pkS*, skS*)` (satisfying `validSender`) after seeing `pkR` and querying `OpenAuth` /
   `AuthDecap`, reducing single-shot Auth-mode Insider-`IND-CCA2` directly via game hops to
   Auth-KEM Insider-CCA, KDF-PRF, and one-time AEAD-CCA.
2. **Auth-mode Outsider Sender Authentication (`hpkeAuth_senderAuth_adv_le`):** given
   `hCorr : K.Correct`, bounds single-shot, non-adaptive outsider ciphertext forgery probability
   (covering both `enc_f = enc*` and `enc_f ≠ enc*`) by standard Auth-KEM Outsider-Auth (keeping
   `ssChal = encOut.2` real in both worlds and randomizing only valid `enc' ≠ enc*` decapsulations),
   Auth-KEM Outsider-CCA (randomizing `ssChal` while answering `enc' ≠ enc*` with real
   `K.authDecap`), two KDF-PRF hops, one-time AEAD `INT-CTXT`, and two fresh-key AEAD `INT-CTXT`
   terms (`enc_f = enc* ∧ info_f ≠ info*` and `enc_f ≠ enc*`).

## Scope and open follow-ups

The theorems in this file are fixed-instance concrete single-shot reduction inequalities
(`Adv(A) ≤ ...` / `Pr[...] ≤ ...`), not asymptotic `Negligible` security theorems instantiated from
named hardness assumptions in `manual/programs-crypto-and-probability/assumptions.md`, and do not
cover multi-message contexts, adaptive decryption oracles in sender authentication, multi-user
corruptions, or `AuthPSK` mode. Multi-message/adaptive extensions, PSK/AuthPSK modes, asymptotic
`Negligible` theorems, byte-level bridging to `Spec.lean`, and independent primary-source
verification against RFC 9180 / Alwen et al. (EUROCRYPT 2021) with `CslibFrontierResults/`
registration are tracked in `#18314`.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.AuthKEM`, `Cslib.Crypto.Protocols.HPKE.AuthKEM.Correct`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEM.CorrectOn`: word-level authenticated KEM and its honest and
  admissible-sender correctness predicates.
* `Cslib.Crypto.Protocols.HPKE.HPKEAuthQuery`, `Cslib.Crypto.Protocols.HPKE.HPKEAuthChoice`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMInsiderChoice`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMInsiderAdv`,
  `Cslib.Crypto.Protocols.HPKE.HPKEAuthCCAAdv`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthIndCca2Experiment`,
  `Cslib.Crypto.Protocols.HPKE.authKemInsiderCcaExperiment`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthKemRed`, `Cslib.Crypto.Protocols.HPKE.hpkeAuthKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthAeadRed`:
  chosen-sender Auth-mode Insider-CCA2 experiments and reductions.
* `Cslib.Crypto.Protocols.HPKE.HPKEAuthSenderChoice`,
  `Cslib.Crypto.Protocols.HPKE.HPKEAuthSenderAdv`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMOutsiderChallenge`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAuthExperiment`,
  `Cslib.Crypto.Protocols.HPKE.authKemOutsiderAuthExperiment`,
  `Cslib.Crypto.Protocols.HPKE.authKemOutsiderCcaExperiment`,
  `Cslib.Crypto.Protocols.HPKE.AEADIntCtxtAdv`, `Cslib.Crypto.Protocols.HPKE.aeadIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.HPKE.aeadFreshIntCtxtExperiment`:
  Auth-mode sender authentication benchmark security experiments.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKemRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderCcaRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKdfRedSame`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKdfRedFresh`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedSame`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedDiffInfo`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedFreshEnc`: explicit sender-auth reductions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.hpkeAuth_indCca2_adv_le`: intermediate concrete single-shot
  chosen-sender Auth-mode Insider-`IND-CCA2` reduction bound.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuth_senderAuth_adv_le`: intermediate concrete single-shot,
  non-adaptive Auth-mode sender authentication (`INT-CTXT`) reduction bound.
* `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthKemRed_choose`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthKemRed_guess`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthAeadRed_choose`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthAeadRed_guess`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderCcaRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKdfRedSame`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKdfRedFresh`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedSame_choose`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedSame_forge`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedDiffInfo`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedFreshEnc`: strict-PPT /
  oracle-PPT certificates for Auth-mode reductions.

## References

* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IRTF RFC 9180,
  February 2022, Sections 4 and 4.1 (`AuthEncap` and `AuthDecap`), Section 5.1.3 (`SetupAuthS`
  and `SetupAuthR`), and Section 6.1 (single-shot `Seal<MODE>` and `Open<MODE>` templates for
  `Auth` mode; Section 6.2 is `Secret Export`).
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, and D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, Sections 3 and 6 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 3.1, 9.5, and 12.7.
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Auth-mode HPKE Insider-`IND-CCA2` (`hpkeAuth_indCca2_adv_le`) -/

/-- Word-level Authenticated KEM (`AuthKEM`, Alwen et al., EUROCRYPT 2021, §3.1, locator not
verified): `keyGen` samples a `(pk, sk)` pair; `authEncap pkR skS` encapsulates to recipient `pkR`
authenticated by sender `skS`; `authDecap enc skR pkS` decapsulates for recipient `skR` verifying
sender `pkS`. -/
structure AuthKEM where
  /-- Key generation producing `(pk, sk)`. -/
  keyGen : ProbComp (List Bool × List Bool)
  /-- Authenticated encapsulation `authEncap pkR skS → (enc, ss)`. -/
  authEncap : List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Authenticated decapsulation `authDecap enc skR pkS → Option ss`. -/
  authDecap : List Bool → List Bool → List Bool → Option (List Bool)

/-- Honest-key correctness of an `AuthKEM`: decapsulating any supported `authEncap kr.1 ks.2`
output under `(kr.2, ks.1)` recovers the exact shared secret. -/
@[expose] def AuthKEM.Correct (K : AuthKEM) : Prop :=
  ∀ kr ∈ (ProbComp.eval K.keyGen).support,
    ∀ ks ∈ (ProbComp.eval K.keyGen).support,
      ∀ out ∈ (ProbComp.eval (K.authEncap kr.1 ks.2)).support,
        K.authDecap out.1 kr.2 ks.1 = some out.2

/-- Sender-keypair correctness of an `AuthKEM` relative to an admissible sender-keypair predicate
`validSender`: for every supported recipient keypair `kr` and every `(pkS, skS)` accepted by
`validSender`, decapsulating any supported `authEncap kr.1 skS` output under `(kr.2, pkS)` recovers
the exact shared secret. -/
@[expose] def AuthKEM.CorrectOn (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool) : Prop :=
  ∀ kr ∈ (ProbComp.eval K.keyGen).support,
    ∀ pkS skS, validSender pkS skS = true →
      ∀ out ∈ (ProbComp.eval (K.authEncap kr.1 skS)).support,
        K.authDecap out.1 kr.2 pkS = some out.2

/-- Decryption oracle query `(pkS, enc, info, aad, ct)` in Auth-mode HPKE `IND-CCA2`. -/
structure HPKEAuthQuery where
  /-- Claimed sender public key `pkS'`. -/
  pkS : List Bool
  /-- Encapsulated ciphertext `enc`. -/
  enc : List Bool
  /-- Application context `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `HPKEAuthQuery`. -/
dec_structure encHPKEAuthQuery decHPKEAuthQuery : HPKEAuthQuery where
  pkS : Decoder.bits, enc : Decoder.bits, info : Decoder.bits, aad : Decoder.bits,
  ct : Decoder.bits

/-- Phase-1 choice output of an Auth-mode HPKE Insider-`IND-CCA2` adversary: adaptively chooses
the challenge sender keypair `(pkS, skS)` alongside the challenge plaintexts, context, AAD, and
saved Phase-2 state after seeing `pkR` and querying `OpenAuth`. -/
structure HPKEAuthChoice where
  /-- Adversary-chosen sender public key `pkS*`. -/
  pkS : List Bool
  /-- Adversary-chosen sender secret key `skS*`. -/
  skS : List Bool
  /-- First challenge plaintext (`bit = false`). -/
  msg₀ : List Bool
  /-- Second challenge plaintext (`bit = true`). -/
  msg₁ : List Bool
  /-- Application context string `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- Saved adversary state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `HPKEAuthChoice`. -/
dec_structure encHPKEAuthChoice decHPKEAuthChoice : HPKEAuthChoice where
  pkS : Decoder.bits, skS : Decoder.bits, msg₀ : Decoder.bits, msg₁ : Decoder.bits,
  info : Decoder.bits, aad : Decoder.bits, state : Decoder.bits

/-- Phase-1 choice output of a two-stage Auth-KEM Insider-`IND-CCA` distinguisher: adaptively
chooses the challenge sender keypair `(pkS, skS)` and saved Phase-2 state after seeing `pkR` and
querying `AuthDecap`. -/
structure AuthKEMInsiderChoice where
  /-- Adversary-chosen sender public key `pkS*`. -/
  pkS : List Bool
  /-- Adversary-chosen sender secret key `skS*`. -/
  skS : List Bool
  /-- Saved distinguisher state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AuthKEMInsiderChoice`. -/
enc_structure encAuthKEMInsiderChoice : AuthKEMInsiderChoice where
  pkS : encBits, skS : encBits, state : encBits

/-- Two-stage Auth-mode Insider-`IND-CCA2` adversary for single-shot HPKE (Alwen et al.,
EUROCRYPT 2021, §6.2, locator not verified): Phase 1 receives only `pkR`, queries `OpenAuth`
under arbitrary `pkS'`, and adaptively emits `(pkS*, skS*, msg₀, msg₁, info, aad, state)`. -/
structure HPKEAuthCCAAdv where
  /-- Phase 1: given recipient public key `pkR`, query `OpenAuth` and emit `HPKEAuthChoice`. -/
  choose : List Bool → FunctionOracleComp Unit HPKEAuthChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query `OpenAuth` (excluding the challenge) and guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Two-stage Auth-KEM Insider-`IND-CCA` distinguisher (Alwen et al., EUROCRYPT 2021, §3.2,
locator not verified): Phase 1 receives only `pkR`, queries `AuthDecap(·, skR, ·)`, and outputs
`(pkS*, skS*, state)`; Phase 2 receives `(state, enc*, ss_chal)`, queries `AuthDecap(·, skR, ·)`
(excluding `(pkS*, enc*)`), and outputs a guess bit. -/
structure AuthKEMInsiderAdv where
  /-- Phase 1: given recipient public key `pkR`, query `AuthDecap` and choose `(pkS*, skS*, st)`. -/
  choose : List Bool → FunctionOracleComp Unit AuthKEMInsiderChoice
  /-- Phase 2: given `(state, enc*, ss_chal)`, query `AuthDecap` (excluding `(pkS*, enc*)`) and
  guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Word-level Auth-mode `OpenAuth` evaluation on an unpacked query. -/
@[expose] def hpkeAuthOpenFn (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR : List Bool) (q : HPKEAuthQuery) : Option (List Bool) :=
  (K.authDecap q.enc skR q.pkS).bind fun ss =>
    let kn := ks ss q.info
    aead.decrypt kn.1 q.ct q.aad kn.2

/-- Stateless Phase-1 decryption oracle for Auth-mode HPKE Insider-CCA2. -/
@[expose] def hpkeAuthPhase1Oracle (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR : List Bool) (req : Unit × List Bool) : List Bool :=
  encSilentOption encBits (hpkeAuthOpenFn K ks aead skR (decHPKEAuthQuery.decode req.2))

/-- Stateless Phase-2 decryption oracle for Auth-mode HPKE Insider-CCA2, rejecting the exact
challenge tuple `(pkS*, enc*, info*, aad*, ct*)`. -/
@[expose] def hpkeAuthPhase2Oracle (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR pkSStar encStar infoStar aadStar ctStar : List Bool) (req : Unit × List Bool) :
    List Bool :=
  let q := decHPKEAuthQuery.decode req.2
  if q == ⟨pkSStar, encStar, infoStar, aadStar, ctStar⟩ then []
  else encSilentOption encBits (hpkeAuthOpenFn K ks aead skR q)

/-- **Auth-mode HPKE Insider-`IND-CCA2` experiment** (Alwen et al., EUROCRYPT 2021, §6.2, locator
not verified): the challenger generates only `(pkR, skR) ← K.keyGen`; Phase 1 receives `pkR`,
queries `OpenAuth` under arbitrary `pkS'`, and adaptively chooses the challenge sender keypair
`(pkS*, skS*)` (admissible under `validSender`) together with `(msg₀, msg₁, info, aad, state)`.
The challenger encapsulates under `K.authEncap kr.1 choice.skS`, seals `if bit then msg₁ else msg₀`,
and runs Phase 2 excluding `(choice.pkS, enc*, info*, aad*, ct*)`. -/
@[expose] noncomputable def hpkeAuthIndCca2Experiment (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let choice ← (A.choose kr.1).run fun req =>
    pure (hpkeAuthPhase1Oracle K ks aead kr.2 req)
  if validSender choice.pkS choice.skS && valid choice.msg₀ choice.msg₁ then
    let encOut ← K.authEncap kr.1 choice.skS
    let kn := ks encOut.2 choice.info
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (hpkeAuthPhase2Oracle K ks aead kr.2 choice.pkS encOut.1 choice.info choice.aad ctStar
        req)
  else
    return false

/-- **Two-stage Auth-KEM Insider-`IND-CCA` benchmark security game** (not a reduction; Alwen et al.,
EUROCRYPT 2021, §3.2, locator not verified): generates only `(pkR, skR) ← K.keyGen`; Phase 1 gives
`pkR` and full `AuthDecap(·, skR, ·)` access on canonically framed `(pkS', enc')` so `D.choose`
adaptively outputs `(pkS*, skS*, state)`. If `validSender pkS* skS*`, the challenger runs
`encOut ← K.authEncap kr.1 skS*`, sets `ssChal ← if bit then sampleSS else pure encOut.2`, and runs
`D.guess state encOut.1 ssChal` against `AuthDecap` forbidding `(pkS*, encOut.1)` and non-canonical
framings. -/
@[expose] noncomputable def authKemInsiderCcaExperiment (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (sampleSS : ProbComp (List Bool))
    (D : AuthKEMInsiderAdv) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let dChoice ← (D.choose kr.1).run fun req =>
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
    if encProd encBits encBits p != req.2 then pure []
    else pure (encSilentOption encBits (K.authDecap p.2 kr.2 p.1))
  if validSender dChoice.pkS dChoice.skS then
    let encOut ← K.authEncap kr.1 dChoice.skS
    let ssChal ← if bit then sampleSS else pure encOut.2
    (D.guess dChoice.state encOut.1 ssChal).run fun req =>
      let p := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      if p == (dChoice.pkS, encOut.1) || encProd encBits encBits p != req.2 then pure []
      else pure (encSilentOption encBits (K.authDecap p.2 kr.2 p.1))
  else
    return false

/-! #### Explicit Insider-`IND-CCA2` reductions and direct game-hop proof -/

/-- Phase-1 `OpenAuth` handler forwarding `(q.pkS, q.enc)` to the external `AuthDecap` oracle
(capped at `ssLen + 1` bits). -/
private def authKemRedPhase1Handler
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) := do
  let q := decHPKEAuthQuery.decode req.2
  let raw ← List.take (ssLen + 1) <$>
    ProbOracleComp.query ((), encProd encBits encBits (q.pkS, q.enc))
  match (Decoder.option Decoder.bits).decode raw with
  | none => pure []
  | some ss =>
    let kn := ks ss q.info
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))

/-- Phase-2 `OpenAuth` handler rejecting `forbid`, substituting `ssChal` when
`(q.pkS, q.enc) == (pkSStar, encStar)`, and forwarding all other queries to `AuthDecap`. -/
private def authKemRedPhase2Handler
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (pkSStar encStar ssChal : List Bool) (forbid : HPKEAuthQuery)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEAuthQuery.decode req.2
  if q == forbid then pure []
  else if q.pkS == pkSStar && q.enc == encStar then
    let kn := ks ssChal q.info
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else
    authKemRedPhase1Handler ks aead ssLen req

/-- **Explicit two-stage Auth-mode Insider-`IND-CCA` Auth-KEM reduction**: forwards Phase 1 to the
unrestricted Phase-1 `AuthDecap` oracle to obtain the adversary-chosen `(pkS*, skS*)`, then flips a
hidden challenge bit `b`, seals `m_b` with `ssChal`, simulates Phase 2 substituting `ssChal` on
`(pkS*, enc*)`, and outputs `guess ^^ b`. -/
noncomputable def hpkeAuthKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEAuthCCAAdv) :
    AuthKEMInsiderAdv where
  choose pkR := do
    let choice ← OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (authKemRedPhase1Handler ks aead ssLen))
      (A.choose pkR)
    return ⟨choice.pkS, choice.skS, encHPKEAuthChoice choice⟩
  guess state encStar ssChal := do
    let choice := decHPKEAuthChoice.decode state
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    let g ←
      if valid choice.msg₀ choice.msg₁ then
        let kn := ks ssChal choice.info
        let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (authKemRedPhase2Handler ks aead ssLen choice.pkS encStar ssChal
              ⟨choice.pkS, encStar, choice.info, choice.aad, ctStar⟩))
          (A.guess choice.state encStar ctStar)
      else
        pure false
    return g ^^ b

/-- Auth-mode Phase-2 query-routing specification. -/
private abbrev authPhase2Spec (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR pkSStar encStar infoStar aadStar ctStar : List Bool) : HPKEPhase2Spec where
  forbidP req := decHPKEAuthQuery.decode req.2 == ⟨pkSStar, encStar, infoStar, aadStar, ctStar⟩
  matchP req :=
    (decHPKEAuthQuery.decode req.2).pkS == pkSStar &&
      (decHPKEAuthQuery.decode req.2).enc == encStar
  infoOf req := (decHPKEAuthQuery.decode req.2).info
  aadOf req := (decHPKEAuthQuery.decode req.2).aad
  ctOf req := (decHPKEAuthQuery.decode req.2).ct
  fallbackOf req :=
    encSilentOption encBits (hpkeAuthOpenFn K ks aead skR (decHPKEAuthQuery.decode req.2))

/-- Stateless Phase-2 KDF-PRF handler for Auth-mode Insider-`IND-CCA2`. -/
private def authKdfRedPhase2Handler (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (skR pkSStar encStar infoStar aadStar ctStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  hpkePhase2KdfHandler aead knCap
    (authPhase2Spec K ks aead skR pkSStar encStar infoStar aadStar ctStar) req

/-- **Explicit Auth-mode Insider-`IND-CCA2` KDF `PRF` reduction** (hidden-bit XOR distinguisher):
samples `(pkR, skR) ← K.keyGen`, simulates Phase 1 locally, checks `validSender` and `valid`, runs
`K.authEncap kr.1 choice.skS`, queries the KDF-PRF oracle at `choice.info` and on every Phase-2
query with `(q.pkS, q.enc) = (choice.pkS, enc*)`, and outputs `guess ^^ b`. -/
noncomputable def hpkeAuthKdfRed (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (knCap : ℕ) (A : HPKEAuthCCAAdv) :
    FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let kr ← ProbOracleComp.sample K.keyGen
  let choice ← ProbOracleComp.sample ((A.choose kr.1).run fun req =>
    pure (hpkeAuthPhase1Oracle K ks aead kr.2 req))
  let g ←
    if validSender choice.pkS choice.skS && valid choice.msg₀ choice.msg₁ then do
      let encOut ← ProbOracleComp.sample (K.authEncap kr.1 choice.skS)
      let rawStar ← List.take knCap <$> ProbOracleComp.query ((), choice.info)
      let knStar := (Decoder.pair Decoder.bits Decoder.bits).decode rawStar
      let ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀)
        choice.aad knStar.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (authKdfRedPhase2Handler K ks aead knCap kr.2 choice.pkS encOut.1 choice.info choice.aad
            ctStar))
        (A.guess choice.state encOut.1 ctStar)
    else
      pure false
  return g ^^ b

/-- Saved state carried between `hpkeAuthAeadRed.choose` and `hpkeAuthAeadRed.guess`. -/
private structure AuthAeadRedState where
  senderOk : Bool
  skR : List Bool
  pkS : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  advState : List Bool
  deriving DecidableEq

private dec_structure encAuthAeadRedState decAuthAeadRedState : AuthAeadRedState where
  senderOk : Decoder.bool, skR : Decoder.bits, pkS : Decoder.bits, encStar : Decoder.bits,
  infoStar : Decoder.bits, aadStar : Decoder.bits, advState : Decoder.bits

/-- Stateful Phase-2 handler of `hpkeAuthAeadRed`: answers `(pkS', enc') ≠ (pkS*, enc*)` locally,
forwards `(pkS*, enc*, info*)` queries to the external AEAD decryption oracle (capped at
`ct.length + pad + 1` bits), and lazily samples `(k', n') ← sampleKN` on
`(pkS*, enc*, info' ≠ info*)`. -/
private noncomputable def authAeadRedPhase2Handler (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (st : AuthAeadRedState) (ctStar : List Bool)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) :=
  hpkePhase2AeadHandler sampleKN aead pad st.infoStar
    (authPhase2Spec K ks aead st.skR st.pkS st.encStar st.infoStar st.aadStar ctStar) req cache

/-- **Explicit Auth-mode Insider-`IND-CCA2` AEAD `IND-CCA2` reduction**: generates `kr ← K.keyGen`,
runs Phase 1 locally, checks `validSender`, encapsulates under `choice.skS` when admissible, and
simulates Phase 2 using the AEAD decryption oracle on `(pkS*, enc*, info*)` and a local lazy
sampler on `(pkS*, enc*, info' ≠ info*)`. -/
noncomputable def hpkeAuthAeadRed (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEAuthCCAAdv) : AEADCCAAdv where
  choose := do
    let kr ← K.keyGen
    let choice ← (A.choose kr.1).run fun req =>
      pure (hpkeAuthPhase1Oracle K ks aead kr.2 req)
    if validSender choice.pkS choice.skS then
      let encOut ← K.authEncap kr.1 choice.skS
      return ⟨choice.msg₀, choice.msg₁, choice.aad,
        encAuthAeadRedState ⟨true, kr.2, choice.pkS, encOut.1, choice.info, choice.aad,
          choice.state⟩⟩
    else
      return ⟨choice.msg₀, choice.msg₁, choice.aad,
        encAuthAeadRedState ⟨false, [], [], [], [], [], []⟩⟩
  guess state ctStar := do
    let st := decAuthAeadRedState.decode state
    if st.senderOk then
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (authAeadRedPhase2Handler K ks sampleKN aead pad st ctStar))
        (A.guess st.advState st.encStar ctStar)).run []
      return res.1
    else
      return false

/-- Shared Phase-1 sampler `(kr, choice)` for chosen-sender Insider-`IND-CCA2`. -/
private noncomputable def authPhase1Sample (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthCCAAdv) : ProbComp ((List Bool × List Bool) × HPKEAuthChoice) := do
  let kr ← K.keyGen
  let choice ← (A.choose kr.1).run fun req => pure (hpkeAuthPhase1Oracle K ks aead kr.2 req)
  return (kr, choice)

/-- Shared post-`validSender` continuation for chosen-sender Insider-`IND-CCA2`: real `OpenAuth`
when `useRand = false` and fresh `ssRand` on `(choice.pkS, enc*)` when `useRand = true`. -/
private noncomputable def authPostValid (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv)
    (kr : List Bool × List Bool) (choice : HPKEAuthChoice) (useRand b : Bool) : Experiment :=
  if valid choice.msg₀ choice.msg₁ then do
    let encOut ← K.authEncap kr.1 choice.skS
    let ss ← if useRand then sampleSS else pure encOut.2
    let kn := ks ss choice.info
    let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      if useRand then
        let q := decHPKEAuthQuery.decode req.2
        if q == ⟨choice.pkS, encOut.1, choice.info, choice.aad, ctStar⟩ then pure []
        else if q.pkS == choice.pkS && q.enc == encOut.1 then
          let knQ := ks ss q.info
          pure (encSilentOption encBits (aead.decrypt knQ.1 q.ct q.aad knQ.2))
        else pure (encSilentOption encBits (hpkeAuthOpenFn K ks aead kr.2 q))
      else
        pure (hpkeAuthPhase2Oracle K ks aead kr.2 choice.pkS encOut.1 choice.info choice.aad ctStar
          req)
  else return false

/-- Hybrid 1 for chosen-sender Insider-`IND-CCA2`: Phase 1 uses real `OpenAuth`, while the
challenge and all Phase-2 queries with `(q.pkS, q.enc) = (choice.pkS, enc*)` use fresh `ssRand`. -/
private noncomputable def authHybrid1 (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv) (b : Bool) : Experiment := do
  let x ← authPhase1Sample K ks aead A
  if validSender x.2.pkS x.2.skS then
    authPostValid K sampleSS ks aead valid A x.1 x.2 true b
  else
    return false

private theorem authKemRedPhase1Handler_eval_eq (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (skR : List Bool) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun r : Unit × List Bool =>
          let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
          if encProd encBits encBits p != r.2 then PMF.pure []
          else PMF.pure (encSilentOption encBits (K.authDecap p.2 skR p.1))))
      (authKemRedPhase1Handler ks aead ssLen req) =
    PMF.pure (hpkeAuthPhase1Oracle K ks aead skR req) := by
  dsimp only [authKemRedPhase1Handler, hpkeAuthPhase1Oracle, hpkeAuthOpenFn]
  set q := decHPKEAuthQuery.decode req.2
  simp only [runWith_norm, pmf_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    take_encSilentOption_of_le encBits (hSSLen q.enc skR q.pkS),
    (Decoder.option Decoder.bits).decode_enc]
  cases hdec : K.authDecap q.enc skR q.pkS <;> simp [OracleComp.evalWith_pure]

private theorem authKemRedPhase2Handler_eval_eq (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (skR pkSStar encStar ssChal : List Bool) (forbid : HPKEAuthQuery) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun r : Unit × List Bool =>
          let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
          if p == (pkSStar, encStar) || encProd encBits encBits p != r.2 then PMF.pure []
          else PMF.pure (encSilentOption encBits (K.authDecap p.2 skR p.1))))
      (authKemRedPhase2Handler ks aead ssLen pkSStar encStar ssChal forbid req) =
    PMF.pure
      (let q := decHPKEAuthQuery.decode req.2
       if q == forbid then []
       else if q.pkS == pkSStar && q.enc == encStar then
         let kn := ks ssChal q.info
         encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
       else
         encSilentOption encBits (hpkeAuthOpenFn K ks aead skR q)) := by
  dsimp only [authKemRedPhase2Handler, authKemRedPhase1Handler]
  split_ifs with h1 h2
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · have hpair : (((decHPKEAuthQuery.decode req.2).pkS, (decHPKEAuthQuery.decode req.2).enc) ==
        (pkSStar, encStar)) = false :=
      beq_eq_false_iff_ne.mpr fun h => h2 (by cases h; simp)
    simp only [runWith_norm, pmf_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
      hpair, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      take_encSilentOption_of_le encBits (hSSLen _ skR _),
      (Decoder.option Decoder.bits).decode_enc]
    cases hdec : K.authDecap (decHPKEAuthQuery.decode req.2).enc skR
        (decHPKEAuthQuery.decode req.2).pkS <;>
      simp [hpkeAuthOpenFn, hdec, OracleComp.evalWith_pure]

private theorem eval_authKemInsiderCcaExp (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool) (hCorr : K.CorrectOn validSender)
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {ssLen : ℕ}
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (A : HPKEAuthCCAAdv) (bit : Bool) :
    ProbComp.eval (authKemInsiderCcaExperiment K validSender sampleSS
        (hpkeAuthKemRed ks aead valid ssLen A) bit) =
      (ProbComp.eval (authPhase1Sample K ks aead A)).bind fun x =>
        if validSender x.2.pkS x.2.skS then
          (PMF.uniformOfFintype Bool).bind fun b =>
            (ProbComp.eval (authPostValid K sampleSS ks aead valid A x.1 x.2 bit b)).map (· ^^ b)
        else PMF.pure false := by
  simp only [authKemInsiderCcaExperiment, hpkeAuthKemRed, authPhase1Sample, authPostValid,
    decHPKEAuthChoice.decode_enc, ProbComp.eval_uniform, apply_ite (OracleComp.evalWith _),
    apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun kr hkr => ?_
  rw [show _ = fun req => PMF.pure (hpkeAuthPhase1Oracle K ks aead kr.2 req) from
    funext (authKemRedPhase1Handler_eval_eq K ks aead hSSLen kr.2)]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  cases hvs : validSender choice.pkS choice.skS <;> cases hval : valid choice.msg₀ choice.msg₁ <;>
    try solve | simp [PMF.bind_const, PMF.map]
  simp only [↓reduceIte, PMF.map_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine PMF.bind_congr_on_support _ _ _ fun encOut henc => ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.map _) ?_)
    congr 2
    funext req
    rw [authKemRedPhase2Handler_eval_eq K ks aead hSSLen]
    dsimp only [hpkeAuthPhase2Oracle]
    generalize aead.encrypt (ks encOut.2 choice.info).1 _ choice.aad
      (ks encOut.2 choice.info).2 = ctStar
    split_ifs with h1 h2
    on_goal 2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      simp [hpkeAuthOpenFn, h2.1, h2.2, hCorr kr hkr choice.pkS choice.skS hvs encOut henc]
    all_goals rfl
  · simp only [↓reduceIte, pmf_norm]
    rw [PMF.bind_comm (ProbComp.eval sampleSS)]
    refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun ssChal =>
      congrArg (PMF.map _) ?_))
    congr 2
    funext req
    simp only [authKemRedPhase2Handler_eval_eq K ks aead hSSLen, apply_ite PMF.pure]

private theorem eval_authKdfPrfExp_false (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (A : HPKEAuthCCAAdv) :
    ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthKdfRed K validSender ks aead valid knCap A) false) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (authHybrid1 K validSender sampleSS ks aead valid A b)).map (· ^^ b) := by
  simp only [kdfPrfExperiment, hpkeAuthKdfRed, authHybrid1, authPhase1Sample, authPostValid,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, apply_ite (OracleComp.evalWith _),
    apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  pmf_swap with b kr choice
  cases validSender choice.pkS choice.skS <;> cases valid choice.msg₀ choice.msg₁ <;>
    try solve | simp [PMF.bind_const, PMF.map]
  simp only [Bool.and_self, ↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap with encOut ss
  simp only [List.take_of_length_le (hKnCap ss _),
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  congr 3
  funext req
  simpa only [authKdfRedPhase2Handler, authPhase2Spec, apply_ite PMF.pure] using
    hpkePhase2KdfHandler_eval_real ks aead (hKnCap ss) _ req

private theorem eval_authKdfPrfExp_true (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {knCap pad : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : HPKEAuthCCAAdv) :
    ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthKdfRed K validSender ks aead valid knCap A) true) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
          (hpkeAuthAeadRed K validSender ks sampleKN aead pad A) b)).map (· ^^ b) := by
  simp only [kdfPrfExperiment, hpkeAuthKdfRed, aeadIndCcaExperiment, hpkeAuthAeadRed, ↓reduceIte,
    ProbOracleComp.eval_runState, eval_cachedSamplerOracle, ProbComp.eval_uniform,
    apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  pmf_swap with b kr choice
  cases hvs : validSender choice.pkS choice.skS <;> cases hval : valid choice.msg₀ choice.msg₁
  on_goal 4 =>
    simp only [hval, Bool.true_and, ↓reduceIte, decAuthAeadRedState.decode_enc, runWith_norm,
      cachedDistOracle, Cslib.memoize, List.lookup_nil, pmf_norm]
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun encOut =>
      PMF.bind_congr_on_support _ _ _ fun knStar hknStar => ?_)
    simp only [List.take_of_length_le (hKnSupp knStar hknStar),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    set ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀) choice.aad knStar.2
    simpa only [authAeadRedPhase2Handler, authKdfRedPhase2Handler,
      ProbOracleComp.runWith_pure_state, cachedDistOracle, Cslib.memoize, ProbComp.eval_map,
      ↓reduceIte, Prod.mk.eta, StateT.run, PMF.map, Function.comp_def, pmf_norm] using
      congrArg (PMF.map fun g => g ^^ b)
      (hpkePhase2_aeadKdf_bisim hKnSupp hPtLen choice.info choice.aad ctStar hknStar
        (authPhase2Spec K ks aead kr.2 choice.pkS encOut.1 choice.info choice.aad ctStar)
        (fun req hm hi ha hc => by
          dsimp only [authPhase2Spec] at hm hi ha hc ⊢
          rcases hq : decHPKEAuthQuery.decode req.2 with ⟨_, _, _, _, _⟩
          simp_all) (A.guess choice.state encOut.1 ctStar)).symm
  all_goals
    simp only [hval, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      decAuthAeadRedState.decode_enc, PMF.bind_const, runWith_norm, pmf_norm]

/-- **Intermediate concrete single-shot chosen-sender Auth-mode HPKE Insider-`IND-CCA2` reduction
bound** (fixed-instance advantage inequality, not an asymptotic `Negligible` security theorem; see
`#18314` for multi-message/asymptotic extensions; IRTF RFC 9180, Sections 4, 4.1, 5.1.3, and 6.1;
Alwen et al., EUROCRYPT 2021, Section 6.2, locator not verified): the challenger generates only
`(pkR, skR) ← K.keyGen`, and the adversary adaptively chooses `(pkS*, skS*)` (admissible under
`validSender`) after Phase-1 `OpenAuth` queries. Under `K.CorrectOn validSender`, Auth-mode
Insider-`IND-CCA2` advantage is bounded by twice the two-stage Auth-KEM Insider-CCA advantage of
`hpkeAuthKemRed`, plus twice the KDF-PRF advantage of `hpkeAuthKdfRed`, plus the one-time AEAD-CCA
advantage of `hpkeAuthAeadRed`. -/
theorem hpkeAuth_indCca2_adv_le
    (K : AuthKEM) (validSender : List Bool → List Bool → Bool) (hCorr : K.CorrectOn validSender)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv)
    {ssLen knCap pad : ℕ}
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (hpkeAuthIndCca2Experiment K validSender ks aead valid A false)
        (hpkeAuthIndCca2Experiment K validSender ks aead valid A true) ≤
      2 * Experiment.advantage
          (authKemInsiderCcaExperiment K validSender sampleSS
            (hpkeAuthKemRed ks aead valid ssLen A) false)
          (authKemInsiderCcaExperiment K validSender sampleSS
            (hpkeAuthKemRed ks aead valid ssLen A) true) +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeAuthKdfRed K validSender ks aead valid knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeAuthKdfRed K validSender ks aead valid knCap A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeAuthAeadRed K validSender ks sampleKN aead pad A) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeAuthAeadRed K validSender ks sampleKN aead pad A) true) := by
  let μ := ProbComp.eval (authPhase1Sample K ks aead A)
  let P (x : (List Bool × List Bool) × HPKEAuthChoice) := validSender x.2.pkS x.2.skS
  let G (u : Bool) (x : (List Bool × List Bool) × HPKEAuthChoice) (b : Bool) : Game :=
    ProbComp.eval (authPostValid K sampleSS ks aead valid A x.1 x.2 u b)
  let F (u b : Bool) : Game := μ.bind fun x => if P x then G u x b else PMF.pure false
  have hRealEq (b : Bool) :
      ProbComp.eval (hpkeAuthIndCca2Experiment K validSender ks aead valid A b) = F false b := by
    simp only [hpkeAuthIndCca2Experiment, F, μ, P, G, authPhase1Sample, authPostValid,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun kr => congrArg (PMF.bind _) (funext fun ch => by
      cases validSender ch.pkS ch.skS <;> cases valid ch.msg₀ ch.msg₁ <;> simp))
  have hH1Eq (b : Bool) :
      ProbComp.eval (authHybrid1 K validSender sampleSS ks aead valid A b) = F true b := by
    simp only [authHybrid1, F, μ, P, G, apply_ite ProbComp.eval, pmf_norm]
  simp only [Experiment.advantage,
    eval_authKemInsiderCcaExp K validSender hCorr sampleSS ks aead valid hSSLen A false,
    eval_authKemInsiderCcaExp K validSender hCorr sampleSS ks aead valid hSSLen A true,
    eval_authKdfPrfExp_false K validSender sampleSS sampleKN ks aead valid hKnCap A,
    eval_authKdfPrfExp_true K validSender sampleSS sampleKN ks aead valid hKnSupp hPtLen A,
    hRealEq, hH1Eq]
  rw [← Game.advantage_cond_uniform_bool_xor μ P (G false) (G true)]
  simpa only [add_assoc] using
    (Game.advantage_le_two_mul_uniform_bool_xor (F false) (F true)).trans
      (add_le_add le_rfl (Game.advantage_le_two_mul_uniform_bool_xor (F true)
        (fun b => ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
          (hpkeAuthAeadRed K validSender ks sampleKN aead pad A) b))))

/-! #### Strict-PPT / oracle-PPT certificates for Insider-`IND-CCA2` reductions -/

/-- Framed encoding of the 3-argument `AuthKEM.authDecap` call `((enc, skR), pkS)` (framing the
first two bit strings left-associated, distinct from right-associated `encTripleBits`). -/
abbrev encAuthDecapInputBits : (List Bool × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd encBits encBits) encBits

private theorem hpkeAuthOpenFn_polyTime (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      encAuthDecapInputBits (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits)) :
    ComputableInPolyTime (fun p : List Bool × HPKEAuthQuery => hpkeAuthOpenFn K ks aead p.1 p.2)
      (encProd encBits encHPKEAuthQuery) (encSilentOption encBits) := by
  have heq : (fun p : List Bool × HPKEAuthQuery => hpkeAuthOpenFn K ks aead p.1 p.2) =
      (fun p => match K.authDecap p.2.enc p.1 p.2.pkS with
        | none => none
        | some ss =>
          let kn := ks ss p.2.info
          aead.decrypt kn.1 p.2.ct p.2.aad kn.2) := by
    funext ⟨skR, q⟩
    simp only [hpkeAuthOpenFn]
    cases K.authDecap q.enc skR q.pkS <;> rfl
  rw [heq]
  realize_ppt

private theorem isPPTOn_hpkeAuthPhase1 (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthCCAAdv)
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      encAuthDecapInputBits (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encHPKEAuthChoice A.choose) :
    IsPPTOn (encProd encBits encBits) encHPKEAuthChoice
      (fun kr => (A.choose kr.1).run fun req =>
        pure (hpkeAuthPhase1Oracle K ks aead kr.2 req)) := by
  have hOpen := hpkeAuthOpenFn_polyTime K ks aead hDecap hKs hDec
  have hO1 : ComputableInPolyTime
      (fun p : List Bool × (Unit × List Bool) => hpkeAuthPhase1Oracle K ks aead p.1 p.2)
      (encProd encBits (encProd encUnit encBits)) encBits := by
    unfold hpkeAuthPhase1Oracle
    realize_ppt
  exact hChoose.isPPTOn_run (operationEncoding := encUnit) (prepare := Prod.fst) (by realize_ppt)
    (hO1.comp (g := fun p : (List Bool × List Bool) × (Unit × List Bool) => (p.1.2, p.2))
      (by realize_ppt)).isPPTOn

/-- Dynamic-input strict oracle-PPT certificate for `(hpkeAuthKemRed ...).choose`. -/
theorem isOraclePPTOn_hpkeAuthKemRed_choose
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEAuthCCAAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encHPKEAuthChoice A.choose) :
    IsOraclePPTOn encBits encAuthKEMInsiderChoice
      (hpkeAuthKemRed ks aead valid ssLen A).choose := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encBits encUnit) encBits
      (fun p : List Bool × (Unit × List Bool) => authKemRedPhase1Handler ks aead ssLen p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold authKemRedPhase1Handler
    realize_ppt
  have hRun : IsOraclePPTOn encBits encHPKEAuthChoice
      (fun pkR => OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (authKemRedPhase1Handler ks aead ssLen))
        (A.choose pkR)) :=
    hChoose.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := id) (by realize_ppt) hHandler
  unfold hpkeAuthKemRed
  dsimp only
  realize_ppt

/-- Dynamic-input strict oracle-PPT certificate for `(hpkeAuthKemRed ...).guess`. -/
theorem isOraclePPTOn_hpkeAuthKemRed_guess
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEAuthCCAAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hGuess : IsOraclePPTOn encTripleBits encBool
      (fun p => let ⟨st, enc, ct⟩ := p; A.guess st enc ct)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => let ⟨st, enc, ss⟩ := p;
        (hpkeAuthKemRed ks aead valid ssLen A).guess st enc ss) := by
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall
        (encProd (encProd encBits encBits) (encProd encBits encHPKEAuthQuery)) encUnit)
      encBits
      (fun ⟨⟨⟨pkS, enc⟩, ⟨ss, forb⟩⟩, req⟩ =>
        authKemRedPhase2Handler ks aead ssLen pkS enc ss forb req) := by
    dsimp only [encStatelessHandlerCall]
    unfold authKemRedPhase2Handler authKemRedPhase1Handler
    realize_ppt
  have hPhase2 : IsOraclePPTOn (encProd encTripleBits encBool) encBool
      (fun a =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (authKemRedPhase2Handler ks aead ssLen (decHPKEAuthChoice.decode a.1.1).pkS
              a.1.2.1 a.1.2.2
              ⟨(decHPKEAuthChoice.decode a.1.1).pkS, a.1.2.1,
                (decHPKEAuthChoice.decode a.1.1).info, (decHPKEAuthChoice.decode a.1.1).aad,
                aead.encrypt (ks a.1.2.2 (decHPKEAuthChoice.decode a.1.1).info).1
                  (if a.2 then (decHPKEAuthChoice.decode a.1.1).msg₁
                   else (decHPKEAuthChoice.decode a.1.1).msg₀)
                  (decHPKEAuthChoice.decode a.1.1).aad
                  (ks a.1.2.2 (decHPKEAuthChoice.decode a.1.1).info).2⟩))
          (A.guess (decHPKEAuthChoice.decode a.1.1).state a.1.2.1
            (aead.encrypt (ks a.1.2.2 (decHPKEAuthChoice.decode a.1.1).info).1
              (if a.2 then (decHPKEAuthChoice.decode a.1.1).msg₁
               else (decHPKEAuthChoice.decode a.1.1).msg₀)
              (decHPKEAuthChoice.decode a.1.1).aad
              (ks a.1.2.2 (decHPKEAuthChoice.decode a.1.1).info).2))) :=
    hGuess.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun a : (List Bool × List Bool × List Bool) × Bool =>
        let choice := decHPKEAuthChoice.decode a.1.1
        let kn := ks a.1.2.2 choice.info
        (choice.state, a.1.2.1,
          aead.encrypt kn.1 (if a.2 then choice.msg₁ else choice.msg₀) choice.aad kn.2))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun a : ((List Bool × List Bool × List Bool) × Bool) × (Unit × List Bool) =>
          let choice := decHPKEAuthChoice.decode a.1.1.1
          let kn := ks a.1.1.2.2 choice.info
          let ctStar := aead.encrypt kn.1 (if a.1.2 then choice.msg₁ else choice.msg₀)
            choice.aad kn.2
          (((choice.pkS, a.1.1.2.1),
            (a.1.1.2.2, ⟨choice.pkS, a.1.1.2.1, choice.info, choice.aad, ctStar⟩)), a.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold hpkeAuthKemRed
  dsimp only
  realize_ppt

/-- Fixed-instance oracle-PPT realizability helper on `encUnit` for `hpkeAuthKdfRed` (falls short of
a uniform security-parameter PPT certificate because `encUnit` collapses the polynomial step bound
to a constant on one frozen instance; tracked in `#18314`). -/
theorem isOraclePPTOn_hpkeAuthKdfRed (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (knCap : ℕ) (A : HPKEAuthCCAAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      encAuthDecapInputBits (encSilentOption encBits))
    (hValidSender : ComputableInPolyTime (fun p : List Bool × List Bool => validSender p.1 p.2)
      (encProd encBits encBits) encBool)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encHPKEAuthChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool
      (fun p => let ⟨st, enc, ct⟩ := p; A.guess st enc ct)) :
    IsOraclePPTOn encUnit encBool
      (fun _ => hpkeAuthKdfRed K validSender ks aead valid knCap A) := by
  have hOpen := hpkeAuthOpenFn_polyTime K ks aead hDecap hKs hDec
  have hPhase1 := isPPTOn_hpkeAuthPhase1 K ks aead A hDecap hKs hDec hChoose
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall
        (encProd (encProd encBits encBits) (encProd encHPKEAuthChoice encBits)) encUnit)
      encBits
      (fun ⟨⟨⟨skR, encStar⟩, ⟨ch, ctStar⟩⟩, req⟩ =>
        authKdfRedPhase2Handler K ks aead knCap skR ch.pkS encStar ch.info ch.aad ctStar req) := by
    dsimp only [encStatelessHandlerCall]
    unfold authKdfRedPhase2Handler hpkePhase2KdfHandler authPhase2Spec
    realize_ppt
  have hPhase2 : IsOraclePPTOn
      (encProd (encProd encBits encBits) (encProd encHPKEAuthChoice encBits)) encBool
      (fun ⟨⟨skR, encStar⟩, ⟨ch, ctStar⟩⟩ =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (authKdfRedPhase2Handler K ks aead knCap skR ch.pkS encStar ch.info ch.aad ctStar))
          (A.guess ch.state encStar ctStar)) :=
    hGuess.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun p : (List Bool × List Bool) × (HPKEAuthChoice × List Bool) =>
        let ⟨⟨_, encStar⟩, ⟨ch, ctStar⟩⟩ := p
        (ch.state, encStar, ctStar))
      (by realize_ppt) hHandler
  unfold hpkeAuthKdfRed
  realize_ppt

/-- Fixed-instance PPT realizability helper on `encUnit` for `(hpkeAuthAeadRed ...).choose` (falls
short of a uniform security-parameter PPT certificate because `encUnit` collapses the polynomial
step bound to a constant on one frozen instance; tracked in `#18314`). Note: for odd-prime groups
when `q - 1` is not a power of two (so `K.keyGen` and `K.authEncap` have non-dyadic atom
probabilities `1 / (q - 1)` on `(ZMod q)ˣ`), `hKeyGen` and `hEncap` are unsatisfiable on exact
`DHKEMParams.toWordAuthKEM` (and the conclusion is provably `False` when the stored `skR` marginal
is non-dyadic); a `CloseTo` transfer for Auth mode is tracked in `#18314`. -/
theorem isPPTOn_hpkeAuthAeadRed_choose (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      encAuthDecapInputBits (encSilentOption encBits))
    (hValidSender : ComputableInPolyTime (fun p : List Bool × List Bool => validSender p.1 p.2)
      (encProd encBits encBits) encBool)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encHPKEAuthChoice A.choose) :
    IsPPTOn encUnit encAEADChoice
      (fun _ => (hpkeAuthAeadRed K validSender ks sampleKN aead pad A).choose) := by
  have hPhase1 := isPPTOn_hpkeAuthPhase1 K ks aead A hDecap hKs hDec hChoose
  unfold hpkeAuthAeadRed
  dsimp only
  realize_ppt

/-- Dynamic-input strict oracle-PPT certificate for `(hpkeAuthAeadRed ...).guess`. -/
theorem isOraclePPTOn_hpkeAuthAeadRed_guess (K : AuthKEM)
    (validSender : List Bool → List Bool → Bool)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {knCap : ℕ} (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      encAuthDecapInputBits (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hGuess : IsOraclePPTOn encTripleBits encBool
      (fun p => let ⟨st, enc, ct⟩ := p; A.guess st enc ct)) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (hpkeAuthAeadRed K validSender ks sampleKN aead pad A).guess p.1 p.2) := by
  have hHandler : IsOraclePPTOn
      (encHandlerCall (encProd encAuthAeadRedState encBits) encUnit
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        authAeadRedPhase2Handler K ks sampleKN aead pad caller.1 caller.2 req cache) := by
    have hOpen := hpkeAuthOpenFn_polyTime K ks aead hDecap hKs hDec
    have hSampleEnc : IsPPTOn encUnit encBits (fun _ => encProd encBits encBits <$> sampleKN) :=
      hSampleKN.map (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
    dsimp only [encHandlerCall]
    unfold authAeadRedPhase2Handler hpkePhase2AeadHandler authPhase2Spec
    realize_ppt
  refine (isOraclePPTOn_hpkeAeadPhase2_run (decState := decAuthAeadRedState)
    (guard := AuthAeadRedState.senderOk)
    (handler := authAeadRedPhase2Handler K ks sampleKN aead pad)
    (guess := A.guess) (prepare := fun p => (p.1.advState, p.1.encStar, p.2)) (knCap := knCap)
    (by realize_ppt) (by realize_ppt) hGuess hHandler
    (fun caller req cache result hres => by
      dsimp only [authAeadRedPhase2Handler, hpkePhase2AeadHandler, authPhase2Spec] at hres
      split_ifs at hres with h1 h2 h3
      on_goal 3 =>
        supp_cases hres with ⟨res, hmemC, rfl⟩
        exact cachedSamplerOracle_sampleKN_step hKnSupp (res := res)
          (info := (decHPKEAuthQuery.decode req.2).info)
          ((Cslib.Encoding.length_undelimit_le _).trans
            ((Cslib.Encoding.length_dropDelimited_le _).trans
              (Cslib.Encoding.length_dropDelimited_le _)))
          hmemC
      all_goals supp_cases hres; exact Or.inl rfl)).of_eq fun p => by
    dsimp only [hpkeAuthAeadRed, ProbOracleComp.simulateState]
    cases (decAuthAeadRedState.decode p.1).senderOk <;> simp [bind_pure_comp]

/-! ### 2. Auth-mode HPKE Sender Authentication (`hpkeAuth_senderAuth_adv_le`) -/

/-- Phase-1 plaintext/context choice of an Auth-mode outsider sender-authentication adversary. -/
structure HPKEAuthSenderChoice where
  /-- Plaintext sealed honestly by the sender `skS` to `pkR`. -/
  pt : List Bool
  /-- Application context `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- Saved adversary state passed to the forgery stage. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `HPKEAuthSenderChoice`. -/
enc_structure encHPKEAuthSenderChoice : HPKEAuthSenderChoice where
  pt : encBits, info : encBits, aad : encBits, state : encBits

/-- Outsider sender-authentication adversary for Auth-mode HPKE: given `(pkR, pkS)` (without
either secret key), chooses a plaintext/context to be sealed honestly, receives `(enc*, ct*)`, and
attempts to forge a distinct ciphertext `(enc_f, info_f, aad_f, ct_f)` accepted by
`OpenAuth(..., skR, pkS)`. -/
structure HPKEAuthSenderAdv where
  /-- Stage 1: given `(pkR, pkS)`, choose plaintext, context, AAD, and saved state. -/
  choose : List Bool → List Bool → ProbComp HPKEAuthSenderChoice
  /-- Stage 2: given `(state, enc*, ct*)`, emit a candidate forgery `(enc_f, info_f, aad_f, ct_f)`.
  -/
  forge : List Bool → List Bool → List Bool → ProbComp HPKEBaseQuery

/-- Outsider challenge `(pkR, pkS, enc*, ss_chal)` for an `AuthKEM` (in `Outsider-Auth`,
`ss_chal` is always the real shared secret `encOut.2`; in `Outsider-CCA`, `ss_chal` is real in
world `false` and drawn from `sampleSS` in world `true`). -/
structure AuthKEMOutsiderChallenge where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Honest sender public key `pkS`. -/
  pkS : List Bool
  /-- Honest encapsulation `enc*`. -/
  enc : List Bool
  /-- Shared secret `ss_chal` (always real in Outsider-Auth; real or random in Outsider-CCA). -/
  ss : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AuthKEMOutsiderChallenge`. -/
enc_structure encAuthKEMOutsiderChallenge : AuthKEMOutsiderChallenge where
  pkR : encBits, pkS : encBits, enc : encBits, ss : encBits

/-- **Single-shot, non-adaptive (one-challenge, zero-decryption-oracle) Auth-mode HPKE Outsider
Sender Authentication (`INT-CTXT`) experiment** (Alwen et al., EUROCRYPT 2021, §6.3, locator not
verified): the adversary receives one honest sender ciphertext `(enc*, ct*)` with no decryption
oracle and wins if it outputs a distinct ciphertext tuple
`(enc_f, info_f, aad_f, ct_f) ≠ (enc*, info*, aad*, ct*)` that decrypts cleanly under
`OpenAuth(·, skR, pkS)`. -/
@[expose] noncomputable def hpkeAuthSenderAuthExperiment (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let knStar := ks encOut.2 choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
    return false
  else
    match K.authDecap f.enc kr.2 ksKey.1 with
    | none => return false
    | some ssF =>
      let knF := ks ssF f.info
      return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome

/-- **Auth-KEM Outsider-Auth benchmark security game** (not a reduction; Alwen et al.,
EUROCRYPT 2021, §3.2, locator not verified): reveals `(pkR, pkS, enc*, encOut.2)` with the **real**
shared secret `encOut.2` in both worlds, and provides an `AuthDecap(·, skR, pkS)` oracle that
returns real `K.authDecap req.2 kr.2 ksKey.1` on `req.2 == encOut.1` in both worlds (so correctness
is not absorbed) and replaces only valid `enc' ≠ enc*` decapsulations with lazily memoized
independent draws from `sampleSS` in world `true`. -/
@[expose] noncomputable def authKemOutsiderAuthExperiment
    (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (D : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let encOut ← K.authEncap kr.1 ksKey.2
  if bit then
    Prod.fst <$>
      ((D ⟨kr.1, ksKey.1, encOut.1, encOut.2⟩).runState fun req cache =>
        if req.2 == encOut.1 then
          pure (encSilentOption encBits (K.authDecap req.2 kr.2 ksKey.1), cache)
        else if (K.authDecap req.2 kr.2 ksKey.1).isSome then do
          let res ← cachedSamplerOracle (fun _ => true) sampleSS req.2 cache
          pure (encSilentOption encBits (some res.1), res.2)
        else
          pure ([], cache)).run []
  else
    (D ⟨kr.1, ksKey.1, encOut.1, encOut.2⟩).run fun req =>
      pure (encSilentOption encBits (K.authDecap req.2 kr.2 ksKey.1))

/-- **Auth-KEM Outsider-CCA benchmark security game** (not a reduction; Alwen et al.,
EUROCRYPT 2021, §3.2, locator not verified): reveals `(pkR, pkS, enc*, ss_chal)` where `ss_chal`
is `encOut.2` in world `false` and drawn from `sampleSS` in world `true`, and provides a real
`AuthDecap(·, skR, pkS)` oracle rejecting `req.2 == encOut.1` in both worlds. -/
@[expose] noncomputable def authKemOutsiderCcaExperiment
    (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (D : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssChal ← if bit then sampleSS else pure encOut.2
  (D ⟨kr.1, ksKey.1, encOut.1, ssChal⟩).run fun req =>
    if req.2 == encOut.1 then pure []
    else pure (encSilentOption encBits (K.authDecap req.2 kr.2 ksKey.1))

/-- One-time AEAD ciphertext-integrity (`INT-CTXT`) adversary: chooses `(pt, aad, state)`,
receives one encryption `ct*`, and outputs a candidate forgery `(aad_f, ct_f)`. -/
structure AEADIntCtxtAdv where
  /-- Choose plaintext, associated data, and saved state. -/
  choose : ProbComp (List Bool × List Bool × List Bool)
  /-- Given `(state, ct*)`, emit a candidate forgery `(aad_f, ct_f)`. -/
  forge : List Bool → List Bool → ProbComp (List Bool × List Bool)

/-- **One-time AEAD `INT-CTXT` benchmark security game** (not a reduction): draws
`(k*, n*) ← sampleKN`, encrypts `pt` under `aad`, and checks whether `A.forge` produces a distinct
`(aad_f, ct_f) ≠ (aad, ct*)` accepted by `aead.decrypt k* ct_f aad_f n*`. -/
@[expose] noncomputable def aeadIntCtxtExperiment
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool)) (A : AEADIntCtxtAdv) : Experiment := do
  let kn ← sampleKN
  let (pt, aad, st) ← A.choose
  let ctStar := aead.encrypt kn.1 pt aad kn.2
  let f ← A.forge st ctStar
  if f == (aad, ctStar) then return false
  else return (aead.decrypt kn.1 f.2 f.1 kn.2).isSome

/-- **Fresh-key (zero-query) AEAD `INT-CTXT` benchmark security game** (not a reduction): draws an
unseen `(k, n) ← sampleKN` and checks whether `F` outputs a ciphertext `(aad_f, ct_f)` accepted by
`aead.decrypt k ct_f aad_f n`. -/
@[expose] noncomputable def aeadFreshIntCtxtExperiment
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool)) (F : ProbComp (List Bool × List Bool)) :
    Experiment := do
  let kn ← sampleKN
  let f ← F
  return (aead.decrypt kn.1 f.2 f.1 kn.2).isSome

/-- **Reduction 1 (Auth-KEM Outsider-Auth)** for `hpkeAuth_senderAuth_adv_le`: simulates the
honest sender ciphertext using `ch.ss` and checks the adversary's forgery via one capped call to
the `AuthDecap` oracle. -/
noncomputable def hpkeAuthSenderKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (A : HPKEAuthSenderAdv) (ch : AuthKEMOutsiderChallenge) :
    FunctionOracleComp Unit Bool := do
  let choice ← ProbOracleComp.sample (A.choose ch.pkR ch.pkS)
  let knStar := ks ch.ss choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state ch.enc ctStar)
  if f == ⟨ch.enc, choice.info, choice.aad, ctStar⟩ then
    return false
  else
    let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), f.enc)
    match (Decoder.option Decoder.bits).decode raw with
    | none => return false
    | some ssF =>
      let knF := ks ssF f.info
      return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome

/-- **Reduction 1b (Auth-KEM Outsider-CCA, `enc_f = enc*` branch)** for
`hpkeAuth_senderAuth_adv_le`: zero-query distinguisher checking whether `A` forges a nontrivial
ciphertext reusing `ch.enc` under `ch.ss`. -/
noncomputable def hpkeAuthSenderCcaRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) (ch : AuthKEMOutsiderChallenge) :
    FunctionOracleComp Unit Bool := do
  let choice ← ProbOracleComp.sample (A.choose ch.pkR ch.pkS)
  let knStar := ks ch.ss choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state ch.enc ctStar)
  if f == ⟨ch.enc, choice.info, choice.aad, ctStar⟩ then
    return false
  else if f.enc == ch.enc then
    let knF := ks ch.ss f.info
    return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
  else
    return false

/-- **Reduction 2 (KDF-PRF on `ss*`, `enc_f = enc*` branch)** for `hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderKdfRedSame (K : AuthKEM)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv) : FunctionOracleComp Unit Bool := do
  let kr ← ProbOracleComp.sample K.keyGen
  let ksKey ← ProbOracleComp.sample K.keyGen
  let choice ← ProbOracleComp.sample (A.choose kr.1 ksKey.1)
  let encOut ← ProbOracleComp.sample (K.authEncap kr.1 ksKey.2)
  let rawStar ← List.take knCap <$> ProbOracleComp.query ((), choice.info)
  let knStar := (Decoder.pair Decoder.bits Decoder.bits).decode rawStar
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state encOut.1 ctStar)
  if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
    return false
  else if f.enc == encOut.1 then do
    let rawF ← List.take knCap <$> ProbOracleComp.query ((), f.info)
    let knF := (Decoder.pair Decoder.bits Decoder.bits).decode rawF
    return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
  else
    return false

/-- **Reduction 3 (KDF-PRF on `ssFresh`, `enc_f ≠ enc*` branch)** for
`hpkeAuth_senderAuth_adv_le`: seals the honest ciphertext under the real shared secret `encOut.2`
and tests the fresh `enc_f ≠ enc*` forgery key via the KDF-PRF oracle. -/
noncomputable def hpkeAuthSenderKdfRedFresh (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv) : FunctionOracleComp Unit Bool := do
  let kr ← ProbOracleComp.sample K.keyGen
  let ksKey ← ProbOracleComp.sample K.keyGen
  let choice ← ProbOracleComp.sample (A.choose kr.1 ksKey.1)
  let encOut ← ProbOracleComp.sample (K.authEncap kr.1 ksKey.2)
  let knStar := ks encOut.2 choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state encOut.1 ctStar)
  if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
    return false
  else if f.enc == encOut.1 then
    return false
  else if (K.authDecap f.enc kr.2 ksKey.1).isSome then do
    let rawF ← List.take knCap <$> ProbOracleComp.query ((), f.info)
    let knF := (Decoder.pair Decoder.bits Decoder.bits).decode rawF
    return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
  else
    return false

/-- **Reduction 4 (one-time AEAD `INT-CTXT`, `enc_f = enc* ∧ info_f = info*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderAeadRedSame (K : AuthKEM) (A : HPKEAuthSenderAdv) :
    AEADIntCtxtAdv where
  choose := do
    let kr ← K.keyGen
    let ksKey ← K.keyGen
    let choice ← A.choose kr.1 ksKey.1
    let encOut ← K.authEncap kr.1 ksKey.2
    return (choice.pt, choice.aad, encProd encBits encBits (choice.state, encOut.1))
  forge state ctStar := do
    let st := (Decoder.pair Decoder.bits Decoder.bits).decode state
    let f ← A.forge st.1 st.2 ctStar
    return (f.aad, f.ct)

/-- **Reduction 5 (fresh-key AEAD `INT-CTXT`, `enc_f = enc* ∧ info_f ≠ info*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderAeadRedDiffInfo (K : AuthKEM)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : ProbComp (List Bool × List Bool) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let knStar ← sampleKN
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  return (f.aad, f.ct)

/-- **Reduction 6 (fresh-key AEAD `INT-CTXT`, `enc_f ≠ enc*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderAeadRedFreshEnc (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : ProbComp (List Bool × List Bool) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let knStar := ks encOut.2 choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  return (f.aad, f.ct)

private theorem succProbability_map_le_add {α : Type} (p : ProbComp α)
    (f g h : α → Bool) (hle : ∀ a ∈ (ProbComp.eval p).support, h a = true →
      f a = true ∨ g a = true) :
    Experiment.succProbability (h <$> p) ≤
      Experiment.succProbability (f <$> p) + Experiment.succProbability (g <$> p) := by
  simpa only [Experiment.succProbability, ProbComp.eval_map, PMF.map, Function.comp_def] using
    Game.succProbability_bind_pure_le_add (ProbComp.eval p) hle

private theorem decode_take_pair {knCap : ℕ} {p : List Bool × List Bool}
    (h : (encProd encBits encBits p).length ≤ knCap) :
    (Decoder.pair Decoder.bits Decoder.bits).decode (List.take knCap (delimit p.1 ++ p.2)) = p := by
  have htake : List.take knCap (encProd encBits encBits p) = encProd encBits encBits p :=
    List.take_of_length_le h
  simpa only [encProd_apply, encBits_apply] using
    (congrArg (Decoder.pair Decoder.bits Decoder.bits).decode htake).trans
      ((Decoder.pair Decoder.bits Decoder.bits).decode_enc p)

private theorem eval_authKemOutsiderAuthExp_false (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (A : HPKEAuthSenderAdv) :
    ProbComp.eval (authKemOutsiderAuthExperiment K sampleSS
        (hpkeAuthSenderKemRed ks aead ssLen A) false) =
      ProbComp.eval (hpkeAuthSenderAuthExperiment K ks aead A) := by
  simp only [authKemOutsiderAuthExperiment, hpkeAuthSenderKemRed, hpkeAuthSenderAuthExperiment,
    Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap with kr ksKey
  rw [PMF.bind_comm (ProbComp.eval (K.authEncap kr.1 ksKey.2))]
  refine congrArg (PMF.bind _) (funext fun choice =>
    congrArg (PMF.bind _) (funext fun encOut => congrArg (PMF.bind _) (funext fun f => ?_)))
  split_ifs
  · simp
  · simp only [runWith_norm, pmf_norm,
      take_encSilentOption_of_le encBits (hSSLen f.enc kr.2 ksKey.1),
      (Decoder.option Decoder.bits).decode_enc]
    cases K.authDecap f.enc kr.2 ksKey.1 <;> simp

/-- Shared transcript tuple type for the Auth-mode sender-authentication game hops. -/
private abbrev SenderAuthTuple (α β : Type) :=
  (List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
    (List Bool × List Bool) × α × β × HPKEBaseQuery

/-- Shared AEAD acceptance predicate on a candidate forgery `f` under `(k, n)`. -/
private def aeadAccepts
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (kn : List Bool × List Bool) (f : HPKEBaseQuery) : Bool :=
  (aead.decrypt kn.1 f.ct f.aad kn.2).isSome

/-- Shared transcript sampler for the Auth-mode sender-authentication game hops. -/
private noncomputable def senderAuthSample {α β : Type}
    (K : AuthKEM) (sampleA : ProbComp α) (sampleB : ProbComp β)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (knOf : List Bool × List Bool → α → HPKEAuthSenderChoice → List Bool × List Bool) :
    ProbComp (SenderAuthTuple α β) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let a ← sampleA
  let b ← sampleB
  let knStar := knOf encOut a choice
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  return (kr, ksKey, choice, encOut, a, b, f)

/-- Shared predicate dispatching a candidate forgery against `(enc*, info*, aad*, ct*)`,
handling the `enc_f = enc*` branch with `onSame` and valid `enc_f ≠ enc*` with `onFresh`. -/
private def senderAuthBranch {α β : Type}
    (K : AuthKEM)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knOf : List Bool × List Bool → α → HPKEAuthSenderChoice → List Bool × List Bool)
    (onSame : List Bool × List Bool → HPKEAuthSenderChoice → α → β → HPKEBaseQuery → Bool)
    (onFresh : HPKEAuthSenderChoice → α → β → HPKEBaseQuery → Bool) :
    SenderAuthTuple α β → Bool :=
  fun ⟨kr, ksKey, choice, encOut, a, b, f⟩ =>
    let knStar := knOf encOut a choice
    let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
    if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
    else if f.enc == encOut.1 then onSame encOut choice a b f
    else if (K.authDecap f.enc kr.2 ksKey.1).isSome then onFresh choice a b f
    else false

/-- Shared distribution law expressing fresh-key AEAD `INT-CTXT` over a `senderAuthSample`
forger as `aeadAccepts` on the fresh key pair. -/
private theorem eval_aeadFreshIntCtxtExp_senderAuth {α : Type}
    (K : AuthKEM) (sampleA : ProbComp α) (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (knOf : List Bool × List Bool → α → HPKEAuthSenderChoice → List Bool × List Bool) :
    ProbComp.eval (aeadFreshIntCtxtExperiment aead sampleKN (do
        let kr ← K.keyGen
        let ksKey ← K.keyGen
        let choice ← A.choose kr.1 ksKey.1
        let encOut ← K.authEncap kr.1 ksKey.2
        let a ← sampleA
        let f ← A.forge choice.state encOut.1
          (aead.encrypt (knOf encOut a choice).1 choice.pt choice.aad (knOf encOut a choice).2)
        return (f.aad, f.ct))) =
      ProbComp.eval ((fun ⟨_, _, _, _, _, knFresh, f⟩ => aeadAccepts aead knFresh f) <$>
          senderAuthSample K sampleA sampleKN aead A knOf) := by
  simp only [aeadFreshIntCtxtExperiment, senderAuthSample, aeadAccepts, pmf_norm]
  pmf_swap with kr ksKey choice encOut a knFresh
  rfl

/-- Distribution law for the `enc_f = enc*` KDF-PRF reduction (`bit = false/true`). -/
private theorem eval_senderAuth_kdfSame
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedSame K aead knCap A) bit) =
      if bit then
        ProbComp.eval (senderAuthBranch K aead (fun _ kn _ => kn)
          (fun _ choice knStar knFresh f =>
            aeadAccepts aead (if f.info == choice.info then knStar else knFresh) f)
          (fun _ _ _ _ => false) <$>
          senderAuthSample K sampleKN sampleKN aead A (fun _ kn _ => kn))
      else
        ProbComp.eval (senderAuthBranch (β := List Bool) K aead (fun _ ss c => ks ss c.info)
          (fun _ _ ssStar _ f => aeadAccepts aead (ks ssStar f.info) f)
          (fun _ _ _ _ => false) <$>
          senderAuthSample K sampleSS sampleSS aead A (fun _ ss c => ks ss c.info)) := by
  cases bit
  · simp only [kdfPrfExperiment, hpkeAuthSenderKdfRedSame, senderAuthSample, senderAuthBranch,
      aeadAccepts, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut ssStar
    simp only [List.take_of_length_le (hKnCap ssStar _),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs <;> simp [runWith_norm, pmf_norm, decode_take_pair (hKnCap ssStar f.info)]
  · simp only [kdfPrfExperiment, hpkeAuthSenderKdfRedSame, senderAuthSample, senderAuthBranch,
      aeadAccepts, ↓reduceIte, ProbOracleComp.eval_runState, eval_cachedSamplerOracle,
      cachedDistOracle, Cslib.memoize, List.lookup_nil, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut
    refine PMF.bind_congr_on_support _ _ _ fun knStar hknStar => ?_
    simp only [List.take_of_length_le (hKnSupp knStar hknStar),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs with h1 h2 hinfo
    on_goal 2 =>
      simp [runWith_norm, List.lookup, hinfo, decode_take_pair (hKnSupp knStar hknStar),
        PMF.bind_const]
    on_goal 2 =>
      simp only [runWith_norm, List.lookup, Bool.eq_false_iff.mpr hinfo, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun knFresh hknFresh => by
        simp [decode_take_pair (hKnSupp knFresh hknFresh)]
    all_goals simp [PMF.bind_const]

/-- Distribution law for the `enc_f ≠ enc*` KDF-PRF reduction (`bit = false/true`). -/
private theorem eval_senderAuth_kdfFresh
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedFresh K ks aead knCap A) bit) =
      if bit then
        ProbComp.eval (senderAuthBranch (β := List Bool × List Bool) K aead
          (fun encOut _ c => ks encOut.2 c.info) (fun _ _ _ _ _ => false)
          (fun _ _ knFresh f => aeadAccepts aead knFresh f) <$>
          senderAuthSample K (pure ()) sampleKN aead A (fun encOut _ c => ks encOut.2 c.info))
      else
        ProbComp.eval (senderAuthBranch (β := List Bool) K aead
          (fun encOut _ c => ks encOut.2 c.info) (fun _ _ _ _ _ => false)
          (fun _ _ ssFresh f => aeadAccepts aead (ks ssFresh f.info) f) <$>
          senderAuthSample K (pure ()) sampleSS aead A (fun encOut _ c => ks encOut.2 c.info)) := by
  cases bit
  · simp only [kdfPrfExperiment, hpkeAuthSenderKdfRedFresh, senderAuthSample, senderAuthBranch,
      aeadAccepts, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut ssFresh
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs <;> simp [runWith_norm, pmf_norm, decode_take_pair (hKnCap ssFresh f.info)]
  · simp only [kdfPrfExperiment, hpkeAuthSenderKdfRedFresh, senderAuthSample, senderAuthBranch,
      aeadAccepts, ↓reduceIte, ProbOracleComp.eval_runState, eval_cachedSamplerOracle,
      cachedDistOracle, Cslib.memoize, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs
    on_goal 3 =>
      simp only [runWith_norm, List.lookup_nil, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun knFresh hknFresh => by
        simp [decode_take_pair (hKnSupp knFresh hknFresh)]
    all_goals simp [PMF.bind_const]

/-- Distribution law for the zero-query Outsider-CCA reduction (`bit = false/true`). -/
private theorem eval_senderAuth_outsiderCca
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (bit : Bool) :
    ProbComp.eval (authKemOutsiderCcaExperiment K sampleSS (hpkeAuthSenderCcaRed ks aead A) bit) =
      if bit then
        ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
          (hpkeAuthSenderKdfRedSame K aead knCap A) false)
      else
        ProbComp.eval (senderAuthBranch (α := Unit) (β := List Bool) K aead
          (fun encOut _ c => ks encOut.2 c.info)
          (fun encOut _ _ _ f => aeadAccepts aead (ks encOut.2 f.info) f)
          (fun _ _ _ _ => false) <$>
          senderAuthSample K (pure ()) sampleSS aead A (fun encOut _ c => ks encOut.2 c.info)) := by
  cases bit
  · simp only [authKemOutsiderCcaExperiment, hpkeAuthSenderCcaRed, senderAuthSample,
      senderAuthBranch, aeadAccepts, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey
    rw [PMF.bind_comm (ProbComp.eval (K.authEncap kr.1 ksKey.2))]
    refine congrArg (PMF.bind _) (funext fun choice => congrArg (PMF.bind _) (funext fun encOut =>
      ?_))
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun f => by split_ifs <;> rfl)
  · rw [eval_senderAuth_kdfSame K sampleSS sampleKN ks aead A hKnCap hKnSupp false]
    simp only [authKemOutsiderCcaExperiment, hpkeAuthSenderCcaRed, senderAuthSample,
      senderAuthBranch, aeadAccepts, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut ssStar
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun f => by split_ifs <;> rfl)

private theorem senderAuth_outsiderSplit
    (K : AuthKEM) (hCorr : K.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {ssLen knCap : ℕ}
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (hSSSupp : ∀ ss ∈ (ProbComp.eval sampleSS).support, ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (authKemOutsiderAuthExperiment K sampleSS
        (hpkeAuthSenderKemRed ks aead ssLen A) true) ≤
      Experiment.succProbability (authKemOutsiderCcaExperiment K sampleSS
          (hpkeAuthSenderCcaRed ks aead A) false) +
        Experiment.succProbability (kdfPrfExperiment ks sampleSS sampleKN
          (hpkeAuthSenderKdfRedFresh K ks aead knCap A) false) := by
  let baseSample :=
    senderAuthSample K (pure ()) sampleSS aead A (fun encOut _ c => ks encOut.2 c.info)
  have hAll : ProbComp.eval (authKemOutsiderAuthExperiment K sampleSS
      (hpkeAuthSenderKemRed ks aead ssLen A) true) =
      ProbComp.eval (senderAuthBranch (α := Unit) (β := List Bool) K aead
        (fun encOut _ c => ks encOut.2 c.info)
        (fun encOut _ _ _ f => aeadAccepts aead (ks encOut.2 f.info) f)
        (fun _ _ s f => aeadAccepts aead (ks s f.info) f) <$> baseSample) := by
    simp only [authKemOutsiderAuthExperiment, hpkeAuthSenderKemRed, baseSample, senderAuthSample,
      senderAuthBranch, aeadAccepts, ↓reduceIte, ProbOracleComp.eval_runState, runWith_norm,
      pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun kr hkr =>
      PMF.bind_congr_on_support _ _ _ fun ksKey hksKey => ?_
    rw [PMF.bind_comm (ProbComp.eval (K.authEncap kr.1 ksKey.2))]
    refine congrArg (PMF.bind _) (funext fun choice =>
      PMF.bind_congr_on_support _ _ _ fun encOut hencOut => ?_)
    have hdec := hCorr kr hkr ksKey hksKey encOut hencOut
    rw [PMF.bind_comm (ProbComp.eval sampleSS)]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs with h1 h2 h3
    · simp [runWith_norm, PMF.bind_const]
    · simp [runWith_norm, eq_of_beq h2, hdec, Decoder.option, Decoder.bits,
        List.take_of_length_le (hSSLen _ _ _ _ hdec), pmf_norm, PMF.bind_const]
    · simp only [runWith_norm, Bool.eq_false_iff.mpr h2, h3, Bool.false_eq_true, ↓reduceIte,
        eval_cachedSamplerOracle, cachedDistOracle, Cslib.memoize, List.lookup_nil, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun ss hss => by
        simp [Decoder.option, Decoder.bits, List.take_of_length_le (hSSSupp ss hss), runWith_norm]
    · simp [runWith_norm, mt beq_iff_eq.mpr h2, Bool.eq_false_iff.mpr h3, Decoder.option,
        Decoder.bits, PMF.bind_const]
  simp only [Experiment.succProbability, hAll,
    eval_senderAuth_outsiderCca K sampleSS sampleKN ks aead A hKnCap hKnSupp false,
    eval_senderAuth_kdfFresh K sampleSS sampleKN ks aead A hKnCap hKnSupp false,
    Bool.false_eq_true, ↓reduceIte]
  exact succProbability_map_le_add baseSample _ _ _ fun ⟨_, _, _, _, _, _, _⟩ _ hwin => by
    dsimp only [senderAuthBranch] at hwin ⊢
    split_ifs at hwin ⊢ <;> tauto

/-- Distribution law for the one-time AEAD `INT-CTXT` reduction `hpkeAuthSenderAeadRedSame`. -/
private theorem eval_aeadIntCtxtExp_senderAuthSame
    (K : AuthKEM) (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) :
    ProbComp.eval (aeadIntCtxtExperiment aead sampleKN (hpkeAuthSenderAeadRedSame K A)) =
      ProbComp.eval ((fun ⟨_, _, c, _, kn, _, f⟩ =>
        if (f.aad, f.ct) == (c.aad, aead.encrypt kn.1 c.pt c.aad kn.2) then false
        else aeadAccepts aead kn f) <$>
        senderAuthSample K sampleKN sampleKN aead A (fun _ kn _ => kn)) := by
  simp only [aeadIntCtxtExperiment, hpkeAuthSenderAeadRedSame, senderAuthSample, aeadAccepts,
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc, apply_ite ProbComp.eval, pmf_norm]
  pmf_swap with kr ksKey choice encOut knStar
  rw [PMF.bind_const]
  exact congrArg (PMF.bind _) (funext fun f => by split_ifs <;> rfl)

private theorem senderAuth_sameEnc_aeadBound
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedSame K aead knCap A) true) ≤
      Experiment.succProbability
          (aeadIntCtxtExperiment aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
        Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
          (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) := by
  simp only [Experiment.succProbability,
    eval_senderAuth_kdfSame K sampleSS sampleKN ks aead A hKnCap hKnSupp true, ↓reduceIte,
    eval_aeadIntCtxtExp_senderAuthSame, hpkeAuthSenderAeadRedDiffInfo,
    eval_aeadFreshIntCtxtExp_senderAuth K sampleKN sampleKN aead A (fun _ kn _ => kn)]
  exact succProbability_map_le_add _ _ _ _ fun
      ⟨_, _, c, e, kn, _, ⟨fe, fi, fa, fc⟩⟩ _ hw => by
    dsimp only [senderAuthBranch, aeadAccepts] at hw ⊢
    split_ifs at hw with h1 h2 hinfo
    · have hne : ((fa, fc) == (c.aad, aead.encrypt kn.1 c.pt c.aad kn.2)) = false :=
        beq_eq_false_iff_ne.mpr fun hp => h1 (by cases hp; simp [eq_of_beq h2, eq_of_beq hinfo])
      exact Or.inl (by simp [hne, hw])
    · exact Or.inr hw

private theorem senderAuth_freshEnc_aeadBound
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedFresh K ks aead knCap A) true) ≤
      Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
        (hpkeAuthSenderAeadRedFreshEnc K ks aead A)) := by
  have hFresh : ProbComp.eval (aeadFreshIntCtxtExperiment aead sampleKN
      (hpkeAuthSenderAeadRedFreshEnc K ks aead A)) =
      ProbComp.eval ((fun ⟨_, _, _, _, _, knFresh, f⟩ => aeadAccepts aead knFresh f) <$>
        senderAuthSample K (pure ()) sampleKN aead A (fun encOut _ c => ks encOut.2 c.info)) := by
    rw [← eval_aeadFreshIntCtxtExp_senderAuth K (pure ()) sampleKN aead A _]
    simp only [aeadFreshIntCtxtExperiment, hpkeAuthSenderAeadRedFreshEnc, pmf_norm]
  simp only [Experiment.succProbability,
    eval_senderAuth_kdfFresh K sampleSS sampleKN ks aead A hKnCap hKnSupp true, ↓reduceIte,
    hFresh, ProbComp.eval_map]
  exact Game.succProbability_mono (Probability.PMF.map_true_mono _ fun
      ⟨_, _, _, _, _, _, _⟩ _ hw => by
    dsimp only [senderAuthBranch] at hw ⊢
    split_ifs at hw
    exact hw)

/-- **Intermediate concrete single-shot, non-adaptive Auth-mode HPKE Sender Authentication
(`INT-CTXT`) reduction bound** (fixed-instance forgery-probability inequality, not an asymptotic
`Negligible` security theorem; see `#18314` for multi-message/adaptive/asymptotic extensions;
IRTF RFC 9180, Sections 4, 4.1, 5.1.3, and 6.1; Alwen et al., EUROCRYPT 2021, Section 6.3,
locator not verified): for any correct `AuthKEM` `K` (`hCorr : K.Correct`), key schedule `ks`,
nonce-based AEAD `aead`, and single-shot non-adaptive outsider forging adversary `A`, the
probability of producing any nontrivial valid Auth-mode ciphertext (whether `enc_f = enc*` or
`enc_f ≠ enc*`) is bounded by the Auth-KEM Outsider-Auth advantage, the Auth-KEM Outsider-CCA
advantage (for the `enc_f = enc*` branch), two KDF-PRF advantages, one-time AEAD `INT-CTXT`, and
two fresh-key AEAD `INT-CTXT` terms (different `info` and fresh `enc`). -/
theorem hpkeAuth_senderAuth_adv_le
    (K : AuthKEM) (hCorr : K.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {ssLen knCap : ℕ}
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (hSSSupp : ∀ ss ∈ (ProbComp.eval sampleSS).support, ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (hpkeAuthSenderAuthExperiment K ks aead A) ≤
      Experiment.advantage
          (authKemOutsiderAuthExperiment K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) false)
          (authKemOutsiderAuthExperiment K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) true) +
        Experiment.advantage
          (authKemOutsiderCcaExperiment K sampleSS (hpkeAuthSenderCcaRed ks aead A) false)
          (authKemOutsiderCcaExperiment K sampleSS (hpkeAuthSenderCcaRed ks aead A) true) +
        Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) true) +
        Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeAuthSenderKdfRedFresh K ks aead knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeAuthSenderKdfRedFresh K ks aead knCap A) true) +
        Experiment.succProbability
          (aeadIntCtxtExperiment aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
        Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
          (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) +
        Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
          (hpkeAuthSenderAeadRedFreshEnc K ks aead A)) := by
  have hStep (e₀ e₁ : Experiment) {r : ℝ≥0} (hr : Experiment.succProbability e₁ ≤ r) :
      Experiment.succProbability e₀ ≤ Experiment.advantage e₀ e₁ + r :=
    ((add_comm (Experiment.succProbability e₁) _) ▸
      Game.succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add le_rfl hr)
  rw [Experiment.succProbability, ← eval_authKemOutsiderAuthExp_false K sampleSS ks aead hSSLen A]
  have hCcaEq : Experiment.succProbability
      (authKemOutsiderCcaExperiment K sampleSS (hpkeAuthSenderCcaRed ks aead A) true) =
      Experiment.succProbability
        (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) false) :=
    congrArg Game.succProbability (by
      simpa only [↓reduceIte] using
        eval_senderAuth_outsiderCca K sampleSS sampleKN ks aead A hKnCap hKnSupp true)
  have hCca := hStep (authKemOutsiderCcaExperiment K sampleSS (hpkeAuthSenderCcaRed ks aead A)
      false) (authKemOutsiderCcaExperiment K sampleSS (hpkeAuthSenderCcaRed ks aead A) true)
    (hCcaEq.symm ▸ hStep (kdfPrfExperiment ks sampleSS sampleKN
      (hpkeAuthSenderKdfRedSame K aead knCap A) false) _
      (senderAuth_sameEnc_aeadBound K sampleSS sampleKN ks aead A hKnCap hKnSupp))
  have hFresh := hStep (kdfPrfExperiment ks sampleSS sampleKN
      (hpkeAuthSenderKdfRedFresh K ks aead knCap A) false) _
    (senderAuth_freshEnc_aeadBound K sampleSS sampleKN ks aead A hKnCap hKnSupp)
  exact (hStep _ _ ((senderAuth_outsiderSplit K hCorr sampleSS sampleKN ks aead A hSSLen hSSSupp
    hKnCap hKnSupp).trans (add_le_add hCca hFresh))).trans_eq (by ring)

/-! #### Strict-PPT / oracle-PPT certificates for Auth-mode sender-auth reductions -/

/-- Strict oracle-PPT certificate for `hpkeAuthSenderKemRed`. -/
theorem isOraclePPTOn_hpkeAuthSenderKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (A : HPKEAuthSenderAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encAuthKEMOutsiderChallenge encBool
      (hpkeAuthSenderKemRed ks aead ssLen A) := by
  unfold hpkeAuthSenderKemRed
  realize_ppt

/-- Dynamic-input strict oracle-PPT certificate for `hpkeAuthSenderCcaRed`. -/
theorem isOraclePPTOn_hpkeAuthSenderCcaRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => let ⟨st, enc, ct⟩ := p; A.forge st enc ct)) :
    IsOraclePPTOn encAuthKEMOutsiderChallenge encBool
      (hpkeAuthSenderCcaRed ks aead A) := by
  unfold hpkeAuthSenderCcaRed
  realize_ppt

/-- Strict oracle-PPT certificate for `hpkeAuthSenderKdfRedSame`. -/
theorem isOraclePPTOn_hpkeAuthSenderKdfRedSame (K : AuthKEM)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool (fun _ => hpkeAuthSenderKdfRedSame K aead knCap A) := by
  unfold hpkeAuthSenderKdfRedSame
  realize_ppt

/-- Strict oracle-PPT certificate for `hpkeAuthSenderKdfRedFresh`. -/
theorem isOraclePPTOn_hpkeAuthSenderKdfRedFresh (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      encAuthDecapInputBits (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool
      (fun _ => hpkeAuthSenderKdfRedFresh K ks aead knCap A) := by
  unfold hpkeAuthSenderKdfRedFresh
  realize_ppt

/-- Strict-PPT certificate for `(hpkeAuthSenderAeadRedSame K A).choose`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedSame_choose (K : AuthKEM) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2)) :
    IsPPTOn encUnit encTripleBits (fun _ => (hpkeAuthSenderAeadRedSame K A).choose) := by
  unfold hpkeAuthSenderAeadRedSame
  dsimp only
  realize_ppt

/-- Strict-PPT certificate for `(hpkeAuthSenderAeadRedSame K A).forge`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedSame_forge (K : AuthKEM) (A : HPKEAuthSenderAdv)
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => (hpkeAuthSenderAeadRedSame K A).forge p.1 p.2) := by
  unfold hpkeAuthSenderAeadRedSame
  dsimp only
  realize_ppt

/-- Strict-PPT certificate for `hpkeAuthSenderAeadRedDiffInfo`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedDiffInfo (K : AuthKEM)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsPPTOn encUnit (encProd encBits encBits)
      (fun _ => hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A) := by
  unfold hpkeAuthSenderAeadRedDiffInfo
  realize_ppt

/-- Strict-PPT certificate for `hpkeAuthSenderAeadRedFreshEnc`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedFreshEnc (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsPPTOn encUnit (encProd encBits encBits)
      (fun _ => hpkeAuthSenderAeadRedFreshEnc K ks aead A) := by
  unfold hpkeAuthSenderAeadRedFreshEnc
  realize_ppt

/-! ### 3. Boundary and separation witnesses -/

/-- Correlated-tag `AuthKEM`: emits `ss = [false]` whenever `pkR = skS` and `([true, b], [b])`
for a fresh random bit `b` otherwise, separating chosen-sender Insider-CCA (advantage `1`) from
independent honest-sender KCI (advantage `1 / 2`) for the fixed `enc`-ignoring OTP distinguisher
below (not across all adversaries, since `enc` exposes `b`). -/
private noncomputable def corrTagAuthKEM : AuthKEM where
  keyGen := (fun t : Bool => ([t], [t])) <$> ProbComp.uniform Bool
  authEncap pkR skS :=
    if pkR == skS then pure ([false], [false])
    else (fun b : Bool => ([true, b], [b])) <$> ProbComp.uniform Bool
  authDecap
    | [false], _, _ => some [false]
    | [true, b], _, _ => some [b]
    | _, _, _ => none

private def corrTagValidSender (pkS skS : List Bool) : Bool :=
  pkS == skS && (pkS == [true] || pkS == [false])

/-- Negative witness for chosen-sender Insider-CCA (`hpkeAuthIndCca2Experiment` and
`authKemInsiderCcaExperiment`): `corrTagAuthKEM` satisfies `CorrectOn corrTagValidSender`, yet an
adaptive chosen-sender adversary choosing `(pkS*, skS*) = (pkR, pkR) ∈ keyGen.support` wins
`hpkeAuthIndCca2Experiment` with exact advantage `1` and `authKemInsiderCcaExperiment` with exact
advantage `1 / 2` (against uniform 1-bit `sampleSS`). -/
private example :
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [])
    let otp : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨fun k pt _ _ => [k.headD false ^^ pt.headD false],
       fun k ct _ _ => some [k.headD false ^^ ct.headD false]⟩
    let sSS : ProbComp (List Bool) := (fun b : Bool => [b]) <$> ProbComp.uniform Bool
    let A : HPKEAuthCCAAdv :=
      ⟨fun pkR => pure ⟨pkR, pkR, [false], [true], [], [], []⟩,
       fun _ _ ctStar => pure (ctStar == [true])⟩
    let D : AuthKEMInsiderAdv :=
      ⟨fun pkR => pure ⟨pkR, pkR, []⟩, fun _ _ ss => pure (ss == [false])⟩
    corrTagAuthKEM.CorrectOn corrTagValidSender ∧
      Experiment.advantage
          (hpkeAuthIndCca2Experiment corrTagAuthKEM corrTagValidSender ks otp (fun _ _ => true) A
            false)
          (hpkeAuthIndCca2Experiment corrTagAuthKEM corrTagValidSender ks otp (fun _ _ => true) A
            true) = 1 ∧
      Experiment.advantage
          (authKemInsiderCcaExperiment corrTagAuthKEM corrTagValidSender sSS D false)
          (authKemInsiderCcaExperiment corrTagAuthKEM corrTagValidSender sSS D true) = 1 / 2 := by
  intro ks otp sSS A D
  have hHpke (b : Bool) : ProbComp.eval (hpkeAuthIndCca2Experiment corrTagAuthKEM
      corrTagValidSender ks otp (fun _ _ => true) A b) = PMF.pure b := by
    ext x; cases b <;>
      simp only [hpkeAuthIndCca2Experiment, corrTagAuthKEM, corrTagValidSender, ks, otp, A,
        ProbComp.eval_uniform, runWith_norm, pmf_norm, PMF.bind_apply, tsum_bool] <;>
      cases x <;> simp [PMF.uniformOfFintype_apply, PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  have hKemF : ProbComp.eval (authKemInsiderCcaExperiment corrTagAuthKEM corrTagValidSender sSS D
      false) = PMF.pure true := by
    ext x
    simp only [authKemInsiderCcaExperiment, corrTagAuthKEM, corrTagValidSender, sSS, D,
      ProbComp.eval_uniform, runWith_norm, pmf_norm, PMF.bind_apply, tsum_bool]
    cases x <;> simp [PMF.uniformOfFintype_apply, PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  have hKemT : ProbComp.eval (authKemInsiderCcaExperiment corrTagAuthKEM corrTagValidSender sSS D
      true) true = (2 : ENNReal)⁻¹ := by
    simp only [authKemInsiderCcaExperiment, corrTagAuthKEM, corrTagValidSender, sSS, D,
      ProbComp.eval_uniform, runWith_norm, pmf_norm, PMF.bind_apply, tsum_bool,
      PMF.uniformOfFintype_apply]
    simpa using (by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one] :
      (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ = 2⁻¹)
  refine ⟨fun _ _ _ _ _ out hout => by
      dsimp only [corrTagAuthKEM] at hout ⊢
      split_ifs at hout <;> [supp_cases hout; supp_cases hout with ⟨b, rfl⟩] <;> rfl,
    by rw [Experiment.advantage, hHpke false, hHpke true, Game.advantage_pure_false_left]
       simp [Game.succProbability], ?_⟩
  apply NNReal.eq
  simp only [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, hKemF, hKemT,
    PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Separation baseline for `corrTagAuthKEM`: under independent honest-sender KCI
(`ksKey ← corrTagAuthKEM.keyGen`), the same OTP distinguisher achieves advantage `1 / 2 < 1`,
strictly below the chosen-sender Insider-CCA advantage `1`. -/
private example :
    let otpEncrypt (k pt : List Bool) : List Bool := [k.headD false ^^ pt.headD false]
    let honestKci (bit : Bool) : Experiment := do
      let kr ← corrTagAuthKEM.keyGen
      let ksKey ← corrTagAuthKEM.keyGen
      let encOut ← corrTagAuthKEM.authEncap kr.1 ksKey.2
      return otpEncrypt encOut.2 (if bit then [true] else [false]) == [true]
    Experiment.advantage (honestKci false) (honestKci true) = 1 / 2 := by
  intro otpEncrypt honestKci
  have hEval (bit : Bool) : (ProbComp.eval (honestKci bit) true).toReal =
      if bit then (3 : ℝ) / 4 else 1 / 4 := by
    have hFT : ([false] == [true]) = false := rfl
    have hTF : ([true] == [false]) = false := rfl
    cases bit <;>
    · simp only [honestKci, corrTagAuthKEM, otpEncrypt, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_uniform, pmf_norm]
      rw [PMF.bind_apply (p := PMF.uniformOfFintype Bool), tsum_bool,
        PMF.bind_apply (p := PMF.uniformOfFintype Bool), tsum_bool,
        PMF.bind_apply (p := PMF.uniformOfFintype Bool), tsum_bool]
      simp only [PMF.uniformOfFintype_apply, beq_self_eq_true, hFT, hTF, Bool.false_eq_true,
        ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
      rw [PMF.bind_apply (p := PMF.uniformOfFintype Bool), tsum_bool]
      simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool, Nat.cast_ofNat,
        List.headD, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, beq_self_eq_true,
        hFT, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add, add_zero, mul_one]
      ennreal_to_real
      norm_num
  apply NNReal.eq
  simp only [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, hEval false,
    hEval true, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- Separation witness between `authKemOutsiderAuthExperiment` and `authKemOutsiderCcaExperiment`:
`K_leak` (a correct `AuthKEM` leaking `ss = enc = [true]` and rejecting all `enc' ≠ [true]`) has
exact `Outsider-Auth` advantage `0` against every distinguisher `D`, while a 0-query distinguisher
wins `Outsider-CCA` with exact advantage `1`. -/
private example (D : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool) :
    let K_leak : AuthKEM :=
      { keyGen := pure ([], []), authEncap := fun _ _ => pure ([true], [true])
        authDecap := fun enc _ _ => if enc == [true] then some [true] else none }
    let D0 : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool :=
      fun ch => pure (ch.ss == ch.enc)
    K_leak.Correct ∧
      Experiment.advantage
          (authKemOutsiderAuthExperiment K_leak (pure [false]) D false)
          (authKemOutsiderAuthExperiment K_leak (pure [false]) D true) = 0 ∧
      Experiment.advantage
          (authKemOutsiderCcaExperiment K_leak (pure [false]) D0 false)
          (authKemOutsiderCcaExperiment K_leak (pure [false]) D0 true) = 1 := by
  let K_leak : AuthKEM :=
    { keyGen := pure ([], []), authEncap := fun _ _ => pure ([true], [true])
      authDecap := fun enc _ _ => if enc == [true] then some [true] else none }
  refine ⟨fun _ _ _ _ out hout => by supp_cases hout; rfl, ?_, ?_⟩
  · have hconst :
        (fun (q : Unit × List Bool) (state : List (List Bool × List Bool)) =>
          ProbComp.eval
            (if q.2 == [true] then
              pure (encSilentOption encBits (K_leak.authDecap q.2 [] []), state)
            else if (K_leak.authDecap q.2 [] []).isSome then do
              let res ← cachedSamplerOracle (fun _ => true) (pure [false]) q.2 state
              pure (encSilentOption encBits (some res.1), res.2)
            else pure ([], state))) =
        (fun q state =>
          PMF.pure (encSilentOption encBits (K_leak.authDecap q.2 [] []), state)) := by
      funext q state
      dsimp only [K_leak]
      by_cases h : (q.2 == [true]) = true <;> simp [h]
    have heq : ProbComp.eval (authKemOutsiderAuthExperiment K_leak (pure [false]) D true) =
        ProbComp.eval (authKemOutsiderAuthExperiment K_leak (pure [false]) D false) := by
      simp only [authKemOutsiderAuthExperiment, K_leak, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
      rw [hconst, ProbOracleComp.runWith_pure_state]
      simp [K_leak, runWith_norm, pmf_norm]
    rw [Experiment.advantage, heq, Game.advantage_self]
  · have hF : ProbComp.eval (authKemOutsiderCcaExperiment K_leak (pure [false])
        (fun ch => pure (ch.ss == ch.enc)) false) = PMF.pure true := by
      simp [authKemOutsiderCcaExperiment, K_leak, runWith_norm, pmf_norm]
    have hT : ProbComp.eval (authKemOutsiderCcaExperiment K_leak (pure [false])
        (fun ch => pure (ch.ss == ch.enc)) true) = PMF.pure false := by
      simp [authKemOutsiderCcaExperiment, K_leak, runWith_norm, pmf_norm]
    rw [Experiment.advantage, hF, hT, Game.advantage_comm, Game.advantage_pure_false_left]
    simp [Game.succProbability]

/-- Non-absorption and negative witnesses for `authKemOutsiderAuthExperiment` and
`authKemOutsiderCcaExperiment`:
1. `K_bad` (`authDecap = fun _ _ _ => none`) has exact advantage `0` against the 1-query `enc*`
   distinguisher in both `Outsider-Auth` and `Outsider-CCA` (neither game absorbs `K.Correct`).
2. `K_broken` (`authDecap _ _ _ := some [true]`) is broken in `Outsider-Auth` with advantage `1`. -/
private example :
    let K_bad : AuthKEM :=
      { keyGen := pure ([], []), authEncap := fun _ _ => pure ([true], [false])
        authDecap := fun _ _ _ => none }
    let K_broken : AuthKEM :=
      { keyGen := pure ([], []), authEncap := fun _ _ => pure ([true], [true])
        authDecap := fun _ _ _ => some [true] }
    let D1 : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool :=
      fun ch => do
        let r ← ProbOracleComp.query ((), ch.enc)
        pure (!r.isEmpty)
    let D2 : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool :=
      fun _ => do
        let r ← ProbOracleComp.query ((), [false])
        pure (r == encSilentOption encBits (some [true]))
    Experiment.advantage
        (authKemOutsiderAuthExperiment K_bad (pure [false]) D1 false)
        (authKemOutsiderAuthExperiment K_bad (pure [false]) D1 true) = 0 ∧
      Experiment.advantage
        (authKemOutsiderCcaExperiment K_bad (pure [false]) D1 false)
        (authKemOutsiderCcaExperiment K_bad (pure [false]) D1 true) = 0 ∧
      Experiment.advantage
        (authKemOutsiderAuthExperiment K_broken (pure [false]) D2 false)
        (authKemOutsiderAuthExperiment K_broken (pure [false]) D2 true) = 1 := by
  let K_bad : AuthKEM :=
    { keyGen := pure ([], []), authEncap := fun _ _ => pure ([true], [false])
      authDecap := fun _ _ _ => none }
  let K_broken : AuthKEM :=
    { keyGen := pure ([], []), authEncap := fun _ _ => pure ([true], [true])
      authDecap := fun _ _ _ => some [true] }
  let D1 : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool :=
    fun ch => do let r ← ProbOracleComp.query ((), ch.enc); pure (!r.isEmpty)
  let D2 : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool :=
    fun _ => do
      let r ← ProbOracleComp.query ((), [false])
      pure (r == encSilentOption encBits (some [true]))
  refine ⟨?_, ?_, ?_⟩
  · have hEq : ProbComp.eval (authKemOutsiderAuthExperiment K_bad (pure [false]) D1 false) =
        ProbComp.eval (authKemOutsiderAuthExperiment K_bad (pure [false]) D1 true) := by
      simp only [authKemOutsiderAuthExperiment, K_bad, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.eval_runState, pmf_norm]
      simp [D1, runWith_norm, pmf_norm]
    rw [Experiment.advantage, hEq, Game.advantage_self]
  · have hEq : ProbComp.eval (authKemOutsiderCcaExperiment K_bad (pure [false]) D1 false) =
        ProbComp.eval (authKemOutsiderCcaExperiment K_bad (pure [false]) D1 true) := by
      simp [authKemOutsiderCcaExperiment, K_bad, D1, runWith_norm, pmf_norm]
    rw [Experiment.advantage, hEq, Game.advantage_self]
  · have hF : ProbComp.eval (authKemOutsiderAuthExperiment K_broken (pure [false]) D2 false) =
        PMF.pure true := by
      simp [authKemOutsiderAuthExperiment, K_broken, D2, runWith_norm, pmf_norm]
    have hT : ProbComp.eval (authKemOutsiderAuthExperiment K_broken (pure [false]) D2 true) =
        PMF.pure false := by
      simp only [authKemOutsiderAuthExperiment, K_broken, ↓reduceIte,
        ProbOracleComp.eval_runState, pmf_norm]
      simp [D2, eval_cachedSamplerOracle, cachedDistOracle, Cslib.memoize, runWith_norm, pmf_norm]
    rw [Experiment.advantage, hF, hT, Game.advantage_comm, Game.advantage_pure_false_left]
    simp [Game.succProbability]

end Cslib.Crypto.Protocols.HPKE
