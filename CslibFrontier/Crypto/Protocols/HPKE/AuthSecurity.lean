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
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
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

1. **Auth-mode Insider-`IND-CCA2` (`hpkeAuth_indCca2_adv_le`):** defines `AuthKEM`, embeds it
   into `AuthKEM.toEffectiveKEM`, and reduces single-shot Insider-CCA2 (where the adversary
   receives the sender secret key `skS` and queries `OpenAuth` under arbitrary `pkS'`) directly to
   `hpkeBase_indCca2_adv_le`, certifying every adapter and reduction with `IsPPTOn`/`IsOraclePPTOn`.
2. **Auth-mode Outsider Sender Authentication (`hpkeAuth_senderAuth_adv_le`):** bounds single-shot,
   non-adaptive outsider ciphertext forgery probability (covering both `enc_f = enc*` and
   `enc_f ≠ enc*`) by Auth-KEM Outsider-Auth, two KDF-PRF hops, one-time AEAD `INT-CTXT`, and
   fresh-key AEAD `INT-CTXT`, with direct strict-PPT / oracle-PPT certificates for all six
   reductions.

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
  `Cslib.Crypto.Protocols.HPKE.AuthKEM.toEffectiveKEM`: word-level authenticated KEM and its
  effective plain-KEM embedding.
* `Cslib.Crypto.Protocols.HPKE.HPKEAuthPub`, `Cslib.Crypto.Protocols.HPKE.HPKEAuthQuery`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMChallenge`, `Cslib.Crypto.Protocols.HPKE.HPKEAuthCCAAdv`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthIndCca2Experiment`,
  `Cslib.Crypto.Protocols.HPKE.authKemInsiderCcaExperiment`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthToBaseAdv`, `Cslib.Crypto.Protocols.HPKE.hpkeAuthKemRed`:
  Auth-mode Insider-CCA2 experiments and reductions.
* `Cslib.Crypto.Protocols.HPKE.HPKEAuthSenderChoice`,
  `Cslib.Crypto.Protocols.HPKE.HPKEAuthSenderAdv`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMOutsiderChallenge`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAuthExperiment`,
  `Cslib.Crypto.Protocols.HPKE.authKemOutsiderAuthExperiment`,
  `Cslib.Crypto.Protocols.HPKE.AEADIntCtxtAdv`, `Cslib.Crypto.Protocols.HPKE.aeadIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.HPKE.aeadFreshIntCtxtExperiment`:
  Auth-mode sender authentication benchmark security experiments.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKemRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKdfRedSame`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKdfRedFresh`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedSame`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedDiffInfo`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedFreshEnc`: explicit sender-auth reductions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.AuthKEM.toEffectiveKEM_correct`: correctness preservation.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuth_indCca2_adv_le`: intermediate concrete single-shot
  Auth-mode Insider-`IND-CCA2` reduction bound.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuth_senderAuth_adv_le`: intermediate concrete single-shot,
  non-adaptive Auth-mode sender authentication (`INT-CTXT`) reduction bound.
* `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKdfRedSame`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKdfRedFresh`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedSame_choose`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedSame_forge`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedDiffInfo`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedFreshEnc`: direct strict-PPT /
  oracle-PPT certificates for every Auth-mode reduction.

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

/-- Correctness of an `AuthKEM`: decapsulating any supported `authEncap kr.1 ks.2` output under
`(kr.2, ks.1)` recovers the exact shared secret. -/
@[expose] def AuthKEM.Correct (K : AuthKEM) : Prop :=
  ∀ kr ∈ (ProbComp.eval K.keyGen).support,
    ∀ ks ∈ (ProbComp.eval K.keyGen).support,
      ∀ out ∈ (ProbComp.eval (K.authEncap kr.1 ks.2)).support,
        K.authDecap out.1 kr.2 ks.1 = some out.2

/-- Public/insider key bundle `(pkR, pkS, skS)` given to an Auth-mode Insider-CCA2 adversary. -/
structure HPKEAuthPub where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Honest sender public key `pkS`. -/
  pkS : List Bool
  /-- Honest sender secret key `skS` (corrupted / revealed in Insider-CCA2). -/
  skS : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `HPKEAuthPub`. -/
dec_structure encHPKEAuthPub decHPKEAuthPub : HPKEAuthPub where
  pkR : Decoder.bits, pkS : Decoder.bits, skS : Decoder.bits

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

/-- Insider-CCA2 challenge bundle `(pkR, pkS, skS, enc*, ss_chal)` for an `AuthKEM`. -/
structure AuthKEMChallenge where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Sender public key `pkS`. -/
  pkS : List Bool
  /-- Sender secret key `skS` (given to the insider adversary). -/
  skS : List Bool
  /-- Challenge encapsulation `enc*`. -/
  enc : List Bool
  /-- Real or random shared secret `ss_chal`. -/
  ss : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AuthKEMChallenge`. -/
enc_structure encAuthKEMChallenge : AuthKEMChallenge where
  pkR : encBits, pkS : encBits, skS : encBits, enc : encBits, ss : encBits

/-- Two-stage Auth-mode Insider-CCA2 adversary for single-shot HPKE. -/
structure HPKEAuthCCAAdv where
  /-- Phase 1: given `(pkR, pkS, skS)`, query `OpenAuth` and emit `HPKEBaseChoice`. -/
  choose : HPKEAuthPub → FunctionOracleComp Unit HPKEBaseChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query `OpenAuth` (excluding the challenge) and guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Embed an `AuthKEM` as a plain word-level `KEM` whose effective public key bundles
`(pkR, pkS, skS)` and whose effective ciphertext bundles a canonically framed `(pkS', enc')`
(rejecting non-canonically framed ciphertexts with `none`). -/
@[expose] noncomputable def AuthKEM.toEffectiveKEM (K : AuthKEM) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let kr ← K.keyGen
    let ks ← K.keyGen
    return (encHPKEAuthPub ⟨kr.1, ks.1, ks.2⟩, kr.2)
  encaps pkEff :=
    let pub := decHPKEAuthPub.decode pkEff
    (fun p => (encProd encBits encBits (pub.pkS, p.1), p.2)) <$> K.authEncap pub.pkR pub.skS
  decaps skR ctEff :=
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode ctEff
    if encProd encBits encBits p == ctEff then K.authDecap p.2 skR p.1 else none

/-- `AuthKEM.Correct` implies `K.toEffectiveKEM.Correct`. -/
theorem AuthKEM.toEffectiveKEM_correct {K : AuthKEM} (hCorr : K.Correct) :
    K.toEffectiveKEM.Correct := by
  intro keys hkeys out hout
  dsimp only [AuthKEM.toEffectiveKEM] at hkeys hout ⊢
  supp_cases hkeys with ⟨kr, hkr, ks, hks, rfl⟩
  simp only [decHPKEAuthPub.decode_enc] at hout
  supp_cases hout with ⟨p, hp, rfl⟩
  simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, beq_self_eq_true, ↓reduceIte]
  exact hCorr kr hkr ks hks p hp

/-- Strict-PPT certificate for `AuthKEM.toEffectiveKEM.keyGen`. -/
theorem isPPTOn_toEffectiveKEM_keyGen (K : AuthKEM)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen)) :
    IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.toEffectiveKEM.keyGen) := by
  unfold AuthKEM.toEffectiveKEM
  dsimp only
  realize_ppt

/-- Strict-PPT certificate for `AuthKEM.toEffectiveKEM.encaps`. -/
theorem isPPTOn_toEffectiveKEM_encaps (K : AuthKEM)
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2)) :
    IsPPTOn encBits (encProd encBits encBits) K.toEffectiveKEM.encaps := by
  unfold AuthKEM.toEffectiveKEM
  dsimp only
  realize_ppt

/-- Polynomial-time certificate for `AuthKEM.toEffectiveKEM.decaps`. -/
theorem toEffectiveKEM_decaps_polyTime (K : AuthKEM)
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encBits) (encSilentOption encBits)) :
    ComputableInPolyTime (fun p : List Bool × List Bool => K.toEffectiveKEM.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  have hReenc : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        encProd encBits encBits ((Decoder.pair Decoder.bits Decoder.bits).decode p.2))
      (encProd encBits encBits) encBits := by
    realize_ppt
  unfold AuthKEM.toEffectiveKEM
  dsimp only
  realize_ppt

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
not verified): the adversary receives `(pkR, pkS, skS)` (insider corruption of the sender key),
queries `OpenAuth` under arbitrary `pkS'`, receives `(enc*, ct*)` authenticated from `skS`, and
guesses `bit` without querying `(pkS, enc*, info*, aad*, ct*)`. -/
@[expose] noncomputable def hpkeAuthIndCca2Experiment (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← (A.choose ⟨kr.1, ksKey.1, ksKey.2⟩).run fun req =>
    pure (hpkeAuthPhase1Oracle K ks aead kr.2 req)
  if valid choice.msg₀ choice.msg₁ then
    let encOut ← K.authEncap kr.1 ksKey.2
    let kn := ks encOut.2 choice.info
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (hpkeAuthPhase2Oracle K ks aead kr.2 ksKey.1 encOut.1 choice.info choice.aad ctStar req)
  else
    return false

/-- **Auth-KEM Insider-`IND-CCA` benchmark security game** (not a reduction; Alwen et al.,
EUROCRYPT 2021, §3.2, locator not verified): reveals `(pkR, pkS, skS, enc*, ss_chal)` and provides
an `AuthDecap` oracle answering canonically framed `encProd encBits encBits (pkS', enc')` while
rejecting `(pkS, enc*)` and non-canonically framed queries. -/
@[expose] noncomputable def authKemInsiderCcaExperiment
    (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (D : AuthKEMChallenge → FunctionOracleComp Unit Bool) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssChal ← if bit then sampleSS else pure encOut.2
  (D ⟨kr.1, ksKey.1, ksKey.2, encOut.1, ssChal⟩).run fun req =>
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
    if p == (ksKey.1, encOut.1) || encProd encBits encBits p != req.2 then pure []
    else pure (encSilentOption encBits (K.authDecap p.2 kr.2 p.1))

/-- Query-forwarding adapter translating an `HPKEAuthQuery` word into an effective `HPKEBaseQuery`
word on `K.toEffectiveKEM`, capping decryption replies at `q.ct.length + pad + 1` bits. -/
private def authQueryForwardHandler (pad : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEAuthQuery.decode req.2
  List.take (q.ct.length + pad + 1) <$>
    ProbOracleComp.query
      ((), encHPKEBaseQuery ⟨encProd encBits encBits (q.pkS, q.enc), q.info, q.aad, q.ct⟩)

/-- Adapt an Auth-mode `HPKEAuthCCAAdv` to a Base-mode `HPKEBaseCCAAdv` playing against
`K.toEffectiveKEM` with reply-capped query forwarding. -/
noncomputable def hpkeAuthToBaseAdv (pad : ℕ) (A : HPKEAuthCCAAdv) : HPKEBaseCCAAdv where
  choose pkEff :=
    ProbOracleComp.simulate (authQueryForwardHandler pad) (A.choose (decHPKEAuthPub.decode pkEff))
  guess state ctEff ctStar :=
    ProbOracleComp.simulate (authQueryForwardHandler pad)
      (A.guess state ((Decoder.pair Decoder.bits Decoder.bits).decode ctEff).2 ctStar)

/-- Strict oracle-PPT certificate for `(hpkeAuthToBaseAdv pad A).choose`. -/
theorem isOraclePPTOn_hpkeAuthToBaseAdv_choose (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hChoose : IsOraclePPTOn encHPKEAuthPub encHPKEBaseChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice (hpkeAuthToBaseAdv pad A).choose := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encBits encUnit) encBits
      (fun p : List Bool × (Unit × List Bool) => authQueryForwardHandler pad p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold authQueryForwardHandler
    realize_ppt
  unfold hpkeAuthToBaseAdv
  dsimp only
  exact hChoose.isOraclePPTOn_simulate (operationEncoding := encUnit)
    (prepare := decHPKEAuthPub.decode) (by realize_ppt) hHandler

/-- Strict oracle-PPT certificate for `(hpkeAuthToBaseAdv pad A).guess`. -/
theorem isOraclePPTOn_hpkeAuthToBaseAdv_guess (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (hpkeAuthToBaseAdv pad A).guess p.1 p.2.1 p.2.2) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encTripleBits encUnit) encBits
      (fun p : (List Bool × List Bool × List Bool) × (Unit × List Bool) =>
        authQueryForwardHandler pad p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold authQueryForwardHandler
    realize_ppt
  unfold hpkeAuthToBaseAdv
  dsimp only
  exact hGuess.isOraclePPTOn_simulate (operationEncoding := encUnit)
    (prepare := fun p : List Bool × List Bool × List Bool =>
      (p.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1).2, p.2.2))
    (by realize_ppt) hHandler

/-- **Explicit Auth-mode Insider-`IND-CCA` Auth-KEM reduction**: adapts `hpkeBaseKemRed` to
`authKemInsiderCcaExperiment`. -/
noncomputable def hpkeAuthKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : HPKEAuthCCAAdv)
    (ch : AuthKEMChallenge) : FunctionOracleComp Unit Bool :=
  hpkeBaseKemRed ks aead valid ssLen (hpkeAuthToBaseAdv pad A)
    ⟨encHPKEAuthPub ⟨ch.pkR, ch.pkS, ch.skS⟩, encProd encBits encBits (ch.pkS, ch.enc), ch.ss⟩

/-- Strict oracle-PPT certificate for `hpkeAuthKemRed`. -/
theorem isOraclePPTOn_hpkeAuthKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : HPKEAuthCCAAdv)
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
    (hChoose : IsOraclePPTOn encHPKEAuthPub encHPKEBaseChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encAuthKEMChallenge encBool (hpkeAuthKemRed ks aead valid ssLen pad A) := by
  have hBase := isOraclePPTOn_hpkeBaseKemRed ks aead valid ssLen (hpkeAuthToBaseAdv pad A)
    hKs hEnc hDec hValid (isOraclePPTOn_hpkeAuthToBaseAdv_choose pad A hChoose)
    (isOraclePPTOn_hpkeAuthToBaseAdv_guess pad A hGuess)
  unfold hpkeAuthKemRed
  exact hBase.preprocess (input := encAuthKEMChallenge)
    (prepare := fun ch : AuthKEMChallenge =>
      ⟨encHPKEAuthPub ⟨ch.pkR, ch.pkS, ch.skS⟩, encProd encBits encBits (ch.pkS, ch.enc), ch.ss⟩)
    (by realize_ppt)

private theorem isQueryBounded_authToBase_choose {q₁ : ℕ} (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hQ₁ : ∀ pub, (A.choose pub).IsQueryBounded q₁) (pkEff : List Bool) :
    ((hpkeAuthToBaseAdv pad A).choose pkEff).IsQueryBounded q₁ := by
  have h1 : ∀ req : Unit × List Bool, (authQueryForwardHandler pad req).IsQueryBounded 1 := by
    intro req
    unfold authQueryForwardHandler
    rw [← bind_pure_comp]
    exact ProbOracleComp.IsQueryBounded.query_bind_pure _ _
  exact (hQ₁ (decHPKEAuthPub.decode pkEff)).simulate h1

private theorem eval_hpkeAuthIndCca2Exp_eq_base (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : HPKEAuthCCAAdv) (b : Bool) :
    ProbComp.eval (hpkeAuthIndCca2Experiment K ks aead valid A b) =
      ProbComp.eval (hpkeBaseIndCca2Experiment K.toEffectiveKEM ks aead valid
        (hpkeAuthToBaseAdv pad A) b) := by
  simp only [hpkeAuthIndCca2Experiment, hpkeBaseIndCca2Experiment, AuthKEM.toEffectiveKEM,
    hpkeAuthToBaseAdv, runWith_norm, pmf_norm, decHPKEAuthPub.decode_enc]
  refine congrArg (PMF.bind _) (funext fun kr => congrArg (PMF.bind _) (funext fun ksKey => ?_))
  have hcap (q : HPKEAuthQuery) :
      List.take (q.ct.length + pad + 1)
          (encSilentOption encBits (hpkeAuthOpenFn K ks aead kr.2 q)) =
        encSilentOption encBits (hpkeAuthOpenFn K ks aead kr.2 q) :=
    take_encSilentOption_of_le encBits fun m hm => by
      simp only [hpkeAuthOpenFn, Option.bind_eq_some_iff] at hm
      obtain ⟨_, _, hm⟩ := hm; exact hPtLen _ _ _ _ m hm
  congr 1
  · congr 2; funext req
    simp only [authQueryForwardHandler, runWith_norm, pmf_norm, hpkeBasePhase1Oracle,
      hpkeAuthPhase1Oracle, hpkeBaseOpenFn, hpkeAuthOpenFn, decHPKEBaseQuery.decode_enc,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, beq_self_eq_true, ↓reduceIte]
    exact congrArg PMF.pure (hcap _).symm
  · funext choice
    cases valid choice.msg₀ choice.msg₁
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    · simp only [↓reduceIte, runWith_norm, pmf_norm, Function.comp_def,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      refine congrArg (PMF.bind _) (funext fun encOut => ?_)
      congr 2; funext req
      simp only [authQueryForwardHandler, runWith_norm, pmf_norm, hpkeBasePhase2Oracle,
        hpkeAuthPhase2Oracle, hpkeBaseOpenFn, hpkeAuthOpenFn, decHPKEBaseQuery.decode_enc,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, beq_self_eq_true, ↓reduceIte]
      have hiff (q : HPKEAuthQuery) (ctStar : List Bool) :
          (HPKEBaseQuery.mk (encProd encBits encBits (q.pkS, q.enc)) q.info q.aad q.ct ==
            ⟨encProd encBits encBits (ksKey.1, encOut.1), choice.info, choice.aad, ctStar⟩) =
          (q == ⟨ksKey.1, encOut.1, choice.info, choice.aad, ctStar⟩) := by
        cases q; simp [and_assoc]
      rw [hiff, apply_ite (List.take _), List.take_nil]
      congr 2
      exact (hcap _).symm

private theorem eval_authKemInsiderCcaExp_eq_base (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : HPKEAuthCCAAdv) (b : Bool) :
    ProbComp.eval (authKemInsiderCcaExperiment K sampleSS
        (hpkeAuthKemRed ks aead valid ssLen pad A) b) =
      ProbComp.eval (kemIndCcaExperiment K.toEffectiveKEM sampleSS
        (hpkeBaseKemRed ks aead valid ssLen (hpkeAuthToBaseAdv pad A)) b) := by
  have horacle (kr ksKey encOut : List Bool × List Bool) (req : Unit × List Bool) :
      (let p := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
       if p == (ksKey.1, encOut.1) || encProd encBits encBits p != req.2 then
         (pure [] : ProbComp (List Bool))
       else pure (encSilentOption encBits (K.authDecap p.2 kr.2 p.1))) =
      (if req.2 == encProd encBits encBits (ksKey.1, encOut.1) then pure []
       else pure (encSilentOption encBits (K.toEffectiveKEM.decaps kr.2 req.2))) := by
    dsimp only [AuthKEM.toEffectiveKEM]
    set p := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
    by_cases hcan : encProd encBits encBits p = req.2
    · have hiff : (p == (ksKey.1, encOut.1)) =
          (req.2 == encProd encBits encBits (ksKey.1, encOut.1)) :=
        Bool.eq_iff_iff.mpr (by
          simp only [← hcan, beq_iff_eq, EmbeddingLike.apply_eq_iff_eq])
      simp only [hiff, hcan, bne_self_eq_false, Bool.or_false, beq_self_eq_true, ↓reduceIte]
    · have hne : req.2 ≠ encProd encBits encBits (ksKey.1, encOut.1) := fun heq => hcan (by
        simp only [p, heq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc])
      simp only [bne_iff_ne.mpr hcan, Bool.or_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hne,
        Bool.false_eq_true, beq_eq_false_iff_ne.mpr hcan, encSilentOption_none]
  simp only [authKemInsiderCcaExperiment, kemIndCcaExperiment, hpkeAuthKemRed, horacle,
    AuthKEM.toEffectiveKEM, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    pmf_norm, Function.comp_def, decHPKEAuthPub.decode_enc]

/-- **Intermediate concrete single-shot Auth-mode HPKE Insider-`IND-CCA2` reduction bound**
(fixed-instance advantage inequality, not an asymptotic `Negligible` security theorem; see `#18314`
for multi-message/asymptotic extensions; IRTF RFC 9180, Sections 4, 4.1, 5.1.3, and 6.1; Alwen et
al., EUROCRYPT 2021, Section 6.2, locator not verified): even when the adversary
receives the sender's secret key `skS` (insider corruption) and queries `OpenAuth` under arbitrary
`pkS'`, Auth-mode `IND-CCA2` advantage is bounded by twice the Auth-KEM Insider-CCA advantage of
`hpkeAuthKemRed`, plus the Phase-1 encapsulation-guessing loss `2 * q₁ * γ`, plus twice the KDF-PRF
advantage, plus the one-time AEAD-CCA advantage. -/
theorem hpkeAuth_indCca2_adv_le
    (K : AuthKEM) (hCorr : K.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pub, (A.choose pub).IsQueryBounded q₁)
    (hEncGuess : ∀ kr ∈ (ProbComp.eval K.keyGen).support,
      ∀ ksKey ∈ (ProbComp.eval K.keyGen).support, ∀ c,
        Pr[(fun p => decide (p.1 = c)) <$> K.authEncap kr.1 ksKey.2] ≤ (γ : ℝ))
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (hpkeAuthIndCca2Experiment K ks aead valid A false)
        (hpkeAuthIndCca2Experiment K ks aead valid A true) ≤
      2 * Experiment.advantage
          (authKemInsiderCcaExperiment K sampleSS
            (hpkeAuthKemRed ks aead valid ssLen pad A) false)
          (authKemInsiderCcaExperiment K sampleSS
            (hpkeAuthKemRed ks aead valid ssLen pad A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed K.toEffectiveKEM ks aead valid knCap
              (hpkeAuthToBaseAdv pad A)) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed K.toEffectiveKEM ks aead valid knCap
              (hpkeAuthToBaseAdv pad A)) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead pad
              (hpkeAuthToBaseAdv pad A)) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead pad
              (hpkeAuthToBaseAdv pad A)) true) := by
  have hEncEff : ∀ keys ∈ (ProbComp.eval K.toEffectiveKEM.keyGen).support, ∀ cEff,
      Pr[(fun p => decide (p.1 = cEff)) <$> K.toEffectiveKEM.encaps keys.1] ≤ (γ : ℝ) := by
    intro keys hkeys cEff
    dsimp only [AuthKEM.toEffectiveKEM] at hkeys
    supp_cases hkeys with ⟨kr, hkr, ksKey, hksKey, rfl⟩
    have hle : ((ProbComp.eval (K.toEffectiveKEM.encaps
        (encHPKEAuthPub ⟨kr.1, ksKey.1, ksKey.2⟩))).map fun p => decide (p.1 = cEff)) true ≤
        ((ProbComp.eval (K.authEncap kr.1 ksKey.2)).map fun p =>
          decide (p.1 = ((Decoder.pair Decoder.bits Decoder.bits).decode cEff).2)) true := by
      simp only [AuthKEM.toEffectiveKEM, decHPKEAuthPub.decode_enc, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def]
      refine Probability.PMF.map_true_mono _ fun a _ ha => decide_eq_true ?_
      have h1 := congrArg (Decoder.pair Decoder.bits Decoder.bits).decode (of_decide_eq_true ha)
      simpa only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc] using congrArg Prod.snd h1
    refine le_trans ?_
      (hEncGuess kr hkr ksKey hksKey ((Decoder.pair Decoder.bits Decoder.bits).decode cEff).2)
    simpa only [ProbComp.eval_map] using ENNReal.toReal_mono (PMF.apply_ne_top _ true) hle
  have hBase := hpkeBase_indCca2_adv_le K.toEffectiveKEM (AuthKEM.toEffectiveKEM_correct hCorr)
    sampleSS sampleKN ks aead valid (hpkeAuthToBaseAdv pad A)
    (isQueryBounded_authToBase_choose pad A hQ₁) hEncEff
    (fun sk c ss h => by
      dsimp only [AuthKEM.toEffectiveKEM] at h
      split_ifs at h
      exact hSSLen _ sk _ ss h) hKnCap hKnSupp hPtLen
  simp only [Experiment.advantage,
    eval_hpkeAuthIndCca2Exp_eq_base K ks aead valid hPtLen A,
    eval_authKemInsiderCcaExp_eq_base K sampleSS ks aead valid ssLen pad A]
  exact hBase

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

/-- Outsider-Auth challenge `(pkR, pkS, enc*, ss_chal)` for an `AuthKEM`. -/
structure AuthKEMOutsiderChallenge where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Honest sender public key `pkS`. -/
  pkS : List Bool
  /-- Honest encapsulation `enc*`. -/
  enc : List Bool
  /-- Real or random shared secret `ss_chal`. -/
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
EUROCRYPT 2021, §3.2, locator not verified): reveals `(pkR, pkS, enc*, ss_chal)` without either
secret key and provides an `AuthDecap(·, skR, pkS)` oracle returning real shared secrets in world
`false` and lazily memoized independent random shared secrets via `cachedSamplerOracle` (`ssChal`
on `enc*`, an independent draw per distinct valid `enc' ≠ enc*`) in world `true`. -/
@[expose] noncomputable def authKemOutsiderAuthExperiment
    (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (D : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssChal ← if bit then sampleSS else pure encOut.2
  if bit then
    Prod.fst <$>
      ((D ⟨kr.1, ksKey.1, encOut.1, ssChal⟩).runState fun req cache =>
        if req.2 == encOut.1 then
          pure (encSilentOption encBits (some ssChal), cache)
        else if (K.authDecap req.2 kr.2 ksKey.1).isSome then do
          let res ← cachedSamplerOracle (fun _ => true) sampleSS req.2 cache
          pure (encSilentOption encBits (some res.1), res.2)
        else
          pure ([], cache)).run []
  else
    (D ⟨kr.1, ksKey.1, encOut.1, ssChal⟩).run fun req =>
      pure (encSilentOption encBits (K.authDecap req.2 kr.2 ksKey.1))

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
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderKdfRedFresh (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv) : FunctionOracleComp Unit Bool := do
  let kr ← ProbOracleComp.sample K.keyGen
  let ksKey ← ProbOracleComp.sample K.keyGen
  let choice ← ProbOracleComp.sample (A.choose kr.1 ksKey.1)
  let encOut ← ProbOracleComp.sample (K.authEncap kr.1 ksKey.2)
  let ssStar ← ProbOracleComp.sample sampleSS
  let knStar := ks ssStar choice.info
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
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : ProbComp (List Bool × List Bool) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssStar ← sampleSS
  let knStar := ks ssStar choice.info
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
    (A : HPKEAuthSenderAdv) (knOf : α → HPKEAuthSenderChoice → List Bool × List Bool) :
    ProbComp (SenderAuthTuple α β) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let a ← sampleA
  let b ← sampleB
  let knStar := knOf a choice
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  return (kr, ksKey, choice, encOut, a, b, f)

/-- Shared predicate dispatching a candidate forgery against `(enc*, info*, aad*, ct*)`,
handling the `enc_f = enc*` branch with `onSame` and valid `enc_f ≠ enc*` with `onFresh`. -/
private def senderAuthBranch {α β : Type}
    (K : AuthKEM)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knOf : α → HPKEAuthSenderChoice → List Bool × List Bool)
    (onSame : HPKEAuthSenderChoice → α → β → HPKEBaseQuery → Bool)
    (onFresh : HPKEAuthSenderChoice → α → β → HPKEBaseQuery → Bool) :
    SenderAuthTuple α β → Bool :=
  fun ⟨kr, ksKey, choice, encOut, a, b, f⟩ =>
    let knStar := knOf a choice
    let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
    if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
    else if f.enc == encOut.1 then onSame choice a b f
    else if (K.authDecap f.enc kr.2 ksKey.1).isSome then onFresh choice a b f
    else false

/-- Shared tail-matching lemma for `senderAuthSample`: commutes an unused draw `pB` past `pF a`
and reduces equality to pointwise agreement on `(a, f)` with `a ∈ pA.support`. -/
private theorem senderAuth_tail_eq {α β γ : Type}
    (pA : PMF α) (pB : PMF β) (pF : α → PMF γ) (body : α → γ → PMF Bool) (pred : α → β → γ → Bool)
    (h : ∀ a ∈ pA.support, ∀ f, body a f = pB.bind fun b => PMF.pure (pred a b f)) :
    (pA.bind fun a => (pF a).bind (body a)) =
      pA.bind fun a => pB.bind fun b => (pF a).bind fun f => PMF.pure (pred a b f) := by
  refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
  rw [funext (h a ha)]
  pmf_swap

/-- Shared distribution law expressing fresh-key AEAD `INT-CTXT` over a `senderAuthSample`
forger as `aeadAccepts` on the fresh key pair. -/
private theorem eval_aeadFreshIntCtxtExp_senderAuth {α : Type}
    (K : AuthKEM) (sampleA : ProbComp α) (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) (knOf : α → HPKEAuthSenderChoice → List Bool × List Bool) :
    ProbComp.eval (aeadFreshIntCtxtExperiment aead sampleKN (do
        let kr ← K.keyGen
        let ksKey ← K.keyGen
        let choice ← A.choose kr.1 ksKey.1
        let encOut ← K.authEncap kr.1 ksKey.2
        let a ← sampleA
        let f ← A.forge choice.state encOut.1
          (aead.encrypt (knOf a choice).1 choice.pt choice.aad (knOf a choice).2)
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
        ProbComp.eval (senderAuthBranch K aead (fun kn _ => kn)
          (fun choice knStar knFresh f =>
            aeadAccepts aead (if f.info == choice.info then knStar else knFresh) f)
          (fun _ _ _ _ => false) <$>
          senderAuthSample K sampleKN sampleKN aead A (fun kn _ => kn))
      else
        ProbComp.eval (senderAuthBranch (β := List Bool) K aead (fun ss c => ks ss c.info)
          (fun _ ssStar _ f => aeadAccepts aead (ks ssStar f.info) f)
          (fun _ _ _ _ => false) <$>
          senderAuthSample K sampleSS sampleSS aead A (fun ss c => ks ss c.info)) := by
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
        (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) bit) =
      if bit then
        ProbComp.eval (senderAuthBranch (β := List Bool × List Bool) K aead
          (fun ss c => ks ss c.info) (fun _ _ _ _ => false)
          (fun _ _ knFresh f => aeadAccepts aead knFresh f) <$>
          senderAuthSample K sampleSS sampleKN aead A (fun ss c => ks ss c.info))
      else
        ProbComp.eval (senderAuthBranch (β := List Bool) K aead (fun ss c => ks ss c.info)
          (fun _ _ _ _ => false) (fun _ _ ssFresh f => aeadAccepts aead (ks ssFresh f.info) f) <$>
          senderAuthSample K sampleSS sampleSS aead A (fun ss c => ks ss c.info)) := by
  cases bit
  · simp only [kdfPrfExperiment, hpkeAuthSenderKdfRedFresh, senderAuthSample, senderAuthBranch,
      aeadAccepts, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut
    rw [PMF.bind_comm (ProbComp.eval sampleSS)]
    refine congrArg (PMF.bind _) (funext fun ssStar => congrArg (PMF.bind _) (funext fun ssFresh =>
      congrArg (PMF.bind _) (funext fun f => ?_)))
    split_ifs <;> simp [runWith_norm, pmf_norm, decode_take_pair (hKnCap ssFresh f.info)]
  · simp only [kdfPrfExperiment, hpkeAuthSenderKdfRedFresh, senderAuthSample, senderAuthBranch,
      aeadAccepts, ↓reduceIte, ProbOracleComp.eval_runState, eval_cachedSamplerOracle,
      cachedDistOracle, Cslib.memoize, runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut
    refine senderAuth_tail_eq _ _ _ _ _ fun ssStar _ f => ?_
    split_ifs
    on_goal 3 =>
      simp only [runWith_norm, List.lookup_nil, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun knFresh hknFresh => by
        simp [decode_take_pair (hKnSupp knFresh hknFresh)]
    all_goals simp [PMF.bind_const]

private theorem senderAuth_kdfSplit
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {ssLen knCap : ℕ}
    (hSSSupp : ∀ ss ∈ (ProbComp.eval sampleSS).support, ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (authKemOutsiderAuthExperiment K sampleSS
        (hpkeAuthSenderKemRed ks aead ssLen A) true) ≤
      Experiment.succProbability (kdfPrfExperiment ks sampleSS sampleKN
          (hpkeAuthSenderKdfRedSame K aead knCap A) false) +
        Experiment.succProbability (kdfPrfExperiment ks sampleSS sampleKN
          (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false) := by
  let baseSample := senderAuthSample K sampleSS sampleSS aead A (fun ss c => ks ss c.info)
  let predAll := senderAuthBranch (β := List Bool) K aead (fun ss c => ks ss c.info)
    (fun _ s _ f => aeadAccepts aead (ks s f.info) f)
    (fun _ _ s f => aeadAccepts aead (ks s f.info) f)
  have hAll : ProbComp.eval (authKemOutsiderAuthExperiment K sampleSS
      (hpkeAuthSenderKemRed ks aead ssLen A) true) = ProbComp.eval (predAll <$> baseSample) := by
    simp only [authKemOutsiderAuthExperiment, hpkeAuthSenderKemRed, baseSample, senderAuthSample,
      predAll, senderAuthBranch, aeadAccepts, ↓reduceIte, ProbOracleComp.eval_runState,
      runWith_norm, pmf_norm]
    pmf_swap with kr ksKey choice encOut
    refine senderAuth_tail_eq _ _ _ _ _ fun ssStar hssStar f => ?_
    split_ifs with h1 h2 h3
    · simp [PMF.bind_const]
    · simp [runWith_norm, eq_of_beq h2, Decoder.option, Decoder.bits,
        List.take_of_length_le (hSSSupp ssStar hssStar), PMF.bind_const]
    · simp only [runWith_norm, h2, Bool.false_eq_true, ↓reduceIte, h3, eval_cachedSamplerOracle,
        cachedDistOracle, Cslib.memoize, List.lookup_nil, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun ssFresh hssFresh => by
        simp [runWith_norm, Decoder.option, Decoder.bits,
          List.take_of_length_le (hSSSupp ssFresh hssFresh)]
    · simp [runWith_norm, ne_of_beq_false (Bool.eq_false_iff.mpr h2), h3, Decoder.option,
        Decoder.bits, PMF.bind_const]
  simp only [Experiment.succProbability, hAll,
    eval_senderAuth_kdfSame K sampleSS sampleKN ks aead A hKnCap hKnSupp false,
    eval_senderAuth_kdfFresh K sampleSS sampleKN ks aead A hKnCap hKnSupp false,
    Bool.false_eq_true, ↓reduceIte]
  exact succProbability_map_le_add baseSample _ _ predAll fun ⟨_, _, _, _, _, _, _⟩ _ hwin => by
    dsimp only [predAll, senderAuthBranch] at hwin ⊢
    split_ifs at hwin ⊢ <;> tauto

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
  let sameSample := senderAuthSample K sampleKN sampleKN aead A (fun kn _ => kn)
  let pSame : SenderAuthTuple (List Bool × List Bool) (List Bool × List Bool) → Bool :=
    fun ⟨_, _, choice, _, knStar, _, f⟩ =>
      if (f.aad, f.ct) == (choice.aad, aead.encrypt knStar.1 choice.pt choice.aad knStar.2)
      then false else aeadAccepts aead knStar f
  have hSameAead : ProbComp.eval (aeadIntCtxtExperiment aead sampleKN
      (hpkeAuthSenderAeadRedSame K A)) = ProbComp.eval (pSame <$> sameSample) := by
    simp only [aeadIntCtxtExperiment, hpkeAuthSenderAeadRedSame, sameSample, senderAuthSample,
      pSame, aeadAccepts, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
      apply_ite ProbComp.eval, pmf_norm]
    pmf_swap with kr ksKey choice encOut knStar
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun f => by split_ifs <;> rfl)
  have hDiffAead := eval_aeadFreshIntCtxtExp_senderAuth K sampleKN sampleKN aead A (fun kn _ => kn)
  dsimp only at hDiffAead
  simp only [Experiment.succProbability,
    eval_senderAuth_kdfSame K sampleSS sampleKN ks aead A hKnCap hKnSupp true, ↓reduceIte,
    hSameAead, hpkeAuthSenderAeadRedDiffInfo, hDiffAead]
  exact succProbability_map_le_add sameSample pSame _ _ fun
      ⟨_, _, choice, encOut, knStar, _, ⟨fe, fi, fa, fc⟩⟩ _ hwin => by
    dsimp only [senderAuthBranch, pSame, aeadAccepts] at hwin ⊢
    split_ifs at hwin with h1 h2 hinfo
    · have hne : ((fa, fc) == (choice.aad, aead.encrypt knStar.1 choice.pt choice.aad knStar.2)) =
          false := beq_eq_false_iff_ne.mpr fun hp =>
        h1 (by cases hp; simp [eq_of_beq h2, eq_of_beq hinfo])
      exact Or.inl (by simp [hne, hwin])
    · exact Or.inr hwin

private theorem senderAuth_freshEnc_aeadBound
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true) ≤
      Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
        (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) := by
  have hFreshAead :=
    eval_aeadFreshIntCtxtExp_senderAuth K sampleSS sampleKN aead A (fun ss c => ks ss c.info)
  dsimp only at hFreshAead
  simp only [Experiment.succProbability,
    eval_senderAuth_kdfFresh K sampleSS sampleKN ks aead A hKnCap hKnSupp true, ↓reduceIte,
    hpkeAuthSenderAeadRedFreshEnc, hFreshAead, ProbComp.eval_map]
  exact Game.succProbability_mono (Probability.PMF.map_true_mono _ fun
      ⟨_, _, _, _, _, _, _⟩ _ hwin => by
    dsimp only [senderAuthBranch] at hwin ⊢
    split_ifs at hwin
    exact hwin)

/-- **Intermediate concrete single-shot, non-adaptive Auth-mode HPKE Sender Authentication
(`INT-CTXT`) reduction bound** (fixed-instance forgery-probability inequality, not an asymptotic
`Negligible` security theorem; see `#18314` for multi-message/adaptive/asymptotic extensions;
IRTF RFC 9180, Sections 4, 4.1, 5.1.3, and 6.1; Alwen et al., EUROCRYPT 2021, Section 6.3,
locator not verified): for any `AuthKEM` `K`, key schedule `ks`, nonce-based AEAD
`aead`, and single-shot non-adaptive outsider forging adversary `A`, the probability of producing
any nontrivial valid Auth-mode ciphertext (whether `enc_f = enc*` or `enc_f ≠ enc*`) is bounded by
the Auth-KEM Outsider-Auth advantage, two KDF-PRF advantages, one-time AEAD `INT-CTXT`, and
fresh-key AEAD `INT-CTXT`. -/
theorem hpkeAuth_senderAuth_adv_le
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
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
          (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) true) +
        Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true) +
        Experiment.succProbability
          (aeadIntCtxtExperiment aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
        Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
          (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) +
        Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
          (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) := by
  let eKem b := authKemOutsiderAuthExperiment K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) b
  let eSame b := kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) b
  let eFresh b := kdfPrfExperiment ks sampleSS sampleKN
    (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) b
  have hAdv (e₀ e₁ : Experiment) :
      Experiment.succProbability e₀ ≤
        Experiment.advantage e₀ e₁ + Experiment.succProbability e₁ :=
    (add_comm (Experiment.succProbability e₁) _) ▸
      Game.succProbability_le_add_of_advantage_le le_rfl
  rw [Experiment.succProbability, ← eval_authKemOutsiderAuthExp_false K sampleSS ks aead hSSLen A]
  have h1 := hAdv (eKem false) (eKem true)
  have h2 := senderAuth_kdfSplit K sampleSS sampleKN ks aead A hSSSupp hKnCap hKnSupp
  have h3 := (hAdv (eSame false) (eSame true)).trans
    (add_le_add le_rfl (senderAuth_sameEnc_aeadBound K sampleSS sampleKN ks aead A hKnCap hKnSupp))
  have h4 := (hAdv (eFresh false) (eFresh true)).trans
    (add_le_add le_rfl (senderAuth_freshEnc_aeadBound K sampleSS sampleKN ks aead A hKnCap hKnSupp))
  exact (h1.trans (add_le_add le_rfl (h2.trans (add_le_add h3 h4)))).trans_eq (by ring)

/-! #### Strict-PPT / oracle-PPT certificates for all six Auth-mode sender-auth reductions -/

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
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encBits) (encSilentOption encBits))
    (hSampleSS : IsPPTOn encUnit encBits (fun _ => sampleSS))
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
      (fun _ => hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) := by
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
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hSampleSS : IsPPTOn encUnit encBits (fun _ => sampleSS))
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
      (fun _ => hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A) := by
  unfold hpkeAuthSenderAeadRedFreshEnc
  realize_ppt

end Cslib.Crypto.Protocols.HPKE
