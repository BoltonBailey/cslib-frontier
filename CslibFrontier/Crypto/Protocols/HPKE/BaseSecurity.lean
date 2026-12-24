/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.SortedAssoc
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
# Intermediate Concrete Single-Shot Base-Mode HPKE `IND-CCA2` Reduction and PPT Certificates

This module provides an **intermediate concrete single-shot reduction layer** for Base-mode Hybrid
Public Key Encryption (IRTF RFC 9180, Sections 4, 5.1.1, and 6.1; Alwen, Blanchet, Hauck, Kiltz,
Lipp, and Riepel, EUROCRYPT 2021, Sections 5–6, locator not verified): a fixed-instance `NNReal`
game-hop advantage
inequality (`hpkeBase_indCca2_adv_le`) paired with direct strict-PPT / strict oracle-PPT efficiency
certificates for its three explicit reductions (`hpkeBaseKemRed`, `hpkeBaseKdfRed`,
`hpkeBaseAeadRed`). Auth-mode concrete single-shot reductions and direct RFC 9180
`DHKEM`/`HPKESuiteParams` instantiations build on this module in
`CslibFrontier.Crypto.Protocols.HPKE.AuthSecurity` and
`CslibFrontier.Crypto.Protocols.HPKE.Security`.

## Scope and open follow-ups

The theorems in this file are fixed-instance concrete reduction bounds (`Adv(A) ≤ ...`), not
asymptotic `Negligible` security theorems instantiated from named hardness assumptions in
`manual/programs-crypto-and-probability/assumptions.md`, and do not cover multi-message contexts,
adaptive multi-user keys, or PSK modes. Multi-message/adaptive extensions, PSK/AuthPSK modes,
asymptotic `Negligible` theorems, byte-level bridging to `Spec.lean`, and independent
primary-source verification against RFC 9180 / Alwen et al. (EUROCRYPT 2021) with
`CslibFrontierResults/` registration are tracked in `#18314`.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.HPKEBaseChoice`, `Cslib.Crypto.Protocols.HPKE.HPKEBaseQuery`,
  `Cslib.Crypto.Protocols.HPKE.HPKEBaseCCAAdv`, `Cslib.Crypto.Protocols.HPKE.AEADChoice`,
  `Cslib.Crypto.Protocols.HPKE.AEADCCAAdv`: word-level Base-mode HPKE and AEAD CCA2 records.
* `Cslib.Crypto.Protocols.HPKE.hpkeBaseIndCca2Experiment`,
  `Cslib.Crypto.Protocols.HPKE.kemIndCcaExperiment`,
  `Cslib.Crypto.Protocols.HPKE.kdfPrfExperiment`,
  `Cslib.Crypto.Protocols.HPKE.aeadIndCcaExperiment`:
  Base-mode HPKE, KEM-CCA, KDF-PRF, and AEAD-CCA benchmark security experiments.
* `Cslib.Crypto.Protocols.HPKE.hpkeBaseKemRed`, `Cslib.Crypto.Protocols.HPKE.hpkeBaseKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeBaseAeadRed`: explicit Base-mode reductions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.hpkeBase_indCca2_adv_le`: intermediate concrete single-shot
  Base-mode HPKE `IND-CCA2` game-hop reduction bound.
* `Cslib.Crypto.Protocols.HPKE.eval_aeadIndCcaExperiment_hpkeBaseAeadRed`: exact evaluation
  equation for `aeadIndCcaExperiment` on `hpkeBaseAeadRed`.
* `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeBaseKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeBaseKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeBaseAeadRed_choose`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeBaseAeadRed_guess`: strict-PPT / oracle-PPT
  certificates for all three Base-mode reductions.

## References

* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IRTF RFC 9180,
  February 2022, Section 4 (KEM `Encap`/`Decap`), Section 5.1.1 (`SetupBaseS`/`SetupBaseR`), and
  Section 6.1 (single-shot `Seal<MODE>`/`Open<MODE>` templates for `Base` mode).
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, and D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, Sections 5–6 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 9.5 and 12.7.
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-level encodings, records, and Base-mode HPKE `IND-CCA2` games -/

/-- Phase-1 choice output of a Base-mode HPKE `IND-CCA2` adversary. -/
structure HPKEBaseChoice where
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

/-- Framed bit-string encoding of `HPKEBaseChoice`. -/
enc_structure encHPKEBaseChoice : HPKEBaseChoice where
  msg₀ : encBits, msg₁ : encBits, info : encBits, aad : encBits, state : encBits

/-- Decryption oracle query `(enc, info, aad, ct)` in Base-mode HPKE `IND-CCA2`. -/
structure HPKEBaseQuery where
  /-- Encapsulated KEM ciphertext `enc`. -/
  enc : List Bool
  /-- Application context string `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `HPKEBaseQuery`. -/
dec_structure encHPKEBaseQuery decHPKEBaseQuery : HPKEBaseQuery where
  enc : Decoder.bits, info : Decoder.bits, aad : Decoder.bits, ct : Decoder.bits

/-- Framed encoding of a 3-tuple of bit strings `(a, b, c)` (framing `a` and `b`). -/
abbrev encTripleBits : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Framed encoding of the 4-argument AEAD call `(((key, msgOrCt), aad), nonce)` (framing the
first three bit strings left-associated). -/
abbrev encAEADInputBits : ((List Bool × List Bool) × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd (encProd encBits encBits) encBits) encBits

/-- Framed encoding of `KEM.Challenge (List Bool) (List Bool) (List Bool)` (`pk`, `ct`, `key`). -/
enc_structure encKEMChallengeBits : KEM.Challenge (List Bool) (List Bool) (List Bool) where
  pk : encBits, ct : encBits, key : encBits

/-- Two-stage adaptive chosen-ciphertext adversary for Base-mode single-shot HPKE. -/
structure HPKEBaseCCAAdv where
  /-- Phase 1: given recipient public key `pk`, query `OpenBase` and emit `HPKEBaseChoice`. -/
  choose : List Bool → FunctionOracleComp Unit HPKEBaseChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query `OpenBase` (excluding the challenge) and guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Phase-1 choice output of a one-time nonce-based AEAD `IND-CCA2` adversary. -/
structure AEADChoice where
  /-- First challenge plaintext (`bit = false`). -/
  msg₀ : List Bool
  /-- Second challenge plaintext (`bit = true`). -/
  msg₁ : List Bool
  /-- Challenge associated data `aad`. -/
  aad : List Bool
  /-- Saved adversary state passed to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AEADChoice`. -/
enc_structure encAEADChoice : AEADChoice where
  msg₀ : encBits, msg₁ : encBits, aad : encBits, state : encBits

/-- Two-stage one-time adaptive chosen-ciphertext adversary for nonce-based AEAD. -/
structure AEADCCAAdv where
  /-- Phase 1: choose challenge messages, associated data, and saved state. -/
  choose : ProbComp AEADChoice
  /-- Phase 2: given `(state, ct*)`, query AEAD decryption (excluding `(aad*, ct*)`) and guess. -/
  guess : List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Word-level Base-mode `OpenBase` evaluation on an unpacked query. -/
@[expose] def hpkeBaseOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk : List Bool) (q : HPKEBaseQuery) : Option (List Bool) :=
  (E.decaps sk q.enc).bind fun ss =>
    let kn := ks ss q.info
    aead.decrypt kn.1 q.ct q.aad kn.2

/-- Stateless Phase-1 decryption oracle for Base-mode HPKE `IND-CCA2`. -/
@[expose] def hpkeBasePhase1Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk : List Bool) (req : Unit × List Bool) : List Bool :=
  encSilentOption encBits (hpkeBaseOpenFn E ks aead sk (decHPKEBaseQuery.decode req.2))

/-- Stateless Phase-2 decryption oracle for Base-mode HPKE `IND-CCA2`, rejecting the exact
challenge tuple `(enc*, info*, aad*, ct*)`. -/
@[expose] def hpkeBasePhase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk encStar infoStar aadStar ctStar : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decHPKEBaseQuery.decode req.2
  if q == ⟨encStar, infoStar, aadStar, ctStar⟩ then []
  else encSilentOption encBits (hpkeBaseOpenFn E ks aead sk q)

/-- **Base-mode single-shot HPKE `IND-CCA2` experiment** (Alwen et al., EUROCRYPT 2021, §§5–6,
locator not verified): samples `(pk, sk) ← E.keyGen`, runs Phase 1 against `hpkeBasePhase1Oracle`,
checks `valid`, seals `if bit then msg₁ else msg₀` using `E.encaps pk`, `ks`, and `aead.encrypt`,
and runs Phase 2 against `hpkeBasePhase2Oracle`. -/
@[expose] noncomputable def hpkeBaseIndCca2Experiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E ks aead keys.2 req)
  if valid choice.msg₀ choice.msg₁ then
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 choice.info
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (hpkeBasePhase2Oracle E ks aead keys.2 encOut.1 choice.info choice.aad ctStar req)
  else
    return false

/-- **KEM `IND-CCA` benchmark security game** (not a reduction): extends
`Cslib.Crypto.KEM.cpaExperiment` with a decapsulation oracle rejecting the challenge ciphertext
`enc*`. -/
@[expose] noncomputable def kemIndCcaExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (D : KEM.Challenge (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit Bool)
    (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let ssChal ← if bit then sampleSS else pure encOut.2
  (D ⟨keys.1, encOut.1, ssChal⟩).run fun req =>
    if req.2 == encOut.1 then pure []
    else pure (encSilentOption encBits (E.decaps keys.2 req.2))

/-- **KDF `PRF` benchmark security game** (not a reduction): in world `false` answers query `info`
with `encProd encBits encBits (ks ss info)` for `ss ← sampleSS`; in world `true` answers via a lazy
random table `cachedSamplerOracle` over `encProd encBits encBits <$> sampleKN`. -/
@[expose] noncomputable def kdfPrfExperiment
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (D : FunctionOracleComp Unit Bool) (bit : Bool) : Experiment :=
  if bit then
    Prod.fst <$>
      (D.runState fun req =>
        cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleKN) req.2).run []
  else do
    let ss ← sampleSS
    D.run fun req => pure (encProd encBits encBits (ks ss req.2))

/-- **One-time nonce-based AEAD `IND-CCA2` benchmark security game** (not a reduction): draws
`(k*, n*) ← sampleKN`, runs `A.choose`, encrypts `if bit then msg₁ else msg₀`, and runs `A.guess`
against a Phase-2 decryption oracle rejecting `(aad*, ct*)`. -/
@[expose] noncomputable def aeadIndCcaExperiment
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool))
    (valid : List Bool → List Bool → Bool) (A : AEADCCAAdv) (bit : Bool) : Experiment := do
  let kn ← sampleKN
  let choice ← A.choose
  if valid choice.msg₀ choice.msg₁ then
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state ctStar).run fun req =>
      pure (let p := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
        if p == (choice.aad, ctStar) then []
        else encSilentOption encBits (aead.decrypt kn.1 p.2 p.1 kn.2))
  else
    return false

/-! ### 2. Explicit Base-mode reductions and game-hop proof -/

/-- Stateless KEM-CCA oracle handler simulating `OpenBase` using `ch.key` on `q.enc == ch.ct` and
calling the external KEM decapsulation oracle (capped at `ssLen + 1` bits) otherwise. -/
private def kemRedHandler
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (encStar ssChal : List Bool) (forbid : Option HPKEBaseQuery)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEBaseQuery.decode req.2
  if some q == forbid then pure []
  else if q.enc == encStar then
    let kn := ks ssChal q.info
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else do
    let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), q.enc)
    match (Decoder.option Decoder.bits).decode raw with
    | none => pure []
    | some ss =>
      let kn := ks ss q.info
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))

/-- **Explicit Base-mode KEM `IND-CCA` reduction** (hidden-bit XOR distinguisher): given KEM
challenge `ch = (pk, enc*, ss_chal)` and a KEM decapsulation oracle, draws a fair challenge bit
`b`, simulates both phases of `A` (substituting `ch.key` whenever `q.enc = ch.ct`), and outputs
`guess ^^ b`. -/
noncomputable def hpkeBaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEBaseCCAAdv)
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let choice ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (kemRedHandler ks aead ssLen ch.ct ch.key none))
    (A.choose ch.pk)
  let guess ←
    if valid choice.msg₀ choice.msg₁ then
      let kn := ks ch.key choice.info
      let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (kemRedHandler ks aead ssLen ch.ct ch.key
            (some ⟨ch.ct, choice.info, choice.aad, ctStar⟩)))
        (A.guess choice.state ch.ct ctStar)
    else
      pure false
  return guess ^^ b

/-- Stateless KDF-PRF handler simulating Phase-2 `OpenBase`: rejects the challenge tuple, calls the
external KDF-PRF oracle (capped at `knCap` bits) when `q.enc == encStar`, and runs local
`E.decaps` otherwise. -/
private def kdfRedPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (sk encStar infoStar aadStar ctStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEBaseQuery.decode req.2
  if q == ⟨encStar, infoStar, aadStar, ctStar⟩ then pure []
  else if q.enc == encStar then do
    let raw ← List.take knCap <$> ProbOracleComp.query ((), q.info)
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else
    pure (encSilentOption encBits (hpkeBaseOpenFn E ks aead sk q))

/-- **Explicit Base-mode KDF `PRF` reduction** (hidden-bit XOR distinguisher): generates
`(pk, sk)` locally, answers Phase 1 locally via `hpkeBasePhase1Oracle`, samples `enc*`, queries
the KDF-PRF oracle at `info*` and on every Phase-2 query with `q.enc = enc*`, and outputs
`guess ^^ b`. -/
noncomputable def hpkeBaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (knCap : ℕ) (A : HPKEBaseCCAAdv) :
    FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E ks aead keys.2 req))
  let guess ←
    if valid choice.msg₀ choice.msg₁ then do
      let encOut ← ProbOracleComp.sample (E.encaps keys.1)
      let rawStar ← List.take knCap <$> ProbOracleComp.query ((), choice.info)
      let knStar := (Decoder.pair Decoder.bits Decoder.bits).decode rawStar
      let ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀)
        choice.aad knStar.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (kdfRedPhase2Handler E ks aead knCap keys.2 encOut.1 choice.info choice.aad ctStar))
        (A.guess choice.state encOut.1 ctStar)
    else
      pure false
  return guess ^^ b

/-- Saved state carried between `hpkeBaseAeadRed.choose` and `hpkeBaseAeadRed.guess`. -/
private structure AeadRedState where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  advState : List Bool
  deriving DecidableEq

private dec_structure encAeadRedState decAeadRedState : AeadRedState where
  sk : Decoder.bits, encStar : Decoder.bits, infoStar : Decoder.bits,
  aadStar : Decoder.bits, advState : Decoder.bits

/-- Stateful Phase-2 handler of `hpkeBaseAeadRed`: answers `enc' ≠ enc*` locally, forwards
`(enc*, info*)` queries to the external AEAD-CCA decryption oracle (capped at `ct.length + pad + 1`
bits), and lazily samples `(k', n') ← sampleKN` for `enc' = enc* ∧ info' ≠ info*`. -/
private noncomputable def aeadRedPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (st : AeadRedState) (ctStar : List Bool)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) :=
  let q := decHPKEBaseQuery.decode req.2
  if q == ⟨st.encStar, st.infoStar, st.aadStar, ctStar⟩ then
    pure ([], cache)
  else if q.enc == st.encStar then
    if q.info == st.infoStar then do
      let reply ← List.take (q.ct.length + pad + 1) <$>
        ProbOracleComp.query ((), encProd encBits encBits (q.aad, q.ct))
      pure (reply, cache)
    else do
      let res ← ProbOracleComp.sample
        (cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleKN) q.info cache)
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode res.1
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2), res.2)
  else
    pure (encSilentOption encBits (hpkeBaseOpenFn E ks aead st.sk q), cache)

/-- **Explicit Base-mode AEAD `IND-CCA2` reduction**: generates KEM keys, runs Phase 1 locally,
samples `enc*`, emits `(msg₀, msg₁, aad*)` to the AEAD-CCA challenger, and simulates Phase 2 using
the AEAD decryption oracle on `(enc*, info*)` and a local lazy sampler on `(enc*, info' ≠ info*)`.
-/
noncomputable def hpkeBaseAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEBaseCCAAdv) : AEADCCAAdv where
  choose := do
    let keys ← E.keyGen
    let choice ← (A.choose keys.1).run fun req =>
      pure (hpkeBasePhase1Oracle E ks aead keys.2 req)
    let encOut ← E.encaps keys.1
    return ⟨choice.msg₀, choice.msg₁, choice.aad,
      encAeadRedState ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state⟩⟩
  guess state ctStar := do
    let st := decAeadRedState.decode state
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (aeadRedPhase2Handler E ks sampleKN aead pad st ctStar))
      (A.guess st.advState st.encStar ctStar)).run []
    return res.1

/-! #### Hybrid games and exact distribution equivalences for Base-mode `IND-CCA2` -/

/-- Shared Phase-1 oracle for `baseHybrid1All` substituting `ssRand` on queries matching `enc*`. -/
private def baseHybrid1Phase1Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk encStar ssRand : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decHPKEBaseQuery.decode req.2
  if q.enc == encStar then
    let kn := ks ssRand q.info
    encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
  else
    hpkeBasePhase1Oracle E ks aead sk req

/-- Shared Phase-2 continuation for `baseHybrid1All` and `baseHybrid1` using `ssRand` on `enc*`. -/
private noncomputable def baseHybrid1Phase2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (b : Bool)
    (sk encStar ssRand : List Bool) (choice : HPKEBaseChoice) : Experiment :=
  if valid choice.msg₀ choice.msg₁ then
    let kn := ks ssRand choice.info
    let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encStar ctStar).run fun req =>
      pure (if decHPKEBaseQuery.decode req.2 == ⟨encStar, choice.info, choice.aad, ctStar⟩ then []
        else baseHybrid1Phase1Oracle E ks aead sk encStar ssRand req)
  else
    return false

/-- Hybrid 1 (all queries with `enc*` use `ssRand`, both Phase 1 and Phase 2). -/
private noncomputable def baseHybrid1All
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let ssRand ← sampleSS
  let encOut ← E.encaps keys.1
  let choice ← (A.choose keys.1).run fun req =>
    pure (baseHybrid1Phase1Oracle E ks aead keys.2 encOut.1 ssRand req)
  baseHybrid1Phase2 E ks aead valid A b keys.2 encOut.1 ssRand choice

/-- Hybrid 1 (Phase 1 uses real `OpenBase`; challenge and Phase 2 on `enc*` use `ssRand`). -/
private noncomputable def baseHybrid1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let ssRand ← sampleSS
  let encOut ← E.encaps keys.1
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E ks aead keys.2 req)
  baseHybrid1Phase2 E ks aead valid A b keys.2 encOut.1 ssRand choice

private theorem bind_ite_pull {α β : Type} (p : PMF α) (c : Bool) (f : α → PMF β) (d : PMF β) :
    (if c then p.bind f else d) = p.bind fun a => if c then f a else d := by
  cases c <;> simp [PMF.bind_const]

private theorem kemRedHandler_eval_eq
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (sk encStar ssChal : List Bool) (forbid : Option HPKEBaseQuery) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun r : Unit × List Bool =>
          if r.2 == encStar then PMF.pure []
          else PMF.pure (encSilentOption encBits (E.decaps sk r.2))))
      (kemRedHandler ks aead ssLen encStar ssChal forbid req) =
    PMF.pure
      (if some (decHPKEBaseQuery.decode req.2) == forbid then []
       else baseHybrid1Phase1Oracle E ks aead sk encStar ssChal req) := by
  dsimp only [kemRedHandler, baseHybrid1Phase1Oracle]
  set q := decHPKEBaseQuery.decode req.2
  split_ifs with hforb henc
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · simp only [runWith_norm, pmf_norm, henc, Bool.false_eq_true, ↓reduceIte,
      take_encSilentOption_of_le encBits (hSSLen sk q.enc),
      (Decoder.option Decoder.bits).decode_enc]
    cases hdec : E.decaps sk q.enc <;>
      simp [hpkeBasePhase1Oracle, hpkeBaseOpenFn, q, hdec, OracleComp.evalWith_pure]

private theorem eval_kemIndCcaExp
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {ssLen : ℕ}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (A : HPKEBaseCCAAdv) (bit : Bool) :
    ProbComp.eval (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then baseHybrid1All E sampleSS ks aead valid A b
          else hpkeBaseIndCca2Experiment E ks aead valid A b)).map fun g => g ^^ b := by
  cases bit <;>
    simp only [kemIndCcaExperiment, hpkeBaseKemRed, baseHybrid1All, hpkeBaseIndCca2Experiment,
      baseHybrid1Phase2, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  · pmf_swap with b
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    conv_rhs => simp only [bind_ite_pull, PMF.map_bind]
    rw [PMF.bind_comm (OracleComp.evalWith _ (A.choose keys.1))]
    refine PMF.bind_congr_on_support _ _ _ fun encOut henc => ?_
    have hEq (req : Unit × List Bool) :
        baseHybrid1Phase1Oracle E ks aead keys.2 encOut.1 encOut.2 req =
          hpkeBasePhase1Oracle E ks aead keys.2 req := by
      dsimp only [baseHybrid1Phase1Oracle]
      split_ifs with hq
      · simp [eq_of_beq hq, hpkeBasePhase1Oracle, hpkeBaseOpenFn, hCorr keys hkeys encOut henc]
      · rfl
    congr 1
    · congr 2
      funext req
      rw [kemRedHandler_eval_eq E ks aead hSSLen, ← hEq req]
      rfl
    · funext choice
      cases valid choice.msg₀ choice.msg₁
      · simp [PMF.map]
      · simp only [↓reduceIte, PMF.map]
        congr 1
        congr 2
        funext req
        rw [kemRedHandler_eval_eq E ks aead hSSLen]
        simp [hpkeBasePhase2Oracle, hpkeBasePhase1Oracle, hEq]
  · pmf_swap with b keys ssRand encOut
    congr 1
    · congr 2
      funext req
      rw [kemRedHandler_eval_eq E ks aead hSSLen]
      rfl
    · funext choice
      cases valid choice.msg₀ choice.msg₁
      · simp [PMF.map]
      · simp only [↓reduceIte, PMF.map]
        congr 1
        congr 2
        funext req
        rw [kemRedHandler_eval_eq E ks aead hSSLen]
        rfl

private theorem advantage_baseHybrid1All_baseHybrid1_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv)
    {q₁ : ℕ} {γ : ℝ≥0} (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (b : Bool) :
    Experiment.advantage (baseHybrid1All E sampleSS ks aead valid A b)
      (baseHybrid1 E sampleSS ks aead valid A b) ≤ (q₁ : ℝ≥0) * γ := by
  simp only [Experiment.advantage, baseHybrid1All, baseHybrid1, ProbComp.eval_bind]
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
    (fun encOut => baseHybrid1Phase1Oracle E ks aead keys.2 encOut.1 ssRand)
    (hpkeBasePhase1Oracle E ks aead keys.2)
    (fun encOut req => decide ((decHPKEBaseQuery.decode req.2).enc = encOut.1))
    (fun encOut choice =>
      ProbComp.eval (baseHybrid1Phase2 E ks aead valid A b keys.2 encOut.1 ssRand choice))
    (hQ₁ keys.1)
    (fun encOut req hfalse => by
      simp [baseHybrid1Phase1Oracle, beq_eq_false_iff_ne.mpr (by simpa using hfalse)])
    hbad true
  have hadv := Game.advantage_le_of_apply_le (by finiteness) hrun.1 hrun.2
  ennreal_to_real at hadv
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hadv)

private theorem eval_kdfPrfExp_false
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (A : HPKEBaseCCAAdv) :
    ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeBaseKdfRed E ks aead valid knCap A) false) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A b)).map fun g => g ^^ b := by
  simp only [kdfPrfExperiment, hpkeBaseKdfRed, baseHybrid1, baseHybrid1Phase2,
    baseHybrid1Phase1Oracle, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
    apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  pmf_swap with b keys ss choice
  cases valid choice.msg₀ choice.msg₁
  · simp [PMF.bind_const, PMF.map]
  · simp only [↓reduceIte, runWith_norm, pmf_norm]
    have htake (info : List Bool) := List.take_of_length_le (hKnCap ss info)
    simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    refine congrArg (PMF.bind _) (funext fun encOut => ?_)
    congr 1
    congr 2
    funext req
    dsimp only [kdfRedPhase2Handler]
    generalize aead.encrypt (ks ss choice.info).1 _ choice.aad (ks ss choice.info).2 = ctStar
    split_ifs <;> simp only [runWith_norm, pmf_norm, htake,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hpkeBasePhase1Oracle]

private theorem aeadRedPhase2_cache_inv
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKN : ProbComp (List Bool × List Bool)}
    {ks : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {knCap pad : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    {sk encStar infoStar aadStar advState ctStar : List Bool} {knStar : List Bool × List Bool}
    (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, e.1 ≠ infoStar ∧ e.2.length ≤ knCap)
    (a : List Bool) (cache' : List (List Bool × List Bool))
    (hmem : (a, cache') ∈ ((ProbOracleComp.runWith
      (fun r (s : Unit) => PMF.pure
        ((let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
          if p == (aadStar, ctStar) then []
          else encSilentOption encBits (aead.decrypt knStar.1 p.2 p.1 knStar.2)), s))
      (aeadRedPhase2Handler E ks sampleKN aead pad ⟨sk, encStar, infoStar, aadStar, advState⟩
        ctStar req cache) ()).map fun z => (z.1.1, z.1.2)).support) :
    ∀ e ∈ cache', e.1 ≠ infoStar ∧ e.2.length ≤ knCap := by
  dsimp only [aeadRedPhase2Handler] at hmem
  split_ifs at hmem with h1 h2 h3
  on_goal 3 =>
    simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte,
      Cslib.memoize, ProbComp.eval_map, pmf_norm] at hmem
    cases hlook : cache.lookup (decHPKEBaseQuery.decode req.2).info <;>
      simp only [hlook, pmf_norm] at hmem
    on_goal 1 =>
      supp_cases hmem with ⟨kn', hkn', _, rfl⟩
      exact List.forall_mem_cons.mpr ⟨⟨fun h => h3 (beq_iff_eq.mpr h), hKnSupp kn' hkn'⟩, hinv⟩
  all_goals
    try simp only [runWith_norm, pmf_norm] at hmem
    supp_cases hmem
    exact hinv

private theorem aeadRedPhase2_handler_bisim
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKN : ProbComp (List Bool × List Bool)}
    {ks : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {knCap pad : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    {sk encStar infoStar aadStar advState ctStar : List Bool} {knStar : List Bool × List Bool}
    (htakeStar : List.take knCap (encProd encBits encBits knStar) = encProd encBits encBits knStar)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, e.1 ≠ infoStar ∧ e.2.length ≤ knCap) :
    (((ProbOracleComp.runWith
        (fun r (s : Unit) => PMF.pure
          ((let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
            if p == (aadStar, ctStar) then []
            else encSilentOption encBits (aead.decrypt knStar.1 p.2 p.1 knStar.2)), s))
        (aeadRedPhase2Handler E ks sampleKN aead pad ⟨sk, encStar, infoStar, aadStar, advState⟩
          ctStar req cache) ()).map fun z => (z.1.1, z.1.2)).map
      fun res => (res.1, res.2 ++ [(infoStar, encProd encBits encBits knStar)])) =
    ProbOracleComp.runWith
      (fun r c => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$> sampleKN)) r.2 c)
      (kdfRedPhase2Handler E ks aead knCap sk encStar infoStar aadStar ctStar req)
      (cache ++ [(infoStar, encProd encBits encBits knStar)]) := by
  dsimp only [aeadRedPhase2Handler, kdfRedPhase2Handler]
  rcases hq : decHPKEBaseQuery.decode req.2 with ⟨qe, qi, qa, qc⟩
  dsimp only
  split_ifs with h1 h2 h3
  on_goal 2 =>
    have hne : ((qa, qc) == (aadStar, ctStar)) = false :=
      beq_eq_false_iff_ne.mpr fun hp => h1 (by cases hp; simp [eq_of_beq h2, eq_of_beq h3])
    simp only [runWith_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hne,
      Bool.false_eq_true, ↓reduceIte, cachedDistOracle, Cslib.memoize, eq_of_beq h3,
      take_encSilentOption_of_le encBits (hPtLen knStar.1 qc qa knStar.2), List.lookup_append,
      List.lookup_eq_none_of_forall_ne fun e he => (hinv e he).1, List.lookup,
      beq_self_eq_true, Option.none_or, pmf_norm, htakeStar]
  on_goal 2 =>
    simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      List.lookup_append, List.lookup, Bool.eq_false_iff.mpr h3, Option.or_none,
      ProbComp.eval_map, pmf_norm]
    cases hcl : cache.lookup qi with
    | some w => simp [List.take_of_length_le (hinv _ (List.mem_of_lookup_eq_some hcl)).2]
    | none =>
      simp only [pmf_norm, List.cons_append]
      exact PMF.bind_congr_on_support _ _ _ fun kn' hkn' => by
        rw [List.take_of_length_le (hKnSupp kn' hkn')]
  all_goals simp [runWith_norm]

private theorem eval_kdfPrfExp_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {knCap pad : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : HPKEBaseCCAAdv) :
    ProbComp.eval (kdfPrfExperiment ks sampleSS sampleKN
        (hpkeBaseKdfRed E ks aead valid knCap A) true) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
          (hpkeBaseAeadRed E ks sampleKN aead pad A) b)).map fun g => g ^^ b := by
  simp only [kdfPrfExperiment, hpkeBaseKdfRed, aeadIndCcaExperiment, hpkeBaseAeadRed, ↓reduceIte,
    ProbOracleComp.eval_runState, eval_cachedSamplerOracle, ProbComp.eval_uniform,
    decAeadRedState.decode_enc, runWith_norm, pmf_norm]
  pmf_swap with b keys choice
  cases valid choice.msg₀ choice.msg₁
  · simp [PMF.bind_const, runWith_norm]
  · simp only [↓reduceIte, runWith_norm, cachedDistOracle, Cslib.memoize, List.lookup_nil, pmf_norm]
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun encOut =>
      PMF.bind_congr_on_support _ _ _ fun knStar hknStar => ?_)
    have htakeStar := List.take_of_length_le (hKnSupp knStar hknStar)
    simp only [htakeStar, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    set ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀) choice.aad knStar.2
    have hbisim := (ProbOracleComp.runWith_map_fst_of_invariant _ _
      (fun c => c ++ [(choice.info, encProd encBits encBits knStar)])
      (fun c => ∀ e ∈ c, e.1 ≠ choice.info ∧ e.2.length ≤ knCap)
      (aeadRedPhase2_cache_inv (E := E) (ks := ks) (aead := aead) (pad := pad)
        (sk := keys.2) (encStar := encOut.1) (aadStar := choice.aad) (advState := choice.state)
        (ctStar := ctStar) (knStar := knStar) hKnSupp)
      (aeadRedPhase2_handler_bisim hKnSupp hPtLen htakeStar)
      (A.guess choice.state encOut.1 ctStar) [] (by simp)).symm
    simpa only [ProbOracleComp.runWith_pure_state, cachedDistOracle, Cslib.memoize,
      ProbComp.eval_map, ↓reduceIte, List.nil_append, Prod.mk.eta, StateT.run, PMF.map,
      Function.comp_def, pmf_norm] using congrArg (PMF.map fun g => g ^^ b) hbisim

/-- **Intermediate concrete single-shot Base-mode HPKE `IND-CCA2` reduction bound** (fixed-instance
advantage inequality, not an asymptotic `Negligible` security theorem; see `#18314` for
multi-message/asymptotic extensions; IRTF RFC 9180, Sections 4, 5.1.1, and 6.1, and
primary-source verification against Alwen et al., EUROCRYPT 2021, Sections 5–6,
locator not verified): for any correct KEM `E`,
KDF key schedule `ks`, nonce-based AEAD `aead`, and two-stage adaptive adversary `A` making at most
`q₁` Phase-1 queries, the Base-mode HPKE `IND-CCA2` distinguishing advantage is bounded by twice the
KEM-CCA advantage of `hpkeBaseKemRed`, plus the Phase-1 ciphertext-guessing loss `2 * q₁ * γ`, plus
twice the KDF-PRF advantage of `hpkeBaseKdfRed`, plus the one-time AEAD-CCA advantage of
`hpkeBaseAeadRed`. -/
theorem hpkeBase_indCca2_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (hpkeBaseIndCca2Experiment E ks aead valid A false)
        (hpkeBaseIndCca2Experiment E ks aead valid A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) false)
          (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeBaseAeadRed E ks sampleKN aead pad A) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeBaseAeadRed E ks sampleKN aead pad A) true) := by
  let gReal b := ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead valid A b)
  let gH1All b := ProbComp.eval (baseHybrid1All E sampleSS ks aead valid A b)
  let gH1 b := ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A b)
  let gAead b := ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
    (hpkeBaseAeadRed E ks sampleKN aead pad A) b)
  have hHop15 : Game.advantage (gH1All false) (gH1All true) ≤
      2 * (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) := by
    refine le_trans ?_ (le_of_eq (by ring :
      (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) + (q₁ : ℝ≥0) * γ = _))
    game_trans [gH1 false, gH1 true] using
      [advantage_baseHybrid1All_baseHybrid1_le E sampleSS ks aead valid A hQ₁ hEncGuess false,
        le_rfl,
        advantage_baseHybrid1All_baseHybrid1_le E sampleSS ks aead valid A hQ₁ hEncGuess true]
  simp only [Experiment.advantage,
    eval_kemIndCcaExp E hCorr sampleSS ks aead valid hSSLen A false,
    eval_kemIndCcaExp E hCorr sampleSS ks aead valid hSSLen A true,
    eval_kdfPrfExp_false E sampleSS sampleKN ks aead valid hKnCap A,
    eval_kdfPrfExp_true E sampleSS sampleKN ks aead valid hKnSupp hPtLen A,
    Bool.false_eq_true, ↓reduceIte]
  simpa only [add_assoc] using (Game.advantage_le_two_mul_uniform_bool_xor gReal gH1All).trans
    (add_le_add le_rfl (hHop15.trans
      (add_le_add le_rfl (Game.advantage_le_two_mul_uniform_bool_xor gH1 gAead))))

/-- Exact evaluation equation for `aeadIndCcaExperiment` on `hpkeBaseAeadRed`: unpacks the
internal state encoding and reduces Phase-2 execution against the AEAD decryption oracle to a
single `ProbOracleComp.runWith` over `A.guess` (rejecting the exact challenge tuple, decrypting
`(enc*, info*)` queries under `kn` capped at `q.ct.length + pad + 1` bits, lazily sampling fresh
keys from `sampleKN` for `(enc*, info' ≠ info*)`, and falling back to `hpkeBaseOpenFn` otherwise).
-/
theorem eval_aeadIndCcaExperiment_hpkeBaseAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (pad : ℕ) (A : HPKEBaseCCAAdv) (bit : Bool) :
    ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
      (hpkeBaseAeadRed E ks sampleKN aead pad A) bit) =
      (ProbComp.eval sampleKN).bind fun kn =>
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval ((A.choose keys.1).run fun req =>
        pure (hpkeBasePhase1Oracle E ks aead keys.2 req))).bind fun choice =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
        if valid choice.msg₀ choice.msg₁ then
          let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀)
            choice.aad kn.2
          (ProbOracleComp.runWith (fun req cache =>
            let q := decHPKEBaseQuery.decode req.2
            if q == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
              PMF.pure ([], cache)
            else if q.enc == encOut.1 then
              if q.info == choice.info then
                PMF.pure (List.take (q.ct.length + pad + 1)
                  (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)), cache)
              else
                (cachedDistOracle (fun _ => true)
                  (ProbComp.eval (encProd encBits encBits <$> sampleKN)) q.info cache).map
                  fun res =>
                    let kn' := (Decoder.pair Decoder.bits Decoder.bits).decode res.1
                    (encSilentOption encBits (aead.decrypt kn'.1 q.ct q.aad kn'.2), res.2)
            else
              PMF.pure (encSilentOption encBits (hpkeBaseOpenFn E ks aead keys.2 q), cache))
            (A.guess choice.state encOut.1 ctStar) []).map Prod.fst
        else
          PMF.pure false := by
  simp only [aeadIndCcaExperiment, hpkeBaseAeadRed, decAeadRedState.decode_enc, runWith_norm,
    pmf_norm]
  refine congrArg (PMF.bind _) (funext fun kn => congrArg (PMF.bind _) (funext fun keys =>
    congrArg (PMF.bind _) (funext fun choice => congrArg (PMF.bind _) (funext fun encOut => ?_))))
  cases valid choice.msg₀ choice.msg₁
  · rfl
  · simp only [↓reduceIte, runWith_norm, pmf_norm, PMF.map, Function.comp_def]
    set ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    congr 1
    congr 1
    funext req cache
    dsimp only [StateT.run, aeadRedPhase2Handler]
    rcases hq : decHPKEBaseQuery.decode req.2 with ⟨qe, qi, qa, qc⟩
    dsimp only
    split_ifs with h1 h2 h3
    · simp [runWith_norm]
    · have hne : ((qa, qc) == (choice.aad, ctStar)) = false :=
        beq_eq_false_iff_ne.mpr fun hp => h1 (by cases hp; simp [eq_of_beq h2, eq_of_beq h3])
      simp only [runWith_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hne,
        Bool.false_eq_true, ↓reduceIte, pmf_norm]
    · simp only [runWith_norm, eval_cachedSamplerOracle, ProbComp.eval_map, PMF.map,
        Function.comp_def, pmf_norm]
    · simp [runWith_norm]

/-! ### 3. Strict-PPT and strict oracle-PPT efficiency certificates for Base-mode reductions -/

private theorem hpkeBaseOpenFn_polyTime
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits)) :
    ComputableInPolyTime (fun p : List Bool × HPKEBaseQuery => hpkeBaseOpenFn E ks aead p.1 p.2)
      (encProd encBits encHPKEBaseQuery) (encSilentOption encBits) := by
  have heq : (fun p : List Bool × HPKEBaseQuery => hpkeBaseOpenFn E ks aead p.1 p.2) =
      (fun p => match E.decaps p.1 p.2.enc with
        | none => none
        | some ss =>
          let kn := ks ss p.2.info
          aead.decrypt kn.1 p.2.ct p.2.aad kn.2) := by
    funext ⟨sk, q⟩
    simp only [hpkeBaseOpenFn]
    cases E.decaps sk q.enc <;> rfl
  rw [heq]
  realize_ppt

private theorem hpkeBasePhase1Oracle_polyTime
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun p : List Bool × (Unit × List Bool) => hpkeBasePhase1Oracle E ks aead p.1 p.2)
      (encProd encBits (encProd encUnit encBits)) encBits := by
  have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
  unfold hpkeBasePhase1Oracle
  realize_ppt

private theorem isPPTOn_hpkeBasePhase1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEBaseCCAAdv)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose) :
    IsPPTOn (encProd encBits encBits) encHPKEBaseChoice
      (fun keys => (A.choose keys.1).run fun req =>
        pure (hpkeBasePhase1Oracle E ks aead keys.2 req)) := by
  have hO1 := hpkeBasePhase1Oracle_polyTime E ks aead hDecaps hKs hDec
  exact hChoose.isPPTOn_run (operationEncoding := encUnit) (prepare := Prod.fst) (by realize_ppt)
    (hO1.comp (g := fun p : (List Bool × List Bool) × (Unit × List Bool) => (p.1.2, p.2))
      (by realize_ppt)).isPPTOn

/-- **Strict oracle-PPT certificate for `hpkeBaseKemRed`**: when `ks`, `aead`, `valid`, and both
stages of `A` are polynomial-time / strict oracle-PPT, the KEM `IND-CCA` reduction
`hpkeBaseKemRed` is uniform strict oracle-PPT on `KEM.Challenge`. -/
theorem isOraclePPTOn_hpkeBaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEBaseCCAAdv)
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
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool (hpkeBaseKemRed ks aead valid ssLen A) := by
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall
        (encProd (encProd encBits encBits) (encSilentOption encHPKEBaseQuery)) encUnit)
      encBits
      (fun p : ((List Bool × List Bool) × Option HPKEBaseQuery) × (Unit × List Bool) =>
        kemRedHandler ks aead ssLen p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold kemRedHandler
    realize_ppt
  have hPhase1 : IsOraclePPTOn encKEMChallengeBits encHPKEBaseChoice
      (fun ch => OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (kemRedHandler ks aead ssLen ch.ct ch.key none))
        (A.choose ch.pk)) :=
    hChoose.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun ch : KEM.Challenge (List Bool) (List Bool) (List Bool) => ch.pk)
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : KEM.Challenge (List Bool) (List Bool) (List Bool) ×
          (Unit × List Bool) => (((p.1.ct, p.1.key), none), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  have hPhase2 : IsOraclePPTOn
      (encProd (encProd encKEMChallengeBits encBool) encHPKEBaseChoice) encBool
      (fun p =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (kemRedHandler ks aead ssLen p.1.1.ct p.1.1.key
              (some ⟨p.1.1.ct, p.2.info, p.2.aad,
                aead.encrypt (ks p.1.1.key p.2.info).1
                  (if p.1.2 then p.2.msg₁ else p.2.msg₀) p.2.aad
                  (ks p.1.1.key p.2.info).2⟩)))
          (A.guess p.2.state p.1.1.ct
            (aead.encrypt (ks p.1.1.key p.2.info).1
              (if p.1.2 then p.2.msg₁ else p.2.msg₀) p.2.aad
              (ks p.1.1.key p.2.info).2))) :=
    hGuess.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun p : (KEM.Challenge (List Bool) (List Bool) (List Bool) × Bool) ×
          HPKEBaseChoice =>
        (p.2.state, p.1.1.ct,
          aead.encrypt (ks p.1.1.key p.2.info).1
            (if p.1.2 then p.2.msg₁ else p.2.msg₀) p.2.aad
            (ks p.1.1.key p.2.info).2))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : ((KEM.Challenge (List Bool) (List Bool) (List Bool) × Bool) ×
            HPKEBaseChoice) × (Unit × List Bool) =>
          let kn := ks p.1.1.1.key p.1.2.info
          let ctStar := aead.encrypt kn.1
            (if p.1.1.2 then p.1.2.msg₁ else p.1.2.msg₀) p.1.2.aad kn.2
          (((p.1.1.1.ct, p.1.1.1.key), some ⟨p.1.1.1.ct, p.1.2.info, p.1.2.aad, ctStar⟩), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold hpkeBaseKemRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `hpkeBaseKdfRed`**: when the KEM algorithms, `ks`, `aead`,
`valid`, and both stages of `A` are strict-PPT / polynomial-time, the KDF `PRF` reduction
`hpkeBaseKdfRed` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_hpkeBaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (knCap : ℕ) (A : HPKEBaseCCAAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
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
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool (fun _ => hpkeBaseKdfRed E ks aead valid knCap A) := by
  have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
  have hPhase1 := isPPTOn_hpkeBasePhase1 E ks aead A hDecaps hKs hDec hChoose
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall
        (encProd (encProd (encProd (encProd encBits encBits) encBits) encBits) encBits) encUnit)
      encBits
      (fun p : ((((List Bool × List Bool) × List Bool) × List Bool) × List Bool) ×
          (Unit × List Bool) =>
        kdfRedPhase2Handler E ks aead knCap p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
          p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold kdfRedPhase2Handler
    realize_ppt
  have hPhase2 : IsOraclePPTOn
      (encProd (encProd (encProd encBits encHPKEBaseChoice) encBits) encBits) encBool
      (fun p : ((List Bool × HPKEBaseChoice) × List Bool) × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (kdfRedPhase2Handler E ks aead knCap p.1.1.1 p.1.2 p.1.1.2.info p.1.1.2.aad p.2))
          (A.guess p.1.1.2.state p.1.2 p.2)) :=
    hGuess.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun p : ((List Bool × HPKEBaseChoice) × List Bool) × List Bool =>
        (p.1.1.2.state, p.1.2, p.2))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (((List Bool × HPKEBaseChoice) × List Bool) × List Bool) ×
            (Unit × List Bool) =>
          (((((p.1.1.1.1, p.1.1.2), p.1.1.1.2.info), p.1.1.1.2.aad), p.1.2), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold hpkeBaseKdfRed
  realize_ppt

/-- **Strict-PPT certificate for `hpkeBaseAeadRed.choose`**: Phase 1 of the AEAD-CCA reduction is
uniform strict PPT when `E`, `ks`, `aead`, and `A.choose` are efficient. -/
theorem isPPTOn_hpkeBaseAeadRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEBaseCCAAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose) :
    IsPPTOn encUnit encAEADChoice (fun _ => (hpkeBaseAeadRed E ks sampleKN aead pad A).choose) := by
  have hPhase1 := isPPTOn_hpkeBasePhase1 E ks aead A hDecaps hKs hDec hChoose
  unfold hpkeBaseAeadRed
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `hpkeBaseAeadRed.guess`**: Phase 2 of the AEAD-CCA
reduction is uniform strict oracle-PPT when `E.decaps`, `ks`, `sampleKN`, `aead.decrypt`, and
`A.guess` are efficient and `sampleKN` is length-bounded by `knCap`. -/
theorem isOraclePPTOn_hpkeBaseAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {knCap : ℕ} (pad : ℕ) (A : HPKEBaseCCAAdv)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (hpkeBaseAeadRed E ks sampleKN aead pad A).guess p.1 p.2) := by
  have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
  have hSampleEnc : IsPPTOn encUnit encBits (fun _ => encProd encBits encBits <$> sampleKN) :=
    hSampleKN.map (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
  have hHandler : IsOraclePPTOn
      (encHandlerCall (encProd encAeadRedState encBits) encUnit
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        aeadRedPhase2Handler E ks sampleKN aead pad caller.1 caller.2 req cache) := by
    dsimp only [encHandlerCall]
    unfold aeadRedPhase2Handler
    realize_ppt
  have hRun : IsOraclePPTOn (encProd encAeadRedState encBits)
      (encProd encBool (encList (encProd encBits encBits)))
      (fun p =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (aeadRedPhase2Handler E ks sampleKN aead pad p.1 p.2))
          (A.guess p.1.advState p.1.encStar p.2)).run []) := by
    refine hGuess.run_interpret_preprocess_open_of_cons_le (operationEncoding := encUnit)
      (entryEncoding := encProd encBits encBits)
      (prepare := fun p : AeadRedState × List Bool => (p.1.advState, p.1.encStar, p.2))
      (entryBound := fun _ w => 2 * w.length + 1 + knCap)
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro caller req cache result hres
    dsimp only [aeadRedPhase2Handler] at hres
    split_ifs at hres with h1 h2 h3
    · supp_cases hres; exact Or.inl rfl
    · supp_cases hres; exact Or.inl rfl
    · supp_cases hres with ⟨res, hmemC, rfl⟩
      change res ∈ OracleComp.support (ProbOracleComp.sample _) at hmemC
      rw [ProbOracleComp.support_sample] at hmemC
      rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
      · exact Or.inl heq
      · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
          hfresh, ProbComp.eval_map, pmf_norm] at hmemC
        supp_cases hmemC with ⟨kn', hkn', rfl⟩
        set w := encProd encBits encBits kn'
        refine Or.inr ⟨((decHPKEBaseQuery.decode req.2).info, w), rfl, ?_⟩
        have hinfoLe : (decHPKEBaseQuery.decode req.2).info.length ≤ req.2.length :=
          (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
        have hwLe : w.length ≤ knCap := hKnSupp kn' hkn'
        enc_len [hinfoLe, hwLe]
    · supp_cases hres; exact Or.inl rfl
  unfold hpkeBaseAeadRed
  dsimp only
  exact ((hRun.map (.fst encBool _)).preprocess (input := encProd encBits encBits)
    (prepare := fun p : List Bool × List Bool => (decAeadRedState.decode p.1, p.2))
    (by realize_ppt)).of_eq fun _ => by simp only [bind_pure_comp]

end Cslib.Crypto.Protocols.HPKE
