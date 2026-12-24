/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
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
  `Cslib.Crypto.Protocols.HPKE.AEADCCAAdv`, `Cslib.Crypto.Protocols.HPKE.HPKEPhase2Spec`,
  `Cslib.Crypto.Protocols.HPKE.hpkePhase2KdfHandler`,
  `Cslib.Crypto.Protocols.HPKE.hpkePhase2AeadHandler`: word-level Base-mode HPKE and AEAD CCA2
  records and shared Phase-2 KDF/AEAD query handlers.
* `Cslib.Crypto.Protocols.HPKE.hpkeBaseIndCca2Experiment`,
  `Cslib.Crypto.Protocols.HPKE.kemIndCcaExperiment`,
  `Cslib.Crypto.Protocols.HPKE.kdfPrfExperiment`,
  `Cslib.Crypto.Protocols.HPKE.aeadIndCcaExperiment`:
  Base-mode HPKE, KEM-CCA, KDF-PRF, and AEAD-CCA benchmark security experiments.
* `Cslib.Crypto.Protocols.HPKE.hpkeBaseKemRed`, `Cslib.Crypto.Protocols.HPKE.hpkeBaseKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeBaseAeadRed`: explicit Base-mode reductions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.hpkePhase2KdfHandler_eval_real`,
  `Cslib.Crypto.Protocols.HPKE.hpkePhase2_aeadKdf_bisim`: shared Phase-2 KDF evaluation and
  AEAD-vs-KDF cache-bisimulation theorems reused by Base-mode and Auth-mode `IND-CCA2` reductions.
* `Cslib.Crypto.Protocols.HPKE.hpkeBase_indCca2_adv_le_of_closeTo`: approximate-KEM (`CloseTo`)
  transfer variant of Base-mode HPKE `IND-CCA2`, routing `hpkeBaseKdfRed` and `hpkeBaseAeadRed`
  through a fair-coin-realizable sampler `EApprox` with additive statistical slack
  `2 * (δKey + δEnc)`.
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

/-- Query-routing specification shared by Base-mode and Auth-mode HPKE Phase-2 KDF and AEAD
reduction handlers. -/
structure HPKEPhase2Spec where
  /-- Rejects the exact challenge query tuple. -/
  forbidP : Unit × List Bool → Bool
  /-- Identifies Phase-2 queries matching the challenge encapsulation (and sender key in Auth). -/
  matchP : Unit × List Bool → Bool
  /-- Extracts `info` from a query request. -/
  infoOf : Unit × List Bool → List Bool
  /-- Extracts `aad` from a query request. -/
  aadOf : Unit × List Bool → List Bool
  /-- Extracts `ct` from a query request. -/
  ctOf : Unit × List Bool → List Bool
  /-- Fallback reply for non-matching queries (real `OpenBase`/`OpenAuth`). -/
  fallbackOf : Unit × List Bool → List Bool

/-- Generic stateless Phase-2 KDF-PRF query handler parameterized by `HPKEPhase2Spec`. -/
@[expose] def hpkePhase2KdfHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (spec : HPKEPhase2Spec) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if spec.forbidP req then pure []
  else if spec.matchP req then do
    let raw ← List.take knCap <$> ProbOracleComp.query ((), spec.infoOf req)
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    pure (encSilentOption encBits (aead.decrypt kn.1 (spec.ctOf req) (spec.aadOf req) kn.2))
  else pure (spec.fallbackOf req)

/-- Generic stateful Phase-2 AEAD-CCA query handler parameterized by `HPKEPhase2Spec`. -/
@[expose] noncomputable def hpkePhase2AeadHandler
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (infoStar : List Bool) (spec : HPKEPhase2Spec)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) :=
  if spec.forbidP req then pure ([], cache)
  else if spec.matchP req then
    if spec.infoOf req == infoStar then do
      let reply ← List.take ((spec.ctOf req).length + pad + 1) <$>
        ProbOracleComp.query ((), encProd encBits encBits (spec.aadOf req, spec.ctOf req))
      pure (reply, cache)
    else do
      let res ← ProbOracleComp.sample
        (cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleKN)
          (spec.infoOf req) cache)
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode res.1
      pure (encSilentOption encBits (aead.decrypt kn.1 (spec.ctOf req) (spec.aadOf req) kn.2),
        res.2)
  else pure (spec.fallbackOf req, cache)

/-- Base-mode Phase-2 query-routing specification. -/
private abbrev basePhase2Spec
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk encStar infoStar aadStar ctStar : List Bool) : HPKEPhase2Spec where
  forbidP req := decHPKEBaseQuery.decode req.2 == ⟨encStar, infoStar, aadStar, ctStar⟩
  matchP req := (decHPKEBaseQuery.decode req.2).enc == encStar
  infoOf req := (decHPKEBaseQuery.decode req.2).info
  aadOf req := (decHPKEBaseQuery.decode req.2).aad
  ctOf req := (decHPKEBaseQuery.decode req.2).ct
  fallbackOf req := hpkeBasePhase1Oracle E ks aead sk req

/-- Stateless KDF-PRF handler simulating Phase-2 `OpenBase`: rejects the challenge tuple, calls the
external KDF-PRF oracle (capped at `knCap` bits) when `q.enc == encStar`, and runs local
`E.decaps` otherwise. -/
private def kdfRedPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (sk encStar infoStar aadStar ctStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  hpkePhase2KdfHandler aead knCap (basePhase2Spec E ks aead sk encStar infoStar aadStar ctStar) req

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
  hpkePhase2AeadHandler sampleKN aead pad st.infoStar
    (basePhase2Spec E ks aead st.sk st.encStar st.infoStar st.aadStar ctStar) req cache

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

/-- Evaluating `hpkePhase2KdfHandler` against a deterministic `ks ss` oracle returns `aead.decrypt`
under `ks ss (spec.infoOf req)` on matching non-forbidden queries and `spec.fallbackOf req`
otherwise. -/
theorem hpkePhase2KdfHandler_eval_real
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {knCap : ℕ} {ss : List Bool}
    (hKnCap : ∀ info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (spec : HPKEPhase2Spec) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun r =>
        PMF.pure (encProd encBits encBits (ks ss r.2)))
      (hpkePhase2KdfHandler aead knCap spec req) =
    PMF.pure (if spec.forbidP req then []
      else if spec.matchP req then
        let kn := ks ss (spec.infoOf req)
        encSilentOption encBits (aead.decrypt kn.1 (spec.ctOf req) (spec.aadOf req) kn.2)
      else spec.fallbackOf req) := by
  dsimp only [hpkePhase2KdfHandler]
  split_ifs <;> simp only [runWith_norm, pmf_norm, List.take_of_length_le (hKnCap _),
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc]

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
  · simp only [↓reduceIte, List.take_of_length_le (hKnCap ss _),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, runWith_norm, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun encOut => congrArg (PMF.map _)
      (congrArg (fun h => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h) _)
        (funext fun req => ?_)))
    exact hpkePhase2KdfHandler_eval_real ks aead (hKnCap ss) (basePhase2Spec E ks aead keys.2
      encOut.1 choice.info choice.aad _) req

/-- Shared Phase-2 AEAD-vs-KDF cache-bisimulation theorem for single-shot HPKE `IND-CCA2`
reductions (reused by both Base-mode and Auth-mode `IND-CCA2` proofs): equates running an
adversary against `hpkePhase2AeadHandler` (under the external AEAD decryption oracle) with running
it against `hpkePhase2KdfHandler` under `cachedDistOracle` seeded with `(infoStar, knStar)`. -/
theorem hpkePhase2_aeadKdf_bisim
    {sampleKN : ProbComp (List Bool × List Bool)}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {knCap pad : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (infoStar aadStar ctStar : List Bool) {knStar : List Bool × List Bool}
    (hknStar : knStar ∈ (ProbComp.eval sampleKN).support) (spec : HPKEPhase2Spec)
    (hforbid : ∀ req, spec.matchP req = true → spec.infoOf req = infoStar →
      spec.aadOf req = aadStar → spec.ctOf req = ctStar → spec.forbidP req = true)
    (comp : FunctionOracleComp Unit Bool) :
    (ProbOracleComp.runWith
      (fun req cache => (ProbOracleComp.runWith
        (fun r (s : Unit) => PMF.pure
          ((let p := (Decoder.pair Decoder.bits Decoder.bits).decode r.2
            if p == (aadStar, ctStar) then []
            else encSilentOption encBits (aead.decrypt knStar.1 p.2 p.1 knStar.2)), s))
        (hpkePhase2AeadHandler sampleKN aead pad infoStar spec req cache) ()).map Prod.fst)
      comp []).map Prod.fst =
    (ProbOracleComp.runWith
      (fun req c => ProbOracleComp.runWith
        (fun r s => cachedDistOracle (fun _ => true)
          (ProbComp.eval (encProd encBits encBits <$> sampleKN)) r.2 s)
        (hpkePhase2KdfHandler aead knCap spec req) c)
      comp [(infoStar, encProd encBits encBits knStar)]).map Prod.fst := by
  have htakeStar := List.take_of_length_le (hKnSupp knStar hknStar)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _
    (fun c => c ++ [(infoStar, encProd encBits encBits knStar)])
    (fun c => ∀ e ∈ c, e.1 ≠ infoStar ∧ e.2.length ≤ knCap) ?_ ?_ comp [] (by simp)
  · intro req cache hinv a cache' hmem
    dsimp only [hpkePhase2AeadHandler] at hmem
    split_ifs at hmem with h1 h2 h3
    on_goal 3 =>
      simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte,
        Cslib.memoize, ProbComp.eval_map, pmf_norm] at hmem
      cases hlook : cache.lookup (spec.infoOf req) <;> simp only [hlook, pmf_norm] at hmem
      on_goal 1 =>
        supp_cases hmem with ⟨kn', hkn', _, rfl⟩
        exact List.forall_mem_cons.mpr ⟨⟨fun h => h3 (beq_iff_eq.mpr h), hKnSupp kn' hkn'⟩, hinv⟩
    all_goals
      try simp only [runWith_norm, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
  · intro req cache hinv
    dsimp only [hpkePhase2AeadHandler, hpkePhase2KdfHandler]
    split_ifs with h1 h2 h3
    on_goal 2 =>
      have hne : ((spec.aadOf req, spec.ctOf req) == (aadStar, ctStar)) = false :=
        beq_eq_false_iff_ne.mpr fun hp =>
          h1 (hforbid req h2 (eq_of_beq h3) (Prod.mk.inj hp).1 (Prod.mk.inj hp).2)
      simp only [runWith_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hne,
        Bool.false_eq_true, ↓reduceIte, cachedDistOracle, Cslib.memoize, eq_of_beq h3,
        take_encSilentOption_of_le encBits (hPtLen knStar.1 _ _ knStar.2), List.lookup_append,
        List.lookup_eq_none_of_forall_ne fun e he => (hinv e he).1, List.lookup, beq_self_eq_true,
        Option.none_or, pmf_norm, htakeStar]
    on_goal 2 =>
      simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte,
        Cslib.memoize, List.lookup_append, List.lookup, Bool.eq_false_iff.mpr h3, Option.or_none,
        ProbComp.eval_map, pmf_norm]
      cases hcl : cache.lookup (spec.infoOf req) with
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
    simp only [List.take_of_length_le (hKnSupp knStar hknStar),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    set ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀) choice.aad knStar.2
    have hbisim := (hpkePhase2_aeadKdf_bisim hKnSupp hPtLen choice.info choice.aad ctStar hknStar
      (basePhase2Spec E ks aead keys.2 encOut.1 choice.info choice.aad ctStar)
      (fun req hm hi ha hc => by
        dsimp only [basePhase2Spec] at hm hi ha hc ⊢
        rcases hq : decHPKEBaseQuery.decode req.2 with ⟨_, _, _, _⟩
        simp_all)
      (A.guess choice.state encOut.1 ctStar)).symm
    simpa only [aeadRedPhase2Handler, kdfRedPhase2Handler, ProbOracleComp.runWith_pure_state,
      cachedDistOracle, Cslib.memoize, ProbComp.eval_map, ↓reduceIte, Prod.mk.eta, StateT.run,
      PMF.map, Function.comp_def, pmf_norm] using congrArg (PMF.map fun g => g ^^ b) hbisim

private theorem advantage_baseHybrid1_of_closeTo
    (E EApprox : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv)
    {δKey δEnc : ℝ≥0}
    (hDecapsEq : EApprox.decaps = E.decaps)
    (hKeyGenClose : CloseTo (ProbComp.eval EApprox.keyGen) (ProbComp.eval E.keyGen) δKey)
    (hEncapsClose : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      CloseTo (ProbComp.eval (EApprox.encaps keys.1)) (ProbComp.eval (E.encaps keys.1)) δEnc)
    (b : Bool) :
    Experiment.advantage (baseHybrid1 E sampleSS ks aead valid A b)
      (baseHybrid1 EApprox sampleSS ks aead valid A b) ≤ δKey + δEnc := by
  have hP1 : hpkeBasePhase1Oracle EApprox ks aead = hpkeBasePhase1Oracle E ks aead := by
    funext sk req
    simp only [hpkeBasePhase1Oracle, hpkeBaseOpenFn, hDecapsEq]
  have hP2 : baseHybrid1Phase2 EApprox ks aead valid A b =
      baseHybrid1Phase2 E ks aead valid A b := by
    funext sk encStar ssRand choice
    simp only [baseHybrid1Phase2, baseHybrid1Phase1Oracle, hP1]
  have hclose : CloseTo (ProbComp.eval (baseHybrid1 EApprox sampleSS ks aead valid A b))
      (ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A b))
      ((δKey + δEnc : ℝ≥0) : ENNReal) := by
    rw [ENNReal.coe_add]
    simp only [baseHybrid1, hP1, hP2, ProbComp.eval_bind]
    exact hKeyGenClose.bind fun keys hkeys =>
      CloseTo.bind_right (ProbComp.eval sampleSS) fun _ _ =>
        (hEncapsClose keys hkeys).bind_left _
  exact Game.closeTo_iff_advantage_le.mp hclose.symm

private theorem advantage_symm_hop {g₀ g₁ h₀ h₁ : Game} {ε : ℝ≥0}
    (hF : Game.advantage g₀ h₀ ≤ ε) (hT : Game.advantage g₁ h₁ ≤ ε) :
    Game.advantage g₀ g₁ ≤ 2 * ε + Game.advantage h₀ h₁ := by
  have h : Game.advantage g₀ g₁ ≤ ε + Game.advantage h₀ h₁ + ε := by
    game_trans [h₀, h₁] using [hF, le_rfl, hT]
  simpa [two_mul, add_assoc, add_comm, add_left_comm] using h

/-- **Approximate-KEM (`CloseTo`) transfer variant of single-shot Base-mode HPKE `IND-CCA2`**
(fixed-instance advantage inequality; see `#18314` for multi-message/asymptotic extensions):
for a correct target KEM `E` (whose exact `keyGen`/`encaps`, e.g., uniform over `(ZMod q)ˣ`
when `q - 1` is not a power of two, need not be fair-coin realizable) and a fair-coin-realizable
approximation `EApprox` sharing `EApprox.decaps = E.decaps` within `CloseTo` distances `δKey`
and `δEnc`, routes `hpkeBaseKdfRed` and `hpkeBaseAeadRed` through `EApprox` at an additive
statistical cost of `2 * (δKey + δEnc)`. -/
theorem hpkeBase_indCca2_adv_le_of_closeTo
    (E EApprox : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv)
    {q₁ ssLen knCap pad : ℕ} {γ δKey δEnc : ℝ≥0}
    (hDecapsEq : EApprox.decaps = E.decaps)
    (hKeyGenClose : CloseTo (ProbComp.eval EApprox.keyGen) (ProbComp.eval E.keyGen) δKey)
    (hEncapsClose : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      CloseTo (ProbComp.eval (EApprox.encaps keys.1)) (ProbComp.eval (E.encaps keys.1)) δEnc)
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
        2 * (δKey + δEnc) +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed EApprox ks aead valid knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed EApprox ks aead valid knCap A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeBaseAeadRed EApprox ks sampleKN aead pad A) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (hpkeBaseAeadRed EApprox ks sampleKN aead pad A) true) := by
  let gReal b := ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead valid A b)
  let gH1All b := ProbComp.eval (baseHybrid1All E sampleSS ks aead valid A b)
  let gH1 b := ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A b)
  let gH1A b := ProbComp.eval (baseHybrid1 EApprox sampleSS ks aead valid A b)
  let gAead b := ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
    (hpkeBaseAeadRed EApprox ks sampleKN aead pad A) b)
  have hHop15 : Game.advantage (gH1All false) (gH1All true) ≤
      2 * (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) := by
    simpa only [mul_assoc] using advantage_symm_hop
      (advantage_baseHybrid1All_baseHybrid1_le E sampleSS ks aead valid A hQ₁ hEncGuess false)
      (advantage_baseHybrid1All_baseHybrid1_le E sampleSS ks aead valid A hQ₁ hEncGuess true)
  have hHopApprox := advantage_symm_hop
    (advantage_baseHybrid1_of_closeTo E EApprox sampleSS ks aead valid A hDecapsEq hKeyGenClose
      hEncapsClose false)
    (advantage_baseHybrid1_of_closeTo E EApprox sampleSS ks aead valid A hDecapsEq hKeyGenClose
      hEncapsClose true)
  simp only [Experiment.advantage,
    eval_kemIndCcaExp E hCorr sampleSS ks aead valid hSSLen A false,
    eval_kemIndCcaExp E hCorr sampleSS ks aead valid hSSLen A true,
    eval_kdfPrfExp_false EApprox sampleSS sampleKN ks aead valid hKnCap A,
    eval_kdfPrfExp_true EApprox sampleSS sampleKN ks aead valid hKnSupp hPtLen A,
    Bool.false_eq_true, ↓reduceIte]
  have hStep := hHop15.trans (add_le_add le_rfl (hHopApprox.trans
    (add_le_add le_rfl (Game.advantage_le_two_mul_uniform_bool_xor gH1A gAead))))
  exact ((Game.advantage_le_two_mul_uniform_bool_xor gReal gH1All).trans
    (add_le_add le_rfl hStep)).trans_eq (by ring)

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
  simpa only [add_zero, mul_zero] using
    hpkeBase_indCca2_adv_le_of_closeTo E E hCorr sampleSS sampleKN ks aead valid A
      (δKey := 0) (δEnc := 0) rfl (CloseTo.refl _) (fun _ _ => CloseTo.refl _)
      hQ₁ hEncGuess hSSLen hKnCap hKnSupp hPtLen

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
    dsimp only [StateT.run, aeadRedPhase2Handler, hpkePhase2AeadHandler, basePhase2Spec,
      hpkeBasePhase1Oracle]
    split_ifs with h1 h2 h3
    · simp [runWith_norm]
    · have hne : (((decHPKEBaseQuery.decode req.2).aad, (decHPKEBaseQuery.decode req.2).ct) ==
          (choice.aad, ctStar)) = false :=
        beq_eq_false_iff_ne.mpr fun hp => h1 (by
          rcases hq : decHPKEBaseQuery.decode req.2 with ⟨qe, qi, qa, qc⟩
          simp only [hq, beq_iff_eq, Prod.mk.injEq] at h2 h3 hp ⊢
          simp [h2, h3, hp.1, hp.2])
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

/-- Fixed-instance oracle-PPT realizability helper on `encUnit` for `hpkeBaseKdfRed` (falls short
of a uniform security-parameter PPT certificate because `encUnit` collapses the polynomial step
bound to a constant on one frozen instance; tracked in `#18314`). Note: for odd-prime groups when
`q - 1` is not a power of two (so `E.keyGen` has non-dyadic atom probabilities `1 / (q - 1)` on
`(ZMod q)ˣ`), `hKeyGen` is unsatisfiable on exact `E`; apply `hpkeBase_indCca2_adv_le_of_closeTo`
with a fair-coin-realizable `EApprox`. -/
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
    unfold kdfRedPhase2Handler hpkePhase2KdfHandler basePhase2Spec hpkeBasePhase1Oracle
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

/-- Fixed-instance PPT realizability helper on `encUnit` for `hpkeBaseAeadRed.choose` (falls short
of a uniform security-parameter PPT certificate because `encUnit` collapses the polynomial step
bound to a constant on one frozen instance; tracked in `#18314`). Note: for odd-prime groups when
`q - 1` is not a power of two (so `E.keyGen` has non-dyadic atom probabilities `1 / (q - 1)` on
`(ZMod q)ˣ`), `hKeyGen` is unsatisfiable on exact `E`, and the conclusion is provably `False`
whenever the `sk` marginal (`keys.2`, stored in the choice state) of `E.keyGen` is non-dyadic
(e.g. `DHKEMParams.toWordKEM` and `toyMod6ExactKEM`); apply `hpkeBase_indCca2_adv_le_of_closeTo`
with a fair-coin-realizable `EApprox`. -/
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

/-- Cache-growth step bound for lazy `sampleKN` lookups inside HPKE AEAD-CCA Phase-2 handlers. -/
theorem cachedSamplerOracle_sampleKN_step {Query : Type} {spec : Query → Type}
    {sampleKN : ProbComp (List Bool × List Bool)} {knCap : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    {info reqBits : List Bool} (hinfoLe : info.length ≤ reqBits.length)
    {cache : List (List Bool × List Bool)} {res : List Bool × List (List Bool × List Bool)}
    (hmem : res ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.sample (Query := Query) (spec := spec)
        (cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleKN) info cache))) :
    res.2 = cache ∨
      ∃ k v, res.2 = (k, v) :: cache ∧ k.length ≤ reqBits.length ∧ v.length ≤ knCap := by
  change res ∈ OracleComp.support (ProbOracleComp.sample _) at hmem
  rw [ProbOracleComp.support_sample] at hmem
  rcases cachedSamplerOracle_cache_of_mem_support hmem with heq | ⟨_, hfresh, heq⟩
  · exact Or.inl heq
  · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      hfresh, ProbComp.eval_map, pmf_norm] at hmem
    supp_cases hmem with ⟨kn', hkn', rfl⟩
    exact Or.inr ⟨info, encProd encBits encBits kn', rfl, hinfoLe, hKnSupp kn' hkn'⟩

/-- Shared strict oracle-PPT runner for stateful HPKE AEAD-CCA Phase-2 reductions (reused by both
Base-mode and Auth-mode `hpke*AeadRed.guess` certificates). -/
theorem isOraclePPTOn_hpkeAeadPhase2_run {State : Type} {encState : State ↪ List Bool}
    {decState : Decoder encState}
    {guard : State → Bool}
    {handler : State → List Bool → Unit × List Bool → List (List Bool × List Bool) →
      FunctionOracleComp Unit (List Bool × List (List Bool × List Bool))}
    {guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool}
    {prepare : State × List Bool → List Bool × List Bool × List Bool}
    {knCap : ℕ}
    (hGuard : ComputableInPolyTime guard encState encBool)
    (hPrep : ComputableInPolyTime prepare (encProd encState encBits) encTripleBits)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => guess p.1 p.2.1 p.2.2))
    (hHandler : IsOraclePPTOn
      (encHandlerCall (encProd encState encBits) encUnit (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ => handler caller.1 caller.2 req cache))
    (hStep : ∀ (caller : State × List Bool) (req : Unit × List Bool)
      (cache : List (List Bool × List Bool)) result,
      result ∈ OracleComp.support (handler caller.1 caller.2 req cache) →
      result.2 = cache ∨
        ∃ k v, result.2 = (k, v) :: cache ∧ k.length ≤ req.2.length ∧ v.length ≤ knCap) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p =>
        let st := decState.decode p.1
        if guard st then
          Prod.fst <$> (ProbOracleComp.simulateState (handler st p.2)
            (guess (prepare (st, p.2)).1 (prepare (st, p.2)).2.1 (prepare (st, p.2)).2.2)).run []
        else pure false) := by
  have hRun : IsOraclePPTOn (encProd encState encBits)
      (encProd encBool (encList (encProd encBits encBits)))
      (fun p => (ProbOracleComp.simulateState (handler p.1 p.2)
        (guess (prepare p).1 (prepare p).2.1 (prepare p).2.2)).run []) := by
    refine hGuess.run_interpret_preprocess_open_of_cons_le (operationEncoding := encUnit)
      (entryEncoding := encProd encBits encBits) (prepare := prepare)
      (entryBound := fun _ w => 2 * w.length + 1 + knCap)
      hPrep hHandler (.const []) (by growth_poly) ?_
    intro caller req cache result hres
    rcases hStep caller req cache result hres with heq | ⟨k, v, heq, hk, hv⟩
    · exact Or.inl heq
    · exact Or.inr ⟨(k, v), heq, by enc_len [hk, hv]⟩
  have hFst : IsOraclePPTOn (encProd encState encBits) encBool
      (fun p => Prod.fst <$> (ProbOracleComp.simulateState (handler p.1 p.2)
        (guess (prepare p).1 (prepare p).2.1 (prepare p).2.2)).run []) :=
    hRun.map (.fst encBool _)
  have hIf : IsOraclePPTOn (encProd encState encBits) encBool
      (fun p => if guard p.1 then
          Prod.fst <$> (ProbOracleComp.simulateState (handler p.1 p.2)
            (guess (prepare p).1 (prepare p).2.1 (prepare p).2.2)).run []
        else pure false) := by
    realize_ppt
  have hDecState := decState.computableInPolyTime
  exact hIf.preprocess (input := encProd encBits encBits)
    (prepare := fun p : List Bool × List Bool => (decState.decode p.1, p.2)) (by realize_ppt)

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
  refine (isOraclePPTOn_hpkeAeadPhase2_run (decState := decAeadRedState)
    (guard := fun _ => true) (handler := aeadRedPhase2Handler E ks sampleKN aead pad)
    (guess := A.guess) (prepare := fun p => (p.1.advState, p.1.encStar, p.2)) (knCap := knCap)
    (by realize_ppt) (by realize_ppt) hGuess
    (by
      have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
      have hSampleEnc : IsPPTOn encUnit encBits (fun _ => encProd encBits encBits <$> sampleKN) :=
        hSampleKN.map (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
      dsimp only [encHandlerCall]
      unfold aeadRedPhase2Handler hpkePhase2AeadHandler basePhase2Spec hpkeBasePhase1Oracle
      realize_ppt)
    (fun caller req cache result hres => by
      dsimp only [aeadRedPhase2Handler, hpkePhase2AeadHandler, basePhase2Spec] at hres
      split_ifs at hres with h1 h2 h3
      on_goal 3 =>
        supp_cases hres with ⟨res, hmemC, rfl⟩
        exact cachedSamplerOracle_sampleKN_step hKnSupp (res := res)
          (info := (decHPKEBaseQuery.decode req.2).info)
          ((Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _))
          hmemC
      all_goals supp_cases hres; exact Or.inl rfl)).of_eq fun _ => by
    simp only [hpkeBaseAeadRed, ProbOracleComp.simulateState, ↓reduceIte, bind_pure_comp]

/-! ### 4. Non-dyadic keygen obstruction and `CloseTo` approximate-KEM witnesses -/

/-- No fair-coin strict-PPT machine on `encUnit` can emit `[true]` with probability `1 / 6`. -/
private theorem not_isPPTOn_of_apply_true_eq_inv_six (p : ProbComp (List Bool))
    (hprob : (ProbComp.eval p) [true] = (6 : ENNReal)⁻¹) :
    ¬ IsPPTOn encUnit encBits (fun _ => p) := by
  intro hppt
  obtain ⟨k, State, _, machine, c, d, hrun⟩ := hppt.exists_halting_polyClock
  let τ : ℕ := c * ((encUnit ()).length + 1) ^ d
  have heq : (ProbComp.eval p) [true] =
      ProbComp.eval (machine.runClosed τ (encUnit ())) [true] := by
    have h1 := congrArg (fun μ : PMF (List Bool) => μ [true]) (hrun ()).1
    simpa only [show (encBits : List Bool → List Bool) = id from rfl, PMF.map_id] using h1
  rw [hprob, Turing.MultiTapePTM.eval_runClosed_apply_eq_acceptCount] at heq
  have hmul : (2 : ENNReal) ^ τ = 6 * (machine.acceptCount (encUnit ()) τ : ENNReal) := by
    have h1 := congrArg (fun z : ENNReal => (6 : ENNReal) * ((2 : ENNReal) ^ τ * z)) heq
    rw [← mul_assoc, mul_comm (6 : ENNReal) ((2 : ENNReal) ^ τ), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one,
      ENNReal.mul_div_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at h1
    exact h1
  have hnat : 2 ^ τ = 6 * machine.acceptCount (encUnit ()) τ := by exact_mod_cast hmul
  have hdvd : 3 ∣ 2 ^ τ := ⟨2 * machine.acceptCount (encUnit ()) τ, by omega⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases j with
  | zero => simp at hj
  | succ j' =>
    have h2 : 2 ∣ 3 := by rw [hj, pow_succ']; exact dvd_mul_right 2 (2 ^ j')
    omega

/-- Toy KEM over `ZMod 6` (modeling the 6 units `(ZMod 7)ˣ` of `q = 7` DHKEM) with exact uniform
`keyGen` and `encaps` (`1 / 6` atom probabilities). -/
private noncomputable def toyMod6ExactKEM :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := (fun x : ZMod 6 => (encNat x.val, encNat x.val)) <$> ProbComp.uniform (ZMod 6)
  encaps _ := (fun x : ZMod 6 => (encNat x.val, encNat x.val)) <$> ProbComp.uniform (ZMod 6)
  decaps _ c := if c.length ≤ 4 then some c else none

/-- Fair-coin approximate counterpart of `toyMod6ExactKEM` using `ProbComp.sampleModNat 6 6`
(`CloseTo` distance `6 / 64 = 3 / 32`, exact same `decaps`). -/
private noncomputable def toyMod6ApproxKEM :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := (fun r : ℕ => (encNat (r % 6), encNat (r % 6))) <$> ProbComp.sampleModNat 6 6
  encaps _ := (fun r : ℕ => (encNat (r % 6), encNat (r % 6))) <$> ProbComp.sampleModNat 6 6
  decaps _ c := if c.length ≤ 4 then some c else none

private theorem toyMod6_closeTo :
    CloseTo (ProbComp.eval toyMod6ApproxKEM.keyGen) (ProbComp.eval toyMod6ExactKEM.keyGen)
      (((3 : ℝ≥0) / 32 : ℝ≥0) : ENNReal) := by
  have hbound : ((6 : ENNReal) / 2 ^ 6) ≤ (((3 : ℝ≥0) / 32 : ℝ≥0) : ENNReal) := by
    have h6 : ((6 : ENNReal) / 2 ^ 6) = (((6 : ℝ≥0) / 2 ^ 6 : ℝ≥0) : ENNReal) := by
      rw [ENNReal.coe_div (by norm_num)]; norm_num
    rw [h6]
    exact ENNReal.coe_le_coe.mpr (by norm_num)
  have h1 := ((closeTo_uniform_sampleModNat 6 6).symm.map
    (fun x : ZMod 6 => (encNat x.val, encNat x.val))).mono hbound
  simpa only [toyMod6ApproxKEM, toyMod6ExactKEM, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.map_comp, Function.comp_def, ZMod.val_natCast] using h1

private theorem toyMod6Approx_isPPT :
    IsPPTOn encUnit (encProd encBits encBits) (fun _ => toyMod6ApproxKEM.keyGen) := by
  have hsm : IsPPTOn encUnit encNat (fun _ : Unit => ProbComp.sampleModNat 6 6) :=
    isPPTOn_sampleModNat (input := encUnit)
      (ComputableInPolyTime.const 6) (ComputableInPolyTime.const 6)
  have hmod : ComputableInPolyTime (fun r : ℕ => r % 6) encNat encNat :=
    ComputableInPolyTime.binary_mod' ComputableInPolyTime.id' (ComputableInPolyTime.const 6)
  have he : ComputableInPolyTime (fun r : ℕ => encNat (r % 6)) encNat encBits :=
    ComputableInPolyTime.encoding_comp hmod
  exact hsm.map (he.prod he)

private theorem toyMod6Exact_encGuess :
    ∀ keys ∈ (ProbComp.eval toyMod6ExactKEM.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> toyMod6ExactKEM.encaps keys.1] ≤
        (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
  intro _ _ c
  have hle : ((PMF.uniformOfFintype (ZMod 6)).bind fun x : ZMod 6 =>
      PMF.pure (decide (encNat x.val = c))) true ≤ (Fintype.card (ZMod 6) : ENNReal)⁻¹ :=
    Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun _ hx _ hy =>
      (ZMod.val_injective 6) (encNat.injective ((of_decide_eq_true hx).trans
        (of_decide_eq_true hy).symm))
  ennreal_to_real at hle
  simpa only [toyMod6ExactKEM, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map, pmf_norm,
    Function.comp_def, ZMod.card, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_ofNat] using hle

/-- Negative witness (non-dyadic keygen obstruction): for `toyMod6ExactKEM` (`1 / 6` atom
probabilities, matching `|(ZMod 7)ˣ| = 6`), neither `keyGen` nor `(hpkeBaseAeadRed ...).choose`
(for ANY `ks`, `sampleKN`, `aead`, `pad`, and adversary `A`) is fair-coin `IsPPTOn`. -/
private example (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEBaseCCAAdv) :
    ¬ IsPPTOn encUnit (encProd encBits encBits) (fun _ => toyMod6ExactKEM.keyGen) ∧
      ¬ IsPPTOn encUnit encAEADChoice
        (fun _ => (hpkeBaseAeadRed toyMod6ExactKEM ks sampleKN aead pad A).choose) := by
  have h16 : ((PMF.uniformOfFintype (ZMod 6)).map
      fun x : ZMod 6 => if encNat x.val == encNat (0 : ZMod 6).val then [true] else []) [true] =
      (6 : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (0 : ZMod 6)]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro x _ hx
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ (0 : ZMod 6)) h
  refine ⟨fun hkg => ?_, fun hch => ?_⟩
  · have hm : IsPPTOn encUnit encBits
        (fun _ => (fun p : List Bool × List Bool =>
          if p.2 == encNat (0 : ZMod 6).val then [true] else []) <$> toyMod6ExactKEM.keyGen) :=
      hkg.map (by realize_ppt)
    exact not_isPPTOn_of_apply_true_eq_inv_six _ (by
      simpa only [toyMod6ExactKEM, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
        Function.comp_def] using h16) hm
  · have hm : IsPPTOn encUnit encBits
        (fun _ => (fun out : AEADChoice =>
          if (decAeadRedState.decode out.state).sk == encNat (0 : ZMod 6).val then [true] else [])
          <$> (hpkeBaseAeadRed toyMod6ExactKEM ks sampleKN aead pad A).choose) :=
      hch.map (by realize_ppt)
    have hprob : ProbComp.eval ((fun out : AEADChoice =>
        if (decAeadRedState.decode out.state).sk == encNat (0 : ZMod 6).val then [true] else [])
        <$> (hpkeBaseAeadRed toyMod6ExactKEM ks sampleKN aead pad A).choose) [true] =
        (6 : ENNReal)⁻¹ := by
      simp only [hpkeBaseAeadRed, toyMod6ExactKEM, decAeadRedState.decode_enc,
        ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm, PMF.bind_const]
      simpa only [PMF.map, Function.comp_def] using h16
    exact not_isPPTOn_of_apply_true_eq_inv_six _ hprob hm

/-- Positive witness (`δ > 0` fair-coin modular sampler on `ZMod 6`): `toyMod6ApproxKEM` is
`3 / 32`-close to `toyMod6ExactKEM` on both `keyGen` and `encaps`, satisfies `IsPPTOn`, certifies
`hpkeBaseKdfRed` and `hpkeBaseAeadRed.choose`, and instantiates `hpkeBase_indCca2_adv_le_of_closeTo`
with non-trivial total additive slack `2 * (1/6) + 2 * (3/32 + 3/32) = 17/24 < 1`. -/
private example :
    let ks : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([], [])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨fun _ pt _ _ => pt, fun _ ct _ _ => some ct⟩
    let sSS : ProbComp (List Bool) := pure []
    let sKN : ProbComp (List Bool × List Bool) := pure ([], [])
    let A : HPKEBaseCCAAdv := ⟨fun _ => pure ⟨[false], [true], [], [], []⟩, fun _ _ _ => pure false⟩
    (2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) + 2 * (((3 : ℝ≥0) / 32) + ((3 : ℝ≥0) / 32)) < 1) ∧
      IsOraclePPTOn encUnit encBool
        (fun _ => hpkeBaseKdfRed toyMod6ApproxKEM ks aead (fun _ _ => true) 1 A) ∧
      IsPPTOn encUnit encAEADChoice
        (fun _ => (hpkeBaseAeadRed toyMod6ApproxKEM ks sKN aead 0 A).choose) ∧
      Experiment.advantage
          (hpkeBaseIndCca2Experiment toyMod6ExactKEM ks aead (fun _ _ => true) A false)
          (hpkeBaseIndCca2Experiment toyMod6ExactKEM ks aead (fun _ _ => true) A true) ≤
        2 * Experiment.advantage
            (kemIndCcaExperiment toyMod6ExactKEM sSS
              (hpkeBaseKemRed ks aead (fun _ _ => true) 4 A) false)
            (kemIndCcaExperiment toyMod6ExactKEM sSS
              (hpkeBaseKemRed ks aead (fun _ _ => true) 4 A) true) +
          2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) + 2 * (((3 : ℝ≥0) / 32) + ((3 : ℝ≥0) / 32)) +
          2 * Experiment.advantage
            (kdfPrfExperiment ks sSS sKN
              (hpkeBaseKdfRed toyMod6ApproxKEM ks aead (fun _ _ => true) 1 A) false)
            (kdfPrfExperiment ks sSS sKN
              (hpkeBaseKdfRed toyMod6ApproxKEM ks aead (fun _ _ => true) 1 A) true) +
          Experiment.advantage
            (aeadIndCcaExperiment aead sKN (fun _ _ => true)
              (hpkeBaseAeadRed toyMod6ApproxKEM ks sKN aead 0 A) false)
            (aeadIndCcaExperiment aead sKN (fun _ _ => true)
              (hpkeBaseAeadRed toyMod6ApproxKEM ks sKN aead 0 A) true) := by
  intro ks aead sSS sKN A
  have hEncPPT : IsPPTOn encBits (encProd encBits encBits) toyMod6ApproxKEM.encaps :=
    toyMod6Approx_isPPT.preprocess (prepare := fun _ => ()) (ComputableInPolyTime.const ())
  have hDecPPT : ComputableInPolyTime
      (fun p : List Bool × List Bool => toyMod6ApproxKEM.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
    unfold toyMod6ApproxKEM
    realize_ppt
  refine ⟨by norm_num,
    isOraclePPTOn_hpkeBaseKdfRed _ _ _ _ 1 _ toyMod6Approx_isPPT hEncPPT hDecPPT
      (by dsimp only [ks]; realize_ppt) (by dsimp only [aead]; realize_ppt)
      (by dsimp only [aead]; realize_ppt) (by realize_ppt) (by dsimp only [A]; realize_ppt)
      (by dsimp only [A]; realize_ppt),
    isPPTOn_hpkeBaseAeadRed_choose _ _ _ _ 0 _ toyMod6Approx_isPPT hEncPPT hDecPPT
      (by dsimp only [ks]; realize_ppt) (by dsimp only [aead]; realize_ppt)
      (by dsimp only [A]; realize_ppt), ?_⟩
  simpa only [Nat.cast_one] using hpkeBase_indCca2_adv_le_of_closeTo
    toyMod6ExactKEM toyMod6ApproxKEM (fun _ _ _ hout => by
      supp_cases hout [toyMod6ExactKEM] with ⟨x, rfl⟩
      have hlen : (encNat x.val).length ≤ 4 := by fin_cases x <;> decide
      simp only [toyMod6ExactKEM, hlen, ↓reduceIte])
    sSS sKN ks aead (fun _ _ => true) A (q₁ := 1) (ssLen := 4) (knCap := 1) (pad := 0)
    (γ := (6 : ℝ≥0)⁻¹) (δKey := (3 : ℝ≥0) / 32) (δEnc := (3 : ℝ≥0) / 32)
    rfl toyMod6_closeTo (fun _ _ => toyMod6_closeTo) (fun _ => .pure _ 1) toyMod6Exact_encGuess
    (fun _ c ss h => by dsimp only [toyMod6ExactKEM] at h; split_ifs at h; cases h; assumption)
    (fun _ _ => by decide) (fun kn hkn => by supp_cases hkn [sKN]; decide)
    (fun _ _ _ _ _ h => by cases h; omega)

end Cslib.Crypto.Protocols.HPKE
