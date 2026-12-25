/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Algebra.Module.TwoRepresentations
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational Abe–Okamoto partially blind Schnorr-OR signatures over prime-order groups

This module realizes the Abe–Okamoto partially blind Schnorr-OR signature scheme over a
`PrimeOrderGroupFamily` `F`:

1. **Wire structures and `enc_structure` encodings**: bit-level wire structures and canonical
   conversions to/from `Cslib.Crypto.Protocols.PartiallyBlindSig`.
2. **Polynomial-time word algorithms and algebraic bridges**: word-level signer, blinding,
   unblinding, and verification algorithms certified in `ComputableInPolyTime`, paired with exact
   equivalence lemmas to the typed algebraic operations and four-move completeness.
3. **Fair-coin `sampleExp` samplers and interactive ROM execution**: coin samplers, key
   generation, and interactive word-ROM session and verification procedures certified strict PPT /
   oracle-PPT with explicit statistical-distance bounds (`3 / 2 ^ n`, `4 / 2 ^ n`, `2 / 2 ^ n`).
4. **Static-info Word-ROM and Native-ROM scheme interface**: word-level Sigma protocol, OR
   witness extractor, injective ROM point embedding, and native static-info scheme bridging
   `wordEufCmaGame` to `FiatShamir.fiatShamir`.

**Scope.** Key generation and tag sampling use `F.sampleExp n d` within statistical distance
`2 ^ (-n)` per draw; `pbsStaticInfoNativeROMScheme` models static-tag unblinded signing on a
shared public tag `z`. Interactive two-session partial blindness and computational ROM EUF-CMA
security under `F.DiscreteLog` live in
`CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security`.

## Main definitions

* `PbsSignerCoinsWord`, `PbsBlindingCoinsWord`, `PbsCommitPairWord`, `PbsSignerRespWord`,
  `PbsSignatureWord`, `PbsSessionInput`, `PbsVerifyInput`, `decoderPbsSignatureWord`, and
  `decodeCanonicalPbsSignatureWord`: bit-level wire types, domain records, `enc_structure`
  encodings, and total/canonical signature decoders.
* `pbsSignerCommitWord`, `pbsBlindCommitWord`, `pbsBlindChallengeWord`, `pbsSignerRespondWord`,
  `pbsViewValidWord`, `pbsUnblindWord`, `pbsReconCommitWord`, `pbsSigCanonical`, `pbsVerifyWord`:
  deterministic word-level four-move signature operations and canonical scalar checks.
* `pbsSampleSignerCoins`, `pbsSampleBlindingCoins`, `pbsIdealBlindingCoins`,
  `pbsStaticInfoKeyGen`, `pbsSignSessionHonest`,
  `DecodablePrimeOrderGroupFamily.pbsROMVerify`: native `sampleExp` samplers and interactive ROM
  signing/verification protocols (with subgroup validation on `pk` and `z`).
* `pbsWordSigma`, `PbsOrWitnessRel`, `pbsWordSimulate`, `pbsWordExtract`, `pbsHashPointEmbedding`,
  `pbsIdealWitnessKeyGen`, `pbsWordROMScheme`, `pbsDecodedForger`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoEncodedROMScheme`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme`: static-info Word-ROM and
  Native-ROM interface.

## Main results

* `pbsViewValidWord_honest`, `pbsVerifyWord_unblind_honest`, `pbsSignSessionHonest_complete`:
  four-move deterministic and probability-1 interactive ROM completeness.
* `isPPTOn_pbsSampleSignerCoins`, `closeTo_pbsSampleSignerCoins`,
  `isPPTOn_pbsSampleBlindingCoins`, `closeTo_pbsSampleBlindingCoins`, `isPPTOn_pbsStaticInfoKeyGen`,
  `isOraclePPTOn_pbsSignSessionHonest`, `isOraclePPTOn_pbsROMVerify`: uniform strict PPT and
  oracle-PPT certificates with explicit `sampleExp` statistical-distance bounds.
* `pbsWordSigma_complete`, `pbsWordSigma_specialHVZK`, `pbsWordSigma_specialSoundness`,
  `pbsWordSigma_commit_map_fst_le`, `pbsWordROMScheme_correct`: Sigma-protocol properties and
  ideal Word-ROM scheme correctness.
* `exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme`: parameter-only query budget
  and statistical-distance bridge from `wordEufCmaGame` on `pbsStaticInfoNativeROMScheme` to
  `eufCmaGame` on `pbsWordROMScheme`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### Wire structures and encodings -/

/-- Word-level signer coins `(u, s, d)` for one Abe–Okamoto signing session. -/
@[ext] structure PbsSignerCoinsWord where
  /-- Binary word for nonce `u`. -/
  u : List Bool
  /-- Binary word for simulated witness response `s`. -/
  s : List Bool
  /-- Binary word for simulated OR challenge `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerCoinsWord` as `(u, s, d)`. -/
enc_structure encPbsSignerCoinsWord : PbsSignerCoinsWord where
  u : encBits, s : encBits, d : encBits

/-- Word-level user blinding coins `(t₁, t₂, t₃, t₄)` for one session. -/
@[ext] structure PbsBlindingCoinsWord where
  /-- Binary word for `t₁`. -/
  t₁ : List Bool
  /-- Binary word for `t₂`. -/
  t₂ : List Bool
  /-- Binary word for `t₃`. -/
  t₃ : List Bool
  /-- Binary word for `t₄`. -/
  t₄ : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsBlindingCoinsWord` as `(t₁, t₂, t₃, t₄)`. -/
enc_structure encPbsBlindingCoinsWord : PbsBlindingCoinsWord where
  t₁ : encBits, t₂ : encBits, t₃ : encBits, t₄ : encBits

/-- Word-level commitment pair `(a, b)` of encoded group elements. -/
@[ext] structure PbsCommitPairWord where
  /-- Encoded `pk`-branch commitment `a`. -/
  a : List Bool
  /-- Encoded `z`-branch commitment `b`. -/
  b : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsCommitPairWord` as `(a, b)`. -/
enc_structure encPbsCommitPairWord : PbsCommitPairWord where
  a : encBits, b : encBits

/-- Word-level signer third-move response `(r, c, s, d)`. -/
@[ext] structure PbsSignerRespWord where
  /-- Binary word for `r`. -/
  r : List Bool
  /-- Binary word for `c`. -/
  c : List Bool
  /-- Binary word for `s`. -/
  s : List Bool
  /-- Binary word for `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerRespWord` as `(r, c, s, d)`. -/
enc_structure encPbsSignerRespWord : PbsSignerRespWord where
  r : encBits, c : encBits, s : encBits, d : encBits

/-- Word-level unblinded Abe–Okamoto partially blind signature `(rho, omega, sigma, delta)`. -/
@[ext] structure PbsSignatureWord where
  /-- Binary word for `ρ`. -/
  rho : List Bool
  /-- Binary word for `ω`. -/
  omega : List Bool
  /-- Binary word for `σ`. -/
  sigma : List Bool
  /-- Binary word for `δ`. -/
  delta : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignatureWord` as `(rho, omega, sigma, delta)`. -/
dec_structure encPbsSignatureWord decoderPbsSignatureWord : PbsSignatureWord where
  rho : Decoder.bits, omega : Decoder.bits, sigma : Decoder.bits, delta : Decoder.bits

/-- Decode `raw` into a `PbsSignatureWord`, returning the non-canonical sentinel
`⟨[false], [], [], []⟩` whenever `encPbsSignatureWord` does not round-trip to `raw`. -/
@[expose] def decodeCanonicalPbsSignatureWord (raw : List Bool) : PbsSignatureWord :=
  let sig := decoderPbsSignatureWord.decode raw
  if encPbsSignatureWord sig == raw then sig else ⟨[false], [], [], []⟩

/-- `decodeCanonicalPbsSignatureWord` inverts `encPbsSignatureWord`. -/
theorem decodeCanonicalPbsSignatureWord_enc (sig : PbsSignatureWord) :
    decodeCanonicalPbsSignatureWord (encPbsSignatureWord sig) = sig := by
  simp only [decodeCanonicalPbsSignatureWord, Decoder.decode_enc, beq_self_eq_true, ↓reduceIte]

/-- Composition polynomial-time certificate for `decodeCanonicalPbsSignatureWord`. -/
@[fun_prop] theorem computableInPolyTime_decodeCanonicalPbsSignatureWord
    {α : Type} {encIn : α ↪ List Bool} {raw : α → List Bool}
    (hraw : ComputableInPolyTime raw encIn encBits) :
    ComputableInPolyTime (fun p => decodeCanonicalPbsSignatureWord (raw p))
      encIn encPbsSignatureWord := by
  have henc : ComputableInPolyTime (fun s : PbsSignatureWord => encPbsSignatureWord s)
      encPbsSignatureWord encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [decodeCanonicalPbsSignatureWord]

/-- Encoding of a pair `(pk, z)` or `(sk, z)` as framed bit strings. -/
abbrev encPbsKeyPairWord : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Encoding of a partially blind signature random-oracle point `(cm', z, msg)`. -/
abbrev encPbsHashInput : (PbsCommitPairWord × List Bool × List Bool) ↪ List Bool :=
  encProd encPbsCommitPairWord (encProd encBits encBits)

variable (F : PrimeOrderGroupFamily)

/-! ### Typed-to-word conversions -/

/-- Canonical word encoding of typed `SignerCoins (F.order d)`. -/
@[expose] def toPbsSignerCoinsWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    PbsSignerCoinsWord :=
  ⟨F.encScalar d sc.u, F.encScalar d sc.s, F.encScalar d sc.d⟩

/-- Total scalar decoding of `PbsSignerCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerCoins (d : F.Desc) (sc : PbsSignerCoinsWord) :
    SignerCoins (F.order d) :=
  ⟨ofBits sc.u, ofBits sc.s, ofBits sc.d⟩

@[simp] theorem decodePbsSignerCoins_toWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    F.decodePbsSignerCoins d (F.toPbsSignerCoinsWord d sc) = sc := by
  simp [decodePbsSignerCoins, toPbsSignerCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `BlindingCoins (F.order d)`. -/
def toPbsBlindingCoinsWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    PbsBlindingCoinsWord :=
  ⟨F.encScalar d bc.t₁, F.encScalar d bc.t₂, F.encScalar d bc.t₃, F.encScalar d bc.t₄⟩

/-- Total scalar decoding of `PbsBlindingCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsBlindingCoins (d : F.Desc) (bc : PbsBlindingCoinsWord) :
    BlindingCoins (F.order d) :=
  ⟨ofBits bc.t₁, ofBits bc.t₂, ofBits bc.t₃, ofBits bc.t₄⟩

@[simp] theorem decodePbsBlindingCoins_toWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    F.decodePbsBlindingCoins d (F.toPbsBlindingCoinsWord d bc) = bc := by
  simp [decodePbsBlindingCoins, toPbsBlindingCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of `CommitPair (F.Carrier d)`. -/
@[expose] def toPbsCommitPairWord (d : F.Desc) (cm : CommitPair (F.Carrier d)) :
    PbsCommitPairWord :=
  ⟨F.encode d cm.a, F.encode d cm.b⟩

/-- Canonical word encoding of typed `SignerResp (F.order d)`. -/
@[expose] def toPbsSignerRespWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    PbsSignerRespWord :=
  ⟨F.encScalar d resp.r, F.encScalar d resp.c, F.encScalar d resp.s, F.encScalar d resp.d⟩

/-- Total scalar decoding of `PbsSignerRespWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerResp (d : F.Desc) (resp : PbsSignerRespWord) :
    SignerResp (F.order d) :=
  ⟨ofBits resp.r, ofBits resp.c, ofBits resp.s, ofBits resp.d⟩

@[simp] theorem decodePbsSignerResp_toWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    F.decodePbsSignerResp d (F.toPbsSignerRespWord d resp) = resp := by
  ext <;> simp [decodePbsSignerResp, toPbsSignerRespWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `PartiallyBlindSig.Signature (F.order d)`. -/
@[expose] def toPbsSignatureWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) : PbsSignatureWord :=
  ⟨F.encScalar d sig.rho, F.encScalar d sig.omega, F.encScalar d sig.sigma, F.encScalar d sig.delta⟩

/-- Total scalar decoding of `PbsSignatureWord` modulo `F.order d`. -/
@[expose] def decodePbsSignature (d : F.Desc) (sig : PbsSignatureWord) :
    Protocols.PartiallyBlindSig.Signature (F.order d) :=
  ⟨ofBits sig.rho, ofBits sig.omega, ofBits sig.sigma, ofBits sig.delta⟩

@[simp] theorem decodePbsSignature_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.decodePbsSignature d (F.toPbsSignatureWord d sig) = sig := by
  ext <;> simp [decodePbsSignature, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits]

/-! ### Word-level protocol operations and polynomial-time certificates -/

/-- Word-level signer first-move commitment `(u • g, s • g + d • z)`. -/
@[expose] def pbsSignerCommitWord (d : F.Desc) (z : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.smul (d, ofBits sc.u, g),
   F.add (d, F.smul (d, ofBits sc.s, g), F.smul (d, ofBits sc.d, z))⟩

/-- `pbsSignerCommitWord` matches `PartiallyBlindSig.signerCommit` on canonical `z`. -/
@[simp] theorem pbsSignerCommitWord_encode (d : F.Desc) (zv : F.Carrier d)
    (sc : PbsSignerCoinsWord) :
    F.pbsSignerCommitWord d (F.encode d zv) sc =
      F.toPbsCommitPairWord d (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc)) := by
  simp [pbsSignerCommitWord, toPbsCommitPairWord, signerCommit, decodePbsSignerCoins,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsSignerCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {z : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hz : ComputableInPolyTime z encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerCommitWord (d p) (z p) (sc p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsSignerCommitWord]

/-- Word-level user blinded commitment `(a + t₁•g + t₂•pk, b + t₃•g + t₄•z)`. -/
@[expose] def pbsBlindCommitWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (bc : PbsBlindingCoinsWord) : PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, cm.a, F.add (d, F.smul (d, ofBits bc.t₁, g), F.smul (d, ofBits bc.t₂, pk))),
   F.add (d, cm.b, F.add (d, F.smul (d, ofBits bc.t₃, g), F.smul (d, ofBits bc.t₄, z)))⟩

/-- `pbsBlindCommitWord` matches `PartiallyBlindSig.blindCommit` on canonical elements. -/
@[simp] theorem pbsBlindCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : PbsBlindingCoinsWord) :
    F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) bc =
      F.toPbsCommitPairWord d
        (blindCommit (F.generator d) u zv cm (F.decodePbsBlindingCoins d bc)) := by
  simp [pbsBlindCommitWord, toPbsCommitPairWord, blindCommit, decodePbsBlindingCoins,
    F.smul_encode, F.add_encode, add_assoc]

/-- Composition polynomial-time certificate for `pbsBlindCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {cm : α → PbsCommitPairWord}
    {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindCommitWord (d p) (pk p) (z p) (cm p) (bc p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsBlindCommitWord]

/-- Word-level blinded challenge `((eps - t₂ - t₄) mod q).bits`. -/
@[expose] def pbsBlindChallengeWord (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) : List Bool :=
  let q := F.order d
  ((ofBits eps + (q - ofBits bc.t₂ % q) + (q - ofBits bc.t₄ % q)) % q).bits

/-- Scalar cast of `pbsBlindChallengeWord`. -/
@[simp] theorem pbsBlindChallengeWord_cast (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) :
    (ofBits (F.pbsBlindChallengeWord d eps bc) : ZMod (F.order d)) =
      (ofBits eps : ZMod (F.order d)) - ofBits bc.t₂ - ofBits bc.t₄ := by
  simp only [pbsBlindChallengeWord, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsBlindChallengeWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindChallengeWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {eps : α → List Bool} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (heps : ComputableInPolyTime eps encIn encBits)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindChallengeWord (d p) (eps p) (bc p)) encIn encBits := by
  realize_ppt [pbsBlindChallengeWord]

/-- Word-level signer third-move response `(u - (e - d)*sk, e - d, s, d) mod q`. -/
@[expose] def pbsSignerRespondWord (d : F.Desc) (sk e : List Bool) (sc : PbsSignerCoinsWord) :
    PbsSignerRespWord :=
  let q := F.order d
  let c := (ofBits e + (q - ofBits sc.d % q)) % q
  let r := (ofBits sc.u + (q - (c * ofBits sk) % q)) % q
  ⟨r.bits, c.bits, (ofBits sc.s % q).bits, (ofBits sc.d % q).bits⟩

/-- `pbsSignerRespondWord` matches `PartiallyBlindSig.signerRespond` after decoding. -/
@[simp] theorem decodePbsSignerResp_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    F.decodePbsSignerResp d (F.pbsSignerRespondWord d sk e sc) =
      signerRespond (ofBits sk : ZMod (F.order d)) (F.decodePbsSignerCoins d sc) (ofBits e) := by
  ext <;> simp [decodePbsSignerResp, pbsSignerRespondWord, signerRespond, decodePbsSignerCoins,
    ofBits_bits, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
    ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsSignerRespondWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerRespondWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sk e : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hsk : ComputableInPolyTime sk encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerRespondWord (d p) (sk p) (e p) (sc p))
      encIn encPbsSignerRespWord := by
  realize_ppt [pbsSignerRespondWord]

/-- Word-level signer transcript check (`a = r•g + c•pk`, `b = s•g + d•z`, `c + d ≡ e mod q`). -/
@[expose] def pbsViewValidWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  let g := F.encode d (F.generator d)
  let q := F.order d
  (cm.a == F.add (d, F.smul (d, ofBits resp.r, g), F.smul (d, ofBits resp.c, pk))) &&
  (cm.b == F.add (d, F.smul (d, ofBits resp.s, g), F.smul (d, ofBits resp.d, z))) &&
  ((ofBits resp.c + ofBits resp.d) % q == ofBits e % q)

/-- `pbsViewValidWord` agrees with `PartiallyBlindSig.ViewValid` on canonical elements. -/
theorem pbsViewValidWord_eq_true_iff (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) e resp =
        true ↔
      ViewValid (F.generator d) u zv cm (ofBits e) (F.decodePbsSignerResp d resp) := by
  simp only [pbsViewValidWord, toPbsCommitPairWord, decodePbsSignerResp, Bool.and_eq_true,
    beq_iff_eq, F.smul_encode, F.add_encode, (F.encode_injective d).eq_iff,
    ← ZMod.natCast_eq_natCast_iff' (c := F.order d), Nat.cast_add]
  exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hb⟩, hc⟩⟩

/-- Composition polynomial-time certificate for `pbsViewValidWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsViewValidWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z e : α → List Bool} {cm : α → PbsCommitPairWord}
    {resp : α → PbsSignerRespWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (he : ComputableInPolyTime e encIn encBits)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord) :
    ComputableInPolyTime (fun p => F.pbsViewValidWord (d p) (pk p) (z p) (cm p) (e p) (resp p))
      encIn encBool := by
  realize_ppt [pbsViewValidWord]

/-- Word-level unblinding `(r + t₁, c + t₂, s + t₃, d + t₄) mod q`. -/
@[expose] def pbsUnblindWord (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) : PbsSignatureWord :=
  let q := F.order d
  ⟨((ofBits resp.r + ofBits bc.t₁) % q).bits,
   ((ofBits resp.c + ofBits bc.t₂) % q).bits,
   ((ofBits resp.s + ofBits bc.t₃) % q).bits,
   ((ofBits resp.d + ofBits bc.t₄) % q).bits⟩

/-- `pbsUnblindWord` matches `PartiallyBlindSig.unblind` canonically. -/
@[simp] theorem pbsUnblindWord_eq (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) :
    F.pbsUnblindWord d resp bc =
      F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp)
        (F.decodePbsBlindingCoins d bc)) := by
  ext <;> simp [pbsUnblindWord, toPbsSignatureWord, unblind, decodePbsSignerResp,
    decodePbsBlindingCoins, encScalar, encNat_apply, ← ZMod.val_natCast, Nat.cast_add]

/-- Composition polynomial-time certificate for `pbsUnblindWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsUnblindWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsUnblindWord (d p) (resp p) (bc p))
      encIn encPbsSignatureWord := by
  realize_ppt [pbsUnblindWord]

/-- Word-level verifier commitment reconstruction `(ρ•g + ω•pk, σ•g + δ•z)`. -/
@[expose] def pbsReconCommitWord (d : F.Desc) (pk z : List Bool) (sig : PbsSignatureWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, F.smul (d, ofBits sig.rho, g), F.smul (d, ofBits sig.omega, pk)),
   F.add (d, F.smul (d, ofBits sig.sigma, g), F.smul (d, ofBits sig.delta, z))⟩

/-- `pbsReconCommitWord` matches `PartiallyBlindSig.reconCommit` on canonical elements. -/
@[simp] theorem pbsReconCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (sig : PbsSignatureWord) :
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig =
      F.toPbsCommitPairWord d (reconCommit (F.generator d) u zv (F.decodePbsSignature d sig)) := by
  simp [pbsReconCommitWord, toPbsCommitPairWord, reconCommit, decodePbsSignature,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsReconCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsReconCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsReconCommitWord (d p) (pk p) (z p) (sig p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsReconCommitWord]

/-- Boolean check that all four scalar fields of `sig : PbsSignatureWord` satisfy
`ofBits s < F.order d` and `(ofBits s).bits == s`. -/
@[expose] def pbsSigCanonical (d : F.Desc) (sig : PbsSignatureWord) : Bool :=
  (decide (ofBits sig.rho < F.order d) && ((ofBits sig.rho).bits == sig.rho)) &&
  (decide (ofBits sig.omega < F.order d) && ((ofBits sig.omega).bits == sig.omega)) &&
  (decide (ofBits sig.sigma < F.order d) && ((ofBits sig.sigma).bits == sig.sigma)) &&
  (decide (ofBits sig.delta < F.order d) && ((ofBits sig.delta).bits == sig.delta))

/-- Every canonically encoded `toPbsSignatureWord` satisfies `pbsSigCanonical`. -/
@[simp] theorem pbsSigCanonical_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.pbsSigCanonical d (F.toPbsSignatureWord d sig) = true := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp [pbsSigCanonical, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits, ZMod.val_lt]

/-- `pbsSigCanonical` on `decodeCanonicalPbsSignatureWord raw` checks both canonical wire framing
`encPbsSignatureWord sig == raw` and canonical scalar bounds/bits on `sig`. -/
@[simp] theorem pbsSigCanonical_decodeCanonicalPbsSignatureWord (d : F.Desc) (raw : List Bool) :
    F.pbsSigCanonical d (decodeCanonicalPbsSignatureWord raw) =
      ((encPbsSignatureWord (decoderPbsSignatureWord.decode raw) == raw) &&
        F.pbsSigCanonical d (decoderPbsSignatureWord.decode raw)) := by
  dsimp only [decodeCanonicalPbsSignatureWord]
  cases encPbsSignatureWord (decoderPbsSignatureWord.decode raw) == raw
  · have hf : ((ofBits [false]).bits == [false]) = false := rfl
    simp [pbsSigCanonical, hf]
  · simp

/-- Signature words formed directly from `pbsSignerRespondWord` satisfy `pbsSigCanonical`. -/
@[simp] theorem pbsSigCanonical_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    let resp := F.pbsSignerRespondWord d sk e sc
    F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩ = true := by
  simp [pbsSigCanonical, pbsSignerRespondWord, ofBits_bits, Nat.mod_lt _ (F.prime_order d).pos]

/-- Composition polynomial-time certificate for `pbsSigCanonical`. -/
@[fun_prop] theorem computableInPolyTime_pbsSigCanonical {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsSigCanonical (d p) (sig p)) encIn encBool := by
  have hord := F.computableInPolyTime_order
  realize_ppt [pbsSigCanonical]

/-- Word-level signature scalar check enforcing canonical `< F.order d` binary encodings on all
four signature scalars and `(omega + delta) = eps (mod q)` for the digest `eps`. -/
@[expose] def pbsVerifyWord (d : F.Desc) (sig : PbsSignatureWord) (eps : List Bool) : Bool :=
  F.pbsSigCanonical d sig &&
    ((ofBits sig.omega + ofBits sig.delta) % F.order d == ofBits eps % F.order d)

/-- `pbsVerifyWord` holds iff `sig` satisfies `pbsSigCanonical` and `omega + delta = eps` in
`ZMod (F.order d)`. -/
theorem pbsVerifyWord_eq_true_iff (d : F.Desc) (sig : PbsSignatureWord) (eps : List Bool) :
    F.pbsVerifyWord d sig eps = true ↔
      F.pbsSigCanonical d sig = true ∧
        (F.decodePbsSignature d sig).omega + (F.decodePbsSignature d sig).delta =
          (ofBits eps : ZMod (F.order d)) := by
  simp only [pbsVerifyWord, Bool.and_eq_true, decodePbsSignature, beq_iff_eq,
    ← ZMod.natCast_eq_natCast_iff' (c := F.order d), Nat.cast_add]

/-- Composition polynomial-time certificate for `pbsVerifyWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsVerifyWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sig : α → PbsSignatureWord} {eps : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord)
    (heps : ComputableInPolyTime eps encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsVerifyWord (d p) (sig p) (eps p)) encIn encBool := by
  realize_ppt [pbsVerifyWord]

/-! ### Deterministic completeness -/

/-- Honest word-level signer commitment and response satisfy `pbsViewValidWord` for any challenge
word `e` whenever `(ofBits sk : ZMod q) • g = u`. -/
theorem pbsViewValidWord_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (e : List Bool) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv)
      (F.pbsSignerCommitWord d (F.encode d zv) sc) e (F.pbsSignerRespondWord d sk e sc) = true := by
  subst hsk
  rw [pbsSignerCommitWord_encode, pbsViewValidWord_eq_true_iff,
    decodePbsSignerResp_pbsSignerRespondWord]
  exact viewValid_honest (F.generator d) zv (ofBits sk : ZMod (F.order d))
    (F.decodePbsSignerCoins d sc) (ofBits e)

/-- Full 4-move word-level completeness: for valid `sk`, canonical `u, zv`, any coins `sc, bc`, and
any digest word `eps`, unblinding recovers `blindCommit` and passes `pbsVerifyWord`. -/
theorem pbsVerifyWord_unblind_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (bc : PbsBlindingCoinsWord) (eps : List Bool) :
    let cm := F.pbsSignerCommitWord d (F.encode d zv) sc
    let cm' := F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) cm bc
    let e := F.pbsBlindChallengeWord d eps bc
    let resp := F.pbsSignerRespondWord d sk e sc
    let sig := F.pbsUnblindWord d resp bc
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig = cm' ∧
      F.pbsVerifyWord d sig eps = true := by
  subst hsk
  simp only [pbsSignerCommitWord_encode, pbsBlindCommitWord_encode, pbsUnblindWord_eq,
    pbsReconCommitWord_encode, decodePbsSignature_toWord, pbsVerifyWord_eq_true_iff,
    pbsSigCanonical_toWord, true_and, decodePbsSignerResp_pbsSignerRespondWord,
    pbsBlindChallengeWord_cast]
  refine ⟨congrArg _ (by
    ext <;> simp only [reconCommit, unblind, blindCommit, signerRespond, signerCommit] <;> module),
    by simp only [unblind, signerRespond, decodePbsBlindingCoins]; ring⟩

/-! ### Fair-coin samplers and native ROM execution -/

/-- Fair-coin `sampleExp` sampler of `PbsSignerCoinsWord` (`3` exponent draws). -/
@[expose] noncomputable def pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsSignerCoinsWord := do
  let u ← F.sampleExp n d
  let s ← F.sampleExp n d
  let dv ← F.sampleExp n d
  return ⟨(u % F.order d).bits, (s % F.order d).bits, (dv % F.order d).bits⟩

/-- `pbsSampleSignerCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleSignerCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsSignerCoinsWord
      (fun input => F.pbsSampleSignerCoins input.1 input.2) := by
  realize_ppt [pbsSampleSignerCoins]

/-- `pbsSampleSignerCoins` is within `3 / 2 ^ n` of uniform `ZMod (F.order d)` triples. -/
theorem closeTo_pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
      (ProbComp.eval (F.pbsSampleSignerCoins n d)) (3 / 2 ^ n : ℝ≥0) := by
  have h1 := F.closeTo_uniform_sampleExp n d
  convert h1.bind fun u _ => h1.bind fun s _ =>
    h1.map fun dv => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ using 1
  · relabel_uniform (Equiv.refl (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
  · simp [pbsSampleSignerCoins, pmf_norm, toPbsSignerCoinsWord, encScalar, encNat_apply,
      ZMod.val_natCast]
  · exact_mod_cast (by ring : (3 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n))

/-- Fair-coin `sampleExp` sampler of `PbsBlindingCoinsWord` (`4` exponent draws). -/
noncomputable def pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsBlindingCoinsWord := do
  let t₁ ← F.sampleExp n d
  let sc ← F.pbsSampleSignerCoins n d
  return ⟨(t₁ % F.order d).bits, sc.u, sc.s, sc.d⟩

/-- `pbsSampleBlindingCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleBlindingCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsBlindingCoinsWord
      (fun input => F.pbsSampleBlindingCoins input.1 input.2) := by
  have hsc := F.isPPTOn_pbsSampleSignerCoins
  realize_ppt [pbsSampleBlindingCoins]

/-- Ideal uniform law of encoded blinding coins. -/
@[expose] noncomputable def pbsIdealBlindingCoins (d : F.Desc) : PMF PbsBlindingCoinsWord :=
  (PMF.uniformOfFintype (BlindingCoins (F.order d))).map (F.toPbsBlindingCoinsWord d)

/-- `pbsSampleBlindingCoins` is within `4 / 2 ^ n` of `pbsIdealBlindingCoins`. -/
theorem closeTo_pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsIdealBlindingCoins d) (ProbComp.eval (F.pbsSampleBlindingCoins n d))
      (4 / 2 ^ n : ℝ≥0) := by
  have h1 := F.closeTo_uniform_sampleExp n d
  convert h1.bind fun t₁ _ => h1.bind fun t₂ _ => h1.bind fun t₃ _ =>
    h1.map fun t₄ => F.toPbsBlindingCoinsWord d ⟨t₁, t₂, t₃, t₄⟩ using 1
  · rw [pbsIdealBlindingCoins]
    relabel_uniform (⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun x => (x.t₁, x.t₂, x.t₃, x.t₄),
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩ : _ ≃ BlindingCoins (F.order d))
  · simp [pbsSampleBlindingCoins, pbsSampleSignerCoins, pmf_norm, toPbsBlindingCoinsWord,
      encScalar, encNat_apply, ZMod.val_natCast]
  · exact_mod_cast (by ring : (4 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + (1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n)))

/-- Static-info key generation: draw `(pk, sk) ← schnorrSigKeyGen` and an independent public tag
`(z, _) ← schnorrSigKeyGen`, returning `(encPbsKeyPairWord (pk, z), encPbsKeyPairWord (sk, z))`. -/
@[expose] noncomputable def pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let pksk ← F.schnorrSigKeyGen n d
  let zk ← F.schnorrSigKeyGen n d
  return (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1))

/-- `pbsStaticInfoKeyGen` is uniform strict PPT. -/
theorem isPPTOn_pbsStaticInfoKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) encPbsKeyPairWord
      (fun input => F.pbsStaticInfoKeyGen input.1 input.2) := by
  have hkg := F.isPPTOn_schnorrSigKeyGen
  realize_ppt [pbsStaticInfoKeyGen]

/-- Ideal uniform static-info key generation. -/
private noncomputable def pbsStaticInfoIdealKeyGen (d : F.Desc) :
    PMF (List Bool × List Bool) :=
  (F.schnorrIdealKeyGen d).bind fun pksk =>
    (F.schnorrIdealKeyGen d).map fun zk =>
      (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1))

/-- `pbsStaticInfoKeyGen` is within `2 / 2 ^ n` of `pbsStaticInfoIdealKeyGen`. -/
private theorem closeTo_pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsStaticInfoIdealKeyGen d) (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
      (2 / 2 ^ n : ℝ≥0) := by
  rw [pbsStaticInfoIdealKeyGen, pbsStaticInfoKeyGen]
  convert (F.closeTo_schnorrSigKeyGen n d).bind fun pksk _ =>
    (F.closeTo_schnorrSigKeyGen n d).map fun zk =>
      (encPbsKeyPairWord (pksk.1, zk.1), encPbsKeyPairWord (pksk.2, zk.1)) using 1
  · simp [pmf_norm, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring : (2 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + 1 / 2 ^ n)

/-- Input record `(secParam, desc, width, pk, sk, tag, msg)` of `pbsSignSessionHonest`. -/
@[ext] structure PbsSessionInput (F : PrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  width : ℕ
  /-- Signer public key word. -/
  pk : List Bool
  /-- Signer secret key word. -/
  sk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signed message word. -/
  msg : List Bool

/-- Encoding of `PbsSessionInput F`. -/
enc_structure encPbsSessionInput (F : PrimeOrderGroupFamily) : PbsSessionInput F where
  secParam : encUnary, desc : (F.encDesc), width : encUnary, pk : encBits,
  sk : encBits, tag : encBits, msg : encBits

/-- Native strict oracle-PPT four-move Abe-Okamoto signing session in the word ROM. Queries the
hash oracle once on `(cm', z, msg)` and returns `none` iff the signer view check fails. -/
noncomputable def pbsSignSessionHonest (n : ℕ) (d : F.Desc) (m : ℕ)
    (pk sk z msg : List Bool) : FunctionOracleComp Unit (Option PbsSignatureWord) := do
  let sc ← ProbOracleComp.sample (F.pbsSampleSignerCoins n d)
  let bc ← ProbOracleComp.sample (F.pbsSampleBlindingCoins n d)
  let cm := F.pbsSignerCommitWord d z sc
  let cm' := F.pbsBlindCommitWord d pk z cm bc
  let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
  let e := F.pbsBlindChallengeWord d eps bc
  let resp := F.pbsSignerRespondWord d sk e sc
  if F.pbsViewValidWord d pk z cm e resp then
    return some (F.pbsUnblindWord d resp bc)
  else
    return none

/-- `pbsSignSessionHonest` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsSignSessionHonest :
    IsOraclePPTOn (encPbsSessionInput F) (encSilentOption encPbsSignatureWord)
      (fun p => F.pbsSignSessionHonest p.secParam p.desc p.width p.pk p.sk p.tag p.msg) := by
  have hs1 := F.isPPTOn_pbsSampleSignerCoins
  have hs2 := F.isPPTOn_pbsSampleBlindingCoins
  realize_ppt [pbsSignSessionHonest]

/-! ### Static-info word-ROM and native-ROM schemes -/

/-- Witness-indistinguishable Schnorr-OR Sigma protocol for Abe–Okamoto static-info signatures. -/
@[expose] noncomputable def pbsWordSigma (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    SigmaProtocol (ZMod (F.order d) ⊕ ZMod (F.order d)) (F.Carrier d × F.Carrier d)
      (F.Carrier d × CommitPair (F.Carrier d)) (BitString m) PbsSignatureWord where
  State := SignerCoins (F.order d)
  commit w y := (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
    fun (u, s, d') =>
      let sc : SignerCoins (F.order d) := ⟨u, s, d'⟩
      match w with
      | .inl _ => ((y.2, signerCommit (F.generator d) y.2 sc), sc)
      | .inr _ => ((y.2, ⟨sc.u • F.generator d + sc.s • y.1, sc.d • F.generator d⟩), sc)
  respond w _ sc eps :=
    match w with
    | .inl x =>
      let resp := signerRespond x sc (F.challengeEmbedding d hm eps)
      F.toPbsSignatureWord d ⟨resp.r, resp.c, resp.s, resp.d⟩
    | .inr α =>
      let d' := F.challengeEmbedding d hm eps - sc.s
      let s' := sc.d - d' * α
      F.toPbsSignatureWord d ⟨sc.u, sc.s, s', d'⟩
  verify y t eps sigW :=
    let sig := F.decodePbsSignature d sigW
    F.pbsSigCanonical d sigW &&
      decide (t.1 = y.2 ∧ reconCommit (F.generator d) y.1 y.2 sig = t.2 ∧
        sig.omega + sig.delta = F.challengeEmbedding d hm eps)

/-- Witness relation `(inl x, (pk, z)) ↦ x•g = pk`, `(inr α, (pk, z)) ↦ α•g = z`. -/
@[expose] def PbsOrWitnessRel (d : F.Desc) :
    (ZMod (F.order d) ⊕ ZMod (F.order d)) → (F.Carrier d × F.Carrier d) → Prop
  | .inl x, (pk, _) => x • F.generator d = pk
  | .inr α, (_, z) => α • F.generator d = z

noncomputable instance (d : F.Desc) : DecidableRel (F.PbsOrWitnessRel d) :=
  fun _ _ => Classical.propDecidable _

/-- Characterization of `pbsWordSigma` acceptance. -/
theorem pbsWordSigma_accepts_iff (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (t : F.Carrier d × CommitPair (F.Carrier d))
    (eps : BitString m) (sigW : PbsSignatureWord) :
    (F.pbsWordSigma d hm).Accepts y t eps sigW ↔
      F.pbsSigCanonical d sigW = true ∧
        t.1 = y.2 ∧ reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW) = t.2 ∧
        (F.decodePbsSignature d sigW).omega + (F.decodePbsSignature d sigW).delta =
          F.challengeEmbedding d hm eps := by
  simp [SigmaProtocol.Accepts, pbsWordSigma]

/-- `pbsWordSigma` is complete for `PbsOrWitnessRel`. -/
theorem pbsWordSigma_complete (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).Complete (F.PbsOrWitnessRel d) := by
  intro w ⟨pk, z⟩ hw eps tr hmem
  rcases w with x | α <;> (
    supp_cases hmem [SigmaProtocol.transcript, pbsWordSigma]
    dsimp only [PbsOrWitnessRel] at hw
    simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, signerRespond, signerCommit, CommitPair.mk.injEq, true_and, and_true] at hw ⊢
    subst hw
    exact ⟨by module, by abel⟩)

/-- Witness-free OR simulator for `pbsWordSigma`. -/
@[expose] noncomputable def pbsWordSimulate (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
    fun (rho, omega, sigma) =>
      let delta := F.challengeEmbedding d hm eps - omega
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨rho, omega, sigma, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsWordSigma` satisfies exact `SpecialHVZK` with `pbsWordSimulate`. -/
theorem pbsWordSigma_specialHVZK (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialHVZK (F.PbsOrWitnessRel d) (F.pbsWordSimulate d hm) where
  accepts y eps tr hmem := by
    supp_cases hmem [pbsWordSimulate]
    simp [pbsWordSigma_accepts_iff, decodePbsSignature_toWord]
  transcript_eq w y hw eps := by
    rcases y with ⟨pk, z⟩
    set c₀ := F.challengeEmbedding d hm eps
    let T := ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)
    simp only [SigmaProtocol.transcript, pbsWordSimulate, pbsWordSigma]
    symm
    rcases w with x | α
    · relabel_uniform (⟨fun (u, s, d') => (u - (c₀ - d') * x, c₀ - d', s),
        fun (r, c, s) => (r + c * x, s, c₀ - c), fun ⟨_, _, _⟩ => by simp [sub_sub_cancel],
        fun ⟨_, _, _⟩ => by simp [sub_sub_cancel]⟩ : T ≃ T) with abc
      rcases abc with ⟨u, s, d'⟩
      dsimp only [PbsOrWitnessRel] at hw
      simp only [Equiv.coe_fn_mk, Prod.mk.injEq, CommitPair.mk.injEq,
        signerCommit, reconCommit, signerRespond, c₀, sub_sub_cancel, true_and, and_true] at hw ⊢
      subst hw
      module
    · relabel_uniform (⟨fun (r, c, u) => (r, c, u - (c₀ - c) * α),
        fun (r, c, s) => (r, c, s + (c₀ - c) * α), fun ⟨_, _, _⟩ => by simp,
        fun ⟨_, _, _⟩ => by simp⟩ : T ≃ T) with abc
      rcases abc with ⟨r, c, u⟩
      dsimp only [PbsOrWitnessRel] at hw
      simp only [Equiv.coe_fn_mk, Prod.mk.injEq, CommitPair.mk.injEq,
        reconCommit, c₀, true_and, and_true] at hw ⊢
      subst hw
      module

/-- Two-fork OR-branch extractor for `pbsWordSigma`. -/
@[expose] noncomputable def pbsWordExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if s₁.omega ≠ s₂.omega then
    .inl (extractDlog s₁.rho s₁.omega s₂.rho s₂.omega)
  else
    .inr (extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta)

/-- `pbsWordSigma` satisfies `SpecialSoundness` via `PartiallyBlindSig.extract_witness_of_fork`
and `inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq`. -/
theorem pbsWordSigma_specialSoundness (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialSoundness (F.PbsOrWitnessRel d) (F.pbsWordExtract d hm) := by
  intro ⟨pk, z⟩ ⟨z', cm'⟩ eps₁ sigW₁ eps₂ sigW₂ hne hv₁ hv₂
  obtain ⟨-, rfl, hrec₁, hchal₁⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₁
  obtain ⟨-, -, hrec₂, hchal₂⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₂
  have hrecon := hrec₁.trans hrec₂.symm
  dsimp only [pbsWordExtract]
  split_ifs with hω
  · exact inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq (congrArg CommitPair.a hrecon) hω
  · exact (extract_witness_of_fork hrecon
      (hchal₁ ▸ hchal₂ ▸ (F.challengeEmbedding d hm).injective.ne hne)).elim
      (fun h => absurd h.1 hω) And.right

/-- Unpredictable commitments for `pbsWordSigma`: `≤ 1 / F.order d`. -/
theorem pbsWordSigma_commit_map_fst_le (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (w : ZMod (F.order d) ⊕ ZMod (F.order d)) (y : F.Carrier d × F.Carrier d)
    (t : F.Carrier d × CommitPair (F.Carrier d)) :
    ((F.pbsWordSigma d hm).commit w y).map Prod.fst t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  have hsmul (g : F.Carrier d) :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) g ≤
        (F.order d : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply]
    rcases em (∃ a : ZMod (F.order d), a • F.generator d = g) with ⟨a, rfl⟩ | hg
    · simp [(F.smul_generator_injective d).eq_iff, PMF.uniformOfFintype_apply, ZMod.card]
    · simp [show ∀ a : ZMod (F.order d), g ≠ a • F.generator d from fun a h => hg ⟨a, h.symm⟩]
  have hle (π : F.Carrier d × CommitPair (F.Carrier d) → F.Carrier d)
      (h : (((F.pbsWordSigma d hm).commit w y).map Prod.fst).map π =
        (PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) :=
    (PMF.le_map_apply _ π t).trans (h ▸ hsmul (π t))
  rcases w with _ | _
  · exact hle (fun p => p.2.a) <| by
      simpa only [pbsWordSigma, signerCommit, PMF.map_comp, Function.comp_def] using
        (PMF.map_comp (f := Prod.fst) (g := (· • F.generator d)) _).symm.trans
          (by rw [PMF.uniformOfFintype_prod_map_fst])
  · exact hle (fun p => p.2.b) <| by
      simpa only [pbsWordSigma, PMF.map_comp, Function.comp_def] using
        (PMF.map_comp (f := Prod.snd ∘ Prod.snd) (g := (· • F.generator d)) _).symm.trans
          (by simp only [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd])

/-- Injective ROM hash embedding mapping `(msg, (z, cm'))` to `encPbsHashInput (cm', z, msg)`. -/
@[expose] def pbsHashPointEmbedding (d : F.Desc) :
    (List Bool × (F.Carrier d × CommitPair (F.Carrier d))) ↪ List Bool where
  toFun := fun (msg, (z, cm)) =>
    encPbsHashInput (F.toPbsCommitPairWord d cm, F.encode d z, msg)
  inj' := fun (msg₁, (z₁, cm₁)) (msg₂, (z₂, cm₂)) h => by
    obtain ⟨hcm, hzm⟩ := Prod.mk.inj (encPbsHashInput.injective h)
    obtain ⟨hz, hmsg⟩ := Prod.mk.inj hzm
    exact Prod.ext hmsg (Prod.ext (F.encode_injective d hz) (CommitPair.ext
      (F.encode_injective d (congrArg PbsCommitPairWord.a hcm))
      (F.encode_injective d (congrArg PbsCommitPairWord.b hcm))))

/-- Ideal static-info witness-statement key generator `((x, α_z) ← uniform)`. -/
@[expose] noncomputable def pbsIdealWitnessKeyGen (d : F.Desc) :
    PMF ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
      (.inl x, (x • F.generator d, α • F.generator d))

theorem mem_support_pbsIdealWitnessKeyGen (d : F.Desc)
    {key : (ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)}
    (h : key ∈ (F.pbsIdealWitnessKeyGen d).support) : F.PbsOrWitnessRel d key.1 key.2 := by
  supp_cases h [pbsIdealWitnessKeyGen]
  rfl

/-- Canonical word-ROM Fiat–Shamir instantiation of Abe–Okamoto static-info signatures. -/
@[expose] noncomputable def pbsWordROMScheme (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    ROMSignature.Scheme (F.Carrier d × F.Carrier d)
      ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d))
      (List Bool) ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)
      (List Bool) (BitString m) :=
  fiatShamir (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) (F.pbsIdealWitnessKeyGen d)

/-- Word-ROM scheme correctness. -/
theorem pbsWordROMScheme_correct (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordROMScheme d hm).Correct :=
  fiatShamir_correct (F.pbsHashPointEmbedding d) (F.pbsWordSigma_complete d hm)
    fun _ h => F.mem_support_pbsIdealWitnessKeyGen d h

/-- Adapt a word forger `A` to the canonical statement `(pk, z)` and `(T × Z)` output of
`pbsWordROMScheme`. Non-canonically framed raw signature words decode to the rejected sentinel
`⟨[false], [], [], []⟩` via `decodeCanonicalPbsSignatureWord`. -/
@[expose] def pbsDecodedForger (d : F.Desc) {Digest : Type}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest) :
    Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) Digest where
  Coins := A.Coins
  coins := A.coins
  forge y coins :=
    (fun out : List Bool × List Bool =>
      let sigW := decodeCanonicalPbsSignatureWord out.2
      let cm := reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)
      (out.1, ((y.2, cm), sigW))) <$>
    OracleComp.interpret (OracleComp.sumHandler
      (fun msg => (fun s : _ × PbsSignatureWord => encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inr word)))
      (A.forge (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coins)

/-- Preserves both call budgets of any word forger. -/
theorem callBounded_pbsDecodedForger (d : F.Desc) {Digest : Type}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.pbsDecodedForger d A).CallBounded Qs Qro := by
  intro y coins
  refine ⟨?_, ?_⟩ <;> exact (isCostBounded_map_iff _ _ _).mpr <|
    IsCostBounded.interpret (fun q => by
      cases q <;> [exact (isCostBounded_map_iff _ _ _).mpr (.query _); exact .query _])
      (by first | exact (hA _ coins).1 | exact (hA _ coins).2)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp PrimeOrderGroupFamily
open scoped ENNReal NNReal

/-- Input record `(desc, width, pk, tag, msg, sig)` of `pbsROMVerify`. -/
@[ext] structure PbsVerifyInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  width : ℕ
  /-- Signer public key word. -/
  pk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signed message word. -/
  msg : List Bool
  /-- Partially blind signature word. -/
  sig : PbsSignatureWord

/-- Encoding of `PbsVerifyInput F`. -/
enc_structure encPbsVerifyInput (F : DecodablePrimeOrderGroupFamily) : PbsVerifyInput F where
  desc : (F.encDesc), width : encUnary, pk : encBits, tag : encBits,
  msg : encBits, sig : encPbsSignatureWord

variable (F : DecodablePrimeOrderGroupFamily)

/-- Native word-ROM verification of a `PbsSignatureWord` against public key `pk`, tag `z`,
message `msg`, and `m`-bit hash oracle. Validates canonical subgroup membership
`F.isElem (d, pk) && F.isElem (d, z)` and canonical `< F.order d` binary scalar encodings
(`pbsSigCanonical`) before reconstructing commitments or querying the random oracle. -/
@[expose] def pbsROMVerify (d : F.Desc) (m : ℕ) (pk z msg : List Bool)
    (sig : PbsSignatureWord) : FunctionOracleComp Unit Bool :=
  if F.isElem (d, pk) && F.isElem (d, z) && F.pbsSigCanonical d sig then do
    let cm' := F.pbsReconCommitWord d pk z sig
    let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
    return F.pbsVerifyWord d sig eps
  else
    return false

/-- `pbsROMVerify` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsROMVerify :
    IsOraclePPTOn (encPbsVerifyInput F) encBool
      (fun p => F.pbsROMVerify p.desc p.width p.pk p.tag p.msg p.sig) := by
  realize_ppt [pbsROMVerify]

/-- Exact completeness of the native four-move signing session followed by `pbsROMVerify` against
any shared lazy uniform `m`-bit random oracle under valid key and canonical tag. -/
theorem pbsSignSessionHonest_complete (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool)
    (u zv : F.Carrier d) (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u)
    (msg : List Bool) (cache : List (List Bool × BitString m)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((ROMSignature.oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)))
      (do
        match ← F.pbsSignSessionHonest n d m (F.encode d u) sk (F.encode d zv) msg with
        | none => return false
        | some sig => F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg sig)
      cache).map Prod.fst = PMF.pure true := by
  simp only [pbsSignSessionHonest, runWith_norm, pmf_norm]
  drop_uniform with sc
  drop_uniform with bc
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨c₀, st₀⟩ hc₀ => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨hrec, hver⟩ := F.pbsVerifyWord_unblind_honest d sk u zv hsk sc bc (List.ofFn c₀)
  have hcan : F.pbsSigCanonical d
      (F.pbsUnblindWord d (F.pbsSignerRespondWord d sk
        (F.pbsBlindChallengeWord d (List.ofFn c₀) bc) sc) bc) = true :=
    (F.pbsVerifyWord_eq_true_iff d _ (List.ofFn c₀)).mp hver |>.1
  have hor := ROMSignature.run_oracle_of_lookup_eq_some
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₀).1
  dsimp only [StateT.run] at hor
  simp only [List.take_of_length_le (by rw [List.length_ofFn] : (List.ofFn c₀).length ≤ m),
    F.pbsViewValidWord_honest d sk u zv hsk sc _, ↓reduceIte, pbsROMVerify, F.isElem_encode, hcan,
    Bool.and_self, runWith_norm, pmf_norm, hrec, hor, hver]

/-- Concrete word-interface static-info scheme with explicit key and signer-coin laws.
Verification validates canonical key-pair and signature wire framing, subgroup membership
`F.isElem (d, pk) && F.isElem (d, z)`, and canonical `< F.order d` binary scalar encodings
(`pbsSigCanonical`) before reconstructing commitments or querying the random oracle. -/
@[expose] noncomputable def pbsStaticInfoEncodedROMScheme (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)
  signCoins _ _ := coinsLaw
  sign skz msg := fun (u, s, dv) =>
    let (sk, z) := (Decoder.bits.pair Decoder.bits).decode skz
    let scW := F.toPbsSignerCoinsWord d ⟨u, s, dv⟩
    let cmW := F.pbsSignerCommitWord d z scW
    (fun eps =>
      let resp := F.pbsSignerRespondWord d sk (List.ofFn eps) scW
      encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩) <$>
      OracleComp.query (encPbsHashInput (cmW, z, msg))
  verify pkz msg sigWord :=
    let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
    let sigW := decoderPbsSignatureWord.decode sigWord
    if (encPbsKeyPairWord (pk, z) == pkz) && (encPbsSignatureWord sigW == sigWord) &&
        F.isElem (d, pk) && F.isElem (d, z) && F.pbsSigCanonical d sigW then
      let cmW := F.pbsReconCommitWord d pk z sigW
      (fun eps => F.pbsVerifyWord d sigW (List.ofFn eps)) <$>
        OracleComp.query (encPbsHashInput (cmW, z, msg))
    else
      pure false

/-- **The Abe-Okamoto static-info signature scheme in the ROM** with native `sampleExp` keygen,
public tag generation, and signer randomness (`3` exponent draws per signature). -/
@[expose] noncomputable def pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) :=
  F.pbsStaticInfoEncodedROMScheme d m (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
    ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
      (ofBits sc.u, ofBits sc.s, ofBits sc.d))

private theorem pbsStaticInfoEncodedROMScheme_sign_eq {d : F.Desc} {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    (x : ZMod (F.order d)) (pk zv : F.Carrier d) (msg : List Bool)
    (p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :
    (F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).sign
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)) msg p =
      (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        (F.pbsWordROMScheme d hm).sign (.inl x, (pk, zv)) msg
          ((zv, signerCommit (F.generator d) zv ⟨p.1, p.2.1, p.2.2⟩), ⟨p.1, p.2.1, p.2.2⟩) := by
  rcases p with ⟨u, s, dv⟩
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, pbsSignerCommitWord_encode,
    decodePbsSignerCoins_toWord, Functor.map_map]
  refine congrArg (· <$> _) (funext fun eps => congrArg encPbsSignatureWord ?_)
  apply PbsSignatureWord.ext <;>
    simp [pbsSignerRespondWord, toPbsSignerCoinsWord, toPbsSignatureWord, encScalar, encNat_apply,
      ofBits_bits, ← ZMod.val_natCast, Nat.cast_sub (ZMod.val_lt _).le, signerRespond,
      sub_eq_add_neg,
      show F.challengeEmbedding d hm eps = (ofBits (List.ofFn eps) : ZMod (F.order d)) from rfl]

private theorem runWith_pbsStaticInfoEncodedROMScheme_verify_bind {d : F.Desc} {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    (pk zv : F.Carrier d) (msg rawSig : List Bool)
    (cache : List (List Bool × BitString m)) (cont : Bool → PMF Bool) :
    (runWith (oracle (BitString m))
      ((F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).verify
        (encPbsKeyPairWord (F.encode d pk, F.encode d zv)) msg rawSig) cache).bind
        (fun v => cont v.1) =
      (runWith (oracle (BitString m))
        ((F.pbsWordROMScheme d hm).verify (pk, zv) msg
          ((zv, reconCommit (F.generator d) pk zv
              (F.decodePbsSignature d (decodeCanonicalPbsSignatureWord rawSig))),
            decodeCanonicalPbsSignatureWord rawSig)) cache).bind
        (fun v => cont v.1) := by
  have hcanEq := F.pbsSigCanonical_decodeCanonicalPbsSignatureWord d rawSig
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, beq_self_eq_true, F.isElem_encode, Bool.true_and,
    Bool.and_true]
  by_cases hok :
      ((encPbsSignatureWord (decoderPbsSignatureWord.decode rawSig) == rawSig) &&
        F.pbsSigCanonical d (decoderPbsSignatureWord.decode rawSig)) = true
  · obtain ⟨hframe, hsig⟩ := Bool.and_eq_true_iff.mp hok
    have hdec : decodeCanonicalPbsSignatureWord rawSig = decoderPbsSignatureWord.decode rawSig := by
      simp only [decodeCanonicalPbsSignatureWord, hframe, ↓reduceIte]
    simp only [hok, ↓reduceIte, hdec, F.pbsReconCommitWord_encode]
    refine congrArg (fun p => (runWith (oracle (BitString m)) p cache).bind fun v => cont v.1)
      (congrArg (· <$> _) (funext fun eps => ?_))
    rw [Bool.eq_iff_iff, F.pbsVerifyWord_eq_true_iff]
    simp [hsig,
      show F.challengeEmbedding d hm eps = (ofBits (List.ofFn eps) : ZMod (F.order d)) from rfl]
  · have hokF :
        ((encPbsSignatureWord (decoderPbsSignatureWord.decode rawSig) == rawSig) &&
          F.pbsSigCanonical d (decoderPbsSignatureWord.decode rawSig)) = false :=
      Bool.eq_false_iff.mpr hok
    rw [hokF] at hcanEq ⊢
    simp [hcanEq, runWith_norm, pmf_norm]

private theorem runWith_pbsDecodedForger (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    (x : ZMod (F.order d)) (pk zv pk₀ zv₀ : F.Carrier d) (coins : A.Coins)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    runWith (handler (F.pbsWordROMScheme d hm) (.inl x, (pk, zv)))
      ((F.pbsDecodedForger d A).forge (pk₀, zv₀) coins) state =
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))))
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)))
        (A.forge (encPbsKeyPairWord (F.encode d pk₀, F.encode d zv₀)) coins) state).map
          (Prod.map (Prod.map id (fun raw =>
            let sigW := decodeCanonicalPbsSignatureWord raw
            ((zv₀, reconCommit (F.generator d) pk₀ zv₀ (F.decodePbsSignature d sigW)), sigW)))
            id) := by
  simp only [pbsDecodedForger, runWith_map]
  congr 1
  rw [← OracleComp.substitute_eq_interpret, OracleComp.runWith_substitute]
  congr 2 with q : 1
  cases q with
  | inl msg =>
    funext st
    simp only [sumHandler, runWith_norm, handler, StateT.run, pmf_norm]
    refine (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun sc => ?_))
    rw [F.pbsStaticInfoEncodedROMScheme_sign_eq hm keyLaw _ x pk zv msg sc,
      OracleComp.interpret_map]
    simp only [Functor.map, StateT.map, pmf_norm]
    rfl
  | inr word => simp [sumHandler, handler]

/-- Exact equality of ideal static-info EUF-CMA game and `pbsWordROMScheme` EUF-CMA game. -/
private theorem eufCmaGame_pbsStaticInfoEncodedROMScheme_eq (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    eufCmaGame (F.pbsStaticInfoEncodedROMScheme d m
      (F.toPrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))) A =
      eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A) := by
  unfold eufCmaGame
  conv_lhs =>
    arg 1
    simp only [pbsStaticInfoEncodedROMScheme, PrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen,
      schnorrIdealKeyGen]
  conv_rhs =>
    arg 1
    simp only [pbsWordROMScheme, fiatShamir, pbsIdealWitnessKeyGen]
  simp only [pmf_norm, ← OracleComp.runWith_eq_run_interpret]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun α =>
    congrArg (PMF.bind _) (funext fun coins => ?_)))
  rw [F.runWith_pbsDecodedForger d hm (F.toPrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen d) A x
    (x • F.generator d) (α • F.generator d) (x • F.generator d) (α • F.generator d) coins ([], []),
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  dsimp only [Function.comp_def, Prod.map, id_eq]
  exact F.runWith_pbsStaticInfoEncodedROMScheme_verify_bind hm _ _ _ _ out.1.1 out.1.2 out.2.1
    (fun b => PMF.pure (b && !@List.contains (List Bool) instBEqOfDecidableEq out.2.2 out.1.1))

/-- Adaptive signing pays `3 / 2 ^ n` sampler error per signing call, retaining cache and log. -/
private theorem closeTo_runWith_pbsStaticInfoEncodedROMScheme (n : ℕ) (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
          (ofBits sc.u, ofBits sc.s, ofBits sc.d))) sk) program state)
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))) sk)
        program state)
      (Qs * (3 / 2 ^ n : ℝ≥0)) := by
  refine Cslib.OracleComp.IsCostBounded.closeTo_runWith h (fun q st => ?_) state
  rcases q with msg | word
  · have hcoins := (F.closeTo_pbsSampleSignerCoins n d).symm.map fun w : PbsSignerCoinsWord =>
      ((ofBits w.u : ZMod (F.order d)), (ofBits w.s : ZMod (F.order d)),
        (ofBits w.d : ZMod (F.order d)))
    simp only [PMF.map_comp, Function.comp_def, toPbsSignerCoinsWord, encScalar, encNat_apply,
      Function.Embedding.coeFn_mk, ofBits_bits, ZMod.natCast_zmod_val, PMF.map_id'] at hcoins
    simpa only [signingCost, Nat.cast_one, one_mul, handler, pbsStaticInfoEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, OracleComp.runWith_eq_run_interpret] using
      hcoins.bind_left fun sc => (runWith (oracle (BitString m))
        ((F.pbsStaticInfoEncodedROMScheme d m keyLaw (PMF.uniformOfFintype _)).sign sk msg sc)
          st.1).bind fun signed => PMF.pure (signed.1, (signed.2, msg :: st.2))
  · simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using CloseTo.refl _

/-- Statistical distance between `pbsStaticInfoNativeROMScheme` and canonical `pbsWordROMScheme`. -/
theorem closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.pbsStaticInfoNativeROMScheme n d m) A)
      (eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A))
      ((3 * Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  rw [pbsStaticInfoNativeROMScheme, ← F.eufCmaGame_pbsStaticInfoEncodedROMScheme_eq d hm A]
  simp only [eufCmaGame, pbsStaticInfoEncodedROMScheme, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ← OracleComp.runWith_eq_run_interpret]
  convert (F.toPrimeOrderGroupFamily.closeTo_pbsStaticInfoKeyGen n d).symm.bind
    (δ := Qs * (3 / 2 ^ n : ℝ≥0))
    fun keys _ => CloseTo.bind_right A.coins fun coins _ =>
      (F.closeTo_runWith_pbsStaticInfoEncodedROMScheme n d m
        (F.toPrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen d)
        keys.2 (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun f =>
        (runWith (oracle (BitString m)) ((F.pbsStaticInfoEncodedROMScheme d m
          (F.toPrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen d)
          (PMF.uniformOfFintype _)).verify keys.1 f.1.1 f.1.2)
          f.2.1).bind fun v => PMF.pure (v.1 && !@List.contains _ instBEqOfDecidableEq f.2.2 f.1.1)
    using 1
  · refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind · _) (congrArg (runWith · _ _) (funext fun q => by cases q <;> rfl))))
  · rfl
  · simp only [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ring)

/-- Transport an oracle-PPT native word forger against `pbsStaticInfoNativeROMScheme` to a
parameter-only query budget and `pbsWordROMScheme`. -/
theorem exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ) (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n))
          (eufCmaGame (F.pbsWordROMScheme (description n) (hwq n))
            (F.pbsDecodedForger (description n) A))
          ((3 * budget + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_pbsStaticInfoKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.pbsStaticInfoKeyGen n (description n))
      (program := program) (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))) hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n =>
    let ⟨hbudget, heq⟩ := hgame n (BitString (width n)) (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) rfl
    ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme n (description n)
      (hwq n) _ hbudget⟩⟩

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
