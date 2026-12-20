/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level Hess identity-based signatures over decodable pairing families

This module builds the word-level algorithms, polynomial-time and strict-PPT certificates,
verification equivalence, completeness, and fork key-extraction theorems for Florian Hess's
pairing-based identity-based signature scheme (`CslibFrontier.Crypto.Protocols.HessIBS`) over a
`DecodablePairingGroupFamily`.

In the `PairingGroupFamily` conventions, `P.G₀` plays the role of the identity-hash and signature
group (`G₁` in `Params`), `P.G₁` plays the role of the master-public-key group (`G₂` in `Params`),
and `P.GT` is the target group. Every description `d : P.G₀.Desc` yields fixed parameters
`toParams P d` whose pairing is left-nondegenerate at `g₂` (`leftNondegenerate_toParams`).
The Fiat–Shamir hash oracle `H₂` binds `(id, msg, r)` via `encodeHashPoint` (an identity-bound
variant of Hess's `h(m, r)` over an asymmetric Type-3 pairing with fixed `p₁ = g₀` and `sampleExp`
setup/nonce sampling) so that equal-index forks automatically share the target identity, message,
and pairing commitment.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.toParams`: fixed `Params` induced by a pairing family and `d`.
* `Cslib.Crypto.Protocols.HessIBS.encodeSig`, `Cslib.Crypto.Protocols.HessIBS.decodeSig`,
  `Cslib.Crypto.Protocols.HessIBS.isValidSig`, `Cslib.Crypto.Protocols.HessIBS.encodeHashPoint`:
  canonical word codecs for Hess signatures `(u, v) ∈ G₀ × ZMod q` and hash inputs `(id, msg, r)`.
* `Cslib.Crypto.Protocols.HessIBS.hessSetupWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessRecoverCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord`:
  word-level master setup, key extraction, signing, verification, and fork extraction.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.isPPTOn_hessSetupWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessExtractWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessRecoverCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessVerifyCheckWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessExtractKeyWord`:
  uniform strict-PPT and polynomial-time certificates for every word-level algorithm.
* `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_iff_verify`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord_of_fork`:
  word-level verification equivalence, completeness, and fork key recovery.

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected Areas in
  Cryptography (SAC 2002), LNCS 2595, 2003. No `references.bib` or `register_result` entry is
  added here (primary-source bibliography and registry verification remain open under `#5293` and
  `#640`).
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Bridge to `Params` and compound encodings -/

/-- Fixed Hess IBS `Params` induced by a `PairingGroupFamily` `P` and description `d`, mapping
`P.G₀` to `G₁`, `P.G₁` to `G₂`, and `P.GT` to `GT`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  p₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- The pairing of `toParams P d` is left-nondegenerate at `g₂`. -/
theorem leftNondegenerate_toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ x : P.G₀.Carrier d, (toParams P d).pair x (toParams P d).g₂ = 0 → x = 0 :=
  fun _ hx => P.pair_right_generator_injective d (by simpa [toParams] using hx)

/-- In `toParams P d`, commitment `commit k` equals `k • P.GT.generator d`. -/
@[simp] theorem toParams_commit (P : PairingGroupFamily) (d : P.G₀.Desc)
    (k : ZMod (P.G₀.order d)) :
    (toParams P d).commit k = k • P.GT.generator d := by
  change k • P.pair d (P.G₀.generator d) (P.G₁.generator d) = k • P.GT.generator d
  rw [P.pair_generator d]

/-- Canonical framing of a pair of bitstrings. -/
abbrev encWordPair : List Bool × List Bool ↪ List Bool :=
  encProd encBits encBits

/-- Canonical framing of a triple of bitstrings. -/
abbrev encWordTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits encWordPair

/-- Encoding of `(d, w)` for a group description and bitstring. -/
abbrev encDescWord (P : PairingGroupFamily) : P.G₀.Desc × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc encBits

/-- Encoding of `(d, k)` for a group description and binary natural number. -/
abbrev encDescNat (P : PairingGroupFamily) : P.G₀.Desc × ℕ ↪ List Bool :=
  encProd P.G₀.encDesc encNat

/-- Encoding of `(d, w₁, w₂)` for a group description and pair of bitstrings. -/
abbrev encDescWordPair (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc encWordPair

/-- Encoding of `(d, sk, k, v)` for word-level signing core inputs. -/
abbrev encDescWordNatWord (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × ℕ × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encNat encBits))

/-- Encoding of `(d, w₁, w₂, w₃, w₄)` for four-word operations over a group description. -/
abbrev encDescFourWords (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits encWordPair))

/-- Total pair decoder for framing pairs of bitstrings. -/
@[expose] def hessPairDecoder : Decoder encWordPair :=
  Decoder.bits.pair Decoder.bits

/-- Total triple decoder for `(id, msg, sig)` bitstring triples. -/
@[expose] def hessTripleDecoder : Decoder encWordTriple :=
  Decoder.bits.pair hessPairDecoder

private theorem encScalar_eq_mod_bits (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    P.G₀.encScalar d (k : ZMod (P.G₀.order d)) = (k % P.G₀.order d).bits := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ZMod.val_natCast]

private theorem ofBits_encScalar (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    ofBits (P.G₀.encScalar d v) = v.val := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits]

private theorem ofBits_encScalar_cast (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    (ofBits (P.G₀.encScalar d v) : ZMod (P.G₀.order d)) = v := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [ofBits_encScalar, ZMod.natCast_zmod_val]

/-! ### Canonical signature and hash-point encodings -/

/-- Canonical word encoding of a Hess IBS signature `(u, v) ∈ G₀ × ZMod q`. -/
@[expose] def encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) : List Bool :=
  encWordPair (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v)

/-- Canonical framing of a Fiat–Shamir hash query `(id, msg, rWord)` for `H₂`. -/
@[expose] def encodeHashPoint (id msg rWord : List Bool) : List Bool :=
  encWordTriple (id, msg, rWord)

/-- `encodeHashPoint` is injective in `(id, msg, rWord)`. -/
theorem encodeHashPoint_injective :
    Function.Injective fun ((id, msg, rWord) : List Bool × List Bool × List Bool) =>
      encodeHashPoint id msg rWord :=
  encWordTriple.injective

/-- Equality of `encodeHashPoint` values reduces to componentwise equality. -/
theorem encodeHashPoint_eq_iff {id₁ msg₁ r₁ id₂ msg₂ r₂ : List Bool} :
    encodeHashPoint id₁ msg₁ r₁ = encodeHashPoint id₂ msg₂ r₂ ↔
      id₁ = id₂ ∧ msg₁ = msg₂ ∧ r₁ = r₂ := by
  simpa only [Prod.mk.injEq] using
    encodeHashPoint_injective.eq_iff (a := (id₁, msg₁, r₁)) (b := (id₂, msg₂, r₂))

/-- Decoding a canonically encoded Hess signature recovers its `(u, v)` word pair. -/
theorem hessPairDecoder_decode_encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) :
    hessPairDecoder.decode (encodeSig P d sig) =
      (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v) :=
  hessPairDecoder.decode_enc _

/-- `encodeSig` is injective on `Signature (P.G₀.Carrier d) (P.G₀.order d)`. -/
theorem encodeSig_injective (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Function.Injective (encodeSig P d) := by
  intro s₁ s₂ h
  have hp := encWordPair.injective h
  exact Signature.ext (P.G₀.encode_injective d (congrArg Prod.fst hp))
    ((P.G₀.encScalar d).injective (congrArg Prod.snd hp))

/-- Canonical decoder for a word-level Hess IBS signature `(u, v)`. Rejects non-canonical outer
pair framings, non-canonical `G₀` elements, and non-canonical scalar encodings. -/
@[expose] def decodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : Option (Signature (P.G₀.Carrier d) (P.G₀.order d)) :=
  let uv := hessPairDecoder.decode w
  if w == encWordPair uv then
    match P.decode₀ d uv.1 with
    | some u =>
      let v : ZMod (P.G₀.order d) := (ofBits uv.2 : ZMod (P.G₀.order d))
      if uv.2 == P.G₀.encScalar d v then some ⟨u, v⟩ else none
    | none => none
  else none

/-- Boolean polynomial-time recognizer for canonical word-level Hess IBS signatures. -/
@[expose] def isValidSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : Bool :=
  let uv := hessPairDecoder.decode w
  (w == encWordPair uv) && P.isElem₀ (d, uv.1) &&
    (uv.2 == (ofBits uv.2 % P.G₀.order d).bits)

/-- Decoding a canonically encoded Hess signature recovers it. -/
@[simp] theorem decodeSig_encodeSig (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) :
    decodeSig P d (encodeSig P.toPairingGroupFamily d sig) = some sig := by
  simp only [decodeSig, encodeSig, hessPairDecoder.decode_enc, beq_self_eq_true, ↓reduceIte,
    P.decode₀_encode, ofBits_encScalar_cast]

/-- `decodeSig` succeeds only on canonical encodings. -/
theorem encodeSig_eq_of_decodeSig_eq_some {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} {sig : Signature (P.G₀.Carrier d) (P.G₀.order d)}
    (h : decodeSig P d w = some sig) :
    w = encodeSig P.toPairingGroupFamily d sig := by
  simp only [decodeSig] at h
  split_ifs at h with hframe hsc
  · cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 with
    | none => simp only [hdec, reduceCtorEq] at h
    | some u =>
      simp only [hdec, Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp hframe).trans
        (congrArg encWordPair (Prod.ext (P.encode_eq_of_decode₀_eq_some hdec) (beq_iff_eq.mp hsc)))
  · cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 <;> simp only [hdec, reduceCtorEq] at h

/-- `isValidSig` agrees exactly with `(decodeSig P d w).isSome`. -/
theorem isValidSig_iff_decodeSig_isSome (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) :
    isValidSig P d w = (decodeSig P d w).isSome := by
  simp only [isValidSig, decodeSig, ← encScalar_eq_mod_bits P.toPairingGroupFamily d,
    DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
    DecodablePairingGroupFamily.toDecodableG₀]
  cases hframe : (w == encWordPair (hessPairDecoder.decode w)) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.isSome_none]
  | true =>
    cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 with
    | none => simp only [↓reduceIte, Option.isSome_none, Bool.and_false, Bool.false_and]
    | some u =>
      cases hsc : ((hessPairDecoder.decode w).2 ==
          P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d))) <;>
        simp only [↓reduceIte, Bool.false_eq_true, Option.isSome_some, Option.isSome_none,
          Bool.and_true, Bool.and_false]

/-- Canonical Hess signature validity is computable in polynomial time. -/
theorem computableInPolyTime_isValidSig (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isValidSig P p.1 p.2)
      (encDescWord P.toPairingGroupFamily) encBool := by
  have _ := P.computableInPolyTime_isElem₀
  have _ := P.G₀.computableInPolyTime_order
  have _ := hessPairDecoder.computableInPolyTime
  realize_ppt [isValidSig, encDescWord]

/-! ### Word-level Hess IBS algorithms and efficiency certificates -/

/-- Word-level master key generation `(mpkWord, mskWord)` using `P.G₁.toFamily.schnorrSigKeyGen`,
matching `P.blsNativeROMScheme`'s key generator. -/
@[expose] noncomputable def hessSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) :=
  P.G₁.toFamily.schnorrSigKeyGen n d

/-- `hessSetupWord` is uniformly strict PPT in `(1^n, d)`. -/
theorem isPPTOn_hessSetupWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encWordPair
      (fun p : ℕ × P.G₀.Desc => hessSetupWord P p.1 p.2) :=
  P.G₁.toFamily.isPPTOn_schnorrSigKeyGen

/-- `hessSetupWord` is within `1 / 2 ^ n` statistical distance of ideal uniform master key
generation `(P.G₁.encode d (s • g₁), P.G₀.encScalar d s)`. -/
theorem closeTo_hessSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo
      (ProbComp.eval (hessSetupWord P n d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun s =>
        (P.G₁.encode d (s • P.G₁.generator d), P.G₀.encScalar d s))
      (1 / 2 ^ n : ℝ≥0) := by
  simpa only [hessSetupWord, PrimeOrderGroupFamily.schnorrIdealKeyGen,
    PrimeOrderGroupFamily.Companion.toFamily, PrimeOrderGroupFamily.encScalar] using
    (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm

/-- Word-level identity key extraction: given master secret word `mskWord` and identity hash point
word `qidWord`, returns `s • qid` encoded in `G₀`. -/
@[expose] def hessExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mskWord qidWord : List Bool) : List Bool :=
  P.G₀.smul (d, ofBits mskWord, qidWord)

/-- `hessExtractWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessExtractWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool =>
        hessExtractWord P p.1 p.2.1 p.2.2)
      (encDescWordPair P) encBits := by
  have _ := P.G₀.computableInPolyTime_smul
  realize_ppt [hessExtractWord, encDescWordPair, encWordPair]

/-- On canonical inputs, `hessExtractWord` computes `P.G₀.encode d (s • qid)`. -/
theorem hessExtractWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) :
    hessExtractWord P d (P.G₀.encScalar d s) (P.G₀.encode d qid) =
      P.G₀.encode d (s • qid) := by
  simp only [hessExtractWord, P.G₀.smul_encode, ofBits_encScalar_cast]

/-- Word-level pairing commitment `k • g_T` encoded in `GT`. -/
@[expose] def hessCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) : List Bool :=
  P.GT.smul (d, k, P.GT.encode d (P.GT.generator d))

/-- `hessCommitWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => hessCommitWord P p.1 p.2)
      (encDescNat P) encBits := by
  have _ := P.GT.computableInPolyTime_smul
  have _ := P.GT.computableInPolyTime_generator
  realize_ppt [hessCommitWord, encDescNat]

/-- `hessCommitWord` computes `P.GT.encode d ((toParams P d).commit k)`. -/
theorem hessCommitWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    hessCommitWord P d k = P.GT.encode d ((toParams P d).commit (k : ZMod (P.G₀.order d))) := by
  simp only [hessCommitWord, P.GT.smul_encode, toParams_commit]

/-- Word-level signing core: given extracted secret word `skWord`, nonce `k`, and Fiat–Shamir
challenge word `vWord`, returns `encWordPair (v • sk + k • g₀, vWord)`. -/
@[expose] def hessSignCoreWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skWord : List Bool) (k : ℕ) (vWord : List Bool) : List Bool :=
  let vSk := P.G₀.smul (d, ofBits vWord, skWord)
  let kG₀ := P.G₀.smul (d, k, P.G₀.encode d (P.G₀.generator d))
  encWordPair (P.G₀.add (d, vSk, kG₀), vWord)

/-- `hessSignCoreWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessSignCoreWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool =>
        hessSignCoreWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encDescWordNatWord P) encBits := by
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_generator
  realize_ppt [hessSignCoreWord, encDescWordNatWord]

/-- On canonical inputs, `hessSignCoreWord` matches `encodeSig` of `Params.sign`. -/
theorem hessSignCoreWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : P.G₀.Carrier d) (k : ℕ) (v : ZMod (P.G₀.order d)) :
    hessSignCoreWord P d (P.G₀.encode d sk) k (P.G₀.encScalar d v) =
      encodeSig P d ⟨v • sk + (k : ZMod (P.G₀.order d)) • P.G₀.generator d, v⟩ := by
  simp only [hessSignCoreWord, encodeSig, P.G₀.smul_encode, P.G₀.add_encode, ofBits_encScalar_cast]

/-- Word-level pairing commitment recovery `e(u, g₂) - v • e(qid, mpk)` encoded in `GT`. -/
@[expose] def hessRecoverCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mpkWord qidWord uWord vWord : List Bool) : List Bool :=
  let e₁ := P.pairEncoded (d, uWord, P.G₁.encode d (P.G₁.generator d))
  let e₂ := P.pairEncoded (d, qidWord, mpkWord)
  let negV := P.G₀.order d - ofBits vWord % P.G₀.order d
  P.GT.add (d, e₁, P.GT.smul (d, negV, e₂))

/-- `hessRecoverCommitWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessRecoverCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        hessRecoverCommitWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encDescFourWords P) encBits := by
  have _ := P.GT.computableInPolyTime_add
  have _ := P.GT.computableInPolyTime_smul
  have _ := P.computableInPolyTime_pairEncoded
  have _ := P.G₁.computableInPolyTime_generator
  have _ := P.G₀.computableInPolyTime_order
  realize_ppt [hessRecoverCommitWord, encDescFourWords, encWordPair]

/-- On canonical inputs, `hessRecoverCommitWord` computes
`P.GT.encode d (pair u g₂ - v • pair qid mpk)`. -/
theorem hessRecoverCommitWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mpk : P.G₁.Carrier d) (qid u : P.G₀.Carrier d) (v : ZMod (P.G₀.order d)) :
    hessRecoverCommitWord P d (P.G₁.encode d mpk) (P.G₀.encode d qid)
        (P.G₀.encode d u) (P.G₀.encScalar d v) =
      P.GT.encode d ((toParams P d).pair u (toParams P d).g₂ -
        v • (toParams P d).pair qid mpk) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  simp only [hessRecoverCommitWord, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
    ZMod.natCast_sub_mod_eq_neg, ofBits_encScalar_cast, neg_smul, ← sub_eq_add_neg, toParams]

/-- Recovering the commitment from `u = v • (s • qid) + k • g₀` under `mpk = s • g₁` recovers
`k • g_T`. -/
theorem hessRecoverCommitWord_sign (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) (k v : ZMod (P.G₀.order d)) :
    hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid)
        (P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)) (P.G₀.encScalar d v) =
      P.GT.encode d (k • P.GT.generator d) := by
  simp only [hessRecoverCommitWord_encode, toParams, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, P.pair_generator d, smul_smul, add_sub_cancel_left]

/-- Word-level signature verification predicate given the signature word and expected `H₂`
challenge word: checks canonical pair framing, `G₀` membership of `u`, and challenge match. -/
@[expose] def hessVerifyCheckWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigWord h₂Word : List Bool) : Bool :=
  let uv := hessPairDecoder.decode sigWord
  (sigWord == encWordPair uv) && P.isElem₀ (d, uv.1) && (uv.2 == h₂Word)

/-- `hessVerifyCheckWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessVerifyCheckWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => hessVerifyCheckWord P p.1 p.2.1 p.2.2)
      (encDescWordPair P.toPairingGroupFamily) encBool := by
  have _ := P.computableInPolyTime_isElem₀
  have _ := hessPairDecoder.computableInPolyTime
  realize_ppt [hessVerifyCheckWord, encDescWordPair, encWordPair]

/-- Word-level fork key extraction `(v₁ - v₂)⁻¹ • (u₁ - u₂)` encoded in `G₀`. -/
@[expose] def hessExtractKeyWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁Word v₁Word u₂Word v₂Word : List Bool) : List Bool :=
  let q := P.G₀.order d
  let dv := (ofBits v₁Word % q + (q - ofBits v₂Word % q)) % q
  let inv := BinaryGcd.modInv dv q
  let du := P.G₀.add (d, u₁Word, P.G₀.smul (d, q - 1, u₂Word))
  P.G₀.smul (d, inv, du)

/-- `hessExtractKeyWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessExtractKeyWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        hessExtractKeyWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encDescFourWords P) encBits := by
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_order
  have _ : ComputableInPolyTime (fun x : ℕ × ℕ => BinaryGcd.modInv x.1 x.2)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_modInv' (by fun_prop) (by fun_prop)
  realize_ppt [hessExtractKeyWord, encDescFourWords, encWordPair]

/-- On canonical inputs with `v₁ ≠ v₂`, `hessExtractKeyWord` computes
`P.G₀.encode d (extractKey ⟨u₁, v₁⟩ ⟨u₂, v₂⟩)`. -/
theorem hessExtractKeyWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ u₂ : P.G₀.Carrier d) {v₁ v₂ : ZMod (P.G₀.order d)} (hv : v₁ ≠ v₂) :
    hessExtractKeyWord P d (P.G₀.encode d u₁) (P.G₀.encScalar d v₁)
        (P.G₀.encode d u₂) (P.G₀.encScalar d v₂) =
      P.G₀.encode d (extractKey ⟨u₁, v₁⟩ ⟨u₂, v₂⟩) := by
  have hprime := P.G₀.prime_order d
  have : NeZero (P.G₀.order d) := ⟨hprime.ne_zero⟩
  set dv := (ofBits (P.G₀.encScalar d v₁) % P.G₀.order d +
    (P.G₀.order d - ofBits (P.G₀.encScalar d v₂) % P.G₀.order d)) % P.G₀.order d
  have hdvCast : (dv : ZMod (P.G₀.order d)) = v₁ - v₂ := by
    simp only [dv, ZMod.natCast_mod, Nat.cast_add, ofBits_encScalar_cast,
      ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
  have hdvPos : 1 ≤ dv := Nat.pos_of_ne_zero fun h0 =>
    sub_ne_zero.mpr hv (by rw [← hdvCast, h0, Nat.cast_zero])
  have hinv : (BinaryGcd.modInv dv (P.G₀.order d) : ZMod (P.G₀.order d)) = (v₁ - v₂)⁻¹ :=
    hdvCast ▸ BinaryGcd.natCast_modInv_eq_inv_of_prime hprime hdvPos (Nat.mod_lt _ hprime.pos)
  simp only [hessExtractKeyWord, P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_self_sub_one,
    neg_smul, one_smul, ← sub_eq_add_neg, extractKey]
  change P.G₀.encode d ((BinaryGcd.modInv dv (P.G₀.order d) : ZMod (P.G₀.order d)) • (u₁ - u₂)) = _
  rw [hinv]

/-! ### Word-level verification equivalence, completeness, and fork extraction -/

/-- `hessVerifyCheckWord` on a canonically encoded signature reduces to challenge equality. -/
theorem hessVerifyCheckWord_encodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) (h₂Word : List Bool) :
    hessVerifyCheckWord P d (encodeSig P.toPairingGroupFamily d sig) h₂Word =
      (P.G₀.encScalar d sig.v == h₂Word) := by
  have he : P.isElem₀ (d, P.G₀.encode d sig.u) = true := P.toDecodableG₀.isElem_encode d sig.u
  simp only [hessVerifyCheckWord, encodeSig, hessPairDecoder.decode_enc, beq_self_eq_true, he,
    Bool.true_and]

private theorem hessVerifyCheckWord_eq_true_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigWord : List Bool) (v : ZMod (P.G₀.order d)) :
    hessVerifyCheckWord P d sigWord (P.G₀.encScalar d v) = true ↔
      ∃ u : P.G₀.Carrier d, sigWord = encodeSig P.toPairingGroupFamily d ⟨u, v⟩ := by
  constructor
  · intro hchk
    simp only [hessVerifyCheckWord, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨u, _, huEnc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hchk.1.2
    exact ⟨u, hchk.1.1.trans (congrArg encWordPair (Prod.ext huEnc.symm hchk.2))⟩
  · rintro ⟨u, rfl⟩
    simp only [hessVerifyCheckWord_encodeSig, beq_self_eq_true]

/-- Word-level verification against a hash function `H : (List Bool × List Bool) → GT → ZMod q`
is equivalent to decoding a canonical signature that satisfies `(toParams P d).Verify H`. -/
theorem hessVerifyCheckWord_iff_verify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (H : (List Bool × List Bool) → P.GT.Carrier d → ZMod (P.G₀.order d))
    (mpk : P.G₁.Carrier d) (qid : P.G₀.Carrier d) (id msg sigWord : List Bool) :
    (let uv := hessPairDecoder.decode sigWord
     let rWord := hessRecoverCommitWord P.toPairingGroupFamily d
       (P.G₁.encode d mpk) (P.G₀.encode d qid) uv.1 uv.2
     ∃ r : P.GT.Carrier d, rWord = P.GT.encode d r ∧
       hessVerifyCheckWord P d sigWord (P.G₀.encScalar d (H (id, msg) r)) = true) ↔
    ∃ sig : Signature (P.G₀.Carrier d) (P.G₀.order d),
      sigWord = encodeSig P.toPairingGroupFamily d sig ∧
      (toParams P.toPairingGroupFamily d).Verify H mpk qid (id, msg) sig := by
  constructor
  · rintro ⟨r, hr, hchk⟩
    obtain ⟨u, rfl⟩ := (hessVerifyCheckWord_eq_true_iff P d sigWord _).mp hchk
    simp only [hessPairDecoder_decode_encodeSig, hessRecoverCommitWord_encode] at hr
    exact ⟨⟨u, H (id, msg) r⟩, rfl, by simp [Params.Verify, P.GT.encode_injective d hr]⟩
  · rintro ⟨sig, rfl, hver⟩
    refine ⟨_, ?_, by rw [← hver]; simp only [hessVerifyCheckWord_encodeSig, beq_self_eq_true]⟩
    simp only [hessPairDecoder_decode_encodeSig, hessRecoverCommitWord_encode]

/-- **Word-level completeness**: for every master secret `s`, identity hash `qid`, message
`(id, msg)`, and nonce `k`, `hessSignCoreWord` produces a signature accepted by
`hessVerifyCheckWord` with recovered commitment `hessCommitWord P d k`. -/
theorem hessVerifyCheckWord_hessSignCoreWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (H : (List Bool × List Bool) → P.GT.Carrier d → ZMod (P.G₀.order d))
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) (id msg : List Bool) (k : ℕ) :
    let skWord := hessExtractWord P.toPairingGroupFamily d (P.G₀.encScalar d s) (P.G₀.encode d qid)
    let r := (toParams P.toPairingGroupFamily d).commit (k : ZMod (P.G₀.order d))
    let sigWord := hessSignCoreWord P.toPairingGroupFamily d skWord k
      (P.G₀.encScalar d (H (id, msg) r))
    let uv := hessPairDecoder.decode sigWord
    hessRecoverCommitWord P.toPairingGroupFamily d
        (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s))
        (P.G₀.encode d qid) uv.1 uv.2 =
      hessCommitWord P.toPairingGroupFamily d k ∧
    hessVerifyCheckWord P d sigWord (P.G₀.encScalar d (H (id, msg) r)) = true := by
  simp only [hessExtractWord_encode, hessSignCoreWord_encode, hessPairDecoder_decode_encodeSig,
    hessVerifyCheckWord_encodeSig, beq_self_eq_true, and_true, Params.mpk, hessCommitWord_eq,
    toParams_commit]
  exact hessRecoverCommitWord_sign P.toPairingGroupFamily d s qid _ _

/-- **Word-level fork key extraction**: given two valid word-level signatures recovering the same
commitment word under `mpk = s • g₁` and `qid` with distinct challenge scalars `v₁ ≠ v₂`,
`hessExtractKeyWord` recovers `P.G₀.encode d (s • qid)`. -/
theorem hessExtractKeyWord_of_fork (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d)
    {sig₁Word sig₂Word : List Bool} {v₁ v₂ : ZMod (P.G₀.order d)}
    (h₁ : hessVerifyCheckWord P d sig₁Word (P.G₀.encScalar d v₁) = true)
    (h₂ : hessVerifyCheckWord P d sig₂Word (P.G₀.encScalar d v₂) = true)
    (hcomm :
      hessRecoverCommitWord P.toPairingGroupFamily d
          (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s)) (P.G₀.encode d qid)
          (hessPairDecoder.decode sig₁Word).1 (hessPairDecoder.decode sig₁Word).2 =
      hessRecoverCommitWord P.toPairingGroupFamily d
          (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s)) (P.G₀.encode d qid)
          (hessPairDecoder.decode sig₂Word).1 (hessPairDecoder.decode sig₂Word).2)
    (hv : v₁ ≠ v₂) :
    hessExtractKeyWord P.toPairingGroupFamily d
        (hessPairDecoder.decode sig₁Word).1 (hessPairDecoder.decode sig₁Word).2
        (hessPairDecoder.decode sig₂Word).1 (hessPairDecoder.decode sig₂Word).2 =
      P.G₀.encode d (s • qid) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨u₁, rfl⟩ := (hessVerifyCheckWord_eq_true_iff P d sig₁Word v₁).mp h₁
  obtain ⟨u₂, rfl⟩ := (hessVerifyCheckWord_eq_true_iff P d sig₂Word v₂).mp h₂
  simp only [hessPairDecoder_decode_encodeSig, hessRecoverCommitWord_encode] at hcomm ⊢
  rw [hessExtractKeyWord_encode P.toPairingGroupFamily d u₁ u₂ hv,
    (toParams P.toPairingGroupFamily d).extractKey_of_fork
      (leftNondegenerate_toParams P.toPairingGroupFamily d) s qid ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
      (P.GT.encode_injective d hcomm) hv]

end Cslib.Crypto.Protocols.HessIBS
