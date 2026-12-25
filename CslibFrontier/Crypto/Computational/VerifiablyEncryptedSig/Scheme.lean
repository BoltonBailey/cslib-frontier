/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level BGLS verifiably encrypted signatures over decodable pairing families

This module builds the word-level algorithms, polynomial-time and strict-PPT certificates,
soundness, completeness, universal adjudication soundness, uniqueness, and statistical
re-randomization hiding for the asymmetric BGLS verifiably encrypted signature scheme
(`CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig`) over a
`BiDecodablePairingGroupFamily` (using `DecodablePairingGroupFamily` for the `G₀`-only VES codecs
and `BiDecodablePairingGroupFamily` for `vesVerifyWord`, which validates canonical `G₁`
membership and non-identity of `(pkS, pkA₂)` as well as canonical `G₀` membership of `h`).

In the `PairingGroupFamily` conventions, `P.G₀` plays the role of the signature/digest/blinding
group (`G₁` in `Params`), `P.G₁` plays the role of the verification-key group (`G₂` in `Params`),
and `P.GT` is the target group. Every description `d : P.G₀.Desc` yields fixed parameters
`toParams P d` satisfying `Params.LeftNondegenerate` (`leftNondegenerate_toParams`).

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.toParams`: fixed `Params` induced by a pairing family and
  group description `d`.
* `Cslib.Crypto.VerifiablyEncryptedSig.encodeVES`, `decodeVES`, `isValidVES`:
  canonical word codecs for VES pairs `(ω, μ) ∈ G₀ × G₀`.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesAdjKeyGenWord`: word-level adjudicator key generation.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesCreateWord`, `vesVerifyWord`,
  `vesReRandWord`, `vesAdjudicateWord`: word-level VES creation, verification,
  re-randomization, and adjudication algorithms (with accompanying `IsPPTOn` and
  `ComputableInPolyTime` certificates).

## Main results

* `vesVerifyWord_eq_true_iff`, `vesVerifyWord_iff_verifyVES`: raw-word and canonical
  characterizations of `vesVerifyWord`.
* `vesVerifyWord_vesCreateWord`: word-level completeness of `vesCreateWord` for nonzero keys.
* `vesVerifyWord_vesReRandWord`, `vesAdjudicateWord_vesReRandWord`: public re-randomization
  preserves validity and adjudication.
* `blsVerify_vesAdjudicateWord_of_vesVerifyWord`, `vesAdjudicateWord_eq_blsSign_of_vesVerifyWord`:
  universal word-level adjudication soundness and uniqueness.
* `closeTo_vesReRandWord_vesCreateWord`: `(2 : ℝ≥0∞) / 2 ^ n` statistical re-randomization hiding
  for every valid word-level VES.

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003.
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Bridge to `Params` and compound encodings -/

/-- Fixed BGLS `Params` induced by a `PairingGroupFamily` `P` and description `d`, mapping `P.G₀`
to the signature/blinding group and `P.G₁` to the verification-key group. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) where
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Every `PairingGroupFamily` description satisfies `Params.LeftNondegenerate`. -/
theorem leftNondegenerate_toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (toParams P d).LeftNondegenerate := fun x hx =>
  P.pair_right_generator_injective d (by simpa only [toParams, map_zero, LinearMap.zero_apply]
    using hx)

/-- Total decoder for framed bit-string pairs `(w₁, w₂)`. -/
@[expose] def vesPairDecoder : Decoder (encProd encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Framed encoding of a word-level `(w₁, w₂)` pair (`encProd` length-frames `w₁`). -/
abbrev encWordPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Framed encoding of `(1ⁿ, d)` for key generation (`encProd` length-frames `1ⁿ`). -/
abbrev encVESKeyGenInput (P : PairingGroupFamily) : (ℕ × P.G₀.Desc) ↪ List Bool :=
  encProd encUnary P.G₀.encDesc

/-- Framed encoding of `((pkA₁, pkA₂), skA)` returned by `vesAdjKeyGenWord` (`encProd`
length-frames every component except the last). -/
abbrev encVESAdjKeyPair : ((List Bool × List Bool) × List Bool) ↪ List Bool :=
  encProd encWordPair encBits

/-- Framed encoding of `(1ⁿ, d, skS, pkA₁, h)` for `vesCreateWord` (`encProd` length-frames every
component except the last). -/
abbrev encVESCreateInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits encWordPair))

/-- Framed encoding of `(d, pkS, pkA₂, h, ves)` for `vesVerifyWord` (`encProd` length-frames every
component except the last). -/
abbrev encVESVerifyInput (P : PairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits encWordPair))

/-- Framed encoding of `(1ⁿ, d, pkA₁, ves)` for `vesReRandWord` (`encProd` length-frames every
component except the last). -/
abbrev encVESReRandInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc encWordPair)

/-! ### Canonical word codecs for VES pairs -/

/-- Canonical word encoding of a typed VES pair `⟨ω, μ⟩ ∈ G₀ × G₀`. -/
@[expose] def encodeVES (P : PairingGroupFamily) (d : P.G₀.Desc) (v : VES (P.G₀.Carrier d)) :
    List Bool :=
  encWordPair (P.G₀.encode d v.omega, P.G₀.encode d v.mu)

/-- Canonical decoder for a word-encoded VES pair: checks exact pair framing and `P.decode₀` on
both components. -/
@[expose] def decodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    Option (VES (P.G₀.Carrier d)) :=
  let p := vesPairDecoder.decode w
  if encWordPair p = w then
    match P.decode₀ d p.1, P.decode₀ d p.2 with
    | some ω, some μ => some ⟨ω, μ⟩
    | _, _ => none
  else none

/-- Boolean canonical validity test for a word-encoded VES pair. -/
@[expose] def isValidVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) : Bool :=
  let p := vesPairDecoder.decode w
  decide (encWordPair p = w) && P.isElem₀ (d, p.1) && P.isElem₀ (d, p.2)

/-- Decoding an encoded VES recovers the original value. -/
@[simp] theorem decodeVES_encodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (v : VES (P.G₀.Carrier d)) :
    decodeVES P d (encodeVES P.toPairingGroupFamily d v) = some v := by
  simp only [decodeVES, encodeVES, vesPairDecoder, Decoder.decode_enc, ↓reduceIte,
    P.decode₀_encode]

/-- A word that decodes to `some v` equals `encodeVES P d v`. -/
theorem encodeVES_eq_of_decodeVES_eq_some (P : DecodablePairingGroupFamily) {d : P.G₀.Desc}
    {w : List Bool} {v : VES (P.G₀.Carrier d)} (h : decodeVES P d w = some v) :
    w = encodeVES P.toPairingGroupFamily d v := by
  unfold decodeVES at h
  dsimp only at h
  split_ifs at h with hframe
  · cases h1 : P.decode₀ d (vesPairDecoder.decode w).1 with
    | none => simp [h1] at h
    | some ω =>
      cases h2 : P.decode₀ d (vesPairDecoder.decode w).2 with
      | none => simp [h1, h2] at h
      | some μ =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hw1 := P.encode_eq_of_decode₀_eq_some h1
        have hw2 := P.encode_eq_of_decode₀_eq_some h2
        rw [← hframe, encodeVES, ← hw1, ← hw2]

/-- `isValidVES` is true iff `decodeVES` returns `some _`. -/
theorem isValidVES_eq_isSome_decodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) :
    isValidVES P d w = (decodeVES P d w).isSome := by
  unfold isValidVES decodeVES DecodablePairingGroupFamily.isElem₀
    DecodablePrimeOrderGroupFamily.isElem DecodablePairingGroupFamily.toDecodableG₀
  dsimp only
  by_cases hframe : encWordPair (vesPairDecoder.decode w) = w
  · simp only [hframe, decide_true, Bool.true_and, ↓reduceIte]
    cases P.decode₀ d (vesPairDecoder.decode w).1 <;>
      cases P.decode₀ d (vesPairDecoder.decode w).2 <;> rfl
  · simp only [hframe, decide_false, Bool.false_and, ↓reduceIte, Option.isSome_none]

/-- Every canonical encoded VES passes `isValidVES`. -/
@[simp] theorem isValidVES_encodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (v : VES (P.G₀.Carrier d)) :
    isValidVES P d (encodeVES P.toPairingGroupFamily d v) = true := by
  rw [isValidVES_eq_isSome_decodeVES, decodeVES_encodeVES]; rfl

/-- `isValidVES` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_isValidVES (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isValidVES P p.1 p.2)
      (encProd P.G₀.encDesc encBits) encBool := by
  have _ : ComputableInPolyTime encWordPair (encProd encBits encBits) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [isValidVES]

/-! ### Word-level adjudicator key generation -/

/-- Ideal word-level adjudicator key distribution for uniform `skA : ZMod (P.G₀.order d)`. -/
@[expose] noncomputable def vesAdjIdealKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) :
    PMF ((List Bool × List Bool) × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun skA =>
    ((P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d)),
      P.G₀.encScalar d skA)

/-- Word-level adjudicator key generation: samples `skA ← P.G₀.sampleExp n d` and outputs the
matched public-key pair `(skA • g₀, skA • g₁)` together with `(skA % q).bits`. -/
@[expose] noncomputable def vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ((List Bool × List Bool) × List Bool) := do
  let skA ← P.G₀.sampleExp n d
  return ((P.G₀.smul (d, skA, P.G₀.encode d (P.G₀.generator d)),
    P.G₁.smul (d, skA, P.G₁.encode d (P.G₁.generator d))), (skA % P.G₀.order d).bits)

/-- Output distribution of `vesAdjKeyGenWord`. -/
theorem eval_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp.eval (vesAdjKeyGenWord P n d) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun skA => ((P.G₀.encode d (skA • P.G₀.generator d),
          P.G₁.encode d (skA • P.G₁.generator d)), P.G₀.encScalar d skA) := by
  rw [vesAdjKeyGenWord, ProbComp.eval_bind, PMF.map_comp]
  simp only [ProbComp.eval_pure, P.G₀.smul_encode, P.G₁.smul_encode,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply]
  rw [← PMF.bind_pure_comp]
  congr 1 with s : 1
  simp only [Function.comp_apply, ZMod.val_natCast]

/-- Word-level adjudicator key generation is within `1 / 2 ^ n` of `vesAdjIdealKeyGen`. -/
theorem closeTo_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (vesAdjIdealKeyGen P d) (ProbComp.eval (vesAdjKeyGenWord P n d)) (1 / 2 ^ n : ℝ≥0) := by
  rw [vesAdjIdealKeyGen, eval_vesAdjKeyGenWord]
  exact (P.G₀.closeTo_uniform_sampleExp n d).map _

/-- Word-level adjudicator key generation is uniform strict PPT. -/
theorem isPPTOn_vesAdjKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encVESKeyGenInput P) encVESAdjKeyPair (fun x => vesAdjKeyGenWord P x.1 x.2) := by
  realize_ppt [vesAdjKeyGenWord]

/-! ### Word-level VES creation, verification, re-randomization, and adjudication -/

/-- Word-level VES creation on an encoded hash digest `hWord`: samples `r ← P.G₀.sampleExp n d`
and returns `encWordPair (skS • h + r • pkA₁, r • g₀)`. -/
@[expose] noncomputable def vesCreateWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skSWord pkA₁Word hWord : List Bool) : ProbComp (List Bool) := do
  let r ← P.G₀.sampleExp n d
  let ω := P.G₀.add (d, P.G₀.smul (d, ofBits skSWord, hWord), P.G₀.smul (d, r, pkA₁Word))
  let μ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
  return encWordPair (ω, μ)

/-- Word-level VES creation is uniform strict PPT. -/
theorem isPPTOn_vesCreateWord (P : PairingGroupFamily) :
    IsPPTOn (encVESCreateInput P) encBits
      (fun x => vesCreateWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  realize_ppt [vesCreateWord]

/-- Word-level VES verification on an encoded digest `hWord` over a
`BiDecodablePairingGroupFamily`: validates canonical `G₁` membership and non-identity of
`pkSWord` and `pkA₂Word`, canonical `G₀` membership of `hWord`, canonical framing and `G₀`
membership of `vesWord` via `isValidVES`, and checks
`pair ω g₁ = pair h pkS + pair μ pkA₂` in `GT`. -/
@[expose] def vesVerifyWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₂Word hWord vesWord : List Bool) : Bool :=
  let p := vesPairDecoder.decode vesWord
  P.isElem₁ (d, pkSWord) && (pkSWord != P.G₁.encode d 0) &&
    P.isElem₁ (d, pkA₂Word) && (pkA₂Word != P.G₁.encode d 0) &&
    P.isElem₀ (d, hWord) &&
    isValidVES P.toDecodablePairingGroupFamily d vesWord &&
    decide (P.pairEncoded (d, p.1, P.G₁.encode d (P.G₁.generator d)) =
      P.GT.add (d, P.pairEncoded (d, hWord, pkSWord), P.pairEncoded (d, p.2, pkA₂Word)))

/-- `vesVerifyWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesVerifyWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        vesVerifyWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encVESVerifyInput P.toPairingGroupFamily) encBool := by
  realize_ppt [vesVerifyWord, bne]

/-- Word-level public re-randomization of an encoded VES pair using fresh blinding scalar
`r' ← P.G₀.sampleExp n d`. -/
@[expose] noncomputable def vesReRandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pkA₁Word vesWord : List Bool) : ProbComp (List Bool) := do
  let r' ← P.G₀.sampleExp n d
  let p := vesPairDecoder.decode vesWord
  let ω' := P.G₀.add (d, p.1, P.G₀.smul (d, r', pkA₁Word))
  let μ' := P.G₀.add (d, p.2, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)))
  return encWordPair (ω', μ')

/-- `vesReRandWord` is uniform strict PPT. -/
theorem isPPTOn_vesReRandWord (P : PairingGroupFamily) :
    IsPPTOn (encVESReRandInput P) encBits
      (fun x => vesReRandWord P x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  realize_ppt [vesReRandWord]

/-- Word-level adjudication: given adjudicator secret key word `skAWord` and VES word `vesWord`,
extracts `ω - skA • μ = ω + (q - skA % q) • μ` as a `G₀` element word. -/
@[expose] def vesAdjudicateWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skAWord vesWord : List Bool) : List Bool :=
  let p := vesPairDecoder.decode vesWord
  let q := P.G₀.order d
  P.G₀.add (d, p.1, P.G₀.smul (d, q - ofBits skAWord % q, p.2))

/-- `vesAdjudicateWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesAdjudicateWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        vesAdjudicateWord P x.1 x.2.1 x.2.2)
      (encDescBitsPair P.G₀.encDesc) encBits := by
  realize_ppt [vesAdjudicateWord]

/-- On canonical inputs, `vesAdjudicateWord` equals the encoded algebraic adjudication
`adjudicate skA v`. -/
theorem vesAdjudicateWord_encodeVES (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skA : ZMod (P.G₀.order d)) (v : VES (P.G₀.Carrier d)) :
    vesAdjudicateWord P d (P.G₀.encScalar d skA) (encodeVES P d v) =
      P.G₀.encode d (adjudicate skA v) := by
  have hsk : (ofBits (P.G₀.encScalar d skA) : ZMod (P.G₀.order d)) = skA := by
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val]
  simp only [vesAdjudicateWord, encodeVES, vesPairDecoder, Decoder.decode_enc, P.G₀.smul_encode,
    ZMod.natCast_sub_mod_eq_neg, hsk, neg_smul, P.G₀.add_encode, ← sub_eq_add_neg, adjudicate]

/-! ### Verification equivalence, completeness, soundness, uniqueness, and hiding -/

/-- Raw word-level characterization of `vesVerifyWord`: verification accepts arbitrary bit strings
`(pkSWord, pkA₂Word, hWord, vesWord)` iff they are canonical encodings of group elements
`pkS, pkA₂ ∈ G₁ \ {0}`, `h ∈ G₀`, and `v : VES G₀` satisfying `Params.verifyVES`. -/
theorem vesVerifyWord_eq_true_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₂Word hWord vesWord : List Bool) :
    vesVerifyWord P d pkSWord pkA₂Word hWord vesWord = true ↔
      ∃ (pkS pkA₂ : P.G₁.Carrier d) (h : P.G₀.Carrier d) (v : VES (P.G₀.Carrier d)),
        pkS ≠ 0 ∧ pkA₂ ≠ 0 ∧
        pkSWord = P.G₁.encode d pkS ∧
        pkA₂Word = P.G₁.encode d pkA₂ ∧
        hWord = P.G₀.encode d h ∧
        vesWord = encodeVES P.toPairingGroupFamily d v ∧
        (toParams P.toPairingGroupFamily d).verifyVES pkS pkA₂ h v := by
  simp only [vesVerifyWord, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    isValidVES_eq_isSome_decodeVES]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hpkSElem, hpkSNe⟩, hpkAElem⟩, hpkANe⟩, hhElem⟩, hvesSome⟩, hpair⟩
    obtain ⟨pkS, -, hpkS⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem hpkSElem
    obtain ⟨pkA₂, -, hpkA₂⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem hpkAElem
    obtain ⟨h, -, hh⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hhElem
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvesSome
    have hves := encodeVES_eq_of_decodeVES_eq_some P.toDecodablePairingGroupFamily hv
    change P.G₁.Carrier d at pkS pkA₂
    change P.G₀.Carrier d at h
    change P.G₁.encode d pkS = pkSWord at hpkS
    change P.G₁.encode d pkA₂ = pkA₂Word at hpkA₂
    change P.G₀.encode d h = hWord at hh
    rw [← hpkS, (P.G₁.encode_injective d).ne_iff] at hpkSNe
    rw [← hpkA₂, (P.G₁.encode_injective d).ne_iff] at hpkANe
    rw [hves, ← hpkS, ← hpkA₂, ← hh, encodeVES, vesPairDecoder, Decoder.decode_enc,
      P.pairEncoded_encode, P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode,
      (P.GT.encode_injective d).eq_iff] at hpair
    exact ⟨pkS, pkA₂, h, v, hpkSNe, hpkANe, hpkS.symm, hpkA₂.symm, hh.symm, hves, hpair⟩
  · rintro ⟨pkS, pkA₂, h, v, hpkSNe, hpkANe, rfl, rfl, rfl, rfl, hver⟩
    have h1 : P.isElem₁ (d, P.G₁.encode d pkS) = true := P.G₁Dec.isElem_encode d pkS
    have h2 : P.isElem₁ (d, P.G₁.encode d pkA₂) = true := P.G₁Dec.isElem_encode d pkA₂
    have h3 : P.isElem₀ (d, P.G₀.encode d h) = true := P.toDecodableG₀.isElem_encode d h
    refine ⟨⟨⟨⟨⟨⟨h1, (P.G₁.encode_injective d).ne hpkSNe⟩, h2⟩,
      (P.G₁.encode_injective d).ne hpkANe⟩, h3⟩, by simp [decodeVES_encodeVES]⟩, ?_⟩
    rw [encodeVES, vesPairDecoder, Decoder.decode_enc, P.pairEncoded_encode,
      P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode]
    exact congrArg (P.GT.encode d) hver

/-- Word-level VES verification holds on canonical `(pkS, pkA₂, h)` iff `pkS ≠ 0`, `pkA₂ ≠ 0`,
and `vesWord` is the canonical encoding of a typed VES satisfying `Params.verifyVES`. -/
theorem vesVerifyWord_iff_verifyVES (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkS pkA₂ : P.G₁.Carrier d) (h : P.G₀.Carrier d) (vesWord : List Bool) :
    vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d pkA₂) (P.G₀.encode d h) vesWord = true ↔
      pkS ≠ 0 ∧ pkA₂ ≠ 0 ∧
      ∃ v : VES (P.G₀.Carrier d), vesWord = encodeVES P.toPairingGroupFamily d v ∧
        (toParams P.toPairingGroupFamily d).verifyVES pkS pkA₂ h v := by
  rw [vesVerifyWord_eq_true_iff]
  constructor
  · rintro ⟨pkS', pkA₂', h', v, hpkSNe, hpkANe, hpkS, hpkA₂, hh, hves, hver⟩
    cases P.G₁.encode_injective d hpkS
    cases P.G₁.encode_injective d hpkA₂
    cases P.G₀.encode_injective d hh
    exact ⟨hpkSNe, hpkANe, v, hves, hver⟩
  · rintro ⟨hpkSNe, hpkANe, v, hves, hver⟩
    exact ⟨pkS, pkA₂, h, v, hpkSNe, hpkANe, rfl, rfl, rfl, hves, hver⟩

/-- Output law of `vesCreateWord` on canonical inputs. -/
theorem eval_vesCreateWord_eq (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skS : ZMod (P.G₀.order d)) (pkA₁ h : P.G₀.Carrier d) :
    ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
        (P.G₀.encode d pkA₁) (P.G₀.encode d h)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun r => encodeVES P d ((toParams P d).createVES skS pkA₁ h r) := by
  have hsk : (ofBits (P.G₁.toFamily.encScalar d skS) : ZMod (P.G₀.order d)) = skS := by
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val]
  rw [vesCreateWord, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with r : 1
  simp only [ProbComp.eval_pure, Function.comp_apply, P.G₀.smul_encode, P.G₀.add_encode, hsk,
    encodeVES, Params.createVES, toParams]

/-- Word-level completeness: every VES in the support of `vesCreateWord` passes `vesVerifyWord`
whenever the signer secret key and adjudicator `G₁` public key are nonzero and the adjudicator
public-key pair is consistent. -/
theorem vesVerifyWord_vesCreateWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skS : ZMod (P.G₀.order d)) {pkA₁ h : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hskS : skS ≠ 0) (hpkA₂ : pkA₂ ≠ 0)
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    {vesWord : List Bool}
    (hmem : vesWord ∈ (ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d
      (P.G₁.toFamily.encScalar d skS) (P.G₀.encode d pkA₁) (P.G₀.encode d h))).support) :
    vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d)) (P.G₁.encode d pkA₂)
      (P.G₀.encode d h) vesWord = true := by
  rw [eval_vesCreateWord_eq, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, -, rfl⟩ := hmem
  have hpkS : skS • P.G₁.generator d ≠ 0 := by
    intro h0
    exact hskS (P.G₁.toFamily.smul_generator_injective d (by simpa using h0))
  exact (vesVerifyWord_iff_verifyVES P d _ _ _ _).mpr
    ⟨hpkS, hpkA₂, _, rfl, (toParams P.toPairingGroupFamily d).verifyVES_createVES hkey⟩

/-- Output law of `vesReRandWord` on a canonical VES pair. -/
theorem eval_vesReRandWord_encodeVES (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pkA₁ : P.G₀.Carrier d) (v : VES (P.G₀.Carrier d)) :
    ProbComp.eval (vesReRandWord P n d (P.G₀.encode d pkA₁) (encodeVES P d v)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun r' => encodeVES P d ((toParams P d).reRand pkA₁ r' v) := by
  rw [vesReRandWord, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with r' : 1
  simp only [ProbComp.eval_pure, Function.comp_apply, encodeVES, vesPairDecoder, Decoder.decode_enc,
    P.G₀.smul_encode, P.G₀.add_encode, Params.reRand, toParams]

/-- Word-level public re-randomization preserves `vesVerifyWord`. -/
theorem vesVerifyWord_vesReRandWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkS pkA₂ : P.G₁.Carrier d} {pkA₁ h : P.G₀.Carrier d} {vesWord vesWord' : List Bool}
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d pkA₂) (P.G₀.encode d h)
      vesWord = true)
    (hmem : vesWord' ∈ (ProbComp.eval (vesReRandWord P.toPairingGroupFamily n d
      (P.G₀.encode d pkA₁) vesWord)).support) :
    vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d pkA₂) (P.G₀.encode d h)
      vesWord' = true := by
  obtain ⟨hpkS, hpkA₂, v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d pkS pkA₂ h vesWord).mp hver
  rw [eval_vesReRandWord_encodeVES, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', -, rfl⟩ := hmem
  exact (vesVerifyWord_iff_verifyVES P d pkS pkA₂ h _).mpr
    ⟨hpkS, hpkA₂, _, rfl, (toParams P.toPairingGroupFamily d).verifyVES_reRand hkey hv⟩

/-- Word-level public re-randomization leaves adjudication invariant. -/
theorem vesAdjudicateWord_vesReRandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skA : ZMod (P.G₀.order d)) (v : VES (P.G₀.Carrier d)) {vesWord' : List Bool}
    (hmem : vesWord' ∈ (ProbComp.eval (vesReRandWord P n d
      (P.G₀.encode d (skA • P.G₀.generator d)) (encodeVES P d v))).support) :
    vesAdjudicateWord P d (P.G₀.encScalar d skA) vesWord' =
      vesAdjudicateWord P d (P.G₀.encScalar d skA) (encodeVES P d v) := by
  rw [eval_vesReRandWord_encodeVES, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', -, rfl⟩ := hmem
  rw [vesAdjudicateWord_encodeVES, vesAdjudicateWord_encodeVES]
  exact congrArg (P.G₀.encode d) (adjudicate_reRand (toParams P d) skA r' v)

/-- Universal word-level adjudication soundness: adjudicating any valid word VES (even
adversarially crafted) yields a canonically encoded word BLS signature passing the native BLS
verification check. -/
theorem blsVerify_vesAdjudicateWord_of_vesVerifyWord (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pkS : P.G₁.Carrier d} {skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d}
    {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d (skA • P.G₁.generator d))
      (P.G₀.encode d h) vesWord = true) :
    let sigWord := vesAdjudicateWord P.toPairingGroupFamily d (P.G₀.encScalar d skA) vesWord
    P.isElem₀ (d, sigWord) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d pkS) =
        P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) := by
  obtain ⟨-, -, v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d pkS _ h vesWord).mp hver
  dsimp only
  rw [vesAdjudicateWord_encodeVES]
  refine ⟨DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d _, ?_⟩
  rw [P.pairEncoded_encode, P.pairEncoded_encode]
  exact congrArg (P.GT.encode d)
    ((toParams P.toPairingGroupFamily d).verifyBLS_adjudicate_of_verifyVES hv).symm

/-- Word-level adjudication uniqueness: adjudicating any valid word VES under `(skS • g₁, skA • g₁)`
recovers the exact encoded BLS signature `P.G₀.encode d (skS • h)`. -/
theorem vesAdjudicateWord_eq_blsSign_of_vesVerifyWord (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {skS skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d} {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true) :
    vesAdjudicateWord P.toPairingGroupFamily d (P.G₀.encScalar d skA) vesWord =
      P.G₀.encode d (skS • h) := by
  obtain ⟨-, -, v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d _ _ h vesWord).mp hver
  rw [vesAdjudicateWord_encodeVES,
    (toParams P.toPairingGroupFamily d).adjudicate_eq_sign_of_verifyVES
      (leftNondegenerate_toParams P.toPairingGroupFamily d) hv]

/-- Word-level statistical re-randomization hiding: for any valid word VES `vesWord`,
re-randomizing it with `vesReRandWord` is within statistical distance `2 / 2 ^ n` of a fresh
`vesCreateWord` on the same digest `h`. -/
theorem closeTo_vesReRandWord_vesCreateWord (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (skS skA : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d) {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true) :
    CloseTo
      (ProbComp.eval (vesReRandWord P.toPairingGroupFamily n d
        (P.G₀.encode d (skA • P.G₀.generator d)) vesWord))
      (ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d
        (P.G₁.toFamily.encScalar d skS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₀.encode d h)))
      ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  obtain ⟨-, -, v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d _ _ h vesWord).mp hver
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let _ : Fintype (P.G₀.Carrier d) := P.toPairingGroupFamily.fintypeG₀ d
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [ZMod.card] using
      (Fintype.card_of_bijective (P.G₀.smul_generator_bijective d)).symm
  have hideal :
      ((toParams P.toPairingGroupFamily d).reRandDist (skA • P.G₀.generator d) v).map
          (encodeVES P.toPairingGroupFamily d) =
        ((toParams P.toPairingGroupFamily d).createVESDist skS
          (skA • P.G₀.generator d) h).map (encodeVES P.toPairingGroupFamily d) :=
    congrArg (PMF.map (encodeVES P.toPairingGroupFamily d))
      ((toParams P.toPairingGroupFamily d).reRandDist_eq_createVESDist hcard
        (P.G₀.generator_ne_zero d) (leftNondegenerate_toParams P.toPairingGroupFamily d)
        skS skA h hv)
  have h1 : CloseTo
      (ProbComp.eval (vesReRandWord P.toPairingGroupFamily n d
        (P.G₀.encode d (skA • P.G₀.generator d)) (encodeVES P.toPairingGroupFamily d v)))
      (((toParams P.toPairingGroupFamily d).reRandDist (skA • P.G₀.generator d) v).map
        (encodeVES P.toPairingGroupFamily d))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    rw [eval_vesReRandWord_encodeVES, Params.reRandDist]
    simpa only [PMF.map_comp, Function.comp_def] using (P.G₀.closeTo_uniform_sampleExp n d).symm.map
      (fun r' => encodeVES P.toPairingGroupFamily d
        ((toParams P.toPairingGroupFamily d).reRand (skA • P.G₀.generator d) r' v))
  have h2 : CloseTo
      (((toParams P.toPairingGroupFamily d).createVESDist skS (skA • P.G₀.generator d) h).map
        (encodeVES P.toPairingGroupFamily d))
      (ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d
        (P.G₁.toFamily.encScalar d skS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₀.encode d h)))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    rw [eval_vesCreateWord_eq, Params.createVESDist]
    simpa only [PMF.map_comp, Function.comp_def] using (P.G₀.closeTo_uniform_sampleExp n d).map
      (fun r => encodeVES P.toPairingGroupFamily d
        ((toParams P.toPairingGroupFamily d).createVES skS (skA • P.G₀.generator d) h r))
  refine ((h1.trans (hideal ▸ h2)).mono ?_)
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, one_add_one_eq_two]

end Cslib.Crypto.VerifiablyEncryptedSig
