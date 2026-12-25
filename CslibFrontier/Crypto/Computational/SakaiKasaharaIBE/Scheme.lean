/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Sakai-Kasahara identity-based encryption algorithms and completeness

Word-level public keys, master secret keys, ciphertexts, uniform strict-PPT key generation,
identity secret-key extraction, encryption, and decryption for Sakai-Kasahara IBE over an
asymmetric `BiDecodablePairingGroupFamily`, plus decryption completeness linked to
`Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt_encrypt`.

## Input validation

* `skExtract` enforces canonical scalar bounds (`0 < sk.βNat < q`, `sk.sNat < q`, `idTag < q`) and
  rejects the forbidden-identity congruence `(sk.sNat + idTag) % q = 0` with `none` instead of
  collapsing to the identity encoding `P.G₀.encode sk.desc 0`.
* `skEncryptWord` (and `skEncrypt`, which samples nonzero randomness via `sampleNonzeroExp`)
  validates canonical `G₀` subgroup membership and non-identity on `pk.g₁Word`, canonical `G₁`
  subgroup membership on `pk.pkWord`, canonical `idTag < q` and `0 < rNat < q`, and non-identity
  base `pk.pkWord + idTag • g₁ ≠ 0`, returning `none` on any invalid or forbidden-identity input.
* `skDecrypt` validates canonical `G₀` subgroup membership and non-identity on `skWord` and
  canonical `G₁` subgroup membership and non-identity on `ct.uWord`, returning `none` on any
  non-subgroup or identity input.

## Exponent-encoded target-group message convention

`skEncrypt` takes a natural-number message scalar `mNat : ℕ` and encodes it into the target group
`P.GT` in exponential-ElGamal style as `mNat • gT` before masking it with `r • pair g₁' g₁`.
Consequently, scalars `m₀, m₁ : ℕ` with `m₀ ≡ m₁ [MOD q]` produce identical ciphertext
distributions, and `skDecrypt` recovers `some (P.GT.encode d ((mNat : ZMod q) • gT))` rather than
the integer `mNat` itself (cf. `skDecrypt_skEncrypt`).

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.PublicKey`, `Cslib.Crypto.SakaiKasaharaIBE.SecretKey`,
  `Cslib.Crypto.SakaiKasaharaIBE.CiphertextWord`,
  `Cslib.Crypto.SakaiKasaharaIBE.encPublicKey`, `Cslib.Crypto.SakaiKasaharaIBE.encSecretKey`,
  `Cslib.Crypto.SakaiKasaharaIBE.encCiphertextWord`: word-level keys and ciphertexts with
  `enc_structure` bit-string encodings.
* `Cslib.Crypto.SakaiKasaharaIBE.skKeyGen`, `Cslib.Crypto.SakaiKasaharaIBE.skExtract`,
  `Cslib.Crypto.SakaiKasaharaIBE.skEncryptWord`, `Cslib.Crypto.SakaiKasaharaIBE.skEncrypt`,
  `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt`: word-level Sakai-Kasahara IBE algorithms.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.isPPTOn_skKeyGen`,
  `Cslib.Crypto.SakaiKasaharaIBE.computableInPolyTime_skExtract`,
  `Cslib.Crypto.SakaiKasaharaIBE.computableInPolyTime_skEncryptWord`,
  `Cslib.Crypto.SakaiKasaharaIBE.isPPTOn_skEncrypt`,
  `Cslib.Crypto.SakaiKasaharaIBE.computableInPolyTime_skDecrypt`: uniform polynomial-time and
  strict-PPT certificates.
* `Cslib.Crypto.SakaiKasaharaIBE.skExtract_eq_none_iff`,
  `Cslib.Crypto.SakaiKasaharaIBE.skEncryptWord_eq_none_iff`,
  `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_eq_none_iff`: exact rejection characterizations for
  out-of-range scalars, forbidden identities, identity elements, and non-subgroup words.
* `Cslib.Crypto.SakaiKasaharaIBE.skExtract_eq_encode`,
  `Cslib.Crypto.SakaiKasaharaIBE.skEncryptWord_eq`,
  `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_skEncryptWord`,
  `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_skEncrypt`: extraction agreement, encryption agreement,
  and word-level decryption completeness recovering `some (P.GT.encode d ((mNat : ZMod q) • gT))`
  whenever `idTag < q` and `(s + idTag : ZMod q) ≠ 0`.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### Word-level Sakai–Kasahara keys, ciphertexts, and encodings -/

/-- Word-level master public key `(d, g₁', s • g₂)`. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized generator `β • g₀` in `G₀`. -/
  g₁Word : List Bool
  /-- Encoded master public key `s • g₁` in `G₁`. -/
  pkWord : List Bool

/-- Encoding of `PublicKey P`: `desc` under `P.G₀.encDesc`, `g₁Word` under `encBits`, and
`pkWord` under `encBits`, framed as the nested pair `(desc, (g₁Word, pkWord))` in declaration
order. -/
enc_structure encPublicKey (P : PairingGroupFamily) : PublicKey P where
  desc : P.G₀.encDesc,
  g₁Word : encBits,
  pkWord : encBits

/-- Word-level master secret key `(d, βNat, sNat)` representing `g₁' = βNat • g₀` and `sNat`. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Base generator multiplier `βNat ∈ {1, …, q - 1}`. -/
  βNat : ℕ
  /-- Master secret scalar `sNat < q`. -/
  sNat : ℕ

/-- Encoding of `SecretKey P`: `desc` under `P.G₀.encDesc`, `βNat` under `encNat`, and `sNat`
under `encNat`, framed as the nested pair `(desc, (βNat, sNat))` in declaration order. -/
enc_structure encSecretKey (P : PairingGroupFamily) : SecretKey P where
  desc : P.G₀.encDesc,
  βNat : encNat,
  sNat : encNat

/-- Word-level Sakai–Kasahara ciphertext `(uWord, vWord)` in `G₁ × GT`. -/
@[ext] structure CiphertextWord where
  /-- Encoded ephemeral header `r • (pk + id • g₁)` in `G₁`. -/
  uWord : List Bool
  /-- Encoded masked payload `m + r • pair g₁' g₁` in `GT`. -/
  vWord : List Bool

instance instDecidableEqCiphertextWord : DecidableEq CiphertextWord :=
  fun a b => decidable_of_iff (a.uWord = b.uWord ∧ a.vWord = b.vWord) CiphertextWord.ext_iff.symm

/-- Encoding of `CiphertextWord`: `uWord` under `encBits` and `vWord` under `encBits`, framed as
`(uWord, vWord)` in declaration order. -/
enc_structure encCiphertextWord : CiphertextWord where
  uWord : encBits,
  vWord : encBits

/-- Algebraic `SakaiKasaharaIBE.Params` attached to descriptor `d` and generator scalar `β`. -/
@[expose] noncomputable def toParams (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β : ZMod (P.G₀.order d)) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := β • P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-! ### Word-level key generation, extraction, encryption, and decryption -/

/-- Deterministic key-pair constructor from sampled scalars `(β, s)`. -/
@[expose] def skKeyGenPair (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ) :
    PublicKey P × SecretKey P :=
  (⟨d, P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.smul (d, s, P.G₁.toFamily.encode d (P.G₁.generator d))⟩,
    ⟨d, β, s⟩)

/-- Sample a Sakai–Kasahara master key pair `(pk, sk)` at `(n, d)`. -/
@[expose] noncomputable def skKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (PublicKey P × SecretKey P) := do
  let β ← P.G₀.sampleNonzeroExp n d
  let s ← P.G₀.sampleExp n d
  return skKeyGenPair P d β s

/-- Uniform strict-PPT certificate for `skKeyGen`. -/
theorem isPPTOn_skKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encPublicKey P) (encSecretKey P))
      (fun input => skKeyGen P input.1 input.2) := by
  realize_ppt [skKeyGen, skKeyGenPair]

/-- Deterministic word-level identity key extraction: returns `some (((s + idTag)⁻¹ * β) • g₀)`
when `0 < sk.βNat < q`, `sk.sNat < q`, `idTag < q`, and `(sk.sNat + idTag) % q ≠ 0`, and `none`
otherwise. -/
@[expose] def skExtract (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ) :
    Option (List Bool) :=
  let q := P.G₀.order sk.desc
  let denom := (sk.sNat + idTag) % q
  if decide (0 < sk.βNat) && decide (sk.βNat < q) && decide (sk.sNat < q) &&
      decide (idTag < q) && decide (denom ≠ 0) then
    let inv := BinaryGcd.modInv denom q
    some (P.G₀.smul (sk.desc, (inv * sk.βNat) % q, P.G₀.encode sk.desc (P.G₀.generator sk.desc)))
  else
    none

/-- Uniform polynomial-time certificate for `skExtract`. -/
@[fun_prop] theorem computableInPolyTime_skExtract (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => skExtract P p.1 p.2)
      (encProd (encSecretKey P) encNat) (encSilentOption encBits) := by
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encBits).comp (by realize_ppt))
    (ComputableInPolyTime.const none)

/-- `skExtract` rejects with `none` iff `sk.βNat ∉ {1, ..., q - 1}`, `sk.sNat ≥ q`, `idTag ≥ q`,
or `(sk.sNat + idTag) % q = 0`. -/
theorem skExtract_eq_none_iff (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ) :
    skExtract P sk idTag = none ↔
      ¬ (0 < sk.βNat ∧ sk.βNat < P.G₀.order sk.desc ∧ sk.sNat < P.G₀.order sk.desc ∧
        idTag < P.G₀.order sk.desc ∧ (sk.sNat + idTag) % P.G₀.order sk.desc ≠ 0) := by
  simp only [skExtract, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

/-- On canonical master secrets (`0 < sk.βNat < q`, `sk.sNat < q`) and canonical non-forbidden
identities (`idTag < q`, `s + idTag ≢ 0 (mod q)`), `skExtract` returns `some` of the encoding of
`Params.extractKey`. -/
theorem skExtract_eq_encode (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ)
    (hβ0 : 0 < sk.βNat) (hβq : sk.βNat < P.G₀.order sk.desc)
    (hsq : sk.sNat < P.G₀.order sk.desc) (hid : idTag < P.G₀.order sk.desc)
    (hne : ((sk.sNat + idTag : ℕ) : ZMod (P.G₀.order sk.desc)) ≠ 0) :
    skExtract P sk idTag = some (P.G₀.encode sk.desc
      ((toParams P sk.desc (sk.βNat : ZMod (P.G₀.order sk.desc))).extractKey
        (sk.sNat : ZMod (P.G₀.order sk.desc)) (idTag : ZMod (P.G₀.order sk.desc)))) := by
  have hprime := P.G₀.prime_order sk.desc
  have hpos : 0 < P.G₀.order sk.desc := hprime.pos
  have hd0 : (sk.sNat + idTag) % P.G₀.order sk.desc ≠ 0 := fun hz =>
    hne ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz))
  unfold skExtract Params.extractKey toParams
  simp only [hβ0, hβq, hsq, hid, decide_eq_true hd0, decide_true, Bool.and_self, ↓reduceIte,
    P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul, Option.some.injEq]
  have hcop : Nat.Coprime ((sk.sNat + idTag) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :=
    (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) (Nat.mod_lt _ hpos))).symm
  have hinv := BinaryGcd.modInv_eq_zmod_inv_val
    (a := (sk.sNat + idTag) % P.G₀.order sk.desc) hpos hcop
  congr 1
  rw [hinv, ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, smul_smul]

/-- Deterministic word-level encryption of an encoded target-group element `mWord` to canonical
identity `idTag < q` using nonzero randomness `0 < rNat < q` over a `BiDecodablePairingGroupFamily`.
Validates canonical `G₀` subgroup membership and non-identity on `pk.g₁Word`, canonical `G₁`
subgroup membership on `pk.pkWord`, canonical `idTag < q` and `0 < rNat < q`, and non-identity
base `pk.pkWord + idTag • g₁ ≠ 0`, returning `none` on any invalid input. -/
@[expose] def skEncryptWord (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (idTag rNat : ℕ)
    (mWord : List Bool) : Option CiphertextWord :=
  let d := pk.desc
  let q := P.G₀.order d
  let g₂Word := P.G₁.toFamily.encode d (P.G₁.generator d)
  let base := P.G₁.add (d, pk.pkWord, P.G₁.smul (d, idTag, g₂Word))
  if P.isElem₀ (d, pk.g₁Word) && (pk.g₁Word != P.G₀.encode d 0) &&
      P.isElem₁ (d, pk.pkWord) &&
      decide (idTag < q) && decide (0 < rNat) && decide (rNat < q) &&
      (base != P.G₁.encode d 0) then
    let uWord := P.G₁.smul (d, rNat, base)
    let mask := P.GT.smul (d, rNat, P.pairEncoded (d, pk.g₁Word, g₂Word))
    some ⟨uWord, P.GT.add (d, mWord, mask)⟩
  else
    none

/-- Uniform polynomial-time certificate for `skEncryptWord`. -/
@[fun_prop] theorem computableInPolyTime_skEncryptWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : PublicKey P.toPairingGroupFamily × ℕ × ℕ × List Bool =>
        skEncryptWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encPublicKey P.toPairingGroupFamily) (encProd encNat (encProd encNat encBits)))
      (encSilentOption encCiphertextWord) := by
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encCiphertextWord).comp (by realize_ppt))
    (ComputableInPolyTime.const none)

/-- `skEncryptWord` rejects with `none` iff `pk.g₁Word` fails `G₀` subgroup membership or equals
`0`, `pk.pkWord` fails `G₁` subgroup membership, `idTag ≥ q`, `rNat ∉ {1, ..., q - 1}`, or the
derived encryption base `pk.pkWord + idTag • g₁` equals the `G₁` identity. -/
theorem skEncryptWord_eq_none_iff (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (idTag rNat : ℕ) (mWord : List Bool) :
    skEncryptWord P pk idTag rNat mWord = none ↔
      ¬ (P.isElem₀ (pk.desc, pk.g₁Word) = true ∧ pk.g₁Word ≠ P.G₀.encode pk.desc 0 ∧
        P.isElem₁ (pk.desc, pk.pkWord) = true ∧
        idTag < P.G₀.order pk.desc ∧ 0 < rNat ∧ rNat < P.G₀.order pk.desc ∧
        P.G₁.add (pk.desc, pk.pkWord,
          P.G₁.smul (pk.desc, idTag,
            P.G₁.toFamily.encode pk.desc (P.G₁.generator pk.desc))) ≠ P.G₁.encode pk.desc 0) := by
  simp only [skEncryptWord, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, and_assoc]

/-- On valid non-identity public keys (`β ≠ 0`), canonical non-forbidden identities
(`idTag < q`, `s + idTag ≠ 0`), and canonical nonzero randomness (`0 < rNat < q`), `skEncryptWord`
returns `some` of the encoded algebraic `Params.encrypt` ciphertext. -/
theorem skEncryptWord_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {β : ZMod (P.G₀.order d)} (hβ : β ≠ 0) (s : ZMod (P.G₀.order d))
    {idTag rNat : ℕ} (hid : idTag < P.G₀.order d) (hr0 : 0 < rNat) (hrq : rNat < P.G₀.order d)
    (m : P.GT.Carrier d) (hne : s + (idTag : ZMod (P.G₀.order d)) ≠ 0) :
    let pk : PublicKey P.toPairingGroupFamily :=
      ⟨d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    let ct := (toParams P.toPairingGroupFamily d β).encrypt (s • P.G₁.generator d)
      (idTag : ZMod (P.G₀.order d)) (rNat : ZMod (P.G₀.order d)) m
    skEncryptWord P pk idTag rNat (P.GT.encode d m) =
      some ⟨P.G₁.encode d ct.u, P.GT.encode d ct.v⟩ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hg₁ne : P.G₀.encode d (β • P.G₀.generator d) ≠ P.G₀.encode d 0 := fun h =>
    smul_ne_zero hβ (P.G₀.generator_ne_zero d) (P.G₀.encode_injective d h)
  have hbasene :
      P.G₁.encode d (s • P.G₁.generator d + (idTag : ZMod (P.G₀.order d)) • P.G₁.generator d) ≠
        P.G₁.encode d 0 := fun h => by
    have h0 := P.G₁.encode_injective d h
    rw [← add_smul] at h0
    exact smul_ne_zero hne (P.G₁.generator_ne_zero d) h0
  have his₀ : P.isElem₀ (d, P.G₀.encode d (β • P.G₀.generator d)) = true :=
    P.toDecodableG₀.isElem_encode d _
  have his₁ : P.isElem₁ (d, P.G₁.encode d (s • P.G₁.generator d)) = true :=
    P.G₁Dec.isElem_encode d _
  simp only [skEncryptWord, Params.encrypt, toParams, his₀, his₁, P.G₁.smul_encode, P.G₁.add_encode,
    P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode, hid, hr0, hrq, decide_true,
    bne_iff_ne.mpr hg₁ne, bne_iff_ne.mpr hbasene, Bool.and_self, ↓reduceIte]

/-- Probabilistic word-level encryption of an exponent-encoded message scalar `mNat : ℕ` to
canonical identity tag `idTag < q` using nonzero randomness `r ← sampleNonzeroExp`. Maps `mNat`
into the target group `P.GT` as `mNat • gT` (so scalars congruent modulo `q` induce identical
ciphertext distributions; `skDecrypt` recovers `some (P.GT.encode d ((mNat : ZMod q) • gT))`,
not `mNat`), returning `none` if `pk` or `idTag` fails validation. -/
@[expose] noncomputable def skEncrypt (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (pk : PublicKey P.toPairingGroupFamily) (idTag mNat : ℕ) :
    ProbComp (Option CiphertextWord) := do
  let r ← P.G₀.sampleNonzeroExp n pk.desc
  let mWord := P.GT.smul (pk.desc, mNat, P.GT.toFamily.encode pk.desc (P.GT.generator pk.desc))
  return skEncryptWord P pk idTag r mWord

/-- Uniform strict-PPT certificate for `skEncrypt`. -/
theorem isPPTOn_skEncrypt (P : BiDecodablePairingGroupFamily) :
    IsPPTOn
      (encProd encUnary
        (encProd (encPublicKey P.toPairingGroupFamily) (encProd encNat encNat)))
      (encSilentOption encCiphertextWord)
      (fun input => skEncrypt P input.1 input.2.1 input.2.2.1 input.2.2.2) := by
  have _ := computableInPolyTime_skEncryptWord P
  realize_ppt [skEncrypt]

/-- Deterministic word-level decryption over a `BiDecodablePairingGroupFamily`, validating
canonical `G₀` subgroup membership and non-identity on `skWord` and canonical `G₁` subgroup
membership and non-identity on `ct.uWord`. Returns `some` of the encoded `P.GT` message element
word (for exponent-encoded ciphertexts from `skEncrypt`, `some (P.GT.encode d ((mNat : ZMod q) •
gT))` rather than `mNat`), or `none` on any malformed or identity input. -/
@[expose] def skDecrypt (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (skWord : List Bool)
    (ct : CiphertextWord) : Option (List Bool) :=
  if P.isElem₀ (pk.desc, skWord) && (skWord != P.G₀.encode pk.desc 0) &&
      P.isElem₁ (pk.desc, ct.uWord) && (ct.uWord != P.G₁.encode pk.desc 0) then
    some (P.GT.toFamily.wordSub pk.desc ct.vWord (P.pairEncoded (pk.desc, skWord, ct.uWord)))
  else
    none

/-- Uniform polynomial-time certificate for `skDecrypt`. -/
@[fun_prop] theorem computableInPolyTime_skDecrypt (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : PublicKey P.toPairingGroupFamily × List Bool × CiphertextWord =>
      skDecrypt P p.1 p.2.1 p.2.2)
      (encProd (encPublicKey P.toPairingGroupFamily) (encProd encBits encCiphertextWord))
      (encSilentOption encBits) := by
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encBits).comp (by realize_ppt))
    (ComputableInPolyTime.const none)

/-- `skDecrypt` rejects with `none` iff `skWord` fails `G₀` subgroup membership or equals `0`, or
`ct.uWord` fails `G₁` subgroup membership or equals `0`. -/
theorem skDecrypt_eq_none_iff (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (skWord : List Bool) (ct : CiphertextWord) :
    skDecrypt P pk skWord ct = none ↔
      ¬ (P.isElem₀ (pk.desc, skWord) = true ∧ skWord ≠ P.G₀.encode pk.desc 0 ∧
        P.isElem₁ (pk.desc, ct.uWord) = true ∧ ct.uWord ≠ P.G₁.encode pk.desc 0) := by
  simp only [skDecrypt, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    bne_iff_ne, and_assoc]

/-! ### Decryption completeness -/

/-- Word-level decryption completeness for `skEncryptWord` whenever `β ≠ 0`, `idTag < q`,
`0 < rNat < q`, and `s + idTag ≠ 0` in `ZMod q`. -/
theorem skDecrypt_skEncryptWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {β : ZMod (P.G₀.order d)} (hβ : β ≠ 0) (s : ZMod (P.G₀.order d))
    {idTag rNat : ℕ} (hid : idTag < P.G₀.order d) (hr0 : 0 < rNat) (hrq : rNat < P.G₀.order d)
    (m : P.GT.Carrier d) (hne : s + (idTag : ZMod (P.G₀.order d)) ≠ 0) :
    let pk : PublicKey P.toPairingGroupFamily :=
      ⟨d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    let skWord := P.G₀.encode d
      ((toParams P.toPairingGroupFamily d β).extractKey s (idTag : ZMod (P.G₀.order d)))
    (skEncryptWord P pk idTag rNat (P.GT.encode d m)).bind (skDecrypt P pk skWord) =
      some (P.GT.encode d m) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk skWord
  rw [skEncryptWord_eq P d hβ s hid hr0 hrq m hne]
  have hrne : (rNat : ZMod (P.G₀.order d)) ≠ 0 := fun h => by
    have hdvd := (ZMod.natCast_eq_zero_iff rNat (P.G₀.order d)).mp h
    exact Nat.not_dvd_of_pos_of_lt hr0 hrq hdvd
  have hskne : skWord ≠ P.G₀.encode d 0 := fun h => by
    have h0 := P.G₀.encode_injective d h
    dsimp only [Params.extractKey, toParams] at h0
    rw [smul_smul] at h0
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero hne) hβ) (P.G₀.generator_ne_zero d) h0
  have hune : P.G₁.encode d ((toParams P.toPairingGroupFamily d β).encrypt
      (s • P.G₁.generator d) (idTag : ZMod (P.G₀.order d))
      (rNat : ZMod (P.G₀.order d)) m).u ≠ P.G₁.encode d 0 := fun h => by
    have h0 := P.G₁.encode_injective d h
    dsimp only [Params.encrypt, toParams] at h0
    rw [← add_smul, smul_smul] at h0
    exact smul_ne_zero (mul_ne_zero hrne hne) (P.G₁.generator_ne_zero d) h0
  have his₀ : P.isElem₀ (d, skWord) = true := P.toDecodableG₀.isElem_encode d _
  have his₁ : P.isElem₁ (d, P.G₁.encode d ((toParams P.toPairingGroupFamily d β).encrypt
      (s • P.G₁.generator d) (idTag : ZMod (P.G₀.order d))
      (rNat : ZMod (P.G₀.order d)) m).u) = true := P.G₁Dec.isElem_encode d _
  simp only [Option.bind_some, skDecrypt, pk, his₀, his₁, bne_iff_ne.mpr hskne, bne_iff_ne.mpr hune,
    Bool.and_self, ↓reduceIte, skWord, P.pairEncoded_encode, Option.some.injEq]
  rw [P.GT.toFamily.wordSub_encode]
  congr 1
  simpa [Params.decrypt, Params.mpk, toParams] using
    (toParams P.toPairingGroupFamily d β).decrypt_encrypt hne (rNat : ZMod (P.G₀.order d)) m

/-- Word-level decryption completeness for exponent-encoded messages: for any key pair
`(pk, sk) ← skKeyGen`, canonical identity `idTag < q` with `sk.sNat + idTag ≢ 0 (mod q)`, and
ciphertext `ctOpt ← skEncrypt n pk idTag mNat`, extraction and encryption both succeed and
`skDecrypt` recovers `some (P.GT.encode d ((mNat : ZMod q) • gT))` (not the scalar `mNat`). -/
theorem skDecrypt_skEncrypt (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P.toPairingGroupFamily} {sk : SecretKey P.toPairingGroupFamily}
    (hk : (pk, sk) ∈ (ProbComp.eval (skKeyGen P.toPairingGroupFamily n d)).support)
    {idTag : ℕ} (hid : idTag < P.G₀.order d) (mNat : ℕ) {ctOpt : Option CiphertextWord}
    (he : ctOpt ∈ (ProbComp.eval (skEncrypt P n pk idTag mNat)).support)
    (hne : ((sk.sNat + idTag : ℕ) : ZMod (P.G₀.order d)) ≠ 0) :
    ∃ skWord ct,
      skExtract P.toPairingGroupFamily sk idTag = some skWord ∧
        ctOpt = some ct ∧
        skDecrypt P pk skWord ct =
          some (P.GT.encode d ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d)) := by
  supp_cases hk [skKeyGen, skKeyGenPair] with ⟨β, hβ, s, hs, rfl, rfl⟩
  supp_cases he [skEncrypt] with ⟨r, hr, rfl⟩
  have ⟨hβ1, hβq⟩ := P.G₀.mem_support_sampleNonzeroExp n d hβ
  have hsq := P.G₀.lt_order_of_mem_support_sampleExp hs
  have ⟨hr1, hrq⟩ := P.G₀.mem_support_sampleNonzeroExp n d hr
  have hβne : (β : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hβ
  have hne' : (s : ZMod (P.G₀.order d)) + (idTag : ZMod (P.G₀.order d)) ≠ 0 := by
    simpa [Nat.cast_add] using hne
  have hex := skExtract_eq_encode P.toPairingGroupFamily ⟨d, β, s⟩ idTag
    (Nat.succ_le_iff.mp hβ1) hβq hsq hid hne
  have hct := skEncryptWord_eq P d hβne (s : ZMod (P.G₀.order d)) hid
    (Nat.succ_le_iff.mp hr1) hrq ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d) hne'
  have hdec := skDecrypt_skEncryptWord P d hβne (s : ZMod (P.G₀.order d)) hid
    (Nat.succ_le_iff.mp hr1) hrq ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d) hne'
  dsimp only at hct hdec
  rw [hct, Option.bind_some] at hdec
  rw [P.G₀.smul_encode, P.G₁.smul_encode, P.GT.smul_encode]
  exact ⟨_, _, hex, hct, hdec⟩

end Cslib.Crypto.SakaiKasaharaIBE
