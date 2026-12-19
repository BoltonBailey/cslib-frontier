/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
public import CslibFrontier.Init
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.Uniform

/-!
# RFC 8452 AES-GCM-SIV Specification, Tag-Input AXU Bound, and Per-Nonce KDF Reduction

This module formalizes the RFC 8452 `AEAD_AES_128_GCM_SIV` and `AEAD_AES_256_GCM_SIV` misuse-
resistant authenticated encryption algorithms on top of `Polyval.lean` and `AES.Cipher`, together
with their structural correctness, domain-separation theorems, `POLYVAL` tag-input collision bound,
and tight per-nonce KDF PRP-to-PRF reductions. The `NonceBased.MRAE` KDF hop and multi-nonce hybrid
reductions live in `AESGCMSIVHybrid.lean` (keeping this specification module free of the heavy
`NonceBased.MRAE` / `MultiTapeTM` dependency tree), and fixed-parameter strict oracle-PPT efficiency
witnesses live in `AESGCMSIVEfficiency.lean`.

## Specification (RFC 8452 Sections 3–4)

1. **Per-nonce key derivation (`gcmSivDeriveBlock`, `gcmSivDeriveKeys128`,
   `gcmSivDeriveKeys256`):** Encrypts `le32(i) ‖ nonce` (`i ∈ {0..3}` for AES-128, `i ∈ {0..5}` for
   AES-256) and concatenates the first 8 bytes of each output block to obtain `(authKey, encKey)`.
2. **SIV tag computation (`gcmSivTagInput`, `gcmSivTag`):** Computes
   `S = POLYVAL(authKey, gcmSivHashBlocks aad pt)`, XORs the first 12 bytes with `nonce`, clears
   bit 7 of byte 15 (`&&& 0x7f`), and encrypts with `E encKey`.
3. **SIV counter mode (`gcmSivCtrBlock`, `gcmSivCtrEncrypt`):** Sets bit 7 of byte 15 of `tag`
   (`||| 0x80`), increments bytes 0..3 as a 32-bit little-endian counter modulo `2^32`, and XORs
   each 16-byte keystream block with the plaintext/ciphertext.
4. **Canonical `NonceCipher` instantiations:** `gcmSivSingleKeyCipher`, `gcmSivCipher128`,
   `gcmSivCipher256`, `aes128GcmSivCipher`, and `aes256GcmSivCipher` (wired directly to
   `Cslib.Crypto.AES.aes128Encrypt` and `Cslib.Crypto.AES.aes256Encrypt`), proved `Correct` and
   `Tidy`.

## Security Reductions and Defensive Boundary Witnesses

1. **Domain separation & missing-MSB counterexample:** `gcmSivTagInput_ne_gcmSivCtrBlock` proves
   that tag inputs and CTR counter blocks never collide (bit 7 of byte 15 is `0` vs `1`), while
   `exists_gcmSivTagCtrCollision_without_msbMask` witnesses a direct collision when bit-127 masking
   is omitted.
2. **Tag-input AXU collision bound (`prob_gcmSivTagInput_collision_le`):** Transporting
   `prob_polyval_xor_eq_le` across the two preimages of bit-127 clearing (`Δ = 0` and
   `Δ = msbMask`) yields the exact RFC 8452 `2 * ℓ / 2 ^ 128` (`= ℓ / 2 ^ 127`) collision bound
   for `gcmSivTagInput` under a uniform `authKey`.
3. **Per-nonce KDF PRP-to-PRF reductions (`prfAdvantage_gcmSivDeriveKeys128_le`,
   `prfAdvantage_gcmSivDeriveKeys256_le`):** Because the 4 (resp. 6) counter blocks per nonce are
   pairwise disjoint (`gcmSivDeriveBlock_injective`) and half-block truncation is a surjective
   additive homomorphism, under a uniform random function the derived `(authKey, encKey)` table is
   *exactly* uniform (`uniformOfFintype_map_addHom`), yielding tight PRP-to-PRF bounds with exact
   switching terms `(4 * Q).choose 2 / 2 ^ 128` and `(6 * Q).choose 2 / 2 ^ 128`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivHalfBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveKeys128`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveKeys256`: RFC 8452 Section 4 key derivation.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivTagInput`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivTag`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCtrBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCtrEncrypt`,
  `Cslib.Crypto.Protocols.AEAD.Committing.GCMSIVCiphertext`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivSingleKeyCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCipher128`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCipher256`,
  `Cslib.Crypto.Protocols.AEAD.Committing.aes128GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.aes256GcmSivCipher`: canonical RFC 8452 AES-GCM-SIV
  ciphers.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128ToBlockCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256ToBlockCipher`: explicit stateless per-nonce
  KDF PRP-to-PRF reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveBlock_injective`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivTagInput_ne_gcmSivCtrBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.exists_gcmSivTagCtrCollision_without_msbMask`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCtrEncrypt_involutive`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_aes128GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_aes128GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_aes256GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_aes256GcmSivCipher`: specification correctness,
  tidiness, and domain-separation theorems.
* `Cslib.Crypto.Protocols.AEAD.Committing.prob_gcmSivTagInput_collision_le`: exact
  `2 * ℓ / 2 ^ 128` (`= ℓ / 2 ^ 127`) `POLYVAL` tag-input collision bound.
* `Cslib.Crypto.Protocols.AEAD.Committing.prfAdvantage_gcmSivDeriveKeys128_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prfAdvantage_gcmSivDeriveKeys256_le`: tight PRP-to-PRF
  bounds for RFC 8452 per-nonce key derivation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.4.3 (PRP/PRF switching, Theorem 4.4).
* [National Institute of Standards and Technology, *Advanced Encryption Standard (AES)*, FIPS PUB
  197, updated May 2023][NIST2023FIPS197], Section 5.1 (AES-128 and AES-256).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### 1. Exact RFC 8452 AES-GCM-SIV specification -/

section Spec

/-- RFC 8452 Section 4 key-derivation counter block `le32(counter) ‖ nonce` (`counter < 6`). -/
@[expose]
def gcmSivDeriveBlock (nonce : FixedBytes 12) (counter : Fin 6) : FixedBytes 16 :=
  Fin.append (natToFixedBytesLE 4 counter.val) nonce

/-- All RFC 8452 Section 4 key-derivation blocks are pairwise distinct across `(nonce, counter)`. -/
theorem gcmSivDeriveBlock_injective :
    Function.Injective (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2) := by
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  have hi : natToFixedBytesLE 4 i₁.val = natToFixedBytesLE 4 i₂.val :=
    funext fun j => by simpa [gcmSivDeriveBlock] using congrFun h (Fin.castAdd 12 j)
  have hn : n₁ = n₂ :=
    funext fun j => by simpa [gcmSivDeriveBlock] using congrFun h (Fin.natAdd 4 j)
  exact Prod.ext hn (Fin.ext (natToFixedBytesLE_injOn 4
    (lt_trans i₁.isLt (by decide)) (lt_trans i₂.isLt (by decide)) hi))

/-- First 8 bytes of a 16-byte AES output block (RFC 8452 Section 4 key-derivation truncation). -/
@[expose]
def gcmSivHalfBlock (blk : FixedBytes 16) : FixedBytes 8 :=
  fun i => blk ⟨i.val, by omega⟩

/-- Concatenate two 8-byte halves into a 16-byte key. -/
@[expose]
def joinBytes8 (lo hi : FixedBytes 8) : FixedBytes 16 :=
  Fin.append lo hi

/-- Concatenate four 8-byte chunks into a 32-byte key. -/
@[expose]
def joinBytes8Four (b0 b1 b2 b3 : FixedBytes 8) : FixedBytes 32 :=
  Fin.append (Fin.append b0 b1) (Fin.append b2 b3)

/-- RFC 8452 Section 4 per-nonce key derivation for `AEAD_AES_128_GCM_SIV`: derives a 16-byte
`POLYVAL` authentication key and a 16-byte AES-128 encryption key from 4 block-cipher calls. -/
@[expose]
def gcmSivDeriveKeys128 (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 16) (nonce : FixedBytes 12) : FixedBytes 16 × FixedBytes 16 :=
  let h0 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 0))
  let h1 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 1))
  let h2 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 2))
  let h3 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 3))
  (joinBytes8 h0 h1, joinBytes8 h2 h3)

/-- RFC 8452 Section 4 per-nonce key derivation for `AEAD_AES_256_GCM_SIV`: derives a 16-byte
`POLYVAL` authentication key and a 32-byte AES-256 encryption key from 6 block-cipher calls. -/
@[expose]
def gcmSivDeriveKeys256 (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 32) (nonce : FixedBytes 12) : FixedBytes 16 × FixedBytes 32 :=
  let h0 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 0))
  let h1 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 1))
  let h2 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 2))
  let h3 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 3))
  let h4 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 4))
  let h5 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 5))
  (joinBytes8 h0 h1, joinBytes8Four h2 h3 h4 h5)

/-- RFC 8452 Section 4 pre-encryption tag input block: compute
`S = polyval authKey (gcmSivHashBlocks aad pt)`, XOR bytes `0..11` with `nonce`, and clear bit 7
of byte `15` (`&&& 0x7f`). -/
@[expose]
def gcmSivTagInput (authKey : FixedBytes 16) (nonce : FixedBytes 12)
    (aad pt : List Byte) : FixedBytes 16 :=
  let s := polyval authKey (gcmSivHashBlocks aad pt)
  fun i =>
    if h : i.val < 12 then
      xorByte (s i) (nonce ⟨i.val, h⟩)
    else if i.val = 15 then
      ⟨(s i).val &&& 0x7f, Nat.and_lt_two_pow _ (by decide)⟩
    else
      s i

/-- RFC 8452 Section 4 synthetic IV / authentication tag: `E encKey (gcmSivTagInput ...)`. -/
@[expose]
def gcmSivTag {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (authKey : FixedBytes 16) (encKey : KEnc) (nonce : FixedBytes 12)
    (aad pt : List Byte) : FixedBytes 16 :=
  E encKey (gcmSivTagInput authKey nonce aad pt)

/-- RFC 8452 Section 4 CTR-mode counter block at index `blockIdx`: bytes `0..3` hold the 32-bit
little-endian counter `(le32(tag[0..3]) + blockIdx) mod 2^32`, bytes `4..14` copy `tag`, and byte
`15` forces bit 7 to `1` (`||| 0x80`). -/
@[expose]
def gcmSivCtrBlock (tag : FixedBytes 16) (blockIdx : ℕ) : FixedBytes 16 :=
  let c0 := fixedBytesToNatLE (fun i : Fin 4 => tag ⟨i.val, by omega⟩)
  let ctr := natToFixedBytesLE 4 (c0 + blockIdx)
  fun i =>
    if h : i.val < 4 then
      ctr ⟨i.val, h⟩
    else if i.val = 15 then
      ⟨(tag i).val ||| 0x80, Nat.or_lt_two_pow (tag i).isLt (by decide)⟩
    else
      tag i

/-- **RFC 8452 MSB domain separation**: every tag-generation input block has bit 7 of byte `15`
cleared (`false`), whereas every CTR-mode counter block has bit 7 of byte `15` set (`true`), so
tag inputs and counter blocks are unconditionally disjoint. -/
theorem gcmSivTagInput_ne_gcmSivCtrBlock (authKey : FixedBytes 16) (nonce : FixedBytes 12)
    (aad pt : List Byte) (tag : FixedBytes 16) (blockIdx : ℕ) :
    gcmSivTagInput authKey nonce aad pt ≠ gcmSivCtrBlock tag blockIdx := by
  intro h
  have h15 := congrArg (fun b : FixedBytes 16 => (b ⟨15, by decide⟩).val.testBit 7) h
  have hL : (gcmSivTagInput authKey nonce aad pt ⟨15, by decide⟩).val.testBit 7 = false := by
    change ((polyval authKey (gcmSivHashBlocks aad pt) ⟨15, by decide⟩).val &&& 0x7f).testBit 7 =
      false
    rw [Nat.testBit_and, show (0x7f : ℕ).testBit 7 = false by decide, Bool.and_false]
  have hR : (gcmSivCtrBlock tag blockIdx ⟨15, by decide⟩).val.testBit 7 = true := by
    change ((tag ⟨15, by decide⟩).val ||| 0x80).testBit 7 = true
    rw [Nat.testBit_or, show (0x80 : ℕ).testBit 7 = true by decide, Bool.or_true]
  rw [hL, hR] at h15
  cases h15

/-- **Missing-check counterexample (omitting RFC 8452's bit-127 MSB mask)**: if the MSB bit-7 mask
(`0x7f` / `0x80`) is omitted from `gcmSivTagInput` and `gcmSivCtrBlock`, then for every input
`(authKey, nonce, aad, pt)`, setting `tag := tagInputRaw authKey nonce aad pt` makes block `0` of
CTR mode collide identically with the tag-generation block. -/
theorem exists_gcmSivTagCtrCollision_without_msbMask (authKey : FixedBytes 16)
    (nonce : FixedBytes 12) (aad pt : List Byte) :
    let tagInputRaw : FixedBytes 16 :=
      let s := polyval authKey (gcmSivHashBlocks aad pt)
      fun i => if h : i.val < 12 then xorByte (s i) (nonce ⟨i.val, h⟩) else s i
    let ctrBlockRaw : FixedBytes 16 → ℕ → FixedBytes 16 :=
      fun tag blockIdx =>
        let c0 := fixedBytesToNatLE (fun i : Fin 4 => tag ⟨i.val, by omega⟩)
        let ctr := natToFixedBytesLE 4 (c0 + blockIdx)
        fun i => if h : i.val < 4 then ctr ⟨i.val, h⟩ else tag i
    tagInputRaw = ctrBlockRaw tagInputRaw 0 := by
  intro tagInputRaw ctrBlockRaw
  funext i
  dsimp only [ctrBlockRaw]
  split_ifs with hi
  · rw [Nat.add_zero]
    have hrt := congrFun (natToFixedBytesLE_fixedBytesToNatLE
      (fun j : Fin 4 => tagInputRaw ⟨j.val, by omega⟩)) ⟨i.val, hi⟩
    exact hrt.symm
  · rfl

/-- Chunk-wise 16-byte AES-GCM-SIV CTR encryption helper by structural recursion on `fuel`
(so the Lean kernel reduces `aes128GcmSivCipher` directly under `decide +kernel`), starting at
counter `blockIdx`. -/
@[expose]
def gcmSivCtrEncryptAux {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) : ℕ → ℕ → List Byte → List Byte
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, blockIdx, x :: xs =>
    let chunk := (x :: xs).take 16
    let rest := (x :: xs).drop 16
    let ks := (E encKey (gcmSivCtrBlock tag blockIdx)).toList
    xorBytes chunk ks ++ gcmSivCtrEncryptAux E encKey tag fuel (blockIdx + 1) rest

/-- RFC 8452 Section 4 CTR-mode encryption/decryption starting at counter block `0`. -/
@[expose]
def gcmSivCtrEncrypt {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) (input : List Byte) : List Byte :=
  gcmSivCtrEncryptAux E encKey tag input.length 0 input

private theorem length_gcmSivCtrEncryptAux {KEnc : Type}
    (E : KEnc → FixedBytes 16 → FixedBytes 16) (encKey : KEnc) (tag : FixedBytes 16) :
    ∀ (fuel blockIdx : ℕ) (input : List Byte), input.length ≤ fuel →
      (gcmSivCtrEncryptAux E encKey tag fuel blockIdx input).length = input.length
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], _ => rfl
  | fuel + 1, blockIdx, x :: xs, h => by
    simp only [gcmSivCtrEncryptAux, List.length_append, xorBytes_length,
      FixedBytes.length_toList, List.length_take, List.length_cons]
    have hrest : ((x :: xs).drop 16).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at h ⊢; omega
    rw [length_gcmSivCtrEncryptAux E encKey tag fuel (blockIdx + 1) ((x :: xs).drop 16) hrest]
    have hle : min 16 (xs.length + 1) ≤ 16 := Nat.min_le_left _ _
    rw [Nat.min_eq_left hle, List.length_drop, List.length_cons]
    omega

/-- `gcmSivCtrEncrypt` preserves byte length. -/
@[simp, scoped grind =]
theorem length_gcmSivCtrEncrypt {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) (input : List Byte) :
    (gcmSivCtrEncrypt E encKey tag input).length = input.length :=
  length_gcmSivCtrEncryptAux E encKey tag input.length 0 input le_rfl

private theorem gcmSivCtrEncryptAux_involutive {KEnc : Type}
    (E : KEnc → FixedBytes 16 → FixedBytes 16) (encKey : KEnc) (tag : FixedBytes 16) :
    ∀ (fuel blockIdx : ℕ) (input : List Byte), input.length ≤ fuel →
      gcmSivCtrEncryptAux E encKey tag fuel blockIdx
        (gcmSivCtrEncryptAux E encKey tag fuel blockIdx input) = input
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], _ => rfl
  | fuel + 1, blockIdx, x :: xs, h => by
    simp only [gcmSivCtrEncryptAux]
    set chunk := (x :: xs).take 16
    set rest := (x :: xs).drop 16
    set ks := (E encKey (gcmSivCtrBlock tag blockIdx)).toList
    set encChunk := xorBytes chunk ks
    set encRest := gcmSivCtrEncryptAux E encKey tag fuel (blockIdx + 1) rest
    have hrestFuel : rest.length ≤ fuel := by
      simp only [rest, List.length_drop, List.length_cons] at h ⊢; omega
    have hlenChunk : encChunk.length = min 16 (xs.length + 1) := by
      simp only [encChunk, chunk, ks, xorBytes_length, List.length_take, List.length_cons,
        FixedBytes.length_toList]
      exact Nat.min_eq_left (Nat.min_le_left _ _)
    have hne : encChunk ++ encRest ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_append, hlenChunk, List.length_nil] at this
      omega
    cases heq : encChunk ++ encRest with
    | nil => exact absurd heq hne
    | cons y ys =>
      simp only [gcmSivCtrEncryptAux]
      have htake : (y :: ys).take 16 = encChunk := by
        rw [← heq]
        by_cases h16 : 16 ≤ xs.length + 1
        · have hl : encChunk.length = 16 := by rw [hlenChunk]; omega
          rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]
        · have hrest : rest = [] := List.drop_eq_nil_of_le (by simp; omega)
          have her : encRest = [] := by
            cases fuel <;> simp [encRest, hrest, gcmSivCtrEncryptAux]
          rw [her, List.append_nil, List.take_of_length_le (by rw [hlenChunk]; omega)]
      have hdrop : (y :: ys).drop 16 = encRest := by
        rw [← heq]
        by_cases h16 : 16 ≤ xs.length + 1
        · have hl : encChunk.length = 16 := by rw [hlenChunk]; omega
          rw [List.drop_append_of_le_length hl.ge, List.drop_eq_nil_of_le hl.le, List.nil_append]
        · have hrest : rest = [] := List.drop_eq_nil_of_le (by simp; omega)
          have her : encRest = [] := by
            cases fuel <;> simp [encRest, hrest, gcmSivCtrEncryptAux]
          rw [her, List.append_nil, List.drop_eq_nil_of_le (by rw [hlenChunk]; omega)]
      rw [htake, hdrop,
        gcmSivCtrEncryptAux_involutive E encKey tag fuel (blockIdx + 1) rest hrestFuel]
      have hcancel : xorBytes encChunk ks = chunk := by
        simp only [encChunk]
        exact xorBytes_cancel_right (by
          simp only [chunk, ks, List.length_take, List.length_cons, FixedBytes.length_toList]
          exact Nat.min_le_left _ _)
      rw [hcancel]
      exact List.take_append_drop 16 (x :: xs)

/-- RFC 8452 SIV counter mode is an involution on every byte string. -/
@[simp, scoped grind =]
theorem gcmSivCtrEncrypt_involutive {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) (input : List Byte) :
    gcmSivCtrEncrypt E encKey tag (gcmSivCtrEncrypt E encKey tag input) = input := by
  unfold gcmSivCtrEncrypt
  rw [length_gcmSivCtrEncryptAux E encKey tag input.length 0 input le_rfl]
  exact gcmSivCtrEncryptAux_involutive E encKey tag input.length 0 input le_rfl

/-- Sealed RFC 8452 AES-GCM-SIV ciphertext consisting of the CTR-encrypted body and 16-byte SIV
authentication tag (`toBytes = ciphertext ++ tag.toList` matches the RFC 8452 wire format). -/
@[ext]
structure GCMSIVCiphertext where
  /-- CTR-encrypted payload bytes (same byte length as the plaintext). -/
  ciphertext : List Byte
  /-- 16-byte synthetic IV / authentication tag. -/
  tag : FixedBytes 16
deriving DecidableEq

/-- RFC 8452 wire serialization `ciphertext ‖ tag`. -/
@[expose]
def GCMSIVCiphertext.toBytes (ct : GCMSIVCiphertext) : List Byte :=
  ct.ciphertext ++ ct.tag.toList

/-- Single-nonce-key RFC 8452 SIV cipher given pre-derived `(authKey, encKey)` and block cipher
`E`. -/
@[expose]
def gcmSivSingleKeyCipher {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16) :
    NonceCipher (FixedBytes 16 × KEnc) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12)
    where
  encrypt k pt aad nonce :=
    let tag := gcmSivTag E k.1 k.2 nonce aad pt
    let ct := gcmSivCtrEncrypt E k.2 tag pt
    ⟨ct, tag⟩
  decrypt k sealed aad nonce :=
    let pt := gcmSivCtrEncrypt E k.2 sealed.tag sealed.ciphertext
    if gcmSivTag E k.1 k.2 nonce aad pt = sealed.tag then
      some pt
    else
      none

/-- `gcmSivSingleKeyCipher E` satisfies perfect decryption correctness. -/
theorem correct_gcmSivSingleKeyCipher {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16) :
    (gcmSivSingleKeyCipher E).Correct := by
  intro ⟨authKey, encKey⟩ pt aad nonce
  simp [gcmSivSingleKeyCipher]

/-- `gcmSivSingleKeyCipher E` is tidy. -/
theorem tidy_gcmSivSingleKeyCipher {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16) :
    (gcmSivSingleKeyCipher E).Tidy := by
  intro ⟨authKey, encKey⟩ ⟨ct, tag⟩ aad nonce pt h
  simp only [gcmSivSingleKeyCipher] at h ⊢
  split_ifs at h with htag
  · have hpt : gcmSivCtrEncrypt E encKey tag ct = pt := Option.some.inj h
    have hct : gcmSivCtrEncrypt E encKey tag pt = ct := by
      rw [← hpt, gcmSivCtrEncrypt_involutive]
    rw [hpt] at htag
    exact GCMSIVCiphertext.ext (by dsimp only; rw [htag, hct]) htag

/-- Generic per-nonce key-derivation wrapper: derives `kdf k nonce` and delegates to `inner`. -/
@[expose]
def derivedKeyCipher {K K' M D C N : Type} (kdf : K → N → K') (inner : NonceCipher K' M D C N) :
    NonceCipher K M D C N where
  encrypt k m d n := inner.encrypt (kdf k n) m d n
  decrypt k c d n := inner.decrypt (kdf k n) c d n

/-- `derivedKeyCipher` preserves correctness unconditionally. -/
theorem correct_derivedKeyCipher {K K' M D C N : Type} {kdf : K → N → K'}
    {inner : NonceCipher K' M D C N} (h : inner.Correct) : (derivedKeyCipher kdf inner).Correct :=
  fun k m d n => h (kdf k n) m d n

/-- `derivedKeyCipher` preserves tidiness unconditionally. -/
theorem tidy_derivedKeyCipher {K K' M D C N : Type} {kdf : K → N → K'}
    {inner : NonceCipher K' M D C N} (h : inner.Tidy) : (derivedKeyCipher kdf inner).Tidy :=
  fun k c d n m hd => h (kdf k n) c d n m hd

/-- RFC 8452 `AEAD_AES_128_GCM_SIV` parameterized by a 128-bit block cipher `E`. -/
@[expose]
def gcmSivCipher128 (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16) :
    NonceCipher (FixedBytes 16) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  derivedKeyCipher (gcmSivDeriveKeys128 E) (gcmSivSingleKeyCipher E)

/-- RFC 8452 `AEAD_AES_256_GCM_SIV` parameterized by a 256-bit-key block cipher `E`. -/
@[expose]
def gcmSivCipher256 (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16) :
    NonceCipher (FixedBytes 32) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  derivedKeyCipher (gcmSivDeriveKeys256 E) (gcmSivSingleKeyCipher E)

/-- Concrete RFC 8452 `AEAD_AES_128_GCM_SIV` instantiated with FIPS 197 `AES.aes128Encrypt`. -/
@[expose]
def aes128GcmSivCipher :
    NonceCipher (FixedBytes 16) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  gcmSivCipher128 AES.aes128Encrypt

/-- Concrete RFC 8452 `AEAD_AES_256_GCM_SIV` instantiated with FIPS 197 `AES.aes256Encrypt`. -/
@[expose]
def aes256GcmSivCipher :
    NonceCipher (FixedBytes 32) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  gcmSivCipher256 AES.aes256Encrypt

/-- `aes128GcmSivCipher` satisfies perfect decryption correctness. -/
theorem correct_aes128GcmSivCipher : aes128GcmSivCipher.Correct :=
  correct_derivedKeyCipher (correct_gcmSivSingleKeyCipher AES.aes128Encrypt)

/-- `aes128GcmSivCipher` is tidy. -/
theorem tidy_aes128GcmSivCipher : aes128GcmSivCipher.Tidy :=
  tidy_derivedKeyCipher (tidy_gcmSivSingleKeyCipher AES.aes128Encrypt)

/-- `aes256GcmSivCipher` satisfies perfect decryption correctness. -/
theorem correct_aes256GcmSivCipher : aes256GcmSivCipher.Correct :=
  correct_derivedKeyCipher (correct_gcmSivSingleKeyCipher AES.aes256Encrypt)

/-- `aes256GcmSivCipher` is tidy. -/
theorem tidy_aes256GcmSivCipher : aes256GcmSivCipher.Tidy :=
  tidy_derivedKeyCipher (tidy_gcmSivSingleKeyCipher AES.aes256Encrypt)

end Spec

/-! ### 2. RFC 8452 `gcmSivTagInput` `2 * ℓ / 2 ^ 128` (`= ℓ / 2 ^ 127`) AXU collision bound -/

section TagInputCollision

/-- 16-byte mask with `0x80` in byte 15 and `0` elsewhere (bit 127). -/
private def msbMask16 : FixedBytes 16 :=
  fun i => if i.val = 15 then ⟨0x80, by decide⟩ else 0

private theorem byte_xor_eq_zero_or_80_of_and_7f_eq {a b : Byte}
    (h : (a.val &&& 0x7f) = (b.val &&& 0x7f)) :
    xorByte a b = 0 ∨ xorByte a b = ⟨0x80, by decide⟩ := by
  have hmod : a.val % 2 ^ 7 = b.val % 2 ^ 7 := by
    simpa only [show (0x7f : ℕ) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] using h
  have hbits (k : ℕ) : (a.val ^^^ b.val).testBit k =
      if k = 7 then a.val.testBit 7 ^^ b.val.testBit 7 else false := by
    rw [Nat.testBit_xor]
    by_cases hk7 : k < 7
    · have h1 := congrArg (fun n => n.testBit k) hmod
      simp only [Nat.testBit_mod_two_pow, hk7, decide_true, Bool.true_and] at h1
      simp [Nat.ne_of_lt hk7, h1]
    · by_cases heq : k = 7
      · simp [heq]
      · have hlt (x : Byte) : x.val < 2 ^ k :=
          lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [heq, Nat.testBit_lt_two_pow (hlt a), Nat.testBit_lt_two_pow (hlt b)]
  cases h7 : (a.val.testBit 7 ^^ b.val.testBit 7)
  · exact Or.inl (Fin.ext (Nat.eq_of_testBit_eq fun k => by simp [xorByte, hbits, h7]))
  · exact Or.inr (Fin.ext (Nat.eq_of_testBit_eq fun k => by
      change (a.val ^^^ b.val).testBit k = (2 ^ 7 : ℕ).testBit k
      rw [hbits, h7, Nat.testBit_two_pow]
      by_cases hk : k = 7 <;> simp [hk, Ne.symm]))

private theorem xor_polyval_eq_zero_or_msbMask_of_tagInput_eq (H : FixedBytes 16)
    (nonce : FixedBytes 12) (aad₁ pt₁ aad₂ pt₂ : List Byte)
    (h : gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂) :
    xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
        (polyval H (gcmSivHashBlocks aad₂ pt₂)) = (fun _ => 0) ∨
      xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
        (polyval H (gcmSivHashBlocks aad₂ pt₂)) = msbMask16 := by
  set s₁ := polyval H (gcmSivHashBlocks aad₁ pt₁)
  set s₂ := polyval H (gcmSivHashBlocks aad₂ pt₂)
  have hlt15 : ∀ i : Fin 16, i.val ≠ 15 → xorByte (s₁ i) (s₂ i) = 0 := fun i hi15 => by
    have hi := congrFun h i
    by_cases hi12 : i.val < 12
    · simp only [gcmSivTagInput, hi12, ↓reduceDIte] at hi
      have heq : s₁ i = s₂ i := by
        simpa [xorByte_cancel_right] using congrArg (fun b => xorByte b (nonce ⟨i.val, hi12⟩)) hi
      rw [heq, xorByte_self]
    · simp only [gcmSivTagInput, hi12, hi15, ↓reduceDIte, ↓reduceIte] at hi
      change s₁ i = s₂ i at hi
      rw [hi, xorByte_self]
  have h15 := congrFun h ⟨15, by decide⟩
  simp only [gcmSivTagInput, show ¬ (15 : ℕ) < 12 by decide, ↓reduceDIte, ↓reduceIte] at h15
  rcases byte_xor_eq_zero_or_80_of_and_7f_eq (congrArg Fin.val h15) with h0 | h80
  · exact Or.inl (funext fun i => by
      by_cases hi15 : i.val = 15
      · exact (Fin.ext hi15 : i = ⟨15, by decide⟩) ▸ h0
      · exact hlt15 i hi15)
  · exact Or.inr (funext fun i => by
      by_cases hi15 : i.val = 15
      · simpa [xorFixedBytes, msbMask16, hi15] using (Fin.ext hi15 : i = ⟨15, by decide⟩) ▸ h80
      · simpa [xorFixedBytes, msbMask16, hi15] using hlt15 i hi15)

/-- **Exact RFC 8452 `gcmSivTagInput` collision bound**: under a uniform 16-byte `POLYVAL` key
`H`, any two distinct `(aad₁, pt₁) ≠ (aad₂, pt₂)` shorter than `2 ^ 61` bytes with at most `ℓ`
framed blocks collide in `gcmSivTagInput H nonce` with probability at most `2 * ℓ / 2 ^ 128`
(accounting for the two preimages `{0, 0x80 << 120}` of bit-127 clearing). -/
-- game-spelling: exempt[ennreal-in-signature] (toOuterMeasure bound matching IsDeltaUniversalHash)
theorem prob_gcmSivTagInput_collision_le {ℓ : ℕ} (nonce : FixedBytes 12)
    {aad₁ pt₁ aad₂ pt₂ : List Byte} (hne : (aad₁, pt₁) ≠ (aad₂, pt₂))
    (ha₁ : aad₁.length < 2 ^ 61) (hp₁ : pt₁.length < 2 ^ 61)
    (ha₂ : aad₂.length < 2 ^ 61) (hp₂ : pt₂.length < 2 ^ 61)
    (hlen₁ : (gcmSivHashBlocks aad₁ pt₁).length ≤ ℓ)
    (hlen₂ : (gcmSivHashBlocks aad₂ pt₂).length ≤ ℓ) :
    (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
        {H | gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂} ≤
      2 * ((ℓ : ℝ≥0∞) / 2 ^ 128) := by
  let S0 : Set (FixedBytes 16) :=
    {H | xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
      (polyval H (gcmSivHashBlocks aad₂ pt₂)) = fun _ => 0}
  let S1 : Set (FixedBytes 16) :=
    {H | xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
      (polyval H (gcmSivHashBlocks aad₂ pt₂)) = msbMask16}
  have hsub : {H | gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂} ⊆ S0 ∪ S1 :=
    fun H hH => xor_polyval_eq_zero_or_msbMask_of_tagInput_eq H nonce aad₁ pt₁ aad₂ pt₂ hH
  have hle : (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
      {H | gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂} ≤
      (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure S0 +
        (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure S1 :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le S0 S1)
  have hb0 := prob_polyval_xor_eq_le hne ha₁ hp₁ ha₂ hp₂ hlen₁ hlen₂ (fun _ => 0)
  have hb1 := prob_polyval_xor_eq_le hne ha₁ hp₁ ha₂ hp₂ hlen₁ hlen₂ msbMask16
  exact hle.trans (by rw [two_mul]; exact add_le_add hb0 hb1)

end TagInputCollision

/-! ### 3. Tight per-nonce KDF PRP-to-PRF reductions -/

section KdfPRPToPRF

/-- Explicit stateless PRF-to-PRP reduction for RFC 8452 `gcmSivDeriveKeys128`: simulates each
nonce query `n` with 4 block-cipher queries `gcmSivDeriveBlock n 0..3`. -/
@[expose]
def gcmSivKdf128ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)) :
    PRF.Adversary (FixedBytes 16) (FixedBytes 16) :=
  ProbOracleComp.simulate (fun nonce => do
    let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 0)
    let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 1)
    let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 2)
    let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 3)
    return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
      joinBytes8 (gcmSivHalfBlock y2) (gcmSivHalfBlock y3))) D

/-- Explicit stateless PRF-to-PRP reduction for RFC 8452 `gcmSivDeriveKeys256`: simulates each
nonce query `n` with 6 block-cipher queries `gcmSivDeriveBlock n 0..5`. -/
@[expose]
def gcmSivKdf256ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)) :
    PRF.Adversary (FixedBytes 16) (FixedBytes 16) :=
  ProbOracleComp.simulate (fun nonce => do
    let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 0)
    let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 1)
    let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 2)
    let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 3)
    let y4 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 4)
    let y5 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 5)
    return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
      joinBytes8Four (gcmSivHalfBlock y2) (gcmSivHalfBlock y3)
        (gcmSivHalfBlock y4) (gcmSivHalfBlock y5))) D

private theorem isQueryBounded_simulate_mul {Query Query' α : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    {handler : (q : Query) → ProbOracleComp spec' (spec q)} {k Q : ℕ}
    (hhandler : ∀ q, (handler q).IsQueryBounded k)
    {D : ProbOracleComp spec α} (hQ : D.IsQueryBounded Q) :
    (ProbOracleComp.simulate handler D).IsQueryBounded (k * Q) := by
  have hscale : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => k)) D (Q * k) :=
    hQ.mul_of_le fun q => by cases q <;> simp
  simpa [Nat.mul_comm] using
    ProbOracleComp.isCostBounded_simulate (cost := fun _ => k) hhandler hscale

/-- Query budget: `Q` KDF queries become at most `4 * Q` block-cipher queries for AES-128-GCM-SIV.
-/
theorem isQueryBounded_gcmSivKdf128ToBlockCipher
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (gcmSivKdf128ToBlockCipher D).IsQueryBounded (4 * Q) := by
  have hstep : ∀ nonce : FixedBytes 12,
      (do
        let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 0)
        let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 1)
        let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 2)
        let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 3)
        return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
          joinBytes8 (gcmSivHalfBlock y2) (gcmSivHalfBlock y3))).IsQueryBounded 4 := by
    intro nonce
    refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    exact OracleComp.IsCostBounded.pure _ 0
  exact isQueryBounded_simulate_mul hstep hQ

/-- Query budget: `Q` KDF queries become at most `6 * Q` block-cipher queries for AES-256-GCM-SIV.
-/
theorem isQueryBounded_gcmSivKdf256ToBlockCipher
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (gcmSivKdf256ToBlockCipher D).IsQueryBounded (6 * Q) := by
  have hstep : ∀ nonce : FixedBytes 12,
      (do
        let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 0)
        let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 1)
        let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 2)
        let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 3)
        let y4 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 4)
        let y5 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 5)
        return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
          joinBytes8Four (gcmSivHalfBlock y2) (gcmSivHalfBlock y3)
            (gcmSivHalfBlock y4) (gcmSivHalfBlock y5))).IsQueryBounded 6 := by
    intro nonce
    refine ProbOracleComp.isCostBounded_query_bind (n := 5) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 4) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    exact OracleComp.IsCostBounded.pure _ 0
  exact isQueryBounded_simulate_mul hstep hQ

private theorem finAppend_add {m n : ℕ} (a₁ a₂ : FixedBytes m) (b₁ b₂ : FixedBytes n) :
    Fin.append (a₁ + a₂) (b₁ + b₂) = Fin.append a₁ b₁ + Fin.append a₂ b₂ := by
  funext i
  exact Fin.addCases (m := m) (n := n)
    (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i

private theorem finAppend_zero {m n : ℕ} :
    Fin.append (0 : FixedBytes m) (0 : FixedBytes n) = 0 := by
  funext i
  exact Fin.addCases (m := m) (n := n)
    (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i

private theorem joinBytes8_split (x : FixedBytes 16) :
    joinBytes8 (fun j : Fin 8 => x (Fin.castAdd 8 j)) (fun j : Fin 8 => x (Fin.natAdd 8 j)) =
      x := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private theorem joinBytes8Four_split (x : FixedBytes 32) :
    joinBytes8Four
      (fun j : Fin 8 => x ⟨j.val, by omega⟩)
      (fun j : Fin 8 => x ⟨8 + j.val, by omega⟩)
      (fun j : Fin 8 => x ⟨16 + j.val, by omega⟩)
      (fun j : Fin 8 => x ⟨24 + j.val, by omega⟩) = x := by
  funext i
  refine Fin.addCases (m := 16) (n := 16) (fun j => ?_) (fun j => ?_) i
  · rw [joinBytes8Four, Fin.append_left]
    refine Fin.addCases (m := 8) (n := 8) (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      exact congrArg x (Fin.ext (by simp; omega))
  · rw [joinBytes8Four, Fin.append_right]
    refine Fin.addCases (m := 8) (n := 8) (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact congrArg x (Fin.ext (by simp; omega))
    · rw [Fin.append_right]
      exact congrArg x (Fin.ext (by simp; omega))

private def gcmSivKdf128TableHom :
    (FixedBytes 16 → FixedBytes 16) →+ (FixedBytes 12 → FixedBytes 16 × FixedBytes 16) where
  toFun f nonce :=
    (joinBytes8 (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 1))),
      joinBytes8 (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 2)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 3))))
  map_zero' := funext fun _ =>
    Prod.ext (finAppend_zero (m := 8) (n := 8)) (finAppend_zero (m := 8) (n := 8))
  map_add' f g := funext fun nonce =>
    Prod.ext
      (finAppend_add (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 1)))
        (gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 1))))
      (finAppend_add (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 2)))
        (gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 2)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 3)))
        (gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 3))))

private def padHalfTo16 (h : FixedBytes 8) : FixedBytes 16 :=
  Fin.append h (0 : FixedBytes 8)

private theorem gcmSivHalfBlock_padHalfTo16 (h : FixedBytes 8) :
    gcmSivHalfBlock (padHalfTo16 h) = h :=
  funext fun i => by
    change Fin.append h (0 : FixedBytes 8) (Fin.castAdd 8 i) = h i
    exact Fin.append_left h (0 : FixedBytes 8) i

private theorem gcmSivKdf128TableHom_surjective :
    Function.Surjective gcmSivKdf128TableHom := by
  classical
  intro g
  let target : FixedBytes 12 × Fin 6 → FixedBytes 16 := fun (n, i) =>
    match i with
    | ⟨0, _⟩ => padHalfTo16 (fun j => (g n).1 (Fin.castAdd 8 j))
    | ⟨1, _⟩ => padHalfTo16 (fun j => (g n).1 (Fin.natAdd 8 j))
    | ⟨2, _⟩ => padHalfTo16 (fun j => (g n).2 (Fin.castAdd 8 j))
    | ⟨3, _⟩ => padHalfTo16 (fun j => (g n).2 (Fin.natAdd 8 j))
    | _ => 0
  refine ⟨Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0, funext fun n => ?_⟩
  have hAt (i : Fin 6) := gcmSivDeriveBlock_injective.extend_apply target 0 (n, i)
  simp only [gcmSivKdf128TableHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hAt]
  change (joinBytes8 (gcmSivHalfBlock (padHalfTo16 _)) (gcmSivHalfBlock (padHalfTo16 _)),
    joinBytes8 (gcmSivHalfBlock (padHalfTo16 _)) (gcmSivHalfBlock (padHalfTo16 _))) = g n
  simp only [gcmSivHalfBlock_padHalfTo16]
  exact Prod.ext (joinBytes8_split (g n).1) (joinBytes8_split (g n).2)

private def gcmSivKdf256TableHom :
    (FixedBytes 16 → FixedBytes 16) →+ (FixedBytes 12 → FixedBytes 16 × FixedBytes 32) where
  toFun f nonce :=
    (joinBytes8 (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 1))),
      joinBytes8Four (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 2)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 3)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 4)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 5))))
  map_zero' := funext fun _ => by
    refine Prod.ext (finAppend_zero (m := 8) (n := 8)) ?_
    change Fin.append (Fin.append (0 : FixedBytes 8) (0 : FixedBytes 8))
      (Fin.append (0 : FixedBytes 8) (0 : FixedBytes 8)) = (0 : FixedBytes 32)
    rw [finAppend_zero (m := 8) (n := 8), finAppend_zero (m := 16) (n := 16)]
  map_add' f g := funext fun nonce => by
    refine Prod.ext
      (finAppend_add (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 1)))
        (gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 1)))) ?_
    change Fin.append
        (Fin.append (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 2)) +
          gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 2)))
          (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 3)) +
            gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 3))))
        (Fin.append (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 4)) +
          gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 4)))
          (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 5)) +
            gcmSivHalfBlock (g (gcmSivDeriveBlock nonce 5)))) = _
    rw [finAppend_add (m := 8) (n := 8), finAppend_add (m := 8) (n := 8),
      finAppend_add (m := 16) (n := 16)]
    rfl

private theorem gcmSivKdf256TableHom_surjective :
    Function.Surjective gcmSivKdf256TableHom := by
  classical
  intro g
  let target : FixedBytes 12 × Fin 6 → FixedBytes 16 := fun (n, i) =>
    match i with
    | ⟨0, _⟩ => padHalfTo16 (fun j => (g n).1 (Fin.castAdd 8 j))
    | ⟨1, _⟩ => padHalfTo16 (fun j => (g n).1 (Fin.natAdd 8 j))
    | ⟨2, _⟩ => padHalfTo16 (fun j => (g n).2 ⟨j.val, by omega⟩)
    | ⟨3, _⟩ => padHalfTo16 (fun j => (g n).2 ⟨8 + j.val, by omega⟩)
    | ⟨4, _⟩ => padHalfTo16 (fun j => (g n).2 ⟨16 + j.val, by omega⟩)
    | ⟨5, _⟩ => padHalfTo16 (fun j => (g n).2 ⟨24 + j.val, by omega⟩)
  refine ⟨Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0, funext fun n => ?_⟩
  have hAt (i : Fin 6) := gcmSivDeriveBlock_injective.extend_apply target 0 (n, i)
  simp only [gcmSivKdf256TableHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hAt]
  change (joinBytes8 (gcmSivHalfBlock (padHalfTo16 _)) (gcmSivHalfBlock (padHalfTo16 _)),
    joinBytes8Four (gcmSivHalfBlock (padHalfTo16 _)) (gcmSivHalfBlock (padHalfTo16 _))
      (gcmSivHalfBlock (padHalfTo16 _)) (gcmSivHalfBlock (padHalfTo16 _))) = g n
  simp only [gcmSivHalfBlock_padHalfTo16]
  exact Prod.ext (joinBytes8_split (g n).1) (joinBytes8Four_split (g n).2)

/-- Exact real-world simulation for `gcmSivKdf128ToBlockCipher`. -/
theorem eval_prfRealExperiment_gcmSivKdf128ToBlockCipher
    (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16)
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)) :
    ProbComp.eval (PRF.realExperiment E (gcmSivKdf128ToBlockCipher D)) =
      ProbComp.eval (PRF.realExperiment (gcmSivDeriveKeys128 E) D) := by
  simp only [PRF.realExperiment, gcmSivKdf128ToBlockCipher, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rfl

/-- Exact ideal-world equality for `gcmSivKdf128ToBlockCipher`: under a uniform random function
`f : FixedBytes 16 → FixedBytes 16`, the derived `(authKey, encKey)` table is *exactly* uniform. -/
theorem eval_prfIdealExperiment_gcmSivKdf128ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)) :
    ProbComp.eval (PRF.idealExperiment (gcmSivKdf128ToBlockCipher D)) =
      ProbComp.eval (PRF.idealExperiment D) := by
  have hunif := PMF.uniformOfFintype_map_addHom gcmSivKdf128TableHom
    gcmSivKdf128TableHom_surjective
  simp only [PRF.idealExperiment, gcmSivKdf128ToBlockCipher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_simulate, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rw [← hunif, PMF.bind_map]
  rfl

/-- Exact real-world simulation for `gcmSivKdf256ToBlockCipher`. -/
theorem eval_prfRealExperiment_gcmSivKdf256ToBlockCipher
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)) :
    ProbComp.eval (PRF.realExperiment E (gcmSivKdf256ToBlockCipher D)) =
      ProbComp.eval (PRF.realExperiment (gcmSivDeriveKeys256 E) D) := by
  simp only [PRF.realExperiment, gcmSivKdf256ToBlockCipher, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rfl

/-- Exact ideal-world equality for `gcmSivKdf256ToBlockCipher`. -/
theorem eval_prfIdealExperiment_gcmSivKdf256ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)) :
    ProbComp.eval (PRF.idealExperiment (gcmSivKdf256ToBlockCipher D)) =
      ProbComp.eval (PRF.idealExperiment D) := by
  have hunif := PMF.uniformOfFintype_map_addHom gcmSivKdf256TableHom
    gcmSivKdf256TableHom_surjective
  simp only [PRF.idealExperiment, gcmSivKdf256ToBlockCipher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_simulate, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rw [← hunif, PMF.bind_map]
  rfl

private theorem card_fixedBytes16 : Fintype.card (FixedBytes 16) = 2 ^ 128 := by
  rw [Fintype.card_congr fixedBytes16EquivFin, Fintype.card_fin]

/-- **Tight PRP-to-PRF bound for RFC 8452 `AEAD_AES_128_GCM_SIV` per-nonce key derivation**:
for any `Q`-query PRF adversary `D` against `gcmSivDeriveKeys128 (fun k => ⇑(P k))`, its PRF
advantage is at most `PRP.advantage P (gcmSivKdf128ToBlockCipher D) + (4 * Q).choose 2 / 2 ^ 128`.
-/
theorem prfAdvantage_gcmSivDeriveKeys128_le
    (P : FixedBytes 16 → Equiv.Perm (FixedBytes 16))
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (PRF.advantage (gcmSivDeriveKeys128 (fun k => ⇑(P k))) D : ℝ) ≤
      PRP.advantage P (gcmSivKdf128ToBlockCipher D) + ((4 * Q).choose 2 : ℝ) / 2 ^ 128 := by
  have heq : PRF.advantage (gcmSivDeriveKeys128 (fun k => ⇑(P k))) D =
      PRF.advantage (fun k => ⇑(P k)) (gcmSivKdf128ToBlockCipher D) := by
    simp only [PRF.advantage, eval_prfRealExperiment_gcmSivKdf128ToBlockCipher,
      eval_prfIdealExperiment_gcmSivKdf128ToBlockCipher]
  rw [heq]
  have hsw := PRP.prfAdvantage_le_advantage_add P (isQueryBounded_gcmSivKdf128ToBlockCipher hQ)
  rw [card_fixedBytes16] at hsw
  exact_mod_cast hsw

/-- **Tight PRP-to-PRF bound for RFC 8452 `AEAD_AES_256_GCM_SIV` per-nonce key derivation**:
for any `Q`-query PRF adversary `D` against `gcmSivDeriveKeys256 (fun k => ⇑(P k))`, its PRF
advantage is at most `PRP.advantage P (gcmSivKdf256ToBlockCipher D) + (6 * Q).choose 2 / 2 ^ 128`.
-/
theorem prfAdvantage_gcmSivDeriveKeys256_le
    (P : FixedBytes 32 → Equiv.Perm (FixedBytes 16))
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (PRF.advantage (gcmSivDeriveKeys256 (fun k => ⇑(P k))) D : ℝ) ≤
      PRP.advantage P (gcmSivKdf256ToBlockCipher D) + ((6 * Q).choose 2 : ℝ) / 2 ^ 128 := by
  have heq : PRF.advantage (gcmSivDeriveKeys256 (fun k => ⇑(P k))) D =
      PRF.advantage (fun k => ⇑(P k)) (gcmSivKdf256ToBlockCipher D) := by
    simp only [PRF.advantage, eval_prfRealExperiment_gcmSivKdf256ToBlockCipher,
      eval_prfIdealExperiment_gcmSivKdf256ToBlockCipher]
  rw [heq]
  have hsw := PRP.prfAdvantage_le_advantage_add P (isQueryBounded_gcmSivKdf256ToBlockCipher hQ)
  rw [card_fixedBytes16] at hsw
  exact_mod_cast hsw

end KdfPRPToPRF

end Cslib.Crypto.Protocols.AEAD.Committing
