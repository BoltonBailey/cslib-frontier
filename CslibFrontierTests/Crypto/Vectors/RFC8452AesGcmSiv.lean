/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV

/-!
# Official RFC 8452 test vectors (`POLYVAL`, `AEAD_AES_128_GCM_SIV`, `AEAD_AES_256_GCM_SIV`)

Kernel-verified conformance tests (`decide` / `decide +kernel`) against the canonical
`CslibFrontier` definitions in `Polyval.lean` and `AESGCMSIV.lean`. This suite complements the
existing RFC 8452 checks in `CslibFrontierTests.Crypto.CommittingAEADLimits` (Appendix A two-block
`POLYVAL`, Appendix C.1 Vectors 1–2 encrypt/decrypt, and Vector 1 1-bit tag tamper) and the
universal empty-input theorem `polyval_nil` in `Polyval.lean`, adding only non-duplicated coverage:

* **RFC 8452 Appendix A (`POLYVAL`):** intermediate single-block `POLYVAL(H, [X₁])` output and
  multi-block `gcmSivHashBlocks` framing / padding / 64-bit little-endian length blocks.
* **RFC 8452 Appendix C.1 (`AEAD_AES_128_GCM_SIV`):** per-nonce key derivation
  (`gcmSivDeriveKeys128 AES.aes128Encrypt`), official Vector 3 (32-byte multi-block plaintext with
  1-byte AAD through `aes128GcmSivCipher.encrypt`, `aes128GcmSivCipher.decrypt`, and wire
  `GCMSIVCiphertext.toBytes`), and negative tamper rejection for a 1-bit ciphertext flip
  (Vector 2), 1-byte AAD insertion (`[]` → `[0x01]`, Vector 1), and 1-bit nonce flip (Vector 1).
* **RFC 8452 Appendix C.2 (`AEAD_AES_256_GCM_SIV`):** per-nonce key derivation
  (`gcmSivDeriveKeys256 AES.aes256Encrypt`), official Vectors 1–3 (0B/0B, 8B/0B, and 32B/1B
  encrypt, wire serialization, and decrypt), and negative tamper rejection for a 1-bit ciphertext
  flip, 1-bit tag flip, 1-byte AAD insertion (`[]` → `[0x01]`), and 1-bit nonce flip.
* **Security theorem instantiations:** concrete FIPS 197 `Equiv.Perm` wrappers instantiating
  `prfAdvantage_gcmSivDeriveKeys128_le` and `prfAdvantage_gcmSivDeriveKeys256_le` on canonical
  `AES.aes128Encrypt` / `AES.aes256Encrypt`, plus the 4-vector `POLYVAL` AXU / tag-input collision
  instantiation of `isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks`, `prob_polyval_xor_eq_le`,
  and `prob_gcmSivTagInput_collision_le`.
-/

-- This test module verifies the exported RFC 8452 API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC8452AesGcmSiv

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD.Committing Cslib.Probability
open scoped ENNReal

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def flipBit0Byte (b : Byte) : Byte :=
  ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩

private def flipFirstByte : List Byte → List Byte
  | [] => []
  | b :: bs => flipBit0Byte b :: bs

private def flipFirstFixedByte {n : ℕ} (b : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = 0 then flipBit0Byte (b i) else b i

private theorem fixedBytes_eq_ofBytes_of_toList_eq {n : ℕ} {b : FixedBytes n} {xs : List Byte}
    (h : b.toList = xs) : b = ofBytes xs := by
  funext i
  have hi := congrArg (fun l => l.getD i.val 0) h
  simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] at hi
  simpa only [ofBytes, List.getD_eq_getElem?_getD] using hi

private theorem gcmSivDecrypt_eq_none_of_tag_byte0_ne {KEnc : Type}
    {E : KEnc → FixedBytes 16 → FixedBytes 16} {authKey : FixedBytes 16} {encKey : KEnc}
    {sealed : GCMSIVCiphertext} {aad : List Byte} {nonce : FixedBytes 12}
    (h : gcmSivTag E authKey encKey nonce aad
      (gcmSivCtrEncrypt E encKey sealed.tag sealed.ciphertext) 0 ≠ sealed.tag 0) :
    (gcmSivSingleKeyCipher E).decrypt (authKey, encKey) sealed aad nonce = none := by
  simp only [gcmSivSingleKeyCipher]
  split_ifs with heq
  · exact absurd (congrFun heq 0) h
  · rfl

private theorem polyval_gcmSivHashBlocks_empty (H : FixedBytes 16) :
    polyval H (gcmSivHashBlocks [] []) = fun _ => 0 := by
  have hblk : gcmSivHashBlocks [] [] = [fun _ => 0] := by
    simp only [gcmSivHashBlocks, padBytes16ToBlocks, List.length_nil, List.ofFn_zero,
      List.nil_append, List.cons.injEq, and_true]
    funext i
    fin_cases i <;> rfl
  rw [hblk, ← polyval_nil_eq_zero_singleton, polyval_nil]

private theorem gcmSivTagInput_empty (H : FixedBytes 16) (nonce : FixedBytes 12) :
    gcmSivTagInput H nonce [] [] = fun i =>
      if h : i.val < 12 then nonce ⟨i.val, h⟩ else 0 := by
  funext i
  simp only [gcmSivTagInput, polyval_gcmSivHashBlocks_empty]
  split_ifs
  · exact xorByte_zero_left _
  · rfl
  · rfl

private theorem xorByte_flipBit0_left (a b : Byte) :
    xorByte (flipBit0Byte a) b = flipBit0Byte (xorByte a b) := by
  apply Fin.ext
  change (a.val ^^^ 1) ^^^ b.val = (a.val ^^^ b.val) ^^^ 1
  rw [Nat.xor_comm _ b.val, ← Nat.xor_assoc, Nat.xor_comm b.val a.val]

private theorem gcmSivCtrEncrypt_flipFirstByte {KEnc : Type}
    (E : KEnc → FixedBytes 16 → FixedBytes 16) (encKey : KEnc) (tag : FixedBytes 16)
    (b : Byte) (bs : List Byte) :
    gcmSivCtrEncrypt E encKey tag (flipFirstByte (b :: bs)) =
      flipFirstByte (gcmSivCtrEncrypt E encKey tag (b :: bs)) := by
  simp only [gcmSivCtrEncrypt, flipFirstByte, List.length_cons, gcmSivCtrEncryptAux,
    List.take_succ_cons, List.drop_succ_cons]
  cases hks : (E encKey (gcmSivCtrBlock tag 0)).toList with
  | nil =>
    have hlen := FixedBytes.length_toList (E encKey (gcmSivCtrBlock tag 0))
    rw [hks] at hlen
    cases hlen
  | cons k ks =>
    simp only [xorBytes, List.zipWith_cons_cons, List.cons_append, xorByte_flipBit0_left]

/-! ### 1. RFC 8452 Appendix A — intermediate `POLYVAL` and `gcmSivHashBlocks` framing -/

private def appA_H : FixedBytes 16 :=
  ofBytes
    [0x25, 0x62, 0x93, 0x47, 0x58, 0x92, 0x42, 0x76,
     0x1d, 0x31, 0xf8, 0x26, 0xba, 0x4b, 0x75, 0x7b]

private def appA_X1 : FixedBytes 16 :=
  ofBytes
    [0x4f, 0x4f, 0x95, 0x66, 0x8c, 0x83, 0xdf, 0xb6,
     0x40, 0x17, 0x62, 0xbb, 0x2d, 0x01, 0xa2, 0x62]

private def appA_expected_single : List Byte :=
  [0xce, 0xda, 0xc6, 0x45, 0x37, 0xff, 0x50, 0x98,
   0x9c, 0x16, 0x01, 0x15, 0x51, 0x08, 0x6d, 0x77]

/-- RFC 8452 Appendix A: intermediate single-block `POLYVAL(H, [X₁])` output.
(The two-block `POLYVAL(H, [X₁, X₂])` vector is covered in
`CslibFrontierTests.Crypto.CommittingAEADLimits`.) -/
theorem rfc8452_appA_polyval_singleBlock :
    (polyval appA_H [appA_X1]).toList = appA_expected_single := by
  decide +kernel

private def rfc8452_nonce : FixedBytes 12 :=
  ofBytes [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def vec_pt8 : List Byte :=
  [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def vec_aad1 : List Byte := [0x01]

private def vec_pt32 : List Byte :=
  [0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def vec_aad18 : List Byte :=
  [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x02, 0x00]

private def vec_pt20 : List Byte :=
  [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x04, 0x00, 0x00, 0x00]

/-- RFC 8452 Section 4 `gcmSivHashBlocks` framing checks on empty, 1-byte AAD + 32-byte plaintext,
and 18-byte AAD + 20-byte plaintext inputs. -/
theorem rfc8452_gcmSivHashBlocks_framing :
    (gcmSivHashBlocks [] []).map FixedBytes.toList = [List.replicate 16 0] ∧
    (gcmSivHashBlocks vec_aad1 vec_pt32).map FixedBytes.toList =
      [[0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]] ∧
    (gcmSivHashBlocks vec_aad18 vec_pt20).map FixedBytes.toList =
      [[0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
       [0x90, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]] := by
  decide +kernel

/-! ### 2. RFC 8452 Appendix C.1 — `AEAD_AES_128_GCM_SIV` -/

private def c1_key : FixedBytes 16 :=
  ofBytes
    [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def c1_authKey_expected : List Byte :=
  [0xd9, 0xb3, 0x60, 0x27, 0x96, 0x94, 0x94, 0x1a,
   0xc5, 0xdb, 0xc6, 0x98, 0x7a, 0xda, 0x73, 0x77]

private def c1_encKey_expected : List Byte :=
  [0x40, 0x04, 0xa0, 0xdc, 0xd8, 0x62, 0xf2, 0xa5,
   0x73, 0x60, 0x21, 0x9d, 0x2d, 0x44, 0xef, 0x6c]

private def c1_flipNonce_encKey : List Byte :=
  [0xba, 0xef, 0x81, 0xf1, 0x01, 0xd4, 0x77, 0x89,
   0x5d, 0x42, 0xef, 0x84, 0x0a, 0x3f, 0x6b, 0x4c]

private def c1_v1_tag : List Byte :=
  [0xdc, 0x20, 0xe2, 0xd8, 0x3f, 0x25, 0x70, 0x5b,
   0xb4, 0x9e, 0x43, 0x9e, 0xca, 0x56, 0xde, 0x25]

private def c1_v2_ct : List Byte :=
  [0xb5, 0xd8, 0x39, 0x33, 0x0a, 0xc7, 0xb7, 0x86]

private def c1_v2_tag : List Byte :=
  [0x57, 0x87, 0x82, 0xff, 0xf6, 0x01, 0x3b, 0x81,
   0x5b, 0x28, 0x7c, 0x22, 0x49, 0x3a, 0x36, 0x4c]

private def c1_v3_ct : List Byte :=
  [0x62, 0x00, 0x48, 0xef, 0x3c, 0x1e, 0x73, 0xe5,
   0x7e, 0x02, 0xbb, 0x85, 0x62, 0xc4, 0x16, 0xa3,
   0x19, 0xe7, 0x3e, 0x4c, 0xaa, 0xc8, 0xe9, 0x6a,
   0x1e, 0xcb, 0x29, 0x33, 0x14, 0x5a, 0x1d, 0x71]

private def c1_v3_tag : List Byte :=
  [0xe6, 0xaf, 0x6a, 0x7f, 0x87, 0x28, 0x7d, 0xa0,
   0x59, 0xa7, 0x16, 0x84, 0xed, 0x34, 0x98, 0xe1]

/-- RFC 8452 Appendix C.1: per-nonce key derivation `(authKey, encKey)` on canonical
`gcmSivDeriveKeys128 AES.aes128Encrypt`. -/
theorem rfc8452_c1_deriveKeys :
    let derived := gcmSivDeriveKeys128 AES.aes128Encrypt c1_key rfc8452_nonce
    derived.1.toList = c1_authKey_expected ∧ derived.2.toList = c1_encKey_expected := by
  decide +kernel

private theorem c1_deriveKeys_eq :
    gcmSivDeriveKeys128 AES.aes128Encrypt c1_key rfc8452_nonce =
      (ofBytes c1_authKey_expected, ofBytes c1_encKey_expected) :=
  Prod.ext (fixedBytes_eq_ofBytes_of_toList_eq rfc8452_c1_deriveKeys.1)
    (fixedBytes_eq_ofBytes_of_toList_eq rfc8452_c1_deriveKeys.2)

private theorem c1_v2_ct_eq :
    gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_encKey_expected)
      (ofBytes c1_v2_tag) vec_pt8 = c1_v2_ct := by
  decide +kernel

/-- RFC 8452 Appendix C.1 (Vector 3, 32-byte 2-block plaintext, 1-byte AAD): encrypt, wire
serialization, and decrypt. (Vectors 1 and 2 are covered in
`CslibFrontierTests.Crypto.CommittingAEADLimits`.) -/
theorem rfc8452_c1_v3_pt32_aad1 :
    let sealed := aes128GcmSivCipher.encrypt c1_key vec_pt32 vec_aad1 rfc8452_nonce
    sealed.ciphertext = c1_v3_ct ∧
    sealed.tag.toList = c1_v3_tag ∧
    sealed.toBytes = c1_v3_ct ++ c1_v3_tag ∧
    aes128GcmSivCipher.decrypt c1_key ⟨c1_v3_ct, ofBytes c1_v3_tag⟩ vec_aad1 rfc8452_nonce =
      some vec_pt32 := by
  have htagList : (gcmSivTag AES.aes128Encrypt (ofBytes c1_authKey_expected)
      (ofBytes c1_encKey_expected) rfc8452_nonce vec_aad1 vec_pt32).toList = c1_v3_tag := by
    decide +kernel
  have htag := fixedBytes_eq_ofBytes_of_toList_eq htagList
  have hct : gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_encKey_expected)
      (ofBytes c1_v3_tag) vec_pt32 = c1_v3_ct := by
    decide +kernel
  have hpt : gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_encKey_expected)
      (ofBytes c1_v3_tag) c1_v3_ct = vec_pt32 := by
    rw [← hct, gcmSivCtrEncrypt_involutive]
  dsimp only [aes128GcmSivCipher, gcmSivCipher128, derivedKeyCipher, gcmSivSingleKeyCipher]
  rw [c1_deriveKeys_eq]
  dsimp only
  rw [htag, hct, hpt, htag]
  exact ⟨rfl, by decide, by decide, by simp only [↓reduceIte]⟩

/-- RFC 8452 Appendix C.1 negative tamper checks: a 1-bit ciphertext flip (Vector 2), 1-byte AAD
insertion (`[]` → `[0x01]`, Vector 1), or 1-bit nonce flip (Vector 1) causes
`aes128GcmSivCipher.decrypt` to reject with `none`. (1-bit tag tamper on Vector 1 is covered in
`CslibFrontierTests.Crypto.CommittingAEADLimits`.) -/
theorem rfc8452_c1_tamper_reject :
    aes128GcmSivCipher.decrypt c1_key ⟨flipFirstByte c1_v2_ct, ofBytes c1_v2_tag⟩
      [] rfc8452_nonce = none ∧
    aes128GcmSivCipher.decrypt c1_key ⟨[], ofBytes c1_v1_tag⟩
      vec_aad1 rfc8452_nonce = none ∧
    aes128GcmSivCipher.decrypt c1_key ⟨[], ofBytes c1_v1_tag⟩
      [] (flipFirstFixedByte rfc8452_nonce) = none := by
  have hpt2Flip : gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_encKey_expected)
      (ofBytes c1_v2_tag) (flipFirstByte c1_v2_ct) = flipFirstByte vec_pt8 := by
    have hpt2 : gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_encKey_expected)
        (ofBytes c1_v2_tag) c1_v2_ct = vec_pt8 := by
      rw [← c1_v2_ct_eq, gcmSivCtrEncrypt_involutive]
    rw [show c1_v2_ct = 0xb5 :: c1_v2_ct.tail from rfl, gcmSivCtrEncrypt_flipFirstByte]
    exact congrArg flipFirstByte hpt2
  have hFlipEncList : (gcmSivDeriveKeys128 AES.aes128Encrypt c1_key
      (flipFirstFixedByte rfc8452_nonce)).2.toList = c1_flipNonce_encKey := by
    decide +kernel
  have hFlipEnc := fixedBytes_eq_ofBytes_of_toList_eq hFlipEncList
  dsimp only [aes128GcmSivCipher, gcmSivCipher128, derivedKeyCipher]
  rw [c1_deriveKeys_eq]
  refine ⟨gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_, gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_, ?_⟩
  · dsimp only
    rw [hpt2Flip]
    decide +kernel
  · dsimp only
    have hctr0 : gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_encKey_expected)
        (ofBytes c1_v1_tag) [] = [] := rfl
    rw [hctr0]
    decide +kernel
  · change (gcmSivSingleKeyCipher AES.aes128Encrypt).decrypt
      ((gcmSivDeriveKeys128 AES.aes128Encrypt c1_key (flipFirstFixedByte rfc8452_nonce)).1,
        (gcmSivDeriveKeys128 AES.aes128Encrypt c1_key (flipFirstFixedByte rfc8452_nonce)).2)
      ⟨[], ofBytes c1_v1_tag⟩ [] (flipFirstFixedByte rfc8452_nonce) = none
    rw [hFlipEnc]
    refine gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_
    have hctr0 : gcmSivCtrEncrypt AES.aes128Encrypt (ofBytes c1_flipNonce_encKey)
        (ofBytes c1_v1_tag) [] = [] := rfl
    rw [hctr0, gcmSivTag, gcmSivTagInput_empty]
    decide +kernel

/-! ### 3. RFC 8452 Appendix C.2 — `AEAD_AES_256_GCM_SIV` -/

private def c2_key : FixedBytes 32 :=
  ofBytes
    [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def c2_authKey_expected : List Byte :=
  [0xb5, 0xd3, 0xc5, 0x29, 0xdf, 0xaf, 0xac, 0x43,
   0x13, 0x6d, 0x2d, 0x11, 0xbe, 0x28, 0x4d, 0x7f]

private def c2_encKey_expected : List Byte :=
  [0xb9, 0x14, 0xf4, 0x74, 0x2b, 0xe9, 0xe1, 0xd7,
   0xa2, 0xf8, 0x4a, 0xdd, 0xbf, 0x96, 0xde, 0xc3,
   0x45, 0x6e, 0x3c, 0x6c, 0x05, 0xec, 0xc1, 0x57,
   0xcd, 0xbf, 0x07, 0x00, 0xfe, 0xda, 0xd2, 0x22]

private def c2_flipNonce_encKey : List Byte :=
  [0xcf, 0xb4, 0x6f, 0x0c, 0xb8, 0x04, 0xa8, 0x99,
   0xb6, 0xde, 0x72, 0x0d, 0x8b, 0x3f, 0x66, 0x06,
   0xb4, 0xc7, 0xbb, 0x9e, 0x66, 0xf6, 0x6e, 0x90,
   0x8e, 0x22, 0x56, 0xd8, 0xcb, 0x3f, 0xaf, 0x07]

private def c2_v1_tag : List Byte :=
  [0x07, 0xf5, 0xf4, 0x16, 0x9b, 0xbf, 0x55, 0xa8,
   0x40, 0x0c, 0xd4, 0x7e, 0xa6, 0xfd, 0x40, 0x0f]

private def c2_v2_ct : List Byte :=
  [0xc2, 0xef, 0x32, 0x8e, 0x5c, 0x71, 0xc8, 0x3b]

private def c2_v2_tag : List Byte :=
  [0x84, 0x31, 0x22, 0x13, 0x0f, 0x73, 0x64, 0xb7,
   0x61, 0xe0, 0xb9, 0x74, 0x27, 0xe3, 0xdf, 0x28]

private def c2_v3_ct : List Byte :=
  [0x07, 0xda, 0xd3, 0x64, 0xbf, 0xc2, 0xb9, 0xda,
   0x89, 0x11, 0x6d, 0x7b, 0xef, 0x6d, 0xaa, 0xaf,
   0x6f, 0x25, 0x55, 0x10, 0xaa, 0x65, 0x4f, 0x92,
   0x0a, 0xc8, 0x1b, 0x94, 0xe8, 0xba, 0xd3, 0x65]

private def c2_v3_tag : List Byte :=
  [0xae, 0xa1, 0xba, 0xd1, 0x27, 0x02, 0xe1, 0x96,
   0x56, 0x04, 0x37, 0x4a, 0xab, 0x96, 0xdb, 0xbc]

/-- RFC 8452 Appendix C.2: per-nonce key derivation `(authKey, encKey)` on canonical
`gcmSivDeriveKeys256 AES.aes256Encrypt`. -/
theorem rfc8452_c2_deriveKeys :
    let derived := gcmSivDeriveKeys256 AES.aes256Encrypt c2_key rfc8452_nonce
    derived.1.toList = c2_authKey_expected ∧ derived.2.toList = c2_encKey_expected := by
  decide +kernel

private theorem c2_deriveKeys_eq :
    gcmSivDeriveKeys256 AES.aes256Encrypt c2_key rfc8452_nonce =
      (ofBytes c2_authKey_expected, ofBytes c2_encKey_expected) :=
  Prod.ext (fixedBytes_eq_ofBytes_of_toList_eq rfc8452_c2_deriveKeys.1)
    (fixedBytes_eq_ofBytes_of_toList_eq rfc8452_c2_deriveKeys.2)

private theorem c2_v1_tag_eq :
    gcmSivTag AES.aes256Encrypt (ofBytes c2_authKey_expected) (ofBytes c2_encKey_expected)
      rfc8452_nonce [] [] = ofBytes c2_v1_tag := by
  have h : (gcmSivTag AES.aes256Encrypt (ofBytes c2_authKey_expected) (ofBytes c2_encKey_expected)
      rfc8452_nonce [] []).toList = c2_v1_tag := by
    decide +kernel
  exact fixedBytes_eq_ofBytes_of_toList_eq h

private theorem c2_v2_ct_eq :
    gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
      (ofBytes c2_v2_tag) vec_pt8 = c2_v2_ct := by
  decide +kernel

/-- RFC 8452 Appendix C.2 (Vector 1, 0-byte plaintext, 0-byte AAD): encrypt, wire serialization,
and decrypt. -/
theorem rfc8452_c2_v1_empty :
    let sealed := aes256GcmSivCipher.encrypt c2_key [] [] rfc8452_nonce
    sealed.ciphertext = [] ∧
    sealed.tag.toList = c2_v1_tag ∧
    sealed.toBytes = c2_v1_tag ∧
    aes256GcmSivCipher.decrypt c2_key ⟨[], ofBytes c2_v1_tag⟩ [] rfc8452_nonce = some [] := by
  dsimp only [aes256GcmSivCipher, gcmSivCipher256, derivedKeyCipher, gcmSivSingleKeyCipher]
  rw [c2_deriveKeys_eq]
  dsimp only
  have hctr0 : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
      (ofBytes c2_v1_tag) [] = [] := rfl
  rw [c2_v1_tag_eq, hctr0, c2_v1_tag_eq]
  exact ⟨rfl, by decide, by decide, by simp only [↓reduceIte]⟩

/-- RFC 8452 Appendix C.2 (Vector 2, 8-byte plaintext, 0-byte AAD): encrypt and decrypt. -/
theorem rfc8452_c2_v2_pt8_aad0 :
    let sealed := aes256GcmSivCipher.encrypt c2_key vec_pt8 [] rfc8452_nonce
    sealed.ciphertext = c2_v2_ct ∧
    sealed.tag.toList = c2_v2_tag ∧
    aes256GcmSivCipher.decrypt c2_key ⟨c2_v2_ct, ofBytes c2_v2_tag⟩ [] rfc8452_nonce =
      some vec_pt8 := by
  have htagList : (gcmSivTag AES.aes256Encrypt (ofBytes c2_authKey_expected)
      (ofBytes c2_encKey_expected) rfc8452_nonce [] vec_pt8).toList = c2_v2_tag := by
    decide +kernel
  have htag := fixedBytes_eq_ofBytes_of_toList_eq htagList
  have hpt : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
      (ofBytes c2_v2_tag) c2_v2_ct = vec_pt8 := by
    rw [← c2_v2_ct_eq, gcmSivCtrEncrypt_involutive]
  dsimp only [aes256GcmSivCipher, gcmSivCipher256, derivedKeyCipher, gcmSivSingleKeyCipher]
  rw [c2_deriveKeys_eq]
  dsimp only
  rw [htag, c2_v2_ct_eq, hpt, htag]
  exact ⟨rfl, by decide, by simp only [↓reduceIte]⟩

/-- RFC 8452 Appendix C.2 (Vector 3, 32-byte 2-block plaintext, 1-byte AAD): encrypt, wire
serialization, and decrypt. -/
theorem rfc8452_c2_v3_pt32_aad1 :
    let sealed := aes256GcmSivCipher.encrypt c2_key vec_pt32 vec_aad1 rfc8452_nonce
    sealed.ciphertext = c2_v3_ct ∧
    sealed.tag.toList = c2_v3_tag ∧
    sealed.toBytes = c2_v3_ct ++ c2_v3_tag ∧
    aes256GcmSivCipher.decrypt c2_key ⟨c2_v3_ct, ofBytes c2_v3_tag⟩ vec_aad1 rfc8452_nonce =
      some vec_pt32 := by
  have htagList : (gcmSivTag AES.aes256Encrypt (ofBytes c2_authKey_expected)
      (ofBytes c2_encKey_expected) rfc8452_nonce vec_aad1 vec_pt32).toList = c2_v3_tag := by
    decide +kernel
  have htag := fixedBytes_eq_ofBytes_of_toList_eq htagList
  have hct : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
      (ofBytes c2_v3_tag) vec_pt32 = c2_v3_ct := by
    decide +kernel
  have hpt : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
      (ofBytes c2_v3_tag) c2_v3_ct = vec_pt32 := by
    rw [← hct, gcmSivCtrEncrypt_involutive]
  dsimp only [aes256GcmSivCipher, gcmSivCipher256, derivedKeyCipher, gcmSivSingleKeyCipher]
  rw [c2_deriveKeys_eq]
  dsimp only
  rw [htag, hct, hpt, htag]
  exact ⟨rfl, by decide, by decide, by simp only [↓reduceIte]⟩

/-- RFC 8452 Appendix C.2 negative tamper checks: a 1-bit ciphertext flip (Vector 2), 1-bit tag
flip (Vector 1), 1-byte AAD insertion (`[]` → `[0x01]`, Vector 1), or 1-bit nonce flip (Vector 1)
causes `aes256GcmSivCipher.decrypt` to reject with `none`. -/
theorem rfc8452_c2_tamper_reject :
    aes256GcmSivCipher.decrypt c2_key ⟨flipFirstByte c2_v2_ct, ofBytes c2_v2_tag⟩
      [] rfc8452_nonce = none ∧
    aes256GcmSivCipher.decrypt c2_key ⟨[], flipFirstFixedByte (ofBytes c2_v1_tag)⟩
      [] rfc8452_nonce = none ∧
    aes256GcmSivCipher.decrypt c2_key ⟨[], ofBytes c2_v1_tag⟩
      vec_aad1 rfc8452_nonce = none ∧
    aes256GcmSivCipher.decrypt c2_key ⟨[], ofBytes c2_v1_tag⟩
      [] (flipFirstFixedByte rfc8452_nonce) = none := by
  have hpt2Flip : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
      (ofBytes c2_v2_tag) (flipFirstByte c2_v2_ct) = flipFirstByte vec_pt8 := by
    have hpt2 : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
        (ofBytes c2_v2_tag) c2_v2_ct = vec_pt8 := by
      rw [← c2_v2_ct_eq, gcmSivCtrEncrypt_involutive]
    rw [show c2_v2_ct = 0xc2 :: c2_v2_ct.tail from rfl, gcmSivCtrEncrypt_flipFirstByte]
    exact congrArg flipFirstByte hpt2
  have hFlipEncList : (gcmSivDeriveKeys256 AES.aes256Encrypt c2_key
      (flipFirstFixedByte rfc8452_nonce)).2.toList = c2_flipNonce_encKey := by
    decide +kernel
  have hFlipEnc := fixedBytes_eq_ofBytes_of_toList_eq hFlipEncList
  dsimp only [aes256GcmSivCipher, gcmSivCipher256, derivedKeyCipher]
  rw [c2_deriveKeys_eq]
  refine ⟨gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_, gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_,
    gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_, ?_⟩
  · dsimp only
    rw [hpt2Flip]
    decide +kernel
  · dsimp only
    have hctr0 : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
        (flipFirstFixedByte (ofBytes c2_v1_tag)) [] = [] := rfl
    rw [hctr0, c2_v1_tag_eq]
    decide
  · dsimp only
    have hctr0 : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_encKey_expected)
        (ofBytes c2_v1_tag) [] = [] := rfl
    rw [hctr0]
    decide +kernel
  · change (gcmSivSingleKeyCipher AES.aes256Encrypt).decrypt
      ((gcmSivDeriveKeys256 AES.aes256Encrypt c2_key (flipFirstFixedByte rfc8452_nonce)).1,
        (gcmSivDeriveKeys256 AES.aes256Encrypt c2_key (flipFirstFixedByte rfc8452_nonce)).2)
      ⟨[], ofBytes c2_v1_tag⟩ [] (flipFirstFixedByte rfc8452_nonce) = none
    rw [hFlipEnc]
    refine gcmSivDecrypt_eq_none_of_tag_byte0_ne ?_
    have hctr0 : gcmSivCtrEncrypt AES.aes256Encrypt (ofBytes c2_flipNonce_encKey)
        (ofBytes c2_v1_tag) [] = [] := rfl
    rw [hctr0, gcmSivTag, gcmSivTagInput_empty]
    decide +kernel

/-! ### 4. Direct security theorem instantiations on canonical AES-128 / AES-256 -/

private def aes128Perm (k : FixedBytes 16) : Equiv.Perm (FixedBytes 16) where
  toFun := AES.aes128Encrypt k
  invFun := AES.aes128Decrypt k
  left_inv := AES.aes128Decrypt_aes128Encrypt k
  right_inv := AES.aes128Encrypt_aes128Decrypt k

private def aes256Perm (k : FixedBytes 32) : Equiv.Perm (FixedBytes 16) where
  toFun := AES.aes256Encrypt k
  invFun := AES.aes256Decrypt k
  left_inv := AES.aes256Decrypt_aes256Encrypt k
  right_inv := AES.aes256Encrypt_aes256Decrypt k

/-- Direct per-nonce KDF PRP-to-PRF reduction linkage on canonical FIPS 197 `AES.aes128Encrypt`
and `AES.aes256Encrypt` via `prfAdvantage_gcmSivDeriveKeys128_le` and
`prfAdvantage_gcmSivDeriveKeys256_le`, together with concrete non-vacuity (`< 1`) of the switching
terms at `Q = 1`. -/
theorem rfc8452_kdf_prf_bounds_canonical_aes
    (D128 : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16))
    (D256 : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32))
    {Q : ℕ} (hQ128 : D128.IsQueryBounded Q) (hQ256 : D256.IsQueryBounded Q) :
    ((PRF.advantage (gcmSivDeriveKeys128 AES.aes128Encrypt) D128 : ℝ) ≤
      PRP.advantage aes128Perm (gcmSivKdf128ToBlockCipher D128) +
        ((4 * Q).choose 2 : ℝ) / 2 ^ 128) ∧
    ((PRF.advantage (gcmSivDeriveKeys256 AES.aes256Encrypt) D256 : ℝ) ≤
      PRP.advantage aes256Perm (gcmSivKdf256ToBlockCipher D256) +
        ((6 * Q).choose 2 : ℝ) / 2 ^ 128) ∧
    (((4 * 1).choose 2 : ℝ) / 2 ^ 128 < 1) ∧
    (((6 * 1).choose 2 : ℝ) / 2 ^ 128 < 1) := by
  have hc128 : (4 * 1).choose 2 = 6 := by decide
  have hc256 : (6 * 1).choose 2 = 15 := by decide
  have h128 : ((4 * 1).choose 2 : ℝ) / 2 ^ 128 < 1 := by
    rw [hc128]
    norm_num
  have h256 : ((6 * 1).choose 2 : ℝ) / 2 ^ 128 < 1 := by
    rw [hc256]
    norm_num
  exact ⟨prfAdvantage_gcmSivDeriveKeys128_le aes128Perm hQ128,
    prfAdvantage_gcmSivDeriveKeys256_le aes256Perm hQ256, h128, h256⟩

private def rfc8452SampleAad : Fin 4 → List Byte
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => []
  | ⟨2, _⟩ => vec_aad1
  | ⟨3, _⟩ => vec_aad18

private def rfc8452SamplePt : Fin 4 → List Byte
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => vec_pt8
  | ⟨2, _⟩ => vec_pt32
  | ⟨3, _⟩ => vec_pt20

/-- Direct `POLYVAL` AXU / XOR-DUF and tag-input collision bound linkage on the four official
RFC 8452 `(aad, pt)` test-vector pairs (`≤ 5` framed blocks each): instantiates
`isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks`, `prob_polyval_xor_eq_le`, and
`prob_gcmSivTagInput_collision_le` with concrete bounds `5 / 2 ^ 128` and `2 * (4 / 2 ^ 128)`. -/
theorem rfc8452_polyval_axu_and_tagInput_bounds (Δ : FixedBytes 16) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun H x => polyvalBits H (gcmSivHashBlocks (rfc8452SampleAad x) (rfc8452SamplePt x)))
      ((5 : ℝ≥0∞) / 2 ^ 128) ∧
    (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
      {H | xorFixedBytes (polyval H (gcmSivHashBlocks [] []))
        (polyval H (gcmSivHashBlocks vec_aad1 vec_pt32)) = Δ} ≤ (4 : ℝ≥0∞) / 2 ^ 128 ∧
    (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
      {H | gcmSivTagInput H rfc8452_nonce [] [] =
        gcmSivTagInput H rfc8452_nonce vec_aad1 vec_pt32} ≤ 2 * ((4 : ℝ≥0∞) / 2 ^ 128) := by
  have hduf : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun H x => polyvalBits H (gcmSivHashBlocks (rfc8452SampleAad x) (rfc8452SamplePt x)))
      ((5 : ℝ≥0∞) / 2 ^ 128) :=
    isDeltaUniversalHash_polyvalBits_gcmSivHashBlocks rfc8452SampleAad rfc8452SamplePt
      (fun x y ha hp => by
        fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; revert ha hp; decide))
      (fun x => by fin_cases x <;> decide)
      (fun x => by fin_cases x <;> decide)
      (fun x => by fin_cases x <;> decide)
  have hne : (([] : List Byte), ([] : List Byte)) ≠ (vec_aad1, vec_pt32) := by decide
  refine ⟨hduf,
    prob_polyval_xor_eq_le hne (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) Δ,
    prob_gcmSivTagInput_collision_le rfc8452_nonce hne (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩

end CslibFrontierTests.Crypto.Vectors.RFC8452AesGcmSiv
