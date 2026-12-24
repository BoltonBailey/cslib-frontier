/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SFrame.Counterexamples
import CslibFrontier.Crypto.Protocols.SFrame.ForwardSecrecy
import CslibFrontier.Probability.PMF.Uniform

/-!
# RFC 9605 SFrame Kernel-Verified Test Vectors and Non-Vacuity Witnesses

This test module verifies the executable byte-level RFC 9605 specification in
`CslibFrontier.Crypto.Protocols.SFrame.Spec` directly in the Lean kernel (`decide +kernel` /
`rfl`) against official test vectors from RFC 9605, Appendix C and Section 5.2, and provides
concrete non-vacuity / instantiability witnesses for all L2 counterexamples and L3 security
reductions:

1. **Appendix C.1 (Header Encoding/Decoding):** all four config-byte `(X, Y)` flag modes,
   multi-byte boundaries (`0`, `1`, `0xff`, `0x100`, `0x123`, `0x4567`, `2^56`, `2^64 - 1`),
   out-of-range `≥ 2^64` header encoding rejection, canonical decoding rejection of non-minimal
   encodings (`0x80 0x00`, `0x80 0x07`), and trailing ciphertext separation.
2. **Appendix C.2 (AES-128-CTR + Truncated HMAC-SHA-256 AEAD):** exact ciphertext and decryption
   verification for suites `0x0001` (80-bit tag), `0x0002` (64-bit tag), and `0x0003` (32-bit tag),
   tampered-tag rejection, zero-tag rejection, and the exact `2^36`-byte 32-bit block-counter
   uniqueness boundary (`aes128Ctr_numBlocks_le`, `aes128CtrBlock_injective`).
3. **Appendix C.3 (End-to-End SFrame Key Derivation, Salt-XOR Nonce, AAD, and Encryption):** exact
   `sframe_key_label`, `sframe_salt_label`, `sframe_secret`, `sframe_key`, `sframe_salt`, `nonce`,
   and `aad` across all five cipher suites (`0x0001`-`0x0005`), full end-to-end
   `sframeCtrHmacEncrypt` / `sframeCtrHmacDecrypt` for `0x0001`-`0x0003`, `2^36`-byte frame
   boundary acceptance and overflow rejection, and positive/negative salt/key length validation
   regressions for `deriveNonce`, `sframeEncryptWith`, and `sframeDecryptWith`.
4. **Section 5.1-5.2 Key Management:** Sender Keys `KID` bit packing, 64-bit domain boundary
   acceptance and overflow rejection in `senderKeysKid`, HKDF ratchet step length and distinctness,
   MLS Figure 9 `KID` examples, and out-of-range `senderIndex`/`context`/bit-width overflow
   rejection in `mlsKid`.
5. **Non-Vacuity & Instantiability Witnesses:** concrete models satisfying all hypotheses of
   `succProbability_muTruncTagGame_rfc9605_profile`, `advantage_sframeMuIndDollar_le`,
   `baseIndDollarAdv_eq_aeAdv`, `advantage_sframeRatchetFS_le`, and the KID-collision and short-tag
   counterexamples.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SFrame

open scoped NNReal Cslib.Crypto.Protocols.SFrame
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SFrame Cslib.Probability

/-! ## Appendix C.1: Header Encoding/Decoding Vectors (RFC 9605) -/

private def hdrVectors : List (Header × List Byte) := [
  (⟨0x0, 0x0⟩, [0x00]),
  (⟨0x0, 0x1⟩, [0x01]),
  (⟨0x0, 0xff⟩, [0x08, 0xff]),
  (⟨0x0, 0x100⟩, [0x09, 0x01, 0x00]),
  (⟨0x0, 0xffffffffffffffff⟩,
    [0x0f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]),
  (⟨0x1, 0x0⟩, [0x10]),
  (⟨0xff, 0x0⟩, [0x80, 0xff]),
  (⟨0xff, 0xff⟩, [0x88, 0xff, 0xff]),
  (⟨0x123, 0x4567⟩, [0x99, 0x01, 0x23, 0x45, 0x67]),
  (⟨0x0100000000000000, 0x0100000000000000⟩,
    [0xff, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
  (⟨0xffffffffffffffff, 0xffffffffffffffff⟩,
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])
]

/-- RFC 9605 Appendix C.1: every sample `(KID, CTR)` header encodes and decodes identically. -/
theorem rfc9605_c1_headers :
    hdrVectors.all
      (fun p => encodeHeader p.1 == some p.2 && decodeHeader p.2 == some p.1) = true := by
  decide +kernel

/-- RFC 9605 Section 4.3 header domain boundary: out-of-range `KID` or `CTR` (`≥ 2 ^ 64`) is
rejected with `none` by `encodeHeader` (blocking `mod 2 ^ 64` wraparound and aliasing with
`⟨2 ^ 56, 0⟩`), while the maximum 64-bit boundary `⟨2 ^ 64 - 1, 2 ^ 64 - 1⟩` encodes and
round-trips cleanly through `decodeHeader`. -/
theorem rfc9605_header_out_of_range_rejected :
    (∀ h : Header, ¬ h.Valid → encodeHeader h = none) ∧
    encodeHeader ⟨2 ^ 64, 0⟩ = none ∧
    encodeHeader ⟨0, 2 ^ 64⟩ = none ∧
    encodeHeader ⟨7, 2 ^ 64 + 8⟩ = none ∧
    encodeHeader ⟨2 ^ 64 + 2 ^ 56, 0⟩ = none ∧
    (encodeHeader ⟨2 ^ 64 - 1, 2 ^ 64 - 1⟩).bind decodeHeader = some ⟨2 ^ 64 - 1, 2 ^ 64 - 1⟩ ∧
    (∃ hdr, encodeHeader ⟨2 ^ 56, 0⟩ = some hdr ∧ 1 ≤ hdr.length ∧ hdr.length ≤ 17) := by
  refine ⟨fun h hn => by grind, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, decodeHeader_encodeHeader (by decide +kernel), ?_⟩
  obtain ⟨hdr, hhdr⟩ := Option.isSome_iff_exists.mp
    ((encodeHeader_isSome_iff ⟨2 ^ 56, 0⟩).mpr (by decide +kernel))
  exact ⟨hdr, hhdr, length_encodeHeader_bounds hhdr⟩

/-- RFC 9605 Section 4.3 canonical rejection: non-minimal extended encodings and truncated headers
are rejected by `decodeHeader`. -/
theorem rfc9605_header_nonminimal_rejected :
    decodeHeader [] = none ∧
    decodeHeader [0x80, 0x00] = none ∧
    decodeHeader [0x80, 0x07] = none ∧
    decodeHeader [0x08, 0x07] = none ∧
    decodeHeader [0x90, 0x00, 0x08] = none ∧
    decodeHeader [0x99, 0x01, 0x23] = none := by
  decide +kernel

/-! ## Appendix C.2: AES-128-CTR + Truncated HMAC-SHA-256 AEAD Vectors (RFC 9605) -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

private def c2Key : List Byte := byteRange 0x00 48
private def c2Nonce : List Byte := byteRange 0x10 12
private def c2AAD : List Byte := asciiBytes "IETF SFrame WG"
private def c2PT : List Byte := asciiBytes "draft-ietf-sframe-enc"

private def c2CT_80 : List Byte := [
  0x63, 0x39, 0xaf, 0x04, 0xad, 0xa1, 0xd0, 0x64,
  0x68, 0x8a, 0x44, 0x2b, 0x8d, 0xc6, 0x9d, 0x5b,
  0x6b, 0xfa, 0x40, 0xf4, 0xbe, 0xf0, 0x58, 0x3e,
  0x80, 0x81, 0x06, 0x9c, 0xc6, 0x07, 0x05
]

private def c2CT_64 : List Byte := [
  0x63, 0x39, 0xaf, 0x04, 0xad, 0xa1, 0xd0, 0x64,
  0x68, 0x8a, 0x44, 0x2b, 0x8d, 0xc6, 0x9d, 0x5b,
  0x6b, 0xfa, 0x40, 0xf4, 0xbe, 0x6e, 0x93, 0xb7,
  0xda, 0x07, 0x69, 0x27, 0xbb
]

private def c2CT_32 : List Byte := [
  0x63, 0x39, 0xaf, 0x04, 0xad, 0xa1, 0xd0, 0x64,
  0x68, 0x8a, 0x44, 0x2b, 0x8d, 0xc6, 0x9d, 0x5b,
  0x6b, 0xfa, 0x40, 0xf4, 0xbe, 0x09, 0x48, 0x05,
  0x09
]

/-- RFC 9605 Appendix C.2 (`0x0001`, 80-bit tag): exact encryption, decryption, and tamper
rejection verified in the Lean kernel. -/
theorem rfc9605_c2_suite0001 :
    ctrHmacEncrypt 10 c2Key c2Nonce c2AAD c2PT = some c2CT_80 ∧
    ctrHmacDecrypt 10 c2Key c2Nonce c2AAD c2CT_80 = some c2PT ∧
    ctrHmacDecrypt 10 c2Key c2Nonce c2AAD (c2CT_80.set 30 0x04) = none := by
  decide +kernel

/-- RFC 9605 Appendix C.2 (`0x0002`, 64-bit tag): exact encryption and decryption. -/
theorem rfc9605_c2_suite0002 :
    ctrHmacEncrypt 8 c2Key c2Nonce c2AAD c2PT = some c2CT_64 ∧
    ctrHmacDecrypt 8 c2Key c2Nonce c2AAD c2CT_64 = some c2PT := by
  decide +kernel

/-- RFC 9605 Appendix C.2 (`0x0003`, 32-bit tag): exact encryption and decryption. -/
theorem rfc9605_c2_suite0003 :
    ctrHmacEncrypt 4 c2Key c2Nonce c2AAD c2PT = some c2CT_32 ∧
    ctrHmacDecrypt 4 c2Key c2Nonce c2AAD c2CT_32 = some c2PT := by
  decide +kernel

/-- RFC 9605 Section 4.5.1 tag byte-0 tamper rejection: mutating byte `0` of the truncated HMAC
tag (offset `21`, immediately after the 21-byte inner ciphertext) is rejected across all three
CTR+HMAC suites (`0x0001`, `0x0002`, `0x0003`). -/
theorem rfc9605_c2_tag_byte0_tamper_rejected :
    ctrHmacDecrypt 10 c2Key c2Nonce c2AAD (c2CT_80.set 21 0xf1) = none ∧
    ctrHmacDecrypt 8 c2Key c2Nonce c2AAD (c2CT_64.set 21 0x6f) = none ∧
    ctrHmacDecrypt 4 c2Key c2Nonce c2AAD (c2CT_32.set 21 0x08) = none := by
  decide +kernel

/-- Client check for `ctrHmacDecrypt_sound` and `ctrHmacDecrypt_eq_none_of_tag_ne`: accepting
`c2CT_32` certifies its exact 4-byte tag (including byte `0`), and mutating tag byte `0` is
rejected via `ctrHmacDecrypt_eq_none_of_tag_ne`. -/
theorem rfc9605_ctrHmacDecrypt_sound_client :
    (∃ expectedTag,
      computeCtrHmacTag 4 (deriveCtrHmacSubkeys c2Key).2 c2Nonce c2AAD
        (c2CT_32.take (c2CT_32.length - 4)) = some expectedTag ∧
      c2CT_32.drop (c2CT_32.length - 4) = expectedTag) ∧
    ctrHmacDecrypt 4 c2Key c2Nonce c2AAD (c2CT_32.set 21 0x08) = none := by
  obtain ⟨-, -, -, -, -, -, expectedTag, htag, heq, -⟩ :=
    ctrHmacDecrypt_sound rfc9605_c2_suite0003.2
  have htake : (c2CT_32.set 21 0x08).take ((c2CT_32.set 21 0x08).length - 4) =
      c2CT_32.take (c2CT_32.length - 4) := by decide
  refine ⟨⟨expectedTag, htag, heq⟩, ctrHmacDecrypt_eq_none_of_tag_ne (htake ▸ htag) ?_⟩
  rw [← heq]
  decide

/-- RFC 9605 Section 4.5.1 32-bit block-counter and tag-length boundary witnesses:
* Positive boundary: `pt` of exact length `2 ^ 36 = 16 * 2 ^ 32` (`2 ^ 32` AES blocks) is accepted
  by `ctrHmacEncrypt`, `aes128Ctr_numBlocks_le` bounds block indices to `< 2 ^ 32`, and
  `aes128CtrBlock_injective` separates block `2 ^ 32 - 1` of one 12-byte nonce from block `0` of
  the successor nonce.
* Negative boundaries: `pt` of length `2 ^ 36 + 1` or `2 ^ 36 + 16` is rejected with `none` by
  `ctrHmacEncrypt`, inner ciphertext of length `2 ^ 36 + 1` is rejected with `none` by
  `ctrHmacDecrypt`, and zero-length tags (`tagLen = 0`) are rejected by both. -/
theorem rfc9605_ctrHmac_length_and_tag_boundaries
    {ptMax ptOver1 ptOverBlock ctOver : List Byte}
    (hmax : ptMax.length = 2 ^ 36) (hover1 : ptOver1.length = 2 ^ 36 + 1)
    (hoverBlock : ptOverBlock.length = 2 ^ 36 + 16) (hctOver : ctOver.length = 2 ^ 36 + 11) :
    let nonce1 : List Byte := c2Nonce.set 11 (c2Nonce[11]! + 1)
    (ctrHmacEncrypt 10 c2Key c2Nonce c2AAD ptMax).isSome = true ∧
    ptMax.length ⌈/⌉ 16 ≤ 2 ^ 32 ∧
    natToFixedBytesBE 16 (os2ip c2Nonce * 2 ^ 32 + (2 ^ 32 - 1)) ≠
      natToFixedBytesBE 16 (os2ip nonce1 * 2 ^ 32 + 0) ∧
    ctrHmacEncrypt 10 c2Key c2Nonce c2AAD ptOver1 = none ∧
    ctrHmacEncrypt 10 c2Key c2Nonce c2AAD ptOverBlock = none ∧
    ctrHmacDecrypt 10 c2Key c2Nonce c2AAD ctOver = none ∧
    ctrHmacEncrypt 0 c2Key c2Nonce c2AAD c2PT = none ∧
    ctrHmacDecrypt 0 c2Key c2Nonce c2AAD c2CT_32 = none := by
  intro nonce1
  have hdecOver : ctrHmacDecrypt 10 c2Key c2Nonce c2AAD ctOver = none := by
    cases h : ctrHmacDecrypt 10 c2Key c2Nonce c2AAD ctOver with
    | none => rfl
    | some _ =>
      have hle := (ctrHmacDecrypt_sound h).2.2.2.2.2.1
      omega
  have hneq : natToFixedBytesBE 16 (os2ip c2Nonce * 2 ^ 32 + (2 ^ 32 - 1)) ≠
      natToFixedBytesBE 16 (os2ip nonce1 * 2 ^ 32 + 0) := by
    intro heq
    have hidx := (aes128CtrBlock_injective (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) heq).2
    omega
  refine ⟨(ctrHmacEncrypt_isSome_iff 10 c2Key c2Nonce c2AAD ptMax).mpr
      ⟨by decide, by decide, by decide, by decide, by omega, by decide +kernel⟩,
    aes128Ctr_numBlocks_le (by omega), hneq,
    ctrHmacEncrypt_eq_none_of_length_gt (by omega),
    ctrHmacEncrypt_eq_none_of_length_gt (by omega),
    hdecOver, by decide, by decide⟩

private example :
    (ctrHmacEncrypt 10 c2Key c2Nonce c2AAD (List.replicate (2 ^ 36) 0)).isSome = true ∧
    ctrHmacEncrypt 10 c2Key c2Nonce c2AAD (List.replicate (2 ^ 36 + 1) 0) = none ∧
    ctrHmacDecrypt 10 c2Key c2Nonce c2AAD (List.replicate (2 ^ 36 + 11) 0) = none := by
  have h := rfc9605_ctrHmac_length_and_tag_boundaries
    (ptMax := List.replicate (2 ^ 36) 0) (ptOver1 := List.replicate (2 ^ 36 + 1) 0)
    (ptOverBlock := List.replicate (2 ^ 36 + 16) 0) (ctOver := List.replicate (2 ^ 36 + 11) 0)
    List.length_replicate List.length_replicate List.length_replicate List.length_replicate
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## Appendix C.3: End-to-End SFrame Encryption/Decryption Vectors (RFC 9605) -/

private def c3BaseKey : List Byte := byteRange 0x00 16
private def c3Header : Header := ⟨0x0123, 0x4567⟩
private def c3Metadata : List Byte := asciiBytes "IETF SFrame WG"
private def c3PT : List Byte := asciiBytes "draft-ietf-sframe-enc"

private def c3Secret256 : List Byte := [
  0xd9, 0x26, 0x95, 0x2c, 0xa8, 0xb7, 0xec, 0x4a,
  0x95, 0x94, 0x1d, 0x1a, 0xda, 0x3a, 0x52, 0x03,
  0xce, 0xff, 0x8c, 0xce, 0xee, 0x34, 0xf5, 0x74,
  0xd2, 0x39, 0x09, 0xeb, 0x31, 0x4c, 0x40, 0xc0
]

private def c3Key0001 : List Byte := [
  0x3f, 0x7d, 0x9a, 0x7c, 0x83, 0xae, 0x8e, 0x1c,
  0x8a, 0x11, 0xae, 0x69, 0x5a, 0xb5, 0x93, 0x14,
  0xb3, 0x67, 0xe3, 0x59, 0xfa, 0xda, 0xc7, 0xb9,
  0xc4, 0x6b, 0x2b, 0xc6, 0xf8, 0x1f, 0x46, 0xe1,
  0x6b, 0x96, 0xf0, 0x81, 0x18, 0x68, 0xd5, 0x94,
  0x02, 0xb7, 0xe8, 0x70, 0x10, 0x27, 0x20, 0xb3
]

private def c3Salt0001 : List Byte :=
  [0x50, 0xb2, 0x93, 0x29, 0xa0, 0x4d, 0xc0, 0xf1, 0x84, 0xac, 0x31, 0x68]

private def c3Nonce0001 : List Byte :=
  [0x50, 0xb2, 0x93, 0x29, 0xa0, 0x4d, 0xc0, 0xf1, 0x84, 0xac, 0x74, 0x0f]

private def c3CT0001 : List Byte := [
  0x99, 0x01, 0x23, 0x45, 0x67, 0x44, 0x94, 0x08,
  0xb6, 0xf4, 0x90, 0x08, 0x61, 0x65, 0xb9, 0xd6,
  0xf6, 0x2b, 0x24, 0xae, 0x1a, 0x59, 0xa5, 0x64,
  0x86, 0xb4, 0xae, 0x8e, 0xd0, 0x36, 0xb8, 0x89,
  0x12, 0xe2, 0x4f, 0x11
]

private def c3CT0002 : List Byte := [
  0x99, 0x01, 0x23, 0x45, 0x67, 0x3f, 0x31, 0x43,
  0x8d, 0xb4, 0xd0, 0x94, 0x34, 0xe4, 0x3a, 0xfa,
  0x0f, 0x8a, 0x2f, 0x00, 0x86, 0x7a, 0x2b, 0xe0,
  0x85, 0x04, 0x6a, 0x9f, 0x5c, 0xb4, 0xf1, 0x01,
  0xd6, 0x07
]

private def c3CT0003 : List Byte := [
  0x99, 0x01, 0x23, 0x45, 0x67, 0x17, 0xfc, 0x8a,
  0xf2, 0x8a, 0x5a, 0x69, 0x5a, 0xfc, 0xfc, 0x6c,
  0x8d, 0xf6, 0x35, 0x8a, 0x17, 0xe2, 0x6b, 0x2f,
  0xcb, 0x3b, 0xae, 0x32, 0xe4, 0x43
]

private def c3Key0004 : List Byte := [
  0xd3, 0x4f, 0x54, 0x7f, 0x4c, 0xa4, 0xf9, 0xa7,
  0x44, 0x70, 0x06, 0xfe, 0x7f, 0xcb, 0xf7, 0x68
]

private def c3Salt0004 : List Byte :=
  [0x75, 0x23, 0x4e, 0xde, 0xfe, 0x07, 0x81, 0x90, 0x26, 0x75, 0x18, 0x16]

private def c3Nonce0004 : List Byte :=
  [0x75, 0x23, 0x4e, 0xde, 0xfe, 0x07, 0x81, 0x90, 0x26, 0x75, 0x5d, 0x71]

private def c3Key0005 : List Byte := [
  0xd3, 0xe2, 0x7b, 0x0d, 0x4a, 0x5a, 0xe9, 0xe5,
  0x5d, 0xf0, 0x1a, 0x70, 0xe6, 0xd4, 0xd2, 0x8d,
  0x96, 0x9b, 0x24, 0x6e, 0x29, 0x36, 0xf4, 0xb7,
  0xa5, 0xd9, 0xb4, 0x94, 0xda, 0x6b, 0x96, 0x33
]

private def c3Salt0005 : List Byte :=
  [0x84, 0x99, 0x1c, 0x16, 0x7b, 0x8c, 0xd2, 0x3c, 0x93, 0x70, 0x8e, 0xc7]

private def c3Nonce0005 : List Byte :=
  [0x84, 0x99, 0x1c, 0x16, 0x7b, 0x8c, 0xd2, 0x3c, 0x93, 0x70, 0xcb, 0xa0]

/-- RFC 9605 Appendix C.3 (`0x0001`): `sframe_secret`, `deriveKeySalt`, salt-XOR `nonce`, and
end-to-end `sframeCtrHmacEncrypt`/`sframeCtrHmacDecrypt` verified in the Lean kernel. -/
theorem rfc9605_c3_suite0001 :
    deriveSecret .aes128CtrHmacSha256_80 c3BaseKey = c3Secret256 ∧
    deriveKeySalt .aes128CtrHmacSha256_80 0x123 c3BaseKey = some ⟨c3Key0001, c3Salt0001⟩ ∧
    deriveNonce 12 c3Salt0001 0x4567 = some c3Nonce0001 ∧
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey c3Header c3Metadata c3PT =
      some c3CT0001 ∧
    sframeCtrHmacDecrypt .aes128CtrHmacSha256_80
      (fun k => if k == 0x123 then some c3BaseKey else none) c3Metadata c3CT0001 = some c3PT := by
  decide +kernel

/-- RFC 9605 Appendix C.3 (`0x0002`, 64-bit tag): full end-to-end encryption and decryption. -/
theorem rfc9605_c3_suite0002 :
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_64 c3BaseKey c3Header c3Metadata c3PT =
      some c3CT0002 ∧
    sframeCtrHmacDecrypt .aes128CtrHmacSha256_64
      (fun k => if k == 0x123 then some c3BaseKey else none) c3Metadata c3CT0002 = some c3PT := by
  decide +kernel

/-- RFC 9605 Appendix C.3 (`0x0003`, 32-bit tag): full end-to-end encryption, decryption, and
byte-0 tag tamper rejection (offset `26` = 5-byte header + 21-byte inner ciphertext). -/
theorem rfc9605_c3_suite0003 :
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_32 c3BaseKey c3Header c3Metadata c3PT =
      some c3CT0003 ∧
    sframeCtrHmacDecrypt .aes128CtrHmacSha256_32
      (fun k => if k == 0x123 then some c3BaseKey else none) c3Metadata c3CT0003 = some c3PT ∧
    sframeCtrHmacDecrypt .aes128CtrHmacSha256_32
      (fun k => if k == 0x123 then some c3BaseKey else none) c3Metadata
      (c3CT0003.set 26 0xaf) = none := by
  decide +kernel

/-- RFC 9605 Appendix C.3 (`0x0004` and `0x0005`, GCM suites): exact HKDF-SHA-256 / HKDF-SHA-512
key, salt, and salt-XOR nonce vectors verified in the Lean kernel. -/
theorem rfc9605_c3_gcm_key_derivation :
    deriveKeySalt .aes128GcmSha256_128 0x123 c3BaseKey = some ⟨c3Key0004, c3Salt0004⟩ ∧
    deriveNonce 12 c3Salt0004 0x4567 = some c3Nonce0004 ∧
    deriveKeySalt .aes256GcmSha512_128 0x123 c3BaseKey = some ⟨c3Key0005, c3Salt0005⟩ ∧
    deriveNonce 12 c3Salt0005 0x4567 = some c3Nonce0005 := by
  decide +kernel

/-- End-to-end `sframeCtrHmacEncrypt` plaintext-cap regression: accepts a symbolic `2 ^ 36`-byte
frame (and round-trips via `sframeCtrHmacDecrypt_encrypt`) while rejecting `2 ^ 36 + 16`-byte
frames across distinct valid counters so cross-nonce AES-CTR counter carry cannot occur. -/
theorem rfc9605_sframeCtrHmac_max_plaintext_boundary
    {ptMax ptOver : List Byte} (hmax : ptMax.length = 2 ^ 36) (hover : 2 ^ 36 < ptOver.length) :
    (∃ sfCt,
      sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 0⟩ [] ptMax = some sfCt ∧
      sframeCtrHmacDecrypt .aes128CtrHmacSha256_80
        (fun k => if k = 0x123 then some c3BaseKey else none) [] sfCt = some ptMax) ∧
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 0⟩ [] ptOver = none ∧
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 1⟩ [] ptOver = none := by
  have hhdr : encodeHeader ⟨0x123, 0⟩ = some [0x90, 0x01, 0x23] := by decide
  have hkm : deriveKeySalt .aes128CtrHmacSha256_80 0x123 c3BaseKey =
      some ⟨c3Key0001, c3Salt0001⟩ := rfc9605_c3_suite0001.2.1
  have hnonce : deriveNonce 12 c3Salt0001 0 = some c3Salt0001 := by decide +kernel
  obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp
    ((ctrHmacEncrypt_isSome_iff 10 c3Key0001 c3Salt0001
      (frameAAD [0x90, 0x01, 0x23] []) ptMax).mpr
      ⟨by decide, by decide, by decide, by decide, by omega, by decide +kernel⟩)
  have hsf : sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 0⟩ [] ptMax =
      some ([0x90, 0x01, 0x23] ++ ct) := by
    simp only [sframeCtrHmacEncrypt, CipherSuite.isCtrHmac, CipherSuite.nonceLen,
      CipherSuite.tagLen, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, hhdr, hkm, hnonce,
      hct, Option.bind_some]
  have rejectOver : ∀ ctr : ℕ,
      sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, ctr⟩ [] ptOver = none := by
    intro ctr
    cases h : sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, ctr⟩ [] ptOver with
    | none => rfl
    | some _ =>
      simp only [sframeCtrHmacEncrypt, CipherSuite.isCtrHmac, ↓reduceIte, Option.bind_eq_bind,
        Option.pure_def, Option.bind_eq_some_iff] at h
      rcases h with ⟨_, _, _, _, _, _, _, hct', _⟩
      rw [ctrHmacEncrypt_eq_none_of_length_gt hover] at hct'
      cases hct'
  exact ⟨⟨[0x90, 0x01, 0x23] ++ ct, hsf, sframeCtrHmacDecrypt_encrypt (by simp) hsf⟩,
    rejectOver 0, rejectOver 1⟩

private example :
    (∃ sfCt,
      sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 0⟩ []
        (List.replicate (2 ^ 36) 0) = some sfCt) ∧
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 0⟩ []
      (List.replicate (2 ^ 36 + 16) 0) = none ∧
    sframeCtrHmacEncrypt .aes128CtrHmacSha256_80 c3BaseKey ⟨0x123, 1⟩ []
      (List.replicate (2 ^ 36 + 16) 0) = none := by
  have h := rfc9605_sframeCtrHmac_max_plaintext_boundary
    (ptMax := List.replicate (2 ^ 36) 0) (ptOver := List.replicate (2 ^ 36 + 16) 0)
    List.length_replicate (by rw [List.length_replicate]; omega)
  exact ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2.1, h.2.2⟩

/-- RFC 9605 Section 4.4.3 salt-length validation in `deriveNonce`: empty, short (including 4-byte
and 11-byte), and overlong (13-byte) salts are rejected across every cipher suite and counter, while
valid 12-byte salts produce exact 12-byte distinct nonces at boundary counters `0` and `2 ^ 64 - 1`
and reject counter overflow `256 ^ 12`. -/
theorem rfc9605_deriveNonce_salt_length_validation :
    (∀ (suite : CipherSuite) (salt : List Byte) (ctr : ℕ),
      salt.length ≠ suite.nonceLen → deriveNonce suite.nonceLen salt ctr = none) ∧
    deriveNonce 12 [] 0 = none ∧
    deriveNonce 12 [0x01, 0x02, 0x03, 0x04] 0 = none ∧
    deriveNonce 12 [0x01, 0x02, 0x03, 0x04] (2 ^ 64 - 1) = none ∧
    deriveNonce 12 (c3Salt0001.take 11) 0x4567 = none ∧
    deriveNonce 12 (c3Salt0001 ++ [0x00]) 0x4567 = none ∧
    deriveNonce 12 c3Salt0001 (256 ^ 12) = none ∧
    (∃ n₀ n₁,
      deriveNonce 12 c3Salt0001 0 = some n₀ ∧
      deriveNonce 12 c3Salt0001 (2 ^ 64 - 1) = some n₁ ∧
      n₀.length = 12 ∧ n₁.length = 12 ∧ n₀ ≠ n₁) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro suite salt ctr hne
    cases h : deriveNonce suite.nonceLen salt ctr with
    | none => rfl
    | some _ =>
      exact absurd ((deriveNonce_isSome_iff suite.nonceLen salt ctr).mp
        (by simp only [h, Option.isSome_some])).1 hne
  · obtain ⟨n₀, hn₀⟩ := Option.isSome_iff_exists.mp
      ((deriveNonce_isSome_iff 12 c3Salt0001 0).mpr (by decide))
    obtain ⟨n₁, hn₁⟩ := Option.isSome_iff_exists.mp
      ((deriveNonce_isSome_iff 12 c3Salt0001 (2 ^ 64 - 1)).mpr (by decide))
    refine ⟨n₀, n₁, hn₀, hn₁, deriveNonce_length hn₀, deriveNonce_length hn₁, fun heq => ?_⟩
    have hctr : (0 : ℕ) = 2 ^ 64 - 1 := deriveNonce_injective hn₀ (heq ▸ hn₁)
    omega

/-- RFC 9605 Sections 4.4.2–4.4.4 and 4.5 key/salt length rejection in `sframeEncryptWith` and
`sframeDecryptWith`: for every `NonceCipher` and every RFC 9605 `CipherSuite`, short 4-byte salts
(with either a 1-byte key or a valid `suite.keyLen`-byte key), empty keys/salts, off-by-one key
lengths, overlong 13-byte salts, and invalid headers are rejected with `none`. -/
theorem rfc9605_sframeEncryptDecryptWith_invalid_lengths_rejected
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (suite : CipherSuite) (h : Header) (metadata pt sframeCt : List Byte) :
    let shortKm : KeyMaterial := ⟨[0x99], [0x01, 0x02, 0x03, 0x04]⟩
    let shortSaltValidKeyKm : KeyMaterial :=
      ⟨List.replicate suite.keyLen 0, [0x01, 0x02, 0x03, 0x04]⟩
    let emptyKm : KeyMaterial := ⟨[], []⟩
    let shortKeyKm : KeyMaterial := ⟨List.replicate (suite.keyLen - 1) 0, c3Salt0001⟩
    let longKeyKm : KeyMaterial := ⟨List.replicate (suite.keyLen + 1) 0, c3Salt0001⟩
    let longSaltKm : KeyMaterial := ⟨List.replicate suite.keyLen 0, c3Salt0001 ++ [0x00]⟩
    let validKm : KeyMaterial := ⟨List.replicate suite.keyLen 0, c3Salt0001⟩
    sframeEncryptWith E suite (fun _ => some shortKm) h metadata pt = none ∧
    sframeDecryptWith E suite (fun _ => some shortKm) metadata sframeCt = none ∧
    sframeEncryptWith E suite (fun _ => some shortSaltValidKeyKm) h metadata pt = none ∧
    sframeDecryptWith E suite (fun _ => some shortSaltValidKeyKm) metadata sframeCt = none ∧
    sframeEncryptWith E suite (fun _ => some emptyKm) h metadata pt = none ∧
    sframeDecryptWith E suite (fun _ => some emptyKm) metadata sframeCt = none ∧
    sframeEncryptWith E suite (fun _ => some shortKeyKm) h metadata pt = none ∧
    sframeDecryptWith E suite (fun _ => some shortKeyKm) metadata sframeCt = none ∧
    sframeEncryptWith E suite (fun _ => some longKeyKm) h metadata pt = none ∧
    sframeDecryptWith E suite (fun _ => some longKeyKm) metadata sframeCt = none ∧
    sframeEncryptWith E suite (fun _ => some longSaltKm) h metadata pt = none ∧
    sframeDecryptWith E suite (fun _ => some longSaltKm) metadata sframeCt = none ∧
    sframeEncryptWith E suite (fun _ => some validKm) ⟨0, 2 ^ 64⟩ metadata pt = none := by
  intro shortKm shortSaltValidKeyKm emptyKm shortKeyKm longKeyKm longSaltKm validKm
  have reject : ∀ km : KeyMaterial, km.key.length ≠ suite.keyLen ∨ km.salt.length ≠ suite.nonceLen →
      sframeEncryptWith E suite (fun _ => some km) h metadata pt = none ∧
      sframeDecryptWith E suite (fun _ => some km) metadata sframeCt = none := by
    intro km hbad
    constructor
    · cases he : sframeEncryptWith E suite (fun _ => some km) h metadata pt with
      | none => rfl
      | some _ =>
        obtain ⟨-, km', hkm', hk, hs⟩ :=
          (sframeEncryptWith_isSome_iff E suite (fun _ => some km) h metadata pt).mp
            (by simp only [he, Option.isSome_some])
        cases hkm'
        rcases hbad with hne | hne
        · exact absurd hk hne
        · exact absurd hs hne
    · cases hd : sframeDecryptWith E suite (fun _ => some km) metadata sframeCt with
      | none => rfl
      | some _ =>
        obtain ⟨-, -, -, km', -, -, -, -, hkm', hk, hs, -, -⟩ := sframeDecryptWith_sound hd
        cases hkm'
        rcases hbad with hne | hne
        · exact absurd hk hne
        · exact absurd hs hne
  have hkeyPos : 0 < suite.keyLen := by cases suite <;> decide
  have h1 := reject shortKm (Or.inr (by simp only [shortKm, suite.nonceLen_eq]; decide))
  have h1b := reject shortSaltValidKeyKm
    (Or.inr (by simp only [shortSaltValidKeyKm, suite.nonceLen_eq]; decide))
  have h2 := reject emptyKm (Or.inr (by simp only [emptyKm, suite.nonceLen_eq]; decide))
  have h3 := reject shortKeyKm (Or.inl (by simp only [shortKeyKm, List.length_replicate]; omega))
  have h4 := reject longKeyKm (Or.inl (by simp only [longKeyKm, List.length_replicate]; omega))
  have h5 := reject longSaltKm (Or.inr (by simp only [longSaltKm, suite.nonceLen_eq]; decide))
  refine ⟨h1.1, h1.2, h1b.1, h1b.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, ?_⟩
  cases he : sframeEncryptWith E suite (fun _ => some validKm) ⟨0, 2 ^ 64⟩ metadata pt with
  | none => rfl
  | some _ =>
    have hv := ((sframeEncryptWith_isSome_iff E suite (fun _ => some validKm)
      ⟨0, 2 ^ 64⟩ metadata pt).mp (by simp only [he, Option.isSome_some])).1
    exact absurd hv.2 (by decide)

/-- Positive regression for `sframeEncryptWith` and `sframeDecryptWith` across all five RFC 9605
cipher suites (including GCM suites `0x0004` and `0x0005` as well as CTR+HMAC suites): exact
`suite.keyLen`-byte keys and 12-byte salts succeed at boundary counters `0` and `2 ^ 64 - 1` and
round-trip through `sframeDecryptWith`. -/
theorem rfc9605_sframeEncryptDecryptWith_valid_roundtrip
    {E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (hE : E.Correct) (suite : CipherSuite) (metadata pt : List Byte) :
    let km : KeyMaterial := ⟨List.replicate suite.keyLen 0x5a, c3Salt0001⟩
    let keyStore : ℕ → Option KeyMaterial := fun k => if k = 0 then some km else none
    (∃ ct₀,
      sframeEncryptWith E suite keyStore ⟨0, 0⟩ metadata pt = some ct₀ ∧
      sframeDecryptWith E suite keyStore metadata ct₀ = some pt) ∧
    (∃ ct₁,
      sframeEncryptWith E suite keyStore ⟨0, 2 ^ 64 - 1⟩ metadata pt = some ct₁ ∧
      sframeDecryptWith E suite keyStore metadata ct₁ = some pt) := by
  intro km keyStore
  have hlen : km.key.length = suite.keyLen ∧ km.salt.length = suite.nonceLen :=
    ⟨by simp only [km, List.length_replicate], by simp only [km, suite.nonceLen_eq]; decide⟩
  obtain ⟨ct₀, hct₀⟩ := Option.isSome_iff_exists.mp
    ((sframeEncryptWith_isSome_iff E suite keyStore ⟨0, 0⟩ metadata pt).mpr
      ⟨by decide, km, rfl, hlen.1, hlen.2⟩)
  obtain ⟨ct₁, hct₁⟩ := Option.isSome_iff_exists.mp
    ((sframeEncryptWith_isSome_iff E suite keyStore ⟨0, 2 ^ 64 - 1⟩ metadata pt).mpr
      ⟨by decide, km, rfl, hlen.1, hlen.2⟩)
  exact ⟨⟨ct₀, hct₀, sframeDecryptWith_encryptWith hE suite keyStore hct₀⟩,
    ⟨ct₁, hct₁, sframeDecryptWith_encryptWith hE suite keyStore hct₁⟩⟩

/-! ## Section 5.1–5.2: Sender Keys Ratchet and MLS Figure 9 KID Vectors (RFC 9605) -/

/-- RFC 9605 Section 5.2, Figure 9 (`E = 4`, `S = 6`) MLS `KID` packing examples. -/
theorem rfc9605_fig9_mls_kids :
    mlsKid 6 4 0 3 14 = some 0x3e ∧
    mlsKid 6 4 0 7 14 = some 0x7e ∧
    mlsKid 6 4 0 20 14 = some 0x14e ∧
    mlsKid 6 4 0 3 15 = some 0x3f ∧
    mlsKid 6 4 0 5 15 = some 0x5f ∧
    mlsKid 6 4 2 2 16 = some 0x820 ∧
    mlsKid 6 4 3 2 16 = some 0xc20 ∧
    mlsKid 6 4 0 33 17 = some 0x211 ∧
    mlsKid 6 4 0 51 17 = some 0x331 := by
  decide

/-- RFC 9605 Section 5.2 MLS `KID` overflow rejection and 64-bit boundary witnesses: out-of-range
`senderIndex ≥ 2 ^ sBits` (which would otherwise carry into `context` bits), bit widths
`sBits + eBits > 64`, and out-of-range `context ≥ 2 ^ (64 - (sBits + eBits))` return `none`, while
the exact 64-bit upper boundary packs to `some (2 ^ 64 - 1)` and satisfies `mlsKid_lt_two_pow_64`,
`mlsKid_extract`, and `mlsKid_injective`. -/
theorem rfc9605_mlsKid_bounds_and_overflow_rejected :
    (∀ sBits eBits context senderIndex epoch : ℕ,
      2 ^ sBits ≤ senderIndex → mlsKid sBits eBits context senderIndex epoch = none) ∧
    mlsKid 4 4 0 16 5 = none ∧
    mlsKid 4 4 2 17 9 = none ∧
    mlsKid 8 8 0 256 42 = none ∧
    mlsKid 3 5 1 8 19 = none ∧
    mlsKid 32 33 0 0 0 = none ∧
    mlsKid 6 4 (2 ^ 54) 0 0 = none ∧
    mlsKid 6 4 (2 ^ 54 - 1) 63 15 = some (2 ^ 64 - 1) ∧
    (∀ kid, mlsKid 6 4 (2 ^ 54 - 1) 63 15 = some kid →
      kid < 2 ^ 64 ∧ (kid >>> 4) % (1 <<< 6) = 63 ∧ kid >>> 10 = 2 ^ 54 - 1) ∧
    (∀ c₁ c₂ s₁ s₂ e₁ e₂ kid,
      mlsKid 4 4 c₁ s₁ e₁ = some kid → mlsKid 4 4 c₂ s₂ e₂ = some kid →
      c₁ = c₂ ∧ s₁ = s₂) := by
  refine ⟨fun s e c i ep hge => by rw [← Option.not_isSome_iff_eq_none]; grind,
    by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    by decide +kernel, ?_, ?_⟩
  · intro kid hkid
    have hex := mlsKid_extract hkid
    exact ⟨mlsKid_lt_two_pow_64 hkid, hex.2.1, hex.2.2⟩
  · intro c₁ c₂ s₁ s₂ e₁ e₂ kid h₁ h₂
    have hinj := mlsKid_injective h₁ h₂
    exact ⟨hinj.1, hinj.2.1⟩

/-- RFC 9605 Section 5.1 Sender Keys `KID` packing (including positive 64-bit boundary vectors at
`rBits = 0`, `rBits = 4`, `rBits = 64` and negative out-of-domain rejections at
`keyGen = 2 ^ (64 - rBits)` and `rBits = 65`) and ratchet distinctness check. -/
theorem rfc9605_sender_keys_ratchet_check :
    senderKeysKid 4 2 19 = some 0x23 ∧
    senderKeysKid 4 (2 ^ 60 - 1) 15 = some (2 ^ 64 - 1) ∧
    senderKeysKid 64 0 (2 ^ 64 - 1) = some (2 ^ 64 - 1) ∧
    senderKeysKid 64 0 (2 ^ 64 + 7) = some 7 ∧
    senderKeysKid 0 (2 ^ 64 - 1) 42 = some (2 ^ 64 - 1) ∧
    senderKeysKid 4 (2 ^ 60) 3 = none ∧
    senderKeysKid 64 1 0 = none ∧
    senderKeysKid 65 0 (2 ^ 64) = none ∧
    senderKeysKid 65 0 0 = none ∧
    senderKeysKid 0 (2 ^ 64) 0 = none ∧
    (ratchetBaseKey .aes128CtrHmacSha256_80 c3BaseKey).length = 32 ∧
    ratchetBaseKey .aes128CtrHmacSha256_80 c3BaseKey ≠ c3BaseKey := by
  decide +kernel

/-- RFC 9605 Section 5.1 Sender Keys `KID` overflow rejection, 64-bit header/KDF compatibility,
field extraction, injectivity, and Figure 7 / Figure 8 agreement witnesses. -/
theorem rfc9605_senderKeysKid_bounds_and_overflow_rejected :
    (∀ rBits keyGen ratchetStep : ℕ,
      2 ^ (64 - rBits) ≤ keyGen → senderKeysKid rBits keyGen ratchetStep = none) ∧
    (∀ rBits keyGen ratchetStep : ℕ,
      64 < rBits → senderKeysKid rBits keyGen ratchetStep = none) ∧
    (∀ kid, senderKeysKid 4 (2 ^ 60 - 1) 15 = some kid →
      kid < 2 ^ 64 ∧ kid >>> 4 = 2 ^ 60 - 1 ∧ kid % (1 <<< 4) = 15) ∧
    (∀ rBits g₁ g₂ r₁ r₂ kid₁ kid₂,
      senderKeysKid rBits g₁ r₁ = some kid₁ → senderKeysKid rBits g₂ r₂ = some kid₂ →
      kid₁ % 2 ^ 64 = kid₂ % 2 ^ 64 →
      g₁ = g₂ ∧ r₁ % (1 <<< rBits) = r₂ % (1 <<< rBits)) ∧
    (∀ rBits keyGen ratchetStep ctr kid,
      senderKeysKid rBits keyGen ratchetStep = some kid → ctr < 2 ^ 64 →
      mlsKid 0 rBits keyGen 0 ratchetStep = some kid ∧
      (encodeHeader ⟨kid, ctr⟩).isSome ∧
      (deriveKeySalt .aes128CtrHmacSha256_80 kid c3BaseKey).isSome) := by
  refine ⟨fun r g s hge => by rw [← Option.not_isSome_iff_eq_none]; grind,
    fun r g s hgt => by rw [← Option.not_isSome_iff_eq_none]; grind, ?_, ?_, ?_⟩
  · intro kid hkid
    have hex := senderKeysKid_extract hkid
    exact ⟨senderKeysKid_lt_two_pow_64 hkid, hex.1, hex.2⟩
  · intro r g₁ g₂ r₁ r₂ kid₁ kid₂ h₁ h₂ hmod
    rw [Nat.mod_eq_of_lt (senderKeysKid_lt_two_pow_64 h₁),
      Nat.mod_eq_of_lt (senderKeysKid_lt_two_pow_64 h₂)] at hmod
    exact senderKeysKid_injective h₁ (hmod ▸ h₂)
  · intro r g s ctr kid hkid hctr
    have hlt := senderKeysKid_lt_two_pow_64 hkid
    refine ⟨(senderKeysKid_eq_mlsKid r g s).symm.trans hkid,
      (encodeHeader_isSome_iff ⟨kid, ctr⟩).mpr ⟨hlt, hctr⟩,
      (deriveKeySalt_isSome_iff .aes128CtrHmacSha256_80 kid c3BaseKey).mpr hlt⟩

/-! ## Non-Vacuity & Instantiability Witnesses for L2 Counterexamples and L3 Reductions -/

private def witnessEtMScheme :
    SFrameEtMScheme 2 256 32 (BitVec 8) (BitVec 8) (BitVec 8) (Fin 3)
      (BitVec 8 × BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8)
      (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8 × BitVec 8 × BitVec 8) where
  extract k lbl := k ^^^ lbl
  extractLabel := 0#8
  expand prk lbl := (prk ^^^ BitVec.ofNat 8 lbl.val, prk)
  keyLabel _ := 0
  saltLabel _ := 1
  splitKey := id
  toSalt := Prod.fst
  deriveNonce s ctr := s ^^^ ctr
  enc k n pt := k ^^^ n ^^^ pt
  authInput n aad ct := (n, aad, ct)
  fullMac ak ai := BitVec.zeroExtend 256 (ak ^^^ ai.1 ^^^ ai.2.1 ^^^ ai.2.2)

private def witnessVerAdversary :
    MuTruncTagAdversary 2 (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) 32 := do
  let _ ← ProbOracleComp.query
    (spec := muTruncTagSpec 2 (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) 32)
    (Sum.inr ⟨0, 0#8, 0#8, 0#8, 0#32⟩)
  return ()

/-- Concrete non-vacuity witness for `succProbability_muTruncTagGame_rfc9605_profile` at `u = 2`,
`τ = 32`, `fullBits = 256`, `q_v = 1`: all scheme, uniformity, injectivity, and query-bound
hypotheses are jointly satisfiable. -/
theorem nonvacuity_muTruncTag_rfc9605_32 :
    Experiment.succProbability
        (muTruncTagGame witnessEtMScheme (ProbComp.uniform (BitVec 8)) witnessVerAdversary) ≤
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessEtMScheme.extract
        (muTruncTagToExtract witnessEtMScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j witnessVerAdversary)) +
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessEtMScheme.expand
        (muTruncTagToExpand witnessEtMScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j witnessVerAdversary)) +
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessEtMScheme.fullMac
        (muTruncTagToMAC witnessEtMScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 256)) j witnessVerAdversary)) +
      (1 : ℝ≥0) / (2 ^ 32 : ℝ≥0) := by
  have hAuthInj : ∀ s : BitVec 8,
      Set.InjOn (fun ((ctr, aad, ct) : BitVec 8 × BitVec 8 × BitVec 8) =>
        witnessEtMScheme.authInput (witnessEtMScheme.deriveNonce s ctr) aad ct) Set.univ := by
    intro s ⟨c₁, a₁, t₁⟩ _ ⟨c₂, a₂, t₂⟩ _ h
    simp only [witnessEtMScheme, Prod.mk.injEq] at h
    have hc : c₁ = c₂ := by
      have h' := congrArg (s ^^^ ·) h.1
      simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h'
    exact Prod.ext hc (Prod.ext h.2.1 h.2.2)
  have hV : IsMuVerQueryBounded witnessVerAdversary 1 :=
    (OracleComp.IsCostBounded.bind
      (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (Sum.inr (Sum.inr
          ({ user := 0, ctr := 0#8, aad := 0#8, ct := 0#8, tag := 0#32 } :
            MuVerQuery 2 (BitVec 8) (BitVec 8) (BitVec 8) 32))))
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  simpa only [Nat.cast_one] using
    succProbability_muTruncTagGame_rfc9605_profile (Or.inl rfl) witnessEtMScheme
      (fun _ => by dsimp [witnessEtMScheme]; decide)
      (by simp [witnessEtMScheme, PMF.map_id]) PMF.uniformOfFintype_prod_map_fst hAuthInj
      (ProbComp.eval_uniform (BitVec 8)) (ProbComp.eval_uniform (BitVec 8))
      (ProbComp.eval_uniform (BitVec 8)) (ProbComp.eval_uniform (BitVec 8))
      (ProbComp.eval_uniform (BitVec 8)) (ProbComp.eval_uniform (BitVec 256)) hV
      (ProbOracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> simp) _)

private def witnessNonceCipher :
    NonceCipher (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) where
  encrypt k m _ n := m ^^^ k ^^^ n
  decrypt k c _ n := some (c ^^^ n ^^^ k)

private theorem witnessNonceCipher_correct : witnessNonceCipher.Correct := by
  intro k m d n
  simp only [witnessNonceCipher]
  congr 1
  rw [BitVec.xor_assoc (m ^^^ k) n n, BitVec.xor_self, BitVec.xor_zero,
    BitVec.xor_assoc m k k, BitVec.xor_self, BitVec.xor_zero]

private def witnessAeadScheme :
    SFrameAeadScheme 2 (BitVec 8) (BitVec 8) (BitVec 8) (Fin 3)
      (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) where
  extract k lbl := k ^^^ lbl
  extractLabel := 0#8
  expand prk lbl := prk ^^^ BitVec.ofNat 8 lbl.val
  keyLabel _ := 0
  saltLabel _ := 1
  toAeadKey := id
  toSalt := id
  deriveNonce s ctr := s ^^^ ctr
  baseAead := witnessNonceCipher
  validMsg _ := true

private def witnessRatchetScheme :
    SFrameRatchetScheme 2 (BitVec 8) (BitVec 8) (BitVec 8) (Fin 3)
      (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) where
  aead := witnessAeadScheme
  ratchetLabel := 2
  toNextBaseKey := id

private def witnessCpaAdversary :
    ProbOracleComp (fun _ : MuEncQuery 2 (BitVec 8) (BitVec 8) (BitVec 8) => Option (BitVec 8))
      Bool :=
  ProbOracleComp.query
    (spec := fun _ : MuEncQuery 2 (BitVec 8) (BitVec 8) (BitVec 8) => Option (BitVec 8))
    ⟨0, 0#8, 0#8, 0#8⟩ >>= fun _ => pure false

private def witnessBaseAdversary :
    ProbOracleComp (fun _ : NonceCipher.EncQuery (BitVec 8) (BitVec 8) (BitVec 8) =>
      Option (BitVec 8)) Bool :=
  pure false

/-- Concrete non-vacuity witness for `advantage_sframeMuIndDollar_le` and
`baseIndDollarAdv_eq_aeAdv` on a correct `NonceCipher` and 2-user `SFrameAeadScheme`. -/
theorem nonvacuity_sframeMuIndDollar_and_ae :
    witnessNonceCipher.Correct ∧
    (Game.advantage
        (ProbComp.eval (sframeMuIndDollarReal witnessAeadScheme (ProbComp.uniform (BitVec 8))
          witnessCpaAdversary))
        (ProbComp.eval (sframeMuIndDollarIdeal witnessAeadScheme
          (fun _ => ProbComp.uniform (BitVec 8)) witnessCpaAdversary)) ≤
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessAeadScheme.extract
        (sframeMuCpaToExtract witnessAeadScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j witnessCpaAdversary)) +
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessAeadScheme.expand
        (sframeMuCpaToExpand witnessAeadScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8)) j
          witnessCpaAdversary)) +
      (∑ j : Fin 2, baseIndDollarAdv witnessAeadScheme.baseAead (ProbComp.uniform (BitVec 8))
        (fun _ => ProbComp.uniform (BitVec 8)) witnessAeadScheme.validMsg
        (sframeMuCpaToBaseAead witnessAeadScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (fun _ => ProbComp.uniform (BitVec 8)) j
          witnessCpaAdversary))) ∧
    (baseIndDollarAdv witnessNonceCipher (ProbComp.uniform (BitVec 8))
        (fun _ => ProbComp.uniform (BitVec 8)) (fun _ => true) witnessBaseAdversary =
      Game.advantage
        (ProbComp.eval (witnessNonceCipher.aeRealExperiment (ProbComp.uniform (BitVec 8))
          (fun _ => true) (fun _ => true) (indDollarToAE witnessBaseAdversary)))
        (ProbComp.eval (NonceCipher.aeIdealExperiment (fun _ => ProbComp.uniform (BitVec 8))
          (fun _ => true) (fun _ => true) (indDollarToAE witnessBaseAdversary)))) := by
  have hNonceInj : ∀ s : BitVec 8, Set.InjOn (witnessAeadScheme.deriveNonce s) Set.univ := by
    intro s c₁ _ c₂ _ h
    have h' := congrArg (s ^^^ ·) h
    simpa only [witnessAeadScheme, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h'
  refine ⟨witnessNonceCipher_correct, ?_, baseIndDollarAdv_eq_aeAdv _ _ _ _ _⟩
  exact advantage_sframeMuIndDollar_le witnessAeadScheme
    (fun _ => by dsimp [witnessAeadScheme]; decide)
    (by simp [witnessAeadScheme, PMF.map_id]) (by simp [witnessAeadScheme, PMF.map_id]) hNonceInj
    (ProbComp.eval_uniform (BitVec 8)) (ProbComp.eval_uniform (BitVec 8))
    (ProbComp.eval_uniform (BitVec 8)) (ProbComp.eval_uniform (BitVec 8))
    (fun _ => ProbComp.uniform (BitVec 8))
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)

/-- Concrete non-vacuity witness for `advantage_sframeRatchetFS_le` over 2 ratcheted epochs with
post-compromise key disclosure. -/
theorem nonvacuity_sframeRatchetFS :
    Game.advantage
        (ProbComp.eval (sframeRatchetFSReal witnessRatchetScheme (ProbComp.uniform (BitVec 8))
          (fun _ => witnessCpaAdversary)))
        (ProbComp.eval (sframeRatchetFSIdeal witnessRatchetScheme (ProbComp.uniform (BitVec 8))
          (fun _ => ProbComp.uniform (BitVec 8)) (fun _ => witnessCpaAdversary))) ≤
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessRatchetScheme.aead.extract
        (sframeRatchetToExtract witnessRatchetScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j (fun _ => witnessCpaAdversary))) +
      (∑ j : Fin 2, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) witnessRatchetScheme.aead.expand
        (sframeRatchetToExpand witnessRatchetScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j (fun _ => witnessCpaAdversary))) +
      (∑ j : Fin 2, baseIndDollarAdv witnessRatchetScheme.aead.baseAead
        (ProbComp.uniform (BitVec 8)) (fun _ => ProbComp.uniform (BitVec 8))
        witnessRatchetScheme.aead.validMsg
        (sframeRatchetToBaseAead witnessRatchetScheme (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (fun _ => ProbComp.uniform (BitVec 8)) j (fun _ => witnessCpaAdversary))) := by
  have hNonceInj :
      ∀ s : BitVec 8, Set.InjOn (witnessRatchetScheme.aead.deriveNonce s) Set.univ := by
    intro s c₁ _ c₂ _ h
    have h' := congrArg (s ^^^ ·) h
    simpa only [witnessRatchetScheme, witnessAeadScheme, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor] using h'
  exact advantage_sframeRatchetFS_le witnessRatchetScheme
    (fun _ => by dsimp [witnessRatchetScheme, witnessAeadScheme]; decide)
    (fun _ => by dsimp [witnessRatchetScheme, witnessAeadScheme]; decide)
    (fun _ => by dsimp [witnessRatchetScheme, witnessAeadScheme]; decide)
    (by simp [witnessRatchetScheme, witnessAeadScheme, PMF.map_id])
    (by simp [witnessRatchetScheme, witnessAeadScheme, PMF.map_id])
    (by simp [witnessRatchetScheme, PMF.map_id]) hNonceInj
    (ProbComp.eval_uniform (BitVec 8)) (ProbComp.eval_uniform (BitVec 8))
    (ProbComp.eval_uniform (BitVec 8))
    (fun _ => ProbComp.uniform (BitVec 8))
    (fun _ => ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)

/-- Concrete non-vacuity witness for the KID-collision and RFC 9605 short-tag forgery
counterexamples (`m = 128`, `τ ∈ {32, 64, 80}`). -/
theorem nonvacuity_counterexamples :
    Game.advantage
        (ProbComp.eval (unguardedLoRGame (ProbComp.uniform (BitVec 128)) (fun k _ _ => k)
          (kidCollisionLoRAdversary (0#8) (0#8) (0#128) (1#128)) false))
        (ProbComp.eval (unguardedLoRGame (ProbComp.uniform (BitVec 128)) (fun k _ _ => k)
          (kidCollisionLoRAdversary (0#8) (0#8) (0#128) (1#128)) true)) = 1 ∧
    Game.advantage
        (ProbComp.eval (unguardedIndDollarReal (ProbComp.uniform (BitVec 128)) (fun k _ _ => k)
          (kidCollisionIndDollarAdversary (m := 128) (0#8) (0#8))))
        (ProbComp.eval (unguardedIndDollarIdeal
          (kidCollisionIndDollarAdversary (m := 128) (0#8) (0#8)))) =
      1 - (2 ^ 128 : ℝ≥0)⁻¹ ∧
    Experiment.succProbability
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (BitVec 8 → BitVec 32))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (shortTagGuessAdversary 32 (0#8) (2 ^ 20))) = (2 ^ 12 : ℝ≥0)⁻¹ :=
  ⟨advantage_kidCollisionLoR_eq_one _ _ _ _ (by decide),
    advantage_kidCollisionIndDollar_eq _ _ _ _,
    (succProbability_shortTagGuess_rfc9605_profiles (0#8)).2.2.2⟩

end CslibFrontierTests.Crypto.SFrame
