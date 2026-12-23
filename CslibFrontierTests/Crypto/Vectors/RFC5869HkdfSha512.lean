/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ByteString.Bits
import CslibFrontier.Crypto.Primitives.KDF.HKDF

/-!
# RFC 5869 `HKDF-SHA-512` kernel-verified test vectors and boundary checks

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, default
`maxHeartbeats`) conformance suite directly invoking the canonical definitions in
`Cslib.Crypto.HKDF` (`hkdfExtractSHA512`, `hkdfExpandSHA512`, `hkdfSHA512`, `ValidHKDFExpandLen`,
`counterByteBits`, and `hkdfExpandBits`) over `Cslib.Crypto.HMAC.hmacSHA512Bytes`.

Because RFC 5869 Appendix A [RFC5869] publishes only `HKDF-SHA-256` and `HKDF-SHA-1` test vectors,
all `HKDF-SHA-512` vectors and boundary checks below are **spec-derived** directly from RFC 5869
Sections 2.2–2.3 [RFC5869] and independently cross-checked byte-for-byte in Python (`sha512`).

This module complements `CslibFrontierTests.Crypto.HKDF` with zero overlap:
* `CslibFrontierTests.Crypto.HKDF` tests only `HKDF-SHA-256` (RFC 5869 Appendix A Test Cases 1–3,
  `HKDF-SHA-256` bit-flip tamper checks, and abstract security-game witnesses) and contains zero
  `HKDF-SHA-512` checks.
* This module covers `HKDF-SHA-512` exclusively:
  1. RFC 5869 TC1-shape inputs (`22B` IKM `0x0b^22`, `13B` salt `0x00..0x0c`, `10B` info
     `0xf0..0xf9`) through `hkdfExtractSHA512`, `hkdfExpandSHA512` (`L = 42` 1-block and `L = 82`
     2-block), and full `hkdfSHA512`.
  2. Multi-block boundaries `L = 64` (exact 1-block), `L = 65` (2-block rollover), and `L = 130`
     (3-block expansion `T(1) || T(2) || T(3)`), `ValidHKDFExpandLen 64` limits, and concrete
     prefix consistency (`L = 64` = prefix of `L = 65` = prefix of `L = 130`).
  3. Empty-salt (`[]` vs. `0x00^64`) and empty-info (`[]`) equivalence, plus `L = 0` empty output.
  4. Long-salt (`136`-byte `> 128`-byte SHA-512 block size) HMAC-SHA-512 key-hashing path,
     including exact equivalence with passing the 64-byte SHA-512 digest of the salt.
  5. 1-bit salt, IKM, and info tamper sensitivity on both `hkdfExtractSHA512`/`hkdfExpandSHA512`
     and full `hkdfSHA512`.
  6. Concrete bit-level `hkdfExpandBits` checkpoint instantiating the word-level Part B recurrence
     with canonical `HMAC.hmacSHA512Bytes` across 2 blocks (`656` bits = `82` bytes) and a
     non-byte-aligned `13`-bit truncation.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC5869HkdfSha512

open Cslib.Crypto Cslib.Crypto.HKDF

/-! ### Spec-derived RFC 5869 `HKDF-SHA-512` inputs and expected digests -/

private def tc1IKM : List Byte := List.replicate 22 0x0b

private def tc1Salt : List Byte :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c]

private def tc1Info : List Byte :=
  [0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7,
   0xf8, 0xf9]

private def tc1PRK : List Byte :=
  [0x66, 0x57, 0x99, 0x82, 0x37, 0x37, 0xde, 0xd0,
   0x4a, 0x88, 0xe4, 0x7e, 0x54, 0xa5, 0x89, 0x0b,
   0xb2, 0xc3, 0xd2, 0x47, 0xc7, 0xa4, 0x25, 0x4a,
   0x8e, 0x61, 0x35, 0x07, 0x23, 0x59, 0x0a, 0x26,
   0xc3, 0x62, 0x38, 0x12, 0x7d, 0x86, 0x61, 0xb8,
   0x8c, 0xf8, 0x0e, 0xf8, 0x02, 0xd5, 0x7e, 0x2f,
   0x7c, 0xeb, 0xcf, 0x1e, 0x00, 0xe0, 0x83, 0x84,
   0x8b, 0xe1, 0x99, 0x29, 0xc6, 0x1b, 0x42, 0x37]

private def tc1T1 : List Byte :=
  [0x83, 0x23, 0x90, 0x08, 0x6c, 0xda, 0x71, 0xfb,
   0x47, 0x62, 0x5b, 0xb5, 0xce, 0xb1, 0x68, 0xe4,
   0xc8, 0xe2, 0x6a, 0x1a, 0x16, 0xed, 0x34, 0xd9,
   0xfc, 0x7f, 0xe9, 0x2c, 0x14, 0x81, 0x57, 0x93,
   0x38, 0xda, 0x36, 0x2c, 0xb8, 0xd9, 0xf9, 0x25,
   0xd7, 0xcb, 0xcc, 0xe0, 0xdf, 0xf7, 0x09, 0x87,
   0x69, 0xcf, 0x15, 0x95, 0x98, 0x67, 0xd5, 0x71,
   0xc1, 0x71, 0x54, 0x50, 0xcb, 0x53, 0x01, 0x37]

private def tc1T2 : List Byte :=
  [0xbe, 0x3f, 0xb6, 0x2f, 0x3c, 0xf3, 0x2b, 0x84,
   0xfe, 0xba, 0x8f, 0x1e, 0xb1, 0xb5, 0x63, 0xe2,
   0x0d, 0x97, 0x49, 0xb8, 0x64, 0x0b, 0x82, 0x64,
   0xc4, 0xb6, 0x9b, 0x14, 0xad, 0x51, 0x99, 0x11,
   0x5e, 0x1d, 0x60, 0x9c, 0x83, 0xc6, 0x94, 0x0c,
   0xe5, 0xb4, 0x21, 0x4a, 0x0c, 0x79, 0x94, 0x69,
   0x83, 0x54, 0x7a, 0x35, 0xcd, 0xcc, 0x17, 0xe0,
   0xda, 0xf3, 0x1b, 0x64, 0x7d, 0xec, 0x0d, 0x0e]

private def tc1T3 : List Byte :=
  [0x61, 0x42, 0xb1, 0xde, 0xaa, 0x03, 0x6b, 0x34,
   0x84, 0x22, 0x06, 0x8c, 0xa6, 0x66, 0x31, 0xc0,
   0xca, 0x55, 0x86, 0x48, 0x5a, 0x27, 0x6a, 0x43,
   0x36, 0xe1, 0xcd, 0xe0, 0xe8, 0x31, 0x59, 0xb5,
   0x3f, 0x01, 0x72, 0x01, 0xc7, 0xcc, 0xfe, 0x4e,
   0xf0, 0xd5, 0xb5, 0x43, 0xe6, 0x71, 0x58, 0x21,
   0x46, 0x2a, 0x0e, 0x87, 0x6a, 0xec, 0x3e, 0x7f,
   0xf5, 0x62, 0x17, 0x3a, 0x20, 0x52, 0x40, 0xfb]

private def tc1OKM42 : List Byte := tc1T1.take 42

private def tc1OKM65 : List Byte := tc1T1 ++ [0xbe]

private def tc1OKM82 : List Byte := tc1T1 ++ tc1T2.take 18

private def tc1OKM130 : List Byte := tc1T1 ++ tc1T2 ++ [0x61, 0x42]

private def emptySaltPRK : List Byte :=
  [0xfd, 0x20, 0x0c, 0x49, 0x87, 0xac, 0x49, 0x13,
   0x13, 0xbd, 0x4a, 0x2a, 0x13, 0x28, 0x71, 0x21,
   0x24, 0x72, 0x39, 0xe1, 0x1c, 0x9e, 0xf8, 0x28,
   0x02, 0x04, 0x4b, 0x66, 0xef, 0x35, 0x7e, 0x5b,
   0x19, 0x44, 0x98, 0xd0, 0x68, 0x26, 0x11, 0x38,
   0x23, 0x48, 0x57, 0x2a, 0x7b, 0x16, 0x11, 0xde,
   0x54, 0x76, 0x40, 0x94, 0x28, 0x63, 0x20, 0x57,
   0x8a, 0x86, 0x3f, 0x36, 0x56, 0x2b, 0x0d, 0xf6]

private def emptySaltOKM42 : List Byte :=
  [0xf5, 0xfa, 0x02, 0xb1, 0x82, 0x98, 0xa7, 0x2a,
   0x8c, 0x23, 0x89, 0x8a, 0x87, 0x03, 0x47, 0x2c,
   0x6e, 0xb1, 0x79, 0xdc, 0x20, 0x4c, 0x03, 0x42,
   0x5c, 0x97, 0x0e, 0x3b, 0x16, 0x4b, 0xf9, 0x0f,
   0xff, 0x22, 0xd0, 0x48, 0x36, 0xd0, 0xe2, 0x34,
   0x3b, 0xac]

private def longSalt136 : List Byte :=
  (List.range 136).map fun i => ⟨(0x10 + i) % 256, Nat.mod_lt _ (by decide)⟩

private def longSaltHash : List Byte :=
  [0xa9, 0x59, 0xc9, 0x49, 0xca, 0xce, 0x0c, 0x57,
   0xb5, 0x9b, 0x07, 0xc2, 0xa9, 0x08, 0xf8, 0x67,
   0x4c, 0x76, 0x1b, 0x2b, 0x85, 0xa4, 0x37, 0x7b,
   0x39, 0x74, 0x58, 0x1d, 0x34, 0x27, 0xf6, 0x9c,
   0x22, 0xb4, 0x69, 0x85, 0x88, 0x13, 0x58, 0xba,
   0x0a, 0x7d, 0xbd, 0x3e, 0x3d, 0xd5, 0x2a, 0xdf,
   0x80, 0xa1, 0x24, 0x12, 0x35, 0x92, 0x1e, 0x0b,
   0xc8, 0x35, 0x6c, 0x15, 0xc0, 0x1b, 0xcd, 0x54]

private def longSaltPRK : List Byte :=
  [0x3e, 0x23, 0xe5, 0x35, 0x1e, 0x20, 0x58, 0x54,
   0x7a, 0x9b, 0x72, 0xb2, 0xf6, 0x11, 0xe5, 0x91,
   0x57, 0x0c, 0x1f, 0xed, 0x21, 0x87, 0xc5, 0xce,
   0x45, 0x57, 0x68, 0xcc, 0xb6, 0x83, 0xff, 0x99,
   0x72, 0x03, 0x03, 0x46, 0xf1, 0x49, 0x3a, 0x60,
   0xad, 0x55, 0xae, 0xe2, 0x2a, 0xd2, 0xfa, 0x02,
   0x1d, 0xdc, 0xc3, 0x18, 0xb4, 0x31, 0xdc, 0x95,
   0xc6, 0x83, 0x11, 0x9d, 0xbb, 0xd7, 0x5f, 0x50]

private def longSaltOKM42 : List Byte :=
  [0x6e, 0x38, 0x06, 0x9b, 0xc5, 0xfb, 0xd3, 0x78,
   0xbd, 0xed, 0xf6, 0xd6, 0x86, 0xc3, 0x2c, 0xb5,
   0xd7, 0xae, 0xcd, 0xf9, 0xce, 0xd6, 0xa2, 0x40,
   0x08, 0x2c, 0xc3, 0x0b, 0xcb, 0xc0, 0x68, 0x90,
   0x40, 0xc8, 0x08, 0xc1, 0x78, 0x2b, 0x99, 0x6f,
   0x1a, 0x57]

private def saltFlipPRK : List Byte :=
  [0x81, 0x3b, 0x34, 0x14, 0xb0, 0xf3, 0xd2, 0x51,
   0xa8, 0xef, 0x3d, 0x07, 0x24, 0x2a, 0x80, 0xb9,
   0xf1, 0xa0, 0x13, 0x95, 0x00, 0x96, 0xc3, 0x40,
   0x59, 0xd3, 0xe4, 0xfe, 0xb0, 0x09, 0x45, 0xc1,
   0x29, 0x75, 0xb5, 0x63, 0x55, 0x2f, 0x8c, 0x5e,
   0x98, 0x12, 0x16, 0x6f, 0x32, 0xbd, 0xa6, 0x7b,
   0xe0, 0x1d, 0x2a, 0x03, 0xb2, 0x5c, 0xe4, 0x6c,
   0xc5, 0xfc, 0xea, 0xed, 0x97, 0xc8, 0xfd, 0xf8]

private def ikmFlipPRK : List Byte :=
  [0xeb, 0xcb, 0xc1, 0xe8, 0x1b, 0x15, 0x04, 0xac,
   0x57, 0xf4, 0xb0, 0x8b, 0xcd, 0x9f, 0xb6, 0xd0,
   0x2c, 0x23, 0x3a, 0x30, 0x30, 0x15, 0x17, 0x18,
   0xa8, 0x77, 0x6d, 0xd3, 0xaa, 0xb5, 0x90, 0x50,
   0x5a, 0x84, 0x99, 0x9e, 0xbd, 0x81, 0x53, 0x7c,
   0x9a, 0x6e, 0x6c, 0xd4, 0x37, 0x42, 0xfd, 0xe9,
   0x43, 0xc4, 0x95, 0x1d, 0xa5, 0x91, 0x46, 0x2b,
   0x39, 0x8b, 0x2e, 0x57, 0x55, 0xa3, 0xae, 0xf8]

/-! ### Staged single-evaluation kernel HMAC-SHA-512 block checkpoints -/

private theorem tc1_extract_eq : hkdfExtractSHA512 tc1Salt tc1IKM = tc1PRK := by
  decide +kernel

private theorem tc1_block1_eq :
    HMAC.hmacSHA512Bytes tc1PRK (tc1Info ++ [0x01]) = tc1T1 := by
  decide +kernel

private theorem tc1_block2_eq :
    HMAC.hmacSHA512Bytes tc1PRK (tc1T1 ++ tc1Info ++ [0x02]) = tc1T2 := by
  decide +kernel

private theorem tc1_block3_eq :
    HMAC.hmacSHA512Bytes tc1PRK (tc1T2 ++ tc1Info ++ [0x03]) = tc1T3 := by
  decide +kernel

private theorem tc1_step1_eq :
    hkdfExpandStep HMAC.hmacSHA512Bytes tc1PRK tc1Info 1 = (tc1T1, tc1T1) := by
  have hc1 : (⟨(0 + 1) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = 0x01 := rfl
  rw [hkdfExpandStep, hkdfExpandStep_zero]
  simp only [List.nil_append, hc1, tc1_block1_eq]

private theorem tc1_step2_eq :
    hkdfExpandStep HMAC.hmacSHA512Bytes tc1PRK tc1Info 2 = (tc1T2, tc1T1 ++ tc1T2) := by
  have hc2 : (⟨(1 + 1) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = 0x02 := rfl
  rw [hkdfExpandStep, tc1_step1_eq]
  simp only [hc2, tc1_block2_eq]

private theorem tc1_step3_eq :
    hkdfExpandStep HMAC.hmacSHA512Bytes tc1PRK tc1Info 3 =
      (tc1T3, tc1T1 ++ tc1T2 ++ tc1T3) := by
  have hc3 : (⟨(2 + 1) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = 0x03 := rfl
  rw [hkdfExpandStep, tc1_step2_eq]
  simp only [hc3, tc1_block3_eq]

/-! ### 1. Spec-derived TC1-shape `HKDF-SHA-512` (`L = 42` 1-block and `L = 82` 2-block) -/

/-- Spec-derived RFC 5869 Sections 2.2–2.3 `HKDF-SHA-512` on TC1-shape inputs (`22B` IKM
`0x0b^22`, `13B` salt `0x00..0x0c`, `10B` info `0xf0..0xf9`): verifies 64-byte `hkdfExtractSHA512`
PRK, 1-block (`L = 42`) and 2-block (`L = 82`) `hkdfExpandSHA512`, and end-to-end `hkdfSHA512`. -/
theorem rfc5869_hkdfSha512_tc1_shape :
    hkdfExtractSHA512 tc1Salt tc1IKM = tc1PRK ∧
    hkdfExpandSHA512 tc1PRK tc1Info 42 = some tc1OKM42 ∧
    hkdfExpandSHA512 tc1PRK tc1Info 82 = some tc1OKM82 ∧
    hkdfSHA512 tc1Salt tc1IKM tc1Info 42 = some tc1OKM42 ∧
    hkdfSHA512 tc1Salt tc1IKM tc1Info 82 = some tc1OKM82 := by
  have h42 : hkdfExpandSHA512 tc1PRK tc1Info 42 = some tc1OKM42 := by
    simp only [hkdfExpandSHA512, hkdfExpandWith, show ValidHKDFExpandLen 64 42 by decide,
      ↓reduceIte, show 42 ⌈/⌉ 64 = 1 by decide, tc1_step1_eq]
    rfl
  have h82 : hkdfExpandSHA512 tc1PRK tc1Info 82 = some tc1OKM82 := by
    simp only [hkdfExpandSHA512, hkdfExpandWith, show ValidHKDFExpandLen 64 82 by decide,
      ↓reduceIte, show 82 ⌈/⌉ 64 = 2 by decide, tc1_step2_eq]
    decide +kernel
  refine ⟨tc1_extract_eq, h42, h82, ?_, ?_⟩
  · change hkdfExpandSHA512 (hkdfExtractSHA512 tc1Salt tc1IKM) tc1Info 42 = some tc1OKM42
    rw [tc1_extract_eq, h42]
  · change hkdfExpandSHA512 (hkdfExtractSHA512 tc1Salt tc1IKM) tc1Info 82 = some tc1OKM82
    rw [tc1_extract_eq, h82]

/-! ### 2. Multi-block boundaries (`L = 64, 65, 130`), domain limits, and prefix consistency -/

/-- Spec-derived RFC 5869 Section 2.3 multi-block `HKDF-SHA-512` boundaries: exact 1-block
(`L = 64`), 2-block rollover (`L = 65`), 3-block expansion (`L = 130`, `T(1) || T(2) || T(3)`),
prefix consistency across `64 < 65 < 130`, `ValidHKDFExpandLen 64` boundary (`255 * 64`), and
`none` rejection at `255 * 64 + 1`. -/
theorem rfc5869_hkdfSha512_multiblock_and_prefix :
    hkdfExpandSHA512 tc1PRK tc1Info 64 = some tc1T1 ∧
    hkdfExpandSHA512 tc1PRK tc1Info 65 = some tc1OKM65 ∧
    hkdfExpandSHA512 tc1PRK tc1Info 130 = some tc1OKM130 ∧
    hkdfSHA512 tc1Salt tc1IKM tc1Info 130 = some tc1OKM130 ∧
    (hkdfExpandSHA512 tc1PRK tc1Info 65).map (List.take 64) = hkdfExpandSHA512 tc1PRK tc1Info 64 ∧
    (hkdfExpandSHA512 tc1PRK tc1Info 130).map (List.take 64) = hkdfExpandSHA512 tc1PRK tc1Info 64 ∧
    (hkdfExpandSHA512 tc1PRK tc1Info 130).map (List.take 65) = hkdfExpandSHA512 tc1PRK tc1Info 65 ∧
    ValidHKDFExpandLen 64 (255 * 64) ∧
    ¬ ValidHKDFExpandLen 64 (255 * 64 + 1) ∧
    hkdfExpandSHA512 tc1PRK tc1Info (255 * 64 + 1) = none ∧
    hkdfSHA512 tc1Salt tc1IKM tc1Info (255 * 64 + 1) = none := by
  have h64 : hkdfExpandSHA512 tc1PRK tc1Info 64 = some tc1T1 := by
    simp only [hkdfExpandSHA512, hkdfExpandWith, show ValidHKDFExpandLen 64 64 by decide,
      ↓reduceIte, show 64 ⌈/⌉ 64 = 1 by decide, tc1_step1_eq]
    decide +kernel
  have h65 : hkdfExpandSHA512 tc1PRK tc1Info 65 = some tc1OKM65 := by
    simp only [hkdfExpandSHA512, hkdfExpandWith, show ValidHKDFExpandLen 64 65 by decide,
      ↓reduceIte, show 65 ⌈/⌉ 64 = 2 by decide, tc1_step2_eq]
    decide +kernel
  have h130 : hkdfExpandSHA512 tc1PRK tc1Info 130 = some tc1OKM130 := by
    simp only [hkdfExpandSHA512, hkdfExpandWith, show ValidHKDFExpandLen 64 130 by decide,
      ↓reduceIte, show 130 ⌈/⌉ 64 = 3 by decide, tc1_step3_eq]
    decide +kernel
  refine ⟨h64, h65, h130, ?_, ?_, ?_, ?_, by decide, by decide, by decide +kernel,
    by decide +kernel⟩
  · change hkdfExpandSHA512 (hkdfExtractSHA512 tc1Salt tc1IKM) tc1Info 130 = some tc1OKM130
    rw [tc1_extract_eq, h130]
  · rw [h65, h64]; decide +kernel
  · rw [h130, h64]; decide +kernel
  · rw [h130, h65]; decide +kernel

/-! ### 3. Empty-salt (`[]` vs `0x00^64`), empty-info (`[]`), and `L = 0` boundary -/

/-- Spec-derived RFC 5869 Sections 2.2–2.3 empty-salt (`[]` vs. 64 zero bytes), empty-info (`[]`),
and `L = 0` boundary checks on `hkdfExtractSHA512`, `hkdfExpandSHA512`, and `hkdfSHA512`. -/
theorem rfc5869_hkdfSha512_empty_salt_info_and_zero_len :
    hkdfExtractSHA512 [] tc1IKM = emptySaltPRK ∧
    hkdfExtractSHA512 (List.replicate 64 0) tc1IKM = emptySaltPRK ∧
    hkdfExpandSHA512 emptySaltPRK [] 42 = some emptySaltOKM42 ∧
    hkdfSHA512 [] tc1IKM [] 42 = some emptySaltOKM42 ∧
    hkdfSHA512 (List.replicate 64 0) tc1IKM [] 42 = some emptySaltOKM42 ∧
    hkdfExpandSHA512 tc1PRK tc1Info 0 = some [] ∧
    hkdfSHA512 tc1Salt tc1IKM tc1Info 0 = some [] := by
  have hprk : hkdfExtractSHA512 [] tc1IKM = emptySaltPRK := by decide +kernel
  have hprk0 : hkdfExtractSHA512 (List.replicate 64 0) tc1IKM = emptySaltPRK := by
    rw [← hkdfExtractSHA512_nil, hprk]
  have hexp : hkdfExpandSHA512 emptySaltPRK [] 42 = some emptySaltOKM42 := by decide +kernel
  refine ⟨hprk, hprk0, hexp, ?_, ?_, hkdfExpandWith_zero _ _ _ _, hkdfWith_zero _ _ _ _ _⟩
  · change hkdfExpandSHA512 (hkdfExtractSHA512 [] tc1IKM) [] 42 = some emptySaltOKM42
    rw [hprk, hexp]
  · change hkdfExpandSHA512 (hkdfExtractSHA512 (List.replicate 64 0) tc1IKM) [] 42 =
      some emptySaltOKM42
    rw [hprk0, hexp]

/-! ### 4. Long-salt (`136B > 128B`) HMAC-SHA-512 key-hashing path -/

/-- Spec-derived RFC 5869 Section 2.2 + FIPS 198-1 long-salt (`136` bytes `> 128`-byte SHA-512
block size) test vector: exercises SHA-512 key compression inside HMAC-SHA-512, verifies exact PRK
agreement with passing `SHA2.sha512Bytes longSalt136` directly as salt, and checks full
`hkdfSHA512`. -/
theorem rfc5869_hkdfSha512_long_salt_over_128B :
    longSalt136.length = 136 ∧
    SHA2.sha512Bytes longSalt136 = longSaltHash ∧
    hkdfExtractSHA512 longSalt136 tc1IKM = longSaltPRK ∧
    hkdfExtractSHA512 longSaltHash tc1IKM = longSaltPRK ∧
    hkdfSHA512 longSalt136 tc1IKM tc1Info 42 = some longSaltOKM42 := by
  have hlen136 : longSalt136.length = 136 := by
    simp only [longSalt136, List.length_map, List.length_range]
  have hsha : SHA2.sha512Bytes longSalt136 = longSaltHash := by decide +kernel
  have hprkHash : hkdfExtractSHA512 longSaltHash tc1IKM = longSaltPRK := by decide +kernel
  have hgt : 128 < longSalt136.length := by rw [hlen136]; decide
  have hle : ¬ (128 < longSaltHash.length) := by decide
  have hkeyEq :
      HMAC.Internal.keyBlockList SHA2.sha512Bytes 128 longSalt136 =
        HMAC.Internal.keyBlockList SHA2.sha512Bytes 128 longSaltHash := by
    simp only [HMAC.Internal.keyBlockList, ite_eq_left hgt, ite_eq_right hle, hsha]
  have hneLong : longSalt136.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    refine ⟨⟨0x10, by decide⟩, ?_⟩
    simp only [longSalt136, List.mem_map, List.mem_range]
    exact ⟨0, by decide, by decide⟩
  have hprkLong : hkdfExtractSHA512 longSalt136 tc1IKM = longSaltPRK := by
    have heq : hkdfExtractSHA512 longSalt136 tc1IKM = hkdfExtractSHA512 longSaltHash tc1IKM := by
      simp only [hkdfExtractSHA512, hkdfExtractWith, hneLong,
        show longSaltHash.isEmpty = false by decide, Bool.false_eq_true, ↓reduceIte,
        HMAC.hmacSHA512Bytes, HMAC.Internal.hmacOuterInput, hkeyEq]
    exact heq.trans hprkHash
  have hokm : hkdfExpandSHA512 longSaltPRK tc1Info 42 = some longSaltOKM42 := by decide +kernel
  refine ⟨hlen136, hsha, hprkLong, hprkHash, ?_⟩
  change hkdfExpandSHA512 (hkdfExtractSHA512 longSalt136 tc1IKM) tc1Info 42 = some longSaltOKM42
  rw [hprkLong, hokm]

/-! ### 5. 1-bit salt, IKM, and info tamper sensitivity -/

private def tc1SaltFlipped : List Byte := 0x01 :: tc1Salt.tail
private def tc1IKMFlipped : List Byte := 0x0a :: tc1IKM.tail
private def tc1InfoFlipped : List Byte := 0xf1 :: tc1Info.tail

/-- Spec-derived 1-bit tamper sensitivity checks on `HKDF-SHA-512`: flipping bit 0 of byte 0 of
`salt`, `ikm`, or `info` changes the resulting PRK and 42-byte OKM. -/
theorem rfc5869_hkdfSha512_tamper_sensitivity :
    hkdfExtractSHA512 tc1SaltFlipped tc1IKM ≠ tc1PRK ∧
    hkdfExtractSHA512 tc1Salt tc1IKMFlipped ≠ tc1PRK ∧
    hkdfExpandSHA512 tc1PRK tc1InfoFlipped 42 ≠ some tc1OKM42 ∧
    hkdfSHA512 tc1SaltFlipped tc1IKM tc1Info 42 ≠ some tc1OKM42 ∧
    hkdfSHA512 tc1Salt tc1IKMFlipped tc1Info 42 ≠ some tc1OKM42 ∧
    hkdfSHA512 tc1Salt tc1IKM tc1InfoFlipped 42 ≠ some tc1OKM42 := by
  have hsPrk : hkdfExtractSHA512 tc1SaltFlipped tc1IKM = saltFlipPRK := by decide +kernel
  have hiPrk : hkdfExtractSHA512 tc1Salt tc1IKMFlipped = ikmFlipPRK := by decide +kernel
  have hinfoNe : hkdfExpandSHA512 tc1PRK tc1InfoFlipped 42 ≠ some tc1OKM42 := by decide +kernel
  refine ⟨by rw [hsPrk]; decide, by rw [hiPrk]; decide, hinfoNe, ?_, ?_, ?_⟩
  · change hkdfExpandSHA512 (hkdfExtractSHA512 tc1SaltFlipped tc1IKM) tc1Info 42 ≠ some tc1OKM42
    rw [hsPrk]
    decide +kernel
  · change hkdfExpandSHA512 (hkdfExtractSHA512 tc1Salt tc1IKMFlipped) tc1Info 42 ≠ some tc1OKM42
    rw [hiPrk]
    decide +kernel
  · change hkdfExpandSHA512 (hkdfExtractSHA512 tc1Salt tc1IKM) tc1InfoFlipped 42 ≠ some tc1OKM42
    rw [tc1_extract_eq]
    exact hinfoNe

/-! ### 6. Bit-level `hkdfExpandBits` concrete checkpoint bridged to `HMAC.hmacSHA512Bytes` -/

private def hmacSHA512Bits (k m : List Bool) : List Bool :=
  match bitsToBytesBE? k, bitsToBytesBE? m with
  | some kb, some mb => bytesToBitsBE (HMAC.hmacSHA512Bytes kb mb)
  | _, _ => []

/-- Concrete bit-level `hkdfExpandBits` and `counterByteBits` checkpoint: verifies exact alignment
between `counterByteBits` and canonical `Cslib.Crypto.byteBitsBE` (`0x01`, `0x02`), and confirms
that instantiating `hkdfExpandBits` with `HMAC.hmacSHA512Bytes` via canonical `bytesToBitsBE` and
`bitsToBytesBE?` reproduces the exact 2-block `82`-byte (`656`-bit) `HKDF-SHA-512` TC1-shape OKM
and a non-byte-aligned `13`-bit prefix of `T(1)`. -/
theorem rfc5869_hkdfExpandBits_sha512_checkpoint :
    counterByteBits 1 = byteBitsBE 0x01 ∧
    counterByteBits 2 = byteBitsBE 0x02 ∧
    counterByteBits 1 = [false, false, false, false, false, false, false, true] ∧
    counterByteBits 2 = [false, false, false, false, false, false, true, false] ∧
    hkdfExpandBits hmacSHA512Bits (bytesToBitsBE tc1PRK) (bytesToBitsBE tc1Info) 2 512 656 =
      bytesToBitsBE tc1OKM82 ∧
    hkdfExpandBits hmacSHA512Bits (bytesToBitsBE tc1PRK) (bytesToBitsBE tc1Info) 1 512 13 =
      (bytesToBitsBE tc1T1).take 13 := by
  have hc1 : counterByteBits 1 = byteBitsBE 0x01 := by decide
  have hc2 : counterByteBits 2 = byteBitsBE 0x02 := by decide
  have hm1 : bytesToBitsBE tc1Info ++ counterByteBits 1 = bytesToBitsBE (tc1Info ++ [0x01]) := by
    simp only [hc1, bytesToBitsBE_append, bytesToBitsBE, List.append_nil]
  have hm2 : bytesToBitsBE tc1T1 ++ bytesToBitsBE tc1Info ++ counterByteBits 2 =
      bytesToBitsBE (tc1T1 ++ tc1Info ++ [0x02]) := by
    simp only [hc2, bytesToBitsBE_append, bytesToBitsBE, List.append_nil]
  have htake1 : (bytesToBitsBE tc1T1).take 512 = bytesToBitsBE tc1T1 :=
    List.take_of_length_le (by simp only [length_bytesToBitsBE]; decide)
  have htake2 : (bytesToBitsBE tc1T2).take 512 = bytesToBitsBE tc1T2 :=
    List.take_of_length_le (by simp only [length_bytesToBitsBE]; decide)
  have hstep1 :
      expandBitsStep hmacSHA512Bits (bytesToBitsBE tc1PRK) (bytesToBitsBE tc1Info) 512
        ⟨0, [], []⟩ = ⟨1, bytesToBitsBE tc1T1, bytesToBitsBE tc1T1⟩ := by
    simp only [expandBitsStep, hmacSHA512Bits, List.nil_append, show (0 : ℕ) + 1 = 1 from rfl,
      hm1, bitsToBytesBE?_bytesToBitsBE, tc1_block1_eq, htake1]
  have hstep2 :
      expandBitsStep hmacSHA512Bits (bytesToBitsBE tc1PRK) (bytesToBitsBE tc1Info) 512
        ⟨1, bytesToBitsBE tc1T1, bytesToBitsBE tc1T1⟩ =
      ⟨2, bytesToBitsBE tc1T2, bytesToBitsBE tc1T1 ++ bytesToBitsBE tc1T2⟩ := by
    simp only [expandBitsStep, hmacSHA512Bits, show (1 : ℕ) + 1 = 2 from rfl,
      hm2, bitsToBytesBE?_bytesToBitsBE, tc1_block2_eq, htake2]
  refine ⟨hc1, hc2, by decide, by decide, ?_, ?_⟩
  · simp only [hkdfExpandBits, Function.iterate_succ_apply, Function.iterate_zero_apply,
      hstep1, hstep2, ← bytesToBitsBE_append]
    rw [show tc1T1 ++ tc1T2 = tc1OKM82 ++ (tc1T1 ++ tc1T2).drop 82 by decide,
      bytesToBitsBE_append, List.take_left' (by simp only [length_bytesToBitsBE]; decide)]
  · simp only [hkdfExpandBits, Function.iterate_one, hstep1]

end CslibFrontierTests.Crypto.Vectors.RFC5869HkdfSha512
