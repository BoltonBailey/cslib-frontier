/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ECVRF.Spec

/-!
# Official RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI` Test Vectors

Kernel-verified (`decide +kernel`, zero `native_decide`, default `maxHeartbeats`) conformance,
negative-tamper, and cofactor-clearing separation test suite against the canonical definitions in
`Cslib.Crypto.Ed25519` and `Cslib.Crypto.Protocols.ECVRF`:

1. **Published RFC 9381 Appendix B.3 (`ECVRF-EDWARDS25519-SHA512-TAI`, Examples 16, 17, and 18;
   published numbering corresponding to Appendix A.3 in earlier drafts, locator not verified;
   secret keys and messages from RFC 8032 Section 7.1 [JosefssonLiusvaara2017]):**
   End-to-end `Ed25519.keygen`, Try-And-Increment `encodeToCurveTAI` (exercising both `ctr = 0` in
   Examples 16 and 18 and multi-step `ctr = 1` in Example 17), `ecvrfNonceGeneration`,
   `ecvrfProve`, `ecvrfDecodeProof`, `ecvrfProofToHash`, `ecvrfVerifyCore = true`, and
   `ecvrfVerify = some beta`.
2. **Negative and tamper-rejection boundaries:**
   Single-bit flips in proof components `Gamma`, `c`, and `s`, input `alpha` tampering, public-key
   bit flip and cross-key substitution, non-canonical scalar boundary `s = ell25519`, wrong proof
   lengths (`79` and `81` bytes), and truncated 31-byte public keys.
3. **Order-8 torsion cofactor-clearing separation:**
   On RFC 9381 Example 16 `(PK, alpha = [])` (disjoint from the `counterexampleSK = 0³²` /
   `order2Point` witness in `ECVRF/Spec.lean`), shifting `Gamma` by the canonical order-8 torsion
   generator `EdDSABUFF.order8Point` with a challenge divisible by `8` yields a distinct verifying
   proof (`ecvrfVerifyCore = true`) whose cofactor-cleared `ecvrfProofToHash` and `ecvrfVerify`
   outputs match Example 16's exact 64-byte `beta`, while `ecvrfProofToHashUncofactored` and
   `ecvrfVerifyUncofactored` diverge to distinct explicit 64-byte hashes.
4. **Try-And-Increment small-order skip and counter boundary:**
   Verifies RFC 9381 Section 5.4.1.1 looping past valid decodable small-order points (`[8] • P = 0`,
   including `order8Point`, `order4Point`, `order2Point`, and `0`) before accepting a nonzero
   subgroup point, and returning `none` when all candidates have small order or `ctr ≥ 256`.
-/

-- This test module verifies concrete vectors and exports no public test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9381Ecvrf

open Cslib.Crypto Cslib.Crypto.Ed25519 Cslib.Crypto.Protocols.ECVRF
open Cslib.Crypto.Protocols.EdDSABUFF

/-! ### Helper for 1-bit byte-list tampering -/

/-- Flip the least-significant bit (`^ 0x01`) of byte `idx` in `bs`. -/
private def flipLsbAt (bs : List Byte) (idx : ℕ) : List Byte :=
  bs.mapIdx fun i b =>
    if i == idx then ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩ else b

/-! ### 1. RFC 9381 Appendix B.3 Example 16 (`alpha = ""`, `ctr = 0`) -/

private def ex16Sk : List Byte :=
  [
    0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60,
    0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
    0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
    0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60
  ]

private def ex16Pk : List Byte :=
  [
    0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
    0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
    0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
    0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a
  ]

private def ex16H : List Byte :=
  [
    0x91, 0xbb, 0xed, 0x02, 0xa9, 0x94, 0x61, 0xdf,
    0x1a, 0xd4, 0xc6, 0x56, 0x4a, 0x5f, 0x5d, 0x82,
    0x9d, 0x0b, 0x90, 0xcf, 0xc7, 0x90, 0x3e, 0x7a,
    0x57, 0x97, 0xbd, 0x65, 0x8a, 0xbf, 0x33, 0x18
  ]

private def ex16K : ℕ :=
  6811990454994486643121331592606547483631645975508921359177833487342632782218

private def ex16C : ℕ :=
  201530060550828526043030043552962181158

private def ex16S : ℕ :=
  2474182643439072123344282431057481016383402567431642131284023445102278005287

private def ex16Pi : List Byte :=
  [
    0x86, 0x57, 0x10, 0x66, 0x90, 0xb5, 0x52, 0x62,
    0x45, 0xa9, 0x2b, 0x00, 0x3b, 0xb0, 0x79, 0xcc,
    0xd1, 0xa9, 0x21, 0x30, 0x47, 0x76, 0x71, 0xf6,
    0xfc, 0x01, 0xad, 0x16, 0xf2, 0x6f, 0x72, 0x3f,
    0x26, 0xf8, 0xa5, 0x7c, 0xca, 0xed, 0x74, 0xee,
    0x1b, 0x19, 0x0b, 0xed, 0x1f, 0x47, 0x9d, 0x97,
    0x27, 0xd2, 0xd0, 0xf9, 0xb0, 0x05, 0xa6, 0xe4,
    0x56, 0xa3, 0x5d, 0x4f, 0xb0, 0xda, 0xab, 0x12,
    0x68, 0xa1, 0xb0, 0xdb, 0x10, 0x83, 0x6d, 0x98,
    0x26, 0xa5, 0x28, 0xca, 0x76, 0x56, 0x78, 0x05
  ]

private def ex16Beta : List Byte :=
  [
    0x90, 0xcf, 0x1d, 0xf3, 0xb7, 0x03, 0xcc, 0xe5,
    0x9e, 0x2a, 0x35, 0xb9, 0x25, 0xd4, 0x11, 0x16,
    0x40, 0x68, 0x26, 0x9d, 0x7b, 0x2d, 0x29, 0xf3,
    0x30, 0x1c, 0x03, 0xdd, 0x75, 0x78, 0x76, 0xff,
    0x66, 0xb7, 0x1d, 0xda, 0x49, 0xd2, 0xde, 0x59,
    0xd0, 0x34, 0x50, 0x45, 0x1a, 0xf0, 0x26, 0x79,
    0x8e, 0x8f, 0x81, 0xcd, 0x2e, 0x33, 0x3d, 0xe5,
    0xcd, 0xf4, 0xf3, 0xe1, 0x40, 0xfd, 0xd8, 0xae
  ]

/-- RFC 9381 Appendix B.3 Example 16 (locator not verified): `Ed25519.keygen`, `encodeToCurveTAI`
(`ctr = 0`), and `ecvrfNonceGeneration` on `alpha = []`. -/
theorem rfc9381_b3_ex16_keygen_tai_nonce :
    Ed25519.keygen ex16Sk = ex16Pk ∧
      encodeToCurveTAI ex16Pk [] = some ex16H ∧
      ecvrfNonceGeneration ex16Sk ex16H = ex16K := by
  decide +kernel

/-- RFC 9381 Appendix B.3 Example 16 (locator not verified): `ecvrfProve`, `ecvrfDecodeProof`,
and `ecvrfProofToHash` match the published 80-byte proof `pi` and 64-byte output `beta`. -/
theorem rfc9381_b3_ex16_prove_decode_hash :
    ecvrfProve ex16Sk [] = some ex16Pi ∧
      (ecvrfDecodeProof ex16Pi).map (fun (Gamma, c, s) => (encodePoint Gamma, c, s)) =
        some (ex16Pi.take 32, ex16C, ex16S) ∧
      ecvrfProofToHash ex16Pi = some ex16Beta := by
  decide +kernel

/-- RFC 9381 Appendix B.3 Example 16 (locator not verified): `ecvrfVerifyCore` accepts `ex16Pi`
and `ecvrfVerify` returns `some ex16Beta`. -/
theorem rfc9381_b3_ex16_verify :
    ecvrfVerifyCore ex16Pk [] ex16Pi = true ∧
      ecvrfVerify ex16Pk [] ex16Pi = some ex16Beta := by
  decide +kernel

/-! ### 2. RFC 9381 Appendix B.3 Example 17 (`alpha = 0x72`, `ctr = 1`) -/

private def ex17Sk : List Byte :=
  [
    0x4c, 0xcd, 0x08, 0x9b, 0x28, 0xff, 0x96, 0xda,
    0x9d, 0xb6, 0xc3, 0x46, 0xec, 0x11, 0x4e, 0x0f,
    0x5b, 0x8a, 0x31, 0x9f, 0x35, 0xab, 0xa6, 0x24,
    0xda, 0x8c, 0xf6, 0xed, 0x4f, 0xb8, 0xa6, 0xfb
  ]

private def ex17Pk : List Byte :=
  [
    0x3d, 0x40, 0x17, 0xc3, 0xe8, 0x43, 0x89, 0x5a,
    0x92, 0xb7, 0x0a, 0xa7, 0x4d, 0x1b, 0x7e, 0xbc,
    0x9c, 0x98, 0x2c, 0xcf, 0x2e, 0xc4, 0x96, 0x8c,
    0xc0, 0xcd, 0x55, 0xf1, 0x2a, 0xf4, 0x66, 0x0c
  ]

private def ex17H : List Byte :=
  [
    0x5b, 0x65, 0x9f, 0xc3, 0xd4, 0xe9, 0x26, 0x3f,
    0xd9, 0xa4, 0xed, 0x1d, 0x02, 0x2d, 0x75, 0xea,
    0xac, 0xc2, 0x0d, 0xf5, 0xe0, 0x9f, 0x9e, 0xa9,
    0x37, 0x50, 0x23, 0x96, 0x59, 0x8d, 0xc5, 0x51
  ]

private def ex17K : ℕ :=
  3282284151464852572148732225638534243159382933252264762849655938129823450072

private def ex17C : ℕ :=
  135106532830933054902692796506732687419

private def ex17S : ℕ :=
  1038127364813620694008615609379145683527097677660953631447020690188942383920

private def ex17Pi : List Byte :=
  [
    0xf3, 0x14, 0x1c, 0xd3, 0x82, 0xdc, 0x42, 0x90,
    0x9d, 0x19, 0xec, 0x51, 0x10, 0x46, 0x9e, 0x4f,
    0xea, 0xe1, 0x83, 0x00, 0xe9, 0x4f, 0x30, 0x45,
    0x90, 0xab, 0xdc, 0xed, 0x48, 0xae, 0xd5, 0x93,
    0x3b, 0xf0, 0x86, 0x4a, 0x62, 0x55, 0x8b, 0x3e,
    0xd7, 0xf2, 0xfe, 0xa4, 0x5c, 0x92, 0xa4, 0x65,
    0x30, 0x1b, 0x3b, 0xbf, 0x5e, 0x3e, 0x54, 0xdd,
    0xf2, 0xd9, 0x35, 0xbe, 0x3b, 0x67, 0x92, 0x6d,
    0xa3, 0xef, 0x39, 0x22, 0x6b, 0xbc, 0x35, 0x5b,
    0xdc, 0x98, 0x50, 0x11, 0x2c, 0x8f, 0x4b, 0x02
  ]

private def ex17Beta : List Byte :=
  [
    0xeb, 0x44, 0x40, 0x66, 0x5d, 0x38, 0x91, 0xd6,
    0x68, 0xe7, 0xe0, 0xfc, 0xaf, 0x58, 0x7f, 0x1b,
    0x4b, 0xd7, 0xfb, 0xfe, 0x99, 0xd0, 0xeb, 0x22,
    0x11, 0xcc, 0xec, 0x90, 0x49, 0x63, 0x10, 0xeb,
    0x5e, 0x33, 0x82, 0x1b, 0xc6, 0x13, 0xef, 0xb9,
    0x4d, 0xb5, 0xe5, 0xb5, 0x4c, 0x70, 0xa8, 0x48,
    0xa0, 0xbe, 0xf4, 0x55, 0x3a, 0x41, 0xbe, 0xfc,
    0x57, 0x66, 0x3b, 0x56, 0x37, 0x3a, 0x50, 0x31
  ]

/-- RFC 9381 Appendix B.3 Example 17 (locator not verified): `Ed25519.keygen`, multi-step
`encodeToCurveTAI` (`ctr = 1`), and `ecvrfNonceGeneration` on `alpha = [0x72]`. -/
theorem rfc9381_b3_ex17_keygen_tai_nonce :
    Ed25519.keygen ex17Sk = ex17Pk ∧
      encodeToCurveTAI ex17Pk [0x72] = some ex17H ∧
      ecvrfNonceGeneration ex17Sk ex17H = ex17K := by
  decide +kernel

/-- RFC 9381 Appendix B.3 Example 17 (locator not verified): `ecvrfProve`, `ecvrfDecodeProof`,
and `ecvrfProofToHash` match the published 80-byte proof `pi` and 64-byte output `beta`. -/
theorem rfc9381_b3_ex17_prove_decode_hash :
    ecvrfProve ex17Sk [0x72] = some ex17Pi ∧
      (ecvrfDecodeProof ex17Pi).map (fun (Gamma, c, s) => (encodePoint Gamma, c, s)) =
        some (ex17Pi.take 32, ex17C, ex17S) ∧
      ecvrfProofToHash ex17Pi = some ex17Beta := by
  decide +kernel

/-- RFC 9381 Appendix B.3 Example 17 (locator not verified): `ecvrfVerifyCore` accepts `ex17Pi`
and `ecvrfVerify` returns `some ex17Beta`. -/
theorem rfc9381_b3_ex17_verify :
    ecvrfVerifyCore ex17Pk [0x72] ex17Pi = true ∧
      ecvrfVerify ex17Pk [0x72] ex17Pi = some ex17Beta := by
  decide +kernel

/-! ### 3. RFC 9381 Appendix B.3 Example 18 (`alpha = 0xaf82`, `ctr = 0`) -/

private def ex18Sk : List Byte :=
  [
    0xc5, 0xaa, 0x8d, 0xf4, 0x3f, 0x9f, 0x83, 0x7b,
    0xed, 0xb7, 0x44, 0x2f, 0x31, 0xdc, 0xb7, 0xb1,
    0x66, 0xd3, 0x85, 0x35, 0x07, 0x6f, 0x09, 0x4b,
    0x85, 0xce, 0x3a, 0x2e, 0x0b, 0x44, 0x58, 0xf7
  ]

private def ex18Pk : List Byte :=
  [
    0xfc, 0x51, 0xcd, 0x8e, 0x62, 0x18, 0xa1, 0xa3,
    0x8d, 0xa4, 0x7e, 0xd0, 0x02, 0x30, 0xf0, 0x58,
    0x08, 0x16, 0xed, 0x13, 0xba, 0x33, 0x03, 0xac,
    0x5d, 0xeb, 0x91, 0x15, 0x48, 0x90, 0x80, 0x25
  ]

private def ex18H : List Byte :=
  [
    0xbf, 0x43, 0x39, 0x37, 0x6f, 0x55, 0x42, 0x81,
    0x1d, 0xe6, 0x15, 0xe3, 0x31, 0x3d, 0x2b, 0x36,
    0xf6, 0xf5, 0x3c, 0x0a, 0xcf, 0xeb, 0xb4, 0x82,
    0x15, 0x97, 0x11, 0x20, 0x11, 0x92, 0x57, 0x6a
  ]

private def ex18K : ℕ :=
  4874251360478361299460346149690476248165805717829363080160533645698369650015

private def ex18C : ℕ :=
  256061336870346664234332143654349028246

private def ex18S : ℕ :=
  6599574840154264409624913799491291051880343989525230754613478658274573823205

private def ex18Pi : List Byte :=
  [
    0x9b, 0xc0, 0xf7, 0x91, 0x19, 0xcc, 0x56, 0x04,
    0xbf, 0x02, 0xd2, 0x3b, 0x4c, 0xae, 0xde, 0x71,
    0x39, 0x3c, 0xed, 0xfb, 0xb1, 0x91, 0x43, 0x4d,
    0xd0, 0x16, 0xd3, 0x01, 0x77, 0xcc, 0xbf, 0x80,
    0x96, 0xbb, 0x47, 0x4e, 0x53, 0x89, 0x5c, 0x36,
    0x2d, 0x86, 0x28, 0xee, 0x9f, 0x9e, 0xa3, 0xc0,
    0xe5, 0x2c, 0x7a, 0x5c, 0x69, 0x1b, 0x6c, 0x18,
    0xc9, 0x97, 0x98, 0x66, 0x56, 0x8a, 0xdd, 0x7a,
    0x2d, 0x41, 0xb0, 0x0b, 0x05, 0x08, 0x1e, 0xd0,
    0xf5, 0x8e, 0xe5, 0xe3, 0x1b, 0x3a, 0x97, 0x0e
  ]

private def ex18Beta : List Byte :=
  [
    0x64, 0x54, 0x27, 0xe5, 0xd0, 0x0c, 0x62, 0xa2,
    0x3f, 0xb7, 0x03, 0x73, 0x2f, 0xa5, 0xd8, 0x92,
    0x94, 0x09, 0x35, 0x94, 0x21, 0x01, 0xe4, 0x56,
    0xec, 0xca, 0x7b, 0xb2, 0x17, 0xc6, 0x1c, 0x45,
    0x21, 0x18, 0xfe, 0xc1, 0x21, 0x92, 0x02, 0xa0,
    0xed, 0xcf, 0x03, 0x8b, 0xb6, 0x37, 0x32, 0x41,
    0x57, 0x8b, 0xe7, 0x21, 0x7b, 0xa8, 0x5a, 0x26,
    0x87, 0xf7, 0xa0, 0x31, 0x0b, 0x2d, 0xf1, 0x9f
  ]

/-- RFC 9381 Appendix B.3 Example 18 (locator not verified): `Ed25519.keygen`, `encodeToCurveTAI`
(`ctr = 0`), and `ecvrfNonceGeneration` on `alpha = [0xaf, 0x82]`. -/
theorem rfc9381_b3_ex18_keygen_tai_nonce :
    Ed25519.keygen ex18Sk = ex18Pk ∧
      encodeToCurveTAI ex18Pk [0xaf, 0x82] = some ex18H ∧
      ecvrfNonceGeneration ex18Sk ex18H = ex18K := by
  decide +kernel

/-- RFC 9381 Appendix B.3 Example 18 (locator not verified): `ecvrfProve`, `ecvrfDecodeProof`,
and `ecvrfProofToHash` match the published 80-byte proof `pi` and 64-byte output `beta`. -/
theorem rfc9381_b3_ex18_prove_decode_hash :
    ecvrfProve ex18Sk [0xaf, 0x82] = some ex18Pi ∧
      (ecvrfDecodeProof ex18Pi).map (fun (Gamma, c, s) => (encodePoint Gamma, c, s)) =
        some (ex18Pi.take 32, ex18C, ex18S) ∧
      ecvrfProofToHash ex18Pi = some ex18Beta := by
  decide +kernel

/-- RFC 9381 Appendix B.3 Example 18 (locator not verified): `ecvrfVerifyCore` accepts `ex18Pi`
and `ecvrfVerify` returns `some ex18Beta`. -/
theorem rfc9381_b3_ex18_verify :
    ecvrfVerifyCore ex18Pk [0xaf, 0x82] ex18Pi = true ∧
      ecvrfVerify ex18Pk [0xaf, 0x82] ex18Pi = some ex18Beta := by
  decide +kernel

/-! ### 4. Negative and tamper-rejection boundaries -/

/-- Flipping a single bit in `Gamma` (byte `0`), `c` (byte `32`), or `s` (byte `48`) of Example
16's proof causes `ecvrfVerifyCore` to return `false` and `ecvrfVerify` to return `none`. -/
theorem rfc9381_tamper_gamma_c_s_rejected :
    let piBadGamma := flipLsbAt ex16Pi 0
    let piBadC := flipLsbAt ex16Pi 32
    let piBadS := flipLsbAt ex16Pi 48
    ecvrfVerifyCore ex16Pk [] piBadGamma = false ∧
      ecvrfVerify ex16Pk [] piBadGamma = none ∧
      ecvrfVerifyCore ex16Pk [] piBadC = false ∧
      ecvrfVerify ex16Pk [] piBadC = none ∧
      ecvrfVerifyCore ex16Pk [] piBadS = false ∧
      ecvrfVerify ex16Pk [] piBadS = none := by
  decide +kernel

/-- Tampering the VRF input `alpha` (extending `[]` to `[0x00]` on Example 16 or flipping 1 bit of
`[0x72]` to `[0x73]` on Example 17) or the public key (1-bit flip in `ex16Pk` or substituting valid
key `ex17Pk`) causes `ecvrfVerifyCore = false` and `ecvrfVerify = none`. -/
theorem rfc9381_tamper_alpha_and_pk_rejected :
    let pkBad := flipLsbAt ex16Pk 0
    ecvrfVerifyCore ex16Pk [0x00] ex16Pi = false ∧
      ecvrfVerify ex16Pk [0x00] ex16Pi = none ∧
      ecvrfVerifyCore ex17Pk [0x73] ex17Pi = false ∧
      ecvrfVerify ex17Pk [0x73] ex17Pi = none ∧
      ecvrfVerifyCore pkBad [] ex16Pi = false ∧
      ecvrfVerify pkBad [] ex16Pi = none ∧
      ecvrfVerifyCore ex17Pk [] ex16Pi = false ∧
      ecvrfVerify ex17Pk [] ex16Pi = none := by
  decide +kernel

/-- Non-canonical scalar `s = ell25519` (exact canonicality boundary `ell25519 ≤ s`), wrong proof
lengths (`79` and `81` bytes), and wrong public-key length (`31` bytes) are all rejected by
`ecvrfDecodeProof`, `ecvrfProofToHash`, `ecvrfVerifyCore`, and `ecvrfVerify`. -/
theorem rfc9381_noncanonical_s_and_wrong_length_rejected :
    let piNonCanonS := ex16Pi.take 48 ++ natToBytesLE 32 ell25519
    let pi79 := ex16Pi.take 79
    let pi81 := ex16Pi ++ [0x00]
    ecvrfDecodeProof piNonCanonS = none ∧
      ecvrfProofToHash piNonCanonS = none ∧
      ecvrfVerifyCore ex16Pk [] piNonCanonS = false ∧
      ecvrfVerify ex16Pk [] piNonCanonS = none ∧
      ecvrfDecodeProof pi79 = none ∧
      ecvrfProofToHash pi79 = none ∧
      ecvrfVerifyCore ex16Pk [] pi79 = false ∧
      ecvrfVerify ex16Pk [] pi79 = none ∧
      ecvrfDecodeProof pi81 = none ∧
      ecvrfProofToHash pi81 = none ∧
      ecvrfVerifyCore ex16Pk [] pi81 = false ∧
      ecvrfVerify ex16Pk [] pi81 = none ∧
      ecvrfVerifyCore (ex16Pk.take 31) [] ex16Pi = false ∧
      ecvrfVerify (ex16Pk.take 31) [] ex16Pi = none := by
  decide +kernel

/-! ### 5. Order-8 torsion cofactor-clearing separation on Example 16 -/

private def ex16Torsion8Pi : List Byte :=
  [
    0x73, 0xe1, 0x8f, 0x9e, 0x4c, 0xfd, 0x8f, 0x14,
    0x89, 0xaf, 0x0a, 0x96, 0x05, 0x66, 0x03, 0xc2,
    0x39, 0xbd, 0x02, 0xc0, 0xb4, 0xc5, 0xae, 0x6a,
    0xb5, 0xce, 0x46, 0xf5, 0xc2, 0xe3, 0x51, 0x54,
    0xc8, 0x53, 0x8d, 0xba, 0x66, 0x05, 0x40, 0x37,
    0x00, 0x49, 0x11, 0x09, 0xc9, 0xab, 0xa9, 0x59,
    0xc4, 0x4e, 0x9e, 0x0d, 0x59, 0x10, 0x8b, 0xdb,
    0xe3, 0x88, 0x2a, 0xad, 0xf7, 0x6f, 0x48, 0x3f,
    0xba, 0x16, 0x36, 0x30, 0xd6, 0xcc, 0xcc, 0xa1,
    0xd9, 0x58, 0xcb, 0x31, 0xb6, 0x2a, 0x74, 0x0e
  ]

private def ex16BetaUncofactored : List Byte :=
  [
    0x92, 0x91, 0x63, 0xb6, 0x3f, 0xca, 0x39, 0xce,
    0x34, 0x95, 0xeb, 0x4a, 0xf8, 0x6c, 0x92, 0x84,
    0x47, 0xdf, 0x0d, 0xb7, 0x22, 0xae, 0x7c, 0xd4,
    0xbe, 0x76, 0xad, 0x99, 0x2b, 0xae, 0x01, 0x00,
    0x1e, 0xd0, 0xc4, 0xa1, 0xeb, 0x16, 0xbb, 0x37,
    0xae, 0x75, 0x49, 0x04, 0xfb, 0xb2, 0xa1, 0x0c,
    0x97, 0x92, 0x8b, 0xe6, 0xd2, 0x40, 0xcc, 0x04,
    0xea, 0x75, 0x76, 0x2d, 0x7c, 0xc4, 0x34, 0x9f
  ]

private def ex16Torsion8BetaUncofactored : List Byte :=
  [
    0xbf, 0x5d, 0xf5, 0xf1, 0xb9, 0xc5, 0xa1, 0x63,
    0x05, 0xe5, 0x6e, 0xd6, 0x4b, 0x2a, 0xbe, 0x05,
    0x23, 0xef, 0xfb, 0x44, 0x56, 0x74, 0x3b, 0x29,
    0x8b, 0x8e, 0x67, 0xcd, 0x2c, 0x3f, 0xed, 0x05,
    0xe0, 0x8c, 0x9d, 0x85, 0x4f, 0x97, 0x11, 0xac,
    0x66, 0x96, 0x8c, 0xf5, 0x86, 0x12, 0x3f, 0xec,
    0x66, 0xdd, 0xb7, 0x31, 0xdc, 0x6f, 0xc0, 0xa6,
    0x73, 0xe6, 0x96, 0x60, 0xd2, 0x2e, 0x27, 0x86
  ]

/-- Cofactor-clearing separation on RFC 9381 Example 16 (`alpha = []`): shifting `Gamma` by the
canonical order-8 torsion point `EdDSABUFF.order8Point` (with nonce `k = 1`, yielding a challenge
divisible by `8`) produces a distinct proof `ex16Torsion8Pi ≠ ex16Pi` that passes full RFC 9381
verification (`ecvrfVerifyCore = true`) and yields the identical 64-byte `ex16Beta` under
cofactor-cleared `ecvrfProofToHash` and `ecvrfVerify`, whereas `ecvrfProofToHashUncofactored` and
`ecvrfVerifyUncofactored` diverge to distinct 64-byte outputs. -/
theorem rfc9381_ex16_order8_torsion_cofactor_clearing_separation :
    ex16Torsion8Pi ≠ ex16Pi ∧
      ((ecvrfDecodeProof ex16Pi).bind fun p =>
        (ecvrfDecodeProof ex16Torsion8Pi).map fun q =>
          extEq (extAdd (extOfAffine p.1) (extOfAffine order8Point)) (extOfAffine q.1)) =
        some true ∧
      ecvrfVerifyCore ex16Pk [] ex16Torsion8Pi = true ∧
      ecvrfProofToHash ex16Torsion8Pi = some ex16Beta ∧
      ecvrfVerify ex16Pk [] ex16Torsion8Pi = some ex16Beta ∧
      ecvrfProofToHashUncofactored ex16Pi = some ex16BetaUncofactored ∧
      ecvrfProofToHashUncofactored ex16Torsion8Pi = some ex16Torsion8BetaUncofactored ∧
      ecvrfVerifyUncofactored ex16Pk [] ex16Pi = some ex16BetaUncofactored ∧
      ecvrfVerifyUncofactored ex16Pk [] ex16Torsion8Pi = some ex16Torsion8BetaUncofactored ∧
      ex16BetaUncofactored ≠ ex16Torsion8BetaUncofactored := by
  decide +kernel

/-! ### 6. Try-And-Increment small-order identity skip and counter boundary -/

/-- RFC 9381 Section 5.4.1.1 small-order skip and counter-overflow boundary:
`encodeToCurveTAILoopWith` skips valid encodings of all four representative small-order points
(`order8Point`, `order4Point`, `order2Point`, `0`) on `ctr = 0..3` to accept `8 • basePoint` at
`ctr = 4`, returns `none` when every candidate decodes to a small-order point, and returns `none`
for `ctr ≥ 256`. -/
theorem rfc9381_tai_skips_small_order_and_rejects_exhausted :
    let mockTaiSkipSmallOrder : List Byte → List Byte := fun inp =>
      match inp.dropLast.getLast? with
      | some 0 => encodePoint order8Point ++ List.replicate 32 0
      | some 1 => encodePoint order4Point ++ List.replicate 32 0
      | some 2 => encodePoint order2Point ++ List.replicate 32 0
      | some 3 => encodePoint 0 ++ List.replicate 32 0
      | _ => encodePoint basePoint ++ List.replicate 32 0
    encodeToCurveTAILoopWith mockTaiSkipSmallOrder ex16Pk [] 8 0 =
        some (encodeExtPoint (extMul8 (extOfAffine basePoint))) ∧
      encodeToCurveTAILoopWith (fun _ => encodePoint order8Point ++ List.replicate 32 0)
        ex16Pk [] 8 0 = none ∧
      encodeToCurveTAILoop ex16Pk [] 1 256 = none := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.RFC9381Ecvrf
