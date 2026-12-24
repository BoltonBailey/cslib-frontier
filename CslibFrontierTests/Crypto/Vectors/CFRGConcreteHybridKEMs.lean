/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.Profiles
import CslibFrontierTests.Crypto.Vectors.FIPS202Sha3AndShake

/-!
# Official CFRG Concrete Hybrid KEM Test Vectors (`draft-irtf-cfrg-concrete-hybrid-kems`)

Kernel-verified conformance tests (`decide` / `decide +kernel`, zero `native_decide`, zero
`sorry`, default `maxHeartbeats`) against official vector `[0]` for every named `CG` profile in
`cfrg/draft-irtf-cfrg-concrete-hybrid-kems` (`test-vectors.json`, commit `e76e1939fb5b`;
[ConnollyBarnes2026], Sections 4.1–4.3 and 6), directly invoking canonical definitions from
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.Profiles`,
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Framing`,
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P256Group`,
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.X25519Group`,
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P384Group`, and
`CslibFrontier.Crypto.Primitives.Hash.Keccak` (reusing the proved-equivalent fast lane evaluator
from `CslibFrontierTests.Crypto.Vectors.FIPS202Sha3AndShake`):

* **`MLKEM768-P256`** ([ConnollyBarnes2026], Section 4.1): `mlkem768P256ExpandSeed` (`SHAKE256`
  `32B -> (64B, 128B)`), `p256NominalGroup.randomScalar`, `p256NominalGroup.publicKey`, symmetric
  `p256NominalGroup.dhSharedSecret`, FIPS 203 `H(ek_pq)` & `G(m || H(ek_pq))` (`ss_pq`), wire
  concatenation/split (`1249/1153`), and `Keccak.sha3256 (encodeC2PRIBytes ...)` matching exact
  official `shared_secret`.
* **`MLKEM768-X25519`** ([ConnollyBarnes2026], Section 4.2, concrete `CG` X-Wing):
  `mlkem768X25519ExpandSeed` (`SHAKE256` `32B -> (64B, 32B)`), `x25519NominalGroup.randomScalar`,
  `x25519NominalGroup.publicKey`, symmetric `x25519NominalGroup.dhSharedSecret`, wire framing
  (`1216/1120`), and both `encodeC2PRIBytes` and `encodeXWingBytes` KDF evaluations matching exact
  official `shared_secret`.
* **`MLKEM1024-P384`** ([ConnollyBarnes2026], Section 4.3): `mlkem1024P384ExpandSeed` (`SHAKE256`
  `32B -> (64B, 48B)`), `p384NominalGroup.randomScalar`, `p384NominalGroup.publicKey`, symmetric
  `p384NominalGroup.dhSharedSecret`, FIPS 203 `H(ek_pq)` & `G(m || H(ek_pq))` (`ss_pq`), wire
  framing (`1665/1665`), and `Keccak.sha3256 (encodeC2PRIBytes ...)` matching exact official
  `shared_secret`.
* **Negative, tamper, and domain-separation vectors**: wrong-length seed rejection, invalid P-256 /
  P-384 SEC 1 point rejection, X25519 all-zero DH rejection, 1-bit `ct_t` tamper avalanche on all
  three profiles, and cross-profile `C2PRICombiner` non-collision.
* **Concrete pointwise bounded-noise correctness witnesses**: kernel-verified non-vacuity witnesses
  for `mlkem768P256KEM_decaps_encaps_of_noise_le`, `mlkem768X25519KEM_decaps_encaps_of_noise_le`,
  and `mlkem1024P384KEM_decaps_encaps_of_noise_le` directly over pinned `fipsMLKEMByteOracles` on
  official vector `[0]` (`vec0Seed`, `vec0Msg`, `B = 830`).
* **Full FIPS 203 NTT wire regression KATs**: kernel-verified bit-for-bit wire tests directly over
  `matrixFromSeedPrefix 840`, `mlkemKeyGenInternal`, `mlkemEncapsInternal`, `mlkemDecaps`, and the
  concrete hybrid profiles (`mlkem768P256KEM`, `mlkem768X25519KEM`, `mlkem1024P384KEM`) against
  NIST ACVP ML-KEM-512 `tc1` (KeyGen `ek` and Encaps `ct`/`K`) and official CFRG vector `[0]`
  (`ML-KEM-768` and `ML-KEM-1024` KeyGen, Encaps, Decaps round-trip, 1-bit ciphertext tamper
  implicit rejection, and end-to-end hybrid `deriveKeyPair`, `encaps`, and `decaps`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.CFRGConcreteHybridKEMs

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.KEM.HybridCombiner
open Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
open CslibFrontierTests.Crypto.Vectors.FIPS202Sha3AndShake

/-! ### Curve Raw-Evaluator Bridges for `p256NominalGroup` and `p384NominalGroup` -/

private theorem p256_encodeUncompressed_of_toRaw {P : P256.P256Point} {x y : ℕ}
    (h : P256.toRaw P = some ⟨x, y⟩) :
    P256.encodeUncompressed P =
      0x04 :: ((natToFixedBytesBE 32 x).toList ++ (natToFixedBytesBE 32 y).toList) := by
  cases P with
  | zero => cases h
  | some px py hns =>
    simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private theorem p256_encodeXCoord_of_toRaw {P : P256.P256Point} {x y : ℕ}
    (h : P256.toRaw P = some ⟨x, y⟩) :
    P256.encodeXCoord P = some (natToFixedBytesBE 32 x).toList := by
  cases P with
  | zero => cases h
  | some px py hns =>
    simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private theorem p256_rawSmul_toRaw {k : ℕ} (hk : k < 2 ^ 256) {P : P256.P256Point}
    {px py rx ry : ℕ} (hP : P256.toRaw P = some ⟨px, py⟩)
    (hchk : P256.rawSmulAux 256 k (some ⟨px, py⟩) none = some ⟨rx, ry⟩) :
    P256.toRaw (k • P) = some ⟨rx, ry⟩ := by
  have h := P256.rawSmulAux_toRaw 256 k P 0 hk
  rw [zero_add, hP, show P256.toRaw 0 = none from ShortWeierstrassRaw.toRaw_zero ZMod.val] at h
  exact h.symm.trans hchk

private theorem p384_encodeUncompressed_of_toRaw {P : P384.P384Point} {x y : ℕ}
    (h : P384.toRaw P = some ⟨x, y⟩) :
    P384.encodeUncompressed P =
      0x04 :: ((natToFixedBytesBE 48 x).toList ++ (natToFixedBytesBE 48 y).toList) := by
  cases P with
  | zero => cases h
  | some px py hns =>
    simp only [P384.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private theorem p384_encodeXCoord_of_toRaw {P : P384.P384Point} {x y : ℕ}
    (h : P384.toRaw P = some ⟨x, y⟩) :
    P384.encodeXCoord P = some (natToFixedBytesBE 48 x).toList := by
  cases P with
  | zero => cases h
  | some px py hns =>
    simp only [P384.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private theorem p384_rawSmul_toRaw {k : ℕ} {P : P384.P384Point} {px py rx ry : ℕ}
    (hP : P384.toRaw P = some ⟨px, py⟩)
    (hchk : P384.rawSmul k (some ⟨px, py⟩) = some ⟨rx, ry⟩) :
    P384.toRaw (k • P) = some ⟨rx, ry⟩ := by
  have h := P384.rawSmul_toRaw k P
  rw [hP] at h
  exact h.symm.trans hchk

/-! ### Shared Official Vector `[0]` Inputs (`seed`, `m`, `dk_pq`, `ek_pq`) -/

private def vec0Seed : List Byte := List.replicate 32 0x00

private def vec0Msg : List Byte := List.replicate 32 0x64

private def vec0DkPQ : List Byte :=
  [0xf5, 0x97, 0x7c, 0x82, 0x83, 0x54, 0x6a, 0x63, 0x72, 0x3b, 0xc3, 0x1d,
   0x26, 0x19, 0x12, 0x4f, 0x11, 0xdb, 0x46, 0x58, 0x64, 0x33, 0x36, 0x74,
   0x1d, 0xf8, 0x17, 0x57, 0xd5, 0xad, 0x30, 0x62, 0x22, 0x1e, 0x12, 0x43,
   0x11, 0xec, 0x7f, 0x71, 0x81, 0x56, 0x8d, 0xe7, 0x93, 0x8d, 0xf8, 0x05,
   0xd8, 0x94, 0xf5, 0xfd, 0xed, 0x46, 0x50, 0x01, 0xa0, 0x4e, 0x26, 0x0a,
   0x49, 0x48, 0x2c, 0xf5]

private def vec0EkPQ768 : List Byte :=
  [0x3d, 0x20, 0x9f, 0x71, 0x67, 0x52, 0xf6, 0x40, 0x8e, 0x7f, 0x89, 0xbc,
   0xee, 0xf9, 0x7a, 0xc3, 0x88, 0x53, 0x00, 0x45, 0x37, 0x79, 0x27, 0x64,
   0x4e, 0xf0, 0x46, 0xc0, 0xa7, 0xca, 0xe9, 0x78, 0xc8, 0x84, 0x1a, 0x01,
   0x33, 0xaa, 0xc4, 0xf1, 0xe1, 0xa7, 0x02, 0x72, 0x77, 0xf6, 0x71, 0x21,
   0x9c, 0xf5, 0x8b, 0x85, 0xd2, 0x9c, 0x8f, 0xec, 0x08, 0xed, 0xd4, 0x32,
   0xe7, 0x87, 0xa3, 0xcf, 0x99, 0x36, 0xfe, 0x00, 0x26, 0xa1, 0x13, 0xcb,
   0x9e, 0xfb, 0x1d, 0x72, 0x14, 0x04, 0x95, 0x27, 0xbf, 0xe2, 0x14, 0x1e,
   0xa1, 0x70, 0xb0, 0x29, 0x4a, 0x59, 0x40, 0x3a, 0xb0, 0xce, 0x16, 0x76,
   0x0a, 0x8b, 0xaa, 0x95, 0xb8, 0x23, 0xcb, 0xb8, 0xaa, 0xcd, 0xcc, 0x17,
   0xef, 0x32, 0x77, 0x52, 0x23, 0xc7, 0x91, 0xe3, 0x74, 0x01, 0x63, 0x94,
   0x1f, 0x9b, 0xb3, 0xf6, 0x33, 0x46, 0xbe, 0xf1, 0xc0, 0x50, 0xc3, 0x1f,
   0x93, 0x2c, 0x62, 0x71, 0x94, 0x29, 0xaf, 0xf1, 0x4c, 0x2b, 0xd4, 0x38,
   0xab, 0x13, 0x5b, 0xed, 0x69, 0x2d, 0x56, 0xc7, 0x7c, 0x04, 0xcb, 0xbf,
   0xfd, 0x63, 0x35, 0xb5, 0x78, 0x31, 0x8b, 0x51, 0x37, 0x71, 0xe8, 0x4b,
   0x14, 0xea, 0x82, 0x12, 0x62, 0x14, 0x1c, 0xa0, 0x06, 0xcc, 0xb8, 0xbf,
   0x25, 0x00, 0xaa, 0x10, 0x08, 0x97, 0x0f, 0x21, 0x6f, 0xe7, 0xf1, 0xae,
   0x34, 0x12, 0x5a, 0xa2, 0x90, 0x49, 0x2c, 0x06, 0x9a, 0x18, 0x92, 0x22,
   0xad, 0xc3, 0x22, 0xf9, 0x76, 0x49, 0xc7, 0x62, 0xc7, 0xd3, 0x12, 0x8a,
   0xd3, 0xbb, 0x26, 0x67, 0x97, 0x1d, 0x07, 0x44, 0x01, 0x4b, 0xc3, 0xb6,
   0x74, 0x45, 0xcb, 0xcd, 0x0b, 0x3e, 0x7e, 0xa6, 0x9f, 0xb1, 0xcb, 0x9f,
   0x9c, 0x33, 0x1f, 0x97, 0x48, 0x79, 0x20, 0x18, 0x72, 0x92, 0x92, 0x6d,
   0x04, 0xa2, 0x5a, 0x26, 0x50, 0xab, 0xbd, 0x44, 0x98, 0x2b, 0xb0, 0xc3,
   0xc6, 0x30, 0x1f, 0xe6, 0xa6, 0x13, 0x30, 0xd2, 0x4d, 0x8a, 0x3c, 0x70,
   0x21, 0xdc, 0x3e, 0x33, 0x92, 0xc7, 0x9a, 0x13, 0x9b, 0x37, 0x61, 0x3b,
   0xba, 0x67, 0xa2, 0x98, 0x42, 0x98, 0x50, 0x7b, 0x84, 0xa4, 0xd6, 0x1e,
   0xef, 0x18, 0xac, 0xfb, 0x97, 0x9a, 0xf2, 0xd3, 0x9c, 0xaa, 0x4c, 0x0d,
   0xb4, 0x51, 0x38, 0x15, 0x35, 0x9d, 0x76, 0xfc, 0x37, 0x8c, 0x63, 0xa7,
   0xf4, 0xf3, 0x05, 0x3b, 0x17, 0x16, 0x8d, 0x02, 0x21, 0xcf, 0x0c, 0x2e,
   0xec, 0x55, 0x14, 0xba, 0x23, 0x5f, 0x81, 0xd0, 0x4d, 0x67, 0xc3, 0xb5,
   0xc5, 0x18, 0x09, 0x49, 0x17, 0x67, 0x1c, 0x26, 0xa7, 0xc0, 0x46, 0x45,
   0x75, 0x33, 0xcc, 0x32, 0x84, 0x45, 0x81, 0x27, 0x7a, 0x03, 0xeb, 0x06,
   0x5c, 0x45, 0x29, 0xa7, 0x79, 0xa9, 0xa5, 0x87, 0x8f, 0x2a, 0xac, 0x3f,
   0x81, 0xdb, 0x9e, 0xd3, 0xd8, 0xc9, 0x34, 0x56, 0x97, 0x05, 0x8c, 0xbb,
   0x99, 0xd3, 0x79, 0xbc, 0xa1, 0x6d, 0x8f, 0xdb, 0x61, 0xd1, 0x29, 0x96,
   0x03, 0x90, 0x52, 0x47, 0x91, 0xb9, 0xd3, 0xe5, 0x01, 0xb9, 0x00, 0xbd,
   0x1e, 0x50, 0x02, 0xe0, 0x95, 0xbe, 0x06, 0xc2, 0x3f, 0x1f, 0xb2, 0x12,
   0xf5, 0x80, 0x1f, 0x24, 0xb6, 0xb2, 0x8c, 0x0c, 0x54, 0x93, 0xd2, 0x46,
   0xd0, 0x2a, 0xa2, 0x9f, 0xa3, 0xac, 0xfb, 0xe1, 0x5a, 0xc4, 0xe2, 0x12,
   0xeb, 0x0b, 0x6f, 0x69, 0xeb, 0xbe, 0xa2, 0x59, 0xa2, 0x70, 0x3a, 0xa4,
   0xc3, 0x08, 0x22, 0x4b, 0xdb, 0x74, 0x1c, 0x65, 0xc7, 0xa5, 0xd4, 0xbf,
   0xf7, 0x88, 0x27, 0x95, 0x07, 0xbb, 0xfe, 0x51, 0x3d, 0x7a, 0xa5, 0x69,
   0x4e, 0x7b, 0x3c, 0xdf, 0x62, 0xab, 0x36, 0x43, 0x27, 0x42, 0xd4, 0xa0,
   0xca, 0x9b, 0x35, 0x70, 0xba, 0x74, 0x2f, 0xa8, 0x03, 0xb4, 0x69, 0x89,
   0xc8, 0x52, 0x6e, 0xa5, 0x86, 0xcc, 0x4f, 0xc3, 0x28, 0x66, 0x14, 0x3b,
   0x79, 0x60, 0x17, 0x25, 0xfa, 0x54, 0x5f, 0xd2, 0x80, 0xb4, 0x04, 0x53,
   0x03, 0x18, 0xbb, 0xc3, 0x37, 0x11, 0x94, 0x71, 0x0b, 0x6d, 0x74, 0xbe,
   0xaa, 0x62, 0x9e, 0xb1, 0x8a, 0x36, 0xa9, 0x53, 0xb7, 0x59, 0x15, 0xae,
   0x96, 0x99, 0x9b, 0xa5, 0xc8, 0x8c, 0xdc, 0x56, 0xa4, 0x68, 0x61, 0xc5,
   0x00, 0x32, 0xc9, 0xb6, 0x30, 0xbc, 0xc1, 0x44, 0x5a, 0x30, 0x87, 0x89,
   0x79, 0xbc, 0x55, 0xa2, 0xc0, 0x95, 0x5b, 0xf3, 0x99, 0xb2, 0x31, 0x20,
   0x3b, 0x90, 0xc6, 0x51, 0xb6, 0xaf, 0xe0, 0xe2, 0x42, 0xb5, 0xa5, 0x43,
   0x25, 0x0b, 0x14, 0x2f, 0x72, 0x91, 0xed, 0x75, 0x3d, 0x81, 0x60, 0x98,
   0xf7, 0x91, 0x33, 0x02, 0xa8, 0xce, 0x91, 0x64, 0x17, 0x16, 0x62, 0x3d,
   0x4f, 0xc2, 0xac, 0x67, 0x72, 0xaa, 0x5f, 0x36, 0x74, 0x04, 0x2b, 0x7c,
   0x4a, 0x18, 0xa2, 0x18, 0x62, 0x89, 0xa4, 0xac, 0x4e, 0x20, 0x07, 0x74,
   0x59, 0x6c, 0xa0, 0x3e, 0x67, 0x98, 0xc7, 0x50, 0x6b, 0x98, 0x49, 0x99,
   0xdb, 0x6a, 0xc1, 0x42, 0x58, 0x6b, 0xae, 0x07, 0x99, 0xf1, 0xe7, 0x76,
   0xf9, 0xf5, 0x24, 0x7d, 0xc5, 0x74, 0xd8, 0x55, 0x6d, 0xdf, 0x9b, 0xbb,
   0xc4, 0xca, 0x36, 0x43, 0x26, 0x34, 0x57, 0xf7, 0x42, 0x48, 0x01, 0x0d,
   0x62, 0xd4, 0x31, 0x12, 0x68, 0x36, 0x0a, 0xec, 0xb4, 0x90, 0x2b, 0x45,
   0x0b, 0xf2, 0x05, 0x0e, 0xcb, 0x8b, 0xa7, 0xa9, 0x28, 0x20, 0xd2, 0x33,
   0xf5, 0xa1, 0x4e, 0xd3, 0x12, 0x25, 0xa1, 0xd1, 0x7c, 0xa6, 0xf1, 0x9e,
   0x82, 0x58, 0x94, 0xcf, 0xb1, 0x80, 0x7d, 0x92, 0x2c, 0xbd, 0x60, 0x76,
   0x11, 0x34, 0xbe, 0x41, 0x91, 0x44, 0xbc, 0xf7, 0x20, 0x06, 0x36, 0x6a,
   0x44, 0x60, 0x13, 0x7a, 0xd9, 0x13, 0x6c, 0x11, 0x3f, 0x05, 0xeb, 0x54,
   0xc4, 0x09, 0x52, 0x0e, 0xdc, 0x72, 0xe4, 0x15, 0x0c, 0xc3, 0xa2, 0x4b,
   0x0f, 0x81, 0x9e, 0xec, 0x11, 0xbb, 0xd1, 0x9c, 0xa9, 0x64, 0x5b, 0x08,
   0x10, 0xa6, 0x0b, 0x4a, 0x8a, 0x9e, 0x9c, 0x39, 0x55, 0x39, 0x6a, 0x16,
   0x53, 0x95, 0x5b, 0x04, 0x7b, 0xcf, 0x4f, 0x98, 0x43, 0x3c, 0x27, 0x23,
   0x6c, 0x57, 0x0d, 0x75, 0xf8, 0x09, 0xe4, 0x4a, 0xaf, 0x2d, 0xc3, 0x36,
   0x65, 0x82, 0x63, 0x51, 0x87, 0x2c, 0x29, 0x33, 0x50, 0xab, 0x32, 0x45,
   0x18, 0xc8, 0xc0, 0xc8, 0x0b, 0x52, 0x1c, 0x80, 0xc8, 0x1a, 0x56, 0xbd,
   0xc9, 0x68, 0xa5, 0x65, 0x03, 0x15, 0xa8, 0x30, 0xc8, 0xbb, 0x17, 0x53,
   0x2c, 0x62, 0xcc, 0xc2, 0x3b, 0x1d, 0x46, 0x41, 0x2c, 0x25, 0x6b, 0x22,
   0x4f, 0xd4, 0x67, 0x44, 0x91, 0x80, 0x35, 0x01, 0xd0, 0x14, 0x31, 0x25,
   0xc7, 0x57, 0x72, 0x39, 0x68, 0x99, 0x65, 0xb6, 0x98, 0x9c, 0xa5, 0x61,
   0x79, 0x3c, 0x0f, 0x85, 0xc6, 0x2a, 0x9e, 0x13, 0x48, 0x7d, 0xa1, 0x76,
   0x62, 0xa7, 0x18, 0x8c, 0x70, 0xb1, 0x04, 0x0a, 0x67, 0xed, 0x4c, 0x3f,
   0x85, 0xe7, 0x4e, 0x36, 0x91, 0x82, 0x2f, 0xb9, 0x63, 0x14, 0xd6, 0x13,
   0x4f, 0xe6, 0xa6, 0x26, 0xb3, 0xcb, 0xe1, 0x46, 0x1d, 0x62, 0xa7, 0xb5,
   0x73, 0xb2, 0xcc, 0x75, 0x57, 0x9f, 0xfa, 0x22, 0x96, 0x7e, 0x36, 0xce,
   0xb2, 0xa1, 0xaa, 0x0b, 0x71, 0x87, 0x5a, 0x22, 0x75, 0x1d, 0x70, 0x6b,
   0x72, 0xca, 0x9e, 0xcd, 0x0c, 0x81, 0x00, 0xad, 0x0a, 0xa5, 0x80, 0x09,
   0xa5, 0xc8, 0x3f, 0xff, 0xe9, 0x17, 0x59, 0xe6, 0xba, 0xa0, 0xa9, 0x34,
   0x5a, 0xf9, 0x9f, 0xe3, 0xb6, 0x95, 0x09, 0xdb, 0xc8, 0x40, 0x32, 0x86,
   0x88, 0x44, 0xab, 0x3f, 0x65, 0xbb, 0x1d, 0xf8, 0xbe, 0xad, 0xf3, 0x64,
   0x42, 0xe4, 0x8e, 0x33, 0x9c, 0x96, 0x70, 0x23, 0xa5, 0x25, 0x41, 0x15,
   0x44, 0xc7, 0x89, 0xa2, 0xf0, 0x4d, 0xac, 0xd0, 0x6f, 0xfe, 0xf7, 0x83,
   0x02, 0x21, 0x04, 0x50, 0xb9, 0x31, 0xf6, 0xb4, 0xc3, 0x2a, 0xab, 0x34,
   0xa3, 0xf5, 0x26, 0x0b, 0x81, 0x0f, 0x4c, 0x9a, 0x94, 0x6f, 0xc2, 0x2d,
   0x3b, 0xaa, 0xba, 0xa8, 0x0b, 0xa8, 0xd9, 0x95, 0x5d, 0x6d, 0xc3, 0x5e,
   0x86, 0x09, 0xb4, 0x25, 0x6b, 0x48, 0x2c, 0xdc, 0x9d, 0x89, 0x77, 0xc1,
   0xa4, 0x7a, 0x35, 0x4e, 0x7c, 0x52, 0x7f, 0xdb, 0x16, 0x72, 0xe1, 0x66,
   0x91, 0x7b, 0x95, 0xcd, 0x63, 0x51, 0x82, 0x02, 0x61, 0xda, 0xab, 0x36,
   0x1f, 0x8a, 0x2d, 0xcb, 0xb2, 0x40, 0xc5, 0x5a, 0xbd, 0x6a, 0x81, 0x05,
   0xe5, 0x29, 0x1b, 0x42, 0x7b, 0x56, 0x6d, 0x73, 0x1e, 0x6b, 0x70, 0x47,
   0x18, 0x9c, 0xff, 0x20, 0xd8, 0xb1, 0x20, 0xe0, 0xb3, 0xe7, 0x24, 0x72,
   0xd1, 0xb0, 0x08, 0x68, 0x12, 0x20, 0x0f, 0xd3, 0x69, 0x8e, 0x23, 0xf0,
   0x6e, 0x4f, 0x4e, 0x08, 0xbb, 0xb5, 0x4c, 0xc2]

private def vec0HEk768 : List Byte :=
  [0x81, 0xd8, 0x4e, 0x59, 0x9f, 0xbc, 0xd8, 0x0f, 0x2d, 0xbd, 0xf4, 0x2d,
   0xa0, 0x00, 0xc6, 0x9f, 0xcf, 0x83, 0x04, 0x07, 0x6e, 0x35, 0x2c, 0x4f,
   0xc2, 0x61, 0x0c, 0x09, 0x7a, 0x96, 0x74, 0xfb]

private def vec0GOut768 : List Byte :=
  [0x2f, 0x90, 0x0c, 0x05, 0x2a, 0x0b, 0xeb, 0xb4, 0xbd, 0xb8, 0x94, 0xed,
   0xaf, 0x08, 0xe9, 0x91, 0x58, 0xf2, 0x38, 0x6e, 0x28, 0xff, 0xf2, 0xe6,
   0x76, 0x0d, 0x71, 0xd0, 0xd0, 0x5d, 0x44, 0x71, 0x9a, 0xc6, 0xf0, 0x6c,
   0x01, 0x51, 0x3e, 0x6a, 0x2d, 0x69, 0xeb, 0x31, 0xab, 0xba, 0xf1, 0x72,
   0x23, 0x5f, 0x56, 0xbd, 0x8a, 0xed, 0x7c, 0x1a, 0x52, 0xab, 0x70, 0x88,
   0x05, 0x90, 0xb2, 0x9a]

private def vec0SsPQ768 : List Byte :=
  [0x2f, 0x90, 0x0c, 0x05, 0x2a, 0x0b, 0xeb, 0xb4, 0xbd, 0xb8, 0x94, 0xed,
   0xaf, 0x08, 0xe9, 0x91, 0x58, 0xf2, 0x38, 0x6e, 0x28, 0xff, 0xf2, 0xe6,
   0x76, 0x0d, 0x71, 0xd0, 0xd0, 0x5d, 0x44, 0x71]

private def vec0EkPQ1024 : List Byte :=
  [0xa1, 0x0b, 0xc8, 0xb5, 0x54, 0xcd, 0x51, 0x98, 0x0c, 0xdb, 0xbc, 0xcc,
   0x30, 0x41, 0x42, 0x0f, 0xd3, 0x20, 0xfe, 0x8b, 0x74, 0xc7, 0xa8, 0x42,
   0x78, 0xc6, 0x3c, 0x17, 0x07, 0x0d, 0xc2, 0x31, 0xb6, 0x1a, 0xb2, 0x69,
   0xb9, 0xd6, 0x77, 0xd9, 0x20, 0x26, 0x11, 0x86, 0x65, 0x4b, 0x45, 0x71,
   0xf5, 0x17, 0x97, 0xd5, 0xc3, 0x42, 0xb8, 0x07, 0x0b, 0xc6, 0xc9, 0x2b,
   0xca, 0x16, 0xad, 0xec, 0xc6, 0x31, 0xe4, 0xe9, 0x4c, 0x75, 0x08, 0xb1,
   0x11, 0x73, 0x0c, 0x74, 0x9c, 0x73, 0xe2, 0xd6, 0xa6, 0xf9, 0x71, 0x55,
   0xcb, 0x26, 0x9c, 0xcc, 0x06, 0xa7, 0x1a, 0x21, 0xbe, 0xf3, 0xd2, 0x69,
   0x46, 0x3c, 0x93, 0x50, 0x48, 0xa7, 0xf4, 0x63, 0x6c, 0x7b, 0x32, 0x00,
   0x73, 0x70, 0x90, 0x23, 0xf7, 0xb0, 0x4d, 0x05, 0x30, 0x57, 0x1a, 0x9a,
   0x6f, 0x71, 0x82, 0x80, 0x87, 0x0b, 0xb6, 0x38, 0x75, 0xd3, 0xf5, 0x99,
   0xbc, 0x22, 0x9b, 0x95, 0x86, 0x9c, 0xd5, 0xbb, 0x5d, 0x26, 0x64, 0x08,
   0x56, 0xd4, 0x0b, 0x82, 0x81, 0x98, 0xfd, 0xf2, 0xc0, 0x99, 0x99, 0x8f,
   0xfd, 0xf7, 0x72, 0xe4, 0x62, 0x33, 0x6c, 0x52, 0x1c, 0xd3, 0x26, 0xb5,
   0xe4, 0x99, 0x7b, 0xd9, 0x5c, 0x13, 0x5c, 0x57, 0xbd, 0x02, 0xc7, 0xaf,
   0xa8, 0x0a, 0x29, 0x23, 0xd5, 0x10, 0x95, 0x17, 0x78, 0xee, 0x51, 0x25,
   0xb2, 0xaa, 0x18, 0xf9, 0x04, 0x45, 0x45, 0x3b, 0x85, 0x78, 0x92, 0x24,
   0x72, 0x5b, 0x25, 0x92, 0x79, 0x69, 0x8a, 0xc9, 0x42, 0x6c, 0x88, 0x2b,
   0xaa, 0xbc, 0x38, 0xd4, 0xfb, 0x3a, 0x3f, 0x68, 0x31, 0x18, 0x09, 0x18,
   0xb9, 0x82, 0x5e, 0x0e, 0x41, 0x81, 0x54, 0xd7, 0x8a, 0xeb, 0xab, 0x5e,
   0x7e, 0x70, 0x66, 0xe6, 0x9b, 0x25, 0x67, 0x47, 0x6b, 0xf1, 0x17, 0x7f,
   0xe0, 0x79, 0xa3, 0x82, 0x98, 0xbe, 0x6f, 0x01, 0xb0, 0x98, 0xc3, 0x38,
   0x51, 0xab, 0x25, 0x31, 0x2b, 0x52, 0xe3, 0x2a, 0x57, 0x50, 0xc2, 0xb7,
   0x3d, 0x29, 0x3c, 0x0b, 0x81, 0x04, 0x73, 0xb3, 0x10, 0xaa, 0xf0, 0x62,
   0xf1, 0x99, 0x14, 0xc7, 0x37, 0x7b, 0x2e, 0x90, 0x38, 0x8f, 0x57, 0x5b,
   0xf5, 0xe6, 0x85, 0x34, 0x53, 0xb9, 0x5a, 0x74, 0xaa, 0x18, 0xd6, 0x2d,
   0x4a, 0xe3, 0x7e, 0x69, 0x96, 0xa4, 0x8a, 0xb5, 0x21, 0x74, 0x88, 0xa9,
   0x2d, 0x7b, 0x01, 0xe3, 0x15, 0xc5, 0x0b, 0x68, 0x20, 0x41, 0x43, 0x79,
   0x2a, 0xfc, 0x4f, 0x83, 0x67, 0xc0, 0xce, 0x06, 0x5a, 0xb3, 0x20, 0x14,
   0xbd, 0xb5, 0x51, 0x5f, 0xe0, 0x59, 0x46, 0x08, 0xaa, 0xd1, 0x21, 0x89,
   0x94, 0x72, 0x4a, 0xfa, 0xaa, 0xa2, 0xdf, 0x03, 0x55, 0xf4, 0x66, 0x66,
   0xb6, 0xe0, 0x2a, 0x38, 0x7b, 0x6d, 0x3d, 0xa4, 0x71, 0x3e, 0xdb, 0x61,
   0x0b, 0xb0, 0x48, 0xc3, 0xa2, 0x07, 0x8b, 0x80, 0x0e, 0x9e, 0xa4, 0x83,
   0xf2, 0x00, 0x9c, 0x96, 0xd2, 0x4c, 0x71, 0xb2, 0xcb, 0xc8, 0xe1, 0x20,
   0x0c, 0x02, 0x77, 0x38, 0x3c, 0x5c, 0x27, 0x89, 0x5e, 0x29, 0x8c, 0x36,
   0x07, 0x70, 0x1c, 0xe5, 0x87, 0x02, 0xa9, 0x19, 0x03, 0x27, 0x4a, 0x04,
   0x14, 0x08, 0x23, 0x4c, 0xb0, 0x02, 0x1e, 0xf2, 0xb1, 0xc5, 0x13, 0x14,
   0x19, 0xb4, 0x44, 0xdc, 0x84, 0xb8, 0x9d, 0x14, 0x7d, 0x1f, 0xe4, 0x3c,
   0x43, 0xf6, 0x76, 0xd9, 0x06, 0x73, 0x5d, 0x9c, 0xa2, 0xa5, 0x9c, 0x22,
   0x32, 0xd9, 0x7f, 0xd4, 0xaa, 0x1a, 0xe2, 0xbb, 0x3d, 0x1b, 0x17, 0x0c,
   0xa5, 0x53, 0xcb, 0x25, 0x74, 0x95, 0x4f, 0xdc, 0x66, 0x89, 0xfa, 0xc6,
   0x23, 0xcb, 0xaa, 0x31, 0x98, 0x2d, 0x82, 0x42, 0x4d, 0x5a, 0x56, 0x4f,
   0xef, 0x7a, 0x8b, 0xa5, 0x1b, 0x44, 0xdf, 0x15, 0x05, 0x3b, 0x2b, 0x45,
   0xbe, 0xc4, 0xaa, 0x1e, 0xd4, 0x99, 0x29, 0x12, 0x3d, 0xaf, 0x75, 0x41,
   0x75, 0xc5, 0x93, 0x82, 0x58, 0xc6, 0x08, 0xb2, 0x4d, 0x06, 0x20, 0x42,
   0xab, 0x4b, 0xbe, 0xe5, 0xe5, 0x53, 0xa5, 0xea, 0x62, 0x75, 0x21, 0x73,
   0x8a, 0xe5, 0xab, 0x2e, 0x06, 0xbd, 0x98, 0xb0, 0x20, 0x78, 0x7b, 0x2f,
   0x5f, 0xa5, 0x1e, 0xb4, 0xc4, 0x6c, 0x2b, 0xf9, 0x0e, 0x55, 0xa4, 0x95,
   0x60, 0x34, 0x06, 0x67, 0xf8, 0x8a, 0xc4, 0x14, 0x32, 0xb7, 0xf5, 0x51,
   0xdf, 0xd9, 0x8c, 0x03, 0x7c, 0x79, 0xf7, 0x9b, 0x41, 0xb9, 0x85, 0xa8,
   0xb1, 0xf5, 0x13, 0x45, 0x55, 0x0c, 0xd8, 0x16, 0x71, 0x43, 0x62, 0x04,
   0x07, 0x78, 0xc4, 0x3e, 0x37, 0x8a, 0x28, 0x83, 0x94, 0xbd, 0x02, 0x8c,
   0x8c, 0x31, 0xb5, 0xa9, 0x04, 0xbc, 0x4a, 0x56, 0x48, 0xa5, 0x96, 0x03,
   0x5c, 0xb3, 0x8f, 0x0e, 0x27, 0x6e, 0x12, 0xc9, 0xa9, 0x6f, 0x84, 0x25,
   0x05, 0x6b, 0x05, 0xa1, 0x36, 0x64, 0x2d, 0xd2, 0xcb, 0x75, 0x46, 0x30,
   0x36, 0x48, 0x5b, 0xa1, 0xa5, 0x05, 0x39, 0xe4, 0x20, 0xe1, 0xe3, 0x1d,
   0xfa, 0xc5, 0x29, 0xca, 0xd6, 0xc6, 0x8e, 0xc0, 0x67, 0x46, 0x74, 0x94,
   0x73, 0xe0, 0x50, 0xa4, 0xac, 0x92, 0xb7, 0x19, 0x9b, 0xec, 0xeb, 0x23,
   0x9b, 0x6c, 0x12, 0xc8, 0xe7, 0x16, 0xb6, 0x66, 0x07, 0xae, 0xca, 0x64,
   0xa5, 0x85, 0x0b, 0x01, 0xf9, 0x9d, 0x0b, 0x17, 0x6a, 0x77, 0x59, 0x78,
   0x1e, 0xd7, 0x7c, 0xb1, 0xba, 0x40, 0xd1, 0x7a, 0xc5, 0xc6, 0xcb, 0x06,
   0xc9, 0x42, 0xc0, 0x02, 0xc2, 0xcf, 0x6e, 0xfc, 0xb1, 0x21, 0xf1, 0x0a,
   0xd2, 0xa4, 0x5f, 0xf7, 0x81, 0x42, 0x6e, 0x71, 0x04, 0xcb, 0xdc, 0xa7,
   0x3b, 0x81, 0x86, 0x5a, 0xb2, 0x2b, 0x00, 0xba, 0x83, 0x43, 0x55, 0xae,
   0x48, 0x5a, 0x26, 0x2f, 0x35, 0x42, 0x48, 0x93, 0x2c, 0x2b, 0xe1, 0x78,
   0x36, 0x9a, 0x3d, 0xd7, 0xe2, 0x42, 0x8f, 0xdc, 0x37, 0x93, 0x46, 0xab,
   0x2b, 0x75, 0x4c, 0x43, 0xdb, 0x65, 0x74, 0x60, 0xcb, 0x09, 0xc5, 0xc4,
   0x8b, 0x58, 0x10, 0xcb, 0x7a, 0x5c, 0x61, 0x56, 0xcf, 0x87, 0x44, 0x0c,
   0x9e, 0x36, 0xa4, 0x86, 0x9a, 0x8a, 0xc4, 0x58, 0xb3, 0x82, 0xfc, 0x17,
   0x89, 0x15, 0xa9, 0xce, 0x1b, 0xcd, 0xda, 0x7c, 0x48, 0x80, 0x7c, 0x20,
   0x7e, 0x65, 0x6f, 0xfb, 0x80, 0xbf, 0x33, 0xe3, 0x2b, 0xc8, 0xc7, 0xb2,
   0x0e, 0xf6, 0x05, 0x72, 0x61, 0x2c, 0xea, 0xc9, 0x9a, 0xd1, 0xc5, 0x6c,
   0xe5, 0xa7, 0x64, 0xb2, 0x9b, 0x74, 0xc1, 0x7a, 0x5b, 0x51, 0x0b, 0x1a,
   0xfc, 0xb1, 0x8a, 0x1a, 0xfc, 0x35, 0xc1, 0x2a, 0xc2, 0x13, 0x72, 0x53,
   0x25, 0xf9, 0xb7, 0xa2, 0xeb, 0x33, 0x8f, 0xe4, 0xc0, 0x08, 0x0c, 0x31,
   0xa5, 0x8a, 0x99, 0x5d, 0xb7, 0x02, 0x7d, 0x90, 0x0e, 0x78, 0x54, 0x48,
   0x87, 0xf9, 0x0a, 0xda, 0x46, 0x7d, 0x0e, 0x38, 0x3c, 0x11, 0x9c, 0x53,
   0x99, 0x31, 0x0b, 0xc6, 0x73, 0x58, 0x74, 0xe8, 0x80, 0x4f, 0xf6, 0xc2,
   0xba, 0xe5, 0x7f, 0x2c, 0x33, 0x57, 0xcb, 0x62, 0x70, 0x33, 0xc1, 0x2a,
   0x59, 0x24, 0xb2, 0x0c, 0xe5, 0xab, 0xf1, 0x13, 0x17, 0x2b, 0xd2, 0xb7,
   0x70, 0x86, 0xca, 0xc5, 0x43, 0x81, 0x17, 0x93, 0xbb, 0xa7, 0x17, 0x34,
   0xc9, 0xf0, 0x05, 0xac, 0x26, 0x56, 0x46, 0x0b, 0xc3, 0x0a, 0x44, 0x2b,
   0x38, 0x87, 0x25, 0x75, 0x8a, 0x62, 0x3e, 0x37, 0xba, 0x6e, 0x29, 0x3a,
   0xbf, 0xb8, 0x4f, 0x34, 0x42, 0x29, 0xf3, 0x73, 0xc2, 0x14, 0xca, 0x77,
   0x6a, 0x7c, 0x05, 0xad, 0xc4, 0x65, 0xfe, 0xd9, 0x3b, 0x9c, 0xf7, 0x7f,
   0x00, 0x22, 0xab, 0x71, 0xf1, 0xad, 0xde, 0x36, 0x9d, 0xd8, 0xf4, 0x20,
   0xa5, 0x8c, 0x05, 0x7c, 0x14, 0xcc, 0x18, 0xdc, 0x47, 0xda, 0x7c, 0x12,
   0xb0, 0x86, 0x47, 0x3e, 0xab, 0x41, 0x96, 0x52, 0x96, 0x70, 0x01, 0xc4,
   0xe4, 0x2a, 0x38, 0x1c, 0x8b, 0xa5, 0x39, 0xa8, 0x75, 0xd2, 0x1a, 0x99,
   0x45, 0x13, 0x3b, 0xab, 0x9b, 0xc1, 0xe5, 0x3a, 0x60, 0x0d, 0xe7, 0x7c,
   0xbf, 0xb2, 0xae, 0xab, 0x6b, 0x19, 0xce, 0xd4, 0xc6, 0xea, 0xa8, 0x99,
   0x8e, 0xe6, 0xa1, 0x57, 0x72, 0x55, 0xf7, 0x13, 0x2d, 0x80, 0xa3, 0x2d,
   0x6c, 0x0c, 0x6e, 0xc4, 0x4c, 0x9c, 0x4b, 0x28, 0x69, 0x9a, 0x64, 0x5b,
   0xb0, 0xbc, 0x95, 0x8e, 0x00, 0x27, 0x50, 0x77, 0x92, 0x53, 0x09, 0x51,
   0x9b, 0x08, 0x24, 0xc7, 0x00, 0x0d, 0xfa, 0x61, 0x91, 0x2e, 0xc0, 0x49,
   0x06, 0x3a, 0x06, 0x7d, 0x00, 0xb0, 0x59, 0x05, 0x3e, 0x50, 0x8a, 0x5b,
   0xfe, 0xe6, 0x34, 0x73, 0x86, 0x9c, 0x8a, 0x85, 0x10, 0xaf, 0x89, 0x8c,
   0xd7, 0x57, 0x28, 0x54, 0xf5, 0xc3, 0x8a, 0xf9, 0x6f, 0x5f, 0x97, 0xa7,
   0x37, 0x26, 0x32, 0xea, 0x7b, 0xb4, 0xb6, 0xfb, 0x83, 0x1c, 0x61, 0x2a,
   0xf7, 0x11, 0x91, 0xff, 0x98, 0x06, 0xb3, 0x79, 0xbc, 0xd4, 0x3c, 0x60,
   0x59, 0xb7, 0xb1, 0xf9, 0x53, 0x74, 0x14, 0x44, 0xaf, 0x71, 0x3c, 0x15,
   0x5d, 0x96, 0x27, 0x22, 0xb9, 0x47, 0xaa, 0x23, 0xa3, 0x2a, 0x89, 0xb3,
   0x56, 0xa6, 0xa7, 0x50, 0x8a, 0xad, 0x63, 0x96, 0x8c, 0x1d, 0xea, 0x78,
   0xff, 0x18, 0xaa, 0xc2, 0x7a, 0x89, 0xaa, 0x7b, 0x42, 0xb0, 0xd7, 0x48,
   0x1d, 0xd3, 0xcc, 0x64, 0x94, 0x21, 0xe5, 0x13, 0x97, 0x78, 0x22, 0x18,
   0xac, 0x54, 0x41, 0x76, 0x0b, 0xa5, 0x1a, 0x03, 0x28, 0xd6, 0x6b, 0x43,
   0x6f, 0xec, 0x32, 0xd7, 0xaa, 0x4d, 0x68, 0xe0, 0xca, 0xd1, 0xbc, 0x14,
   0xf7, 0x24, 0x1c, 0x90, 0x34, 0x80, 0xf8, 0x09, 0x98, 0x3f, 0xc2, 0xc3,
   0x0d, 0x93, 0x13, 0x8c, 0xf6, 0x3b, 0x59, 0xbc, 0x73, 0x7a, 0xc0, 0x81,
   0x92, 0x89, 0x3d, 0x03, 0x91, 0x87, 0xa8, 0x11, 0xbe, 0xf3, 0xd3, 0x20,
   0x9e, 0xb7, 0xb8, 0xd1, 0xe0, 0x5b, 0x5b, 0x25, 0x1c, 0xef, 0x76, 0x0a,
   0x21, 0x0b, 0x27, 0x32, 0x86, 0x7a, 0xb3, 0x20, 0x49, 0xba, 0x3c, 0x35,
   0x4e, 0x38, 0x58, 0xae, 0xe7, 0xb7, 0x1d, 0xf7, 0x92, 0x92, 0x47, 0x30,
   0xd8, 0xe8, 0x42, 0xe4, 0x84, 0x12, 0x2b, 0x50, 0x67, 0x7b, 0x0a, 0x30,
   0x6e, 0x61, 0xcf, 0x21, 0xb6, 0x20, 0x91, 0xda, 0x18, 0xb9, 0x37, 0x19,
   0x29, 0x36, 0xa0, 0x9e, 0x5a, 0x41, 0x8c, 0xf7, 0x8b, 0x66, 0x61, 0x57,
   0xdd, 0x47, 0x7a, 0xf1, 0xc3, 0x6a, 0x12, 0x32, 0x01, 0x29, 0x52, 0x28,
   0x40, 0xe3, 0x70, 0x94, 0x11, 0x57, 0x80, 0x87, 0x82, 0xa5, 0x33, 0x5b,
   0x0a, 0xc1, 0x0d, 0x70, 0xe1, 0xbe, 0xaf, 0xd4, 0x01, 0x07, 0x4b, 0x84,
   0xb9, 0x82, 0x6c, 0xc5, 0x8a, 0xad, 0x21, 0x7b, 0xae, 0x0f, 0x41, 0x9b,
   0x2d, 0xa8, 0x96, 0x13, 0x32, 0x72, 0xd8, 0xf2, 0x2c, 0x6f, 0x42, 0x0f,
   0xcc, 0x73, 0x8f, 0xcc, 0xc1, 0x08, 0x2f, 0xc9, 0x3c, 0x7d, 0xf0, 0x99,
   0x4c, 0x6b, 0xcf, 0x2c, 0xc8, 0xa2, 0x90, 0x37, 0xb6, 0xbb, 0x2b, 0x4b,
   0xce, 0xf4, 0xb0, 0xee, 0x8c, 0xaf, 0x85, 0x06, 0xbc, 0x5e, 0xcb, 0xa0,
   0x82, 0xa5, 0x68, 0x06, 0xc1, 0xce, 0xde, 0x0b, 0x94, 0x43, 0x38, 0xa6,
   0x9a, 0x66, 0x82, 0x54, 0xc1, 0x15, 0x0a, 0xe0, 0x50, 0x30, 0xe2, 0x56,
   0xb2, 0xb6, 0x76, 0x61, 0xba, 0x02, 0x7d, 0x97, 0x57, 0x6d, 0xa6, 0x13,
   0xac, 0x8c, 0x7c, 0x29, 0x05, 0x1f, 0x12, 0x40, 0xb9, 0x6b, 0x0c, 0x12,
   0x7e, 0x26, 0x4d, 0x5e, 0x1d, 0xbb, 0xfe, 0x95, 0x61, 0xa5, 0x67, 0xd5,
   0xc9, 0x10, 0x36, 0x73, 0xb4, 0x46, 0xb3, 0xcc, 0xea, 0x6c, 0x5f, 0x7f,
   0x34, 0xf0, 0x93, 0x48, 0xa5, 0xd4, 0xa5, 0x8b]

private def vec0HEk1024 : List Byte :=
  [0x30, 0xbe, 0x85, 0x47, 0xc9, 0x06, 0x0b, 0x65, 0x28, 0x25, 0xa2, 0xf2,
   0x82, 0x8d, 0x98, 0x63, 0x86, 0xd8, 0x32, 0xdd, 0x34, 0xf6, 0x5c, 0x7a,
   0x29, 0xbb, 0xce, 0xfb, 0xb8, 0x12, 0x92, 0x30]

private def vec0GOut1024 : List Byte :=
  [0x65, 0xfa, 0xa9, 0xd4, 0xb5, 0xb9, 0x15, 0xcc, 0x08, 0xbc, 0x4d, 0xbc,
   0xd2, 0x50, 0xbf, 0xf9, 0x89, 0x0c, 0x4a, 0xf7, 0x9e, 0x21, 0x51, 0xe1,
   0x58, 0x45, 0x4c, 0xd9, 0xfb, 0x16, 0xf9, 0x7c, 0x56, 0x73, 0x0b, 0x3d,
   0xe3, 0x8b, 0x6e, 0x2c, 0x4e, 0xa2, 0xe5, 0x41, 0xef, 0x40, 0x79, 0xfa,
   0x24, 0x46, 0x99, 0xd5, 0xb7, 0xff, 0xa0, 0xc4, 0x4b, 0xf5, 0xf6, 0xa0,
   0x8e, 0x05, 0x60, 0x44]

private def vec0SsPQ1024 : List Byte :=
  [0x65, 0xfa, 0xa9, 0xd4, 0xb5, 0xb9, 0x15, 0xcc, 0x08, 0xbc, 0x4d, 0xbc,
   0xd2, 0x50, 0xbf, 0xf9, 0x89, 0x0c, 0x4a, 0xf7, 0x9e, 0x21, 0x51, 0xe1,
   0x58, 0x45, 0x4c, 0xd9, 0xfb, 0x16, 0xf9, 0x7c]

/-- Official FIPS 203 `H(ek_pq)` and `G(m || H(ek_pq))` (`ss_pq`) for `ML-KEM-768` and
`ML-KEM-1024` vector `[0]` encapsulation keys (`1184B` and `1568B`), verified directly on
canonical `Keccak.sha3256` and `Keccak.sha3512` in Lean's kernel. -/
theorem cfrg_vec0_mlkem_hash_and_shared_secrets :
    Keccak.sha3256 vec0EkPQ768 = vec0HEk768 ∧
    Keccak.sha3512 (vec0Msg ++ vec0HEk768) = vec0GOut768 ∧
    (Keccak.sha3512 (vec0Msg ++ vec0HEk768)).take 32 = vec0SsPQ768 ∧
    Keccak.sha3256 vec0EkPQ1024 = vec0HEk1024 ∧
    Keccak.sha3512 (vec0Msg ++ vec0HEk1024) = vec0GOut1024 ∧
    (Keccak.sha3512 (vec0Msg ++ vec0HEk1024)).take 32 = vec0SsPQ1024 := by
  have h768H : Keccak.sha3256 vec0EkPQ768 = vec0HEk768 := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  have h768G : Keccak.sha3512 (vec0Msg ++ vec0HEk768) = vec0GOut768 := by
    rw [sha3512_eq_evalByteSpongeFast]
    decide +kernel
  have h1024H : Keccak.sha3256 vec0EkPQ1024 = vec0HEk1024 := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  have h1024G : Keccak.sha3512 (vec0Msg ++ vec0HEk1024) = vec0GOut1024 := by
    rw [sha3512_eq_evalByteSpongeFast]
    decide +kernel
  refine ⟨h768H, h768G, ?_, h1024H, h1024G, ?_⟩
  · rw [h768G]
    decide
  · rw [h1024G]
    decide

/-! ### 1. Official `MLKEM768-P256` Vector `[0]` (§4.1) -/

private def p256SeedT : List Byte :=
  [0xe0, 0x0b, 0x3f, 0x9d, 0x33, 0x8d, 0xe9, 0x04, 0x88, 0x97, 0x37, 0x87,
   0xb0, 0x91, 0x6a, 0x4a, 0x9a, 0xe8, 0xbe, 0xbf, 0x4e, 0x2b, 0xc0, 0x7a,
   0x7b, 0xc1, 0x8f, 0x1a, 0x62, 0x21, 0x51, 0x82, 0x38, 0xc5, 0xc4, 0xb1,
   0x76, 0x0c, 0x4e, 0xa8, 0xa9, 0xe4, 0x7b, 0xeb, 0x17, 0x4f, 0x12, 0xd2,
   0x51, 0xb5, 0x6a, 0xde, 0x2b, 0xd0, 0x92, 0x4e, 0x1d, 0xae, 0xa5, 0xf0,
   0xa7, 0x9d, 0x1d, 0x8d, 0x1d, 0xc0, 0x52, 0x06, 0x69, 0x9b, 0xda, 0x69,
   0x09, 0xe8, 0x59, 0x01, 0x6a, 0x40, 0x0e, 0x15, 0xc7, 0x64, 0xc8, 0x54,
   0x8f, 0xaa, 0xd5, 0x8b, 0xe1, 0xfc, 0xca, 0x6c, 0x65, 0x38, 0x6a, 0x1f,
   0x79, 0xec, 0x65, 0x88, 0xce, 0x09, 0x80, 0xa2, 0x52, 0xa8, 0xcb, 0x9f,
   0x47, 0x97, 0xa9, 0xce, 0x4a, 0x53, 0xaf, 0x5d, 0x4e, 0xa2, 0x5e, 0xda,
   0xcf, 0x51, 0x49, 0xa1, 0x72, 0xed, 0xcb, 0x96]

private def p256RandT : List Byte := List.replicate 128 0x64

private def p256DkTNat : ℕ :=
  0xe00b3f9d338de90488973787b0916a4a9ae8bebf4e2bc07a7bc18f1a62215182

private def p256SkENat : ℕ :=
  0x6464646464646464646464646464646464646464646464646464646464646464

private def p256EkX : ℕ :=
  0x9c039c845be659999c8fa48d7f62327c146cf1bc0b0bb1b91b30174b7bc220d4

private def p256EkY : ℕ :=
  0x22023bff6b0dee263532c503f3982e4d3e27071b855578a9a9aa63b8a8c339bf

private def p256CtX : ℕ :=
  0x428a824ea7cf56ad2a64ed368b71315d80cee846007cff1d2eea2c3f0f921537

private def p256CtY : ℕ :=
  0x304ae598f98dd10d1f102811a4e2d161c3fd8bbb193d4b25bee950ac839c0f9d

private def p256SsX : ℕ :=
  0x5c890a534ff5f77592a12dae7fa47ddc1120af5fe1353f2528cc0051082d49a5

private def p256SsY : ℕ :=
  0xe9924503570428be26e9845d0b6a277cc0a994060501eeb633e2ff39e01d5d8c

private def p256EkT : List Byte :=
  [0x04, 0x9c, 0x03, 0x9c, 0x84, 0x5b, 0xe6, 0x59, 0x99, 0x9c, 0x8f, 0xa4,
   0x8d, 0x7f, 0x62, 0x32, 0x7c, 0x14, 0x6c, 0xf1, 0xbc, 0x0b, 0x0b, 0xb1,
   0xb9, 0x1b, 0x30, 0x17, 0x4b, 0x7b, 0xc2, 0x20, 0xd4, 0x22, 0x02, 0x3b,
   0xff, 0x6b, 0x0d, 0xee, 0x26, 0x35, 0x32, 0xc5, 0x03, 0xf3, 0x98, 0x2e,
   0x4d, 0x3e, 0x27, 0x07, 0x1b, 0x85, 0x55, 0x78, 0xa9, 0xa9, 0xaa, 0x63,
   0xb8, 0xa8, 0xc3, 0x39, 0xbf]

private def p256CtT : List Byte :=
  [0x04, 0x42, 0x8a, 0x82, 0x4e, 0xa7, 0xcf, 0x56, 0xad, 0x2a, 0x64, 0xed,
   0x36, 0x8b, 0x71, 0x31, 0x5d, 0x80, 0xce, 0xe8, 0x46, 0x00, 0x7c, 0xff,
   0x1d, 0x2e, 0xea, 0x2c, 0x3f, 0x0f, 0x92, 0x15, 0x37, 0x30, 0x4a, 0xe5,
   0x98, 0xf9, 0x8d, 0xd1, 0x0d, 0x1f, 0x10, 0x28, 0x11, 0xa4, 0xe2, 0xd1,
   0x61, 0xc3, 0xfd, 0x8b, 0xbb, 0x19, 0x3d, 0x4b, 0x25, 0xbe, 0xe9, 0x50,
   0xac, 0x83, 0x9c, 0x0f, 0x9d]

private def p256SsT : List Byte :=
  [0x5c, 0x89, 0x0a, 0x53, 0x4f, 0xf5, 0xf7, 0x75, 0x92, 0xa1, 0x2d, 0xae,
   0x7f, 0xa4, 0x7d, 0xdc, 0x11, 0x20, 0xaf, 0x5f, 0xe1, 0x35, 0x3f, 0x25,
   0x28, 0xcc, 0x00, 0x51, 0x08, 0x2d, 0x49, 0xa5]

private def p256SsExpected : List Byte :=
  [0x9b, 0xd0, 0x18, 0xe8, 0x69, 0xbb, 0x01, 0xb6, 0x3f, 0xb8, 0xf5, 0xda,
   0x37, 0x4a, 0x73, 0xd3, 0x47, 0xea, 0x14, 0xcb, 0x2b, 0xc5, 0x70, 0xb1,
   0x3d, 0x09, 0x08, 0xe2, 0x28, 0x8e, 0xc4, 0x56]

private def p256SsTampered : List Byte :=
  [0x98, 0x8f, 0x1f, 0xbb, 0x20, 0x43, 0x8c, 0x75, 0x87, 0xfe, 0xc4, 0xe0,
   0x5e, 0x53, 0xa8, 0xd7, 0xb0, 0x98, 0x4b, 0xe6, 0xf0, 0x34, 0x45, 0xc7,
   0x93, 0x67, 0x70, 0xa0, 0x99, 0xcb, 0x47, 0x2c]

private theorem p256_vec0_ek_raw :
    P256.toRaw (p256DkTNat • P256.G) = some ⟨p256EkX, p256EkY⟩ :=
  p256_rawSmul_toRaw (by decide) P256.toRaw_G (by decide +kernel)

private theorem p256_vec0_ct_raw :
    P256.toRaw (p256SkENat • P256.G) = some ⟨p256CtX, p256CtY⟩ :=
  p256_rawSmul_toRaw (by decide) P256.toRaw_G (by decide +kernel)

private theorem p256_vec0_ss_raw :
    P256.toRaw (p256DkTNat • (p256SkENat • P256.G)) = some ⟨p256SsX, p256SsY⟩ :=
  p256_rawSmul_toRaw (by decide) p256_vec0_ct_raw (by decide +kernel)

/-- Official `draft-irtf-cfrg-concrete-hybrid-kems` Section 4.1 (`MLKEM768-P256`) vector `[0]`
(commit `e76e1939fb5b`): kernel-verifies `mlkem768P256ExpandSeed`, `p256NominalGroup.randomScalar`,
`p256NominalGroup.publicKey`, symmetric `p256NominalGroup.dhSharedSecret`, wire framing
(`1249 = 1184 + 65`), and `Keccak.sha3256 (encodeC2PRIBytes ...)` = official `shared_secret`. -/
theorem cfrg_mlkem768_p256_vec0 :
    let dkT : ZMod P256.p256N := (p256DkTNat : ZMod P256.p256N)
    let skE : ZMod P256.p256N := (p256SkENat : ZMod P256.p256N)
    mlkem768P256ExpandSeed vec0Seed = some (vec0DkPQ, p256SeedT) ∧
    p256NominalGroup.randomScalar p256SeedT = some dkT ∧
    p256NominalGroup.randomScalar p256RandT = some skE ∧
    p256NominalGroup.publicKey dkT = p256EkT ∧
    p256NominalGroup.publicKey skE = p256CtT ∧
    p256NominalGroup.dhSharedSecret p256CtT dkT = some p256SsT ∧
    p256NominalGroup.dhSharedSecret p256EkT skE = some p256SsT ∧
    decodeHybridPublicKeyBytes 1184 65 (encodeHybridPublicKeyBytes ⟨vec0EkPQ768, p256EkT⟩) =
      some ⟨vec0EkPQ768, p256EkT⟩ ∧
    Keccak.sha3256
        (encodeC2PRIBytes ⟨vec0SsPQ768, p256SsT, p256CtT, p256EkT, mlkem768P256Label⟩) =
      p256SsExpected := by
  dsimp only
  set dkT : ZMod P256.p256N := (p256DkTNat : ZMod P256.p256N)
  set skE : ZMod P256.p256N := (p256SkENat : ZMod P256.p256N)
  have hexp : mlkem768P256ExpandSeed vec0Seed = some (vec0DkPQ, p256SeedT) := by
    rw [mlkem768P256ExpandSeed, concreteCGExpandSeed_of_length (by decide),
      shake256_eq_evalByteSpongeFast]
    decide +kernel
  have hdkRand : p256NominalGroup.randomScalar p256SeedT = some dkT := by decide +kernel
  have hskeRand : p256NominalGroup.randomScalar p256RandT = some skE := by decide +kernel
  have hdkValid : p256NominalGroup.validScalar dkT :=
    p256NominalGroup_lawful.randomScalar_valid p256SeedT dkT hdkRand
  have hskeValid : p256NominalGroup.validScalar skE :=
    p256NominalGroup_lawful.randomScalar_valid p256RandT skE hskeRand
  have hek : p256NominalGroup.publicKey dkT = p256EkT := by
    change P256.encodeUncompressed (dkT • P256.subgroupGenerator).val = p256EkT
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
    dsimp only [P256.subgroupGenerator]
    rw [p256_encodeUncompressed_of_toRaw p256_vec0_ek_raw]
    decide +kernel
  have hct : p256NominalGroup.publicKey skE = p256CtT := by
    change P256.encodeUncompressed (skE • P256.subgroupGenerator).val = p256CtT
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
    dsimp only [P256.subgroupGenerator]
    rw [p256_encodeUncompressed_of_toRaw p256_vec0_ct_raw]
    decide +kernel
  have hdhDec : p256NominalGroup.dhSharedSecret p256CtT dkT = some p256SsT := by
    rw [← hct, p256NominalGroup_lawful.dhSharedSecret_publicKey hskeValid]
    change P256.encodeXCoord (dkT • (skE • P256.subgroupGenerator)).val = some p256SsT
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_nsmul]
    dsimp only [P256.subgroupGenerator]
    rw [p256_encodeXCoord_of_toRaw p256_vec0_ss_raw]
    exact congrArg some (by decide +kernel)
  have hdhEnc : p256NominalGroup.dhSharedSecret p256EkT skE = some p256SsT := by
    rw [← hek, p256NominalGroup_lawful.dhSharedSecret_publicKey_comm hdkValid hskeValid, hct]
    exact hdhDec
  have hkdf :
      Keccak.sha3256
          (encodeC2PRIBytes ⟨vec0SsPQ768, p256SsT, p256CtT, p256EkT, mlkem768P256Label⟩) =
        p256SsExpected := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  exact ⟨hexp, hdkRand, hskeRand, hek, hct, hdhDec, hdhEnc,
    decodeHybridPublicKeyBytes_encode (by decide +kernel) (by decide), hkdf⟩

/-! ### 2. Official `MLKEM768-X25519` (`CG` X-Wing) Vector `[0]` (§4.2) -/

private def x25519SeedT : List Byte :=
  [0xe0, 0x0b, 0x3f, 0x9d, 0x33, 0x8d, 0xe9, 0x04, 0x88, 0x97, 0x37, 0x87,
   0xb0, 0x91, 0x6a, 0x4a, 0x9a, 0xe8, 0xbe, 0xbf, 0x4e, 0x2b, 0xc0, 0x7a,
   0x7b, 0xc1, 0x8f, 0x1a, 0x62, 0x21, 0x51, 0x82]

private def x25519RandT : List Byte := List.replicate 32 0x64

private def x25519EkT : List Byte :=
  [0xf6, 0x36, 0x01, 0xb7, 0xf8, 0x5a, 0xcc, 0xfe, 0xea, 0x2d, 0x17, 0x96,
   0x4c, 0x66, 0xb5, 0x19, 0x4b, 0x0f, 0x08, 0xe1, 0x85, 0x19, 0xfa, 0xae,
   0xe1, 0x94, 0xe3, 0xc1, 0x02, 0x82, 0x30, 0x62]

private def x25519CtT : List Byte :=
  [0x6b, 0x3d, 0x57, 0x76, 0x2f, 0x8b, 0xad, 0xb6, 0x94, 0x33, 0xf9, 0xc6,
   0xd0, 0x60, 0xf8, 0x5f, 0x5e, 0x5c, 0x6b, 0x68, 0x03, 0xa8, 0x16, 0xd1,
   0x41, 0xc0, 0x75, 0xf6, 0x35, 0x41, 0xad, 0x10]

private def x25519SsT : List Byte :=
  [0x18, 0xaf, 0x7d, 0x11, 0x6f, 0xca, 0x49, 0x49, 0xf7, 0xe2, 0x05, 0xea,
   0x29, 0xe8, 0x6a, 0xa4, 0xe4, 0x69, 0xdb, 0xf5, 0xfd, 0x28, 0xc0, 0x9e,
   0x0a, 0x15, 0xb0, 0xdf, 0x4a, 0xe4, 0x02, 0x35]

private def x25519SsExpected : List Byte :=
  [0xe5, 0xba, 0x94, 0x03, 0x1e, 0xa6, 0xef, 0xd6, 0x9c, 0x09, 0xc2, 0x54,
   0xf6, 0xd9, 0x78, 0x31, 0x36, 0xba, 0x60, 0x37, 0xe2, 0xd4, 0xc4, 0x3b,
   0xcc, 0xcf, 0x19, 0xd6, 0xf3, 0xf4, 0x34, 0x3a]

private def x25519SsTampered : List Byte :=
  [0x8e, 0xcd, 0x31, 0x94, 0x21, 0xd3, 0x40, 0x12, 0xf5, 0x07, 0x4b, 0x2b,
   0x0a, 0x53, 0x18, 0xe2, 0x54, 0xb8, 0x31, 0xb9, 0xe3, 0xfe, 0xdf, 0x61,
   0x3b, 0x4c, 0x8c, 0x30, 0xb6, 0x81, 0x13, 0x99]

/-- Official `draft-irtf-cfrg-concrete-hybrid-kems` Section 4.2 (`MLKEM768-X25519`, concrete `CG`
X-Wing) vector `[0]` (commit `e76e1939fb5b`): kernel-verifies `mlkem768X25519ExpandSeed`,
`x25519NominalGroup.randomScalar`, `x25519NominalGroup.publicKey`, symmetric
`x25519NominalGroup.dhSharedSecret`, wire framing (`1216 = 1184 + 32`), and both `encodeC2PRIBytes`
and `encodeXWingBytes` `Keccak.sha3256` evaluations = official `shared_secret`. -/
theorem cfrg_mlkem768_x25519_vec0 :
    let dkT : FixedBytes 32 := FixedBytes.ofListExact x25519SeedT (by decide)
    let skE : FixedBytes 32 := FixedBytes.ofListExact x25519RandT (by decide)
    mlkem768X25519ExpandSeed vec0Seed = some (vec0DkPQ, x25519SeedT) ∧
    x25519NominalGroup.randomScalar x25519SeedT = some dkT ∧
    x25519NominalGroup.randomScalar x25519RandT = some skE ∧
    x25519NominalGroup.publicKey dkT = x25519EkT ∧
    x25519NominalGroup.publicKey skE = x25519CtT ∧
    x25519NominalGroup.dhSharedSecret x25519CtT dkT = some x25519SsT ∧
    x25519NominalGroup.dhSharedSecret x25519EkT skE = some x25519SsT ∧
    decodeHybridPublicKeyBytes 1184 32 (encodeHybridPublicKeyBytes ⟨vec0EkPQ768, x25519EkT⟩) =
      some ⟨vec0EkPQ768, x25519EkT⟩ ∧
    Keccak.sha3256 (encodeC2PRIBytes ⟨vec0SsPQ768, x25519SsT, x25519CtT, x25519EkT, xWingLabel⟩) =
      x25519SsExpected ∧
    Keccak.sha3256 (encodeXWingBytes ⟨vec0SsPQ768, x25519SsT, x25519CtT, x25519EkT⟩) =
      x25519SsExpected := by
  dsimp only
  set dkT : FixedBytes 32 := FixedBytes.ofListExact x25519SeedT (by decide)
  set skE : FixedBytes 32 := FixedBytes.ofListExact x25519RandT (by decide)
  have hexp : mlkem768X25519ExpandSeed vec0Seed = some (vec0DkPQ, x25519SeedT) := by
    rw [mlkem768X25519ExpandSeed, concreteCGExpandSeed_of_length (by decide),
      shake256_eq_evalByteSpongeFast]
    decide +kernel
  have hdkRand : x25519NominalGroup.randomScalar x25519SeedT = some dkT := by
    simp only [x25519NominalGroup, dkT, show x25519SeedT.length = 32 by decide, ↓reduceDIte]
  have hskeRand : x25519NominalGroup.randomScalar x25519RandT = some skE := by
    simp only [x25519NominalGroup, skE, show x25519RandT.length = 32 by decide, ↓reduceDIte]
  have hek : x25519NominalGroup.publicKey dkT = x25519EkT := by
    rw [x25519NominalGroup_publicKey, FixedBytes.toList_ofListExact]
    decide +kernel
  have hct : x25519NominalGroup.publicKey skE = x25519CtT := by
    rw [x25519NominalGroup_publicKey, FixedBytes.toList_ofListExact]
    decide +kernel
  have hdhDec : x25519NominalGroup.dhSharedSecret x25519CtT dkT = some x25519SsT := by
    simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, x25519NominalGroup, dkT,
      show x25519CtT.length = 32 by decide, ↓reduceDIte, Option.map_some, Option.bind_some,
      FixedBytes.toList_ofListExact]
    decide +kernel
  have hdhEnc : x25519NominalGroup.dhSharedSecret x25519EkT skE = some x25519SsT := by
    rw [← hek, x25519NominalGroup_lawful.dhSharedSecret_publicKey_comm trivial trivial, hct]
    exact hdhDec
  have hkdf :
      Keccak.sha3256
          (encodeC2PRIBytes ⟨vec0SsPQ768, x25519SsT, x25519CtT, x25519EkT, xWingLabel⟩) =
        x25519SsExpected := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  exact ⟨hexp, hdkRand, hskeRand, hek, hct, hdhDec, hdhEnc,
    decodeHybridPublicKeyBytes_encode (by decide +kernel) (by decide), hkdf, hkdf⟩

/-! ### 3. Official `MLKEM1024-P384` Vector `[0]` (§4.3) -/

private def p384SeedT : List Byte :=
  [0xe0, 0x0b, 0x3f, 0x9d, 0x33, 0x8d, 0xe9, 0x04, 0x88, 0x97, 0x37, 0x87,
   0xb0, 0x91, 0x6a, 0x4a, 0x9a, 0xe8, 0xbe, 0xbf, 0x4e, 0x2b, 0xc0, 0x7a,
   0x7b, 0xc1, 0x8f, 0x1a, 0x62, 0x21, 0x51, 0x82, 0x38, 0xc5, 0xc4, 0xb1,
   0x76, 0x0c, 0x4e, 0xa8, 0xa9, 0xe4, 0x7b, 0xeb, 0x17, 0x4f, 0x12, 0xd2]

private def p384RandT : List Byte := List.replicate 48 0x64

private def p384DkTNat : ℕ :=
  0xe00b3f9d338de90488973787b0916a4a9ae8bebf4e2bc07a7bc18f1a6221518238c5c4b1760c4ea8a9e47beb174f12d2

private def p384SkENat : ℕ :=
  0x646464646464646464646464646464646464646464646464646464646464646464646464646464646464646464646464

private def p384EkX : ℕ :=
  0x98871dc940ee97b50c0336f9a60c3299f99560ac70657a27befa702265ce590583e04a28326092d3dea2118dd1df5e81

private def p384EkY : ℕ :=
  0xd7d3014ec4b5ce67dcb45ef001769dd5d5ada76934d38d740924712bfae672169d8f8744c151346d285fbb653f83aa0f

private def p384CtX : ℕ :=
  0x2c3154d5e6292581b36499e6b069b9a490aa67f0675390539da8555e6a4e8a35a86fdfea83e1387bf4acc650ec1edae7

private def p384CtY : ℕ :=
  0xc99aa3a48306ee1d1a5e513c0c6901f64d0a3ee285de3c11d49f90cd4323dafda14832f0d8b760c0e5a48633c967cfaf

private def p384SsX : ℕ :=
  0xf2cc64e9e1bfeebf69178e917f145ad0408944d8144d3b5c4634f5f83dbb9854bf59769a021172c92e5ab629acafdf57

private def p384SsY : ℕ :=
  0x44471ede9e6ff937eb40c786be746cf609bc8a2e11b90db4b6b619a9ed7cdc45acf2f817287a2c30f4311b3d9136d586

private def p384EkT : List Byte :=
  [0x04, 0x98, 0x87, 0x1d, 0xc9, 0x40, 0xee, 0x97, 0xb5, 0x0c, 0x03, 0x36,
   0xf9, 0xa6, 0x0c, 0x32, 0x99, 0xf9, 0x95, 0x60, 0xac, 0x70, 0x65, 0x7a,
   0x27, 0xbe, 0xfa, 0x70, 0x22, 0x65, 0xce, 0x59, 0x05, 0x83, 0xe0, 0x4a,
   0x28, 0x32, 0x60, 0x92, 0xd3, 0xde, 0xa2, 0x11, 0x8d, 0xd1, 0xdf, 0x5e,
   0x81, 0xd7, 0xd3, 0x01, 0x4e, 0xc4, 0xb5, 0xce, 0x67, 0xdc, 0xb4, 0x5e,
   0xf0, 0x01, 0x76, 0x9d, 0xd5, 0xd5, 0xad, 0xa7, 0x69, 0x34, 0xd3, 0x8d,
   0x74, 0x09, 0x24, 0x71, 0x2b, 0xfa, 0xe6, 0x72, 0x16, 0x9d, 0x8f, 0x87,
   0x44, 0xc1, 0x51, 0x34, 0x6d, 0x28, 0x5f, 0xbb, 0x65, 0x3f, 0x83, 0xaa,
   0x0f]

private def p384CtT : List Byte :=
  [0x04, 0x2c, 0x31, 0x54, 0xd5, 0xe6, 0x29, 0x25, 0x81, 0xb3, 0x64, 0x99,
   0xe6, 0xb0, 0x69, 0xb9, 0xa4, 0x90, 0xaa, 0x67, 0xf0, 0x67, 0x53, 0x90,
   0x53, 0x9d, 0xa8, 0x55, 0x5e, 0x6a, 0x4e, 0x8a, 0x35, 0xa8, 0x6f, 0xdf,
   0xea, 0x83, 0xe1, 0x38, 0x7b, 0xf4, 0xac, 0xc6, 0x50, 0xec, 0x1e, 0xda,
   0xe7, 0xc9, 0x9a, 0xa3, 0xa4, 0x83, 0x06, 0xee, 0x1d, 0x1a, 0x5e, 0x51,
   0x3c, 0x0c, 0x69, 0x01, 0xf6, 0x4d, 0x0a, 0x3e, 0xe2, 0x85, 0xde, 0x3c,
   0x11, 0xd4, 0x9f, 0x90, 0xcd, 0x43, 0x23, 0xda, 0xfd, 0xa1, 0x48, 0x32,
   0xf0, 0xd8, 0xb7, 0x60, 0xc0, 0xe5, 0xa4, 0x86, 0x33, 0xc9, 0x67, 0xcf,
   0xaf]

private def p384SsT : List Byte :=
  [0xf2, 0xcc, 0x64, 0xe9, 0xe1, 0xbf, 0xee, 0xbf, 0x69, 0x17, 0x8e, 0x91,
   0x7f, 0x14, 0x5a, 0xd0, 0x40, 0x89, 0x44, 0xd8, 0x14, 0x4d, 0x3b, 0x5c,
   0x46, 0x34, 0xf5, 0xf8, 0x3d, 0xbb, 0x98, 0x54, 0xbf, 0x59, 0x76, 0x9a,
   0x02, 0x11, 0x72, 0xc9, 0x2e, 0x5a, 0xb6, 0x29, 0xac, 0xaf, 0xdf, 0x57]

private def p384SsExpected : List Byte :=
  [0x8c, 0x02, 0x8c, 0x6e, 0xa7, 0x2a, 0x1c, 0x59, 0x40, 0x8e, 0x2b, 0x15,
   0xdd, 0x8f, 0xed, 0x80, 0x08, 0x51, 0x7e, 0x86, 0x1c, 0xd2, 0x32, 0x9b,
   0x15, 0x9b, 0xda, 0x19, 0x19, 0xea, 0x65, 0x6c]

private def p384SsTampered : List Byte :=
  [0xc5, 0xa6, 0x8c, 0xff, 0xc6, 0xac, 0x60, 0xa5, 0xfa, 0xad, 0x89, 0xa8,
   0x29, 0xab, 0x5b, 0x5e, 0xf2, 0x42, 0xce, 0xdf, 0x1a, 0x3b, 0x20, 0x7a,
   0x40, 0x8c, 0x5a, 0x91, 0xc5, 0x4a, 0xdd, 0x74]

private theorem p384_vec0_ek_raw :
    P384.toRaw (p384DkTNat • P384.G) = some ⟨p384EkX, p384EkY⟩ :=
  p384_rawSmul_toRaw P384.toRaw_G (by decide +kernel)

private theorem p384_vec0_ct_raw :
    P384.toRaw (p384SkENat • P384.G) = some ⟨p384CtX, p384CtY⟩ :=
  p384_rawSmul_toRaw P384.toRaw_G (by decide +kernel)

private theorem p384_vec0_ss_raw :
    P384.toRaw (p384DkTNat • (p384SkENat • P384.G)) = some ⟨p384SsX, p384SsY⟩ :=
  p384_rawSmul_toRaw p384_vec0_ct_raw (by decide +kernel)

/-- Official `draft-irtf-cfrg-concrete-hybrid-kems` Section 4.3 (`MLKEM1024-P384`) vector `[0]`
(commit `e76e1939fb5b`): kernel-verifies `mlkem1024P384ExpandSeed`, `p384NominalGroup.randomScalar`,
`p384NominalGroup.publicKey`, symmetric `p384NominalGroup.dhSharedSecret`, wire framing
(`1665 = 1568 + 97`), and `Keccak.sha3256 (encodeC2PRIBytes ...)` = official `shared_secret`. -/
theorem cfrg_mlkem1024_p384_vec0 :
    let dkT : ZMod P384.p384N := (p384DkTNat : ZMod P384.p384N)
    let skE : ZMod P384.p384N := (p384SkENat : ZMod P384.p384N)
    mlkem1024P384ExpandSeed vec0Seed = some (vec0DkPQ, p384SeedT) ∧
    p384NominalGroup.randomScalar p384SeedT = some dkT ∧
    p384NominalGroup.randomScalar p384RandT = some skE ∧
    p384NominalGroup.publicKey dkT = p384EkT ∧
    p384NominalGroup.publicKey skE = p384CtT ∧
    p384NominalGroup.dhSharedSecret p384CtT dkT = some p384SsT ∧
    p384NominalGroup.dhSharedSecret p384EkT skE = some p384SsT ∧
    decodeHybridPublicKeyBytes 1568 97 (encodeHybridPublicKeyBytes ⟨vec0EkPQ1024, p384EkT⟩) =
      some ⟨vec0EkPQ1024, p384EkT⟩ ∧
    Keccak.sha3256
        (encodeC2PRIBytes ⟨vec0SsPQ1024, p384SsT, p384CtT, p384EkT, mlkem1024P384Label⟩) =
      p384SsExpected := by
  dsimp only
  set dkT : ZMod P384.p384N := (p384DkTNat : ZMod P384.p384N)
  set skE : ZMod P384.p384N := (p384SkENat : ZMod P384.p384N)
  have hexp : mlkem1024P384ExpandSeed vec0Seed = some (vec0DkPQ, p384SeedT) := by
    rw [mlkem1024P384ExpandSeed, concreteCGExpandSeed_of_length (by decide),
      shake256_eq_evalByteSpongeFast]
    decide +kernel
  have hdkRand : p384NominalGroup.randomScalar p384SeedT = some dkT := by decide +kernel
  have hskeRand : p384NominalGroup.randomScalar p384RandT = some skE := by decide +kernel
  have hdkValid : p384NominalGroup.validScalar dkT :=
    p384NominalGroup_lawful.randomScalar_valid p384SeedT dkT hdkRand
  have hskeValid : p384NominalGroup.validScalar skE :=
    p384NominalGroup_lawful.randomScalar_valid p384RandT skE hskeRand
  have hek : p384NominalGroup.publicKey dkT = p384EkT := by
    change P384.encodeUncompressed (dkT • P384.subgroupGenerator).val = p384EkT
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
    dsimp only [P384.subgroupGenerator]
    rw [p384_encodeUncompressed_of_toRaw p384_vec0_ek_raw]
    decide +kernel
  have hct : p384NominalGroup.publicKey skE = p384CtT := by
    change P384.encodeUncompressed (skE • P384.subgroupGenerator).val = p384CtT
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
    dsimp only [P384.subgroupGenerator]
    rw [p384_encodeUncompressed_of_toRaw p384_vec0_ct_raw]
    decide +kernel
  have hdhDec : p384NominalGroup.dhSharedSecret p384CtT dkT = some p384SsT := by
    rw [← hct, p384NominalGroup_lawful.dhSharedSecret_publicKey hskeValid]
    change P384.encodeXCoord (dkT • (skE • P384.subgroupGenerator)).val = some p384SsT
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_nsmul]
    dsimp only [P384.subgroupGenerator]
    rw [p384_encodeXCoord_of_toRaw p384_vec0_ss_raw]
    exact congrArg some (by decide +kernel)
  have hdhEnc : p384NominalGroup.dhSharedSecret p384EkT skE = some p384SsT := by
    rw [← hek, p384NominalGroup_lawful.dhSharedSecret_publicKey_comm hdkValid hskeValid, hct]
    exact hdhDec
  have hkdf :
      Keccak.sha3256
          (encodeC2PRIBytes ⟨vec0SsPQ1024, p384SsT, p384CtT, p384EkT, mlkem1024P384Label⟩) =
        p384SsExpected := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  exact ⟨hexp, hdkRand, hskeRand, hek, hct, hdhDec, hdhEnc,
    decodeHybridPublicKeyBytes_encode (by decide +kernel) (by decide), hkdf⟩

/-! ### 4. Negative, 1-Bit Tamper, and Cross-Profile Domain-Separation Vectors -/

private def flipFirstByte : List Byte → List Byte
  | [] => []
  | b :: bs => ⟨b.val ^^^ 1, Nat.xor_lt_two_pow (n := 8) b.isLt (by decide)⟩ :: bs

/-- Negative validation, 1-bit `ct_t` tamper avalanche across all three profiles, and concrete
cross-profile domain separation on the official `C2PRICombiner` KDF inputs. -/
theorem cfrg_concrete_hybrid_negative_tamper_and_domain_sep :
    -- 1. Wrong-length seeds rejected by all three PRG seed expanders
    mlkem768P256ExpandSeed (List.replicate 31 0x00) = none ∧
    mlkem768X25519ExpandSeed (List.replicate 33 0x00) = none ∧
    mlkem1024P384ExpandSeed [] = none ∧
    -- 2. Invalid curve points & X25519 all-zero DH rejected
    p256NominalGroup.deserializeElement [0x00] = none ∧
    p384NominalGroup.deserializeElement [0x00] = none ∧
    x25519NominalGroup.dhSharedSecret Curve25519.allZero32
      (FixedBytes.ofListExact x25519SeedT (by decide)) = none ∧
    -- 3. 1-bit flip in ct_t changes SHA3-256 combiner digest on all 3 profiles
    Keccak.sha3256
        (encodeC2PRIBytes
          ⟨vec0SsPQ768, p256SsT, flipFirstByte p256CtT, p256EkT, mlkem768P256Label⟩) =
      p256SsTampered ∧
    p256SsTampered ≠ p256SsExpected ∧
    Keccak.sha3256
        (encodeC2PRIBytes
          ⟨vec0SsPQ768, x25519SsT, flipFirstByte x25519CtT, x25519EkT, xWingLabel⟩) =
      x25519SsTampered ∧
    x25519SsTampered ≠ x25519SsExpected ∧
    Keccak.sha3256
        (encodeC2PRIBytes
          ⟨vec0SsPQ1024, p384SsT, flipFirstByte p384CtT, p384EkT, mlkem1024P384Label⟩) =
      p384SsTampered ∧
    p384SsTampered ≠ p384SsExpected ∧
    -- 4. Official C2PRI combiner inputs across the 3 profiles have exact lengths 207 / 134 / 288
    --    and are pairwise distinct (backed by concreteHybridProfile_c2pri_ne_of_ne)
    (encodeC2PRIBytes ⟨vec0SsPQ768, p256SsT, p256CtT, p256EkT, mlkem768P256Label⟩).length = 207 ∧
    (encodeC2PRIBytes ⟨vec0SsPQ768, x25519SsT, x25519CtT, x25519EkT, xWingLabel⟩).length = 134 ∧
    (encodeC2PRIBytes ⟨vec0SsPQ1024, p384SsT, p384CtT, p384EkT, mlkem1024P384Label⟩).length =
      288 ∧
    p256SsExpected ≠ x25519SsExpected ∧
    p256SsExpected ≠ p384SsExpected ∧
    x25519SsExpected ≠ p384SsExpected := by
  have hallZero : x25519NominalGroup.dhSharedSecret Curve25519.allZero32
      (FixedBytes.ofListExact x25519SeedT (by decide)) = none := by
    have hzero : Curve25519.decodeUCoordinate Curve25519.allZero32 = 0 := by decide
    have hx0 : Curve25519.x25519 x25519SeedT Curve25519.allZero32 = Curve25519.allZero32 := by
      simp only [Curve25519.x25519, hzero, Curve25519.montgomeryLadder_zero_right]
      decide
    simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, x25519NominalGroup,
      show Curve25519.allZero32.length = 32 by decide, ↓reduceDIte, Option.map_some,
      Option.bind_some, FixedBytes.toList_ofListExact, hx0, beq_self_eq_true, ↓reduceIte]
  have ht256 :
      Keccak.sha3256
          (encodeC2PRIBytes
            ⟨vec0SsPQ768, p256SsT, flipFirstByte p256CtT, p256EkT, mlkem768P256Label⟩) =
        p256SsTampered := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  have htx :
      Keccak.sha3256
          (encodeC2PRIBytes
            ⟨vec0SsPQ768, x25519SsT, flipFirstByte x25519CtT, x25519EkT, xWingLabel⟩) =
        x25519SsTampered := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  have ht384 :
      Keccak.sha3256
          (encodeC2PRIBytes
            ⟨vec0SsPQ1024, p384SsT, flipFirstByte p384CtT, p384EkT, mlkem1024P384Label⟩) =
        p384SsTampered := by
    rw [sha3256_eq_evalByteSpongeFast]
    decide +kernel
  exact ⟨by decide, by decide, by decide, by decide, by decide, hallZero,
    ht256, by decide, htx, by decide, ht384, by decide,
    by
      rw [length_encodeC2PRIBytes]
      decide,
    by
      rw [length_encodeC2PRIBytes]
      decide,
    by
      rw [length_encodeC2PRIBytes]
      decide,
    by decide, by decide, by decide⟩

/-! ### 5. Kernel-Verified Concrete Pointwise Bounded-Noise Correctness Witnesses -/

section PointwiseCorrectnessWitnesses

open Cslib.Crypto.MLKEM

private def zeroMat (P : Params) : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q) :=
  fun _ _ _ _ => 0

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private def cbd2Nibble (x : ℕ) : ℕ :=
  (3329 + (x % 2) + ((x / 2) % 2) - ((x / 4) % 2) - ((x / 8) % 2)) % 3329

private def cbd2FromBytes : List Byte → List ℕ
  | [] => []
  | b :: bs => cbd2Nibble (b.val % 16) :: cbd2Nibble (b.val / 16) :: cbd2FromBytes bs

private theorem length_cbd2FromBytes (bs : List Byte) :
    (cbd2FromBytes bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ bs ih =>
    simp only [cbd2FromBytes, List.length_cons, ih]
    omega

private theorem getD_cbd2FromBytes_lt (bs : List Byte) (i : ℕ) :
    (cbd2FromBytes bs).getD i 0 < 3329 := by
  induction bs generalizing i with
  | nil => simp [cbd2FromBytes]
  | cons _ bs ih =>
    match i with
    | 0 => exact Nat.mod_lt _ (by decide)
    | 1 => exact Nat.mod_lt _ (by decide)
    | k + 2 => exact ih k

private theorem cbd2_byte_low (b : Byte) :
    (cbdValue 2 ((Keccak.byteBitsLE b).take 4) % (3329 : ℤ)).toNat = cbd2Nibble (b.val % 16) := by
  revert b
  decide +kernel

private theorem cbd2_byte_high (b : Byte) :
    (cbdValue 2 ((Keccak.byteBitsLE b).drop 4) % (3329 : ℤ)).toNat = cbd2Nibble (b.val / 16) := by
  revert b
  decide +kernel

private theorem getD_bytesToBitsLE (bs : List Byte) (k : ℕ) (hk : k < 8 * bs.length) :
    (Keccak.bytesToBitsLE bs).getD k false =
      (Keccak.byteBitsLE (bs[k / 8]'(by omega))).getD (k % 8) false := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    change (Keccak.byteBitsLE b ++ Keccak.bytesToBitsLE bs).getD k false = _
    have hlen : (Keccak.byteBitsLE b).length = 8 := by simp [Keccak.byteBitsLE]
    by_cases hlt : k < 8
    · have hdiv : k / 8 = 0 := Nat.div_eq_of_lt hlt
      have hmod : k % 8 = k := Nat.mod_eq_of_lt hlt
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : k < (Keccak.byteBitsLE b).length),
        hdiv, hmod, List.getElem_cons_zero]
    · have hdiv : k / 8 = (k - 8) / 8 + 1 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      have hge : (Keccak.byteBitsLE b).length ≤ k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen,
        ← List.getD_eq_getElem?_getD, ih (k - 8) (by simp at hk; omega)]
      simp only [hdiv, hmod, List.getElem_cons_succ]

private theorem listRow_4_bytesToBitsLE (bs : List Byte) (i : ℕ) (hi : i < 2 * bs.length) :
    BitString.listRow 4 i (Keccak.bytesToBitsLE bs) =
      if i % 2 = 0 then (Keccak.byteBitsLE (bs[i / 2]'(by omega))).take 4
      else (Keccak.byteBitsLE (bs[i / 2]'(by omega))).drop 4 := by
  have hbyteLen : (Keccak.byteBitsLE (bs[i / 2]'(by omega))).length = 8 := by
    simp [Keccak.byteBitsLE]
  apply List.ext_getElem
  · split_ifs <;> simp [BitString.length_listRow, hbyteLen]
  · intro r hr1 _
    have hr : r < 4 := by simpa [BitString.length_listRow] using hr1
    have hdrop : r < ((Keccak.bytesToBitsLE bs).drop (i * 4)).length := by
      rw [List.length_drop, Keccak.length_bytesToBitsLE]
      omega
    have hl : (BitString.listRow 4 i (Keccak.bytesToBitsLE bs))[r] =
        (Keccak.bytesToBitsLE bs).getD (4 * i + r) false := by
      simp only [BitString.listRow, List.getElem_take, List.getElem_append_left hdrop,
        List.getElem_drop, show i * 4 + r = 4 * i + r by omega]
      rw [list_getD_eq_getElem _ _ (by rw [Keccak.length_bytesToBitsLE]; omega)]
    rw [hl, getD_bytesToBitsLE bs (4 * i + r) (by omega)]
    split_ifs with hev
    · have hdiv : (4 * i + r) / 8 = i / 2 := by omega
      have hmod : (4 * i + r) % 8 = r := by omega
      simp only [hdiv, hmod, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : r < (Keccak.byteBitsLE (bs[i / 2]'(by omega))).length),
        Option.getD_some]
    · have hdiv : (4 * i + r) / 8 = i / 2 := by omega
      have hmod : (4 * i + r) % 8 = 4 + r := by omega
      simp only [hdiv, hmod, List.getElem_drop, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem
          (by omega : 4 + r < (Keccak.byteBitsLE (bs[i / 2]'(by omega))).length),
        Option.getD_some]

private theorem getD_cbd2FromBytes_eq (bs : List Byte) (i : ℕ) (hi : i < 2 * bs.length) :
    (cbd2FromBytes bs).getD i 0 =
      if i % 2 = 0 then cbd2Nibble ((bs[i / 2]'(by omega)).val % 16)
      else cbd2Nibble ((bs[i / 2]'(by omega)).val / 16) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons _ bs ih =>
    match i with
    | 0 => simp [cbd2FromBytes]
    | 1 => simp [cbd2FromBytes]
    | k + 2 =>
      simp only [cbd2FromBytes, List.getD_cons_succ]
      rw [ih k (by simp at hi; omega)]
      have hmod : (k + 2) % 2 = k % 2 := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [hmod, hdiv, List.getElem_cons_succ]

private theorem cbdResidues_eq_cbd2FromBytes (bs : List Byte) (hlen : bs.length = 128) :
    cbdResidues 256 3329 2 (Keccak.bytesToBitsLE bs) = cbd2FromBytes bs := by
  apply List.ext_getElem
  · simp only [cbdResidues, BitString.listRows, List.length_map, List.length_range,
      length_cbd2FromBytes, hlen]
  · intro i hi1 hi2
    have hi : i < 256 := by
      simpa only [cbdResidues, BitString.listRows, List.length_map, List.length_range] using hi1
    have h1 : (cbdResidues 256 3329 2 (Keccak.bytesToBitsLE bs))[i]'hi1 =
        (cbdValue 2 (BitString.listRow 4 i (Keccak.bytesToBitsLE bs)) % (3329 : ℤ)).toNat := by
      simp only [cbdResidues, BitString.listRows, List.getElem_map, List.getElem_range]
      rfl
    rw [h1, listRow_4_bytesToBitsLE bs i (by omega),
      ← list_getD_eq_getElem _ 0 hi2, getD_cbd2FromBytes_eq bs i (by omega)]
    split_ifs
    · exact cbd2_byte_low _
    · exact cbd2_byte_high _

private def pack12Pair : List ℕ → List Byte
  | a :: b :: rest =>
      ⟨a % 256, Nat.mod_lt _ (by decide)⟩ ::
      ⟨((a / 256) % 16) + 16 * (b % 16), by omega⟩ ::
      ⟨(b / 16) % 256, Nat.mod_lt _ (by decide)⟩ ::
      pack12Pair rest
  | _ => []

private theorem length_pack12Pair : ∀ (xs : List ℕ), xs.length % 2 = 0 →
    (pack12Pair xs).length = 3 * (xs.length / 2)
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: rest, h => by
    simp only [pack12Pair, List.length_cons]
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    rw [length_pack12Pair rest hrest]
    omega

private theorem getD_pack12Pair_3 : ∀ (xs : List ℕ) (p : ℕ), 2 * p + 1 < xs.length →
    (pack12Pair xs).getD (3 * p) 0 = ⟨xs.getD (2 * p) 0 % 256, Nat.mod_lt _ (by decide)⟩ ∧
    (pack12Pair xs).getD (3 * p + 1) 0 =
      ⟨(xs.getD (2 * p) 0 / 256) % 16 + 16 * (xs.getD (2 * p + 1) 0 % 16), by omega⟩ ∧
    (pack12Pair xs).getD (3 * p + 2) 0 =
      ⟨(xs.getD (2 * p + 1) 0 / 16) % 256, Nat.mod_lt _ (by decide)⟩
  | [], _, hp => by simp at hp
  | [_], _, hp => by simp at hp
  | _ :: _ :: _, 0, _ => by simp [pack12Pair]
  | _ :: _ :: rest, p + 1, hp => by
    have ih := getD_pack12Pair_3 rest p (by simp at hp; omega)
    have h0 : 3 * (p + 1) = 3 * p + 3 := by omega
    have h1 : 3 * (p + 1) + 1 = 3 * p + 1 + 3 := by omega
    have h2 : 3 * (p + 1) + 2 = 3 * p + 2 + 3 := by omega
    have h3 : 2 * (p + 1) = 2 * p + 2 := by omega
    have h4 : 2 * (p + 1) + 1 = 2 * p + 1 + 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · apply Fin.ext
      dsimp only
      rw [h0, h3]
      simpa only [pack12Pair, List.getD_cons_succ] using congrArg Fin.val ih.1
    · apply Fin.ext
      dsimp only
      rw [h1, h4, h3]
      simpa only [pack12Pair, List.getD_cons_succ] using congrArg Fin.val ih.2.1
    · apply Fin.ext
      dsimp only
      rw [h2, h4]
      simpa only [pack12Pair, List.getD_cons_succ] using congrArg Fin.val ih.2.2

private theorem testBit_pack12Pair_byte (xs : List ℕ) (hxs : xs.length = 256)
    (j : Fin 256) (b : ℕ) (hb : b < 12) :
    ((pack12Pair xs).getD ((12 * j.val + b) / 8) 0).val.testBit ((12 * j.val + b) % 8) =
      (xs.getD j.val 0).testBit b := by
  set p := j.val / 2
  have hp : 2 * p + 1 < xs.length := by omega
  obtain ⟨hb0, hb1, hb2⟩ := getD_pack12Pair_3 xs p hp
  by_cases hev : j.val % 2 = 0
  · have hj : j.val = 2 * p := by omega
    rw [hj]
    by_cases hb8 : b < 8
    · have hd : (12 * (2 * p) + b) / 8 = 3 * p := by omega
      have hm : (12 * (2 * p) + b) % 8 = b := by omega
      rw [hd, hm, hb0]
      dsimp only
      rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
        decide_eq_true hb8, Bool.true_and]
    · have hd : (12 * (2 * p) + b) / 8 = 3 * p + 1 := by omega
      have hm : (12 * (2 * p) + b) % 8 = b - 8 := by omega
      rw [hd, hm, hb1]
      dsimp only
      rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.add_comm,
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),
        ite_eq_left (by omega : b - 8 < 4), Nat.testBit_mod_two_pow,
        decide_eq_true (by omega : b - 8 < 4), Bool.true_and,
        show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_div_two_pow,
        show b - 8 + 8 = b by omega]
  · have hj : j.val = 2 * p + 1 := by omega
    rw [hj]
    by_cases hb4 : b < 4
    · have hd : (12 * (2 * p + 1) + b) / 8 = 3 * p + 1 := by omega
      have hm : (12 * (2 * p + 1) + b) % 8 = 4 + b := by omega
      rw [hd, hm, hb1]
      dsimp only
      rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.add_comm,
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),
        ite_eq_right (by omega : ¬ 4 + b < 4), show 4 + b - 4 = b by omega,
        Nat.testBit_mod_two_pow, decide_eq_true hb4, Bool.true_and]
    · have hd : (12 * (2 * p + 1) + b) / 8 = 3 * p + 2 := by omega
      have hm : (12 * (2 * p + 1) + b) % 8 = b - 4 := by omega
      rw [hd, hm, hb2]
      dsimp only
      rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow,
        decide_eq_true (by omega : b - 4 < 8), Bool.true_and, show (16 : ℕ) = 2 ^ 4 by decide,
        Nat.testBit_div_two_pow, show b - 4 + 4 = b by omega]

private theorem rawCoefficient_pack12Pair (xs : List ℕ) (hxs : xs.length = 256)
    (hLt : ∀ k < 256, xs.getD k 0 < 3329) (hlen : (pack12Pair xs).length = 32 * width12.val)
    (j : Fin 256) :
    rawCoefficient width12 (FixedBytes.ofListExact (pack12Pair xs) hlen) j = xs.getD j.val 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 12
  · have ha : j.val * width12.val + b < (32 * width12.val) * 8 := by
      change j.val * 12 + b < 32 * 12 * 8
      omega
    have hbyte : (j.val * 12 + b) / 8 < (pack12Pair xs).length := by
      rw [hlen]
      change (j.val * 12 + b) / 8 < 32 * 12
      omega
    rw [rawCoefficient, BitString.readPackedField,
      Nat.testBit_ofBits_lt _ _ (by exact hb : b < width12.val),
      BitString.readPackedBit_eq_word _ ha]
    have hget : FixedBytes.ofListExact (pack12Pair xs) hlen ⟨(j.val * 12 + b) / 8, by omega⟩ =
        (pack12Pair xs).getD ((12 * j.val + b) / 8) 0 := by
      have hto := congrArg (fun l => l[(j.val * 12 + b) / 8]?)
        (FixedBytes.toList_ofListExact (pack12Pair xs) hlen)
      have hidx : (j.val * 12 + b) / 8 < 32 * width12.val := by
        change (j.val * 12 + b) / 8 < 32 * 12
        omega
      simp only [FixedBytes.toList, List.getElem?_ofFn, hidx, ↓reduceDIte,
        List.getElem?_eq_getElem hbyte, Option.some.injEq] at hto
      rw [hto, show 12 * j.val = j.val * 12 by omega, list_getD_eq_getElem _ _ hbyte]
    change (FixedBytes.ofListExact (pack12Pair xs) hlen
        ⟨(j.val * 12 + b) / 8, by omega⟩).val.testBit ((j.val * 12 + b) % 8) = _
    rw [hget, show j.val * 12 = 12 * j.val by omega]
    exact testBit_pack12Pair_byte xs hxs j b hb
  · rw [rawCoefficient, BitString.readPackedField,
      Nat.testBit_ofBits_ge _ _ (show width12.val ≤ b by change 12 ≤ b; omega)]
    symm
    exact Nat.testBit_lt_two_pow ((hLt j.val j.isLt).trans_le
      ((by decide : 3329 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by decide) (by omega))))

private theorem getElem_flatten_chunk (chunk : ℕ) (l : List (List Byte))
    (hAll : ∀ x ∈ l, x.length = chunk) (a b : ℕ) (ha : a < l.length) (hb : b < chunk)
    (hflt : a * chunk + b < l.flatten.length) :
    l.flatten[a * chunk + b]'hflt =
      (l[a]'ha)[b]'(by rw [hAll _ (List.getElem_mem ha)]; exact hb) := by
  induction l generalizing a with
  | nil => simp at ha
  | cons hd tl ih =>
    have hhd : hd.length = chunk := hAll hd (by simp)
    cases a with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ a' =>
      have hflt' : a' * chunk + b < tl.flatten.length := by
        rw [List.flatten_cons, List.length_append, hhd, Nat.succ_mul, Nat.add_right_comm,
          Nat.add_comm chunk] at hflt
        exact Nat.lt_of_add_lt_add_right hflt
      have ha' : a' < tl.length := by simpa using ha
      have hstep := ih (fun x hx => hAll x (by simp [hx])) a' ha' hflt'
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hhd, Nat.succ_mul]; omega)]
      have heq : (a' + 1) * chunk + b - hd.length = a' * chunk + b := by
        rw [hhd, Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel]
      have hcongr : ∀ {m n : ℕ} (hm : m < tl.flatten.length) (hn : n < tl.flatten.length),
          m = n → tl.flatten[m]'hm = tl.flatten[n]'hn := fun _ _ h => by
        subst h
        rfl
      exact (hcongr _ hflt' heq).trans hstep

private theorem fixedBytes_ofListExact_apply {n : ℕ} (bs : List Byte) (hbs : bs.length = n)
    (idx : Fin n) : FixedBytes.ofListExact bs hbs idx = bs[idx.val]'(by omega) := by
  have hto := congrArg (fun l => l[idx.val]?) (FixedBytes.toList_ofListExact bs hbs)
  simp only [FixedBytes.toList, List.getElem?_ofFn, idx.isLt, ↓reduceDIte,
    List.getElem?_eq_getElem (by omega : idx.val < bs.length), Option.some.injEq] at hto
  exact hto

private theorem encodeEncapsKeyBytes_pack12 {P : Params} (h : P.IsStandard)
    (eList : Fin P.k → List ℕ) (hLen : ∀ i, (eList i).length = 256)
    (hLt : ∀ i k, k < 256 → (eList i).getD k 0 < 3329) (rho : Seed32) :
    encodeEncapsKeyBytes h
        ⟨fun i l => ((eList i).getD l.val 0 : ZMod P.q), rho⟩ =
      (List.ofFn fun i => pack12Pair (eList i)).flatten ++ rho.toList := by
  set bs := (List.ofFn fun i => pack12Pair (eList i)).flatten ++ rho.toList
  have hP384 : ∀ i : Fin P.k, (pack12Pair (eList i)).length = 32 * width12.val := fun i => by
    rw [length_pack12Pair (eList i) (by rw [hLen i]), hLen i]
    rfl
  have hFlatLen : (List.ofFn fun i => pack12Pair (eList i)).flatten.length = P.k * 384 := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, hP384, width12, List.sum_ofFn, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbsLen : bs.length = ekByteLength P h := by
    simp only [bs, List.length_append, hFlatLen, FixedBytes.length_toList, ekByteLength, width12]
  have hSlice (i : Fin P.k) :
      ekPolySlice h (FixedBytes.ofListExact bs hbsLen) i =
        FixedBytes.ofListExact (pack12Pair (eList i)) (hP384 i) := by
    funext r
    have h1 := fixedBytes_ofListExact_apply bs hbsLen (Fin.castAdd 32 (finProdFinEquiv (i, r)))
    have h2 := fixedBytes_ofListExact_apply (pack12Pair (eList i)) (hP384 i) r
    rw [ekPolySlice, h1, h2]
    have hpos : (Fin.castAdd 32 (finProdFinEquiv (i, r))).val = i.val * 384 + r.val := by
      change r.val + 32 * 12 * i.val = i.val * 384 + r.val
      omega
    have hltFlat : i.val * 384 + r.val <
        (List.ofFn fun j => pack12Pair (eList j)).flatten.length := by
      rw [hFlatLen]
      have : (i.val + 1) * 384 ≤ P.k * 384 := Nat.mul_le_mul_right 384 i.isLt
      have : r.val < 384 := r.isLt
      omega
    have hmem := getElem_flatten_chunk 384 (List.ofFn fun j => pack12Pair (eList j))
      (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hP384 j)
      i.val r.val (by simp) r.isLt hltFlat
    simpa only [bs, hpos, List.getElem_append_left hltFlat, List.getElem_ofFn] using hmem
  have hRho : ekRhoSlice h (FixedBytes.ofListExact bs hbsLen) = rho := by
    funext r
    have h1 := fixedBytes_ofListExact_apply bs hbsLen (Fin.natAdd (P.k * (32 * width12.val)) r)
    rw [ekRhoSlice, h1]
    have hge : (List.ofFn fun j => pack12Pair (eList j)).flatten.length ≤
        (Fin.natAdd (P.k * (32 * width12.val)) r).val := by
      rw [hFlatLen]
      simp [width12]
    dsimp only [bs]
    rw [List.getElem_append_right hge]
    simp only [hFlatLen, Fin.val_natAdd, width12,
      show P.k * (32 * 12) + r.val - P.k * 384 = r.val by omega, FixedBytes.toList,
      List.getElem_ofFn, Fin.eta]
  have hRaw (i : Fin P.k) (j : Fin 256) :
      rawCoefficient width12 (ekPolySlice h (FixedBytes.ofListExact bs hbsLen) i) j =
        (((eList i).getD (j.cast h.bounds.1.symm).val 0 : ZMod P.q)).val := by
    rw [hSlice i, rawCoefficient_pack12Pair (eList i) (hLen i) (hLt i) (hP384 i) j, Fin.val_cast]
    have hq : P.q = 3329 := h.bounds.2.1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hLt i j.val j.isLt; omega)]
  exact encodeEncapsKeyBytes_of_decode
    (decodeEncapsKeyBytes_eq_some_of_slices hbsLen
      (ek := ⟨fun i l => ((eList i).getD l.val 0 : ZMod P.q), rho⟩) hRaw hRho)

private def packBase32 : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 2 ^ 32 * packBase32 cs

private def unpackBase32 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (x % 2 ^ 32) :: unpackBase32 n (x / 2 ^ 32)

private theorem length_unpackBase32 : ∀ (n x : ℕ), (unpackBase32 n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [unpackBase32, length_unpackBase32 n]

private theorem packBase32_eq_sum (xs : List ℕ) :
    packBase32 xs = ∑ i : Fin xs.length, xs[i] * (2 ^ 32) ^ i.val := by
  induction xs with
  | nil => simp [packBase32]
  | cons c cs ih =>
    rw [packBase32, ih]
    symm
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcons : (c :: cs)[i.succ] = cs[i] := rfl
    rw [hcons]
    ring

private theorem getD_unpackBase32 : ∀ (n x t : ℕ), t < n →
    (unpackBase32 n x).getD t 0 = (x / (2 ^ 32) ^ t) % 2 ^ 32
  | 0, _, _, ht => by omega
  | _ + 1, _, 0, _ => by simp [unpackBase32]
  | n + 1, x, t + 1, ht => by
    simp only [unpackBase32, List.getD_cons_succ]
    rw [getD_unpackBase32 n (x / 2 ^ 32) t (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

private theorem div_mod_sum_base {B : ℕ} (hB : 0 < B) :
    ∀ (m : ℕ) (c : ℕ → ℕ), (∀ k < m, c k < B) →
      ∀ t < m, ((∑ k ∈ Finset.range m, c k * B ^ k) / B ^ t) % B = c t
  | 0, _, _, _, ht => by omega
  | m + 1, c, hc, 0, _ => by
    have hsplit : ∑ k ∈ Finset.range (m + 1), c k * B ^ k =
        c 0 + B * ∑ k ∈ Finset.range m, c (k + 1) * B ^ k := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    rw [pow_zero, Nat.div_one, hsplit, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hc 0 (by omega))]
  | m + 1, c, hc, t + 1, ht => by
    have hsplit : ∑ k ∈ Finset.range (m + 1), c k * B ^ k =
        c 0 + B * ∑ k ∈ Finset.range m, c (k + 1) * B ^ k := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    rw [hsplit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]
    exact div_mod_sum_base hB m (fun k => c (k + 1)) (fun k hk => hc (k + 1) (by omega)) t
      (by omega)

private def negMulFastZip (a b : List ℕ) : List ℕ :=
  let prod := packBase32 a * packBase32 b
  let lo := unpackBase32 256 prod
  let hi := unpackBase32 256 (prod / (2 ^ 32) ^ 256)
  List.zipWith (fun x y => (3329 + x % 3329 - y % 3329) % 3329) lo hi

private theorem length_negMulFastZip (a b : List ℕ) : (negMulFastZip a b).length = 256 := by
  simp [negMulFastZip, length_unpackBase32]

private theorem sum_fin_eq_getD (xs : List ℕ) (hx : xs.length = 256) :
    ∑ k : Fin xs.length, xs[k] * (2 ^ 32) ^ k.val =
      ∑ k : Fin 256, xs.getD k.val 0 * (2 ^ 32) ^ k.val := by
  refine Fintype.sum_equiv (finCongr hx) _ _ fun k => ?_
  simp only [finCongr_apply, Fin.val_cast, list_getD_eq_getElem _ _ k.isLt]
  rfl

private theorem packBase32_mul_eq_conv (a b : List ℕ) (ha : a.length = 256) (hb : b.length = 256) :
    packBase32 a * packBase32 b =
      ∑ t ∈ Finset.range 512,
        (∑ k : Fin 256, ∑ j : Fin 256,
          if k.val + j.val = t then a.getD k.val 0 * b.getD j.val 0 else 0) * (2 ^ 32) ^ t := by
  rw [packBase32_eq_sum, packBase32_eq_sum, sum_fin_eq_getD a ha, sum_fin_eq_getD b hb,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 :
      ∑ k : Fin 256, ∑ j : Fin 256, a.getD k.val 0 * (2 ^ 32) ^ k.val *
          (b.getD j.val 0 * (2 ^ 32) ^ j.val) =
      ∑ k : Fin 256, ∑ j : Fin 256, ∑ t ∈ Finset.range 512,
          (if k.val + j.val = t then a.getD k.val 0 * b.getD j.val 0 else 0) * (2 ^ 32) ^ t := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (k.val + j.val)]
    · simp only [↓reduceIte, pow_add]
      ring
    · intro t _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [h1]
  have h2 :
      ∑ k : Fin 256, ∑ j : Fin 256, ∑ t ∈ Finset.range 512,
          (if k.val + j.val = t then a.getD k.val 0 * b.getD j.val 0 else 0) * (2 ^ 32) ^ t =
      ∑ t ∈ Finset.range 512, ∑ k : Fin 256, ∑ j : Fin 256,
          (if k.val + j.val = t then a.getD k.val 0 * b.getD j.val 0 else 0) * (2 ^ 32) ^ t := by
    trans ∑ k : Fin 256, ∑ t ∈ Finset.range 512, ∑ j : Fin 256,
        (if k.val + j.val = t then a.getD k.val 0 * b.getD j.val 0 else 0) * (2 ^ 32) ^ t
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.sum_mul]

private def conv256 (a b : List ℕ) (t : ℕ) : ℕ :=
  ∑ k : Fin 256, ∑ j : Fin 256, if k.val + j.val = t then a.getD k.val 0 * b.getD j.val 0 else 0

private theorem conv256_lt (a b : List ℕ) (haLt : ∀ i < 256, a.getD i 0 < 3329)
    (hbLt : ∀ i < 256, b.getD i 0 < 3329) (t : ℕ) : conv256 a b t < 2 ^ 32 := by
  have hle : conv256 a b t ≤ ∑ _k : Fin 256, (3328 * 3328 : ℕ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : ∃ j : Fin 256, k.val + j.val = t
    · obtain ⟨j₀, hj₀⟩ := h
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left hj₀]
        exact Nat.mul_le_mul (by have := haLt k.val k.isLt; omega)
          (by have := hbLt j₀.val j₀.isLt; omega)
      · intro j _ hne
        rw [ite_eq_right (fun heq => hne (Fin.ext (by omega)))]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · push Not at h
      simp [h]
  exact (by simpa using hle : conv256 a b t ≤ 256 * (3328 * 3328)).trans_lt (by decide)

private theorem conv256_cast_sub (a b : List ℕ) (i : Fin 256) :
    (conv256 a b i.val : ZMod 3329) - (conv256 a b (256 + i.val) : ZMod 3329) =
      negacyclicMul (fun k => (a.getD k.val 0 : ZMod 3329))
        (fun k => (b.getD k.val 0 : ZMod 3329)) i := by
  have hterm (t : ℕ) : (conv256 a b t : ZMod 3329) =
      ∑ j : Fin 256, if h : j.val ≤ t ∧ t - j.val < 256 then
        (a.getD (t - j.val) 0 : ZMod 3329) * (b.getD j.val 0 : ZMod 3329) else 0 := by
    simp only [conv256, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ≤ t ∧ t - j.val < 256
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨t - j.val, h.2⟩]
      · simp [Nat.sub_add_cancel h.1]
      · intro k _ hne
        rw [ite_eq_right (fun heq => hne (Fin.ext (show k.val = t - j.val by omega))),
          Nat.cast_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right h]
      exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega), Nat.cast_zero]
  rw [hterm i.val, hterm (256 + i.val), ← Finset.sum_sub_distrib]
  simp only [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j.val ≤ i.val
  · simp [hji, show i.val - j.val < 256 by omega, show ¬ (256 + i.val - j.val < 256) by omega]
  · simp [hji, show j.val ≤ 256 + i.val by omega, show 256 + i.val - j.val < 256 by omega]

private theorem negMulFastZip_eq (a b : List ℕ) (ha : a.length = 256) (hb : b.length = 256)
    (haLt : ∀ i < 256, a.getD i 0 < 3329) (hbLt : ∀ i < 256, b.getD i 0 < 3329)
    (i : Fin 256) :
    ((negMulFastZip a b).getD i.val 0 : ZMod 3329) =
      negacyclicMul (fun k => (a.getD k.val 0 : ZMod 3329))
        (fun k => (b.getD k.val 0 : ZMod 3329)) i := by
  have hprod : packBase32 a * packBase32 b =
      ∑ t ∈ Finset.range 512, conv256 a b t * (2 ^ 32) ^ t :=
    packBase32_mul_eq_conv a b ha hb
  have hloD : (unpackBase32 256 (packBase32 a * packBase32 b)).getD i.val 0 =
      conv256 a b i.val := by
    rw [getD_unpackBase32 256 _ i.val i.isLt, hprod]
    exact div_mod_sum_base (by decide) 512 _ (fun t _ => conv256_lt a b haLt hbLt t) i.val
      (by omega)
  have hhiD : (unpackBase32 256 (packBase32 a * packBase32 b / (2 ^ 32) ^ 256)).getD i.val 0 =
      conv256 a b (256 + i.val) := by
    rw [getD_unpackBase32 256 _ i.val i.isLt, Nat.div_div_eq_div_mul, ← pow_add, hprod]
    exact div_mod_sum_base (by decide) 512 _ (fun t _ => conv256_lt a b haLt hbLt t) (256 + i.val)
      (by omega)
  have hget : (negMulFastZip a b).getD i.val 0 =
      (3329 + conv256 a b i.val % 3329 - conv256 a b (256 + i.val) % 3329) % 3329 := by
    rw [list_getD_eq_getElem _ _ (by rw [length_negMulFastZip]; exact i.isLt)]
    simp only [negMulFastZip, List.getElem_zipWith]
    rw [← list_getD_eq_getElem _ 0 (by rw [length_unpackBase32]; exact i.isLt),
      ← list_getD_eq_getElem _ 0 (by rw [length_unpackBase32]; exact i.isLt), hloD, hhiD]
  rw [hget]
  have hlt2 : conv256 a b (256 + i.val) % 3329 ≤ 3329 + conv256 a b i.val % 3329 := by
    have := Nat.mod_lt (conv256 a b (256 + i.val)) (by decide : 0 < 3329)
    omega
  rw [ZMod.natCast_mod, Nat.cast_sub hlt2, Nat.cast_add, ZMod.natCast_self, zero_add,
    ZMod.natCast_mod, ZMod.natCast_mod]
  exact conv256_cast_sub a b i

private def addModZip (a b : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (x + y) % 3329) a b

private def subModZip (a b : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (3329 + x % 3329 - y % 3329) % 3329) a b

private def compDecompList (du : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => roundDiv (3329 * (roundDiv (2 ^ du * (x % 3329)) 3329 % 2 ^ du)) (2 ^ du) % 3329

private theorem length_addModZip {a b : List ℕ} (ha : a.length = 256) (hb : b.length = 256) :
    (addModZip a b).length = 256 := by
  simp [addModZip, ha, hb]

private theorem length_subModZip {a b : List ℕ} (ha : a.length = 256) (hb : b.length = 256) :
    (subModZip a b).length = 256 := by
  simp [subModZip, ha, hb]

private theorem getD_addModZip {a b : List ℕ} (ha : a.length = 256) (hb : b.length = 256)
    (i : Fin 256) :
    ((addModZip a b).getD i.val 0 : ZMod 3329) =
      (a.getD i.val 0 : ZMod 3329) + (b.getD i.val 0 : ZMod 3329) := by
  rw [list_getD_eq_getElem _ _ (by rw [length_addModZip ha hb]; exact i.isLt)]
  simp only [addModZip, List.getElem_zipWith, ZMod.natCast_mod, Nat.cast_add]
  rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]

private theorem getD_subModZip {a b : List ℕ} (ha : a.length = 256) (hb : b.length = 256)
    (i : Fin 256) :
    ((subModZip a b).getD i.val 0 : ZMod 3329) =
      (a.getD i.val 0 : ZMod 3329) - (b.getD i.val 0 : ZMod 3329) := by
  rw [list_getD_eq_getElem _ _ (by rw [length_subModZip ha hb]; exact i.isLt)]
  simp only [subModZip, List.getElem_zipWith]
  have hlt : b[i.val]'(by omega) % 3329 ≤ 3329 + a[i.val]'(by omega) % 3329 := by
    have := Nat.mod_lt (b[i.val]'(by omega)) (by decide : 0 < 3329)
    omega
  rw [ZMod.natCast_mod, Nat.cast_sub hlt, Nat.cast_add, ZMod.natCast_self, zero_add,
    ZMod.natCast_mod, ZMod.natCast_mod, list_getD_eq_getElem _ _ (by omega),
    list_getD_eq_getElem _ _ (by omega)]

private theorem getD_compDecompList (du : ℕ) (a : List ℕ) (ha : a.length = 256) (i : Fin 256) :
    ((compDecompList du a).getD i.val 0 : ZMod 3329) =
      decompress 3329 du (compress 3329 du (a.getD i.val 0 : ZMod 3329)) := by
  rw [list_getD_eq_getElem _ _ (by simp [compDecompList, ha]),
    list_getD_eq_getElem _ _ (by omega)]
  simp only [compDecompList, List.getElem_map, decompress, compress, ZMod.val_natCast,
    ZMod.natCast_mod]

private theorem natAbs_valMinAbs_of_lt_3329 {x : ℕ} (hx : x < 3329) :
    ((x : ZMod 3329).valMinAbs).natAbs = min x (3329 - x) := by
  have hv : (x : ZMod 3329).val = x := ZMod.val_natCast_of_lt hx
  rw [ZMod.valMinAbs_def_pos, hv]
  split_ifs with hle <;> omega

private theorem coreNoise_zeroMat_eq {P : Params} (s e r e₁ : Fin P.k → Fin P.n → ZMod P.q)
    (e₂ : Fin P.n → ZMod P.q) :
    coreNoise P 0 s e r e₁ e₂ =
      innerPoly e r -
        innerPoly (fun j => decompressPoly P.q P.du (compressPoly P.q P.du (e₁ j))) s + e₂ := by
  have hmap : moduleSISMap (0 : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) r = 0 := by
    funext i
    change innerPoly (0 : Fin P.k → Fin P.n → ZMod P.q) r = 0
    exact innerPoly_zero_left r
  have hvec : vectorCompressionError P 0 r e₁ =
      (fun j => decompressPoly P.q P.du (compressPoly P.q P.du (e₁ j))) - e₁ := by
    simp only [vectorCompressionError, Matrix.transpose_zero, hmap, zero_add]
  funext i
  rw [coreNoise, hvec, innerPoly_sub_left]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

private def fastCBD2 (seed : List Byte) (ctr : Byte) : List ℕ :=
  cbd2FromBytes (evalByteSpongeFast Keccak.shake256Layout 0x1f (seed ++ [ctr]) 128)

private theorem length_fastCBD2 (seed : List Byte) (ctr : Byte) :
    (fastCBD2 seed ctr).length = 256 := by
  rw [fastCBD2, length_cbd2FromBytes, ← shake256_eq_evalByteSpongeFast, Keccak.length_shake256]

private theorem fastCBD2_eq_prf (seed : Seed32) (ctr : Byte) :
    cbdResidues 256 3329 2
        (Keccak.bytesToBitsLE (prf ⟨2, by decide⟩ seed ctr)) =
      fastCBD2 seed.toList ctr := by
  have hprf : prf ⟨2, by decide⟩ seed ctr =
      evalByteSpongeFast Keccak.shake256Layout 0x1f (seed.toList ++ [ctr]) 128 := by
    have hin : (prfInput seed ctr).toList = seed.toList ++ [ctr] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [FixedBytes.length_toList] at hi1
        simp only [FixedBytes.toList, List.getElem_ofFn, prfInput]
        by_cases h32 : i < 32
        · rw [List.getElem_append_left (by simp [h32]), List.getElem_ofFn]
          exact Fin.append_left seed _ ⟨i, h32⟩
        · have hi32 : i = 32 := by omega
          subst hi32
          rw [List.getElem_append_right (by simp)]
          exact Fin.append_right seed _ ⟨0, by decide⟩
    rw [prf, hin, shake256_eq_evalByteSpongeFast]
    rfl
  rw [hprf]
  exact cbdResidues_eq_cbd2FromBytes _
    (by rw [← shake256_eq_evalByteSpongeFast]; exact Keccak.length_shake256 _ _)

private def sumModZip : List (List ℕ) → List ℕ
  | [] => List.replicate 256 0
  | x :: xs => addModZip x (sumModZip xs)

private theorem length_sumModZip : ∀ (xs : List (List ℕ)), (∀ x ∈ xs, x.length = 256) →
    (sumModZip xs).length = 256
  | [], _ => by simp only [sumModZip, List.length_replicate]
  | x :: xs, h => length_addModZip (h x (by simp))
      (length_sumModZip xs fun y hy => h y (by simp [hy]))

private theorem getD_sumModZip (xs : List (List ℕ)) (h : ∀ x ∈ xs, x.length = 256) (i : Fin 256) :
    ((sumModZip xs).getD i.val 0 : ZMod 3329) =
      (xs.map fun x => (x.getD i.val 0 : ZMod 3329)).sum := by
  induction xs with
  | nil =>
    simp only [sumModZip,
      list_getD_eq_getElem (List.replicate 256 0) 0 (by rw [List.length_replicate]; exact i.isLt),
      List.getElem_replicate, Nat.cast_zero, List.map_nil, List.sum_nil]
  | cons x xs ih =>
    have hx : x.length = 256 := h x (by simp)
    have hxs : ∀ y ∈ xs, y.length = 256 := fun y hy => h y (by simp [hy])
    simp only [sumModZip, List.map_cons, List.sum_cons,
      getD_addModZip hx (length_sumModZip xs hxs), ih hxs]

private theorem zipWith_ofFn {α β γ : Type*} {n : ℕ} (f : α → β → γ) (g : Fin n → α)
    (h : Fin n → β) :
    List.zipWith f (List.ofFn g) (List.ofFn h) = List.ofFn fun i => f (g i) (h i) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp [List.getElem_zipWith]

private def vec0PQSeed : MLKEMSeed :=
  ⟨FixedBytes.ofListExact (vec0DkPQ.take 32) (by decide),
   FixedBytes.ofListExact (vec0DkPQ.drop 32) (by decide)⟩

private theorem encodeMLKEMSeed_vec0PQSeed : encodeMLKEMSeed vec0PQSeed = vec0DkPQ := by
  simp only [encodeMLKEMSeed, vec0PQSeed, FixedBytes.toList_ofListExact, List.take_append_drop]

private def vec0MsgSeed : Seed32 := FixedBytes.ofListExact vec0Msg (by decide)

private def vec0Coins (k : ℕ) (hk : k ≤ 4) (rho sigma : List Byte) : List Byte :=
  let ekBytes := (List.ofFn fun j : Fin k =>
    pack12Pair (nttList (fastCBD2 sigma ⟨k + j.val, by omega⟩))).flatten ++ rho
  let hEK := evalByteSpongeFast Keccak.shake256Layout 0x06 ekBytes 32
  (evalByteSpongeFast Keccak.sha3512Layout 0x06 (vec0Msg ++ hEK) 64).drop 32

private def vec0Core (k du : ℕ) (hk : k ≤ 4) (sigma coins : List Byte) : List ℕ :=
  let sList := List.ofFn fun j : Fin k => fastCBD2 sigma ⟨j.val, by omega⟩
  let eList := List.ofFn fun j : Fin k => fastCBD2 sigma ⟨k + j.val, by omega⟩
  let rList := List.ofFn fun j : Fin k => fastCBD2 coins ⟨j.val, by omega⟩
  let uList := List.ofFn fun j : Fin k =>
    compDecompList du (fastCBD2 coins ⟨k + j.val, by omega⟩)
  let e2p := fastCBD2 coins ⟨2 * k, by omega⟩
  let er := sumModZip (List.zipWith negMulFastZip eList rList)
  let us := sumModZip (List.zipWith negMulFastZip uList sList)
  addModZip (subModZip er us) e2p

private def vec0Rho768 : List Byte :=
  [0x18, 0x9c, 0xff, 0x20, 0xd8, 0xb1, 0x20, 0xe0, 0xb3, 0xe7, 0x24, 0x72,
   0xd1, 0xb0, 0x08, 0x68, 0x12, 0x20, 0x0f, 0xd3, 0x69, 0x8e, 0x23, 0xf0,
   0x6e, 0x4f, 0x4e, 0x08, 0xbb, 0xb5, 0x4c, 0xc2]

private def vec0Sigma768 : List Byte :=
  [0x01, 0xc5, 0x75, 0x43, 0xd5, 0xf3, 0x70, 0x44, 0x2a, 0xac, 0x5f, 0xce,
   0x4e, 0x4a, 0xa9, 0x22, 0x87, 0x86, 0xb8, 0xef, 0x90, 0xa6, 0xa2, 0x50,
   0x35, 0xa6, 0x4f, 0x48, 0x72, 0xb3, 0x1d, 0x46]

private def vec0Coins768 : List Byte :=
  [0x6a, 0x13, 0x85, 0xf7, 0x61, 0x15, 0x3d, 0xbf, 0x7f, 0x80, 0x09, 0xa0,
   0xa7, 0xb6, 0x2b, 0x77, 0xef, 0xeb, 0x4c, 0x9c, 0x49, 0xe4, 0xad, 0xc1,
   0x2d, 0x00, 0xc6, 0xff, 0x83, 0xea, 0xff, 0x49]

private def vec0Rho1024 : List Byte :=
  [0x7e, 0x26, 0x4d, 0x5e, 0x1d, 0xbb, 0xfe, 0x95, 0x61, 0xa5, 0x67, 0xd5,
   0xc9, 0x10, 0x36, 0x73, 0xb4, 0x46, 0xb3, 0xcc, 0xea, 0x6c, 0x5f, 0x7f,
   0x34, 0xf0, 0x93, 0x48, 0xa5, 0xd4, 0xa5, 0x8b]

private def vec0Sigma1024 : List Byte :=
  [0x69, 0xa9, 0x1f, 0xfb, 0xcf, 0x1d, 0x39, 0x96, 0x44, 0xa6, 0x79, 0xc3,
   0xbb, 0x20, 0x0d, 0xf5, 0x1e, 0xd2, 0xdd, 0xa1, 0x04, 0x0d, 0x3a, 0x88,
   0xd9, 0x41, 0xfe, 0x8e, 0x8d, 0x93, 0xee, 0xc4]

private def vec0Coins1024 : List Byte :=
  [0xe9, 0x3e, 0x35, 0x6b, 0x37, 0x24, 0x36, 0xf9, 0xa1, 0x95, 0xaf, 0xb2,
   0x3b, 0x3c, 0xa8, 0xce, 0x02, 0x63, 0xb2, 0x93, 0xeb, 0x9f, 0x8c, 0x5b,
   0xbe, 0xd8, 0x42, 0xc4, 0x07, 0x0c, 0xca, 0xc2]

private theorem vec0_768_g1_eq :
    evalByteSpongeFast Keccak.sha3512Layout 0x06 (vec0DkPQ.take 32 ++ [0x03]) 64 =
      vec0Rho768 ++ vec0Sigma768 := by
  decide +kernel

private theorem vec0_768_coins_eq :
    vec0Coins 3 (by omega) vec0Rho768 vec0Sigma768 = vec0Coins768 := by
  decide +kernel

private theorem vec0Core768_all_le :
    ((vec0Core 3 10 (by omega) vec0Sigma768 vec0Coins768).all fun x =>
      decide (x < 3329 ∧ min x (3329 - x) ≤ 726)) = true := by
  decide +kernel

private theorem vec0_1024_g1_eq :
    evalByteSpongeFast Keccak.sha3512Layout 0x06 (vec0DkPQ.take 32 ++ [0x04]) 64 =
      vec0Rho1024 ++ vec0Sigma1024 := by
  decide +kernel

private theorem vec0_1024_coins_eq :
    vec0Coins 4 (by omega) vec0Rho1024 vec0Sigma1024 = vec0Coins1024 := by
  decide +kernel

private theorem vec0Core1024_all_le :
    ((vec0Core 4 11 (by omega) vec0Sigma1024 vec0Coins1024).all fun x =>
      decide (x < 3329 ∧ min x (3329 - x) ≤ 778)) = true := by
  decide +kernel

private theorem decryptionNoise_le_of_coreNoise_list {k η₁ η₂ du dv T B : ℕ}
    (hTB : T + scalarCompressionAllowance ⟨256, 3329, k, η₁, η₂, du, dv⟩ ≤ B)
    (s e r e₁ : Fin k → Fin 256 → ZMod 3329) (e₂ : Fin 256 → ZMod 3329) (m : Fin 256 → Bool)
    (coreList : List ℕ) (hLen : coreList.length = 256)
    (hAll : (coreList.all fun x => decide (x < 3329 ∧ min x (3329 - x) ≤ T)) = true)
    (hEq : ∀ i : Fin 256,
      coreNoise ⟨256, 3329, k, η₁, η₂, du, dv⟩ 0 s e r e₁ e₂ i =
        ((coreList.getD i.val 0 : ℕ) : ZMod 3329)) (i : Fin 256) :
    (decryptionNoise ⟨256, 3329, k, η₁, η₂, du, dv⟩ 0 s e r e₁ e₂ m i).valMinAbs.natAbs ≤ B := by
  let P : Params := ⟨256, 3329, k, η₁, η₂, du, dv⟩
  have htri :
      (decryptionNoise P 0 s e r e₁ e₂ m i).valMinAbs.natAbs ≤
        (coreNoise P 0 s e r e₁ e₂ i).valMinAbs.natAbs + scalarCompressionAllowance P := by
    rw [congrFun (decryptionNoise_eq_coreNoise_add_scalarCompressionError P 0 s e r e₁ e₂ m) i]
    exact ((ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)).trans
      (Nat.add_le_add_left (scalarCompressionError_le P 0 s e r e₁ e₂ m i) _)
  have hi256 : i.val < coreList.length := by rw [hLen]; exact i.isLt
  have hmem := (List.all_eq_true.mp hAll) (coreList[i.val]'hi256) (List.getElem_mem hi256)
  obtain ⟨hlt, hmin⟩ := decide_eq_true_eq.mp hmem
  have hcore : (coreNoise P 0 s e r e₁ e₂ i).valMinAbs.natAbs ≤ T := by
    rw [hEq i, list_getD_eq_getElem _ _ hi256, natAbs_valMinAbs_of_lt_3329 hlt]
    exact hmin
  exact htri.trans ((Nat.add_le_add_right hcore _).trans hTB)

private theorem mlkem_vec0_noise_le {P : Params} (h : P.IsStandard)
    (hP : P = mlkem768 ∨ P = mlkem1024) {T : ℕ}
    (hTB : T + scalarCompressionAllowance P ≤ 830)
    (rhoLit sigmaLit coinsLit : List Byte) (hRhoLen : rhoLit.length = 32)
    (hG1Lit : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (vec0DkPQ.take 32 ++ [⟨P.k, by rcases hP with rfl | rfl <;> decide⟩]) 64 =
      rhoLit ++ sigmaLit)
    (hCoinsLit : vec0Coins P.k (by rcases hP with rfl | rfl <;> decide) rhoLit sigmaLit = coinsLit)
    (hAll : ((vec0Core P.k P.du (by rcases hP with rfl | rfl <;> decide) sigmaLit coinsLit).all
      fun x => decide (x < 3329 ∧ min x (3329 - x) ≤ T)) = true) :
    let O := fipsMLKEMByteOracles P h (zeroMat P)
    let (rho, sigma) := O.expandKeySeed vec0PQSeed.d
    let A := O.expandMatrix rho
    let (s, e) := O.expandKeyNoise sigma
    let ekPQ := (mlkemKeyGenInternal O vec0PQSeed).1
    let (_, coins) := O.deriveKeyCoins vec0MsgSeed (O.hashEK ekPQ)
    let (r, e1, e2) := O.expandEncNoise coins
    ∀ i, (decryptionNoise P A s e r e1 e2
      (seed32ToMsgBits h vec0MsgSeed) i).valMinAbs.natAbs ≤ 830 := by
  have hEqs : P.n = 256 ∧ P.q = 3329 ∧ P.η₁ = 2 ∧ P.η₂ = 2 ∧ P.k ≤ 4 := by
    rcases hP with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, by decide⟩
  cases P with | mk n q k η₁ η₂ du dv =>
  obtain ⟨rfl, rfl, rfl, rfl, hk⟩ := hEqs
  dsimp only at hk hG1Lit hCoinsLit hAll
  dsimp only
  set O := fipsMLKEMByteOracles ⟨256, 3329, k, 2, 2, du, dv⟩ h (zeroMat _)
  have hdList : vec0PQSeed.d.toList = vec0DkPQ.take 32 := FixedBytes.toList_ofListExact _ _
  have hmsgList : vec0MsgSeed.toList = vec0Msg := FixedBytes.toList_ofListExact _ _
  have hG1 := fipsMLKEMByteOracles_expandKeySeed ⟨256, 3329, k, 2, 2, du, dv⟩ h (zeroMat _)
    vec0PQSeed.d
  dsimp only at hG1
  rw [hdList, sha3512_eq_evalByteSpongeFast] at hG1
  set rho := (O.expandKeySeed vec0PQSeed.d).1
  set sigma := (O.expandKeySeed vec0PQSeed.d).2
  have hrho : rho.toList = rhoLit :=
    hG1.1.trans (by rw [hG1Lit, List.take_left' hRhoLen])
  have hsigma : sigma.toList = sigmaLit :=
    hG1.2.trans (by rw [hG1Lit, List.drop_left' hRhoLen])
  have hA0 : O.expandMatrix rho = 0 :=
    congrFun (fipsMLKEMByteOracles_expandMatrix _ h (zeroMat _)) rho
  have hKN := fipsMLKEMByteOracles_expandKeyNoise _ h (zeroMat _) sigma
  dsimp only at hKN
  have hsEq (j : Fin k) (l : Fin 256) :
      (O.expandKeyNoise sigma).1 j l =
        ((fastCBD2 sigmaLit ⟨j.val, by omega⟩).getD l.val 0 : ZMod 3329) := by
    rw [congrFun (congrFun (congrArg Prod.fst hKN) j) l]
    dsimp only
    rw [fastCBD2_eq_prf, hsigma]
  have heEq (j : Fin k) (l : Fin 256) :
      (O.expandKeyNoise sigma).2 j l =
        ((fastCBD2 sigmaLit ⟨k + j.val, by omega⟩).getD l.val 0 : ZMod 3329) := by
    rw [congrFun (congrFun (congrArg Prod.snd hKN) j) l]
    dsimp only
    rw [fastCBD2_eq_prf, hsigma]
  have hek : (mlkemKeyGenInternal O vec0PQSeed).1 =
      (List.ofFn fun j : Fin k =>
        pack12Pair (nttList (fastCBD2 sigmaLit ⟨k + j.val, by omega⟩))).flatten ++ rhoLit := by
    have hpk (j : Fin k) : nttPoly h ((moduleLWEKeyGen (O.expandMatrix rho)
        (O.expandKeyNoise sigma).1 (O.expandKeyNoise sigma).2).2 j) =
        fun l => ((nttList (fastCBD2 sigmaLit ⟨k + j.val, by omega⟩)).getD l.val 0 :
          ZMod 3329) := by
      funext l
      rw [nttPoly_eq_ntt h, getD_nttList]
      refine congrFun (congrArg ntt (funext fun x => ?_)) l
      simp only [moduleLWEKeyGen, hA0, Pi.add_apply]
      rw [show moduleSISMap (0 : Matrix (Fin k) (Fin k) (Fin 256 → ZMod 3329))
        (O.expandKeyNoise sigma).1 j x = 0 from congrFun (innerPoly_zero_left _) x, zero_add]
      exact heEq j x
    simp only [mlkemKeyGenInternal]
    rw [show (fun i => nttPoly h ((moduleLWEKeyGen (O.expandMatrix rho)
          (O.expandKeyNoise sigma).1 (O.expandKeyNoise sigma).2).2 i)) =
        (fun i l => ((nttList (fastCBD2 sigmaLit ⟨k + i.val, by
          have := i.isLt; dsimp only at this; omega⟩)).getD l.val 0 :
          ZMod 3329)) from funext hpk]
    rw [encodeEncapsKeyBytes_pack12 h _ (fun _ => length_nttList _)
      (fun _ _ _ => getD_nttList_lt _ _) rho, hrho]
  set coins := (O.deriveKeyCoins vec0MsgSeed (O.hashEK (mlkemKeyGenInternal O vec0PQSeed).1)).2
  have hcoins : coins.toList = coinsLit := by
    have hG2 := fipsMLKEMByteOracles_deriveKeyCoins ⟨256, 3329, k, 2, 2, du, dv⟩ h (zeroMat _)
      vec0MsgSeed (O.hashEK (mlkemKeyGenInternal O vec0PQSeed).1)
    have hHEK : (O.hashEK (mlkemKeyGenInternal O vec0PQSeed).1).toList =
        evalByteSpongeFast Keccak.shake256Layout 0x06
          ((List.ofFn fun j : Fin k =>
            pack12Pair (nttList (fastCBD2 sigmaLit ⟨k + j.val, by omega⟩))).flatten ++ rhoLit) 32 :=
      (congrArg FixedBytes.toList (fipsMLKEMByteOracles_hashEK _ h (zeroMat _) _)).trans
        (by rw [FixedBytes.toList_ofListExact, hek, sha3256_eq_evalByteSpongeFast])
    refine hG2.2.trans ?_
    rw [hmsgList, hHEK, sha3512_eq_evalByteSpongeFast]
    exact hCoinsLit
  have hEN := fipsMLKEMByteOracles_expandEncNoise _ h (zeroMat _) coins
  dsimp only at hEN
  have hrEq (j : Fin k) (l : Fin 256) :
      (O.expandEncNoise coins).1 j l =
        ((fastCBD2 coinsLit ⟨j.val, by omega⟩).getD l.val 0 : ZMod 3329) := by
    rw [congrFun (congrFun (congrArg Prod.fst hEN) j) l]
    dsimp only
    rw [fastCBD2_eq_prf, hcoins]
  have he1Eq (j : Fin k) (l : Fin 256) :
      (O.expandEncNoise coins).2.1 j l =
        ((fastCBD2 coinsLit ⟨k + j.val, by omega⟩).getD l.val 0 : ZMod 3329) := by
    rw [congrFun (congrFun (congrArg (fun p => p.2.1) hEN) j) l]
    dsimp only
    rw [fastCBD2_eq_prf, hcoins]
  have he2Eq (l : Fin 256) :
      (O.expandEncNoise coins).2.2 l =
        ((fastCBD2 coinsLit ⟨2 * k, by omega⟩).getD l.val 0 : ZMod 3329) := by
    rw [congrFun (congrArg (fun p => p.2.2) hEN) l]
    dsimp only
    rw [fastCBD2_eq_prf, hcoins]
  have hLenER : ∀ x ∈ List.zipWith negMulFastZip
      (List.ofFn fun j : Fin k => fastCBD2 sigmaLit ⟨k + j.val, by omega⟩)
      (List.ofFn fun j : Fin k => fastCBD2 coinsLit ⟨j.val, by omega⟩), x.length = 256 := by
    intro x hx
    rw [zipWith_ofFn] at hx
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
    exact length_negMulFastZip _ _
  have hLenUS : ∀ x ∈ List.zipWith negMulFastZip
      (List.ofFn fun j : Fin k => compDecompList du (fastCBD2 coinsLit ⟨k + j.val, by omega⟩))
      (List.ofFn fun j : Fin k => fastCBD2 sigmaLit ⟨j.val, by omega⟩), x.length = 256 := by
    intro x hx
    rw [zipWith_ofFn] at hx
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
    exact length_negMulFastZip _ _
  have hCoreLen : (vec0Core k du hk sigmaLit coinsLit).length = 256 :=
    length_addModZip (length_subModZip (length_sumModZip _ hLenER) (length_sumModZip _ hLenUS))
      (length_fastCBD2 _ _)
  rw [hA0]
  intro i
  refine decryptionNoise_le_of_coreNoise_list hTB _ _ _ _ _ _ (vec0Core k du hk sigmaLit coinsLit)
    hCoreLen hAll ?_ i
  intro l
  rw [coreNoise_zeroMat_eq]
  dsimp only [vec0Core]
  rw [getD_addModZip (length_subModZip (length_sumModZip _ hLenER) (length_sumModZip _ hLenUS))
      (length_fastCBD2 _ _),
    getD_subModZip (length_sumModZip _ hLenER) (length_sumModZip _ hLenUS),
    getD_sumModZip _ hLenER, getD_sumModZip _ hLenUS, zipWith_ofFn, zipWith_ofFn,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  simp only [Pi.add_apply, Pi.sub_apply, innerPoly, Finset.sum_apply, Function.comp_def, he2Eq l]
  refine congrArg (· + _) (congrArg₂ (· - ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [funext (heEq j), funext (hrEq j), ← negMulFastZip_eq _ _ (length_fastCBD2 _ _)
      (length_fastCBD2 _ _) (fun _ _ => getD_cbd2FromBytes_lt _ _)
      (fun _ _ => getD_cbd2FromBytes_lt _ _) l]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have huEq : decompressPoly 3329 du (compressPoly 3329 du ((O.expandEncNoise coins).2.1 j)) =
        fun x => ((compDecompList du (fastCBD2 coinsLit ⟨k + j.val, by omega⟩)).getD x.val 0 :
          ZMod 3329) := funext fun x => by
      simp only [decompressPoly_apply, compressPoly_apply, he1Eq j x]
      exact (getD_compDecompList du _ (length_fastCBD2 _ _) x).symm
    have huLen :
        (compDecompList du (fastCBD2 coinsLit ⟨k + j.val, by omega⟩)).length = 256 := by
      simp [compDecompList, length_fastCBD2]
    have huLt : ∀ x < 256,
        (compDecompList du (fastCBD2 coinsLit ⟨k + j.val, by omega⟩)).getD x 0 < 3329 :=
      fun x hx => by
        rw [list_getD_eq_getElem _ _ (by omega)]
        simp only [compDecompList, List.getElem_map]
        exact Nat.mod_lt _ (by decide)
    rw [huEq, funext (hsEq j), ← negMulFastZip_eq _ _ huLen (length_fastCBD2 _ _) huLt
      (fun _ _ => getD_cbd2FromBytes_lt _ _) l]

/-- Kernel-verified non-vacuity witness for `mlkem768P256KEM_decaps_encaps_of_noise_le` on pinned
`fipsMLKEMByteOracles` and official CFRG vector `[0]` (`vec0Seed`, `vec0Msg`, `p256RandT`,
`B = 830`). -/
theorem cfrg_mlkem768_p256_pointwise_correct :
    ∃ ekBytes ctBytes ssBytes : List Byte,
      (mlkem768P256KEM (zeroMat mlkem768)).deriveKeyPair vec0Seed = some (ekBytes, vec0Seed) ∧
      some (ctBytes, ssBytes) ∈
        (ProbComp.eval ((mlkem768P256KEM (zeroMat mlkem768)).encaps ekBytes)).support ∧
      (mlkem768P256KEM (zeroMat mlkem768)).decaps vec0Seed ctBytes = some ssBytes := by
  have hvec := cfrg_mlkem768_p256_vec0
  have hprg : mlkem768P256ExpandSeed vec0Seed = some (encodeMLKEMSeed vec0PQSeed, p256SeedT) := by
    rw [encodeMLKEMSeed_vec0PQSeed]
    exact hvec.1
  have hnoise := mlkem_vec0_noise_le mlkem768_isStandard (Or.inl rfl) (T := 726) (by decide)
    vec0Rho768 vec0Sigma768 vec0Coins768 (by decide) vec0_768_g1_eq vec0_768_coins_eq
    vec0Core768_all_le
  have hres := mlkem768P256KEM_decaps_encaps_of_noise_le (zeroMat mlkem768) hprg hvec.2.1
    vec0MsgSeed hvec.2.2.1 (B := 830) (by decide) hnoise
  exact ⟨_, _, hres.2.choose, hres.1, hres.2.choose_spec.1, hres.2.choose_spec.2⟩

/-- Kernel-verified non-vacuity witness for `mlkem768X25519KEM_decaps_encaps_of_noise_le` on pinned
`fipsMLKEMByteOracles` and official CFRG vector `[0]` (`vec0Seed`, `vec0Msg`, `x25519RandT`,
`B = 830`). -/
theorem cfrg_mlkem768_x25519_pointwise_correct :
    ∃ ekBytes ctBytes ssBytes : List Byte,
      (mlkem768X25519KEM (zeroMat mlkem768)).deriveKeyPair vec0Seed = some (ekBytes, vec0Seed) ∧
      some (ctBytes, ssBytes) ∈
        (ProbComp.eval ((mlkem768X25519KEM (zeroMat mlkem768)).encaps ekBytes)).support ∧
      (mlkem768X25519KEM (zeroMat mlkem768)).decaps vec0Seed ctBytes = some ssBytes := by
  have hvec := cfrg_mlkem768_x25519_vec0
  have hprg : mlkem768X25519ExpandSeed vec0Seed =
      some (encodeMLKEMSeed vec0PQSeed, x25519SeedT) := by
    rw [encodeMLKEMSeed_vec0PQSeed]
    exact hvec.1
  have hnoise := mlkem_vec0_noise_le mlkem768_isStandard (Or.inl rfl) (T := 726) (by decide)
    vec0Rho768 vec0Sigma768 vec0Coins768 (by decide) vec0_768_g1_eq vec0_768_coins_eq
    vec0Core768_all_le
  have hres := mlkem768X25519KEM_decaps_encaps_of_noise_le (zeroMat mlkem768) hprg hvec.2.1
    vec0MsgSeed hvec.2.2.1 (B := 830) (by decide) hnoise
  exact ⟨_, _, hres.2.choose, hres.1, hres.2.choose_spec.1, hres.2.choose_spec.2⟩

/-- Kernel-verified non-vacuity witness for `mlkem1024P384KEM_decaps_encaps_of_noise_le` on pinned
`fipsMLKEMByteOracles` and official CFRG vector `[0]` (`vec0Seed`, `vec0Msg`, `p384RandT`,
`B = 830`). -/
theorem cfrg_mlkem1024_p384_pointwise_correct :
    ∃ ekBytes ctBytes ssBytes : List Byte,
      (mlkem1024P384KEM (zeroMat mlkem1024)).deriveKeyPair vec0Seed = some (ekBytes, vec0Seed) ∧
      some (ctBytes, ssBytes) ∈
        (ProbComp.eval ((mlkem1024P384KEM (zeroMat mlkem1024)).encaps ekBytes)).support ∧
      (mlkem1024P384KEM (zeroMat mlkem1024)).decaps vec0Seed ctBytes = some ssBytes := by
  have hvec := cfrg_mlkem1024_p384_vec0
  have hprg : mlkem1024P384ExpandSeed vec0Seed =
      some (encodeMLKEMSeed vec0PQSeed, p384SeedT) := by
    rw [encodeMLKEMSeed_vec0PQSeed]
    exact hvec.1
  have hnoise := mlkem_vec0_noise_le mlkem1024_isStandard (Or.inr rfl) (T := 778) (by decide)
    vec0Rho1024 vec0Sigma1024 vec0Coins1024 (by decide) vec0_1024_g1_eq vec0_1024_coins_eq
    vec0Core1024_all_le
  have hres := mlkem1024P384KEM_decaps_encaps_of_noise_le (zeroMat mlkem1024) hprg hvec.2.1
    vec0MsgSeed hvec.2.2.1 (B := 830) (by decide) hnoise
  exact ⟨_, _, hres.2.choose, hres.1, hres.2.choose_spec.1, hres.2.choose_spec.2⟩

end PointwiseCorrectnessWitnesses

/-! ### 6. Full FIPS 203 NTT Wire Regression KATs (`matrixFromSeedPrefix 840`) -/

section NTTWireRegressionKATs

open Cslib.Crypto.MLKEM

private def fastSampleNTT (rho : List Byte) (row col : Byte) : List ℕ :=
  let a := sampleNTTPrefix (evalByteSpongeFast Keccak.shake128Layout 0x1f (rho ++ [col, row]) 840)
  a.take 256 ++ List.replicate (256 - a.length) 0

private theorem getD_fastSampleNTT_eq (rho : Seed32) (row col : Byte) (c : Fin 256) :
    (fastSampleNTT rho.toList row col).getD c.val 0 =
      (matrixAcceptedPrefix rho row col 840).getD c.val 0 := by
  have hin : (matrixXofInput rho row col).toList = rho.toList ++ [col, row] := by
    apply List.ext_getElem
    · simp only [FixedBytes.length_toList, List.length_append, List.length_cons, List.length_nil]
    · intro i hi1 _
      simp only [FixedBytes.length_toList] at hi1
      simp only [FixedBytes.toList, List.getElem_ofFn, matrixXofInput]
      by_cases h32 : i < 32
      · rw [List.getElem_append_left (by simp [h32]), List.getElem_ofFn]
        exact Fin.append_left rho _ ⟨i, h32⟩
      · rw [List.getElem_append_right (by simp; omega)]
        have h32' : i - 32 < 2 := by omega
        have happ : Fin.append rho (fun index : Fin 2 => if index.val = 0 then col else row)
            ⟨i, hi1⟩ = if (i - 32) = 0 then col else row := by
          have := Fin.append_right rho (fun index : Fin 2 => if index.val = 0 then col else row)
            ⟨i - 32, h32'⟩
          simpa only [Fin.natAdd, show 32 + (i - 32) = i by omega] using this
        rw [happ]
        simp only [List.length_ofFn]
        by_cases h0 : i - 32 = 0
        · simp [h0]
        · have h1 : i - 32 = 1 := by omega
          simp [h1]
  have hpref : sampleNTTPrefix (evalByteSpongeFast Keccak.shake128Layout 0x1f
        (rho.toList ++ [col, row]) 840) =
      matrixAcceptedPrefix rho row col 840 := by
    rw [matrixAcceptedPrefix, matrixXofBytes, hin, Keccak.shake128, Keccak.byteXof,
      byteSponge_eq_evalByteSpongeFast Keccak.shake128Layout [true, true, true, true] 0x1f _ _
        (by decide) (by decide) (by decide)]
  simp only [fastSampleNTT, hpref]
  set a := matrixAcceptedPrefix rho row col 840
  have hL : (a.take 256 ++ List.replicate (256 - a.length) 0).length = 256 := by
    simp only [List.length_append, List.length_take, List.length_replicate]
    omega
  rw [list_getD_eq_getElem _ _ (by rw [hL]; exact c.isLt)]
  by_cases hlt : c.val < a.length
  · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
      list_getD_eq_getElem _ _ hlt]
  · rw [List.getElem_append_right (by simp only [List.length_take]; omega), List.getElem_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem nttPoly_matrixFromSeedPrefix {P : Params} (h : P.IsStandard) (rho : Seed32)
    (i j : Fin P.k) (c : Fin 256) :
    nttPoly h (matrixFromSeedPrefix 840 P h rho i j) (c.cast h.bounds.1.symm) =
      ((fastSampleNTT rho.toList
        ⟨i.val, by rcases h with rfl | rfl | rfl <;> exact lt_trans i.isLt (by decide)⟩
        ⟨j.val, by rcases h with rfl | rfl | rfl <;> exact lt_trans j.isLt (by decide)⟩).getD
        c.val 0 : ZMod P.q) := by
  simp only [matrixFromSeedPrefix, nttPoly_invNttPoly, Fin.val_cast]
  rw [getD_fastSampleNTT_eq]

private theorem ntt_innerPoly_eq_sumModZip {k : ℕ} (a b : Fin k → Fin 256 → ZMod 3329)
    (aHat bHat : Fin k → List ℕ)
    (ha : ∀ j c, ntt (a j) c = ((aHat j).getD c.val 0 : ZMod 3329))
    (hb : ∀ j c, ntt (b j) c = ((bHat j).getD c.val 0 : ZMod 3329)) (c : Fin 256) :
    ntt (innerPoly a b) c =
      ((sumModZip (List.ofFn fun j => mulNTTsList (aHat j) (bHat j))).getD c.val 0 :
        ZMod 3329) := by
  have hmulL : ∀ x ∈ List.ofFn (fun j => mulNTTsList (aHat j) (bHat j)), x.length = 256 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact length_mulNTTsList _ _
  rw [getD_sumModZip _ hmulL c, List.map_ofFn, List.sum_ofFn, innerPoly]
  rw [ntt_sum (s := Finset.univ) (f := fun j => negacyclicMul (a j) (b j)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, getD_mulNTTsList (aHat j) (bHat j) c, ntt_negacyclicMul]
  exact congrFun (congrArg₂ mulNTTs (funext (ha j)) (funext (hb j))) c

private theorem innerPoly_eq_invNttList {k : ℕ} (a b : Fin k → Fin 256 → ZMod 3329)
    (aHat bHat : Fin k → List ℕ)
    (ha : ∀ j c, ntt (a j) c = ((aHat j).getD c.val 0 : ZMod 3329))
    (hb : ∀ j c, ntt (b j) c = ((bHat j).getD c.val 0 : ZMod 3329)) (c : Fin 256) :
    innerPoly a b c =
      ((invNttList (sumModZip (List.ofFn fun j => mulNTTsList (aHat j) (bHat j)))).getD c.val 0 :
        ZMod 3329) := by
  rw [getD_invNttList _ c, ← congrFun (invNtt_ntt (innerPoly a b)) c]
  exact congrFun (congrArg invNtt (funext (ntt_innerPoly_eq_sumModZip a b aHat bHat ha hb))) c

private def cbd3Bits6 (x : ℕ) : ℕ :=
  (3329 + (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) -
    ((x / 8) % 2) - ((x / 16) % 2) - ((x / 32) % 2)) % 3329

private def cbdFromBytes : ℕ → List Byte → List ℕ
  | 3, b0 :: b1 :: b2 :: bs =>
    cbd3Bits6 (b0.val % 64) ::
    cbd3Bits6 (b0.val / 64 + 4 * (b1.val % 16)) ::
    cbd3Bits6 (b1.val / 16 + 16 * (b2.val % 4)) ::
    cbd3Bits6 (b2.val / 4) ::
    cbdFromBytes 3 bs
  | 3, _ => []
  | _, bs => cbd2FromBytes bs

private theorem length_cbd3FromBytes : ∀ (bs : List Byte), bs.length % 3 = 0 →
    (cbdFromBytes 3 bs).length = 4 * (bs.length / 3)
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | _ :: _ :: _ :: bs, h => by
    simp only [cbdFromBytes, List.length_cons]
    have h3 : bs.length % 3 = 0 := by simp at h; omega
    rw [length_cbd3FromBytes bs h3]
    omega

private theorem getD_cbd3FromBytes_eq : ∀ (bs : List Byte) (i : ℕ)
    (hi : 3 * (i / 4) + 2 < bs.length),
    (cbdFromBytes 3 bs).getD i 0 =
      let g := i / 4
      let b0 := (bs[3 * g]'(by omega)).val
      let b1 := (bs[3 * g + 1]'(by omega)).val
      let b2 := (bs[3 * g + 2]'(by omega)).val
      match i % 4 with
      | 0 => cbd3Bits6 (b0 % 64)
      | 1 => cbd3Bits6 (b0 / 64 + 4 * (b1 % 16))
      | 2 => cbd3Bits6 (b1 / 16 + 16 * (b2 % 4))
      | _ => cbd3Bits6 (b2 / 4)
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | [_, _], _, hi => by simp at hi
  | b0 :: b1 :: b2 :: bs, i, hi => by
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | k + 4 =>
      have hk : 3 * (k / 4) + 2 < bs.length := by simp only [List.length_cons] at hi; omega
      have ih := getD_cbd3FromBytes_eq bs k hk
      simp only [cbdFromBytes, List.getD_cons_succ]
      rw [ih]
      have hmod : (k + 4) % 4 = k % 4 := by omega
      have hidx0 : 3 * ((k + 4) / 4) = 3 * (k / 4) + 3 := by omega
      simp only [hmod, hidx0, List.getElem_cons_succ]

private theorem cbd3_six_bits (b0 b1 b2 b3 b4 b5 : Bool) :
    (cbdValue 3 [b0, b1, b2, b3, b4, b5] % (3329 : ℤ)).toNat =
      cbd3Bits6 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat) := by
  revert b0 b1 b2 b3 b4 b5
  decide +kernel

private theorem byteBitsLE_getD_eq (b : Byte) (k : ℕ) (hk : k < 8) :
    (Keccak.byteBitsLE b).getD k false = b.val.testBit k := by
  revert b k
  decide +kernel

private theorem cbd3_bit_pack (b0 b1 b2 : Byte) (m : Fin 4) :
    let bits (r : ℕ) := (Keccak.bytesToBitsLE [b0, b1, b2]).getD (6 * m.val + r) false
    (bits 0).toNat + 2 * (bits 1).toNat + 4 * (bits 2).toNat + 8 * (bits 3).toNat +
      16 * (bits 4).toNat + 32 * (bits 5).toNat =
      match m.val with
      | 0 => b0.val % 64
      | 1 => b0.val / 64 + 4 * (b1.val % 16)
      | 2 => b1.val / 16 + 16 * (b2.val % 4)
      | _ => b2.val / 4 := by
  have hmod2 (n : ℕ) : (decide (n % 2 = 1)).toNat = n % 2 := by
    by_cases h : n % 2 = 1
    · rw [h]
      rfl
    · have h0 : n % 2 = 0 := by omega
      rw [h0]
      rfl
  have hbit (r : ℕ) (hr : r < 6) :
      (Keccak.bytesToBitsLE [b0, b1, b2]).getD (6 * m.val + r) false =
        ([b0, b1, b2][(6 * m.val + r) / 8]'(by simp; omega)).val.testBit ((6 * m.val + r) % 8) := by
    rw [getD_bytesToBitsLE [b0, b1, b2] (6 * m.val + r) (by simp; omega),
      byteBitsLE_getD_eq _ _ (Nat.mod_lt _ (by decide))]
  have h0 := b0.isLt
  have h1 := b1.isLt
  have h2 := b2.isLt
  fin_cases m <;>
    (dsimp only; rw [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide),
      hbit 3 (by decide), hbit 4 (by decide), hbit 5 (by decide)];
     simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reduceMul, Nat.reduceAdd,
       Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, List.getElem_cons_zero,
       List.getElem_cons_succ, hmod2]; omega)

private theorem getElem_triple {α : Type*} (bs : List α) {base q : ℕ}
    (hb : base + 2 < bs.length) (hq : q < 3) :
    ([bs[base]'(by omega), bs[base + 1]'(by omega), bs[base + 2]'(by omega)][q]'(by simp; omega)) =
      bs[base + q]'(by omega) := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem cbdResidues_eq_cbd3FromBytes (bs : List Byte) (hlen : bs.length = 192) :
    cbdResidues 256 3329 3 (Keccak.bytesToBitsLE bs) = cbdFromBytes 3 bs := by
  apply List.ext_getElem
  · simp only [cbdResidues, BitString.listRows, List.length_map, List.length_range,
      length_cbd3FromBytes bs (by omega), hlen]
  · intro i hi1 hi2
    have hi : i < 256 := by
      simpa only [cbdResidues, BitString.listRows, List.length_map, List.length_range] using hi1
    have hrow : BitString.listRow 6 i (Keccak.bytesToBitsLE bs) =
        let g := i / 4
        let t := [bs[3 * g]'(by omega), bs[3 * g + 1]'(by omega), bs[3 * g + 2]'(by omega)]
        let m := i % 4
        [0, 1, 2, 3, 4, 5].map fun r => (Keccak.bytesToBitsLE t).getD (6 * m + r) false := by
      apply List.ext_getElem
      · simp [BitString.length_listRow]
      · intro r hr1 _
        have hr : r < 6 := by simpa [BitString.length_listRow] using hr1
        have hdrop : r < ((Keccak.bytesToBitsLE bs).drop (i * 6)).length := by
          rw [List.length_drop, Keccak.length_bytesToBitsLE]; omega
        simp only [BitString.listRow, List.getElem_take, List.getElem_append_left hdrop,
          List.getElem_drop, List.getElem_map]
        have hidx : [0, 1, 2, 3, 4, 5][r]'(by simp; omega) = r := by
          match r, hr with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
        rw [← list_getD_eq_getElem _ false (by rw [Keccak.length_bytesToBitsLE]; omega),
          getD_bytesToBitsLE bs (i * 6 + r) (by omega), hidx,
          getD_bytesToBitsLE _ (6 * (i % 4) + r) (by simp; omega)]
        have hdiv : (i * 6 + r) / 8 = 3 * (i / 4) + (6 * (i % 4) + r) / 8 := by omega
        have hmod : (i * 6 + r) % 8 = (6 * (i % 4) + r) % 8 := by omega
        have hget := getElem_triple bs (base := 3 * (i / 4)) (q := (6 * (i % 4) + r) / 8)
          (by omega) (by omega)
        simp only [hdiv, hmod, hget]
    have h1 : (cbdResidues 256 3329 3 (Keccak.bytesToBitsLE bs))[i]'hi1 =
        (cbdValue 3 (BitString.listRow 6 i (Keccak.bytesToBitsLE bs)) % (3329 : ℤ)).toNat := by
      simp only [cbdResidues, BitString.listRows, List.getElem_map, List.getElem_range]
      rfl
    rw [h1, hrow, ← list_getD_eq_getElem _ 0 hi2, getD_cbd3FromBytes_eq bs i (by omega)]
    simp only [List.map_cons, List.map_nil]
    rw [cbd3_six_bits, cbd3_bit_pack _ _ _ ⟨i % 4, Nat.mod_lt _ (by decide)⟩]
    dsimp only
    have hm4 : i % 4 < 4 := Nat.mod_lt _ (by decide)
    match i % 4, hm4 with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def fastCBD3 (seed : List Byte) (ctr : Byte) : List ℕ :=
  cbdFromBytes 3 (evalByteSpongeFast Keccak.shake256Layout 0x1f (seed ++ [ctr]) 192)

private theorem length_fastCBD3 (seed : List Byte) (ctr : Byte) :
    (fastCBD3 seed ctr).length = 256 := by
  have hlen : (evalByteSpongeFast Keccak.shake256Layout 0x1f (seed ++ [ctr]) 192).length = 192 := by
    rw [← shake256_eq_evalByteSpongeFast, Keccak.length_shake256]
  rw [fastCBD3, length_cbd3FromBytes _ (by omega), hlen]

private theorem fastCBD3_eq_prf (seed : Seed32) (ctr : Byte) :
    cbdResidues 256 3329 3 (Keccak.bytesToBitsLE (prf ⟨3, by decide⟩ seed ctr)) =
      fastCBD3 seed.toList ctr := by
  have hin : (prfInput seed ctr).toList = seed.toList ++ [ctr] := by
    apply List.ext_getElem
    · simp only [FixedBytes.length_toList, List.length_append, List.length_cons, List.length_nil]
    · intro i hi1 _
      simp only [FixedBytes.length_toList] at hi1
      simp only [FixedBytes.toList, List.getElem_ofFn, prfInput]
      by_cases h32 : i < 32
      · rw [List.getElem_append_left (by simp [h32]), List.getElem_ofFn]
        exact Fin.append_left seed _ ⟨i, h32⟩
      · obtain rfl : i = 32 := by omega
        rw [List.getElem_append_right (by simp)]
        exact Fin.append_right seed _ ⟨0, by decide⟩
  have hprf : prf ⟨3, by decide⟩ seed ctr =
      evalByteSpongeFast Keccak.shake256Layout 0x1f (seed.toList ++ [ctr]) 192 := by
    rw [prf, hin, shake256_eq_evalByteSpongeFast]
    rfl
  rw [hprf]
  exact cbdResidues_eq_cbd3FromBytes _
    (by rw [← shake256_eq_evalByteSpongeFast]; exact Keccak.length_shake256 _ _)

private def fastNoise (eta : ℕ) (seed : List Byte) (ctr : Byte) : List ℕ :=
  if eta = 3 then fastCBD3 seed ctr else fastCBD2 seed ctr

private theorem length_fastNoise (eta : ℕ) (seed : List Byte) (ctr : Byte) :
    (fastNoise eta seed ctr).length = 256 := by
  unfold fastNoise
  split_ifs
  · exact length_fastCBD3 _ _
  · exact length_fastCBD2 _ _

private theorem fastNoise_eq_prf {eta : ℕ} (heta : eta = 2 ∨ eta = 3) (seed : Seed32) (ctr : Byte) :
    cbdResidues 256 3329 eta (Keccak.bytesToBitsLE (prf ⟨eta, heta⟩ seed ctr)) =
      fastNoise eta seed.toList ctr := by
  rcases heta with rfl | rfl
  · simpa only [fastNoise, show ¬ (2 = 3) by decide, ↓reduceIte] using fastCBD2_eq_prf seed ctr
  · simpa only [fastNoise, ↓reduceIte] using fastCBD3_eq_prf seed ctr

private def packBitsLE (d : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, shift, acc => packBitsLE d cs (shift + d) (acc + (c % 2 ^ d) <<< shift)

private def packWidthBytes (d : ℕ) (cs : List ℕ) : List Byte :=
  natToBytesLE (32 * d) (packBitsLE d cs 0 0)

private theorem getElem_natToBytesLE : ∀ (n x r : ℕ) (hr : r < n),
    ((natToBytesLE n x)[r]'(by rw [length_natToBytesLE]; exact hr)).val = (x / 256 ^ r) % 256
  | 0, _, _, hr => by omega
  | _ + 1, _, 0, _ => by simp only [natToBytesLE, List.getElem_cons_zero, pow_zero, Nat.div_one]
  | n + 1, x, r + 1, hr => by
    simp only [natToBytesLE, List.getElem_cons_succ,
      getElem_natToBytesLE n (x / 256) r (by omega), Nat.div_div_eq_div_mul, pow_succ']

private theorem testBit_packBitsLE {d : ℕ} (hd : 0 < d) :
    ∀ (cs : List ℕ) (shift acc k : ℕ), acc < 2 ^ shift →
      (packBitsLE d cs shift acc).testBit k =
        if k < shift then acc.testBit k
        else if k < shift + cs.length * d then
          ((cs.getD ((k - shift) / d) 0) % 2 ^ d).testBit ((k - shift) % d)
        else false
  | [], shift, acc, k, hacc => by
    simp only [packBitsLE, List.length_nil, Nat.zero_mul, Nat.add_zero]
    by_cases hk : k < shift
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      exact Nat.testBit_lt_two_pow (hacc.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  | c :: cs, shift, acc, k, hacc => by
    have hlt : acc + (c % 2 ^ d) <<< shift < 2 ^ (shift + d) := by
      rw [Nat.shiftLeft_eq, pow_add, Nat.mul_comm (2 ^ shift)]
      have h1 := Nat.mod_lt c (Nat.two_pow_pos d)
      nlinarith
    rw [packBitsLE, testBit_packBitsLE hd cs (shift + d) _ k hlt]
    have hadd : (acc + (c % 2 ^ d) <<< shift).testBit k =
        if k < shift then acc.testBit k else (c % 2 ^ d).testBit (k - shift) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ shift), Nat.add_comm,
        Nat.testBit_two_pow_mul_add _ hacc]
    by_cases hk1 : k < shift
    · have hk2 : k < shift + d := by omega
      simp only [hk1, hk2, ↓reduceIte, hadd]
    · by_cases hk2 : k < shift + d
      · have hlen : k < shift + (c :: cs).length * d := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        have hdiv : (k - shift) / d = 0 := Nat.div_eq_of_lt (by omega)
        have hmod : (k - shift) % d = k - shift := Nat.mod_eq_of_lt (by omega)
        simp only [hk1, hk2, hlen, ↓reduceIte, hadd, hdiv, hmod, List.getD_cons_zero]
      · have hlen : (k < shift + d + cs.length * d) ↔ (k < shift + (c :: cs).length * d) := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        simp only [hk1, hk2, ↓reduceIte, hlen]
        split_ifs with hlt2
        · have hdiv : (k - shift) / d = (k - (shift + d)) / d + 1 := by
            have heq : k - shift = (k - (shift + d)) + d := by omega
            rw [heq, Nat.add_div_right _ hd]
          have hmod : (k - shift) % d = (k - (shift + d)) % d := by
            have heq : k - shift = (k - (shift + d)) + d := by omega
            rw [heq, Nat.add_mod_right]
          simp only [hdiv, hmod, List.getD_cons_succ]
        · rfl

private theorem byteEncode_eq_packWidthBytes (dw : CodecWidth) (hdw : dw.val ≤ 11) (cs : List ℕ)
    (hLen : cs.length = 256) :
    (byteEncode dw fun i => (cs.getD i.val 0 : ZMod (codecModulus dw))).toList =
      packWidthBytes dw.val cs := by
  have hmod : codecModulus dw = 2 ^ dw.val := codecModulus_eq_two_pow hdw
  apply List.ext_getElem
  · simp only [FixedBytes.length_toList, packWidthBytes, length_natToBytesLE]
  · intro r hr1 hr2
    have hr : r < 32 * dw.val := by simpa only [FixedBytes.length_toList] using hr1
    apply Fin.ext
    rw [show ((packWidthBytes dw.val cs)[r]'hr2).val =
      ((natToBytesLE (32 * dw.val) (packBitsLE dw.val cs 0 0))[r]'(by
        rw [length_natToBytesLE]; exact hr)).val from rfl,
      getElem_natToBytesLE _ _ _ hr]
    simp only [FixedBytes.toList, List.getElem_ofFn, byteEncode, BitString.packWords]
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 8
    · rw [Nat.testBit_ofBits_lt _ _ hb, show (256 : ℕ) = 2 ^ 8 by decide,
        Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
        ← pow_mul, Nat.testBit_div_two_pow,
        testBit_packBitsLE dw.pos cs 0 0 (b + 8 * r) (by decide)]
      have hlt : b + 8 * r < 0 + cs.length * dw.val := by rw [hLen]; omega
      simp only [Nat.not_lt_zero, ↓reduceIte, hlt, Nat.sub_zero]
      have hcomm : b + 8 * r = r * 8 + b := by omega
      have hidx : (r * 8 + b) / dw.val < 256 :=
        (Nat.div_lt_iff_lt_mul dw.pos).mpr (by omega)
      rw [hcomm, ZMod.val_natCast, hmod, show (2 ^ 8 : ℕ) = 256 by decide, Nat.mod_eq_of_lt hidx]
    · rw [Nat.testBit_ofBits_ge _ _ (by omega), show (256 : ℕ) = 2 ^ 8 by decide,
        Nat.testBit_mod_two_pow, decide_eq_false hb, Bool.false_and]

private theorem byteEncodeVector_eq_flatten_packWidthBytes (dw : CodecWidth) (hdw : dw.val ≤ 11)
    {k : ℕ} (uList : Fin k → List ℕ) (hLen : ∀ i, (uList i).length = 256) :
    (byteEncodeVector dw k fun i j => ((uList i).getD j.val 0 : ZMod (codecModulus dw))).toList =
      (List.ofFn fun i : Fin k => packWidthBytes dw.val (uList i)).flatten := by
  set chunk := 32 * dw.val
  have hChunkPos : 0 < chunk := Nat.mul_pos (by decide) dw.pos
  have hAll : ∀ x ∈ List.ofFn (fun i : Fin k => packWidthBytes dw.val (uList i)),
      x.length = chunk := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact length_natToBytesLE chunk _
  have hFlatLen : (List.ofFn fun i : Fin k => packWidthBytes dw.val (uList i)).flatten.length =
      k * chunk := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, packWidthBytes, length_natToBytesLE, List.sum_ofFn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, chunk]
  apply List.ext_getElem
  · rw [FixedBytes.length_toList, hFlatLen]
  · intro r hr1 hr2
    have hr : r < k * chunk := by simpa only [FixedBytes.length_toList] using hr1
    have hq : r / chunk < k := (Nat.div_lt_iff_lt_mul hChunkPos).mpr hr
    have hm : r % chunk < chunk := Nat.mod_lt r hChunkPos
    have hsplit : (r / chunk) * chunk + r % chunk = r := by
      have hdm := Nat.div_add_mod r chunk
      rw [Nat.mul_comm] at hdm
      exact hdm
    have hpair : finProdFinEquiv.symm (⟨r, hr⟩ : Fin (k * chunk)) =
        (⟨r / chunk, hq⟩, ⟨r % chunk, hm⟩) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      symm
      change r % chunk + chunk * (r / chunk) = r
      linarith [Nat.div_add_mod r chunk]
    have hget := getElem_flatten_chunk chunk
      (List.ofFn fun i : Fin k => packWidthBytes dw.val (uList i))
      hAll (r / chunk) (r % chunk) (by simp only [List.length_ofFn]; exact hq) hm (by rwa [hsplit])
    simp only [FixedBytes.toList, List.getElem_ofFn, byteEncodeVector, hpair]
    have hBE := congrArg (fun l => l[r % chunk]?) (byteEncode_eq_packWidthBytes dw hdw
      (uList ⟨r / chunk, hq⟩) (hLen ⟨r / chunk, hq⟩))
    have hm' : r % chunk < 32 * dw.val := hm
    have hPLen : r % chunk < (packWidthBytes dw.val (uList ⟨r / chunk, hq⟩)).length := by
      rw [packWidthBytes, length_natToBytesLE]; exact hm'
    simp only [FixedBytes.toList, List.getElem?_ofFn, hm', ↓reduceDIte,
      List.getElem?_eq_getElem hPLen, Option.some.injEq] at hBE
    rw [hBE]
    simpa only [hsplit, List.getElem_ofFn] using hget.symm

private theorem encodeCiphertextBytes_packWidth {P : Params} (h : P.IsStandard)
    {duW dvW : CodecWidth} (hdu : duW.val = P.du) (hdv : dvW.val = P.dv)
    (hduLe : duW.val ≤ 11) (hdvLe : dvW.val ≤ 11)
    (uList : Fin P.k → List ℕ) (vList : List ℕ)
    (huLen : ∀ i, (uList i).length = 256) (hvLen : vList.length = 256) :
    encodeCiphertextBytes h
        (fun i c => ((uList i).getD c.val 0 : ZMod (2 ^ P.du)),
         fun c => (vList.getD c.val 0 : ZMod (2 ^ P.dv))) =
      (List.ofFn fun i : Fin P.k => packWidthBytes P.du (uList i)).flatten ++
        packWidthBytes P.dv vList := by
  rw [encodeCiphertextBytes, toList_byteEncodeCiphertext h hdu hdv]
  have hmodU : codecModulus duW = 2 ^ P.du := by rw [codecModulus_eq_two_pow hduLe, hdu]
  have hmodV : codecModulus dvW = 2 ^ P.dv := by rw [codecModulus_eq_two_pow hdvLe, hdv]
  have hcastU (i : Fin P.k) (j : Fin 256) :
      ((((uList i).getD (j.cast h.bounds.1.symm).val 0 : ZMod (2 ^ P.du)).val) :
        ZMod (codecModulus duW)) = ((uList i).getD j.val 0 : ZMod (codecModulus duW)) := by
    rw [Fin.val_cast, ZMod.val_natCast, ← hmodU, ZMod.natCast_mod]
  have hcastV (j : Fin 256) :
      (((vList.getD (j.cast h.bounds.1.symm).val 0 : ZMod (2 ^ P.dv)).val) :
        ZMod (codecModulus dvW)) = (vList.getD j.val 0 : ZMod (codecModulus dvW)) := by
    rw [Fin.val_cast, ZMod.val_natCast, ← hmodV, ZMod.natCast_mod]
  simp only [hcastU, hcastV]
  rw [byteEncodeVector_eq_flatten_packWidthBytes duW hduLe uList huLen,
    byteEncode_eq_packWidthBytes dvW hdvLe vList hvLen, hdu, hdv]

private theorem length_zipWith3 {α β γ δ : Type*} (f : α → β → γ → δ) :
    ∀ (as : List α) (bs : List β) (cs : List γ),
      (List.zipWith3 f as bs cs).length = min as.length (min bs.length cs.length)
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp only [List.zipWith3, List.length_nil, Nat.zero_min, Nat.min_zero]
  | _ :: _, _ :: _, [] => by simp only [List.zipWith3, List.length_nil, Nat.min_zero]
  | _ :: as, _ :: bs, _ :: cs => by
    simp only [List.zipWith3, List.length_cons, length_zipWith3 f as bs cs]
    omega

private theorem getD_zipWith3 {α β γ δ : Type*} (f : α → β → γ → δ) (da : α) (db : β) (dc : γ)
    (dd : δ) : ∀ (as : List α) (bs : List β) (cs : List γ) (i : ℕ),
      i < as.length → i < bs.length → i < cs.length →
      (List.zipWith3 f as bs cs).getD i dd = f (as.getD i da) (bs.getD i db) (cs.getD i dc)
  | [], _, _, _, ha, _, _ => by simp at ha
  | _ :: _, [], _, _, _, hb, _ => by simp at hb
  | _ :: _, _ :: _, [], _, _, _, hc => by simp at hc
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: as, _ :: bs, _ :: cs, i + 1, ha, hb, hc => by
    simp only [List.zipWith3, List.getD_cons_succ]
    exact getD_zipWith3 f da db dc dd as bs cs i (by simp at ha; omega) (by simp at hb; omega)
      (by simp at hc; omega)

private def fastKeyGenRow (k eta1 : ℕ) (hk : k ≤ 4) (rho sigma : List Byte) (i : Fin k) : List ℕ :=
  let rowSum := sumModZip (List.ofFn fun j : Fin k =>
    mulNTTsList (fastSampleNTT rho ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
      (nttList (fastNoise eta1 sigma ⟨j.val, by omega⟩)))
  addModZip rowSum (nttList (fastNoise eta1 sigma ⟨k + i.val, by omega⟩))

private theorem length_fastKeyGenRow (k eta1 : ℕ) (hk : k ≤ 4) (rho sigma : List Byte)
    (i : Fin k) : (fastKeyGenRow k eta1 hk rho sigma i).length = 256 := by
  refine length_addModZip (length_sumModZip _ fun x hx => ?_) (length_nttList _)
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
  exact length_mulNTTsList _ _

private theorem getD_fastKeyGenRow_lt (k eta1 : ℕ) (hk : k ≤ 4) (rho sigma : List Byte)
    (i : Fin k) (c : ℕ) (hc : c < 256) :
    (fastKeyGenRow k eta1 hk rho sigma i).getD c 0 < 3329 := by
  have hLen := length_fastKeyGenRow k eta1 hk rho sigma i
  rw [list_getD_eq_getElem _ _ (by omega)]
  simp only [fastKeyGenRow, addModZip, List.getElem_zipWith]
  exact Nat.mod_lt _ (by decide)

private def unpackWidthFast : ℕ → List Byte → List ℕ
  | 4, b :: bs => (b.val % 16) :: (b.val / 16) :: unpackWidthFast 4 bs
  | 5, b0 :: b1 :: b2 :: b3 :: b4 :: bs =>
    let x := b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * b4.val)))
    (x % 32) :: ((x >>> 5) % 32) :: ((x >>> 10) % 32) :: ((x >>> 15) % 32) ::
      ((x >>> 20) % 32) :: ((x >>> 25) % 32) :: ((x >>> 30) % 32) :: (x >>> 35) ::
      unpackWidthFast 5 bs
  | 10, b0 :: b1 :: b2 :: b3 :: b4 :: bs =>
    let x := b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * b4.val)))
    (x % 1024) :: ((x >>> 10) % 1024) :: ((x >>> 20) % 1024) :: (x >>> 30) ::
      unpackWidthFast 10 bs
  | 11, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: bs =>
    let x := b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * (b4.val +
      256 * (b5.val + 256 * (b6.val + 256 * (b7.val + 256 * (b8.val + 256 * (b9.val +
      256 * b10.val)))))))))
    (x % 2048) :: ((x >>> 11) % 2048) :: ((x >>> 22) % 2048) :: ((x >>> 33) % 2048) ::
      ((x >>> 44) % 2048) :: ((x >>> 55) % 2048) :: ((x >>> 66) % 2048) :: (x >>> 77) ::
      unpackWidthFast 11 bs
  | 12, b0 :: b1 :: b2 :: rest =>
    (b0.val + 256 * (b1.val % 16)) :: (b1.val / 16 + 16 * b2.val) :: unpackWidthFast 12 rest
  | _, _ => []

private def decodeEkPolys (k : ℕ) (ekBytes : List Byte) : Fin k → List ℕ := fun i =>
  unpackWidthFast 12 ((ekBytes.drop (i.val * 384)).take 384)

private def compressNat (d x : ℕ) : ℕ :=
  roundDiv (2 ^ d * (x % 3329)) 3329 % 2 ^ d

private def decompressNat (d y : ℕ) : ℕ :=
  roundDiv (3329 * (y % 2 ^ d)) (2 ^ d) % 3329

private def fastEncapsU (k eta1 eta2 du : ℕ) (hk : k ≤ 4) (rho rSeed : List Byte) (i : Fin k) :
    List ℕ :=
  let colSum := sumModZip (List.ofFn fun j : Fin k =>
    mulNTTsList (fastSampleNTT rho ⟨j.val, by omega⟩ ⟨i.val, by omega⟩)
      (nttList (fastNoise eta1 rSeed ⟨j.val, by omega⟩)))
  (addModZip (invNttList colSum) (fastNoise eta2 rSeed ⟨k + i.val, by omega⟩)).map (compressNat du)

private theorem length_fastEncapsU (k eta1 eta2 du : ℕ) (hk : k ≤ 4) (rho rSeed : List Byte)
    (i : Fin k) : (fastEncapsU k eta1 eta2 du hk rho rSeed i).length = 256 := by
  simp only [fastEncapsU, List.length_map,
    length_addModZip (length_invNttList _) (length_fastNoise _ _ _)]

private def fastEncapsV (k eta1 eta2 dv : ℕ) (hk : k ≤ 4) (rSeed mBytes : List Byte)
    (tHat : Fin k → List ℕ) : List ℕ :=
  let vInner := invNttList (sumModZip (List.ofFn fun j : Fin k =>
    mulNTTsList (tHat j) (nttList (fastNoise eta1 rSeed ⟨j.val, by omega⟩))))
  let e2 := fastNoise eta2 rSeed ⟨2 * k, by omega⟩
  List.zipWith3 (fun x y b => compressNat dv ((x + y + if b then 1665 else 0) % 3329))
    vInner e2 (Keccak.bytesToBitsLE mBytes)

private theorem length_fastEncapsV (k eta1 eta2 dv : ℕ) (hk : k ≤ 4) (rSeed mBytes : List Byte)
    (hm : mBytes.length = 32) (tHat : Fin k → List ℕ) :
    (fastEncapsV k eta1 eta2 dv hk rSeed mBytes tHat).length = 256 := by
  simp only [fastEncapsV, length_zipWith3, length_invNttList, length_fastNoise,
    Keccak.length_bytesToBitsLE, hm, min_self]

private def bumpHeadMod (dv : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => ((x + 1) % 2 ^ dv) :: xs

private def fastDecryptBits (k eta1 du dv : ℕ) (hk : k ≤ 4) (sigma : List Byte)
    (uLists : Fin k → List ℕ) (vList : List ℕ) : List Bool :=
  let su := invNttList (sumModZip (List.ofFn fun j : Fin k =>
    mulNTTsList (nttList ((uLists j).map (decompressNat du)))
      (nttList (fastNoise eta1 sigma ⟨j.val, by omega⟩))))
  List.zipWith (fun v s => decide (compressNat 1 ((3329 + decompressNat dv v - s) % 3329) = 1))
    vList su

private theorem seed32ToMsgBits_eq_bytesToBitsLE {P : Params} (h : P.IsStandard)
    (m : Seed32) (c : Fin 256) :
    seed32ToMsgBits h m (c.cast h.bounds.1.symm) =
      (Keccak.bytesToBitsLE m.toList).getD c.val false := by
  have h1 := congrArg (fun l => l.getD c.val false) (Keccak.ofFn_fixedBytesEquivBitsLE m)
  rw [list_getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact c.isLt), List.getElem_ofFn,
    Fin.eta] at h1
  simpa only [seed32ToMsgBits, Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
    id_eq] using h1

private theorem compress_natCast_eq (d x : ℕ) :
    compress 3329 d (x : ZMod 3329) = (compressNat d x : ZMod (2 ^ d)) := by
  simp only [compress, compressNat, ZMod.val_natCast, ZMod.natCast_mod]

private theorem decompress_natCast_eq (d y : ℕ) :
    decompress 3329 d (y : ZMod (2 ^ d)) = (decompressNat d y : ZMod 3329) := by
  simp only [decompress, decompressNat, ZMod.val_natCast, ZMod.natCast_mod]

private theorem ntt_cbdNoise_eq {eta : ℕ} (heta : eta = 2 ∨ eta = 3) (seed : Seed32)
    (seedLit : List Byte) (hseed : seed.toList = seedLit) (ctr : Byte)
    (f : Fin 256 → ZMod 3329)
    (hf : ∀ l : Fin 256, f l = ((cbdResidues 256 3329 eta
        (Keccak.bytesToBitsLE (prf ⟨eta, heta⟩ seed ctr))).getD l.val 0 : ZMod 3329))
    (c : Fin 256) :
    ntt f c = ((nttList (fastNoise eta seedLit ctr)).getD c.val 0 : ZMod 3329) := by
  rw [getD_nttList]
  exact congrFun (congrArg ntt (funext fun l => by rw [hf l, fastNoise_eq_prf heta, hseed])) c

private theorem mlkemKeyGenInternal_fst_eq_of_rows {P : Params} (h : P.IsStandard)
    (pqSeed : MLKEMSeed) (rhoLit sigmaLit ekExp : List Byte) (hRhoLen : rhoLit.length = 32)
    (ekRows : Fin P.k → List Byte)
    (hG1 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (pqSeed.d.toList ++ [⟨P.k, by rcases h with rfl | rfl | rfl <;> decide⟩]) 64 =
      rhoLit ++ sigmaLit)
    (hRows : ∀ i : Fin P.k,
      pack12Pair (fastKeyGenRow P.k P.η₁ (by rcases h with rfl | rfl | rfl <;> decide)
        rhoLit sigmaLit i) = ekRows i)
    (hEk : (List.ofFn ekRows).flatten ++ rhoLit = ekExp) :
    (mlkemKeyGenInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)) pqSeed).1 =
      ekExp := by
  have hEqs : P.n = 256 ∧ P.q = 3329 ∧ (P.η₁ = 2 ∨ P.η₁ = 3) ∧ P.k ≤ 4 := by
    rcases h with rfl | rfl | rfl <;> decide
  cases P with | mk n q k η₁ η₂ du dv =>
  obtain ⟨rfl, rfl, hη1, hk⟩ := hEqs
  dsimp only at hη1 hk hG1 hRows
  set O := fipsMLKEMByteOracles ⟨256, 3329, k, η₁, η₂, du, dv⟩ h (matrixFromSeedPrefix 840 _ h)
  have hG1' := fipsMLKEMByteOracles_expandKeySeed _ h (matrixFromSeedPrefix 840 _ h) pqSeed.d
  dsimp only at hG1'
  rw [sha3512_eq_evalByteSpongeFast, hG1] at hG1'
  set rho := (O.expandKeySeed pqSeed.d).1
  set sigma := (O.expandKeySeed pqSeed.d).2
  have hrho : rho.toList = rhoLit := hG1'.1.trans (List.take_left' hRhoLen)
  have hsigma : sigma.toList = sigmaLit := hG1'.2.trans (List.drop_left' hRhoLen)
  have hKN := fipsMLKEMByteOracles_expandKeyNoise _ h (matrixFromSeedPrefix 840 _ h) sigma
  have hsHat (j : Fin k) (c : Fin 256) : ntt ((O.expandKeyNoise sigma).1 j) c =
      ((nttList (fastNoise η₁ sigmaLit ⟨j.val, by omega⟩)).getD c.val 0 : ZMod 3329) :=
    ntt_cbdNoise_eq hη1 sigma sigmaLit hsigma _ _
      (fun l => by rw [congrFun (congrFun (congrArg Prod.fst hKN) j) l]) c
  have heHat (i : Fin k) (c : Fin 256) : ntt ((O.expandKeyNoise sigma).2 i) c =
      ((nttList (fastNoise η₁ sigmaLit ⟨k + i.val, by omega⟩)).getD c.val 0 : ZMod 3329) :=
    ntt_cbdNoise_eq hη1 sigma sigmaLit hsigma _ _
      (fun l => by rw [congrFun (congrFun (congrArg Prod.snd hKN) i) l]) c
  have hpk (i : Fin k) :
      nttPoly h ((moduleLWEKeyGen (O.expandMatrix rho)
        (O.expandKeyNoise sigma).1 (O.expandKeyNoise sigma).2).2 i) =
        fun c => ((fastKeyGenRow k η₁ hk rhoLit sigmaLit i).getD c.val 0 : ZMod 3329) := by
    funext c
    have hmulL : ∀ x ∈ List.ofFn (fun j : Fin k =>
        mulNTTsList (fastSampleNTT rhoLit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
          (nttList (fastNoise η₁ sigmaLit ⟨j.val, by omega⟩))), x.length = 256 := by
      intro x hx; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; exact length_mulNTTsList _ _
    rw [nttPoly_eq_ntt h]
    simp only [moduleLWEKeyGen, Pi.add_apply]
    rw [ntt_add, Pi.add_apply, fastKeyGenRow,
      getD_addModZip (length_sumModZip _ hmulL) (length_nttList _), ← heHat i c]
    have hA (j : Fin k) (l : Fin 256) : ntt (O.expandMatrix rho i j) l =
        ((fastSampleNTT rhoLit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).getD l.val 0 : ZMod 3329) := by
      rw [fipsMLKEMByteOracles_expandMatrix]
      have hM := nttPoly_matrixFromSeedPrefix h rho i j l
      rw [nttPoly_eq_ntt h, hrho] at hM; exact hM
    rw [show ntt (moduleSISMap (O.expandMatrix rho) (O.expandKeyNoise sigma).1 i) c =
        ((sumModZip (List.ofFn fun j : Fin k =>
          mulNTTsList (fastSampleNTT rhoLit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
            (nttList (fastNoise η₁ sigmaLit ⟨j.val, by omega⟩)))).getD c.val 0 : ZMod 3329) from
      ntt_innerPoly_eq_sumModZip (O.expandMatrix rho i) (O.expandKeyNoise sigma).1 _ _ hA hsHat c]
  simp only [mlkemKeyGenInternal]
  rw [show (fun i => nttPoly h ((moduleLWEKeyGen (O.expandMatrix rho)
        (O.expandKeyNoise sigma).1 (O.expandKeyNoise sigma).2).2 i)) =
      (fun i c => ((fastKeyGenRow k η₁ hk rhoLit sigmaLit i).getD c.val 0 : ZMod 3329))
    from funext hpk,
    encodeEncapsKeyBytes_pack12 h _ (length_fastKeyGenRow k η₁ hk rhoLit sigmaLit)
      (getD_fastKeyGenRow_lt k η₁ hk rhoLit sigmaLit) rho, hrho,
    show (fun i : Fin k => pack12Pair (fastKeyGenRow k η₁ hk rhoLit sigmaLit i)) = ekRows
      from funext hRows, hEk]

private theorem encrypt_eq_fastEncaps {k η₁ η₂ du dv : ℕ}
    (h : (⟨256, 3329, k, η₁, η₂, du, dv⟩ : Params).IsStandard)
    (hk : k ≤ 4) (rhoLit rSeedLit : List Byte) (hRhoLen : rhoLit.length = 32)
    (tHat : Fin k → List ℕ) (mSeed : Seed32)
    (r e₁ : Fin k → Fin 256 → ZMod 3329) (e₂ : Fin 256 → ZMod 3329)
    (hrHat : ∀ j c, ntt (r j) c =
      ((nttList (fastNoise η₁ rSeedLit ⟨j.val, by omega⟩)).getD c.val 0 : ZMod 3329))
    (he1 : ∀ i c, e₁ i c = ((fastNoise η₂ rSeedLit ⟨k + i.val, by omega⟩).getD c.val 0 : ZMod 3329))
    (he2 : ∀ c, e₂ c = ((fastNoise η₂ rSeedLit ⟨2 * k, by omega⟩).getD c.val 0 : ZMod 3329)) :
    let P : Params := ⟨256, 3329, k, η₁, η₂, du, dv⟩
    let O := fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)
    let ek : EncapsKey P :=
      ⟨fun i c => ((tHat i).getD c.val 0 : ZMod 3329), FixedBytes.ofListExact rhoLit hRhoLen⟩
    encrypt P (encapsKeyToPublicKey O ek) (seed32ToMsgBits h mSeed) (r, e₁, e₂) =
      (fun i c => ((fastEncapsU k η₁ η₂ du hk rhoLit rSeedLit i).getD c.val 0 : ZMod (2 ^ du)),
       fun c => ((fastEncapsV k η₁ η₂ dv hk rSeedLit mSeed.toList tHat).getD c.val 0 :
         ZMod (2 ^ dv))) := by
  refine Prod.ext (funext fun i => funext fun c => ?_) (funext fun c => ?_)
  · simp only [encrypt, compressCiphertext, encryptRaw, compressPoly_apply, Pi.add_apply,
      encapsKeyToPublicKey, fipsMLKEMByteOracles_expandMatrix]
    change compress 3329 du (innerPoly (fun j =>
        matrixFromSeedPrefix 840 _ h (FixedBytes.ofListExact rhoLit hRhoLen) j i) r c + e₁ i c) = _
    rw [innerPoly_eq_invNttList _ _ _ _ (fun j l => by
      have hA := nttPoly_matrixFromSeedPrefix h (FixedBytes.ofListExact rhoLit hRhoLen) j i l
      rw [nttPoly_eq_ntt h, FixedBytes.toList_ofListExact] at hA; exact hA) hrHat c, he1 i c,
      ← getD_addModZip (length_invNttList _) (length_fastNoise _ _ _) c,
      compress_natCast_eq,
      list_getD_eq_getElem (fastEncapsU k η₁ η₂ du hk rhoLit rSeedLit i) 0
        (by rw [length_fastEncapsU]; exact c.isLt)]
    simp only [fastEncapsU, List.getElem_map]
    rw [← list_getD_eq_getElem _ 0
      (by rw [length_addModZip (length_invNttList _) (length_fastNoise _ _ _)]; exact c.isLt)]
  · simp only [encrypt, compressCiphertext, encryptRaw, compressPoly_apply, Pi.add_apply,
      encapsKeyToPublicKey, messagePoly, decompressPoly_apply]
    have hmsg : decompress 3329 1 (if seed32ToMsgBits h mSeed c then 1 else 0) =
        (((if (Keccak.bytesToBitsLE mSeed.toList).getD c.val false then 1665 else 0 : ℕ)) :
          ZMod 3329) := by
      have hmb : seed32ToMsgBits h mSeed c =
          (Keccak.bytesToBitsLE mSeed.toList).getD c.val false :=
        seed32ToMsgBits_eq_bytesToBitsLE h mSeed c
      rw [hmb]
      cases (Keccak.bytesToBitsLE mSeed.toList).getD c.val false <;> decide
    rw [innerPoly_eq_invNttList _ _ _ _ (fun j l => by
      rw [← nttPoly_eq_ntt h, nttPoly_invNttPoly]) hrHat c, he2 c, hmsg,
      ← Nat.cast_add, ← Nat.cast_add, ← ZMod.natCast_mod, compress_natCast_eq, fastEncapsV,
      getD_zipWith3 _ 0 0 false 0 _ _ _ c.val (by rw [length_invNttList]; exact c.isLt)
        (by rw [length_fastNoise]; exact c.isLt)
        (by rw [Keccak.length_bytesToBitsLE, FixedBytes.length_toList]; exact c.isLt)]

private theorem mlkemEncapsInternal_eq_of_chunks {P : Params} (h : P.IsStandard)
    {duW dvW : CodecWidth} (hdu : duW.val = P.du) (hdv : dvW.val = P.dv)
    (hduLe : duW.val ≤ 11) (hdvLe : dvW.val ≤ 11)
    (ekBytes : List Byte) (mSeed : Seed32) (tHat : Fin P.k → List ℕ)
    (rhoLit rSeedLit kLit ctVBytes ctExp : List Byte) (ctUChunks : Fin P.k → List Byte)
    (hRhoLen : rhoLit.length = 32) (hKLen : kLit.length = 32)
    (hTHatLen : ∀ i, (tHat i).length = 256)
    (hTHatLt : ∀ i c, c < 256 → (tHat i).getD c 0 < 3329)
    (hEkPack : (List.ofFn fun i : Fin P.k => pack12Pair (tHat i)).flatten ++ rhoLit = ekBytes)
    (hG2 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (mSeed.toList ++ evalByteSpongeFast Keccak.shake256Layout 0x06 ekBytes 32) 64 =
      kLit ++ rSeedLit)
    (hU : ∀ i : Fin P.k,
      packWidthBytes P.du (fastEncapsU P.k P.η₁ P.η₂ P.du
        (by rcases h with rfl | rfl | rfl <;> decide) rhoLit rSeedLit i) = ctUChunks i)
    (hV : packWidthBytes P.dv (fastEncapsV P.k P.η₁ P.η₂ P.dv
        (by rcases h with rfl | rfl | rfl <;> decide) rSeedLit mSeed.toList tHat) = ctVBytes)
    (hCt : (List.ofFn ctUChunks).flatten ++ ctVBytes = ctExp) :
    mlkemEncapsInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)) ekBytes mSeed =
      some (ctExp, kLit) := by
  have hEqs : P.n = 256 ∧ P.q = 3329 ∧ (P.η₁ = 2 ∨ P.η₁ = 3) ∧ (P.η₂ = 2 ∨ P.η₂ = 3) ∧ P.k ≤ 4 := by
    rcases h with rfl | rfl | rfl <;> decide
  cases P with | mk n q k η₁ η₂ du dv =>
  obtain ⟨rfl, rfl, hη1, hη2, hk⟩ := hEqs
  dsimp only at hη1 hη2 hk hU hV
  set O := fipsMLKEMByteOracles ⟨256, 3329, k, η₁, η₂, du, dv⟩ h (matrixFromSeedPrefix 840 _ h)
  let rho : Seed32 := FixedBytes.ofListExact rhoLit hRhoLen
  let ek : EncapsKey ⟨256, 3329, k, η₁, η₂, du, dv⟩ :=
    ⟨fun i c => ((tHat i).getD c.val 0 : ZMod 3329), rho⟩
  have hdecEK : decodeEncapsKeyBytes h ekBytes = some ek := by
    rw [← hEkPack, ← FixedBytes.toList_ofListExact rhoLit hRhoLen,
      ← encodeEncapsKeyBytes_pack12 h tHat hTHatLen hTHatLt rho, decodeEncapsKeyBytes_encode]
  have hG2' := fipsMLKEMByteOracles_deriveKeyCoins _ h (matrixFromSeedPrefix 840 _ h)
    mSeed (O.hashEK ekBytes)
  have hHEK : (O.hashEK ekBytes).toList =
      evalByteSpongeFast Keccak.shake256Layout 0x06 ekBytes 32 := by
    rw [fipsMLKEMByteOracles_hashEK, FixedBytes.toList_ofListExact, sha3256_eq_evalByteSpongeFast]
  dsimp only at hG2'
  rw [hHEK, sha3512_eq_evalByteSpongeFast, hG2] at hG2'
  set rSeed := (O.deriveKeyCoins mSeed (O.hashEK ekBytes)).2
  have hrSeed : rSeed.toList = rSeedLit := hG2'.2.trans (List.drop_left' hKLen)
  have hEN := fipsMLKEMByteOracles_expandEncNoise _ h (matrixFromSeedPrefix 840 _ h) rSeed
  have hctEq := encrypt_eq_fastEncaps h hk rhoLit rSeedLit hRhoLen tHat mSeed
    (O.expandEncNoise rSeed).1 (O.expandEncNoise rSeed).2.1 (O.expandEncNoise rSeed).2.2
    (fun j c => ntt_cbdNoise_eq hη1 _ _ hrSeed _ _
      (fun l => by rw [congrFun (congrFun (congrArg Prod.fst hEN) j) l]) c)
    (fun i c => by
      rw [congrFun (congrFun (congrArg (fun p => p.2.1) hEN) i) c]
      dsimp only; rw [fastNoise_eq_prf hη2, hrSeed])
    (fun c => by
      rw [congrFun (congrArg (fun p => p.2.2) hEN) c]
      dsimp only; rw [fastNoise_eq_prf hη2, hrSeed])
  simp only [mlkemEncapsInternal, hdecEK, Option.map_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, hG2'.1.trans (List.take_left' hKLen)⟩
  rw [hctEq, encodeCiphertextBytes_packWidth h hdu hdv hduLe hdvLe _ _
    (length_fastEncapsU k η₁ η₂ du hk rhoLit rSeedLit)
    (length_fastEncapsV k η₁ η₂ dv hk rSeedLit mSeed.toList (FixedBytes.length_toList _) tHat),
    show (fun i : Fin k => packWidthBytes du (fastEncapsU k η₁ η₂ du hk rhoLit rSeedLit i)) =
      ctUChunks from funext hU, hV, hCt]

private theorem decrypt_eq_of_fastDecryptBits {P : Params} (h : P.IsStandard)
    (pqSeed : MLKEMSeed) (rhoLit sigmaLit : List Byte) (hRhoLen : rhoLit.length = 32)
    (uLists : Fin P.k → List ℕ) (vList : List ℕ) (hvLen : vList.length = 256)
    (mSeed : Seed32)
    (hG1 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (pqSeed.d.toList ++ [⟨P.k, by rcases h with rfl | rfl | rfl <;> decide⟩]) 64 =
      rhoLit ++ sigmaLit)
    (hDec : fastDecryptBits P.k P.η₁ P.du P.dv
      (by rcases h with rfl | rfl | rfl <;> decide) sigmaLit uLists vList =
      Keccak.bytesToBitsLE mSeed.toList) :
    let O := fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)
    let ct : Ciphertext P :=
      (fun i c => ((uLists i).getD c.val 0 : ZMod (2 ^ P.du)),
       fun c => (vList.getD c.val 0 : ZMod (2 ^ P.dv)))
    decrypt P (mlkemKeyGenInternal O pqSeed).2.sk ct = seed32ToMsgBits h mSeed := by
  have hEqs : P.n = 256 ∧ P.q = 3329 ∧ (P.η₁ = 2 ∨ P.η₁ = 3) ∧ P.k ≤ 4 := by
    rcases h with rfl | rfl | rfl <;> decide
  cases P with | mk n q k η₁ η₂ du dv =>
  obtain ⟨rfl, rfl, hη1, hk⟩ := hEqs
  dsimp only at hη1 hk hG1 hDec
  set O := fipsMLKEMByteOracles ⟨256, 3329, k, η₁, η₂, du, dv⟩ h (matrixFromSeedPrefix 840 _ h)
  have hG1' := fipsMLKEMByteOracles_expandKeySeed _ h (matrixFromSeedPrefix 840 _ h) pqSeed.d
  dsimp only at hG1'
  rw [sha3512_eq_evalByteSpongeFast, hG1] at hG1'
  set sigma := (O.expandKeySeed pqSeed.d).2
  have hsigma : sigma.toList = sigmaLit := hG1'.2.trans (List.drop_left' hRhoLen)
  have hKN := fipsMLKEMByteOracles_expandKeyNoise _ h (matrixFromSeedPrefix 840 _ h) sigma
  have hsHat (j : Fin k) (c : Fin 256) : ntt ((O.expandKeyNoise sigma).1 j) c =
      ((nttList (fastNoise η₁ sigmaLit ⟨j.val, by omega⟩)).getD c.val 0 : ZMod 3329) :=
    ntt_cbdNoise_eq hη1 sigma sigmaLit hsigma _ _
      (fun l => by rw [congrFun (congrFun (congrArg Prod.fst hKN) j) l]) c
  have huHat (j : Fin k) (c : Fin 256) :
      ntt (decompressPoly 3329 du fun l => ((uLists j).getD l.val 0 : ZMod (2 ^ du))) c =
        ((nttList ((uLists j).map (decompressNat du))).getD c.val 0 : ZMod 3329) := by
    rw [getD_nttList]
    refine congrFun (congrArg ntt (funext fun l => ?_)) c
    rw [decompressPoly_apply, decompress_natCast_eq]
    by_cases hl : l.val < (uLists j).length
    · rw [list_getD_eq_getElem _ _ hl, list_getD_eq_getElem _ _ (by rw [List.length_map]; exact hl),
        List.getElem_map]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; omega),
        Option.getD_none]
      have hdiv0 : 2 ^ du / (2 * 2 ^ du) = 0 :=
        Nat.div_eq_of_lt (by have := Nat.two_pow_pos du; omega)
      simp only [decompressNat, Nat.zero_mod, mul_zero, roundDiv, Nat.zero_add, hdiv0]
  funext c
  have hbit := congrArg (fun l => l.getD c.val false) hDec
  have hmb : seed32ToMsgBits h mSeed c = (Keccak.bytesToBitsLE mSeed.toList).getD c.val false :=
    seed32ToMsgBits_eq_bytesToBitsLE h mSeed c
  rw [← hmb] at hbit; rw [← hbit]
  simp only [decrypt, mlkemKeyGenInternal, moduleLWEKeyGen, decompressCiphertext, Pi.sub_apply,
    decompressPoly_apply, decompress_natCast_eq]
  rw [innerPoly_eq_invNttList _ _ _ _ huHat hsHat c]
  set su := invNttList (sumModZip (List.ofFn fun j : Fin k =>
    mulNTTsList (nttList ((uLists j).map (decompressNat du)))
      (nttList (fastNoise η₁ sigmaLit ⟨j.val, by omega⟩))))
  have hsuLt : su.getD c.val 0 < 3329 := getD_invNttList_lt _ _
  have hsub : (decompressNat dv (vList.getD c.val 0) : ZMod 3329) - (su.getD c.val 0 : ZMod 3329) =
      (((3329 + decompressNat dv (vList.getD c.val 0) - su.getD c.val 0) % 3329 : ℕ) :
        ZMod 3329) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [hsub, compress_natCast_eq]; dsimp only [fastDecryptBits]
  rw [list_getD_eq_getElem _ false
        (by rw [List.length_zipWith, hvLen, length_invNttList, min_self]; exact c.isLt),
    List.getElem_zipWith, ← list_getD_eq_getElem vList 0 (by rw [hvLen]; exact c.isLt),
    ← list_getD_eq_getElem su 0 (by rw [length_invNttList]; exact c.isLt)]
  have hlt2 : compressNat 1
      ((3329 + decompressNat dv (vList.getD c.val 0) - su.getD c.val 0) % 3329) < 2 :=
    Nat.mod_lt _ (by decide)
  exact decide_eq_decide.mpr ⟨fun heq => by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hlt2, ZMod.val_one] at hv; exact hv,
    fun heq => by rw [heq]; rfl⟩

private theorem mlkemDecaps_eq_of_fastDecrypt {P : Params} (h : P.IsStandard)
    {duW dvW : CodecWidth} (hdu : duW.val = P.du) (hdv : dvW.val = P.dv)
    (hduLe : duW.val ≤ 11) (hdvLe : dvW.val ≤ 11)
    (pqSeed : MLKEMSeed) (mSeed : Seed32) (rhoLit sigmaLit ekExp ctExp ssExp : List Byte)
    (hRhoLen : rhoLit.length = 32)
    (uLists : Fin P.k → List ℕ) (vList : List ℕ)
    (huLen : ∀ i, (uLists i).length = 256) (hvLen : vList.length = 256)
    (hG1 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (pqSeed.d.toList ++ [⟨P.k, by rcases h with rfl | rfl | rfl <;> decide⟩]) 64 =
      rhoLit ++ sigmaLit)
    (hEk : (mlkemKeyGenInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h))
      pqSeed).1 = ekExp)
    (hEnc : mlkemEncapsInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h))
      ekExp mSeed = some (ctExp, ssExp))
    (hCtPack : (List.ofFn fun i : Fin P.k => packWidthBytes P.du (uLists i)).flatten ++
      packWidthBytes P.dv vList = ctExp)
    (hDec : fastDecryptBits P.k P.η₁ P.du P.dv
      (by rcases h with rfl | rfl | rfl <;> decide) sigmaLit uLists vList =
      Keccak.bytesToBitsLE mSeed.toList) :
    mlkemDecaps (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h))
      (encodeMLKEMSeed pqSeed) ctExp = some ssExp := by
  set O := fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)
  let ct : Ciphertext P :=
    (fun i c => ((uLists i).getD c.val 0 : ZMod (2 ^ P.du)),
     fun c => (vList.getD c.val 0 : ZMod (2 ^ P.dv)))
  have hEncEq : mlkemEncapsInternal O (mlkemKeyGenInternal O pqSeed).1 mSeed =
      some (encodeCiphertextBytes h (encrypt P (mlkemKeyGenInternal O pqSeed).2.pk
        (seed32ToMsgBits h mSeed)
        (O.expandEncNoise (O.deriveKeyCoins mSeed (O.hashEK (mlkemKeyGenInternal O pqSeed).1)).2)),
        (O.deriveKeyCoins mSeed (O.hashEK (mlkemKeyGenInternal O pqSeed).1)).1.toList) := by
    simp only [mlkemEncapsInternal, decodeEncapsKeyBytes_mlkemKeyGenInternal,
      toPublicKey_mlkemKeyGenInternal, Option.map_some]
  rw [← hEk] at hEnc
  rw [hEnc] at hEncEq
  simp only [Option.some.injEq, Prod.mk.injEq] at hEncEq
  have hctEq : encrypt P (mlkemKeyGenInternal O pqSeed).2.pk (seed32ToMsgBits h mSeed)
      (O.expandEncNoise (O.deriveKeyCoins mSeed
        (O.hashEK (mlkemKeyGenInternal O pqSeed).1)).2) = ct :=
    encodeCiphertextBytes_injective h (hEncEq.1.symm.trans
      (hCtPack.symm.trans (encodeCiphertextBytes_packWidth h hdu hdv hduLe hdvLe uLists vList
        huLen hvLen).symm))
  have hdec := decrypt_eq_of_fastDecryptBits h pqSeed rhoLit sigmaLit hRhoLen uLists vList hvLen
    mSeed hG1 hDec
  change decrypt P (mlkemKeyGenInternal O pqSeed).2.sk ct = seed32ToMsgBits h mSeed at hdec
  rw [← hctEq] at hdec
  have hres := (mlkemDecaps_encapsInternal_of_decrypt_eq O pqSeed mSeed hdec).2
  rwa [← hEncEq.1, ← hEncEq.2] at hres

private theorem mlkemDecaps_tampered_eq_reject {P : Params} (h : P.IsStandard)
    {duW dvW : CodecWidth} (hdu : duW.val = P.du) (hdv : dvW.val = P.dv)
    (hduLe : duW.val ≤ 11) (hdvLe : dvW.val ≤ 11)
    (pqSeed : MLKEMSeed) (mSeed : Seed32) (rhoLit sigmaLit ekExp ctExp ssExp ctBad : List Byte)
    (hRhoLen : rhoLit.length = 32)
    (uLists : Fin P.k → List ℕ) (vBad : List ℕ)
    (huLen : ∀ i, (uLists i).length = 256) (hvLen : vBad.length = 256)
    (hG1 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (pqSeed.d.toList ++ [⟨P.k, by rcases h with rfl | rfl | rfl <;> decide⟩]) 64 =
      rhoLit ++ sigmaLit)
    (hEk : (mlkemKeyGenInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h))
      pqSeed).1 = ekExp)
    (hEnc : mlkemEncapsInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h))
      ekExp mSeed = some (ctExp, ssExp))
    (hCtBadPack : (List.ofFn fun i : Fin P.k => packWidthBytes P.du (uLists i)).flatten ++
      packWidthBytes P.dv vBad = ctBad)
    (hDecBad : fastDecryptBits P.k P.η₁ P.du P.dv
      (by rcases h with rfl | rfl | rfl <;> decide) sigmaLit uLists vBad =
      Keccak.bytesToBitsLE mSeed.toList)
    (hne : ctExp ≠ ctBad) :
    let O := fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)
    mlkemDecaps O (encodeMLKEMSeed pqSeed) ctBad = some (O.rejectKey pqSeed.z ctBad).toList := by
  set O := fipsMLKEMByteOracles P h (matrixFromSeedPrefix 840 P h)
  let ct : Ciphertext P :=
    (fun i c => ((uLists i).getD c.val 0 : ZMod (2 ^ P.du)),
     fun c => (vBad.getD c.val 0 : ZMod (2 ^ P.dv)))
  have hEncBad : encodeCiphertextBytes h ct = ctBad :=
    (encodeCiphertextBytes_packWidth h hdu hdv hduLe hdvLe uLists vBad huLen hvLen).trans hCtBadPack
  have hDecBad' := decrypt_eq_of_fastDecryptBits h pqSeed rhoLit sigmaLit hRhoLen uLists vBad hvLen
    mSeed hG1 hDecBad
  dsimp only at hDecBad'
  have hEncEq : mlkemEncapsInternal O (mlkemKeyGenInternal O pqSeed).1 mSeed =
      some (encodeCiphertextBytes h (encrypt P (mlkemKeyGenInternal O pqSeed).2.pk
        (seed32ToMsgBits h mSeed)
        (O.expandEncNoise (O.deriveKeyCoins mSeed (O.hashEK (mlkemKeyGenInternal O pqSeed).1)).2)),
        (O.deriveKeyCoins mSeed (O.hashEK (mlkemKeyGenInternal O pqSeed).1)).1.toList) := by
    simp only [mlkemEncapsInternal, decodeEncapsKeyBytes_mlkemKeyGenInternal,
      toPublicKey_mlkemKeyGenInternal, Option.map_some]
  rw [← hEk] at hEnc
  rw [hEnc] at hEncEq
  simp only [Option.some.injEq, Prod.mk.injEq] at hEncEq
  have hpkH : (mlkemKeyGenInternal O pqSeed).2.pkHash =
      O.hashEK (mlkemKeyGenInternal O pqSeed).1 := by
    simp only [mlkemKeyGenInternal]
  have hreNe : encrypt P (mlkemKeyGenInternal O pqSeed).2.pk
      (decrypt P (mlkemKeyGenInternal O pqSeed).2.sk ct)
      (O.expandEncNoise (O.deriveKeyCoins
        (msgBitsToSeed32 h (decrypt P (mlkemKeyGenInternal O pqSeed).2.sk ct))
        (mlkemKeyGenInternal O pqSeed).2.pkHash).2) ≠ ct := by
    rw [hDecBad', msgBitsToSeed32_seed32ToMsgBits, hpkH]
    intro heq
    have hbytes := congrArg (encodeCiphertextBytes h) heq
    rw [hEncBad] at hbytes
    exact hne (hEncEq.1.trans hbytes)
  rw [← hEncBad]
  exact mlkemDecaps_eq_rejectKey_of_reencrypt_ne O pqSeed ct hreNe

private def width4 : CodecWidth := ⟨4, by decide, by decide⟩
private def width5 : CodecWidth := ⟨5, by decide, by decide⟩

/-! #### NIST ACVP ML-KEM-512 `tc1` (KeyGen & Encaps) Literals -/

private def acvp512KgSeed : List Byte :=
  [0x65, 0xc4, 0x7c, 0x50, 0x81, 0xa7, 0x88, 0x04, 0x40, 0x13, 0xae, 0xbd,
   0x3f, 0x96, 0x9b, 0xb2, 0x55, 0xf3, 0x13, 0x33, 0xe0, 0x28, 0xc5, 0xea,
   0x76, 0xae, 0xb0, 0x49, 0xba, 0x08, 0x6a, 0x67, 0xf7, 0x9e, 0x9f, 0x44,
   0x3e, 0xa5, 0xc7, 0xa8, 0xe6, 0x87, 0xab, 0x79, 0xcf, 0x36, 0xac, 0x52,
   0x1f, 0x40, 0xb7, 0x77, 0xbb, 0x09, 0x73, 0x05, 0x08, 0xba, 0xf6, 0x49,
   0x50, 0x6e, 0x8c, 0xec]

private def acvp512KgSeedRec : MLKEMSeed :=
  ⟨FixedBytes.ofListExact (acvp512KgSeed.take 32) (by decide),
   FixedBytes.ofListExact (acvp512KgSeed.drop 32) (by decide)⟩

private def acvp512Rho : List Byte :=
  [0xc5, 0x44, 0xd2, 0xc1, 0x95, 0x25, 0x50, 0x08, 0x0a, 0xb3, 0xb1, 0xae,
   0x8c, 0xe7, 0xc2, 0xfd, 0x77, 0xc7, 0x72, 0xe6, 0x08, 0xad, 0xbd, 0xed,
   0x1f, 0xc6, 0x36, 0x80, 0xda, 0x45, 0xce, 0xc9]

private def acvp512Sigma : List Byte :=
  [0x31, 0x89, 0xcd, 0x41, 0x7c, 0x87, 0x23, 0xd7, 0x4d, 0x0b, 0x8c, 0xae,
   0x1d, 0x15, 0xdc, 0x5b, 0xc0, 0x53, 0x7b, 0x68, 0x7e, 0x22, 0x0b, 0x2e,
   0x32, 0x79, 0x23, 0xb8, 0xcd, 0x2f, 0xfc, 0xc1]

private def acvp512KgEk : List Byte :=
  [0x4d, 0x95, 0x08, 0x24, 0xea, 0x67, 0xce, 0xf0, 0x88, 0x56, 0xf0, 0x17,
   0x2e, 0xac, 0x02, 0x6e, 0x02, 0xc7, 0x13, 0xb4, 0x76, 0xcd, 0xd7, 0x68,
   0xff, 0x07, 0xc8, 0x38, 0xf3, 0x6a, 0x65, 0xc8, 0x50, 0xb0, 0xa5, 0xaf,
   0x11, 0xa6, 0x35, 0x88, 0x00, 0x98, 0xef, 0x3c, 0x41, 0x62, 0x5a, 0x99,
   0x5b, 0x08, 0x67, 0x52, 0x74, 0x2a, 0x22, 0x74, 0x80, 0x53, 0x40, 0xba,
   0xc5, 0x33, 0x6f, 0x16, 0x45, 0xba, 0x7a, 0xeb, 0x55, 0xed, 0x12, 0x31,
   0x08, 0x9b, 0x5d, 0x5f, 0xe2, 0xc3, 0x9a, 0x20, 0x8b, 0xfa, 0x1b, 0xce,
   0xb8, 0xfc, 0x8d, 0x24, 0x63, 0x7c, 0x78, 0x4a, 0xa0, 0x31, 0x8a, 0xc7,
   0x91, 0x25, 0x68, 0x31, 0xc1, 0x04, 0x37, 0xcc, 0x9a, 0x39, 0x98, 0x12,
   0x76, 0x34, 0xce, 0x6b, 0x5b, 0xbb, 0x20, 0xa5, 0x7d, 0xa1, 0x96, 0xaa,
   0xb7, 0x04, 0x48, 0xe3, 0x10, 0x28, 0xf7, 0x68, 0x82, 0xa3, 0x6c, 0x5c,
   0x3d, 0x19, 0x47, 0x65, 0x75, 0x52, 0x4d, 0x8a, 0x74, 0x2b, 0xa8, 0x35,
   0x7e, 0x31, 0x28, 0xcd, 0x11, 0xc4, 0xa1, 0x50, 0x89, 0x7b, 0x14, 0x3c,
   0x21, 0x69, 0x7c, 0x4d, 0xca, 0x87, 0x0e, 0xa3, 0x4b, 0x2a, 0x5a, 0x79,
   0x19, 0x03, 0x17, 0xb9, 0x81, 0x8f, 0xcb, 0xd6, 0x35, 0x68, 0x0b, 0x09,
   0xaa, 0xa8, 0x49, 0xe9, 0x04, 0x16, 0x4a, 0x11, 0x6f, 0x7a, 0x00, 0x6a,
   0x6b, 0xf3, 0x09, 0xbb, 0x6a, 0x44, 0xf4, 0x02, 0xa8, 0xbc, 0x42, 0xa4,
   0xea, 0x77, 0x59, 0x4b, 0xe7, 0x93, 0x10, 0x16, 0xb3, 0xbf, 0xdb, 0x4f,
   0x9a, 0xac, 0xae, 0x37, 0xd3, 0x75, 0x15, 0x0c, 0x72, 0xcc, 0xb2, 0xcd,
   0x06, 0xd4, 0x78, 0x8d, 0xa0, 0xa5, 0x9e, 0xb0, 0x4d, 0x87, 0x38, 0x24,
   0x88, 0xf7, 0x3d, 0x49, 0x18, 0x0d, 0x0a, 0xbb, 0x56, 0x41, 0xb2, 0x09,
   0xcc, 0x6c, 0x7f, 0x3a, 0x91, 0x5d, 0xa1, 0xb0, 0xb8, 0x8d, 0x47, 0x26,
   0xb7, 0x10, 0x2d, 0x82, 0xa5, 0x30, 0xe1, 0xa5, 0x7f, 0x92, 0xfa, 0x47,
   0x05, 0x15, 0x34, 0x2b, 0x20, 0x81, 0x21, 0x33, 0x19, 0x9f, 0x11, 0x04,
   0x62, 0x74, 0xcc, 0x4e, 0xd3, 0xb6, 0x75, 0xc2, 0x5f, 0xea, 0xc7, 0x16,
   0xa2, 0x49, 0x9e, 0x7c, 0xf5, 0xb9, 0x0c, 0xf5, 0x38, 0xd0, 0xb8, 0x33,
   0xd9, 0x1c, 0x73, 0x61, 0x17, 0x4f, 0xc6, 0xeb, 0x6f, 0x95, 0x06, 0x31,
   0xdb, 0x04, 0x45, 0x62, 0x19, 0xa7, 0x33, 0x5b, 0x85, 0x97, 0x8c, 0x9d,
   0xeb, 0xb3, 0x24, 0xf2, 0xe0, 0x88, 0x99, 0xf9, 0x6c, 0x23, 0xc4, 0x80,
   0x44, 0x0b, 0x63, 0xfb, 0xe4, 0xcc, 0xf8, 0x97, 0x59, 0x5d, 0x38, 0x40,
   0x18, 0x71, 0x9e, 0xc2, 0x28, 0x1e, 0x81, 0x41, 0xa1, 0xaf, 0x18, 0x8f,
   0x0d, 0x9c, 0x3f, 0x0a, 0x00, 0x5d, 0xb0, 0x6a, 0x57, 0x0b, 0xb7, 0x77,
   0xdd, 0xd7, 0x11, 0x72, 0x25, 0x5a, 0x1d, 0x83, 0xa0, 0xfe, 0xc8, 0x52,
   0xe8, 0xb2, 0x73, 0x32, 0xb8, 0x87, 0x80, 0x0c, 0x24, 0xdf, 0x5b, 0x06,
   0xec, 0xec, 0x15, 0x5b, 0xd6, 0xcf, 0x52, 0x33, 0x4b, 0x7b, 0xa9, 0x23,
   0x3e, 0x0a, 0x03, 0xc8, 0x2b, 0xc3, 0xf6, 0x34, 0x94, 0x4f, 0x17, 0x39,
   0xc8, 0x00, 0xae, 0xb2, 0xf6, 0xca, 0x47, 0xb1, 0x00, 0x48, 0x56, 0xcd,
   0x87, 0xd7, 0x5c, 0xb1, 0xca, 0xc2, 0x4f, 0x91, 0x91, 0x9f, 0x46, 0xae,
   0xb2, 0x1c, 0xc6, 0xf5, 0x67, 0x8c, 0xa1, 0x43, 0xcd, 0x04, 0xf9, 0x8b,
   0xd6, 0x68, 0x16, 0xe1, 0x02, 0xa7, 0x6a, 0x80, 0x35, 0x9e, 0xa5, 0xca,
   0x52, 0x5b, 0x26, 0xd3, 0xb0, 0x5b, 0xe7, 0x6b, 0x5f, 0x30, 0x45, 0x13,
   0x8f, 0x51, 0x05, 0xd8, 0x4b, 0x87, 0xca, 0x03, 0x2a, 0xd1, 0x36, 0xa0,
   0x4e, 0x41, 0x60, 0x05, 0x11, 0x4e, 0x99, 0x2a, 0x93, 0x83, 0x48, 0x14,
   0x32, 0x58, 0xcc, 0x29, 0x16, 0x0a, 0x89, 0x03, 0xaa, 0x12, 0xa4, 0x2e,
   0x34, 0x39, 0x33, 0x8d, 0x65, 0x05, 0x5c, 0x71, 0x3e, 0x36, 0x3b, 0x54,
   0xdd, 0x87, 0x04, 0x12, 0x57, 0x4d, 0xfd, 0x99, 0x0d, 0x41, 0x36, 0xa6,
   0xa9, 0xfb, 0x3b, 0x0a, 0x99, 0x8f, 0x5a, 0x06, 0x23, 0xd7, 0x71, 0x5b,
   0x91, 0x39, 0x05, 0xae, 0x83, 0xaf, 0x14, 0x31, 0x26, 0xf4, 0xd6, 0xa3,
   0xc7, 0xb7, 0x9b, 0xf7, 0xd4, 0xb8, 0xff, 0x64, 0x18, 0x59, 0x45, 0x5c,
   0xa8, 0x52, 0x8f, 0x6b, 0x53, 0x3b, 0x92, 0xb1, 0x70, 0x27, 0xd8, 0x06,
   0xd5, 0x9c, 0xc3, 0xe8, 0xf0, 0xb9, 0x39, 0xb8, 0x16, 0x62, 0xc1, 0x15,
   0xb8, 0x77, 0x24, 0x81, 0xf6, 0x16, 0x76, 0x46, 0x19, 0x42, 0x54, 0x66,
   0xe9, 0x72, 0x07, 0x03, 0x01, 0x43, 0xdd, 0x82, 0x2c, 0x64, 0x3c, 0x2d,
   0x78, 0xcc, 0x14, 0x63, 0x28, 0x3f, 0xaf, 0x50, 0x65, 0xec, 0xb8, 0xbc,
   0xf0, 0xd7, 0x96, 0xf2, 0x14, 0x51, 0xab, 0xb5, 0x6e, 0x11, 0xc2, 0x41,
   0x4f, 0x25, 0x32, 0x42, 0x98, 0x4f, 0x3a, 0x02, 0x10, 0xbe, 0xb0, 0x4a,
   0xef, 0x11, 0x37, 0x35, 0xd4, 0x26, 0xf7, 0x8b, 0x92, 0x4d, 0x10, 0x86,
   0x92, 0x04, 0x3c, 0x1a, 0x53, 0xc9, 0xe5, 0x62, 0xa2, 0xad, 0x49, 0x90,
   0xf9, 0x9b, 0x9c, 0xee, 0x60, 0x49, 0x02, 0x1c, 0x48, 0x62, 0xe5, 0x73,
   0xbb, 0x61, 0x5c, 0xdb, 0xe1, 0xc5, 0xdc, 0x45, 0xcd, 0xf5, 0xa4, 0x14,
   0x59, 0xaa, 0x33, 0x30, 0x89, 0x60, 0x6f, 0x0c, 0xc9, 0x85, 0x09, 0x2b,
   0xff, 0xb3, 0x90, 0x7d, 0x24, 0x97, 0x43, 0x04, 0x81, 0xae, 0x1c, 0xb6,
   0xf1, 0x8b, 0x18, 0x8e, 0x9a, 0xa8, 0x78, 0x18, 0x60, 0xe3, 0xa6, 0xb8,
   0x62, 0x32, 0x20, 0x73, 0x0c, 0x42, 0xd6, 0x3c, 0x4f, 0xba, 0x59, 0x1a,
   0xc5, 0x44, 0xd2, 0xc1, 0x95, 0x25, 0x50, 0x08, 0x0a, 0xb3, 0xb1, 0xae,
   0x8c, 0xe7, 0xc2, 0xfd, 0x77, 0xc7, 0x72, 0xe6, 0x08, 0xad, 0xbd, 0xed,
   0x1f, 0xc6, 0x36, 0x80, 0xda, 0x45, 0xce, 0xc9]

private def acvp512EncEk : List Byte :=
  [0xd2, 0xd0, 0xbe, 0x12, 0xb9, 0x10, 0x56, 0x2b, 0x1e, 0xe7, 0xb6, 0x66,
   0xcf, 0x46, 0x0b, 0x99, 0xc8, 0x3e, 0x22, 0x27, 0x28, 0x94, 0x98, 0x34,
   0x4f, 0xbb, 0x04, 0x8d, 0xb8, 0x48, 0xef, 0xe8, 0x5d, 0x2a, 0x6b, 0x31,
   0x32, 0x0b, 0x55, 0xf2, 0xba, 0x4f, 0x35, 0x34, 0xc7, 0x89, 0x71, 0xb3,
   0xbc, 0x53, 0x50, 0x3a, 0xc6, 0xc7, 0x1f, 0x9c, 0x57, 0x80, 0xb5, 0x1e,
   0xd8, 0xf9, 0x42, 0xa4, 0xd0, 0x15, 0x65, 0x44, 0x23, 0x6c, 0x63, 0x5d,
   0xa1, 0x3c, 0x56, 0xd2, 0xd7, 0x62, 0xb5, 0x87, 0x8b, 0x75, 0x77, 0x15,
   0x3a, 0x5b, 0x64, 0x71, 0x5c, 0x21, 0x20, 0xbc, 0x0c, 0x26, 0xca, 0x05,
   0x0b, 0xca, 0x21, 0x36, 0x7c, 0x24, 0x81, 0xaa, 0x65, 0x19, 0xc1, 0x06,
   0x8a, 0xc1, 0x65, 0xfa, 0x11, 0x81, 0x6a, 0xf8, 0x17, 0xda, 0x26, 0xb8,
   0xdd, 0x70, 0xa8, 0xc7, 0x92, 0x2e, 0xd5, 0x2b, 0x5d, 0x80, 0x22, 0x39,
   0xd6, 0xe5, 0xc9, 0xe7, 0x94, 0x81, 0x61, 0xcc, 0x2e, 0xfb, 0xda, 0x49,
   0x8a, 0x36, 0x7b, 0xc2, 0x13, 0x95, 0x7e, 0x55, 0x65, 0x3b, 0x25, 0x9b,
   0xc9, 0x67, 0x28, 0x4e, 0xe9, 0x23, 0x77, 0x33, 0x85, 0xc6, 0xb9, 0x60,
   0xb2, 0xcb, 0x6c, 0xc7, 0x82, 0x6e, 0x44, 0xe1, 0x6b, 0x21, 0xe8, 0x36,
   0x29, 0xe8, 0x32, 0xc0, 0x27, 0x55, 0x4e, 0x30, 0x5e, 0xf9, 0xa5, 0x7a,
   0xed, 0x00, 0x55, 0x10, 0xf3, 0x3d, 0x82, 0x1a, 0x3c, 0xe7, 0xb5, 0xaf,
   0xeb, 0xb0, 0x56, 0xe4, 0x21, 0x48, 0x90, 0x3c, 0x2c, 0x31, 0x58, 0xab,
   0xd0, 0x88, 0x82, 0x73, 0x1b, 0x2c, 0x9a, 0x85, 0x4b, 0x3b, 0xa4, 0xa6,
   0xff, 0x47, 0x1b, 0x49, 0x20, 0x23, 0x66, 0x43, 0x12, 0xe7, 0x65, 0x41,
   0x18, 0xa3, 0xa5, 0x98, 0x8b, 0x4a, 0x12, 0x2c, 0x54, 0xe7, 0x7b, 0x62,
   0x07, 0xbc, 0xa0, 0xef, 0x71, 0x5b, 0x20, 0x7a, 0x46, 0xe4, 0x22, 0x2c,
   0x20, 0x57, 0x81, 0x58, 0x89, 0x77, 0x50, 0xf3, 0xbe, 0xa1, 0x74, 0x47,
   0x2a, 0x31, 0x03, 0x94, 0x05, 0x57, 0xc4, 0xbb, 0xa3, 0x1e, 0x9b, 0x58,
   0xc5, 0x32, 0xa5, 0x7e, 0x55, 0x4f, 0xfc, 0x97, 0x1f, 0x02, 0x9a, 0x12,
   0x8b, 0xf3, 0x44, 0x2e, 0x66, 0x1a, 0x2d, 0xb3, 0xa4, 0x2e, 0xc5, 0x45,
   0x7a, 0x98, 0x48, 0x71, 0x09, 0xaa, 0xb4, 0xc4, 0x11, 0xd6, 0x47, 0x93,
   0x28, 0xb4, 0x78, 0x36, 0xf1, 0x07, 0x62, 0x91, 0xc9, 0x03, 0x42, 0xb4,
   0x89, 0x82, 0x2f, 0x42, 0xd0, 0x68, 0x83, 0xe9, 0xc2, 0x1f, 0xbb, 0x43,
   0x8e, 0x21, 0x13, 0x58, 0xb4, 0x3e, 0x44, 0xe5, 0xac, 0xfd, 0xb3, 0x8d,
   0x74, 0xf6, 0x02, 0xc8, 0x3a, 0x2d, 0x17, 0x17, 0x86, 0x4f, 0xc0, 0x10,
   0x18, 0x58, 0xb9, 0x29, 0xc6, 0x2b, 0x75, 0xdb, 0x4d, 0x0e, 0x13, 0x06,
   0x45, 0x3b, 0x08, 0x06, 0x68, 0x7e, 0x6f, 0x56, 0xbe, 0xca, 0x46, 0x5a,
   0x43, 0x2a, 0x04, 0x57, 0x70, 0x6d, 0x39, 0x05, 0x25, 0x88, 0x87, 0xb3,
   0x27, 0xb4, 0x8b, 0x0f, 0xbc, 0x7a, 0xe3, 0x09, 0xb1, 0x4d, 0xf2, 0xac,
   0x71, 0x8c, 0xc2, 0x68, 0x2c, 0x5e, 0x7b, 0xe5, 0x9f, 0xcb, 0xeb, 0x38,
   0x84, 0x99, 0xba, 0xc6, 0x36, 0x67, 0x95, 0xac, 0x6b, 0x4f, 0x38, 0xcd,
   0x97, 0x49, 0xb2, 0x94, 0xb6, 0x5f, 0x2a, 0x2a, 0xb1, 0x7e, 0x83, 0x27,
   0xf7, 0x43, 0xa8, 0x60, 0x84, 0x33, 0xa9, 0xbb, 0x4c, 0x0d, 0xaa, 0x47,
   0x0b, 0x64, 0x29, 0x8d, 0x85, 0xaf, 0x3d, 0xa5, 0x9a, 0x48, 0x1c, 0xb1,
   0x92, 0x4c, 0x0e, 0xfe, 0x67, 0x31, 0x6f, 0x39, 0x92, 0x93, 0xb5, 0x0d,
   0x9f, 0x30, 0x8e, 0x7f, 0x20, 0x52, 0xa3, 0x77, 0x18, 0xfb, 0x27, 0x01,
   0x37, 0x4c, 0x45, 0x56, 0xc5, 0x7c, 0x90, 0x80, 0xbe, 0x73, 0x75, 0x6f,
   0xfb, 0xa7, 0xb3, 0x64, 0x71, 0x75, 0x4f, 0x22, 0xcd, 0x43, 0xb7, 0x51,
   0x1d, 0x88, 0x18, 0x46, 0x12, 0xbe, 0xff, 0x25, 0x7a, 0x27, 0x8c, 0x3b,
   0x50, 0xc8, 0x74, 0x97, 0xa2, 0x7d, 0xf9, 0x75, 0x96, 0xa9, 0xf6, 0xc2,
   0x6d, 0x62, 0x39, 0x79, 0xb3, 0x75, 0x43, 0x03, 0x25, 0x7a, 0x35, 0x6e,
   0x25, 0x33, 0x5a, 0x64, 0x44, 0x74, 0x48, 0x86, 0x10, 0x8d, 0xd2, 0xb0,
   0xdb, 0xb5, 0x64, 0xd9, 0x13, 0xbd, 0x70, 0x9b, 0x72, 0x07, 0xe2, 0x6b,
   0xc9, 0xb8, 0xc6, 0x5a, 0xf2, 0x53, 0xec, 0xb9, 0x8d, 0x46, 0xe1, 0x83,
   0xb1, 0xcc, 0x24, 0xd4, 0x06, 0x9b, 0x0a, 0x45, 0x0e, 0xaa, 0xc4, 0x24,
   0xf4, 0xfa, 0x04, 0x14, 0xdb, 0xb9, 0xcc, 0x64, 0x80, 0xdb, 0x56, 0x00,
   0xe9, 0x5c, 0x2f, 0xab, 0x35, 0x51, 0xcd, 0x50, 0x39, 0x3e, 0xd6, 0x09,
   0xec, 0x95, 0x29, 0xb0, 0xb5, 0x45, 0xb6, 0x49, 0x0a, 0x9b, 0x90, 0x6d,
   0xe1, 0x50, 0xa3, 0xdb, 0xa7, 0x98, 0x9b, 0x42, 0x05, 0x95, 0x13, 0x28,
   0x6a, 0x38, 0x3f, 0x3e, 0x40, 0xc9, 0xdd, 0xe1, 0x3f, 0xc8, 0xe6, 0x60,
   0x0d, 0x62, 0xcb, 0xb5, 0x13, 0x9e, 0x28, 0xa8, 0x01, 0x83, 0x6b, 0x29,
   0xa5, 0x5c, 0x27, 0x23, 0x30, 0x43, 0x33, 0x0a, 0x98, 0x81, 0xd8, 0x3c,
   0x81, 0x85, 0x18, 0x0e, 0x3a, 0xbe, 0x1b, 0x54, 0x52, 0xe6, 0xb5, 0x3d,
   0x1d, 0x24, 0xaf, 0xfd, 0xa4, 0x2f, 0x7e, 0x06, 0x3c, 0xd4, 0x48, 0x3d,
   0x43, 0x20, 0x14, 0x76, 0x96, 0x3f, 0xfe, 0x47, 0xb2, 0xeb, 0x00, 0x9e,
   0xa7, 0x24, 0xce, 0x37, 0x45, 0x9b, 0xfa, 0x93, 0x4f, 0x7a, 0xea, 0x0c,
   0xb0, 0xe2, 0x03, 0x15, 0xb6, 0x48, 0xfe, 0x99, 0x8b, 0xc5, 0xd6, 0x8e,
   0x12, 0x5a, 0x5f, 0xc1, 0x42, 0xae, 0x00, 0x6a, 0xa6, 0x12, 0xc5, 0x23,
   0x42, 0x50, 0x9e, 0xa3, 0x5c, 0x3c, 0xe1, 0x70, 0xc1, 0xa0, 0xd6, 0x44,
   0x61, 0x64, 0xcb, 0x94, 0xcd, 0xa8, 0x0a, 0x7e, 0x98, 0x3b, 0xb7, 0xda,
   0x5c, 0xf8, 0x28, 0xaa, 0x74, 0xd9, 0x94, 0x28]

private def acvp512EncM : List Byte :=
  [0x60, 0x76, 0x2b, 0x4f, 0xb5, 0xe7, 0xc5, 0xf3, 0xfa, 0x20, 0xa7, 0xd7,
   0x01, 0xfe, 0xa5, 0x30, 0x0d, 0x4f, 0x64, 0x15, 0x81, 0xbf, 0x92, 0xd7,
   0x00, 0x01, 0x66, 0x96, 0xe1, 0xc1, 0x31, 0x0b]

private def acvp512EncMSeed : Seed32 := FixedBytes.ofListExact acvp512EncM (by decide)

private def acvp512EncRSeed : List Byte :=
  [0x35, 0xae, 0x78, 0x4c, 0x9f, 0x62, 0x79, 0xd1, 0xbd, 0x70, 0x60, 0x99,
   0x17, 0x34, 0x79, 0x18, 0x59, 0xbe, 0x03, 0xcf, 0x65, 0x9b, 0xb0, 0x7f,
   0x29, 0x6a, 0x4f, 0x98, 0x80, 0xfb, 0x22, 0x64]

private def acvp512EncCt : List Byte :=
  [0xef, 0x36, 0xb7, 0x5f, 0x79, 0xa1, 0x57, 0x1f, 0x8b, 0xd3, 0x0d, 0xc3,
   0x2b, 0x78, 0x63, 0x1c, 0x91, 0xb9, 0xa8, 0xa0, 0x9a, 0xee, 0xdb, 0x50,
   0x48, 0x72, 0x74, 0x61, 0x81, 0x41, 0x89, 0x8a, 0xed, 0x6e, 0xca, 0x76,
   0xc1, 0xc0, 0x10, 0x4d, 0x9b, 0x0e, 0x7d, 0xe1, 0x34, 0x65, 0xa2, 0x16,
   0xd9, 0x5f, 0x0a, 0xc8, 0x33, 0xa4, 0x21, 0x85, 0xcd, 0xba, 0x4e, 0xb0,
   0xd0, 0x8d, 0x69, 0x65, 0x45, 0x08, 0x7c, 0x78, 0x4e, 0xbd, 0x2b, 0x49,
   0xeb, 0x60, 0x53, 0x5a, 0x50, 0xb9, 0x16, 0x06, 0xf0, 0x39, 0x1f, 0xad,
   0x06, 0xfa, 0x75, 0x2c, 0x12, 0xc8, 0xb9, 0xcb, 0x98, 0xbe, 0xf9, 0xd2,
   0x73, 0xa3, 0x7f, 0xe0, 0x36, 0xd8, 0x0d, 0x1c, 0xf6, 0x07, 0xfe, 0xa1,
   0xde, 0xab, 0xb6, 0xc2, 0x3c, 0x72, 0x9d, 0x3b, 0x25, 0xa5, 0xb5, 0xf6,
   0xcb, 0x98, 0xcc, 0x5e, 0xc4, 0x14, 0x80, 0x96, 0xa1, 0x29, 0x06, 0xa5,
   0x13, 0x89, 0xe5, 0xb6, 0x2a, 0x50, 0xaf, 0x11, 0x30, 0x69, 0xa0, 0xaf,
   0x80, 0x14, 0xbe, 0x0e, 0x18, 0xfd, 0x04, 0xbb, 0x08, 0xcf, 0x6d, 0x4d,
   0xd5, 0x6a, 0x3f, 0x2c, 0xba, 0xee, 0xeb, 0x44, 0x75, 0x17, 0xd7, 0x7c,
   0x8a, 0x72, 0x6c, 0x2b, 0x1e, 0x82, 0xa8, 0x11, 0xde, 0xc3, 0x70, 0x53,
   0x53, 0xde, 0xec, 0x60, 0x90, 0xc2, 0xeb, 0x93, 0x9d, 0x00, 0xc2, 0xcc,
   0x3e, 0x3d, 0x68, 0x27, 0xe8, 0x47, 0xe1, 0x38, 0x22, 0xef, 0xab, 0x4b,
   0x21, 0xb7, 0x8c, 0x3f, 0x2a, 0x06, 0xb5, 0x66, 0x3f, 0x27, 0x89, 0x62,
   0x9c, 0x5b, 0x37, 0xed, 0x96, 0x2a, 0x66, 0x76, 0x17, 0xb0, 0x20, 0xcb,
   0xbe, 0x2a, 0xcc, 0x01, 0xed, 0x33, 0x46, 0xc8, 0xf8, 0xf7, 0x98, 0x91,
   0xe0, 0x9e, 0x8f, 0x2d, 0xc5, 0xd5, 0x57, 0x1b, 0xdf, 0xdf, 0x0d, 0x96,
   0xa4, 0xe7, 0x79, 0x9c, 0x74, 0x97, 0x37, 0xa6, 0x6d, 0x62, 0x14, 0x67,
   0x80, 0x26, 0xbe, 0xd4, 0x51, 0xaa, 0x36, 0x5d, 0x78, 0x8f, 0x15, 0xef,
   0x59, 0xb7, 0x7e, 0xc9, 0x49, 0xea, 0xc1, 0xba, 0xf3, 0xde, 0x8e, 0x17,
   0x32, 0x17, 0x04, 0x75, 0xa9, 0x9f, 0xdd, 0xab, 0x2f, 0x81, 0x1d, 0x63,
   0xd3, 0xe9, 0xf2, 0xce, 0xf8, 0xe8, 0xa7, 0x27, 0x60, 0x9a, 0xcd, 0xad,
   0x6c, 0xe4, 0xe9, 0xd4, 0xa5, 0x3b, 0x28, 0x0e, 0xe5, 0x7a, 0xa0, 0x48,
   0x53, 0xe3, 0x14, 0x45, 0xdb, 0xee, 0xfe, 0x55, 0xa4, 0xeb, 0xe0, 0xa2,
   0x3f, 0xbd, 0x84, 0x1e, 0x9d, 0xc1, 0x57, 0xaf, 0x40, 0xc2, 0x5c, 0xcb,
   0x9e, 0x66, 0xf4, 0x49, 0x9a, 0xce, 0x75, 0xf1, 0xcc, 0xa3, 0xe3, 0x27,
   0xaf, 0xd8, 0x14, 0xf4, 0x1f, 0x06, 0x7c, 0x07, 0x89, 0x3c, 0x1b, 0xe3,
   0xcb, 0xb0, 0x0d, 0xc9, 0x51, 0xe7, 0x3c, 0x31, 0x76, 0x3a, 0xab, 0x0e,
   0xca, 0xb5, 0x6e, 0x40, 0x7e, 0xa7, 0xf0, 0xf6, 0x86, 0x19, 0xcc, 0x3e,
   0xf1, 0x64, 0xbd, 0x10, 0xa8, 0xc8, 0xa5, 0x7f, 0x92, 0xe9, 0x52, 0xe7,
   0x90, 0x32, 0xf7, 0x43, 0x0f, 0x7f, 0x84, 0x36, 0xad, 0x23, 0x8f, 0x32,
   0xa3, 0x9d, 0x55, 0xad, 0x02, 0xe4, 0x8e, 0x0d, 0x65, 0x60, 0x37, 0x1c,
   0x5e, 0xba, 0xee, 0xfe, 0x5e, 0x3f, 0xee, 0x5c, 0xcc, 0xc6, 0x53, 0xfe,
   0x58, 0xfd, 0x68, 0x01, 0x39, 0xcb, 0xcb, 0x38, 0x2f, 0x5f, 0x16, 0xfe,
   0x09, 0xae, 0x2e, 0x7e, 0xdb, 0xa1, 0xb4, 0xed, 0x7a, 0xdb, 0x8d, 0x82,
   0x78, 0x98, 0xe8, 0x36, 0x25, 0x9d, 0x6a, 0xa9, 0x44, 0x7e, 0xc9, 0xa8,
   0x6a, 0x75, 0x61, 0x0d, 0x66, 0xb6, 0x23, 0x24, 0xd9, 0x1b, 0xa0, 0x35,
   0x2e, 0x00, 0x54, 0x7c, 0xfd, 0xb6, 0x23, 0x66, 0x15, 0x8d, 0xe4, 0x2f,
   0x90, 0xff, 0x92, 0xaa, 0x41, 0xa0, 0xe6, 0x72, 0xc4, 0x5f, 0x67, 0x7a,
   0x9c, 0x54, 0x3f, 0x18, 0xf0, 0x68, 0xe1, 0x50, 0x49, 0x80, 0x2e, 0xd8,
   0x01, 0x2c, 0xc3, 0xf5, 0x5c, 0x7e, 0x72, 0x00, 0xaa, 0x64, 0xc3, 0x9d,
   0xaa, 0xd5, 0xc8, 0x0a, 0xbc, 0xe1, 0x91, 0x27, 0x95, 0x16, 0x60, 0xbf,
   0xc7, 0xf9, 0x09, 0x0b, 0xe9, 0xab, 0x6d, 0x16, 0xe5, 0x44, 0xb8, 0x40,
   0x3e, 0x02, 0xa0, 0xad, 0x79, 0xd3, 0x49, 0xdf, 0x47, 0x32, 0x68, 0x82,
   0xaa, 0x52, 0x37, 0x57, 0x8f, 0x12, 0xb2, 0x28, 0x75, 0x24, 0x8d, 0xfb,
   0x6a, 0xfe, 0x3d, 0xff, 0x6b, 0xe9, 0xd0, 0xcd, 0x3c, 0x42, 0x07, 0x7e,
   0xf2, 0xa8, 0x99, 0x57, 0x77, 0x27, 0xf9, 0x91, 0x9a, 0xec, 0xfc, 0x25,
   0x9b, 0x9c, 0xea, 0x4c, 0x5f, 0x58, 0xa3, 0xec, 0xe8, 0xd1, 0x90, 0x3d,
   0x90, 0xd1, 0x20, 0x26, 0x2f, 0x00, 0x13, 0x3a, 0xc7, 0xda, 0x16, 0x1c,
   0x4a, 0x08, 0x47, 0xad, 0x7c, 0xda, 0xa5, 0x15, 0xd9, 0xb9, 0x69, 0x0e,
   0xf8, 0xa7, 0xba, 0x47, 0x84, 0x08, 0xa1, 0xe0, 0x50, 0xc5, 0xdb, 0x40,
   0x09, 0x31, 0xbe, 0x74, 0x01, 0xa6, 0x52, 0x79, 0xb2, 0x03, 0xef, 0x59,
   0x63, 0x5e, 0x78, 0x23, 0xb4, 0xcc, 0xa8, 0x79, 0x80, 0xdf, 0x60, 0x40,
   0xd2, 0x35, 0xfa, 0x6c, 0x52, 0x08, 0x90, 0xde, 0xbf, 0x7f, 0x60, 0x1a,
   0x85, 0xf4, 0xa5, 0x43, 0xca, 0x33, 0x4a, 0x7e, 0x15, 0x70, 0x9f, 0xdc,
   0x6d, 0x7f, 0x86, 0x58, 0x34, 0x6e, 0x13, 0x2c, 0x9a, 0xfa, 0xc4, 0x9e,
   0x2c, 0x9b, 0x91, 0x9c, 0xef, 0x1e, 0x22, 0x2b, 0x67, 0x51, 0xc5, 0xf2,
   0x24, 0x97, 0x68, 0x9c, 0x28, 0x4e, 0x0c, 0xdb, 0x21, 0xb6, 0xa2, 0x5b,
   0x02, 0xda, 0x2e, 0xd9, 0x31, 0x36, 0xdd, 0xda, 0xcb, 0x56, 0x45, 0xd0,
   0x36, 0x4f, 0xac, 0x9b, 0x88, 0xc1, 0x72, 0x93, 0x21, 0x1e, 0x64, 0xf2]

private def acvp512EncK : List Byte :=
  [0x75, 0x07, 0x62, 0xff, 0xf9, 0x1f, 0x75, 0xf3, 0x5a, 0xf3, 0x6c, 0xda,
   0x90, 0xe5, 0xa7, 0x7d, 0x1f, 0x2c, 0x93, 0xb3, 0xf8, 0x21, 0x35, 0xf4,
   0x27, 0x9e, 0xef, 0x16, 0x9b, 0x23, 0x42, 0x70]

/-! #### Official CFRG Vector `[0]` PQ Ciphertext Literals (`ML-KEM-768` & `ML-KEM-1024`) -/

private def vec0CtPQ768 : List Byte :=
  [0xd8, 0x10, 0x18, 0xa9, 0x4f, 0x80, 0x78, 0xe0, 0x21, 0x05, 0xbe, 0xaa,
   0x81, 0x4e, 0x00, 0x33, 0x90, 0xbe, 0xfa, 0x45, 0x89, 0xbb, 0x61, 0x4f,
   0x77, 0x39, 0x7a, 0xf4, 0x2d, 0x8e, 0x81, 0x50, 0x79, 0x6f, 0x2c, 0x88,
   0xa4, 0xef, 0xca, 0x81, 0xb8, 0xcf, 0x93, 0xc0, 0xae, 0x37, 0x16, 0xc5,
   0x4e, 0xc1, 0xb0, 0x45, 0xe3, 0x87, 0x5f, 0x38, 0xc2, 0xdd, 0x12, 0xd7,
   0xf7, 0x17, 0xbd, 0x7f, 0xb7, 0x01, 0xa9, 0xfe, 0xcd, 0xa5, 0xed, 0x8b,
   0x76, 0x4c, 0x9a, 0x35, 0xd4, 0xa5, 0xc1, 0xd8, 0x93, 0x0f, 0x60, 0x71,
   0xf6, 0x53, 0xee, 0xbb, 0x2d, 0x1a, 0xfa, 0x77, 0xde, 0xbb, 0x83, 0x02,
   0xd1, 0x6f, 0x17, 0xe0, 0xf5, 0xf3, 0x92, 0x0a, 0x71, 0xa4, 0xd4, 0x9b,
   0xea, 0xfa, 0x0e, 0x1c, 0x7e, 0x44, 0x3f, 0x8a, 0xbc, 0xa6, 0x4a, 0x65,
   0xa9, 0xe8, 0x1a, 0x97, 0xe7, 0x35, 0x7b, 0xf9, 0x02, 0x57, 0x33, 0x63,
   0xc0, 0xe1, 0xa1, 0x2e, 0x52, 0x28, 0x03, 0x68, 0x28, 0xe3, 0xf7, 0x59,
   0x12, 0x1f, 0xad, 0xa9, 0x24, 0x41, 0xfe, 0x33, 0x4e, 0x85, 0xd7, 0x93,
   0x47, 0xe4, 0x70, 0xd2, 0xfe, 0xd9, 0x45, 0x54, 0x1d, 0x83, 0x2c, 0x54,
   0xba, 0xaa, 0x3c, 0xb7, 0x52, 0x6c, 0x38, 0x53, 0x95, 0x4d, 0xb4, 0xf7,
   0x35, 0x47, 0xcc, 0x7c, 0x27, 0xfd, 0x38, 0x39, 0x8b, 0xfa, 0x77, 0x04,
   0x95, 0x2c, 0xb8, 0x41, 0xe3, 0x8b, 0x27, 0x0e, 0x4d, 0xb7, 0x43, 0x5f,
   0x0e, 0xe2, 0x2f, 0x57, 0xd7, 0xad, 0x32, 0x70, 0xbd, 0x0c, 0x88, 0xe7,
   0x1b, 0x4b, 0x86, 0x4c, 0xf2, 0x27, 0x7c, 0x65, 0xda, 0xa1, 0x0a, 0x6d,
   0xad, 0x4c, 0x7a, 0xbe, 0xcd, 0x95, 0xcc, 0x4e, 0xbe, 0xc3, 0x9c, 0x08,
   0x40, 0x4b, 0x52, 0x2e, 0x4e, 0xcc, 0x15, 0x45, 0x71, 0x3f, 0x76, 0xbe,
   0xbd, 0x3b, 0x5a, 0x0f, 0x2f, 0xeb, 0x34, 0x61, 0x93, 0x60, 0x65, 0xdb,
   0xd1, 0x3f, 0x6a, 0x1f, 0x61, 0xe1, 0xb1, 0x42, 0xa2, 0xaf, 0x2e, 0x5a,
   0x48, 0x2b, 0xa2, 0xc5, 0x0c, 0xf0, 0x31, 0x70, 0x49, 0xc0, 0xb3, 0xbf,
   0xd6, 0xd5, 0xe9, 0x24, 0x0e, 0xba, 0x91, 0x11, 0xd2, 0x03, 0x0f, 0xde,
   0xa1, 0x7e, 0x33, 0xb6, 0x52, 0x40, 0x20, 0xd3, 0x0b, 0x0c, 0x4f, 0x80,
   0x69, 0x28, 0x5f, 0x3a, 0x6c, 0xa2, 0x67, 0xd2, 0x87, 0xd0, 0x1e, 0x82,
   0x7d, 0x84, 0x22, 0xbf, 0x54, 0x26, 0xe1, 0x16, 0x88, 0xbf, 0xc7, 0x37,
   0x56, 0xaf, 0x18, 0x41, 0xb1, 0xc8, 0x7e, 0x12, 0x6c, 0xb5, 0x0c, 0x91,
   0x4b, 0x5b, 0x2b, 0x86, 0x73, 0x48, 0x8a, 0xd3, 0xb0, 0x74, 0xca, 0xd7,
   0x7a, 0x38, 0x40, 0xeb, 0x12, 0xdd, 0x68, 0x8f, 0x31, 0x3e, 0xe1, 0xe9,
   0xff, 0x8c, 0x47, 0x9a, 0x67, 0x8f, 0x27, 0x63, 0x56, 0xfc, 0x9d, 0x65,
   0xe1, 0xd5, 0xb4, 0xc1, 0xe9, 0x85, 0x5b, 0x41, 0x75, 0xdb, 0x14, 0x4f,
   0x77, 0x67, 0xc1, 0x20, 0x61, 0x76, 0x91, 0x90, 0xfe, 0x6b, 0x5e, 0x51,
   0x56, 0x3b, 0x91, 0xf9, 0x4d, 0x13, 0x1a, 0x2b, 0x79, 0x6b, 0xd2, 0x98,
   0x0e, 0xd0, 0xda, 0xb4, 0xae, 0x7a, 0x71, 0x10, 0xe9, 0x20, 0x00, 0x7a,
   0x75, 0x71, 0x58, 0xa5, 0xeb, 0x86, 0x62, 0xcb, 0xf8, 0x9d, 0xdf, 0xfe,
   0x9d, 0x81, 0x96, 0x82, 0x13, 0x13, 0xcd, 0xc0, 0x01, 0x08, 0x85, 0x3f,
   0xc4, 0x74, 0x6b, 0x11, 0x1d, 0x5b, 0x56, 0xda, 0x63, 0x8d, 0x8e, 0xd2,
   0x97, 0x39, 0x18, 0x96, 0x0f, 0x5d, 0xfe, 0x93, 0xea, 0xd3, 0xae, 0x52,
   0x1e, 0x95, 0x7c, 0xec, 0x3c, 0x8d, 0x84, 0x3e, 0x8f, 0xce, 0x23, 0x4c,
   0x70, 0xad, 0x05, 0x51, 0x77, 0xf2, 0x35, 0x43, 0x9d, 0x60, 0x98, 0xbd,
   0xd7, 0x71, 0xb1, 0xcf, 0xcf, 0xad, 0xaa, 0xb4, 0xf5, 0x0a, 0x73, 0x78,
   0x18, 0x5c, 0x62, 0x40, 0x9f, 0x38, 0x3c, 0x8f, 0xf6, 0x58, 0xc2, 0xa2,
   0xaf, 0x66, 0x49, 0x8c, 0xfd, 0x81, 0xe9, 0x62, 0x76, 0x6a, 0xc6, 0xb7,
   0x74, 0xe8, 0x84, 0x24, 0xfb, 0x4f, 0x33, 0x18, 0x37, 0xd0, 0xa2, 0x85,
   0x02, 0x70, 0x84, 0x77, 0xca, 0xf8, 0x78, 0x0a, 0x15, 0x6d, 0x72, 0x3f,
   0x68, 0xfc, 0xa7, 0x91, 0xe1, 0xcd, 0x23, 0x97, 0xbf, 0xc2, 0xb2, 0x4c,
   0x77, 0xc7, 0x65, 0xd9, 0xb2, 0xaf, 0x36, 0xf7, 0x32, 0xd5, 0x21, 0x07,
   0x51, 0x7e, 0xfd, 0x81, 0x57, 0xb2, 0x83, 0xb4, 0x40, 0xa6, 0x13, 0xf7,
   0x56, 0xc3, 0x64, 0xca, 0x10, 0x89, 0x71, 0xa8, 0x87, 0x81, 0x99, 0xa9,
   0x3f, 0x26, 0x0b, 0xae, 0xc3, 0xe8, 0x50, 0x03, 0x3c, 0xc0, 0x32, 0xc2,
   0xe5, 0x3f, 0x82, 0x35, 0x76, 0xaf, 0xfb, 0x4d, 0x3b, 0x11, 0x6e, 0x2d,
   0x16, 0x04, 0x91, 0x52, 0xc3, 0x5a, 0xaa, 0x26, 0x3a, 0xb3, 0x76, 0xf0,
   0xad, 0x5e, 0xde, 0x6a, 0x74, 0x96, 0x07, 0xa2, 0x83, 0xe3, 0x01, 0x6e,
   0x62, 0x19, 0x1c, 0x0e, 0x8f, 0xde, 0x33, 0xe7, 0x18, 0xcd, 0x98, 0x95,
   0x91, 0xc9, 0xa2, 0x05, 0xd6, 0x08, 0xd9, 0x9f, 0xcb, 0x8a, 0x74, 0x71,
   0x60, 0x3d, 0x71, 0x6c, 0xb0, 0x1b, 0x56, 0x32, 0x8d, 0x7d, 0x88, 0x0a,
   0xec, 0x28, 0x51, 0xf4, 0xe6, 0xd8, 0xb5, 0x01, 0x6c, 0x25, 0x64, 0x7e,
   0x90, 0x26, 0xeb, 0xb4, 0x41, 0x54, 0x3e, 0x80, 0x12, 0xdb, 0xfc, 0xf0,
   0x78, 0xd4, 0x01, 0x2b, 0x8c, 0x39, 0x18, 0x4d, 0xd6, 0x4f, 0x38, 0x21,
   0xb4, 0x77, 0x4a, 0xe4, 0xe3, 0x63, 0x65, 0xf8, 0xba, 0xf2, 0xbd, 0x1f,
   0x66, 0x67, 0xc0, 0x17, 0xa1, 0xe6, 0x5f, 0xf8, 0xa1, 0x55, 0x44, 0x58,
   0xfb, 0x3f, 0x36, 0x7c, 0x02, 0x72, 0x17, 0x52, 0xbf, 0xa5, 0x6f, 0xc7,
   0xfd, 0x56, 0x6a, 0xe9, 0x5f, 0xfb, 0x20, 0x8f, 0x91, 0x9e, 0xf1, 0x2f,
   0x4c, 0xf8, 0xa2, 0xfd, 0xd1, 0x41, 0xa8, 0xdf, 0x55, 0x9b, 0xdd, 0xb7,
   0xb8, 0xd1, 0xf0, 0x4e, 0xe6, 0xd4, 0xcf, 0x78, 0x05, 0xd1, 0x42, 0x98,
   0x9c, 0xaf, 0x21, 0x6d, 0xfa, 0xe9, 0x85, 0xfa, 0xaa, 0xb9, 0x97, 0x4f,
   0x6d, 0x9f, 0x8a, 0xa1, 0x12, 0x90, 0x84, 0xdb, 0x8d, 0xb9, 0x12, 0xb1,
   0x65, 0x5f, 0x59, 0x5f, 0xfb, 0xaa, 0x66, 0x49, 0x1a, 0xb4, 0x65, 0x5f,
   0xd7, 0x34, 0xcf, 0xd4, 0xbb, 0x0c, 0x02, 0x89, 0xd4, 0xbc, 0xc8, 0xfc,
   0x5e, 0x99, 0x43, 0xb3, 0x51, 0xcb, 0x14, 0x7c, 0x8d, 0xb0, 0x59, 0xa2,
   0x40, 0x04, 0xd1, 0xc3, 0xe3, 0xbb, 0x4c, 0x14, 0xa8, 0x81, 0xe5, 0x10,
   0x1a, 0xcb, 0x73, 0x6c, 0x65, 0xc5, 0xd5, 0x79, 0xac, 0xb6, 0x7e, 0xe8,
   0x5a, 0x56, 0x02, 0x77, 0xb4, 0x33, 0x38, 0xfe, 0x79, 0xd3, 0x4b, 0x77,
   0x2c, 0x5d, 0xa0, 0x01, 0xda, 0x3b, 0x5a, 0x33, 0x83, 0xdd, 0x81, 0x31,
   0x9a, 0x0b, 0x45, 0x42, 0xe6, 0xd7, 0xe4, 0x6e, 0xed, 0x53, 0x14, 0xcc,
   0x70, 0xeb, 0x23, 0x1d, 0xe2, 0x7b, 0x6e, 0x76, 0x0d, 0xb5, 0x98, 0xba,
   0x19, 0x99, 0x5c, 0xf6, 0x9b, 0xe0, 0xe4, 0x45, 0x8e, 0x35, 0xf3, 0xf2,
   0x74, 0xac, 0xa2, 0x45, 0x5d, 0x43, 0xfe, 0x33, 0x44, 0xe1, 0x83, 0xc6,
   0xdc, 0x47, 0xc8, 0x57, 0xdb, 0xe9, 0x90, 0x7b, 0x41, 0xe4, 0x10, 0x06,
   0xd9, 0x1b, 0x25, 0xad, 0xca, 0xfc, 0x09, 0x8f, 0xe6, 0x6f, 0x75, 0x54,
   0xbe, 0x8d, 0xad, 0x49, 0x3c, 0x4f, 0x4b, 0x1d, 0xbf, 0x7a, 0x51, 0x46,
   0x41, 0x39, 0xdb, 0x47, 0x4a, 0xfa, 0xb5, 0x57, 0x2f, 0x92, 0xa2, 0x23,
   0x2b, 0x59, 0xbe, 0x56, 0xa7, 0x2c, 0x05, 0x05, 0x14, 0x9d, 0xae, 0x5c,
   0xde, 0x1e, 0x60, 0x28, 0x77, 0x03, 0x7d, 0xe7, 0x80, 0x2b, 0x5f, 0x6f,
   0xa4, 0x7a, 0x4c, 0x9a, 0x3e, 0x52, 0xd6, 0xca, 0x15, 0x33, 0x99, 0x20,
   0x25, 0x4e, 0x9f, 0xfb, 0x53, 0xc7, 0xb8, 0x34, 0xcc, 0x02, 0x88, 0xed,
   0x99, 0x05, 0xa1, 0x84, 0x1e, 0x93, 0x90, 0xea, 0x94, 0xa8, 0x89, 0x8b,
   0xd4, 0xc6, 0xb6, 0xd6, 0x02, 0x7e, 0x4d, 0x43, 0xc7, 0x86, 0x72, 0x42,
   0x51, 0x5b, 0xbe, 0xef, 0xe1, 0x23, 0x40, 0xfc]

private def vec0CtPQ1024 : List Byte :=
  [0xdc, 0x63, 0xd1, 0x8b, 0xb9, 0x71, 0x5f, 0xb6, 0xe3, 0xba, 0x71, 0xcb,
   0x43, 0x9f, 0xcd, 0x33, 0x77, 0xa7, 0x53, 0x05, 0xcc, 0x9b, 0x14, 0x4e,
   0x67, 0x58, 0xbf, 0x57, 0x94, 0xa2, 0x72, 0xe6, 0xb4, 0xa0, 0xda, 0x33,
   0x23, 0x4c, 0x0a, 0xc1, 0xbb, 0x5b, 0x4e, 0x60, 0xe4, 0xc8, 0x2e, 0xb1,
   0xfb, 0x78, 0x0d, 0x59, 0xe4, 0xe4, 0x61, 0x66, 0x41, 0xa0, 0x59, 0x5b,
   0xa0, 0x31, 0xe3, 0xae, 0x69, 0xd9, 0x71, 0xdc, 0xd5, 0xff, 0xf1, 0x4e,
   0x21, 0x73, 0x1a, 0x8e, 0x1a, 0x22, 0x1f, 0x46, 0xc7, 0x82, 0x0d, 0x21,
   0x46, 0x30, 0xb7, 0x07, 0xfa, 0x1b, 0x0d, 0xe3, 0xa4, 0x84, 0x69, 0x8f,
   0x3d, 0x49, 0xe0, 0xa7, 0x5f, 0x12, 0x12, 0xb8, 0xc4, 0x2d, 0x33, 0x0d,
   0xd9, 0x09, 0xf1, 0x5e, 0xac, 0x04, 0x02, 0xf1, 0x9e, 0xe7, 0x7f, 0xba,
   0x94, 0x47, 0xe1, 0xc4, 0x43, 0x04, 0xb0, 0xd8, 0xc3, 0x71, 0xc1, 0x7c,
   0x55, 0x49, 0xfd, 0xbd, 0xec, 0x1e, 0x0a, 0x2e, 0x7b, 0xe9, 0xf5, 0x77,
   0xd7, 0xa4, 0xb5, 0xb2, 0x61, 0x8d, 0x9b, 0xa6, 0x7a, 0xb9, 0x5a, 0x02,
   0x97, 0xcd, 0x5c, 0x5a, 0x13, 0xc8, 0x9c, 0xc5, 0xa5, 0x7c, 0xbd, 0x9a,
   0x8a, 0xe3, 0x8d, 0x66, 0x45, 0x5c, 0x9a, 0x3d, 0x2b, 0xc5, 0x5b, 0x49,
   0x87, 0x75, 0xfe, 0xe2, 0xf6, 0xdc, 0x22, 0x4d, 0x37, 0x6d, 0x5f, 0x52,
   0x6a, 0x83, 0x54, 0xc8, 0xed, 0x72, 0x4f, 0x60, 0x33, 0x7e, 0x90, 0x0b,
   0x85, 0x62, 0x79, 0x72, 0x38, 0x3e, 0x1f, 0xd9, 0x87, 0xd4, 0x07, 0xa8,
   0x83, 0x40, 0x05, 0x81, 0x4a, 0x4f, 0xdc, 0x94, 0xc9, 0x47, 0xe5, 0xf3,
   0x47, 0x14, 0x59, 0x28, 0x8c, 0xfb, 0x12, 0x79, 0x52, 0xb3, 0x20, 0x8f,
   0x10, 0xc9, 0x14, 0x20, 0x0b, 0xba, 0xac, 0x5f, 0xce, 0xbd, 0x2b, 0xc9,
   0xe2, 0x84, 0x84, 0x92, 0xba, 0xb1, 0x7b, 0x92, 0x88, 0xca, 0x8b, 0x81,
   0xd1, 0xc2, 0xac, 0x95, 0x22, 0xdc, 0xc0, 0xb6, 0xd5, 0xf5, 0x1e, 0x10,
   0xf3, 0xaf, 0xbb, 0x5d, 0x65, 0xfb, 0xf9, 0x19, 0xed, 0xef, 0x63, 0x23,
   0xc4, 0xe9, 0x2c, 0x6b, 0x06, 0x90, 0xc1, 0x0d, 0xb2, 0x5a, 0x91, 0x82,
   0xde, 0x9e, 0x91, 0x9e, 0xa1, 0xb3, 0xe6, 0x5a, 0xe6, 0x15, 0x06, 0x35,
   0xd5, 0x18, 0x0e, 0xbd, 0x7d, 0x23, 0xa2, 0x26, 0x48, 0x28, 0xbc, 0x3e,
   0xe1, 0xfd, 0x34, 0xdb, 0xa1, 0x92, 0x4a, 0xd0, 0xdb, 0x30, 0xc7, 0x47,
   0xe0, 0x5b, 0xaa, 0x91, 0x48, 0xf1, 0xa0, 0x32, 0x76, 0x9c, 0x68, 0x5e,
   0x04, 0x66, 0x5f, 0xd8, 0x02, 0xa7, 0x9c, 0x46, 0x24, 0xf6, 0x9a, 0x91,
   0x98, 0xa4, 0x26, 0xea, 0xc1, 0xb2, 0x17, 0xd9, 0x03, 0xcd, 0xac, 0xf8,
   0x84, 0x4e, 0x73, 0x36, 0x5f, 0x3a, 0x21, 0x9a, 0x70, 0x0d, 0xda, 0x27,
   0xed, 0xf6, 0xbe, 0xa3, 0x36, 0x02, 0x61, 0x7c, 0x5f, 0xd1, 0x05, 0xb3,
   0x01, 0xb8, 0x84, 0xbf, 0xaa, 0xa1, 0x16, 0x3b, 0x79, 0x1e, 0xc0, 0x9f,
   0x82, 0x52, 0x3f, 0xef, 0x65, 0xc8, 0x7b, 0x75, 0xed, 0x06, 0x3c, 0xeb,
   0x12, 0x77, 0x29, 0xb8, 0x2c, 0x87, 0x12, 0xe1, 0xf4, 0x1b, 0x54, 0x7d,
   0x09, 0x5f, 0x55, 0xee, 0x71, 0xf3, 0xf8, 0xb4, 0x7a, 0x30, 0x6c, 0xb5,
   0xd9, 0xbd, 0xd8, 0x17, 0x85, 0x4c, 0x74, 0xa4, 0x2e, 0xeb, 0xf9, 0x34,
   0xa1, 0x13, 0x6d, 0xea, 0x3f, 0xbc, 0x54, 0x6a, 0xd8, 0xce, 0x51, 0xb3,
   0x17, 0x19, 0x13, 0x72, 0x2f, 0x08, 0xb0, 0x26, 0x1d, 0x19, 0x75, 0x90,
   0x34, 0x2b, 0xfe, 0x41, 0x08, 0xdc, 0xb0, 0x8c, 0x62, 0xa9, 0x86, 0x10,
   0xcb, 0xfb, 0x8d, 0x3b, 0x28, 0x31, 0xf5, 0x6d, 0xca, 0xc2, 0x22, 0x0e,
   0x29, 0xa5, 0x81, 0x1f, 0x38, 0xf0, 0x82, 0x4f, 0x21, 0xa6, 0xcb, 0xeb,
   0xc6, 0x4f, 0xd8, 0x9a, 0x09, 0xb1, 0x10, 0xdf, 0xfb, 0xe0, 0x37, 0x99,
   0xff, 0xc7, 0x4f, 0xe5, 0x65, 0xc8, 0x0d, 0xbf, 0x6a, 0x66, 0xac, 0xd7,
   0xbf, 0xd1, 0x4c, 0xb9, 0x0a, 0xcb, 0xa0, 0x34, 0x05, 0xa7, 0x98, 0x2d,
   0x4c, 0x1c, 0x68, 0xca, 0xa7, 0x5f, 0x8b, 0x72, 0xe4, 0xdd, 0x64, 0x01,
   0xd7, 0xdc, 0xe4, 0xdb, 0x4f, 0x6b, 0x82, 0x0a, 0x78, 0x86, 0xa6, 0x04,
   0xb6, 0x6b, 0x4e, 0x5b, 0x9e, 0xea, 0x5e, 0x5e, 0xdd, 0xc2, 0xbc, 0xa4,
   0x58, 0xa2, 0x59, 0x77, 0xbd, 0x1f, 0x02, 0x87, 0x4c, 0x5d, 0x9d, 0xaf,
   0x2b, 0xaf, 0x56, 0xb3, 0x04, 0x0f, 0x24, 0xce, 0x7f, 0xe1, 0x4c, 0xc1,
   0x4d, 0x61, 0xc7, 0x96, 0x0d, 0xb4, 0xde, 0xcb, 0x37, 0xd9, 0x77, 0x9c,
   0x8e, 0x36, 0xd6, 0x9a, 0x77, 0x63, 0x06, 0x6d, 0x8c, 0x11, 0x49, 0x31,
   0x2d, 0x26, 0x88, 0x7a, 0x69, 0x3d, 0xc2, 0x22, 0xda, 0xa8, 0x92, 0xdd,
   0x00, 0xcd, 0x8f, 0x3a, 0x55, 0x8c, 0xf6, 0x05, 0xe4, 0xc6, 0x5c, 0x01,
   0x1c, 0x2e, 0x9f, 0x0d, 0x67, 0x1b, 0xa1, 0x0a, 0xf2, 0xbb, 0x90, 0xee,
   0x03, 0x51, 0xae, 0x50, 0x78, 0xeb, 0x78, 0x78, 0x39, 0x9e, 0xc9, 0xeb,
   0x4a, 0xce, 0x87, 0xa6, 0x82, 0x69, 0x61, 0x8b, 0xda, 0x12, 0xa7, 0xae,
   0xd6, 0xfd, 0xa0, 0x38, 0x54, 0x96, 0xc5, 0xd1, 0x0a, 0xc3, 0x6b, 0x35,
   0x25, 0x5f, 0x4a, 0x31, 0xed, 0xfa, 0x8a, 0x2c, 0x51, 0x6b, 0x65, 0xc6,
   0x34, 0x31, 0x01, 0x3e, 0xd4, 0x90, 0x9e, 0xc7, 0xa7, 0x87, 0xa5, 0xef,
   0xb9, 0xd3, 0xc3, 0x88, 0x7b, 0x80, 0xac, 0x18, 0xa4, 0x49, 0x34, 0xb6,
   0x55, 0x9b, 0xd8, 0xa8, 0x4b, 0x18, 0xe8, 0x6f, 0xa1, 0xb0, 0xb9, 0xe1,
   0xd9, 0xf9, 0x2b, 0xa4, 0x95, 0xba, 0x55, 0x95, 0xd8, 0x2e, 0x50, 0x95,
   0x61, 0x2b, 0x79, 0xe8, 0x05, 0x15, 0x4b, 0xf4, 0x28, 0xa7, 0x07, 0x16,
   0x62, 0xc7, 0xce, 0xfb, 0x64, 0x50, 0x16, 0x5c, 0x6f, 0x8f, 0x69, 0x54,
   0xc3, 0x72, 0x19, 0xbf, 0xf4, 0xa4, 0x98, 0x94, 0xa8, 0xaa, 0x37, 0xf9,
   0x40, 0xa4, 0x0f, 0x4e, 0xc9, 0x42, 0xc2, 0x81, 0xe6, 0xc4, 0x7e, 0xa4,
   0x08, 0x19, 0x99, 0x27, 0xa7, 0x24, 0xff, 0x1c, 0x74, 0x60, 0xfc, 0x8f,
   0xd4, 0x7a, 0x98, 0xd0, 0xc9, 0xd4, 0xd1, 0xf0, 0x79, 0x94, 0xd8, 0x08,
   0x4f, 0x6e, 0x08, 0x49, 0x35, 0xad, 0x7c, 0x29, 0x85, 0x28, 0x2f, 0xab,
   0xd5, 0xca, 0x13, 0xb9, 0x42, 0xe1, 0x0d, 0x35, 0x27, 0x8f, 0x4f, 0xf4,
   0xcb, 0x1c, 0xb9, 0x6f, 0x3c, 0x86, 0x24, 0x10, 0xe7, 0x91, 0x44, 0xa4,
   0x6b, 0x4d, 0xb1, 0xa3, 0xc3, 0xd4, 0xd6, 0x30, 0x18, 0xec, 0x5c, 0x01,
   0xca, 0x48, 0xcb, 0x67, 0x08, 0x14, 0x82, 0xe7, 0xd4, 0x34, 0xb4, 0xab,
   0xe5, 0xfa, 0x30, 0x71, 0xf2, 0xfb, 0xb5, 0x33, 0xf7, 0x45, 0x60, 0x2b,
   0x0d, 0xa6, 0x18, 0x3b, 0x28, 0xe6, 0xc5, 0xdf, 0xa4, 0x2d, 0xab, 0x7a,
   0xe0, 0xbb, 0xbf, 0x76, 0x38, 0xe1, 0x06, 0xbe, 0x1b, 0xd7, 0x31, 0x2c,
   0xba, 0x39, 0x9e, 0x08, 0xc9, 0x6d, 0xbd, 0x69, 0xa1, 0x28, 0xa2, 0xfa,
   0xce, 0x2d, 0x4a, 0x02, 0x95, 0x15, 0x33, 0xa2, 0x5e, 0x82, 0xfe, 0x63,
   0xd0, 0xaa, 0xaa, 0x2e, 0x8c, 0x75, 0x15, 0x02, 0x15, 0xc9, 0x3a, 0xb0,
   0x6c, 0x22, 0xf9, 0xca, 0xb8, 0xd1, 0xca, 0xe7, 0x42, 0x4f, 0x8b, 0xaa,
   0x09, 0xb3, 0x26, 0x0e, 0xcf, 0xa3, 0xc7, 0xc8, 0xd5, 0x5a, 0x27, 0x6b,
   0x4b, 0x31, 0x7f, 0x72, 0xec, 0x86, 0xb1, 0xb1, 0x45, 0xa6, 0x3a, 0xca,
   0x83, 0xef, 0x8c, 0x12, 0x04, 0xd8, 0xab, 0x0c, 0x96, 0xea, 0x3f, 0x74,
   0x2d, 0xe3, 0x9d, 0xb4, 0x70, 0x20, 0x61, 0x6e, 0x13, 0x92, 0x85, 0x81,
   0x4f, 0x18, 0x80, 0x29, 0xac, 0xe4, 0x58, 0x7f, 0x14, 0xcf, 0x12, 0xb5,
   0xed, 0x81, 0x08, 0x6d, 0x82, 0x13, 0xcf, 0x8c, 0xb5, 0x78, 0x34, 0x1e,
   0x04, 0xe1, 0x6f, 0x51, 0x9b, 0x77, 0xff, 0x4c, 0x26, 0x44, 0xa5, 0x73,
   0x26, 0x39, 0xd6, 0x58, 0xd0, 0xc4, 0xea, 0xf9, 0x92, 0xbd, 0x7d, 0xbd,
   0x50, 0x11, 0xb7, 0x00, 0xa5, 0xfa, 0x63, 0xdc, 0x1b, 0x24, 0xa8, 0x4a,
   0x3c, 0x80, 0x65, 0x6b, 0xab, 0x57, 0x05, 0xdc, 0x3a, 0x74, 0x31, 0x2c,
   0x80, 0xe8, 0xbd, 0xb2, 0x4a, 0x7a, 0xc6, 0xe2, 0x7b, 0xcb, 0x8c, 0x07,
   0xec, 0xe6, 0x2c, 0x6e, 0x57, 0x77, 0xdd, 0x3d, 0xc0, 0x65, 0x71, 0x81,
   0xf4, 0x40, 0xc7, 0x52, 0x4d, 0x90, 0x7d, 0xd2, 0x79, 0x50, 0xbc, 0xb2,
   0x52, 0xae, 0xf7, 0xf8, 0xcb, 0xf4, 0x53, 0xce, 0xe3, 0xfe, 0x31, 0x43,
   0xa6, 0x65, 0x07, 0x2c, 0x78, 0x7c, 0xea, 0x76, 0xde, 0x32, 0x3a, 0xa4,
   0x15, 0x37, 0xdf, 0x2f, 0x3a, 0x40, 0xa5, 0x18, 0xa6, 0x94, 0xb9, 0x18,
   0x95, 0x3b, 0xde, 0x8d, 0x57, 0x08, 0x4e, 0x32, 0xd3, 0xb1, 0xfd, 0xcf,
   0x9d, 0x15, 0x3e, 0x73, 0xf0, 0x26, 0x24, 0xbe, 0xaf, 0x6e, 0xbe, 0x23,
   0xe6, 0x82, 0x8a, 0x6a, 0x48, 0x95, 0x83, 0x49, 0x4f, 0x3c, 0xd7, 0x90,
   0xfc, 0x96, 0xbb, 0x6f, 0x5d, 0x8b, 0x19, 0x84, 0x02, 0x96, 0x5e, 0x2e,
   0x66, 0x8e, 0x65, 0x81, 0xe7, 0xcf, 0x1c, 0x8a, 0x47, 0xa9, 0x21, 0x98,
   0x38, 0x8f, 0x2b, 0x4c, 0xd3, 0x8d, 0xf6, 0x60, 0xf0, 0xdd, 0xd4, 0x8a,
   0xd1, 0x26, 0x81, 0x9c, 0x44, 0x35, 0xaf, 0x3a, 0x12, 0xc8, 0x91, 0x13,
   0xd7, 0x78, 0xac, 0x54, 0x4f, 0xd8, 0x07, 0x9c, 0xb8, 0xaa, 0xa9, 0x7d,
   0x2f, 0xf1, 0xb6, 0x08, 0xda, 0x57, 0x4c, 0x4d, 0xcd, 0x87, 0xf4, 0x97,
   0x93, 0x90, 0xde, 0x3b, 0xe4, 0x05, 0xf0, 0xe4, 0x77, 0x88, 0xdd, 0x0b,
   0x01, 0x66, 0x28, 0x05, 0x07, 0x9f, 0xd7, 0x3c, 0x64, 0xe9, 0x27, 0x8c,
   0x03, 0x65, 0x44, 0xad, 0xd3, 0x69, 0x4c, 0x83, 0x8b, 0xfc, 0xfb, 0x08,
   0xc8, 0xa5, 0xef, 0xb0, 0x95, 0x49, 0x44, 0x21, 0x23, 0xea, 0xa5, 0x9f,
   0xa3, 0x0f, 0xbb, 0x91, 0x98, 0x10, 0x5f, 0x6b, 0xe0, 0x01, 0x63, 0xba,
   0xc0, 0x76, 0x19, 0x3f, 0x67, 0x21, 0xc5, 0x39, 0x71, 0x41, 0x08, 0xbb,
   0xfa, 0xe1, 0x67, 0xf5, 0xdb, 0x80, 0x85, 0xc5, 0x83, 0x86, 0x18, 0xf3,
   0x2a, 0x96, 0x8b, 0xbb, 0x25, 0xc4, 0x06, 0x45, 0xa1, 0x7c, 0x17, 0xb9,
   0xbe, 0xc6, 0x4a, 0xea, 0x45, 0x83, 0x2e, 0xec, 0x5a, 0xdc, 0x25, 0xb5,
   0x3e, 0x67, 0x7f, 0x67, 0x56, 0x6f, 0xbf, 0x5c, 0xe2, 0xd9, 0x19, 0x3a,
   0x06, 0xbd, 0x9b, 0x47, 0x7e, 0x60, 0x1d, 0x58, 0x9b, 0x25, 0xf4, 0x22,
   0xde, 0xfc, 0x49, 0x10, 0x52, 0x52, 0xcd, 0x9c, 0xa6, 0xad, 0xcb, 0xb3,
   0x6b, 0xe8, 0xa0, 0x1a, 0x84, 0x72, 0xb4, 0xd4, 0x63, 0xf6, 0x55, 0xbe,
   0x14, 0xcc, 0xff, 0x9b, 0x05, 0x71, 0xa2, 0x04, 0x8e, 0x31, 0xc1, 0x4b,
   0x9b, 0x23, 0xe2, 0xd4, 0x3f, 0xaf, 0xa3, 0xf8, 0x5e, 0xce, 0x6f, 0xd4,
   0x18, 0x96, 0xcc, 0x5c, 0x68, 0x99, 0x3d, 0xba, 0xa9, 0x26, 0xf2, 0x85,
   0xec, 0x94, 0xc7, 0x28, 0x87, 0xde, 0x95, 0x64, 0x88, 0x1d, 0x73, 0x5c,
   0x05, 0xf8, 0x3a, 0xa4, 0x74, 0xb3, 0xd4, 0xcd, 0x13, 0x3a, 0x63, 0x0a,
   0xc6, 0x38, 0x50, 0x77, 0x1c, 0xb5, 0x27, 0x0f, 0x6c, 0xb7, 0xa3, 0x91,
   0x17, 0x0d, 0x66, 0xaf, 0x3e, 0x49, 0x01, 0xb6, 0xeb, 0x02, 0x53, 0xf3,
   0xf3, 0x4e, 0xf5, 0x7d, 0x6b, 0xab, 0xd9, 0x7a, 0xa9, 0x9c, 0xe7, 0x18,
   0xc3, 0xbc, 0xb5, 0x3f, 0xf1, 0x3d, 0x40, 0x28, 0xa0, 0xc9, 0x43, 0xbb,
   0x96, 0x81, 0x10, 0x6c, 0xe1, 0x76, 0x24, 0x2c, 0xcc, 0xb7, 0x5d, 0xf1,
   0xd3, 0xf8, 0xd3, 0x70, 0x6e, 0x5b, 0x06, 0x8b]

private def vec0CtU768 (i : Fin 3) : List ℕ :=
  unpackWidthFast 10 ((vec0CtPQ768.drop (i.val * 320)).take 320)

private def vec0CtV768 : List ℕ := unpackWidthFast 4 (vec0CtPQ768.drop 960)

private def vec0CtPQ768Tampered : List Byte :=
  (List.ofFn fun i : Fin 3 => packWidthBytes 10 (vec0CtU768 i)).flatten ++
    packWidthBytes 4 (bumpHeadMod 4 vec0CtV768)

private def vec0CtU1024 (i : Fin 4) : List ℕ :=
  unpackWidthFast 11 ((vec0CtPQ1024.drop (i.val * 352)).take 352)

private def vec0CtV1024 : List ℕ := unpackWidthFast 5 (vec0CtPQ1024.drop 1408)

private def vec0CtPQ1024Tampered : List Byte :=
  (List.ofFn fun i : Fin 4 => packWidthBytes 11 (vec0CtU1024 i)).flatten ++
    packWidthBytes 5 (bumpHeadMod 5 vec0CtV1024)

/-! #### Per-Row Kernel-Verified Computational Facts (`decide +kernel`) -/

private theorem acvp512_g1_eq :
    evalByteSpongeFast Keccak.sha3512Layout 0x06
      (acvp512KgSeedRec.d.toList ++ [⟨2, by decide⟩]) 64 = acvp512Rho ++ acvp512Sigma := by
  rw [acvp512KgSeedRec, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem acvp512_kg_row0 :
    pack12Pair (fastKeyGenRow 2 3 (by decide) acvp512Rho acvp512Sigma ⟨0, by decide⟩) =
      acvp512KgEk.take 384 := by decide +kernel

private theorem acvp512_kg_row1 :
    pack12Pair (fastKeyGenRow 2 3 (by decide) acvp512Rho acvp512Sigma ⟨1, by decide⟩) =
      (acvp512KgEk.drop 384).take 384 := by decide +kernel

private theorem acvp512_enc_g2_eq :
    evalByteSpongeFast Keccak.sha3512Layout 0x06
      (acvp512EncMSeed.toList ++ evalByteSpongeFast Keccak.shake256Layout 0x06 acvp512EncEk 32)
      64 = acvp512EncK ++ acvp512EncRSeed := by
  rw [acvp512EncMSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem acvp512_enc_u0 :
    packWidthBytes 10 (fastEncapsU 2 3 2 10 (by decide) (acvp512EncEk.drop 768) acvp512EncRSeed
      ⟨0, by decide⟩) = acvp512EncCt.take 320 := by decide +kernel

private theorem acvp512_enc_u1 :
    packWidthBytes 10 (fastEncapsU 2 3 2 10 (by decide) (acvp512EncEk.drop 768) acvp512EncRSeed
      ⟨1, by decide⟩) = (acvp512EncCt.drop 320).take 320 := by decide +kernel

private theorem acvp512_enc_v :
    packWidthBytes 4 (fastEncapsV 2 3 2 4 (by decide) acvp512EncRSeed acvp512EncMSeed.toList
      (decodeEkPolys 2 acvp512EncEk)) = acvp512EncCt.drop 640 := by
  rw [acvp512EncMSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_768_kg_row0 :
    pack12Pair (fastKeyGenRow 3 2 (by decide) vec0Rho768 vec0Sigma768 ⟨0, by decide⟩) =
      vec0EkPQ768.take 384 := by decide +kernel

private theorem vec0_768_kg_row1 :
    pack12Pair (fastKeyGenRow 3 2 (by decide) vec0Rho768 vec0Sigma768 ⟨1, by decide⟩) =
      (vec0EkPQ768.drop 384).take 384 := by decide +kernel

private theorem vec0_768_kg_row2 :
    pack12Pair (fastKeyGenRow 3 2 (by decide) vec0Rho768 vec0Sigma768 ⟨2, by decide⟩) =
      (vec0EkPQ768.drop 768).take 384 := by decide +kernel

private theorem vec0_768_enc_g2_eq :
    evalByteSpongeFast Keccak.sha3512Layout 0x06
      (vec0MsgSeed.toList ++ evalByteSpongeFast Keccak.shake256Layout 0x06 vec0EkPQ768 32)
      64 = vec0SsPQ768 ++ vec0GOut768.drop 32 := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_768_enc_u0 :
    packWidthBytes 10 (fastEncapsU 3 2 2 10 (by decide) vec0Rho768 (vec0GOut768.drop 32)
      ⟨0, by decide⟩) = vec0CtPQ768.take 320 := by decide +kernel

private theorem vec0_768_enc_u1 :
    packWidthBytes 10 (fastEncapsU 3 2 2 10 (by decide) vec0Rho768 (vec0GOut768.drop 32)
      ⟨1, by decide⟩) = (vec0CtPQ768.drop 320).take 320 := by decide +kernel

private theorem vec0_768_enc_u2 :
    packWidthBytes 10 (fastEncapsU 3 2 2 10 (by decide) vec0Rho768 (vec0GOut768.drop 32)
      ⟨2, by decide⟩) = (vec0CtPQ768.drop 640).take 320 := by decide +kernel

private theorem vec0_768_enc_v :
    packWidthBytes 4 (fastEncapsV 3 2 2 4 (by decide) (vec0GOut768.drop 32) vec0MsgSeed.toList
      (decodeEkPolys 3 vec0EkPQ768)) = vec0CtPQ768.drop 960 := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_768_dec_ok :
    fastDecryptBits 3 2 10 4 (by decide) vec0Sigma768 vec0CtU768 vec0CtV768 =
      Keccak.bytesToBitsLE vec0MsgSeed.toList := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_768_dec_bad :
    fastDecryptBits 3 2 10 4 (by decide) vec0Sigma768 vec0CtU768 (bumpHeadMod 4 vec0CtV768) =
      Keccak.bytesToBitsLE vec0MsgSeed.toList := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_1024_kg_row0 :
    pack12Pair (fastKeyGenRow 4 2 (by decide) vec0Rho1024 vec0Sigma1024 ⟨0, by decide⟩) =
      vec0EkPQ1024.take 384 := by decide +kernel

private theorem vec0_1024_kg_row1 :
    pack12Pair (fastKeyGenRow 4 2 (by decide) vec0Rho1024 vec0Sigma1024 ⟨1, by decide⟩) =
      (vec0EkPQ1024.drop 384).take 384 := by decide +kernel

private theorem vec0_1024_kg_row2 :
    pack12Pair (fastKeyGenRow 4 2 (by decide) vec0Rho1024 vec0Sigma1024 ⟨2, by decide⟩) =
      (vec0EkPQ1024.drop 768).take 384 := by decide +kernel

private theorem vec0_1024_kg_row3 :
    pack12Pair (fastKeyGenRow 4 2 (by decide) vec0Rho1024 vec0Sigma1024 ⟨3, by decide⟩) =
      (vec0EkPQ1024.drop 1152).take 384 := by decide +kernel

private theorem vec0_1024_enc_g2_eq :
    evalByteSpongeFast Keccak.sha3512Layout 0x06
      (vec0MsgSeed.toList ++ evalByteSpongeFast Keccak.shake256Layout 0x06 vec0EkPQ1024 32)
      64 = vec0SsPQ1024 ++ vec0GOut1024.drop 32 := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_1024_enc_u0 :
    packWidthBytes 11 (fastEncapsU 4 2 2 11 (by decide) vec0Rho1024 (vec0GOut1024.drop 32)
      ⟨0, by decide⟩) = vec0CtPQ1024.take 352 := by decide +kernel

private theorem vec0_1024_enc_u1 :
    packWidthBytes 11 (fastEncapsU 4 2 2 11 (by decide) vec0Rho1024 (vec0GOut1024.drop 32)
      ⟨1, by decide⟩) = (vec0CtPQ1024.drop 352).take 352 := by decide +kernel

private theorem vec0_1024_enc_u2 :
    packWidthBytes 11 (fastEncapsU 4 2 2 11 (by decide) vec0Rho1024 (vec0GOut1024.drop 32)
      ⟨2, by decide⟩) = (vec0CtPQ1024.drop 704).take 352 := by decide +kernel

private theorem vec0_1024_enc_u3 :
    packWidthBytes 11 (fastEncapsU 4 2 2 11 (by decide) vec0Rho1024 (vec0GOut1024.drop 32)
      ⟨3, by decide⟩) = (vec0CtPQ1024.drop 1056).take 352 := by decide +kernel

private theorem vec0_1024_enc_v :
    packWidthBytes 5 (fastEncapsV 4 2 2 5 (by decide) (vec0GOut1024.drop 32) vec0MsgSeed.toList
      (decodeEkPolys 4 vec0EkPQ1024)) = vec0CtPQ1024.drop 1408 := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_1024_dec_ok :
    fastDecryptBits 4 2 11 5 (by decide) vec0Sigma1024 vec0CtU1024 vec0CtV1024 =
      Keccak.bytesToBitsLE vec0MsgSeed.toList := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

private theorem vec0_1024_dec_bad :
    fastDecryptBits 4 2 11 5 (by decide) vec0Sigma1024 vec0CtU1024 (bumpHeadMod 5 vec0CtV1024) =
      Keccak.bytesToBitsLE vec0MsgSeed.toList := by
  rw [vec0MsgSeed, FixedBytes.toList_ofListExact]
  decide +kernel

/-! #### Public Kernel-Verified NTT Wire Conformance Theorems -/

private theorem getD_lt_of_all {l : List ℕ} (hlen : l.length = 256)
    (hall : (l.all (· < 3329)) = true) {c : ℕ} (hc : c < 256) : l.getD c 0 < 3329 := by
  rw [list_getD_eq_getElem _ _ (by omega)]
  exact of_decide_eq_true ((List.all_eq_true.mp hall) _ (List.getElem_mem (by omega)))

/-- Kernel-verified NIST ACVP `ML-KEM-512` `tc1` wire conformance directly on canonical
`mlkemKeyGenInternal` and `mlkemEncapsInternal` instantiated with `matrixFromSeedPrefix 840`:
verifies exact 800-byte NTT-domain encapsulation key (`4d950824...`), exact 768-byte compressed
ciphertext (`ef36b75f...`), and exact 32-byte shared secret `K`. -/
theorem acvp_mlkem512_keygen_and_encaps_tc1 :
    let O := fipsMLKEMByteOracles mlkem512 mlkem512_isStandard
      (matrixFromSeedPrefix 840 mlkem512 mlkem512_isStandard)
    (mlkemKeyGenInternal O acvp512KgSeedRec).1 = acvp512KgEk ∧
    mlkemEncapsInternal O acvp512EncEk acvp512EncMSeed = some (acvp512EncCt, acvp512EncK) := by
  constructor
  · refine mlkemKeyGenInternal_fst_eq_of_rows mlkem512_isStandard acvp512KgSeedRec acvp512Rho
      acvp512Sigma acvp512KgEk (by decide) (fun i => (acvp512KgEk.drop (i.val * 384)).take 384)
      acvp512_g1_eq ?_ (by decide +kernel)
    intro i; fin_cases i
    · exact acvp512_kg_row0
    · exact acvp512_kg_row1
  · refine mlkemEncapsInternal_eq_of_chunks mlkem512_isStandard (duW := width10) (dvW := width4)
      rfl rfl (by decide) (by decide) acvp512EncEk acvp512EncMSeed
      (decodeEkPolys 2 acvp512EncEk) (acvp512EncEk.drop 768) acvp512EncRSeed acvp512EncK
      (acvp512EncCt.drop 640) acvp512EncCt (fun i => (acvp512EncCt.drop (i.val * 320)).take 320)
      (by decide +kernel) (by decide)
      (fun i => by fin_cases i <;> decide +kernel)
      (fun i _ hc => getD_lt_of_all (by fin_cases i <;> decide +kernel)
        (by fin_cases i <;> decide +kernel) hc)
      (by decide +kernel) acvp512_enc_g2_eq ?_ acvp512_enc_v (by decide +kernel)
    intro i; fin_cases i
    · exact acvp512_enc_u0
    · exact acvp512_enc_u1

/-- Kernel-verified FIPS 203 NTT wire conformance for `ML-KEM-768` on official CFRG vector `[0]`
instantiated with `matrixFromSeedPrefix 840`: verifies exact KeyGen (`1184B`), Encaps (`1088B` +
`32B` shared secret), Decaps exact recovery, and 1-bit ciphertext tamper implicit rejection
(`J(z ‖ ctBad) ≠ ss`). -/
theorem cfrg_mlkem768_ntt_wire_kat :
    let O768 := fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)
    (mlkemKeyGenInternal O768 vec0PQSeed).1 = vec0EkPQ768 ∧
    mlkemEncapsInternal O768 vec0EkPQ768 vec0MsgSeed = some (vec0CtPQ768, vec0SsPQ768) ∧
    mlkemDecaps O768 vec0DkPQ vec0CtPQ768 = some vec0SsPQ768 ∧
    mlkemDecaps O768 vec0DkPQ vec0CtPQ768Tampered =
      some (O768.rejectKey vec0PQSeed.z vec0CtPQ768Tampered).toList ∧
    (O768.rejectKey vec0PQSeed.z vec0CtPQ768Tampered).toList ≠ vec0SsPQ768 := by
  have hG1 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (vec0PQSeed.d.toList ++ [⟨3, by decide⟩]) 64 = vec0Rho768 ++ vec0Sigma768 := by
    rw [vec0PQSeed, FixedBytes.toList_ofListExact]; exact vec0_768_g1_eq
  have hKg : (mlkemKeyGenInternal (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)) vec0PQSeed).1 = vec0EkPQ768 :=
    mlkemKeyGenInternal_fst_eq_of_rows mlkem768_isStandard vec0PQSeed vec0Rho768 vec0Sigma768
      vec0EkPQ768 (by decide) (fun i => (vec0EkPQ768.drop (i.val * 384)).take 384) hG1
      (fun i => by
        fin_cases i
        · exact vec0_768_kg_row0
        · exact vec0_768_kg_row1
        · exact vec0_768_kg_row2) (by decide +kernel)
  have hEnc : mlkemEncapsInternal (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)) vec0EkPQ768 vec0MsgSeed =
      some (vec0CtPQ768, vec0SsPQ768) :=
    mlkemEncapsInternal_eq_of_chunks mlkem768_isStandard (duW := width10) (dvW := width4)
      rfl rfl (by decide) (by decide) vec0EkPQ768 vec0MsgSeed (decodeEkPolys 3 vec0EkPQ768)
      vec0Rho768 (vec0GOut768.drop 32) vec0SsPQ768 (vec0CtPQ768.drop 960) vec0CtPQ768
      (fun i => (vec0CtPQ768.drop (i.val * 320)).take 320) (by decide) (by decide)
      (fun i => by fin_cases i <;> decide +kernel)
      (fun i _ hc => getD_lt_of_all (by fin_cases i <;> decide +kernel)
        (by fin_cases i <;> decide +kernel) hc)
      (by decide +kernel) vec0_768_enc_g2_eq
      (fun i => by
        fin_cases i
        · exact vec0_768_enc_u0
        · exact vec0_768_enc_u1
        · exact vec0_768_enc_u2) vec0_768_enc_v (by decide +kernel)
  have hDec : mlkemDecaps (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)) vec0DkPQ vec0CtPQ768 =
      some vec0SsPQ768 := by
    rw [← encodeMLKEMSeed_vec0PQSeed]
    exact mlkemDecaps_eq_of_fastDecrypt mlkem768_isStandard (duW := width10) (dvW := width4)
      rfl rfl (by decide) (by decide) vec0PQSeed vec0MsgSeed vec0Rho768 vec0Sigma768 vec0EkPQ768
      vec0CtPQ768 vec0SsPQ768 (by decide) vec0CtU768 vec0CtV768
      (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel) hG1 hKg hEnc
      (by decide +kernel) vec0_768_dec_ok
  have hBad : mlkemDecaps (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)) vec0DkPQ vec0CtPQ768Tampered =
      some ((fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
        (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)).rejectKey vec0PQSeed.z
        vec0CtPQ768Tampered).toList := by
    rw [← encodeMLKEMSeed_vec0PQSeed]
    exact mlkemDecaps_tampered_eq_reject mlkem768_isStandard (duW := width10) (dvW := width4)
      rfl rfl (by decide) (by decide) vec0PQSeed vec0MsgSeed vec0Rho768 vec0Sigma768 vec0EkPQ768
      vec0CtPQ768 vec0SsPQ768 vec0CtPQ768Tampered (by decide) vec0CtU768
      (bumpHeadMod 4 vec0CtV768) (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel)
      hG1 hKg hEnc rfl vec0_768_dec_bad (by decide +kernel)
  have hRejNe : ((fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)).rejectKey vec0PQSeed.z
      vec0CtPQ768Tampered).toList ≠ vec0SsPQ768 := by
    rw [fipsMLKEMByteOracles_rejectKey, FixedBytes.toList_ofListExact, vec0PQSeed,
      FixedBytes.toList_ofListExact, shake256_eq_evalByteSpongeFast]
    decide +kernel
  exact ⟨hKg, hEnc, hDec, hBad, hRejNe⟩

/-- Kernel-verified FIPS 203 NTT wire conformance for `ML-KEM-1024` on official CFRG vector `[0]`
instantiated with `matrixFromSeedPrefix 840`: verifies exact KeyGen (`1568B`), Encaps (`1568B` +
`32B` shared secret), Decaps exact recovery, and 1-bit ciphertext tamper implicit rejection
(`J(z ‖ ctBad) ≠ ss`). -/
theorem cfrg_mlkem1024_ntt_wire_kat :
    let O1024 := fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)
    (mlkemKeyGenInternal O1024 vec0PQSeed).1 = vec0EkPQ1024 ∧
    mlkemEncapsInternal O1024 vec0EkPQ1024 vec0MsgSeed = some (vec0CtPQ1024, vec0SsPQ1024) ∧
    mlkemDecaps O1024 vec0DkPQ vec0CtPQ1024 = some vec0SsPQ1024 ∧
    mlkemDecaps O1024 vec0DkPQ vec0CtPQ1024Tampered =
      some (O1024.rejectKey vec0PQSeed.z vec0CtPQ1024Tampered).toList ∧
    (O1024.rejectKey vec0PQSeed.z vec0CtPQ1024Tampered).toList ≠ vec0SsPQ1024 := by
  have hG1 : evalByteSpongeFast Keccak.sha3512Layout 0x06
      (vec0PQSeed.d.toList ++ [⟨4, by decide⟩]) 64 = vec0Rho1024 ++ vec0Sigma1024 := by
    rw [vec0PQSeed, FixedBytes.toList_ofListExact]; exact vec0_1024_g1_eq
  have hKg : (mlkemKeyGenInternal (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)) vec0PQSeed).1 = vec0EkPQ1024 :=
    mlkemKeyGenInternal_fst_eq_of_rows mlkem1024_isStandard vec0PQSeed vec0Rho1024 vec0Sigma1024
      vec0EkPQ1024 (by decide) (fun i => (vec0EkPQ1024.drop (i.val * 384)).take 384) hG1
      (fun i => by
        fin_cases i
        · exact vec0_1024_kg_row0
        · exact vec0_1024_kg_row1
        · exact vec0_1024_kg_row2
        · exact vec0_1024_kg_row3) (by decide +kernel)
  have hEnc : mlkemEncapsInternal (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)) vec0EkPQ1024 vec0MsgSeed =
      some (vec0CtPQ1024, vec0SsPQ1024) :=
    mlkemEncapsInternal_eq_of_chunks mlkem1024_isStandard (duW := width11) (dvW := width5)
      rfl rfl (by decide) (by decide) vec0EkPQ1024 vec0MsgSeed (decodeEkPolys 4 vec0EkPQ1024)
      vec0Rho1024 (vec0GOut1024.drop 32) vec0SsPQ1024 (vec0CtPQ1024.drop 1408) vec0CtPQ1024
      (fun i => (vec0CtPQ1024.drop (i.val * 352)).take 352) (by decide) (by decide)
      (fun i => by fin_cases i <;> decide +kernel)
      (fun i _ hc => getD_lt_of_all (by fin_cases i <;> decide +kernel)
        (by fin_cases i <;> decide +kernel) hc)
      (by decide +kernel) vec0_1024_enc_g2_eq
      (fun i => by
        fin_cases i
        · exact vec0_1024_enc_u0
        · exact vec0_1024_enc_u1
        · exact vec0_1024_enc_u2
        · exact vec0_1024_enc_u3) vec0_1024_enc_v (by decide +kernel)
  have hDec : mlkemDecaps (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)) vec0DkPQ vec0CtPQ1024 =
      some vec0SsPQ1024 := by
    rw [← encodeMLKEMSeed_vec0PQSeed]
    exact mlkemDecaps_eq_of_fastDecrypt mlkem1024_isStandard (duW := width11) (dvW := width5)
      rfl rfl (by decide) (by decide) vec0PQSeed vec0MsgSeed vec0Rho1024 vec0Sigma1024 vec0EkPQ1024
      vec0CtPQ1024 vec0SsPQ1024 (by decide) vec0CtU1024 vec0CtV1024
      (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel) hG1 hKg hEnc
      (by decide +kernel) vec0_1024_dec_ok
  have hBad : mlkemDecaps (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)) vec0DkPQ vec0CtPQ1024Tampered =
      some ((fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
        (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)).rejectKey vec0PQSeed.z
        vec0CtPQ1024Tampered).toList := by
    rw [← encodeMLKEMSeed_vec0PQSeed]
    exact mlkemDecaps_tampered_eq_reject mlkem1024_isStandard (duW := width11) (dvW := width5)
      rfl rfl (by decide) (by decide) vec0PQSeed vec0MsgSeed vec0Rho1024 vec0Sigma1024 vec0EkPQ1024
      vec0CtPQ1024 vec0SsPQ1024 vec0CtPQ1024Tampered (by decide) vec0CtU1024
      (bumpHeadMod 5 vec0CtV1024) (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel)
      hG1 hKg hEnc rfl vec0_1024_dec_bad (by decide +kernel)
  have hRejNe : ((fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)).rejectKey vec0PQSeed.z
      vec0CtPQ1024Tampered).toList ≠ vec0SsPQ1024 := by
    rw [fipsMLKEMByteOracles_rejectKey, FixedBytes.toList_ofListExact, vec0PQSeed,
      FixedBytes.toList_ofListExact, shake256_eq_evalByteSpongeFast]
    decide +kernel
  exact ⟨hKg, hEnc, hDec, hBad, hRejNe⟩

/-- Kernel-verified end-to-end wire conformance directly on all three concrete CFRG hybrid KEM
profiles (`mlkem768P256KEM`, `mlkem768X25519KEM`, and `mlkem1024P384KEM`) instantiated with
`matrixFromSeedPrefix 840` on official vector `[0]`: verifies exact wire `deriveKeyPair`
(`1249B` / `1216B` / `1665B`), exact `encaps` support (`1153B` / `1120B` / `1665B`), and exact
`decaps` shared-secret recovery. -/
theorem cfrg_concrete_hybrid_profiles_ntt_wire_vec0 :
    let kemP256 := mlkem768P256KEM (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)
    let kemX25519 := mlkem768X25519KEM (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)
    let kemP384 := mlkem1024P384KEM (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)
    (kemP256.deriveKeyPair vec0Seed = some (vec0EkPQ768 ++ p256EkT, vec0Seed) ∧
      some (vec0CtPQ768 ++ p256CtT, p256SsExpected) ∈
        (ProbComp.eval (kemP256.encaps (vec0EkPQ768 ++ p256EkT))).support ∧
      kemP256.decaps vec0Seed (vec0CtPQ768 ++ p256CtT) = some p256SsExpected) ∧
    (kemX25519.deriveKeyPair vec0Seed = some (vec0EkPQ768 ++ x25519EkT, vec0Seed) ∧
      some (vec0CtPQ768 ++ x25519CtT, x25519SsExpected) ∈
        (ProbComp.eval (kemX25519.encaps (vec0EkPQ768 ++ x25519EkT))).support ∧
      kemX25519.decaps vec0Seed (vec0CtPQ768 ++ x25519CtT) = some x25519SsExpected) ∧
    (kemP384.deriveKeyPair vec0Seed = some (vec0EkPQ1024 ++ p384EkT, vec0Seed) ∧
      some (vec0CtPQ1024 ++ p384CtT, p384SsExpected) ∈
        (ProbComp.eval (kemP384.encaps (vec0EkPQ1024 ++ p384EkT))).support ∧
      kemP384.decaps vec0Seed (vec0CtPQ1024 ++ p384CtT) = some p384SsExpected) := by
  obtain ⟨hKg768, hEnc768, hDec768, _, _⟩ := cfrg_mlkem768_ntt_wire_kat
  obtain ⟨hKg1024, hEnc1024, hDec1024, _, _⟩ := cfrg_mlkem1024_ntt_wire_kat
  have hDec768' : mlkemDecaps (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
      (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard)) (encodeMLKEMSeed vec0PQSeed)
      vec0CtPQ768 = some vec0SsPQ768 := by rw [encodeMLKEMSeed_vec0PQSeed]; exact hDec768
  have hDec1024' : mlkemDecaps (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
      (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard)) (encodeMLKEMSeed vec0PQSeed)
      vec0CtPQ1024 = some vec0SsPQ1024 := by rw [encodeMLKEMSeed_vec0PQSeed]; exact hDec1024
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hexp, hdk, hske, hekT, hctT, _, hdhEnc, _, hkdf⟩ := cfrg_mlkem768_p256_vec0
    rw [← encodeMLKEMSeed_vec0PQSeed] at hexp
    dsimp only [mlkem768P256ExpandSeed, concreteCGExpandSeed] at hexp
    have hres := cgByteKEM_mlkem_decaps_encaps_of_pq
      (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
        (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard))
      p256NominalGroup p256Sizes 32 (fun s => Keccak.shake256 s 192) Keccak.sha3256
      mlkem768P256Label (FixedBytes.sampleList 32) p256NominalGroup_lawful
      p256NominalGroup_byteWellFormed hexp hdk vec0MsgSeed
      (FixedBytes.mem_support_sampleList_iff.mpr
        (p256NominalGroup_byteWellFormed.length_of_randomScalar_eq_some _ _ hske))
      hske hKg768 hEnc768 hDec768' (by rw [hekT]; exact hdhEnc)
    dsimp only [mlkem768P256KEM, mlkem768ComponentKEM]
    rw [← mlkemByteSizes_mlkem768 mlkem768_isStandard]
    simpa only [hekT, hctT, hkdf] using hres
  · obtain ⟨hexp, hdk, hske, hekT, hctT, _, hdhEnc, _, hkdf, _⟩ := cfrg_mlkem768_x25519_vec0
    rw [← encodeMLKEMSeed_vec0PQSeed] at hexp
    dsimp only [mlkem768X25519ExpandSeed, concreteCGExpandSeed] at hexp
    have hres := cgByteKEM_mlkem_decaps_encaps_of_pq
      (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard
        (matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard))
      x25519NominalGroup x25519Sizes 32 (fun s => Keccak.shake256 s 96) Keccak.sha3256
      xWingLabel (FixedBytes.sampleList 32) x25519NominalGroup_lawful
      x25519NominalGroup_byteWellFormed hexp hdk vec0MsgSeed
      (FixedBytes.mem_support_sampleList_iff.mpr
        (x25519NominalGroup_byteWellFormed.length_of_randomScalar_eq_some _ _ hske))
      hske hKg768 hEnc768 hDec768' (by rw [hekT]; exact hdhEnc)
    dsimp only [mlkem768X25519KEM, mlkem768ComponentKEM]
    rw [← mlkemByteSizes_mlkem768 mlkem768_isStandard]
    simpa only [hekT, hctT, hkdf] using hres
  · obtain ⟨hexp, hdk, hske, hekT, hctT, _, hdhEnc, _, hkdf⟩ := cfrg_mlkem1024_p384_vec0
    rw [← encodeMLKEMSeed_vec0PQSeed] at hexp
    dsimp only [mlkem1024P384ExpandSeed, concreteCGExpandSeed] at hexp
    have hres := cgByteKEM_mlkem_decaps_encaps_of_pq
      (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard
        (matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard))
      p384NominalGroup p384Sizes 32 (fun s => Keccak.shake256 s 112) Keccak.sha3256
      mlkem1024P384Label (FixedBytes.sampleList 32) p384NominalGroup_lawful
      p384NominalGroup_byteWellFormed hexp hdk vec0MsgSeed
      (FixedBytes.mem_support_sampleList_iff.mpr
        (p384NominalGroup_byteWellFormed.length_of_randomScalar_eq_some _ _ hske))
      hske hKg1024 hEnc1024 hDec1024' (by rw [hekT]; exact hdhEnc)
    dsimp only [mlkem1024P384KEM, mlkem1024ComponentKEM]
    rw [← mlkemByteSizes_mlkem1024 mlkem1024_isStandard]
    simpa only [hekT, hctT, hkdf] using hres

end NTTWireRegressionKATs

end CslibFrontierTests.Crypto.Vectors.CFRGConcreteHybridKEMs
