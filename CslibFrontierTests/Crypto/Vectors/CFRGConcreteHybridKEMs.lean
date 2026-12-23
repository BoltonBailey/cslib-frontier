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

private theorem getElem_flatten_chunk384 (l : List (List Byte)) (hAll : ∀ x ∈ l, x.length = 384)
    (a b : ℕ) (ha : a < l.length) (hb : b < 384) (hflt : a * 384 + b < l.flatten.length) :
    l.flatten[a * 384 + b]'hflt =
      (l[a]'ha)[b]'(by rw [hAll _ (List.getElem_mem ha)]; exact hb) := by
  induction l generalizing a with
  | nil => simp at ha
  | cons hd tl ih =>
    have hhd : hd.length = 384 := hAll hd (by simp)
    cases a with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ a' =>
      have hflt' : a' * 384 + b < tl.flatten.length := by
        rw [List.flatten_cons, List.length_append, hhd, Nat.succ_mul, Nat.add_right_comm,
          Nat.add_comm 384] at hflt
        exact Nat.lt_of_add_lt_add_right hflt
      have ha' : a' < tl.length := by simpa using ha
      have hstep := ih (fun x hx => hAll x (by simp [hx])) a' ha' hflt'
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hhd, Nat.succ_mul]; omega)]
      have heq : (a' + 1) * 384 + b - hd.length = a' * 384 + b := by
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
    have hmem := getElem_flatten_chunk384 (List.ofFn fun j => pack12Pair (eList j))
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
    pack12Pair (fastCBD2 sigma ⟨k + j.val, by omega⟩)).flatten ++ rho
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
  [0x60, 0x6b, 0x2f, 0x23, 0xa3, 0xeb, 0x39, 0x88, 0x31, 0xf9, 0xce, 0xaa,
   0x00, 0xaf, 0x5e, 0x71, 0xf5, 0xc4, 0x7a, 0x67, 0xbc, 0xbb, 0x47, 0xb2,
   0xdf, 0xe2, 0xef, 0xea, 0x6d, 0x48, 0xb9, 0x4f]

private def vec0Rho1024 : List Byte :=
  [0x7e, 0x26, 0x4d, 0x5e, 0x1d, 0xbb, 0xfe, 0x95, 0x61, 0xa5, 0x67, 0xd5,
   0xc9, 0x10, 0x36, 0x73, 0xb4, 0x46, 0xb3, 0xcc, 0xea, 0x6c, 0x5f, 0x7f,
   0x34, 0xf0, 0x93, 0x48, 0xa5, 0xd4, 0xa5, 0x8b]

private def vec0Sigma1024 : List Byte :=
  [0x69, 0xa9, 0x1f, 0xfb, 0xcf, 0x1d, 0x39, 0x96, 0x44, 0xa6, 0x79, 0xc3,
   0xbb, 0x20, 0x0d, 0xf5, 0x1e, 0xd2, 0xdd, 0xa1, 0x04, 0x0d, 0x3a, 0x88,
   0xd9, 0x41, 0xfe, 0x8e, 0x8d, 0x93, 0xee, 0xc4]

private def vec0Coins1024 : List Byte :=
  [0xdc, 0x56, 0x4d, 0xee, 0x7d, 0x88, 0x61, 0xe2, 0x4d, 0xdc, 0x34, 0x94,
   0x52, 0x0f, 0x28, 0xde, 0x86, 0x32, 0xed, 0x6c, 0xcf, 0x17, 0x9c, 0x28,
   0x09, 0xd3, 0x4c, 0xa3, 0x39, 0xe3, 0x4f, 0x63]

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
      (List.ofFn fun j : Fin k => pack12Pair (fastCBD2 sigmaLit ⟨k + j.val, by omega⟩)).flatten ++
        rhoLit := by
    have hpk : (moduleLWEKeyGen (O.expandMatrix rho) (O.expandKeyNoise sigma).1
        (O.expandKeyNoise sigma).2).2 =
        fun (j : Fin k) l =>
          ((fastCBD2 sigmaLit ⟨k + j.val, by omega⟩).getD l.val 0 : ZMod 3329) := by
      funext j l
      simp only [moduleLWEKeyGen, hA0, Pi.add_apply]
      have h0 : moduleSISMap (0 : Matrix (Fin k) (Fin k) (Fin 256 → ZMod 3329))
          (O.expandKeyNoise sigma).1 j l = 0 := by
        change innerPoly (0 : Fin k → Fin 256 → ZMod 3329) (O.expandKeyNoise sigma).1 l = 0
        rw [innerPoly_zero_left]
        rfl
      rw [h0, zero_add]
      exact heEq j l
    simp only [mlkemKeyGenInternal]
    rw [hpk, encodeEncapsKeyBytes_pack12 h _ (fun _ => length_fastCBD2 _ _)
      (fun _ _ _ => getD_cbd2FromBytes_lt _ _) rho, hrho]
  set coins := (O.deriveKeyCoins vec0MsgSeed (O.hashEK (mlkemKeyGenInternal O vec0PQSeed).1)).2
  have hcoins : coins.toList = coinsLit := by
    have hG2 := fipsMLKEMByteOracles_deriveKeyCoins ⟨256, 3329, k, 2, 2, du, dv⟩ h (zeroMat _)
      vec0MsgSeed (O.hashEK (mlkemKeyGenInternal O vec0PQSeed).1)
    have hHEK : (O.hashEK (mlkemKeyGenInternal O vec0PQSeed).1).toList =
        evalByteSpongeFast Keccak.shake256Layout 0x06
          ((List.ofFn fun j : Fin k =>
            pack12Pair (fastCBD2 sigmaLit ⟨k + j.val, by omega⟩)).flatten ++ rhoLit) 32 :=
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

end CslibFrontierTests.Crypto.Vectors.CFRGConcreteHybridKEMs
