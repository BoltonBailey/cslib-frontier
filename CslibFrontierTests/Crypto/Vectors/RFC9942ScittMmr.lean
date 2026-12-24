/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Protocols.Transparency.SCITT

/-!
# Synthetic Clean-Core SCITT-Inspired Merkle Mountain Range (MMR) SHA-256 Test Vectors

Kernel-verified (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`) test suite
instantiating the repo-original clean-core MMR definitions in
`CslibFrontier.Crypto.Protocols.Transparency.SCITT` (`mmrNodeInput`, `mmrNodeHash`,
`mmrBagNodeInput`, `mmrBagNodeHash`, `mmrBagTailInput`, `mmrBagTailHash`, `mmrPeaks`,
`mmrBagPeaks`, `mmrRoot`, `mmrInclusionReceipt`, `verifyMMRInclusion`, `mmrConsistencyReceipt`,
`verifyMMRConsistency`, `unsafeBagPeaks`, `unsafeVerifyMMRInclusion`, `extractMMRBagCollision`,
`extractMMRAscentCollision`, `extractMMRPerfectLeafCollision`, `extractMMRInclusionCollision`,
`extractMMRConsistencyCollision`) directly with canonical `Cslib.Crypto.SHA2.sha256Bytes` (zero
local redefinitions).

## Clean-core model scope (not RFC 9942 CBOR/COSE wire vectors)

As stated in `CslibFrontier/Crypto/Protocols/Transparency/SCITT.lean`, `SCITT.lean` formalizes an
**original clean-core append-only MMR data structure and receipt model inspired by IETF SCITT /
COSE Receipts (RFC 9942, Sections 4-5; RFC 9942 Section 4 specifies CBOR/COSE Verifiable Data
Structure receipt envelopes and Section 5 specifies only the `RFC9162_SHA256` binary Merkle tree
profile rather than an MMR wire encoding), rather than a wire-format transcription of RFC 9942
CBOR/COSE envelopes**. Accordingly, all `0x01`/`0x02`/`0x03 || encNatBytes height` preimages and
SHA-256 digests below are **synthetic clean-core model vectors** (independently cross-checked in
Python `hashlib.sha256`), not interoperable RFC 9942 CBOR/COSE wire-conformance vectors.

Complements `CslibFrontierTests.Crypto.InternetTransparency` with zero overlap
(`InternetTransparency.lean` tests `SCITT.lean` only with a 3-byte polynomial `testHash` and a
1-byte constant `constByteHash`):

* **Preimages & domain separation:** clean-core `mmrNodeInput` (including 2-byte LEB128 height
  `128`), `mmrBagNodeInput`, `mmrBagTailInput`, and SHA-256 domain separation vs.
  `nodeHash`/`leafHash`.
* **Peak forests & bagged roots (`n = 0, 1, 2, 3, 5, 7`):** `mmrPeaks`, `mmrBagPeaks`, `mmrRoot`
  across 1-peak (`[0]`, `[1]`), 2-peak (`[1, 0]`, `[2, 0]`), and 3-peak (`[2, 1, 0]`) trees.
* **Inclusion receipts & tampers:** `mmrInclusionReceipt`/`verifyMMRInclusion` across 5-leaf and
  7-leaf peaks, plus flipped leaf, wrong index, wrong sibling, mutated peak heights, wrong root,
  wrong size, and truncated path rejections.
* **Consistency receipts & equivocations:** `mmrConsistencyReceipt`/`verifyMMRConsistency` across
  `1 → 3`, `3 → 5`, `3 → 7`, `5 → 7`, plus altered historical leaves, truncated/permuted peaks,
  tampered ascent siblings, wrong target peak, and reversed sizes.
* **Peak-bagging forgery contrast & collision extraction:** full SHA-256 forgery accepted by
  `unsafeVerifyMMRInclusion` and rejected by `verifyMMRInclusion`, plus non-constant `sha256Trunc1`
  witnesses for all five collision extractors (direct positive and negative checks on
  `extractMMRPerfectLeafCollision`, plus `extractMMRBagCollision`, `extractMMRAscentCollision`,
  `extractMMRInclusionCollision`, and `extractMMRConsistencyCollision`).
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9942ScittMmr

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Cslib.Crypto.Protocols.Transparency

/-! ### Canonical `SHA2.sha256Bytes` adapters -/

/-- Canonical SHA-256 over `List UInt8`, bridging directly to `Cslib.Crypto.SHA2.sha256Bytes`. -/
private def sha256UInt8 (xs : List UInt8) : List UInt8 :=
  (SHA2.sha256Bytes (xs.map fun b => ⟨b.toNat, b.toBitVec.isLt⟩)).map fun b =>
    UInt8.ofNat b.val

/-- Non-constant 1-byte-truncated SHA-256 adapter for concrete collision-extraction witnesses. -/
private def sha256Trunc1 (xs : List UInt8) : List UInt8 :=
  (sha256UInt8 xs).take 1

private def flipFirstUInt8 : List UInt8 → List UInt8
  | [] => []
  | b :: bs => (b ^^^ 0x01) :: bs

/-! ### Concrete 7-leaf SCITT statement sequence (`"scitt-0"` .. `"scitt-6"`) -/

private def scittLeaf0 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x30]
private def scittLeaf1 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x31]
private def scittLeaf2 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x32]
private def scittLeaf3 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x33]
private def scittLeaf4 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x34]
private def scittLeaf5 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x35]
private def scittLeaf6 : List UInt8 := [0x73, 0x63, 0x69, 0x74, 0x74, 0x2d, 0x36]

private def scittLeaves7 : List (List UInt8) :=
  [scittLeaf0, scittLeaf1, scittLeaf2, scittLeaf3, scittLeaf4, scittLeaf5, scittLeaf6]

/-! ### Independently cross-checked 32-byte SHA-256 digests -/

private def hLeaf0 : List UInt8 :=
  [0xdc, 0xbd, 0xe6, 0x14, 0xb5, 0x13, 0x66, 0xf8, 0x36, 0x99, 0x49, 0x5e, 0x53, 0x58, 0x53, 0xbb,
   0x11, 0x2a, 0x21, 0x63, 0x80, 0xd6, 0xa9, 0xf6, 0xc4, 0xaa, 0xa2, 0x57, 0xe1, 0x3f, 0x61, 0x45]
private def hLeaf1 : List UInt8 :=
  [0x45, 0xe5, 0xa3, 0x34, 0xc0, 0xd9, 0xe3, 0xee, 0x44, 0x29, 0x9d, 0xa6, 0x2b, 0x72, 0x11, 0xe6,
   0x6e, 0x75, 0x38, 0x37, 0xa6, 0x34, 0x18, 0x54, 0xf2, 0xe7, 0xe6, 0xc0, 0x24, 0xa5, 0x11, 0x4d]
private def hLeaf2 : List UInt8 :=
  [0x2c, 0xfe, 0xb3, 0xe6, 0x78, 0x8e, 0xf2, 0x6d, 0xa6, 0xa4, 0xbb, 0xeb, 0x36, 0xe1, 0x38, 0x16,
   0x7a, 0xc0, 0x75, 0xc0, 0x80, 0xc6, 0x49, 0xad, 0x9c, 0x0c, 0xd0, 0x97, 0x93, 0xa6, 0x1f, 0x71]
private def hLeaf3 : List UInt8 :=
  [0x64, 0x9f, 0x73, 0xa7, 0xa7, 0x8a, 0xe2, 0x34, 0x11, 0x6f, 0xbe, 0x39, 0xd9, 0x5b, 0x67, 0x8f,
   0x4f, 0x2c, 0x11, 0x22, 0xcf, 0xb4, 0xfc, 0x26, 0x8e, 0xc2, 0x5b, 0xa5, 0xd6, 0xa1, 0x6b, 0x0f]
private def hLeaf4 : List UInt8 :=
  [0x51, 0x44, 0xd5, 0xee, 0x46, 0xa4, 0x4f, 0x11, 0xe9, 0x31, 0x65, 0xa2, 0xba, 0x1c, 0xe8, 0x15,
   0xc8, 0xc1, 0x66, 0x5c, 0x80, 0x8a, 0x4d, 0x50, 0x3e, 0x5e, 0x5c, 0xe0, 0x95, 0x8b, 0x9b, 0x6c]
private def hLeaf5 : List UInt8 :=
  [0x52, 0x45, 0xde, 0x12, 0xff, 0xa7, 0xec, 0x23, 0x0e, 0x79, 0x0f, 0xbd, 0xd8, 0x00, 0xb3, 0x47,
   0xfc, 0xdf, 0x0a, 0xb5, 0x51, 0xca, 0x21, 0x3a, 0x50, 0x6b, 0x84, 0xc9, 0x2a, 0xf7, 0x28, 0xdd]
private def hLeaf6 : List UInt8 :=
  [0x02, 0x46, 0x00, 0xc2, 0x25, 0x72, 0x52, 0x1d, 0xd0, 0xf3, 0xc4, 0xa3, 0xcb, 0x82, 0x49, 0x16,
   0xed, 0xb2, 0x79, 0x26, 0x7b, 0xc0, 0x26, 0xc3, 0xf5, 0xe0, 0x97, 0x8b, 0x16, 0x54, 0xd0, 0xd5]

private def hNode01 : List UInt8 :=
  [0x46, 0x57, 0x8a, 0x8b, 0x46, 0xdb, 0xbe, 0x37, 0x22, 0xcb, 0x45, 0x82, 0xb3, 0xff, 0x97, 0xe9,
   0x60, 0x4a, 0x93, 0x6a, 0x59, 0x2e, 0x5d, 0x36, 0x2f, 0x13, 0xff, 0x96, 0x57, 0x4e, 0x6e, 0x64]
private def hNode23 : List UInt8 :=
  [0x7b, 0x43, 0xa6, 0x12, 0x89, 0x9c, 0x76, 0x62, 0x9d, 0x92, 0x38, 0x6d, 0x5a, 0x1b, 0xc7, 0x2f,
   0xde, 0xd3, 0x15, 0x55, 0xb6, 0x74, 0x91, 0xc9, 0xd9, 0xa3, 0x52, 0xce, 0x2c, 0x55, 0x3c, 0xa9]
private def hNode45 : List UInt8 :=
  [0x9f, 0x19, 0x32, 0x0c, 0x3e, 0x7c, 0x81, 0xd0, 0xdb, 0xec, 0xfb, 0x18, 0x5f, 0xd8, 0xad, 0xda,
   0x5f, 0x19, 0xbc, 0x70, 0x2f, 0xbd, 0xde, 0xc1, 0x88, 0x3c, 0xc3, 0xf6, 0x70, 0x3c, 0x05, 0xe0]
private def hNode03 : List UInt8 :=
  [0x34, 0xfa, 0x38, 0xa4, 0x18, 0x64, 0xdb, 0x0c, 0x34, 0x01, 0xc5, 0xf1, 0x75, 0x23, 0x3b, 0x4a,
   0xc7, 0x15, 0xf4, 0x5e, 0x9b, 0x0f, 0x2c, 0x62, 0x7f, 0xd0, 0x97, 0x53, 0xcf, 0x35, 0x4c, 0x2b]

private def mmrRoot0 : List UInt8 :=
  [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
   0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55]
private def mmrRoot1 : List UInt8 :=
  [0x02, 0x14, 0x7d, 0x73, 0x2f, 0xb5, 0xcd, 0xb4, 0x66, 0x43, 0xe3, 0x36, 0x62, 0x34, 0x0b, 0x16,
   0x42, 0x41, 0x23, 0x4e, 0x74, 0xa2, 0x53, 0x28, 0xb4, 0x34, 0x64, 0x12, 0x7d, 0x5b, 0x7c, 0xae]
private def mmrRoot2 : List UInt8 :=
  [0x2a, 0x10, 0xbb, 0x93, 0x23, 0x29, 0x15, 0x51, 0x0f, 0x24, 0xef, 0x80, 0xfb, 0x9c, 0x16, 0xdd,
   0xdd, 0xfb, 0x88, 0x05, 0x4b, 0xf5, 0x1e, 0x38, 0xa1, 0xb6, 0xbe, 0xb5, 0x9b, 0xf0, 0xc7, 0xf6]
private def bagTail0_2 : List UInt8 :=
  [0x48, 0xde, 0x1e, 0xbf, 0xd1, 0xee, 0x99, 0xfe, 0xbb, 0x7f, 0xf6, 0xda, 0x91, 0xc3, 0xe0, 0x2e,
   0x0c, 0xc0, 0x3e, 0x6b, 0x19, 0xc2, 0xed, 0x82, 0xaf, 0xeb, 0xa2, 0x2b, 0x66, 0x8f, 0xc9, 0x07]
private def mmrRoot3 : List UInt8 :=
  [0xba, 0x50, 0x3b, 0x3d, 0xd9, 0xbc, 0xb7, 0xde, 0x68, 0xa3, 0x47, 0x09, 0x7b, 0xd5, 0x5a, 0x16,
   0x48, 0x56, 0xf9, 0xd0, 0x50, 0xd6, 0xeb, 0xec, 0xab, 0xb3, 0x87, 0x2b, 0xcf, 0x42, 0xe5, 0xc0]
private def bagTail0_4 : List UInt8 :=
  [0x12, 0xc7, 0x12, 0x26, 0xef, 0x9c, 0xfd, 0x70, 0xc0, 0xbe, 0xf8, 0xb1, 0xcf, 0xe9, 0xb3, 0xec,
   0x29, 0xd9, 0xe8, 0x5b, 0x7e, 0x7b, 0x76, 0x47, 0x5f, 0x6e, 0x3b, 0x7e, 0x7d, 0xbc, 0x2c, 0x19]
private def mmrRoot5 : List UInt8 :=
  [0x43, 0x05, 0xa0, 0x75, 0x08, 0x7e, 0xc0, 0x5c, 0x47, 0x2d, 0x87, 0xaa, 0xf4, 0xe9, 0x87, 0xaf,
   0x34, 0x52, 0xf4, 0x46, 0x72, 0xab, 0xf4, 0xc0, 0x6f, 0x15, 0x60, 0x97, 0x11, 0xf3, 0x20, 0xec]
private def bagTail0_6 : List UInt8 :=
  [0x4b, 0x26, 0x91, 0x3d, 0x89, 0xc8, 0xb7, 0x99, 0x04, 0xf1, 0xae, 0x80, 0x7d, 0xf4, 0x38, 0xff,
   0xe6, 0x3d, 0xc1, 0x52, 0x74, 0x1f, 0x82, 0x71, 0xfb, 0x49, 0xf1, 0xb8, 0x37, 0x88, 0x21, 0x94]
private def bagNode1_45_6 : List UInt8 :=
  [0x33, 0xbe, 0xbc, 0x64, 0x5c, 0xc1, 0x87, 0x7b, 0x0b, 0x0b, 0xb0, 0x26, 0x72, 0x68, 0x5b, 0x1b,
   0x26, 0x7e, 0xee, 0x02, 0xc1, 0xef, 0x31, 0xaa, 0xeb, 0xf9, 0xce, 0x9f, 0x67, 0x88, 0x79, 0x95]
private def mmrRoot7 : List UInt8 :=
  [0xc4, 0x0d, 0xd5, 0x63, 0xbd, 0x4b, 0xa2, 0x39, 0x2e, 0x66, 0x3e, 0xda, 0x33, 0x80, 0x83, 0x71,
   0x50, 0x0e, 0xa8, 0xc1, 0xd4, 0xb9, 0x58, 0x16, 0x86, 0xf3, 0x28, 0x51, 0xc3, 0xdb, 0xb6, 0xc5]

private def hLeaf0Alt : List UInt8 :=
  [0xb3, 0xc0, 0x61, 0xbe, 0x29, 0x43, 0x15, 0x4c, 0x2f, 0x9a, 0x64, 0xab, 0xe4, 0xf3, 0xe6, 0x8e,
   0xa4, 0x94, 0xca, 0x49, 0x98, 0x44, 0xba, 0x13, 0x15, 0xfb, 0xb4, 0x27, 0x6b, 0x84, 0x9e, 0xee]
private def hNode01Alt : List UInt8 :=
  [0x2b, 0x4e, 0xc7, 0xae, 0xc9, 0xb5, 0x6e, 0x67, 0x0a, 0x41, 0x44, 0xf2, 0x27, 0xa2, 0xb3, 0x88,
   0xa1, 0x00, 0x15, 0xb0, 0x29, 0x1c, 0xa4, 0x0a, 0xd0, 0x4a, 0x19, 0x79, 0xda, 0x0a, 0x84, 0x39]
private def mmrRoot3Alt : List UInt8 :=
  [0x18, 0xd0, 0xf2, 0xdb, 0x67, 0xcd, 0xc8, 0x3b, 0x7b, 0x1f, 0xde, 0xdd, 0xc5, 0xde, 0x93, 0xae,
   0x90, 0xff, 0x73, 0x13, 0xf4, 0x9e, 0xbe, 0x22, 0x0f, 0x12, 0x0d, 0x4d, 0x02, 0x54, 0xcc, 0x66]

private def unsafePeakL : List UInt8 :=
  [0xad, 0xf2, 0x4e, 0x02, 0xd6, 0xb2, 0x02, 0x74, 0x98, 0x9f, 0xde, 0x7f, 0xda, 0xbd, 0xcb, 0xdd,
   0xe5, 0xe4, 0x9f, 0x4e, 0x6c, 0x49, 0xc6, 0x29, 0x4a, 0xfe, 0x8b, 0x3b, 0x22, 0xd0, 0x15, 0xb0]
private def unsafePeakR : List UInt8 :=
  [0x9e, 0xe7, 0x37, 0xf0, 0x01, 0x09, 0xad, 0x9c, 0x4f, 0x3a, 0xbb, 0x75, 0x89, 0x4a, 0x90, 0x2d,
   0x7f, 0xb2, 0x5e, 0x4d, 0x1d, 0xf0, 0x55, 0x8f, 0xea, 0xb3, 0x6d, 0xc7, 0x80, 0x21, 0x05, 0x5e]
private def unsafeRoot : List UInt8 :=
  [0xf8, 0xfe, 0x15, 0xc7, 0x2c, 0xfc, 0x3a, 0x4c, 0xb0, 0xdc, 0x05, 0x80, 0xd1, 0x8b, 0x44, 0x39,
   0xf5, 0xf3, 0xbe, 0x47, 0xb4, 0x42, 0x8c, 0x2e, 0x59, 0xdf, 0x6c, 0x72, 0x26, 0xf1, 0x3c, 0x6e]
private def safeBag4 : List UInt8 :=
  [0x91, 0xba, 0x2f, 0xba, 0x5b, 0x0e, 0x55, 0x5c, 0xc1, 0xbc, 0xd4, 0xa1, 0x7f, 0xa9, 0x10, 0xf9,
   0x61, 0x67, 0x49, 0x24, 0x44, 0xb8, 0x2a, 0xdc, 0x89, 0x63, 0x4d, 0xf6, 0x5b, 0x2b, 0xaa, 0x51]
private def safeBag3Tail : List UInt8 :=
  [0x30, 0xeb, 0x87, 0xa5, 0x01, 0xc6, 0x29, 0x68, 0xd0, 0x86, 0x73, 0x40, 0xb5, 0x9b, 0x73, 0x10,
   0xed, 0xda, 0x37, 0xb0, 0xe2, 0x4b, 0x54, 0x8c, 0xdd, 0x4d, 0x05, 0x6f, 0x30, 0x4f, 0x9f, 0x73]
private def safeBag3 : List UInt8 :=
  [0xb8, 0x10, 0x75, 0xb5, 0xe0, 0xd6, 0x37, 0x6a, 0x6c, 0x41, 0xf9, 0x69, 0xc8, 0x28, 0x21, 0xe5,
   0x89, 0x92, 0x95, 0x8a, 0x9d, 0x18, 0x39, 0x43, 0x4f, 0x42, 0x2a, 0xd7, 0x34, 0x2c, 0xa7, 0x8f]

private def peaks1 : List (MMRPeak (List UInt8)) := [⟨0, hLeaf0⟩]
private def peaks2 : List (MMRPeak (List UInt8)) := [⟨1, hNode01⟩]
private def peaks3 : List (MMRPeak (List UInt8)) := [⟨1, hNode01⟩, ⟨0, hLeaf2⟩]
private def peaks5 : List (MMRPeak (List UInt8)) := [⟨2, hNode03⟩, ⟨0, hLeaf4⟩]
private def peaks7 : List (MMRPeak (List UInt8)) := [⟨2, hNode03⟩, ⟨1, hNode45⟩, ⟨0, hLeaf6⟩]

/-! ### Kernel-verified single-SHA-256 checkpoints (each hash evaluated once) -/

private theorem leafHash_0 : leafHash sha256UInt8 scittLeaf0 = hLeaf0 := by decide +kernel
private theorem leafHash_1 : leafHash sha256UInt8 scittLeaf1 = hLeaf1 := by decide +kernel
private theorem leafHash_2 : leafHash sha256UInt8 scittLeaf2 = hLeaf2 := by decide +kernel
private theorem leafHash_3 : leafHash sha256UInt8 scittLeaf3 = hLeaf3 := by decide +kernel
private theorem leafHash_4 : leafHash sha256UInt8 scittLeaf4 = hLeaf4 := by decide +kernel
private theorem leafHash_5 : leafHash sha256UInt8 scittLeaf5 = hLeaf5 := by decide +kernel
private theorem leafHash_6 : leafHash sha256UInt8 scittLeaf6 = hLeaf6 := by decide +kernel

private theorem mmrNodeHash_01 : mmrNodeHash sha256UInt8 id 1 hLeaf0 hLeaf1 = hNode01 := by
  decide +kernel
private theorem mmrNodeHash_23 : mmrNodeHash sha256UInt8 id 1 hLeaf2 hLeaf3 = hNode23 := by
  decide +kernel
private theorem mmrNodeHash_45 : mmrNodeHash sha256UInt8 id 1 hLeaf4 hLeaf5 = hNode45 := by
  decide +kernel
private theorem mmrNodeHash_03 : mmrNodeHash sha256UInt8 id 2 hNode01 hNode23 = hNode03 := by
  decide +kernel
private theorem sha256_empty : sha256UInt8 [] = mmrRoot0 := by decide +kernel
private theorem bagTail_0_0 :
    mmrBagTailHash sha256UInt8 id 0 hLeaf0 = mmrRoot1 := by decide +kernel
private theorem bagTail_1_01 :
    mmrBagTailHash sha256UInt8 id 1 hNode01 = mmrRoot2 := by decide +kernel
private theorem bagTail_0_2 :
    mmrBagTailHash sha256UInt8 id 0 hLeaf2 = bagTail0_2 := by decide +kernel
private theorem bagNode_1_01_2 :
    mmrBagNodeHash sha256UInt8 id 1 hNode01 bagTail0_2 = mmrRoot3 := by decide +kernel
private theorem bagTail_0_4 :
    mmrBagTailHash sha256UInt8 id 0 hLeaf4 = bagTail0_4 := by decide +kernel
private theorem bagNode_2_03_4 :
    mmrBagNodeHash sha256UInt8 id 2 hNode03 bagTail0_4 = mmrRoot5 := by decide +kernel
private theorem bagTail_0_6 :
    mmrBagTailHash sha256UInt8 id 0 hLeaf6 = bagTail0_6 := by decide +kernel
private theorem bagNode_1_45_6 :
    mmrBagNodeHash sha256UInt8 id 1 hNode45 bagTail0_6 = bagNode1_45_6 := by decide +kernel
private theorem bagNode_2_03_456 :
    mmrBagNodeHash sha256UInt8 id 2 hNode03 bagNode1_45_6 = mmrRoot7 := by decide +kernel
private theorem leafHash_0Alt :
    leafHash sha256UInt8 (flipFirstUInt8 scittLeaf0) = hLeaf0Alt := by decide +kernel
private theorem mmrNodeHash_01Alt :
    mmrNodeHash sha256UInt8 id 1 hLeaf0Alt hLeaf1 = hNode01Alt := by decide +kernel
private theorem bagNode_1_01Alt_2 :
    mmrBagNodeHash sha256UInt8 id 1 hNode01Alt bagTail0_2 = mmrRoot3Alt := by decide +kernel
private theorem unsafePeakL_eq :
    nodeHash sha256UInt8 id hLeaf0 hLeaf1 = unsafePeakL := by decide +kernel
private theorem unsafePeakR_eq :
    nodeHash sha256UInt8 id hLeaf2 hLeaf3 = unsafePeakR := by decide +kernel
private theorem unsafeRoot_eq :
    nodeHash sha256UInt8 id unsafePeakL unsafePeakR = unsafeRoot := by decide +kernel
private theorem safeBag4_eq :
    mmrBagTailHash sha256UInt8 id 2 unsafeRoot = safeBag4 := by decide +kernel
private theorem safeBag3Tail_eq :
    mmrBagTailHash sha256UInt8 id 0 unsafePeakR = safeBag3Tail := by decide +kernel
private theorem safeBag3_eq :
    mmrBagNodeHash sha256UInt8 id 1 unsafePeakL safeBag3Tail = safeBag3 := by decide +kernel

/-! ### Composed peak-forest, bagging, and verifier reduction helpers -/

private theorem peaksRev_1 : mmrPeaksRev sha256UInt8 id [scittLeaf0] = [⟨0, hLeaf0⟩] := by
  simp only [mmrPeaksRev, List.foldl_cons, List.foldl_nil, mmrMerge, leafHash_0]
private theorem peaksRev_2 :
    mmrPeaksRev sha256UInt8 id [scittLeaf0, scittLeaf1] = [⟨1, hNode01⟩] := by
  change mmrMerge sha256UInt8 id (mmrPeaksRev sha256UInt8 id [scittLeaf0])
    ⟨0, leafHash sha256UInt8 scittLeaf1⟩ = _
  rw [peaksRev_1, leafHash_1]
  simp only [mmrMerge, ↓reduceIte, Nat.zero_add, mmrNodeHash_01]
private theorem peaksRev_3 :
    mmrPeaksRev sha256UInt8 id [scittLeaf0, scittLeaf1, scittLeaf2] =
      [⟨0, hLeaf2⟩, ⟨1, hNode01⟩] := by
  change mmrMerge sha256UInt8 id (mmrPeaksRev sha256UInt8 id [scittLeaf0, scittLeaf1])
    ⟨0, leafHash sha256UInt8 scittLeaf2⟩ = _
  rw [peaksRev_2, leafHash_2]
  simp only [mmrMerge, one_ne_zero, ↓reduceIte]
private theorem peaksRev_4 :
    mmrPeaksRev sha256UInt8 id [scittLeaf0, scittLeaf1, scittLeaf2, scittLeaf3] =
      [⟨2, hNode03⟩] := by
  change mmrMerge sha256UInt8 id (mmrPeaksRev sha256UInt8 id [scittLeaf0, scittLeaf1, scittLeaf2])
    ⟨0, leafHash sha256UInt8 scittLeaf3⟩ = _
  rw [peaksRev_3, leafHash_3]
  simp only [mmrMerge, ↓reduceIte, Nat.zero_add, Nat.reduceAdd, mmrNodeHash_23, mmrNodeHash_03]
private theorem peaksRev_5 :
    mmrPeaksRev sha256UInt8 id (scittLeaves7.take 5) = [⟨0, hLeaf4⟩, ⟨2, hNode03⟩] := by
  change mmrMerge sha256UInt8 id
    (mmrPeaksRev sha256UInt8 id [scittLeaf0, scittLeaf1, scittLeaf2, scittLeaf3])
    ⟨0, leafHash sha256UInt8 scittLeaf4⟩ = _
  rw [peaksRev_4, leafHash_4]
  simp only [mmrMerge, Nat.reduceEqDiff, ↓reduceIte]
private theorem peaksRev_6 :
    mmrPeaksRev sha256UInt8 id (scittLeaves7.take 6) = [⟨1, hNode45⟩, ⟨2, hNode03⟩] := by
  change mmrMerge sha256UInt8 id (mmrPeaksRev sha256UInt8 id (scittLeaves7.take 5))
    ⟨0, leafHash sha256UInt8 scittLeaf5⟩ = _
  rw [peaksRev_5, leafHash_5]
  simp only [mmrMerge, ↓reduceIte, Nat.zero_add, Nat.reduceEqDiff, mmrNodeHash_45]
private theorem peaksRev_7 :
    mmrPeaksRev sha256UInt8 id scittLeaves7 = [⟨0, hLeaf6⟩, ⟨1, hNode45⟩, ⟨2, hNode03⟩] := by
  change mmrMerge sha256UInt8 id (mmrPeaksRev sha256UInt8 id (scittLeaves7.take 6))
    ⟨0, leafHash sha256UInt8 scittLeaf6⟩ = _
  rw [peaksRev_6, leafHash_6]
  simp only [mmrMerge, Nat.reduceEqDiff, ↓reduceIte]

private theorem peaks_1_eq : mmrPeaks sha256UInt8 id (scittLeaves7.take 1) = peaks1 :=
  congrArg List.reverse peaksRev_1
private theorem peaks_2_eq : mmrPeaks sha256UInt8 id (scittLeaves7.take 2) = peaks2 :=
  congrArg List.reverse peaksRev_2
private theorem peaks_3_eq : mmrPeaks sha256UInt8 id (scittLeaves7.take 3) = peaks3 :=
  congrArg List.reverse peaksRev_3
private theorem peaks_5_eq : mmrPeaks sha256UInt8 id (scittLeaves7.take 5) = peaks5 :=
  congrArg List.reverse peaksRev_5
private theorem peaks_7_eq : mmrPeaks sha256UInt8 id scittLeaves7 = peaks7 :=
  congrArg List.reverse peaksRev_7

private theorem bag_1_eq : mmrBagPeaks sha256UInt8 id peaks1 = mmrRoot1 := bagTail_0_0
private theorem bag_2_eq : mmrBagPeaks sha256UInt8 id peaks2 = mmrRoot2 := bagTail_1_01
private theorem bag_3_eq : mmrBagPeaks sha256UInt8 id peaks3 = mmrRoot3 := by
  simp only [peaks3, mmrBagPeaks, bagTail_0_2, bagNode_1_01_2]
private theorem bag_5_eq : mmrBagPeaks sha256UInt8 id peaks5 = mmrRoot5 := by
  simp only [peaks5, mmrBagPeaks, bagTail_0_4, bagNode_2_03_4]
private theorem bag_7_eq : mmrBagPeaks sha256UInt8 id peaks7 = mmrRoot7 := by
  simp only [peaks7, mmrBagPeaks, bagTail_0_6, bagNode_1_45_6, bagNode_2_03_456]

private theorem perfRoot_01 :
    mmrPerfectRoot sha256UInt8 id 1 [scittLeaf0, scittLeaf1] = hNode01 := by
  change mmrNodeHash sha256UInt8 id 1
    (leafHash sha256UInt8 scittLeaf0) (leafHash sha256UInt8 scittLeaf1) = hNode01
  rw [leafHash_0, leafHash_1, mmrNodeHash_01]
private theorem perfRoot_23 :
    mmrPerfectRoot sha256UInt8 id 1 [scittLeaf2, scittLeaf3] = hNode23 := by
  change mmrNodeHash sha256UInt8 id 1
    (leafHash sha256UInt8 scittLeaf2) (leafHash sha256UInt8 scittLeaf3) = hNode23
  rw [leafHash_2, leafHash_3, mmrNodeHash_23]

private theorem verifyMMRInclusion_of {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {index size : ℕ} {leaf : List UInt8} {rcpt : MMRInclusionReceipt D}
    {root asc bag : D} {res : Bool}
    (hp : rcpt.peakIndex < rcpt.peaks.length)
    (hasc : mmrFoldAscent H toBytes 0 (index - mmrPeakOffset rcpt.peaks rcpt.peakIndex)
      (leafHash H leaf) rcpt.mountainPath = asc)
    (hbag : mmrBagPeaks H toBytes rcpt.peaks = bag)
    (hres : (strictlyDecreasingHeights rcpt.peaks && (mmrPeakSize rcpt.peaks == size) &&
      (decide (mmrPeakOffset rcpt.peaks rcpt.peakIndex ≤ index ∧
        index < mmrPeakOffset rcpt.peaks rcpt.peakIndex +
          2 ^ rcpt.peaks[rcpt.peakIndex].height) &&
        (rcpt.mountainPath.length == rcpt.peaks[rcpt.peakIndex].height) &&
        (asc == rcpt.peaks[rcpt.peakIndex].digest) && (bag == root))) = res) :
    verifyMMRInclusion H toBytes index size leaf rcpt root = res := by
  unfold verifyMMRInclusion
  rw [dite_eq_left hp]
  dsimp only
  rw [hasc, hbag, hres]

private theorem verifyMMRPeakAscent_of {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {newPeaks : List (MMRPeak D)} {oldOff : ℕ} {oldPk : MMRPeak D}
    {asc : MMRPeakAscent D} {folded : D} {res : Bool}
    (hq : asc.targetPeakIndex < newPeaks.length)
    (hfold : mmrFoldAscent H toBytes oldPk.height
      ((oldOff - mmrPeakOffset newPeaks asc.targetPeakIndex) / 2 ^ oldPk.height)
      oldPk.digest asc.path = folded)
    (hres : (decide (oldPk.height ≤ newPeaks[asc.targetPeakIndex].height ∧
      mmrPeakOffset newPeaks asc.targetPeakIndex ≤ oldOff ∧
      oldOff + 2 ^ oldPk.height ≤
        mmrPeakOffset newPeaks asc.targetPeakIndex + 2 ^ newPeaks[asc.targetPeakIndex].height ∧
      (oldOff - mmrPeakOffset newPeaks asc.targetPeakIndex) % 2 ^ oldPk.height = 0) &&
      (asc.path.length == newPeaks[asc.targetPeakIndex].height - oldPk.height) &&
      (folded == newPeaks[asc.targetPeakIndex].digest)) = res) :
    verifyMMRPeakAscent H toBytes newPeaks oldOff oldPk asc = res := by
  unfold verifyMMRPeakAscent
  rw [dite_eq_left hq]
  dsimp only
  rw [hfold, hres]

private theorem verifyMMRConsistency_one_of {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {oldSize newSize : ℕ} {oldRoot newRoot bOld bNew : D}
    {p0 : MMRPeak D} {newPeaks : List (MMRPeak D)} {a0 : MMRPeakAscent D} {ok0 res : Bool}
    (hbagOld : mmrBagPeaks H toBytes [p0] = bOld) (hbagNew : mmrBagPeaks H toBytes newPeaks = bNew)
    (ha0 : verifyMMRPeakAscent H toBytes newPeaks 0 p0 a0 = ok0)
    (hres : (decide (oldSize ≤ newSize) && strictlyDecreasingHeights [p0] &&
      strictlyDecreasingHeights newPeaks && (mmrPeakSize [p0] == oldSize) &&
      (mmrPeakSize newPeaks == newSize) && (bOld == oldRoot) && (bNew == newRoot) &&
      true && (ok0 && true)) = res) :
    verifyMMRConsistency H toBytes oldSize newSize oldRoot newRoot
      ⟨[p0], newPeaks, [a0]⟩ = res := by
  unfold verifyMMRConsistency
  rw [hbagOld, hbagNew]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, beq_self_eq_true, List.range_one,
    List.all_cons, List.all_nil, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero,
    mmrPeakOffset, List.take_zero, mmrPeakSize_nil, ha0]
  exact hres

private theorem verifyMMRConsistency_two_of {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {oldSize newSize : ℕ} {oldRoot newRoot bOld bNew : D}
    {p0 p1 : MMRPeak D} {newPeaks : List (MMRPeak D)} {a0 a1 : MMRPeakAscent D}
    {ok0 ok1 res : Bool}
    (hbagOld : mmrBagPeaks H toBytes [p0, p1] = bOld)
    (hbagNew : mmrBagPeaks H toBytes newPeaks = bNew)
    (ha0 : verifyMMRPeakAscent H toBytes newPeaks 0 p0 a0 = ok0)
    (ha1 : verifyMMRPeakAscent H toBytes newPeaks (2 ^ p0.height) p1 a1 = ok1)
    (hres : (decide (oldSize ≤ newSize) && strictlyDecreasingHeights [p0, p1] &&
      strictlyDecreasingHeights newPeaks && (2 ^ p0.height + 2 ^ p1.height == oldSize) &&
      (mmrPeakSize newPeaks == newSize) && (bOld == oldRoot) && (bNew == newRoot) &&
      true && (ok0 && (ok1 && true))) = res) :
    verifyMMRConsistency H toBytes oldSize newSize oldRoot newRoot
      ⟨[p0, p1], newPeaks, [a0, a1]⟩ = res := by
  unfold verifyMMRConsistency
  rw [hbagOld, hbagNew]
  have hr2 : List.range 2 = [0, 1] := rfl
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_self_eq_true,
    hr2, List.all_cons, List.all_nil, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
    ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, mmrPeakOffset, List.take_zero,
    List.take_succ_cons, mmrPeakSize_nil, mmrPeakSize_cons, Nat.add_zero, ha0, ha1]
  exact hres

private theorem verifyMMRConsistency_two_false_of_first_ascent {D : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} {oldSize newSize : ℕ}
    {oldRoot newRoot bOld bNew : D} {p0 p1 : MMRPeak D} {newPeaks : List (MMRPeak D)}
    {a0 a1 : MMRPeakAscent D}
    (hbagOld : mmrBagPeaks H toBytes [p0, p1] = bOld)
    (hbagNew : mmrBagPeaks H toBytes newPeaks = bNew)
    (ha0 : verifyMMRPeakAscent H toBytes newPeaks 0 p0 a0 = false) :
    verifyMMRConsistency H toBytes oldSize newSize oldRoot newRoot
        ⟨[p0, p1], newPeaks, [a0, a1]⟩ = false := by
  unfold verifyMMRConsistency
  rw [hbagOld, hbagNew]
  have hr2 : List.range 2 = [0, 1] := rfl
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_self_eq_true,
    hr2, List.all_cons, show (0 : ℕ) < 2 by decide, ↓reduceDIte, List.getElem_cons_zero,
    mmrPeakOffset, List.take_zero, mmrPeakSize_nil, ha0, Bool.false_and, Bool.and_false]

private theorem verifyMMRConsistency_false_of_oldRoot_ne {D : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} {oldSize newSize : ℕ}
    {oldRoot newRoot bOld : D} {rcpt : MMRConsistencyReceipt D}
    (hbagOld : mmrBagPeaks H toBytes rcpt.oldPeaks = bOld) (hne : bOld ≠ oldRoot) :
    verifyMMRConsistency H toBytes oldSize newSize oldRoot newRoot rcpt = false := by
  unfold verifyMMRConsistency
  rw [hbagOld, beq_eq_false_iff_ne.mpr hne]
  simp only [Bool.and_false, Bool.false_and]

private theorem unsafeVerifyMMRInclusion_of {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {index size : ℕ} {leaf : List UInt8} {rcpt : MMRInclusionReceipt D}
    {root asc bag : D} {res : Bool}
    (hp : rcpt.peakIndex < rcpt.peaks.length)
    (hasc : unsafeMMRFoldAscent H toBytes (index - mmrPeakOffset rcpt.peaks rcpt.peakIndex)
      (leafHash H leaf) rcpt.mountainPath = asc)
    (hbag : unsafeBagPeaks H toBytes rcpt.peaks = bag)
    (hres : (strictlyDecreasingHeights rcpt.peaks && (mmrPeakSize rcpt.peaks == size) &&
      (decide (mmrPeakOffset rcpt.peaks rcpt.peakIndex ≤ index ∧
        index < mmrPeakOffset rcpt.peaks rcpt.peakIndex +
          2 ^ rcpt.peaks[rcpt.peakIndex].height) &&
        (rcpt.mountainPath.length == rcpt.peaks[rcpt.peakIndex].height) &&
        (asc == rcpt.peaks[rcpt.peakIndex].digest) && (bag == root))) = res) :
    unsafeVerifyMMRInclusion H toBytes index size leaf rcpt root = res := by
  unfold unsafeVerifyMMRInclusion
  rw [dite_eq_left hp]
  dsimp only
  rw [hasc, hbag, hres]

/-! ### 1. Domain- and height-separated preimages and real SHA-256 node/bagging hashes -/

/-- Synthetic clean-core MMR preimage framing (`SCITT.lean` repo-original model, not RFC 9942
CBOR/COSE wire format: `mmrNodeInput` including 2-byte LEB128 height `128`, `mmrBagNodeInput`,
`mmrBagTailInput`), exact SHA-256 digests (`mmrNodeHash`, `mmrBagNodeHash`, `mmrBagTailHash`), and
domain separation against untagged `nodeHash` and `leafHash`. -/
theorem scitt_cleanCore_preimages_and_domain_separation :
    mmrNodeInput id 1 hLeaf0 hLeaf1 = 0x01 :: 0x01 :: (hLeaf0 ++ hLeaf1) ∧
    mmrNodeInput id 128 hLeaf0 hLeaf1 = 0x01 :: 0x80 :: 0x01 :: (hLeaf0 ++ hLeaf1) ∧
    mmrBagNodeInput id 2 hNode03 bagNode1_45_6 = 0x02 :: 0x02 :: (hNode03 ++ bagNode1_45_6) ∧
    mmrBagTailInput id 0 hLeaf6 = 0x03 :: 0x00 :: hLeaf6 ∧
    mmrNodeHash sha256UInt8 id 1 hLeaf0 hLeaf1 = hNode01 ∧
    mmrBagNodeHash sha256UInt8 id 2 hNode03 bagNode1_45_6 = mmrRoot7 ∧
    mmrBagTailHash sha256UInt8 id 0 hLeaf6 = bagTail0_6 ∧
    hNode01 ≠ unsafePeakL ∧
    mmrRoot1 ≠ hLeaf0 ∧
    mmrRoot1 ≠ mmrRoot0 :=
  ⟨by decide, by decide, by decide, by decide,
   mmrNodeHash_01, bagNode_2_03_456, bagTail_0_6,
   by decide, by decide, by decide⟩

/-! ### 2. Exact `mmrPeaks`, `mmrBagPeaks`, and `mmrRoot` over real SHA-256 (`n = 0,1,2,3,5,7`) -/

/-- Synthetic clean-core MMR peak forests (`mmrPeaks`), bagged peak commitments (`mmrBagPeaks`),
and final SHA-256 roots (`mmrRoot`) across `n = 0` (`[]`), `n = 1` (`[0]`), `n = 2` (`[1]`),
`n = 3` (`[1, 0]`), `n = 5` (`[2, 0]`), and `n = 7` (`[2, 1, 0]`, full 3-peak bagging). -/
theorem scitt_cleanCore_mmr_peaks_and_roots_sha256 :
    mmrPeaks sha256UInt8 id [] = [] ∧
    mmrRoot sha256UInt8 id [] = mmrRoot0 ∧
    mmrPeaks sha256UInt8 id (scittLeaves7.take 1) = peaks1 ∧
    mmrBagPeaks sha256UInt8 id peaks1 = mmrRoot1 ∧
    mmrRoot sha256UInt8 id (scittLeaves7.take 1) = mmrRoot1 ∧
    mmrPeaks sha256UInt8 id (scittLeaves7.take 2) = peaks2 ∧
    mmrBagPeaks sha256UInt8 id peaks2 = mmrRoot2 ∧
    mmrRoot sha256UInt8 id (scittLeaves7.take 2) = mmrRoot2 ∧
    mmrPeaks sha256UInt8 id (scittLeaves7.take 3) = peaks3 ∧
    mmrBagPeaks sha256UInt8 id peaks3 = mmrRoot3 ∧
    mmrRoot sha256UInt8 id (scittLeaves7.take 3) = mmrRoot3 ∧
    mmrPeaks sha256UInt8 id (scittLeaves7.take 5) = peaks5 ∧
    mmrBagPeaks sha256UInt8 id peaks5 = mmrRoot5 ∧
    mmrRoot sha256UInt8 id (scittLeaves7.take 5) = mmrRoot5 ∧
    mmrPeaks sha256UInt8 id scittLeaves7 = peaks7 ∧
    mmrBagPeaks sha256UInt8 id peaks7 = mmrRoot7 ∧
    mmrRoot sha256UInt8 id scittLeaves7 = mmrRoot7 ∧
    peaks1.map MMRPeak.height = [0] ∧
    peaks2.map MMRPeak.height = [1] ∧
    peaks3.map MMRPeak.height = [1, 0] ∧
    peaks5.map MMRPeak.height = [2, 0] ∧
    peaks7.map MMRPeak.height = [2, 1, 0] := by
  refine ⟨rfl, sha256_empty,
    peaks_1_eq, bag_1_eq, by rw [mmrRoot, peaks_1_eq, bag_1_eq],
    peaks_2_eq, bag_2_eq, by rw [mmrRoot, peaks_2_eq, bag_2_eq],
    peaks_3_eq, bag_3_eq, by rw [mmrRoot, peaks_3_eq, bag_3_eq],
    peaks_5_eq, bag_5_eq, by rw [mmrRoot, peaks_5_eq, bag_5_eq],
    peaks_7_eq, bag_7_eq, by rw [mmrRoot, peaks_7_eq, bag_7_eq],
    rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Real SHA-256 inclusion receipts (`mmrInclusionReceipt` / `verifyMMRInclusion`) -/

/-- Synthetic clean-core SHA-256 MMR inclusion receipts and positive `verifyMMRInclusion` checks
spanning distinct peaks in both the 5-leaf (`[2, 0]`: leaves `0, 3, 4`) and 7-leaf (`[2, 1, 0]`:
leaves `0, 2, 5, 6`) MMRs. -/
theorem scitt_cleanCore_inclusion_5leaf_and_7leaf_sha256 :
    let r5_0 : MMRInclusionReceipt (List UInt8) := ⟨0, [hLeaf1, hNode23], peaks5⟩
    let r5_3 : MMRInclusionReceipt (List UInt8) := ⟨0, [hLeaf2, hNode01], peaks5⟩
    let r5_4 : MMRInclusionReceipt (List UInt8) := ⟨1, [], peaks5⟩
    let r7_0 : MMRInclusionReceipt (List UInt8) := ⟨0, [hLeaf1, hNode23], peaks7⟩
    let r7_2 : MMRInclusionReceipt (List UInt8) := ⟨0, [hLeaf3, hNode01], peaks7⟩
    let r7_5 : MMRInclusionReceipt (List UInt8) := ⟨1, [hLeaf4], peaks7⟩
    let r7_6 : MMRInclusionReceipt (List UInt8) := ⟨2, [], peaks7⟩
    mmrInclusionReceipt sha256UInt8 id (scittLeaves7.take 5) 0 = r5_0 ∧
    mmrInclusionReceipt sha256UInt8 id (scittLeaves7.take 5) 3 = r5_3 ∧
    mmrInclusionReceipt sha256UInt8 id (scittLeaves7.take 5) 4 = r5_4 ∧
    mmrInclusionReceipt sha256UInt8 id scittLeaves7 0 = r7_0 ∧
    mmrInclusionReceipt sha256UInt8 id scittLeaves7 2 = r7_2 ∧
    mmrInclusionReceipt sha256UInt8 id scittLeaves7 5 = r7_5 ∧
    mmrInclusionReceipt sha256UInt8 id scittLeaves7 6 = r7_6 ∧
    verifyMMRInclusion sha256UInt8 id 0 5 scittLeaf0 r5_0 mmrRoot5 = true ∧
    verifyMMRInclusion sha256UInt8 id 3 5 scittLeaf3 r5_3 mmrRoot5 = true ∧
    verifyMMRInclusion sha256UInt8 id 4 5 scittLeaf4 r5_4 mmrRoot5 = true ∧
    verifyMMRInclusion sha256UInt8 id 0 7 scittLeaf0 r7_0 mmrRoot7 = true ∧
    verifyMMRInclusion sha256UInt8 id 2 7 scittLeaf2 r7_2 mmrRoot7 = true ∧
    verifyMMRInclusion sha256UInt8 id 5 7 scittLeaf5 r7_5 mmrRoot7 = true ∧
    verifyMMRInclusion sha256UInt8 id 6 7 scittLeaf6 r7_6 mmrRoot7 = true := by
  have hAsc0 : mmrFoldAscent sha256UInt8 id 0 0 (leafHash sha256UInt8 scittLeaf0)
      [hLeaf1, hNode23] = hNode03 := by
    change mmrNodeHash sha256UInt8 id 2
      (mmrNodeHash sha256UInt8 id 1 (leafHash sha256UInt8 scittLeaf0) hLeaf1) hNode23 = hNode03
    rw [leafHash_0, mmrNodeHash_01, mmrNodeHash_03]
  have hAsc2 : mmrFoldAscent sha256UInt8 id 0 2 (leafHash sha256UInt8 scittLeaf2)
      [hLeaf3, hNode01] = hNode03 := by
    change mmrNodeHash sha256UInt8 id 2 hNode01
      (mmrNodeHash sha256UInt8 id 1 (leafHash sha256UInt8 scittLeaf2) hLeaf3) = hNode03
    rw [leafHash_2, mmrNodeHash_23, mmrNodeHash_03]
  have hAsc3 : mmrFoldAscent sha256UInt8 id 0 3 (leafHash sha256UInt8 scittLeaf3)
      [hLeaf2, hNode01] = hNode03 := by
    change mmrNodeHash sha256UInt8 id 2 hNode01
      (mmrNodeHash sha256UInt8 id 1 hLeaf2 (leafHash sha256UInt8 scittLeaf3)) = hNode03
    rw [leafHash_3, mmrNodeHash_23, mmrNodeHash_03]
  have hAsc5 : mmrFoldAscent sha256UInt8 id 0 1 (leafHash sha256UInt8 scittLeaf5)
      [hLeaf4] = hNode45 := by
    change mmrNodeHash sha256UInt8 id 1 hLeaf4 (leafHash sha256UInt8 scittLeaf5) = hNode45
    rw [leafHash_5, mmrNodeHash_45]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    verifyMMRInclusion_of (by decide) hAsc0 bag_5_eq (by decide),
    verifyMMRInclusion_of (by decide) hAsc3 bag_5_eq (by decide),
    verifyMMRInclusion_of (by decide) leafHash_4 bag_5_eq (by decide),
    verifyMMRInclusion_of (by decide) hAsc0 bag_7_eq (by decide),
    verifyMMRInclusion_of (by decide) hAsc2 bag_7_eq (by decide),
    verifyMMRInclusion_of (by decide) hAsc5 bag_7_eq (by decide),
    verifyMMRInclusion_of (by decide) leafHash_6 bag_7_eq (by decide)⟩
  · unfold mmrInclusionReceipt
    rw [peaks_5_eq]
    change MMRInclusionReceipt.mk 0 [leafHash sha256UInt8 scittLeaf1,
      mmrPerfectRoot sha256UInt8 id 1 [scittLeaf2, scittLeaf3]] peaks5 = _
    rw [leafHash_1, perfRoot_23]
  · unfold mmrInclusionReceipt
    rw [peaks_5_eq]
    change MMRInclusionReceipt.mk 0 [leafHash sha256UInt8 scittLeaf2,
      mmrPerfectRoot sha256UInt8 id 1 [scittLeaf0, scittLeaf1]] peaks5 = _
    rw [leafHash_2, perfRoot_01]
  · unfold mmrInclusionReceipt
    rw [peaks_5_eq]
    rfl
  · unfold mmrInclusionReceipt
    rw [peaks_7_eq]
    change MMRInclusionReceipt.mk 0 [leafHash sha256UInt8 scittLeaf1,
      mmrPerfectRoot sha256UInt8 id 1 [scittLeaf2, scittLeaf3]] peaks7 = _
    rw [leafHash_1, perfRoot_23]
  · unfold mmrInclusionReceipt
    rw [peaks_7_eq]
    change MMRInclusionReceipt.mk 0 [leafHash sha256UInt8 scittLeaf3,
      mmrPerfectRoot sha256UInt8 id 1 [scittLeaf0, scittLeaf1]] peaks7 = _
    rw [leafHash_3, perfRoot_01]
  · unfold mmrInclusionReceipt
    rw [peaks_7_eq]
    change MMRInclusionReceipt.mk 1 [leafHash sha256UInt8 scittLeaf4] peaks7 = _
    rw [leafHash_4]
  · unfold mmrInclusionReceipt
    rw [peaks_7_eq]
    rfl

/-- Synthetic clean-core SHA-256 negative inclusion checks: `verifyMMRInclusion` rejects a flipped
leaf byte, wrong leaf index, wrong sibling digest, mutated peak heights (both non-decreasing and
height-tag-mutated with matching size and ascent), wrong root, wrong tree size, and truncated
mountain path. -/
theorem scitt_cleanCore_inclusion_tamper_rejection_sha256 :
    let r7_5 : MMRInclusionReceipt (List UInt8) := ⟨1, [hLeaf4], peaks7⟩
    let r7_6 : MMRInclusionReceipt (List UInt8) := ⟨2, [], peaks7⟩
    verifyMMRInclusion sha256UInt8 id 5 7 (flipFirstUInt8 scittLeaf5) r7_5 mmrRoot7 = false ∧
    verifyMMRInclusion sha256UInt8 id 4 7 scittLeaf5 r7_5 mmrRoot7 = false ∧
    verifyMMRInclusion sha256UInt8 id 5 7 scittLeaf5 ⟨1, [flipFirstUInt8 hLeaf4], peaks7⟩
      mmrRoot7 = false ∧
    verifyMMRInclusion sha256UInt8 id 6 7 scittLeaf6
      ⟨2, [], [⟨2, hNode03⟩, ⟨2, hNode45⟩, ⟨0, hLeaf6⟩]⟩ mmrRoot7 = false ∧
    -- Mutated peak height (2 → 3) with size = 11 & index = 10: ascent passes, bagging fails
    verifyMMRInclusion sha256UInt8 id 10 11 scittLeaf6
      ⟨2, [], [⟨3, hNode03⟩, ⟨1, hNode45⟩, ⟨0, hLeaf6⟩]⟩ mmrRoot7 = false ∧
    verifyMMRInclusion sha256UInt8 id 6 7 scittLeaf6 r7_6 (flipFirstUInt8 mmrRoot7) = false ∧
    verifyMMRInclusion sha256UInt8 id 6 6 scittLeaf6 r7_6 mmrRoot7 = false ∧
    verifyMMRInclusion sha256UInt8 id 5 7 scittLeaf5 ⟨1, [], peaks7⟩ mmrRoot7 = false :=
  ⟨verifyMMRInclusion_of (by decide) rfl bag_7_eq (by decide +kernel),
   verifyMMRInclusion_of (by decide)
      (congrArg (fun d => mmrFoldAscent sha256UInt8 id 0 0 d [hLeaf4]) leafHash_5)
      bag_7_eq (by decide +kernel),
   verifyMMRInclusion_of (by decide)
      (congrArg (fun d => mmrFoldAscent sha256UInt8 id 0 1 d [flipFirstUInt8 hLeaf4]) leafHash_5)
      bag_7_eq (by decide +kernel),
   by decide +kernel,
   verifyMMRInclusion_of (by decide) leafHash_6
      (show mmrBagPeaks sha256UInt8 id [⟨3, hNode03⟩, ⟨1, hNode45⟩, ⟨0, hLeaf6⟩] =
        mmrBagNodeHash sha256UInt8 id 3 hNode03 bagNode1_45_6 by
          simp only [mmrBagPeaks, bagTail_0_6, bagNode_1_45_6]) (by decide +kernel),
   verifyMMRInclusion_of (by decide) leafHash_6 bag_7_eq (by decide),
   by decide +kernel,
   verifyMMRInclusion_of (by decide) leafHash_5 bag_7_eq (by decide)⟩

/-! ### 4. Real SHA-256 consistency receipts (`mmrConsistencyReceipt` / `verifyMMRConsistency`) -/

/-- Synthetic clean-core SHA-256 MMR consistency receipts and positive `verifyMMRConsistency`
checks across growth transitions `1 → 3`, `3 → 5`, `3 → 7`, and `5 → 7`. -/
theorem scitt_cleanCore_consistency_transitions_sha256 :
    let c1_3 : MMRConsistencyReceipt (List UInt8) := ⟨peaks1, peaks3, [⟨0, [hLeaf1]⟩]⟩
    let c3_5 : MMRConsistencyReceipt (List UInt8) :=
      ⟨peaks3, peaks5, [⟨0, [hNode23]⟩, ⟨0, [hLeaf3, hNode01]⟩]⟩
    let c3_7 : MMRConsistencyReceipt (List UInt8) :=
      ⟨peaks3, peaks7, [⟨0, [hNode23]⟩, ⟨0, [hLeaf3, hNode01]⟩]⟩
    let c5_7 : MMRConsistencyReceipt (List UInt8) :=
      ⟨peaks5, peaks7, [⟨0, []⟩, ⟨1, [hLeaf5]⟩]⟩
    mmrConsistencyReceipt sha256UInt8 id (scittLeaves7.take 1) (scittLeaves7.take 3) = c1_3 ∧
    mmrConsistencyReceipt sha256UInt8 id (scittLeaves7.take 3) (scittLeaves7.take 5) = c3_5 ∧
    mmrConsistencyReceipt sha256UInt8 id (scittLeaves7.take 3) scittLeaves7 = c3_7 ∧
    mmrConsistencyReceipt sha256UInt8 id (scittLeaves7.take 5) scittLeaves7 = c5_7 ∧
    verifyMMRConsistency sha256UInt8 id 1 3 mmrRoot1 mmrRoot3 c1_3 = true ∧
    verifyMMRConsistency sha256UInt8 id 3 5 mmrRoot3 mmrRoot5 c3_5 = true ∧
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3 mmrRoot7 c3_7 = true ∧
    verifyMMRConsistency sha256UInt8 id 5 7 mmrRoot5 mmrRoot7 c5_7 = true := by
  have hFold13 : mmrFoldAscent sha256UInt8 id 0 0 hLeaf0 [hLeaf1] = hNode01 := mmrNodeHash_01
  have hFold3_p0 : mmrFoldAscent sha256UInt8 id 1 0 hNode01 [hNode23] = hNode03 := mmrNodeHash_03
  have hFold3_p1 : mmrFoldAscent sha256UInt8 id 0 2 hLeaf2 [hLeaf3, hNode01] = hNode03 := by
    change mmrNodeHash sha256UInt8 id 2 hNode01 (mmrNodeHash sha256UInt8 id 1 hLeaf2 hLeaf3) =
      hNode03
    rw [mmrNodeHash_23, mmrNodeHash_03]
  have hFold5_p1 : mmrFoldAscent sha256UInt8 id 0 0 hLeaf4 [hLeaf5] = hNode45 := mmrNodeHash_45
  have ha13 : verifyMMRPeakAscent sha256UInt8 id peaks3 0 ⟨0, hLeaf0⟩ ⟨0, [hLeaf1]⟩ = true :=
    verifyMMRPeakAscent_of (by decide) hFold13 (by decide)
  have ha35_0 : verifyMMRPeakAscent sha256UInt8 id peaks5 0 ⟨1, hNode01⟩ ⟨0, [hNode23]⟩ = true :=
    verifyMMRPeakAscent_of (by decide) hFold3_p0 (by decide)
  have ha35_1 : verifyMMRPeakAscent sha256UInt8 id peaks5 2 ⟨0, hLeaf2⟩ ⟨0, [hLeaf3, hNode01]⟩ =
      true :=
    verifyMMRPeakAscent_of (by decide) hFold3_p1 (by decide)
  have ha37_0 : verifyMMRPeakAscent sha256UInt8 id peaks7 0 ⟨1, hNode01⟩ ⟨0, [hNode23]⟩ = true :=
    verifyMMRPeakAscent_of (by decide) hFold3_p0 (by decide)
  have ha37_1 : verifyMMRPeakAscent sha256UInt8 id peaks7 2 ⟨0, hLeaf2⟩ ⟨0, [hLeaf3, hNode01]⟩ =
      true :=
    verifyMMRPeakAscent_of (by decide) hFold3_p1 (by decide)
  have ha57_0 : verifyMMRPeakAscent sha256UInt8 id peaks7 0 ⟨2, hNode03⟩ ⟨0, []⟩ = true :=
    verifyMMRPeakAscent_of (by decide) rfl (by decide)
  have ha57_1 : verifyMMRPeakAscent sha256UInt8 id peaks7 4 ⟨0, hLeaf4⟩ ⟨1, [hLeaf5]⟩ = true :=
    verifyMMRPeakAscent_of (by decide) hFold5_p1 (by decide)
  refine ⟨?_, ?_, ?_, ?_,
    verifyMMRConsistency_one_of bag_1_eq bag_3_eq ha13 (by decide),
    verifyMMRConsistency_two_of bag_3_eq bag_5_eq ha35_0 ha35_1 (by decide),
    verifyMMRConsistency_two_of bag_3_eq bag_7_eq ha37_0 ha37_1 (by decide),
    verifyMMRConsistency_two_of bag_5_eq bag_7_eq ha57_0 ha57_1 (by decide)⟩
  · unfold mmrConsistencyReceipt
    rw [peaks_1_eq, peaks_3_eq]
    change MMRConsistencyReceipt.mk peaks1 peaks3 [⟨0, [leafHash sha256UInt8 scittLeaf1]⟩] = _
    rw [leafHash_1]
  · unfold mmrConsistencyReceipt
    rw [peaks_3_eq, peaks_5_eq]
    change MMRConsistencyReceipt.mk peaks3 peaks5
      [⟨0, [mmrPerfectRoot sha256UInt8 id 1 [scittLeaf2, scittLeaf3]]⟩,
       ⟨0, [leafHash sha256UInt8 scittLeaf3,
        mmrPerfectRoot sha256UInt8 id 1 [scittLeaf0, scittLeaf1]]⟩] = _
    rw [leafHash_3, perfRoot_01, perfRoot_23]
  · unfold mmrConsistencyReceipt
    rw [peaks_3_eq, peaks_7_eq]
    change MMRConsistencyReceipt.mk peaks3 peaks7
      [⟨0, [mmrPerfectRoot sha256UInt8 id 1 [scittLeaf2, scittLeaf3]]⟩,
       ⟨0, [leafHash sha256UInt8 scittLeaf3,
        mmrPerfectRoot sha256UInt8 id 1 [scittLeaf0, scittLeaf1]]⟩] = _
    rw [leafHash_3, perfRoot_01, perfRoot_23]
  · unfold mmrConsistencyReceipt
    rw [peaks_5_eq, peaks_7_eq]
    change MMRConsistencyReceipt.mk peaks5 peaks7
      [⟨0, []⟩, ⟨1, [leafHash sha256UInt8 scittLeaf5]⟩] = _
    rw [leafHash_5]

/-- Synthetic clean-core SHA-256 consistency equivocation and tamper rejections:
`verifyMMRConsistency` rejects an altered historical leaf (both root mismatch and
matching-forged-old-peaks ascent failure), truncated or permuted peak lists, a tampered ascent
sibling digest, wrong target peak index, and reversed tree sizes. -/
theorem scitt_cleanCore_consistency_tamper_rejection_sha256 :
    let leaves3Alt : List (List UInt8) := [flipFirstUInt8 scittLeaf0, scittLeaf1, scittLeaf2]
    let peaks3Alt : List (MMRPeak (List UInt8)) := [⟨1, hNode01Alt⟩, ⟨0, hLeaf2⟩]
    let c3_7 : MMRConsistencyReceipt (List UInt8) :=
      ⟨peaks3, peaks7, [⟨0, [hNode23]⟩, ⟨0, [hLeaf3, hNode01]⟩]⟩
    mmrRoot sha256UInt8 id leaves3Alt = mmrRoot3Alt ∧
    mmrRoot3Alt ≠ mmrRoot3 ∧
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3Alt mmrRoot7 c3_7 = false ∧
    -- Altered historical leaf with matching `peaks3Alt` (bagging passes, peak-0 ascent fails!)
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3Alt mmrRoot7
      ⟨peaks3Alt, peaks7, [⟨0, [hNode23]⟩, ⟨0, [hLeaf3, hNode01Alt]⟩]⟩ = false ∧
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3 mmrRoot7
      ⟨peaks3.take 1, peaks7, [⟨0, [hNode23]⟩]⟩ = false ∧
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3 mmrRoot7
      ⟨peaks3, peaks7.take 2, [⟨0, [hNode23]⟩, ⟨0, [hLeaf3, hNode01]⟩]⟩ = false ∧
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3 mmrRoot7
      ⟨[⟨0, hLeaf2⟩, ⟨1, hNode01⟩], peaks7, [⟨0, [hLeaf3, hNode01]⟩, ⟨0, [hNode23]⟩]⟩ = false ∧
    verifyMMRConsistency sha256UInt8 id 3 7 mmrRoot3 mmrRoot7
      ⟨peaks3, peaks7, [⟨0, [flipFirstUInt8 hNode23]⟩, ⟨0, [hLeaf3, hNode01]⟩]⟩ = false ∧
    verifyMMRConsistency sha256UInt8 id 5 7 mmrRoot5 mmrRoot7
      ⟨peaks5, peaks7, [⟨1, []⟩, ⟨1, [hLeaf5]⟩]⟩ = false ∧
    verifyMMRConsistency sha256UInt8 id 7 3 mmrRoot7 mmrRoot3 c3_7 = false := by
  have hPeaks3Alt : mmrPeaks sha256UInt8 id [flipFirstUInt8 scittLeaf0, scittLeaf1, scittLeaf2] =
      [⟨1, hNode01Alt⟩, ⟨0, hLeaf2⟩] := by
    have h1 : mmrPeaksRev sha256UInt8 id [flipFirstUInt8 scittLeaf0] = [⟨0, hLeaf0Alt⟩] := by
      simp only [mmrPeaksRev, List.foldl_cons, List.foldl_nil, mmrMerge, leafHash_0Alt]
    have h2 : mmrPeaksRev sha256UInt8 id [flipFirstUInt8 scittLeaf0, scittLeaf1] =
        [⟨1, hNode01Alt⟩] := by
      change mmrMerge sha256UInt8 id (mmrPeaksRev sha256UInt8 id [flipFirstUInt8 scittLeaf0])
        ⟨0, leafHash sha256UInt8 scittLeaf1⟩ = _
      rw [h1, leafHash_1]
      simp only [mmrMerge, ↓reduceIte, Nat.zero_add, mmrNodeHash_01Alt]
    have h3 : mmrPeaksRev sha256UInt8 id [flipFirstUInt8 scittLeaf0, scittLeaf1, scittLeaf2] =
        [⟨0, hLeaf2⟩, ⟨1, hNode01Alt⟩] := by
      change mmrMerge sha256UInt8 id
        (mmrPeaksRev sha256UInt8 id [flipFirstUInt8 scittLeaf0, scittLeaf1])
        ⟨0, leafHash sha256UInt8 scittLeaf2⟩ = _
      rw [h2, leafHash_2]
      simp only [mmrMerge, one_ne_zero, ↓reduceIte]
    exact congrArg List.reverse h3
  have hBag3Alt : mmrBagPeaks sha256UInt8 id [⟨1, hNode01Alt⟩, ⟨0, hLeaf2⟩] = mmrRoot3Alt := by
    simp only [mmrBagPeaks, bagTail_0_2, bagNode_1_01Alt_2]
  have haAlt : verifyMMRPeakAscent sha256UInt8 id peaks7 0 ⟨1, hNode01Alt⟩ ⟨0, [hNode23]⟩ =
      false :=
    verifyMMRPeakAscent_of (by decide) rfl (by decide +kernel)
  have haBadSib : verifyMMRPeakAscent sha256UInt8 id peaks7 0 ⟨1, hNode01⟩
      ⟨0, [flipFirstUInt8 hNode23]⟩ = false :=
    verifyMMRPeakAscent_of (by decide) rfl (by decide +kernel)
  have haBadTgt : verifyMMRPeakAscent sha256UInt8 id peaks7 0 ⟨2, hNode03⟩ ⟨1, []⟩ = false :=
    verifyMMRPeakAscent_of (by decide) rfl (by decide)
  exact ⟨by rw [mmrRoot, hPeaks3Alt, hBag3Alt], by decide,
    verifyMMRConsistency_false_of_oldRoot_ne bag_3_eq (by decide),
    verifyMMRConsistency_two_false_of_first_ascent hBag3Alt bag_7_eq haAlt,
    by decide +kernel, by decide +kernel, by decide +kernel,
    verifyMMRConsistency_two_false_of_first_ascent bag_3_eq bag_7_eq haBadSib,
    verifyMMRConsistency_two_false_of_first_ascent bag_5_eq bag_7_eq haBadTgt,
    by decide +kernel⟩

/-! ### 5. Real SHA-256 peak-bagging forgery contrast (`unsafeVerifyMMRInclusion` vs canonical) -/

/-- Synthetic clean-core SHA-256 peak-bagging forgery contrast: without domain/height separation,
`unsafeBagPeaks` hashes both a 4-leaf forest `[⟨2, unsafeRoot⟩]` and a forged 3-leaf forest
`[⟨1, unsafePeakL⟩, ⟨0, unsafePeakR⟩]` (where internal subtree `unsafePeakR` of leaves 2–3
masquerades as a height-0 peak) to the exact same 32-byte SHA-256 root `unsafeRoot`, causing
`unsafeVerifyMMRInclusion` to accept leaf `0` under BOTH `size = 4` and `size = 3`. By contrast,
canonical `mmrBagPeaks` produces distinct 32-byte roots (`safeBag4 ≠ safeBag3`) and
`verifyMMRInclusion` rejects the forged receipts. -/
theorem scitt_cleanCore_peak_bagging_forgery_contrast_sha256 :
    let unsafePeaks4 : List (MMRPeak (List UInt8)) := [⟨2, unsafeRoot⟩]
    let unsafePeaks3 : List (MMRPeak (List UInt8)) := [⟨1, unsafePeakL⟩, ⟨0, unsafePeakR⟩]
    let rcpt4 : MMRInclusionReceipt (List UInt8) := ⟨0, [hLeaf1, unsafePeakR], unsafePeaks4⟩
    let rcpt3 : MMRInclusionReceipt (List UInt8) := ⟨0, [hLeaf1], unsafePeaks3⟩
    nodeHash sha256UInt8 id (leafHash sha256UInt8 scittLeaf2)
      (leafHash sha256UInt8 scittLeaf3) = unsafePeakR ∧
    unsafeBagPeaks sha256UInt8 id unsafePeaks4 = unsafeRoot ∧
    unsafeBagPeaks sha256UInt8 id unsafePeaks3 = unsafeRoot ∧
    unsafeVerifyMMRInclusion sha256UInt8 id 0 4 scittLeaf0 rcpt4 unsafeRoot = true ∧
    unsafeVerifyMMRInclusion sha256UInt8 id 0 3 scittLeaf0 rcpt3 unsafeRoot = true ∧
    mmrBagPeaks sha256UInt8 id unsafePeaks4 = safeBag4 ∧
    mmrBagPeaks sha256UInt8 id unsafePeaks3 = safeBag3 ∧
    safeBag4 ≠ safeBag3 ∧
    verifyMMRInclusion sha256UInt8 id 0 3 scittLeaf0 rcpt3 safeBag4 = false ∧
    verifyMMRInclusion sha256UInt8 id 0 3 scittLeaf0 rcpt3 unsafeRoot = false ∧
    verifyMMRInclusion sha256UInt8 id 0 4 scittLeaf0 rcpt4 safeBag4 = false := by
  have hSafe3 : mmrBagPeaks sha256UInt8 id [⟨1, unsafePeakL⟩, ⟨0, unsafePeakR⟩] = safeBag3 := by
    simp only [mmrBagPeaks, safeBag3Tail_eq, safeBag3_eq]
  have hUnsafeAsc4 : unsafeMMRFoldAscent sha256UInt8 id 0 (leafHash sha256UInt8 scittLeaf0)
      [hLeaf1, unsafePeakR] = unsafeRoot := by
    change nodeHash sha256UInt8 id
      (nodeHash sha256UInt8 id (leafHash sha256UInt8 scittLeaf0) hLeaf1) unsafePeakR = unsafeRoot
    rw [leafHash_0, unsafePeakL_eq, unsafeRoot_eq]
  have hUnsafeAsc3 : unsafeMMRFoldAscent sha256UInt8 id 0 (leafHash sha256UInt8 scittLeaf0)
      [hLeaf1] = unsafePeakL := by
    change nodeHash sha256UInt8 id (leafHash sha256UInt8 scittLeaf0) hLeaf1 = unsafePeakL
    rw [leafHash_0, unsafePeakL_eq]
  have hSafeAsc3 : mmrFoldAscent sha256UInt8 id 0 0 (leafHash sha256UInt8 scittLeaf0)
      [hLeaf1] = hNode01 := by
    change mmrNodeHash sha256UInt8 id 1 (leafHash sha256UInt8 scittLeaf0) hLeaf1 = hNode01
    rw [leafHash_0, mmrNodeHash_01]
  have hSafeAsc4 : mmrFoldAscent sha256UInt8 id 0 0 (leafHash sha256UInt8 scittLeaf0)
      [hLeaf1, unsafePeakR] = mmrNodeHash sha256UInt8 id 2 hNode01 unsafePeakR := by
    change mmrNodeHash sha256UInt8 id 2
      (mmrNodeHash sha256UInt8 id 1 (leafHash sha256UInt8 scittLeaf0) hLeaf1) unsafePeakR = _
    rw [leafHash_0, mmrNodeHash_01]
  exact ⟨by rw [leafHash_2, leafHash_3, unsafePeakR_eq], rfl, unsafeRoot_eq,
    unsafeVerifyMMRInclusion_of (by decide) hUnsafeAsc4 rfl (by decide),
    unsafeVerifyMMRInclusion_of (by decide) hUnsafeAsc3 unsafeRoot_eq (by decide),
    safeBag4_eq, hSafe3, by decide,
    verifyMMRInclusion_of (by decide) hSafeAsc3 hSafe3 (by decide),
    verifyMMRInclusion_of (by decide) hSafeAsc3 hSafe3 (by decide),
    verifyMMRInclusion_of (by decide) hSafeAsc4 safeBag4_eq (by decide +kernel)⟩

/-! ### 6. Concrete non-constant truncated-SHA-256 (`sha256Trunc1`) collision extraction -/

/-- Concrete collision extraction for `extractMMRBagCollision` and `extractMMRAscentCollision`
using non-constant 1-byte-truncated SHA-256 (`sha256Trunc1`): covers top-level unequal-height
peak bagging, recursive 2-peak tail bagging, and a 2-step mountain ascent whose first step stays
distinct (`[0x9c] ≠ [0x31]`) before colliding at height 2 (`[0xcb]`). -/
theorem scitt_cleanCore_extract_bag_and_ascent_collisions_trunc1 :
    let uBagTop := mmrBagTailInput id 0 [0x00]
    let vBagTop := mmrBagTailInput id 1 [0xc0]
    let uBagRec := mmrBagTailInput id 0 [0x13]
    let vBagRec := mmrBagTailInput id 0 [0x14]
    let uAsc := mmrNodeInput id 2 [0x9c] [0x0a]
    let vAsc := mmrNodeInput id 2 [0x31] [0x0a]
    extractMMRBagCollision sha256Trunc1 id [⟨0, [0x00]⟩] [⟨1, [0xc0]⟩] =
      some (uBagTop, vBagTop) ∧
    uBagTop ≠ vBagTop ∧ sha256Trunc1 uBagTop = sha256Trunc1 vBagTop ∧
    extractMMRBagCollision sha256Trunc1 id
        [⟨2, [0x07]⟩, ⟨0, [0x13]⟩] [⟨2, [0x07]⟩, ⟨0, [0x14]⟩] =
      some (uBagRec, vBagRec) ∧
    uBagRec ≠ vBagRec ∧ sha256Trunc1 uBagRec = sha256Trunc1 vBagRec ∧
    extractMMRAscentCollision sha256Trunc1 id 0 0 [0x00] [0x01] [[0x14], [0x0a]] [[0x14], [0x0a]] =
      some (uAsc, vAsc) ∧
    uAsc ≠ vAsc ∧ sha256Trunc1 uAsc = sha256Trunc1 vAsc := by
  decide +kernel

/-- Concrete collision extraction for `extractMMRPerfectLeafCollision`,
`extractMMRInclusionCollision`, and `extractMMRConsistencyCollision` under non-constant
`sha256Trunc1`: leaves `[0x01]` (`0xb4`) and `[0x0a]` (`0x67`) have distinct leaf hashes yet
collide with sibling `[0x0c]` (`0xfe`) at height 1 (`0xb3`), producing a direct perfect-subtree
collision (while identical slices return `none`), an accepted forged inclusion receipt, and two
accepted equivocating consistency receipts (ascent-collision and perfect-leaf-collision branches).
-/
theorem scitt_cleanCore_extract_inclusion_and_consistency_collisions_trunc1 :
    let logA : List (List UInt8) := [[0x01], [0x0c]]
    let logB : List (List UInt8) := [[0x0a], [0x0c]]
    let log1 : List (List UInt8) := [[0x01]]
    let incRcpt : MMRInclusionReceipt (List UInt8) := ⟨0, [[0xfe]], [⟨1, [0xb3]⟩]⟩
    let consRcptAsc : MMRConsistencyReceipt (List UInt8) :=
      ⟨[⟨0, [0xb4]⟩], [⟨1, [0xb3]⟩], [⟨0, [[0xfe]]⟩]⟩
    let consRcptLeaf : MMRConsistencyReceipt (List UInt8) :=
      ⟨[⟨1, [0xb3]⟩], [⟨1, [0xb3]⟩], [⟨0, []⟩]⟩
    let uForged := mmrNodeInput id 1 [0x67] [0xfe]
    let uHonest := mmrNodeInput id 1 [0xb4] [0xfe]
    leafHash sha256Trunc1 [0x01] ≠ leafHash sha256Trunc1 [0x0a] ∧
    extractMMRPerfectLeafCollision sha256Trunc1 id 1 logA logB = some (uHonest, uForged) ∧
    extractMMRPerfectLeafCollision sha256Trunc1 id 1 logA logA = none ∧
    verifyMMRInclusion sha256Trunc1 id 0 2 [0x0a] incRcpt (mmrRoot sha256Trunc1 id logA) = true ∧
    extractMMRInclusionCollision sha256Trunc1 id logA 0 [0x0a] incRcpt =
      some (uForged, uHonest) ∧
    verifyMMRConsistency sha256Trunc1 id 1 2 (mmrRoot sha256Trunc1 id log1)
      (mmrRoot sha256Trunc1 id logB) consRcptAsc = true ∧
    extractMMRConsistencyCollision sha256Trunc1 id log1 logB consRcptAsc =
      some (uHonest, uForged) ∧
    verifyMMRConsistency sha256Trunc1 id 2 2 (mmrRoot sha256Trunc1 id logA)
      (mmrRoot sha256Trunc1 id logB) consRcptLeaf = true ∧
    extractMMRConsistencyCollision sha256Trunc1 id logA logB consRcptLeaf =
      some (uHonest, uForged) ∧
    uForged ≠ uHonest ∧
    sha256Trunc1 uForged = sha256Trunc1 uHonest := by
  have h01 : leafHash sha256Trunc1 [0x01] = [0xb4] := by decide +kernel
  have h0a : leafHash sha256Trunc1 [0x0a] = [0x67] := by decide +kernel
  have h0c : leafHash sha256Trunc1 [0x0c] = [0xfe] := by decide +kernel
  have hNA : mmrNodeHash sha256Trunc1 id 1 [0xb4] [0xfe] = [0xb3] := by decide +kernel
  have hNB : mmrNodeHash sha256Trunc1 id 1 [0x67] [0xfe] = [0xb3] := by decide +kernel
  have hPeaks1 : mmrPeaks sha256Trunc1 id [[0x01]] = [⟨0, [0xb4]⟩] := by
    change [MMRPeak.mk 0 (leafHash sha256Trunc1 [0x01])] = _
    rw [h01]
  have hPeaksA : mmrPeaks sha256Trunc1 id [[0x01], [0x0c]] = [⟨1, [0xb3]⟩] := by
    change [MMRPeak.mk 1 (mmrNodeHash sha256Trunc1 id 1
      (leafHash sha256Trunc1 [0x01]) (leafHash sha256Trunc1 [0x0c]))] = _
    rw [h01, h0c, hNA]
  have hPeaksB : mmrPeaks sha256Trunc1 id [[0x0a], [0x0c]] = [⟨1, [0xb3]⟩] := by
    change [MMRPeak.mk 1 (mmrNodeHash sha256Trunc1 id 1
      (leafHash sha256Trunc1 [0x0a]) (leafHash sha256Trunc1 [0x0c]))] = _
    rw [h0a, h0c, hNB]
  refine ⟨by rw [h01, h0a]; decide, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, ?_, by decide +kernel, ?_, by decide, by decide +kernel⟩
  · unfold extractMMRInclusionCollision
    rw [hPeaksA]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.length_singleton, Nat.zero_lt_one,
      List.getD, List.getElem?_cons_zero, Option.getD_some]
    decide +kernel
  · unfold extractMMRConsistencyCollision
    rw [hPeaks1, hPeaksB]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ne_eq, not_true_eq_false,
      ↓reduceIte, List.range_one, List.findSome?_cons, List.findSome?_nil,
      mmrConsistencyPeakCheck, List.getD, List.getElem?_cons_zero, Option.getD_some]
    decide +kernel
  · unfold extractMMRConsistencyCollision
    rw [hPeaksA, hPeaksB]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, ne_eq, not_true_eq_false,
      ↓reduceIte, List.range_one, List.findSome?_cons, List.findSome?_nil,
      mmrConsistencyPeakCheck, List.getD, List.getElem?_cons_zero, Option.getD_some]
    decide +kernel

end CslibFrontierTests.Crypto.Vectors.RFC9942ScittMmr
