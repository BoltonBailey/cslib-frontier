/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Protocols.TLog.MerkleLog

/-!
# Official RFC 6962 / RFC 9162 / C2SP `tlog-proof` & `tlog-tiles` SHA-256 Merkle Log Test Vectors

Kernel-verified (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`) conformance test
suite instantiating the canonical `Cslib.Crypto.Protocols.TLog` algorithms directly with canonical
`Cslib.Crypto.SHA2.sha256Bytes`:

* **RFC 6962 Section 2.1 empty, leaf, and interior hashing:** exact SHA-256 empty-tree root
  `e3b0c442...7852b855`, empty-leaf vs. 2-leaf hashes, `transparency-dev/merkle` RFC 6962 leaf and
  interior KATs, and explicit second-preimage domain-separation witnesses separating `0x00 || ...`
  from `0x01 || l || r`.
* **RFC 6962 / Certificate Transparency 7-leaf and 8-leaf reference trees:** exact `mth` roots
  across all sizes `0, 1, 2, 3, 4, 5, 6, 7, 8` matching the reference Certificate Transparency
  SHA-256 test vectors.
* **RFC 6962 Section 2.1.1 / RFC 9162 Section 2.1.3.2 / C2SP `tlog-proof` inclusion proofs:** exact
  `inclusionProof` outputs and `verifyInclusion = true` at interior and boundary indices in the
  5-leaf, 7-leaf, and 8-leaf trees (with positive `verifyInclusion` equalities derived from the
  kernel-checked root and proof digests via `verifyInclusion_inclusionProof`), plus forged-leaf,
  tampered-sibling-hash, wrong-index, truncated, extended, and wrong-width proof rejections
  (`verifyInclusion = false`).
* **RFC 6962 Section 2.1.2 / RFC 9162 Section 2.1.4.2 append-only consistency proofs:** exact
  `consistencyProof` outputs and `verifyConsistency = true` across non-power-of-two transitions
  (`3 → 7`, `4 → 7`, `6 → 7`, `3 → 8`, `6 → 8`, `2 → 5`) (with positive `verifyConsistency`
  equalities derived from the kernel-checked root and proof digests via
  `verifyConsistency_consistencyProof`), plus tampered-root, tampered-proof, and wrong-width
  proof and `firstRoot` rejections (`verifyConsistency = false`).
* **C2SP `tlog-tiles` height-2 subtree tiling:** exact `tileHashes` (full and partial rightmost
  tiles) and `tiledMth` equalities on the 7-leaf and 8-leaf reference trees (derived from the
  kernel-checked `mth` roots via `tiledMth_eq_mth`).
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC6962MerkleLog

open Cslib.Crypto Cslib.Crypto.Protocols.TLog

/-! ### Canonical `SHA2.sha256Bytes` adapter for `TLog` -/

private def tlogSHA256 (xs : List UInt8) : List UInt8 :=
  (SHA2.sha256Bytes (xs.map fun b => ⟨b.toNat, b.toBitVec.isLt⟩)).map fun b => UInt8.ofNat b.val

private theorem length_tlogSHA256 (xs : List UInt8) : (tlogSHA256 xs).length = 32 := by
  simp only [tlogSHA256, List.length_map, SHA2.length_sha256Bytes]

private def flipFirstUInt8 : List UInt8 → List UInt8
  | [] => []
  | b :: bs => (b ^^^ 0x01) :: bs

/-! ### Certificate Transparency / RFC 6962 8-leaf reference inputs and digests -/

private def ctLeaf0 : List UInt8 := []
private def ctLeaf1 : List UInt8 := [0x00]
private def ctLeaf2 : List UInt8 := [0x10]
private def ctLeaf3 : List UInt8 := [0x20, 0x21]
private def ctLeaf4 : List UInt8 := [0x30, 0x31]
private def ctLeaf5 : List UInt8 := [0x40, 0x41, 0x42, 0x43]
private def ctLeaf6 : List UInt8 := [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57]
private def ctLeaf7 : List UInt8 :=
  [0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67,
   0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f]

private def ctLeaves8 : List (List UInt8) :=
  [ctLeaf0, ctLeaf1, ctLeaf2, ctLeaf3, ctLeaf4, ctLeaf5, ctLeaf6, ctLeaf7]

private def ctLeaves7 : List (List UInt8) := ctLeaves8.take 7

private def ctRoot0 : List UInt8 :=
  [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
   0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
   0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
   0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55]

private def ctRoot1 : List UInt8 :=
  [0x6e, 0x34, 0x0b, 0x9c, 0xff, 0xb3, 0x7a, 0x98,
   0x9c, 0xa5, 0x44, 0xe6, 0xbb, 0x78, 0x0a, 0x2c,
   0x78, 0x90, 0x1d, 0x3f, 0xb3, 0x37, 0x38, 0x76,
   0x85, 0x11, 0xa3, 0x06, 0x17, 0xaf, 0xa0, 0x1d]

private def ctRoot2 : List UInt8 :=
  [0xfa, 0xc5, 0x42, 0x03, 0xe7, 0xcc, 0x69, 0x6c,
   0xf0, 0xdf, 0xcb, 0x42, 0xc9, 0x2a, 0x1d, 0x9d,
   0xba, 0xf7, 0x0a, 0xd9, 0xe6, 0x21, 0xf4, 0xbd,
   0x8d, 0x98, 0x66, 0x2f, 0x00, 0xe3, 0xc1, 0x25]

private def ctRoot3 : List UInt8 :=
  [0xae, 0xb6, 0xbc, 0xfe, 0x27, 0x4b, 0x70, 0xa1,
   0x4f, 0xb0, 0x67, 0xa5, 0xe5, 0x57, 0x82, 0x64,
   0xdb, 0x0f, 0xa9, 0xb5, 0x1a, 0xf5, 0xe0, 0xba,
   0x15, 0x91, 0x58, 0xf3, 0x29, 0xe0, 0x6e, 0x77]

private def ctRoot4 : List UInt8 :=
  [0xd3, 0x7e, 0xe4, 0x18, 0x97, 0x6d, 0xd9, 0x57,
   0x53, 0xc1, 0xc7, 0x38, 0x62, 0xb9, 0x39, 0x8f,
   0xa2, 0xa2, 0xcf, 0x9b, 0x4f, 0xf0, 0xfd, 0xfe,
   0x8b, 0x30, 0xcd, 0x95, 0x20, 0x96, 0x14, 0xb7]

private def ctRoot5 : List UInt8 :=
  [0x4e, 0x3b, 0xbb, 0x1f, 0x7b, 0x47, 0x8d, 0xcf,
   0xe7, 0x1f, 0xb6, 0x31, 0x63, 0x15, 0x19, 0xa3,
   0xbc, 0xa1, 0x2c, 0x9a, 0xef, 0xca, 0x16, 0x12,
   0xbf, 0xce, 0x4c, 0x13, 0xa8, 0x62, 0x64, 0xd4]

private def ctRoot6 : List UInt8 :=
  [0x76, 0xe6, 0x7d, 0xad, 0xbc, 0xdf, 0x1e, 0x10,
   0xe1, 0xb7, 0x4d, 0xdc, 0x60, 0x8a, 0xbd, 0x2f,
   0x98, 0xdf, 0xb1, 0x6f, 0xbc, 0xe7, 0x52, 0x77,
   0xb5, 0x23, 0x2a, 0x12, 0x7f, 0x20, 0x87, 0xef]

private def ctRoot7 : List UInt8 :=
  [0xdd, 0xb8, 0x9b, 0xe4, 0x03, 0x80, 0x9e, 0x32,
   0x57, 0x50, 0xd3, 0xd2, 0x63, 0xcd, 0x78, 0x92,
   0x9c, 0x29, 0x42, 0xb7, 0x94, 0x2a, 0x34, 0xb7,
   0x7e, 0x12, 0x2c, 0x95, 0x94, 0xa7, 0x4c, 0x8c]

private def ctRoot8 : List UInt8 :=
  [0x5d, 0xc9, 0xda, 0x79, 0xa7, 0x06, 0x59, 0xa9,
   0xad, 0x55, 0x9c, 0xb7, 0x01, 0xde, 0xd9, 0xa2,
   0xab, 0x9d, 0x82, 0x3a, 0xad, 0x2f, 0x49, 0x60,
   0xcf, 0xe3, 0x70, 0xef, 0xf4, 0x60, 0x43, 0x28]

private def leafHashL123456 : List UInt8 :=
  [0x39, 0x5a, 0xa0, 0x64, 0xaa, 0x4c, 0x29, 0xf7,
   0x01, 0x0a, 0xcf, 0xe3, 0xf2, 0x5d, 0xb9, 0x48,
   0x5b, 0xbd, 0x4b, 0x91, 0x89, 0x7b, 0x6a, 0xd7,
   0xad, 0x54, 0x76, 0x39, 0x25, 0x2b, 0x4d, 0x56]

private def nodeHashN123N456 : List UInt8 :=
  [0xaa, 0x21, 0x7f, 0xe8, 0x88, 0xe4, 0x70, 0x07,
   0xfa, 0x15, 0xed, 0xab, 0x33, 0xc2, 0xb4, 0x92,
   0xa7, 0x22, 0xcb, 0x10, 0x6c, 0x64, 0x66, 0x7f,
   0xc2, 0xb0, 0x44, 0x44, 0x4d, 0xe6, 0x6b, 0xbb]

private def hLeaf1 : List UInt8 :=
  [0x96, 0xa2, 0x96, 0xd2, 0x24, 0xf2, 0x85, 0xc6,
   0x7b, 0xee, 0x93, 0xc3, 0x0f, 0x8a, 0x30, 0x91,
   0x57, 0xf0, 0xda, 0xa3, 0x5d, 0xc5, 0xb8, 0x7e,
   0x41, 0x0b, 0x78, 0x63, 0x0a, 0x09, 0xcf, 0xc7]

private def hLeaf2 : List UInt8 :=
  [0x02, 0x98, 0xd1, 0x22, 0x90, 0x6d, 0xcf, 0xc1,
   0x08, 0x92, 0xcb, 0x53, 0xa7, 0x39, 0x92, 0xfc,
   0x5b, 0x9f, 0x49, 0x3e, 0xa4, 0xc9, 0xba, 0xdb,
   0x27, 0xb7, 0x91, 0xb4, 0x12, 0x7a, 0x7f, 0xe7]

private def hLeaf3 : List UInt8 :=
  [0x07, 0x50, 0x6a, 0x85, 0xfd, 0x9d, 0xd2, 0xf1,
   0x20, 0xeb, 0x69, 0x4f, 0x86, 0x01, 0x1e, 0x5b,
   0xb4, 0x66, 0x2e, 0x5c, 0x41, 0x5a, 0x62, 0x91,
   0x70, 0x33, 0xd4, 0xa9, 0x62, 0x44, 0x87, 0xe7]

private def hLeaf4 : List UInt8 :=
  [0xbc, 0x1a, 0x06, 0x43, 0xb1, 0x2e, 0x4d, 0x2d,
   0x7c, 0x77, 0x91, 0x8f, 0x44, 0xe0, 0xf4, 0xf7,
   0x9a, 0x83, 0x8b, 0x6c, 0xf9, 0xec, 0x5b, 0x5c,
   0x28, 0x3e, 0x1f, 0x4d, 0x88, 0x59, 0x9e, 0x6b]

private def hLeaf5 : List UInt8 :=
  [0x42, 0x71, 0xa2, 0x6b, 0xe0, 0xd8, 0xa8, 0x4f,
   0x0b, 0xd5, 0x4c, 0x8c, 0x30, 0x2e, 0x7c, 0xb3,
   0xa3, 0xb5, 0xd1, 0xfa, 0x67, 0x80, 0xa4, 0x0b,
   0xcc, 0xe2, 0x87, 0x34, 0x77, 0xda, 0xb6, 0x58]

private def hLeaf6 : List UInt8 :=
  [0xb0, 0x86, 0x93, 0xec, 0x2e, 0x72, 0x15, 0x97,
   0x13, 0x06, 0x41, 0xe8, 0x21, 0x1e, 0x7e, 0xed,
   0xcc, 0xb4, 0xc2, 0x64, 0x13, 0x96, 0x3e, 0xee,
   0x6c, 0x1e, 0x2e, 0xd1, 0x6f, 0xfb, 0x1a, 0x5f]

private def hLeaf7 : List UInt8 :=
  [0x46, 0xf6, 0xff, 0xad, 0xd3, 0xd0, 0x6a, 0x09,
   0xff, 0x3c, 0x58, 0x60, 0xd2, 0x75, 0x5c, 0x8b,
   0x98, 0x19, 0xdb, 0x7d, 0xf4, 0x42, 0x51, 0x78,
   0x8c, 0x7d, 0x8e, 0x31, 0x80, 0xde, 0x8e, 0xb1]

private def hNode23 : List UInt8 :=
  [0x5f, 0x08, 0x3f, 0x0a, 0x1a, 0x33, 0xca, 0x07,
   0x6a, 0x95, 0x27, 0x98, 0x32, 0x58, 0x0d, 0xb3,
   0xe0, 0xef, 0x45, 0x84, 0xbd, 0xff, 0x1f, 0x54,
   0xc8, 0xa3, 0x60, 0xf5, 0x0d, 0xe3, 0x03, 0x1e]

private def hNode45 : List UInt8 :=
  [0x0e, 0xbc, 0x5d, 0x34, 0x37, 0xfb, 0xe2, 0xdb,
   0x15, 0x8b, 0x9f, 0x12, 0x6a, 0x1d, 0x11, 0x8e,
   0x30, 0x81, 0x81, 0x03, 0x1d, 0x0a, 0x94, 0x9f,
   0x8d, 0xed, 0xed, 0xeb, 0xc5, 0x58, 0xef, 0x6a]

private def hNode67 : List UInt8 :=
  [0xca, 0x85, 0x4e, 0xa1, 0x28, 0xed, 0x05, 0x0b,
   0x41, 0xb3, 0x5f, 0xfc, 0x1b, 0x87, 0xb8, 0xeb,
   0x2b, 0xde, 0x46, 0x1e, 0x9e, 0x3b, 0x55, 0x96,
   0xec, 0xe6, 0xb9, 0xd5, 0x97, 0x5a, 0x0a, 0xe0]

private def hSub456 : List UInt8 :=
  [0x83, 0x7d, 0xbb, 0x15, 0x2e, 0x9b, 0x07, 0x90,
   0x10, 0x71, 0x7e, 0x84, 0xe8, 0x65, 0xda, 0x4e,
   0xbc, 0x0f, 0xa1, 0x98, 0xa8, 0x06, 0xd5, 0x9d,
   0x31, 0xbf, 0x15, 0xac, 0xce, 0xf2, 0x2d, 0x0e]

private def hSub4567 : List UInt8 :=
  [0x6b, 0x47, 0xaa, 0xf2, 0x9e, 0xe3, 0xc2, 0xaf,
   0x9a, 0xf8, 0x89, 0xbc, 0x1f, 0xb9, 0x25, 0x4d,
   0xab, 0xd3, 0x11, 0x77, 0xf1, 0x62, 0x32, 0xdd,
   0x6a, 0xab, 0x03, 0x5c, 0xa3, 0x9b, 0xf6, 0xe4]

/-! ### Kernel-checked SHA-256 leaf and interior node digests (each computed once) -/

private theorem leafHash_ctLeaf0 : leafHash tlogSHA256 ctLeaf0 = ctRoot1 := by decide +kernel
private theorem leafHash_ctLeaf1 : leafHash tlogSHA256 ctLeaf1 = hLeaf1 := by decide +kernel
private theorem leafHash_ctLeaf2 : leafHash tlogSHA256 ctLeaf2 = hLeaf2 := by decide +kernel
private theorem leafHash_ctLeaf3 : leafHash tlogSHA256 ctLeaf3 = hLeaf3 := by decide +kernel
private theorem leafHash_ctLeaf4 : leafHash tlogSHA256 ctLeaf4 = hLeaf4 := by decide +kernel
private theorem leafHash_ctLeaf5 : leafHash tlogSHA256 ctLeaf5 = hLeaf5 := by decide +kernel
private theorem leafHash_ctLeaf6 : leafHash tlogSHA256 ctLeaf6 = hLeaf6 := by decide +kernel
private theorem leafHash_ctLeaf7 : leafHash tlogSHA256 ctLeaf7 = hLeaf7 := by decide +kernel

private theorem nodeHash_01 :
    nodeHash tlogSHA256 id ctRoot1 hLeaf1 = ctRoot2 := by decide +kernel
private theorem nodeHash_23 :
    nodeHash tlogSHA256 id hLeaf2 hLeaf3 = hNode23 := by decide +kernel
private theorem nodeHash_01_2 :
    nodeHash tlogSHA256 id ctRoot2 hLeaf2 = ctRoot3 := by decide +kernel
private theorem nodeHash_01_23 :
    nodeHash tlogSHA256 id ctRoot2 hNode23 = ctRoot4 := by decide +kernel
private theorem nodeHash_45 :
    nodeHash tlogSHA256 id hLeaf4 hLeaf5 = hNode45 := by decide +kernel
private theorem nodeHash_67 :
    nodeHash tlogSHA256 id hLeaf6 hLeaf7 = hNode67 := by decide +kernel
private theorem nodeHash_45_6 :
    nodeHash tlogSHA256 id hNode45 hLeaf6 = hSub456 := by decide +kernel
private theorem nodeHash_45_67 :
    nodeHash tlogSHA256 id hNode45 hNode67 = hSub4567 := by decide +kernel
private theorem nodeHash_03_4 :
    nodeHash tlogSHA256 id ctRoot4 hLeaf4 = ctRoot5 := by decide +kernel
private theorem nodeHash_03_45 :
    nodeHash tlogSHA256 id ctRoot4 hNode45 = ctRoot6 := by decide +kernel
private theorem nodeHash_03_456 :
    nodeHash tlogSHA256 id ctRoot4 hSub456 = ctRoot7 := by decide +kernel
private theorem nodeHash_03_4567 :
    nodeHash tlogSHA256 id ctRoot4 hSub4567 = ctRoot8 := by decide +kernel

private theorem mth_ct23 : mth tlogSHA256 id [ctLeaf2, ctLeaf3] = hNode23 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) leafHash_ctLeaf2 leafHash_ctLeaf3).trans nodeHash_23

private theorem mth_ct45 : mth tlogSHA256 id [ctLeaf4, ctLeaf5] = hNode45 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) leafHash_ctLeaf4 leafHash_ctLeaf5).trans nodeHash_45

private theorem mth_ct67 : mth tlogSHA256 id [ctLeaf6, ctLeaf7] = hNode67 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) leafHash_ctLeaf6 leafHash_ctLeaf7).trans nodeHash_67

private theorem mth_ct456 : mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6] = hSub456 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) mth_ct45 leafHash_ctLeaf6).trans nodeHash_45_6

private theorem mth_ct4567 :
    mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6, ctLeaf7] = hSub4567 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) mth_ct45 mth_ct67).trans nodeHash_45_67

/-! ### 1. RFC 6962 Section 2.1 empty tree, leaf/node KATs, and second-preimage separation -/

/-- RFC 6962 Section 2.1: the empty tree root is `SHA-256("") = e3b0c442...7852b855`. -/
theorem rfc6962_mth_empty : mth tlogSHA256 id [] = ctRoot0 := by
  decide +kernel

/-- RFC 6962 Section 2.1: single-leaf tree `[""]` hashes `0x00 || ""`, distinct from
`SHA-256("")`. -/
theorem rfc6962_mth_single_empty_leaf :
    mth tlogSHA256 id [ctLeaf0] = ctRoot1 ∧ ctRoot1 ≠ ctRoot0 :=
  ⟨leafHash_ctLeaf0, by decide⟩

/-- RFC 6962 / `transparency-dev/merkle` leaf (`"L123456"`) and interior (`"N123"`, `"N456"`)
hasher KATs. -/
theorem rfc6962_leaf_and_node_kats :
    leafHash tlogSHA256 [0x4c, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36] = leafHashL123456 ∧
    nodeHash tlogSHA256 id [0x4e, 0x31, 0x32, 0x33] [0x4e, 0x34, 0x35, 0x36] =
      nodeHashN123N456 := by
  decide +kernel

/-- RFC 6962 Section 2.1: 2-leaf tree `[d0, d1]` equals
`SHA-256(0x01 || leafHash d0 || leafHash d1)`. -/
theorem rfc6962_mth_two_leaves :
    mth tlogSHA256 id [ctLeaf0, ctLeaf1] = ctRoot2 ∧
    nodeHash tlogSHA256 id (leafHash tlogSHA256 ctLeaf0) (leafHash tlogSHA256 ctLeaf1) =
      ctRoot2 := by
  have hnode :
      nodeHash tlogSHA256 id (leafHash tlogSHA256 ctLeaf0) (leafHash tlogSHA256 ctLeaf1) =
        ctRoot2 := by
    rw [leafHash_ctLeaf0, leafHash_ctLeaf1, nodeHash_01]
  refine ⟨?_, hnode⟩
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact hnode

/-- RFC 6962 Section 2.1 second-preimage domain-separation witnesses: hashing a forged leaf whose
payload starts with `0x01 || d0 ++ d1`, `0x01 || leaf0 ++ leaf1`, or `leaf0 ++ leaf1` never equals
`nodeHash (leafHash d0) (leafHash d1)`. -/
theorem rfc6962_domain_separation_second_preimage :
    leafHash tlogSHA256 (0x01 :: (ctLeaf0 ++ ctLeaf1)) ≠
      nodeHash tlogSHA256 id (leafHash tlogSHA256 ctLeaf0) (leafHash tlogSHA256 ctLeaf1) ∧
    leafHash tlogSHA256 (0x01 :: (leafHash tlogSHA256 ctLeaf0 ++ leafHash tlogSHA256 ctLeaf1)) ≠
      nodeHash tlogSHA256 id (leafHash tlogSHA256 ctLeaf0) (leafHash tlogSHA256 ctLeaf1) ∧
    leafHash tlogSHA256 (leafHash tlogSHA256 ctLeaf0 ++ leafHash tlogSHA256 ctLeaf1) ≠
      nodeHash tlogSHA256 id (leafHash tlogSHA256 ctLeaf0) (leafHash tlogSHA256 ctLeaf1) := by
  rw [leafHash_ctLeaf0, leafHash_ctLeaf1, nodeHash_01]
  decide +kernel

/-! ### 2. Full 7-leaf and 8-leaf RFC 6962 / CT reference tree roots (sizes 0 through 8) -/

private theorem mth_ct3 : mth tlogSHA256 id (ctLeaves8.take 3) = ctRoot3 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) rfc6962_mth_two_leaves.1 leafHash_ctLeaf2).trans
    nodeHash_01_2

private theorem mth_ct4 : mth tlogSHA256 id (ctLeaves8.take 4) = ctRoot4 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) rfc6962_mth_two_leaves.1 mth_ct23).trans nodeHash_01_23

private theorem mth_ct5 : mth tlogSHA256 id (ctLeaves8.take 5) = ctRoot5 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) mth_ct4 leafHash_ctLeaf4).trans nodeHash_03_4

private theorem mth_ct6 : mth tlogSHA256 id (ctLeaves8.take 6) = ctRoot6 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) mth_ct4 mth_ct45).trans nodeHash_03_45

/-- RFC 6962 / Certificate Transparency reference tree roots for sizes 3, 4, 5, and 6. -/
theorem rfc6962_ct_roots_3_to_6 :
    mth tlogSHA256 id (ctLeaves8.take 3) = ctRoot3 ∧
    mth tlogSHA256 id (ctLeaves8.take 4) = ctRoot4 ∧
    mth tlogSHA256 id (ctLeaves8.take 5) = ctRoot5 ∧
    mth tlogSHA256 id (ctLeaves8.take 6) = ctRoot6 :=
  ⟨mth_ct3, mth_ct4, mth_ct5, mth_ct6⟩

/-- RFC 6962 / Certificate Transparency 7-leaf reference tree root (`n = 7`, split `k = 4`). -/
theorem rfc6962_ct_root_7 : mth tlogSHA256 id ctLeaves7 = ctRoot7 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) mth_ct4 mth_ct456).trans nodeHash_03_456

/-- RFC 6962 / Certificate Transparency 8-leaf reference tree root (`n = 8`, balanced `k = 4`). -/
theorem rfc6962_ct_root_8 : mth tlogSHA256 id ctLeaves8 = ctRoot8 := by
  rw [mth_of_two_le tlogSHA256 id (by decide)]
  exact (congrArg₂ (nodeHash tlogSHA256 id) mth_ct4 mth_ct4567).trans nodeHash_03_4567

/-! ### 3. Inclusion proofs (`inclusionProof` + `verifyInclusion`) and tamper rejections -/

private theorem inclusionProof_7_0 :
    inclusionProof tlogSHA256 id ctLeaves7 0 = [hLeaf1, hNode23, hSub456] := by
  change (inclusionProof tlogSHA256 id [ctLeaf0] 0 ++ [mth tlogSHA256 id [ctLeaf1]]) ++
    [mth tlogSHA256 id [ctLeaf2, ctLeaf3]] ++ [mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6]] = _
  rw [mth_singleton, leafHash_ctLeaf1, mth_ct23, mth_ct456]
  rfl

private theorem inclusionProof_7_3 :
    inclusionProof tlogSHA256 id ctLeaves7 3 = [hLeaf2, ctRoot2, hSub456] := by
  change (inclusionProof tlogSHA256 id [ctLeaf3] 0 ++ [mth tlogSHA256 id [ctLeaf2]]) ++
    [mth tlogSHA256 id [ctLeaf0, ctLeaf1]] ++ [mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6]] = _
  rw [mth_singleton, leafHash_ctLeaf2, rfc6962_mth_two_leaves.1, mth_ct456]
  rfl

private theorem inclusionProof_7_5 :
    inclusionProof tlogSHA256 id ctLeaves7 5 = [hLeaf4, hLeaf6, ctRoot4] := by
  change (inclusionProof tlogSHA256 id [ctLeaf5] 0 ++ [mth tlogSHA256 id [ctLeaf4]]) ++
    [mth tlogSHA256 id [ctLeaf6]] ++ [mth tlogSHA256 id (ctLeaves8.take 4)] = _
  rw [mth_singleton, leafHash_ctLeaf4, mth_singleton, leafHash_ctLeaf6, mth_ct4]
  rfl

private theorem inclusionProof_7_6 :
    inclusionProof tlogSHA256 id ctLeaves7 6 = [hNode45, ctRoot4] := by
  change (inclusionProof tlogSHA256 id [ctLeaf6] 0 ++ [mth tlogSHA256 id [ctLeaf4, ctLeaf5]]) ++
    [mth tlogSHA256 id (ctLeaves8.take 4)] = _
  rw [mth_ct45, mth_ct4]
  rfl

private theorem inclusionProof_8_0 :
    inclusionProof tlogSHA256 id ctLeaves8 0 = [hLeaf1, hNode23, hSub4567] := by
  change (inclusionProof tlogSHA256 id [ctLeaf0] 0 ++ [mth tlogSHA256 id [ctLeaf1]]) ++
    [mth tlogSHA256 id [ctLeaf2, ctLeaf3]] ++
    [mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6, ctLeaf7]] = _
  rw [mth_singleton, leafHash_ctLeaf1, mth_ct23, mth_ct4567]
  rfl

private theorem inclusionProof_8_5 :
    inclusionProof tlogSHA256 id ctLeaves8 5 = [hLeaf4, hNode67, ctRoot4] := by
  change (inclusionProof tlogSHA256 id [ctLeaf5] 0 ++ [mth tlogSHA256 id [ctLeaf4]]) ++
    [mth tlogSHA256 id [ctLeaf6, ctLeaf7]] ++ [mth tlogSHA256 id (ctLeaves8.take 4)] = _
  rw [mth_singleton, leafHash_ctLeaf4, mth_ct67, mth_ct4]
  rfl

private theorem inclusionProof_8_7 :
    inclusionProof tlogSHA256 id ctLeaves8 7 = [hLeaf6, hNode45, ctRoot4] := by
  change (inclusionProof tlogSHA256 id [ctLeaf7] 0 ++ [mth tlogSHA256 id [ctLeaf6]]) ++
    [mth tlogSHA256 id [ctLeaf4, ctLeaf5]] ++ [mth tlogSHA256 id (ctLeaves8.take 4)] = _
  rw [mth_singleton, leafHash_ctLeaf6, mth_ct45, mth_ct4]
  rfl

private theorem inclusionProof_5_1 :
    inclusionProof tlogSHA256 id (ctLeaves8.take 5) 1 = [ctRoot1, hNode23, hLeaf4] := by
  change (inclusionProof tlogSHA256 id [ctLeaf1] 0 ++ [mth tlogSHA256 id [ctLeaf0]]) ++
    [mth tlogSHA256 id [ctLeaf2, ctLeaf3]] ++ [mth tlogSHA256 id [ctLeaf4]] = _
  rw [mth_singleton, leafHash_ctLeaf0, mth_ct23, mth_singleton, leafHash_ctLeaf4]
  rfl

/-- RFC 6962 Section 2.1.1 / RFC 9162 Section 2.1.3.2: exact inclusion proofs and verification for
left-boundary (`0`), interior (`3`, `5`), and right-boundary (`6`) leaves in the 7-leaf tree. -/
theorem rfc6962_inclusion_7leaf_boundary_and_interior :
    let p0 := [hLeaf1, hNode23, hSub456]
    let p3 := [hLeaf2, ctRoot2, hSub456]
    let p5 := [hLeaf4, hLeaf6, ctRoot4]
    let p6 := [hNode45, ctRoot4]
    inclusionProof tlogSHA256 id ctLeaves7 0 = p0 ∧
    inclusionProof tlogSHA256 id ctLeaves7 3 = p3 ∧
    inclusionProof tlogSHA256 id ctLeaves7 5 = p5 ∧
    inclusionProof tlogSHA256 id ctLeaves7 6 = p6 ∧
    verifyInclusion tlogSHA256 id 0 7 ctLeaf0 p0 ctRoot7 = true ∧
    verifyInclusion tlogSHA256 id 3 7 ctLeaf3 p3 ctRoot7 = true ∧
    verifyInclusion tlogSHA256 id 5 7 ctLeaf5 p5 ctRoot7 = true ∧
    verifyInclusion tlogSHA256 id 6 7 ctLeaf6 p6 ctRoot7 = true := by
  refine ⟨inclusionProof_7_0, inclusionProof_7_3, inclusionProof_7_5, inclusionProof_7_6,
    ?_, ?_, ?_, ?_⟩
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (index := 0) (by decide)
    rw [inclusionProof_7_0, rfc6962_ct_root_7] at h
    exact h
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (index := 3) (by decide)
    rw [inclusionProof_7_3, rfc6962_ct_root_7] at h
    exact h
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (index := 5) (by decide)
    rw [inclusionProof_7_5, rfc6962_ct_root_7] at h
    exact h
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (index := 6) (by decide)
    rw [inclusionProof_7_6, rfc6962_ct_root_7] at h
    exact h

/-- RFC 6962 / Certificate Transparency `kSHA256Paths`: exact inclusion proofs and verification for
indices `0`, `5`, and `7` in the 8-leaf tree and index `1` in the 5-leaf tree. -/
theorem rfc6962_inclusion_8leaf_and_5leaf_ct_vectors :
    let p8_0 := [hLeaf1, hNode23, hSub4567]
    let p8_5 := [hLeaf4, hNode67, ctRoot4]
    let p8_7 := [hLeaf6, hNode45, ctRoot4]
    let p5_1 := [ctRoot1, hNode23, hLeaf4]
    inclusionProof tlogSHA256 id ctLeaves8 0 = p8_0 ∧
    inclusionProof tlogSHA256 id ctLeaves8 5 = p8_5 ∧
    inclusionProof tlogSHA256 id ctLeaves8 7 = p8_7 ∧
    inclusionProof tlogSHA256 id (ctLeaves8.take 5) 1 = p5_1 ∧
    verifyInclusion tlogSHA256 id 0 8 ctLeaf0 p8_0 ctRoot8 = true ∧
    verifyInclusion tlogSHA256 id 5 8 ctLeaf5 p8_5 ctRoot8 = true ∧
    verifyInclusion tlogSHA256 id 7 8 ctLeaf7 p8_7 ctRoot8 = true ∧
    verifyInclusion tlogSHA256 id 1 5 ctLeaf1 p5_1 ctRoot5 = true := by
  refine ⟨inclusionProof_8_0, inclusionProof_8_5, inclusionProof_8_7, inclusionProof_5_1,
    ?_, ?_, ?_, ?_⟩
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves8
      (index := 0) (by decide)
    rw [inclusionProof_8_0, rfc6962_ct_root_8] at h
    exact h
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves8
      (index := 5) (by decide)
    rw [inclusionProof_8_5, rfc6962_ct_root_8] at h
    exact h
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves8
      (index := 7) (by decide)
    rw [inclusionProof_8_7, rfc6962_ct_root_8] at h
    exact h
  · have h := verifyInclusion_inclusionProof tlogSHA256 id ⟨32, length_tlogSHA256⟩
      (ctLeaves8.take 5) (index := 1) (by decide)
    rw [inclusionProof_5_1, mth_ct5] at h
    exact h

/-- Negative inclusion checks: forged leaf, 1-bit tampered sibling hash, wrong leaf index,
truncated or extended proof, and malformed 31-byte, 0-byte, and 33-byte sibling digests against
crafted 32-byte SHA-256 roots are all rejected by `verifyInclusion`. -/
theorem rfc6962_inclusion_tamper_rejection :
    let p7_5 := [hLeaf4, hLeaf6, ctRoot4]
    let p7_5_badSib := [flipFirstUInt8 hLeaf4, hLeaf6, ctRoot4]
    let r31 := tlogSHA256 (0x01 :: (ctRoot1 ++ List.replicate 31 0xaa))
    let r0 := tlogSHA256 (0x01 :: ctRoot1)
    let r33 := tlogSHA256 (0x01 :: (ctRoot1 ++ [0xff] ++ hLeaf1))
    verifyInclusion tlogSHA256 id 5 7 (flipFirstUInt8 ctLeaf5) p7_5 ctRoot7 = false ∧
    verifyInclusion tlogSHA256 id 5 7 ctLeaf5 p7_5_badSib ctRoot7 = false ∧
    verifyInclusion tlogSHA256 id 4 7 ctLeaf5 p7_5 ctRoot7 = false ∧
    verifyInclusion tlogSHA256 id 5 7 ctLeaf5 p7_5.tail ctRoot7 = false ∧
    verifyInclusion tlogSHA256 id 5 7 ctLeaf5 (p7_5 ++ [ctRoot0]) ctRoot7 = false ∧
    foldInclusion tlogSHA256 id 0 1 (leafHash tlogSHA256 ctLeaf0)
      [List.replicate 31 0xaa] = some r31 ∧
    verifyInclusion tlogSHA256 id 0 2 ctLeaf0 [List.replicate 31 0xaa] r31 = false ∧
    foldInclusion tlogSHA256 id 0 1 (leafHash tlogSHA256 ctLeaf0) [[]] = some r0 ∧
    verifyInclusion tlogSHA256 id 0 2 ctLeaf0 [[]] r0 = false ∧
    foldInclusion tlogSHA256 id 0 1 (leafHash tlogSHA256 ctLeaf0) [0xff :: hLeaf1] = some r33 ∧
    verifyInclusion tlogSHA256 id 0 2 ctLeaf0 [0xff :: hLeaf1] r33 = false ∧
    foldInclusion tlogSHA256 id 1 1 (leafHash tlogSHA256 ctLeaf1) [ctRoot1 ++ [0xff]] = some r33 ∧
    verifyInclusion tlogSHA256 id 1 2 ctLeaf1 [ctRoot1 ++ [0xff]] r33 = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 4. Append-only consistency proofs (`consistencyProof` + `verifyConsistency`) -/

private theorem consistencyProof_3_7 :
    consistencyProof tlogSHA256 id ctLeaves7 3 = [hLeaf2, hLeaf3, ctRoot2, hSub456] := by
  change (([mth tlogSHA256 id [ctLeaf2]] ++ [mth tlogSHA256 id [ctLeaf3]]) ++
    [mth tlogSHA256 id [ctLeaf0, ctLeaf1]]) ++ [mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6]] = _
  rw [mth_singleton, leafHash_ctLeaf2, mth_singleton, leafHash_ctLeaf3,
      rfc6962_mth_two_leaves.1, mth_ct456]
  rfl

private theorem consistencyProof_4_7 :
    consistencyProof tlogSHA256 id ctLeaves7 4 = [hSub456] := by
  change [] ++ [mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6]] = _
  rw [mth_ct456]
  rfl

private theorem consistencyProof_6_7 :
    consistencyProof tlogSHA256 id ctLeaves7 6 = [hNode45, hLeaf6, ctRoot4] := by
  change (([mth tlogSHA256 id [ctLeaf4, ctLeaf5]] ++ [mth tlogSHA256 id [ctLeaf6]]) ++
    [mth tlogSHA256 id (ctLeaves8.take 4)]) = _
  rw [mth_ct45, mth_singleton, leafHash_ctLeaf6, mth_ct4]
  rfl

private theorem consistencyProof_3_8 :
    consistencyProof tlogSHA256 id ctLeaves8 3 = [hLeaf2, hLeaf3, ctRoot2, hSub4567] := by
  change (([mth tlogSHA256 id [ctLeaf2]] ++ [mth tlogSHA256 id [ctLeaf3]]) ++
    [mth tlogSHA256 id [ctLeaf0, ctLeaf1]]) ++
    [mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6, ctLeaf7]] = _
  rw [mth_singleton, leafHash_ctLeaf2, mth_singleton, leafHash_ctLeaf3,
      rfc6962_mth_two_leaves.1, mth_ct4567]
  rfl

private theorem consistencyProof_6_8 :
    consistencyProof tlogSHA256 id ctLeaves8 6 = [hNode45, hNode67, ctRoot4] := by
  change (([mth tlogSHA256 id [ctLeaf4, ctLeaf5]] ++ [mth tlogSHA256 id [ctLeaf6, ctLeaf7]]) ++
    [mth tlogSHA256 id (ctLeaves8.take 4)]) = _
  rw [mth_ct45, mth_ct67, mth_ct4]
  rfl

private theorem consistencyProof_2_5 :
    consistencyProof tlogSHA256 id (ctLeaves8.take 5) 2 = [hNode23, hLeaf4] := by
  change ([] ++ [mth tlogSHA256 id [ctLeaf2, ctLeaf3]]) ++ [mth tlogSHA256 id [ctLeaf4]] = _
  rw [mth_ct23, mth_singleton, leafHash_ctLeaf4]
  rfl

/-- RFC 6962 Section 2.1.2 / RFC 9162 Section 2.1.4.2: exact consistency proofs and verification
for transitions `3 → 7`, `4 → 7`, and `6 → 7`. -/
theorem rfc6962_consistency_to_7leaf :
    let c3_7 := [hLeaf2, hLeaf3, ctRoot2, hSub456]
    let c4_7 := [hSub456]
    let c6_7 := [hNode45, hLeaf6, ctRoot4]
    consistencyProof tlogSHA256 id ctLeaves7 3 = c3_7 ∧
    consistencyProof tlogSHA256 id ctLeaves7 4 = c4_7 ∧
    consistencyProof tlogSHA256 id ctLeaves7 6 = c6_7 ∧
    verifyConsistency tlogSHA256 id 3 7 ctRoot3 ctRoot7 c3_7 = true ∧
    verifyConsistency tlogSHA256 id 4 7 ctRoot4 ctRoot7 c4_7 = true ∧
    verifyConsistency tlogSHA256 id 6 7 ctRoot6 ctRoot7 c6_7 = true := by
  refine ⟨consistencyProof_3_7, consistencyProof_4_7, consistencyProof_6_7, ?_, ?_, ?_⟩
  · have h := verifyConsistency_consistencyProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (first := 3) (by decide) (by decide)
    rw [consistencyProof_3_7, rfc6962_ct_root_7,
      show ctLeaves7.take 3 = ctLeaves8.take 3 from rfl, mth_ct3] at h
    exact h
  · have h := verifyConsistency_consistencyProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (first := 4) (by decide) (by decide)
    rw [consistencyProof_4_7, rfc6962_ct_root_7,
      show ctLeaves7.take 4 = ctLeaves8.take 4 from rfl, mth_ct4] at h
    exact h
  · have h := verifyConsistency_consistencyProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves7
      (first := 6) (by decide) (by decide)
    rw [consistencyProof_6_7, rfc6962_ct_root_7,
      show ctLeaves7.take 6 = ctLeaves8.take 6 from rfl, mth_ct6] at h
    exact h

/-- RFC 6962 / Certificate Transparency `kSHA256Proofs`: exact consistency proofs and verification
for `3 → 8`, `6 → 8`, and `2 → 5`. -/
theorem rfc6962_consistency_to_8leaf_and_5leaf :
    let c3_8 := [hLeaf2, hLeaf3, ctRoot2, hSub4567]
    let c6_8 := [hNode45, hNode67, ctRoot4]
    let c2_5 := [hNode23, hLeaf4]
    consistencyProof tlogSHA256 id ctLeaves8 3 = c3_8 ∧
    consistencyProof tlogSHA256 id ctLeaves8 6 = c6_8 ∧
    consistencyProof tlogSHA256 id (ctLeaves8.take 5) 2 = c2_5 ∧
    verifyConsistency tlogSHA256 id 3 8 ctRoot3 ctRoot8 c3_8 = true ∧
    verifyConsistency tlogSHA256 id 6 8 ctRoot6 ctRoot8 c6_8 = true ∧
    verifyConsistency tlogSHA256 id 2 5 ctRoot2 ctRoot5 c2_5 = true := by
  refine ⟨consistencyProof_3_8, consistencyProof_6_8, consistencyProof_2_5, ?_, ?_, ?_⟩
  · have h := verifyConsistency_consistencyProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves8
      (first := 3) (by decide) (by decide)
    rw [consistencyProof_3_8, rfc6962_ct_root_8, mth_ct3] at h
    exact h
  · have h := verifyConsistency_consistencyProof tlogSHA256 id ⟨32, length_tlogSHA256⟩ ctLeaves8
      (first := 6) (by decide) (by decide)
    rw [consistencyProof_6_8, rfc6962_ct_root_8, mth_ct6] at h
    exact h
  · have h := verifyConsistency_consistencyProof tlogSHA256 id ⟨32, length_tlogSHA256⟩
      (ctLeaves8.take 5) (first := 2) (by decide) (by decide)
    rw [consistencyProof_2_5, mth_ct5,
      show (ctLeaves8.take 5).take 2 = [ctLeaf0, ctLeaf1] from rfl,
      rfc6962_mth_two_leaves.1] at h
    exact h

private theorem verifyConsistency_eq_false_of_fold_ne {Hash : Type*} [DecidableEq Hash]
    (H : List UInt8 → Hash) (toBytes : Hash → List UInt8)
    {first second : ℕ} {firstRoot secondRoot fr sr c : Hash} {rest : List Hash}
    (h1 : ¬ (first = 0 ∨ second < first)) (h2 : first ≠ second)
    (hpow : isPowerOfTwo first = false)
    (hfold :
      let p := (fun x : ℕ × ℕ =>
        if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[first - 1] (first - 1, second - 1)
      foldConsistency H toBytes p.1 p.2 c c rest = some (fr, sr))
    (hne : (fr, sr) ≠ (firstRoot, secondRoot)) :
    verifyConsistency H toBytes first second firstRoot secondRoot (c :: rest) = false := by
  unfold verifyConsistency
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp only [hpow, Bool.false_eq_true,
    not_false_eq_true])]
  dsimp only at hfold ⊢
  rw [hfold, Bool.and_eq_false_iff]
  right
  exact beq_eq_false_iff_ne.mpr (mt Option.some.inj hne)

/-- Negative consistency checks: 1-bit tampered `firstRoot`, tampered `secondRoot`, tampered proof
hash, wrong-width proof digest, and wrong-width `firstRoot` at power-of-two `first = 1` are all
rejected by `verifyConsistency`. -/
theorem rfc6962_consistency_tamper_rejection :
    let c3_7 := [hLeaf2, hLeaf3, ctRoot2, hSub456]
    let c6_8 := [hNode45, hNode67, ctRoot4]
    let r0 := tlogSHA256 (0x01 :: ctRoot1)
    let r33 := tlogSHA256 (0x01 :: (ctRoot1 ++ [0xff] ++ hLeaf1))
    verifyConsistency tlogSHA256 id 3 7 (flipFirstUInt8 ctRoot3) ctRoot7 c3_7 = false ∧
    verifyConsistency tlogSHA256 id 3 7 ctRoot3 (flipFirstUInt8 ctRoot7) c3_7 = false ∧
    verifyConsistency tlogSHA256 id 3 7 ctRoot3 ctRoot7
      [flipFirstUInt8 hLeaf2, hLeaf3, ctRoot2, hSub456] = false ∧
    verifyConsistency tlogSHA256 id 6 8 (flipFirstUInt8 ctRoot6) ctRoot8 c6_8 = false ∧
    verifyConsistency tlogSHA256 id 6 8 ctRoot6 (flipFirstUInt8 ctRoot8) c6_8 = false ∧
    verifyConsistency tlogSHA256 id 4 7 ctRoot4 ctRoot7 [hSub456.take 31] = false ∧
    evalConsistency tlogSHA256 id 1 2 true [] [ctRoot1] = some ([], r0) ∧
    verifyConsistency tlogSHA256 id 1 2 [] r0 [ctRoot1] = false ∧
    evalConsistency tlogSHA256 id 1 2 true (ctRoot1 ++ [0xff]) [hLeaf1] =
      some (ctRoot1 ++ [0xff], r33) ∧
    verifyConsistency tlogSHA256 id 1 2 (ctRoot1 ++ [0xff]) r33 [hLeaf1] = false := by
  have hfold37 :
      foldConsistency tlogSHA256 id 2 6 hLeaf2 hLeaf2 [hLeaf3, ctRoot2, hSub456] =
        some (ctRoot3, ctRoot7) := by
    change some (nodeHash tlogSHA256 id ctRoot2 hLeaf2,
      nodeHash tlogSHA256 id (nodeHash tlogSHA256 id ctRoot2 (nodeHash tlogSHA256 id hLeaf2 hLeaf3))
        hSub456) = some (ctRoot3, ctRoot7)
    rw [nodeHash_01_2, nodeHash_23, nodeHash_01_23, nodeHash_03_456]
  have hfold68 :
      foldConsistency tlogSHA256 id 2 3 hNode45 hNode45 [hNode67, ctRoot4] =
        some (ctRoot6, ctRoot8) := by
    change some (nodeHash tlogSHA256 id ctRoot4 hNode45,
      nodeHash tlogSHA256 id ctRoot4 (nodeHash tlogSHA256 id hNode45 hNode67)) =
        some (ctRoot6, ctRoot8)
    rw [nodeHash_03_45, nodeHash_45_67, nodeHash_03_4567]
  exact ⟨verifyConsistency_eq_false_of_fold_ne tlogSHA256 id (by decide) (by decide) (by decide)
      hfold37 (by decide),
    verifyConsistency_eq_false_of_fold_ne tlogSHA256 id (by decide) (by decide) (by decide)
      hfold37 (by decide),
    by decide +kernel,
    verifyConsistency_eq_false_of_fold_ne tlogSHA256 id (by decide) (by decide) (by decide)
      hfold68 (by decide),
    verifyConsistency_eq_false_of_fold_ne tlogSHA256 id (by decide) (by decide) (by decide)
      hfold68 (by decide),
    by decide,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 5. C2SP `tlog-tiles` height-2 tiling equivalence (`tileHashes` and `tiledMth`) -/

/-- C2SP `tlog-tiles` (`tileHeight = 2`): exact level-0 and level-1 full/partial tile contents and
`tiledMth = mth` equivalence on the 7-leaf and 8-leaf reference trees. -/
theorem c2sp_tlog_tiles_height2_7leaf_and_8leaf :
    tileHashes tlogSHA256 id 2 ctLeaves7 0 0 = [ctRoot1, hLeaf1, hLeaf2, hLeaf3] ∧
    tileHashes tlogSHA256 id 2 ctLeaves7 0 1 = [hLeaf4, hLeaf5, hLeaf6] ∧
    tileHashes tlogSHA256 id 2 ctLeaves7 1 0 = [ctRoot4] ∧
    tileHashes tlogSHA256 id 2 ctLeaves8 0 1 = [hLeaf4, hLeaf5, hLeaf6, hLeaf7] ∧
    tileHashes tlogSHA256 id 2 ctLeaves8 1 0 = [ctRoot4, hSub4567] ∧
    tiledMth tlogSHA256 id 2 ctLeaves7 = ctRoot7 ∧
    tiledMth tlogSHA256 id 2 ctLeaves8 = ctRoot8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change [leafHash tlogSHA256 ctLeaf0, leafHash tlogSHA256 ctLeaf1,
      leafHash tlogSHA256 ctLeaf2, leafHash tlogSHA256 ctLeaf3] = _
    rw [leafHash_ctLeaf0, leafHash_ctLeaf1, leafHash_ctLeaf2, leafHash_ctLeaf3]
  · change [leafHash tlogSHA256 ctLeaf4, leafHash tlogSHA256 ctLeaf5,
      leafHash tlogSHA256 ctLeaf6] = _
    rw [leafHash_ctLeaf4, leafHash_ctLeaf5, leafHash_ctLeaf6]
  · change [mth tlogSHA256 id (ctLeaves8.take 4)] = _
    rw [mth_ct4]
  · change [leafHash tlogSHA256 ctLeaf4, leafHash tlogSHA256 ctLeaf5,
      leafHash tlogSHA256 ctLeaf6, leafHash tlogSHA256 ctLeaf7] = _
    rw [leafHash_ctLeaf4, leafHash_ctLeaf5, leafHash_ctLeaf6, leafHash_ctLeaf7]
  · change [mth tlogSHA256 id (ctLeaves8.take 4),
      mth tlogSHA256 id [ctLeaf4, ctLeaf5, ctLeaf6, ctLeaf7]] = _
    rw [mth_ct4, mth_ct4567]
  · rw [tiledMth_eq_mth tlogSHA256 id (by decide) ctLeaves7, rfc6962_ct_root_7]
  · rw [tiledMth_eq_mth tlogSHA256 id (by decide) ctLeaves8, rfc6962_ct_root_8]

end CslibFrontierTests.Crypto.Vectors.RFC6962MerkleLog
