/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Argon2.PebblingCMC

/-!
# RFC 7693 BLAKE2b and RFC 9106 Section 5 Argon2 Kernel-Verified Test Vectors

This test module verifies all official test vectors from [SaarinenAumasson2015] (RFC 7693,
Appendix A) and [BiryukovDinuKhovratovich2021] (RFC 9106, Sections 5.1–5.3) purely inside Lean's
kernel via `decide +kernel` (pure kernel reduction, zero extra axioms):

1. **RFC 7693 Appendix A**: `BLAKE2b-512("abc")` exact 64-byte digest, plus empty-input and
   keyed-mode boundary checks.
2. **RFC 9106 Section 5.1 (`Argon2d`, `m=32, t=3, p=4, T=32`)**: exact 64-byte `H_0` pre-hashing
   digest and exact 32-byte final tag `512b391b…fabe4acb`.
3. **RFC 9106 Section 5.2 (`Argon2i`, `m=32, t=3, p=4, T=32`)**: exact 64-byte `H_0` pre-hashing
   digest and exact 32-byte final tag `c814d9d1…672b6ce8`.
4. **RFC 9106 Section 5.3 (`Argon2id`, `m=32, t=3, p=4, T=32`)**: exact 64-byte `H_0` pre-hashing
   digest and exact 32-byte final tag `0d640df5…6b01e659`.
5. **Non-vacuity and external `module` interface witnesses**: concrete `Argon2Params.Valid`
   checks, `Argon2i` access-trace equality across distinct secret inputs, and external `module`
   edge-membership checks on `argon2iMemoryDAG` without `import all`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Argon2

open Cslib.Crypto Cslib.Crypto.Protocols.Argon2

/-! ### 1. RFC 7693 Appendix A: `BLAKE2b-512("abc")` -/

private def abc : List Byte := [0x61, 0x62, 0x63]

private def blake2b512ABC : List Byte :=
  [0xBA, 0x80, 0xA5, 0x3F, 0x98, 0x1C, 0x4D, 0x0D,
   0x6A, 0x27, 0x97, 0xB6, 0x9F, 0x12, 0xF6, 0xE9,
   0x4C, 0x21, 0x2F, 0x14, 0x68, 0x5A, 0xC4, 0xB7,
   0x4B, 0x12, 0xBB, 0x6F, 0xDB, 0xFF, 0xA2, 0xD1,
   0x7D, 0x87, 0xC5, 0x39, 0x2A, 0xAB, 0x79, 0x2D,
   0xC2, 0x52, 0xD5, 0xDE, 0x45, 0x33, 0xCC, 0x95,
   0x18, 0xD3, 0x8A, 0xA8, 0xDB, 0xF1, 0x92, 0x5A,
   0xB9, 0x23, 0x86, 0xED, 0xD4, 0x00, 0x99, 0x23]

/-- Official RFC 7693 Appendix A test vector: `BLAKE2b-512("abc")`. -/
theorem rfc7693_blake2b512_abc : blake2b 64 [] abc = blake2b512ABC := by
  decide +kernel

/-- Empty unkeyed `BLAKE2b-512("")` standard digest (first 8 bytes `786a02f742015903`). -/
private example :
    (blake2b 64 [] []).take 8 = [0x78, 0x6A, 0x02, 0xF7, 0x42, 0x01, 0x59, 0x03] := by
  decide +kernel

/-- Keyed `BLAKE2b` distinguishes a non-empty key from an empty key on the same message. -/
private example :
    blake2b 32 [0x01, 0x02, 0x03, 0x04] abc ≠ blake2b 32 [] abc := by
  decide +kernel

/-! ### 2. RFC 9106 Section 5 Shared Input and Parameters (`m=32, t=3, p=4, T=32`) -/

private def rfcInput : Argon2Input :=
  { password := List.replicate 32 ⟨0x01, by decide⟩
    salt := List.replicate 16 ⟨0x02, by decide⟩
    secret := List.replicate 8 ⟨0x03, by decide⟩
    associatedData := List.replicate 12 ⟨0x04, by decide⟩ }

private def paramsArgon2d : Argon2Params :=
  { lanes := 4, tagLen := 32, memKiB := 32, passes := 3, variant := .argon2d }

private def paramsArgon2i : Argon2Params :=
  { lanes := 4, tagLen := 32, memKiB := 32, passes := 3, variant := .argon2i }

private def paramsArgon2id : Argon2Params :=
  { lanes := 4, tagLen := 32, memKiB := 32, passes := 3, variant := .argon2id }

/-- All three RFC 9106 Section 5 parameter sets satisfy `Argon2Params.Valid` with `m' = 32, q = 8,
segmentLength = 2`. -/
private example :
    paramsArgon2d.Valid ∧ paramsArgon2i.Valid ∧ paramsArgon2id.Valid ∧
    paramsArgon2id.memoryBlocks = 32 ∧ paramsArgon2id.laneLength = 8 ∧
    paramsArgon2id.segmentLength = 2 := by
  decide

/-! ### 3. RFC 9106 Section 5.1: `Argon2d` Test Vector -/

private def h0Argon2d : List Byte :=
  [0xb8, 0x81, 0x97, 0x91, 0xa0, 0x35, 0x96, 0x60,
   0xbb, 0x77, 0x09, 0xc8, 0x5f, 0xa4, 0x8f, 0x04,
   0xd5, 0xd8, 0x2c, 0x05, 0xc5, 0xf2, 0x15, 0xcc,
   0xdb, 0x88, 0x54, 0x91, 0x71, 0x7c, 0xf7, 0x57,
   0x08, 0x2c, 0x28, 0xb9, 0x51, 0xbe, 0x38, 0x14,
   0x10, 0xb5, 0xfc, 0x2e, 0xb7, 0x27, 0x40, 0x33,
   0xb9, 0xfd, 0xc7, 0xae, 0x67, 0x2b, 0xca, 0xac,
   0x5d, 0x17, 0x90, 0x97, 0xa4, 0xaf, 0x31, 0x09]

private def tagArgon2d : List Byte :=
  [0x51, 0x2b, 0x39, 0x1b, 0x6f, 0x11, 0x62, 0x97,
   0x53, 0x71, 0xd3, 0x09, 0x19, 0x73, 0x42, 0x94,
   0xf8, 0x68, 0xe3, 0xbe, 0x39, 0x84, 0xf3, 0xc1,
   0xa1, 0x3a, 0x4d, 0xb9, 0xfa, 0xbe, 0x4a, 0xcb]

/-- RFC 9106 Section 5.1 pre-hashing digest `H_0` for `Argon2d`. -/
theorem rfc9106_argon2d_h0 : initialHash paramsArgon2d rfcInput = h0Argon2d := by
  decide +kernel

/-- RFC 9106 Section 5.1 full 32-byte tag for `Argon2d` (`m=32, t=3, p=4`). -/
theorem rfc9106_argon2d_tag : argon2 paramsArgon2d rfcInput = tagArgon2d := by
  decide +kernel

/-! ### 4. RFC 9106 Section 5.2: `Argon2i` Test Vector -/

private def h0Argon2i : List Byte :=
  [0xc4, 0x60, 0x65, 0x81, 0x52, 0x76, 0xa0, 0xb3,
   0xe7, 0x31, 0x73, 0x1c, 0x90, 0x2f, 0x1f, 0xd8,
   0x0c, 0xf7, 0x76, 0x90, 0x7f, 0xbb, 0x7b, 0x6a,
   0x5c, 0xa7, 0x2e, 0x7b, 0x56, 0x01, 0x1f, 0xee,
   0xca, 0x44, 0x6c, 0x86, 0xdd, 0x75, 0xb9, 0x46,
   0x9a, 0x5e, 0x68, 0x79, 0xde, 0xc4, 0xb7, 0x2d,
   0x08, 0x63, 0xfb, 0x93, 0x9b, 0x98, 0x2e, 0x5f,
   0x39, 0x7c, 0xc7, 0xd1, 0x64, 0xfd, 0xda, 0xa9]

private def tagArgon2i : List Byte :=
  [0xc8, 0x14, 0xd9, 0xd1, 0xdc, 0x7f, 0x37, 0xaa,
   0x13, 0xf0, 0xd7, 0x7f, 0x24, 0x94, 0xbd, 0xa1,
   0xc8, 0xde, 0x6b, 0x01, 0x6d, 0xd3, 0x88, 0xd2,
   0x99, 0x52, 0xa4, 0xc4, 0x67, 0x2b, 0x6c, 0xe8]

/-- RFC 9106 Section 5.2 pre-hashing digest `H_0` for `Argon2i`. -/
theorem rfc9106_argon2i_h0 : initialHash paramsArgon2i rfcInput = h0Argon2i := by
  decide +kernel

/-- RFC 9106 Section 5.2 full 32-byte tag for `Argon2i` (`m=32, t=3, p=4`). -/
theorem rfc9106_argon2i_tag : argon2 paramsArgon2i rfcInput = tagArgon2i := by
  decide +kernel

/-! ### 5. RFC 9106 Section 5.3: `Argon2id` Test Vector -/

private def h0Argon2id : List Byte :=
  [0x28, 0x89, 0xde, 0x48, 0x7e, 0xb4, 0x2a, 0xe5,
   0x00, 0xc0, 0x00, 0x7e, 0xd9, 0x25, 0x2f, 0x10,
   0x69, 0xea, 0xde, 0xc4, 0x0d, 0x57, 0x65, 0xb4,
   0x85, 0xde, 0x6d, 0xc2, 0x43, 0x7a, 0x67, 0xb8,
   0x54, 0x6a, 0x2f, 0x0a, 0xcc, 0x1a, 0x08, 0x82,
   0xdb, 0x8f, 0xcf, 0x74, 0x71, 0x4b, 0x47, 0x2e,
   0x94, 0xdf, 0x42, 0x1a, 0x5d, 0xa1, 0x11, 0x2f,
   0xfa, 0x11, 0x43, 0x43, 0x70, 0xa1, 0xe9, 0x97]

private def tagArgon2id : List Byte :=
  [0x0d, 0x64, 0x0d, 0xf5, 0x8d, 0x78, 0x76, 0x6c,
   0x08, 0xc0, 0x37, 0xa3, 0x4a, 0x8b, 0x53, 0xc9,
   0xd0, 0x1e, 0xf0, 0x45, 0x2d, 0x75, 0xb6, 0x5e,
   0xb5, 0x25, 0x20, 0xe9, 0x6b, 0x01, 0xe6, 0x59]

/-- RFC 9106 Section 5.3 pre-hashing digest `H_0` for `Argon2id`. -/
theorem rfc9106_argon2id_h0 : initialHash paramsArgon2id rfcInput = h0Argon2id := by
  decide +kernel

/-- RFC 9106 Section 5.3 full 32-byte tag for `Argon2id` (`m=32, t=3, p=4`). -/
theorem rfc9106_argon2id_tag : argon2 paramsArgon2id rfcInput = tagArgon2id := by
  decide +kernel

/-! ### 6. Concrete Non-Vacuity & External `module` Edge-Interface Checks -/

private def smallArgon2i : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 8, passes := 2, variant := .argon2i }

private def accessCoords (e : AccessEvent) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (e.pass, e.slice, e.lane, e.idx, e.target.lane, e.target.col)

/-- Concrete executable check that `argon2DataIndependentTrace` on the RFC 9106 Section 5.2
parameter set emits 88 events, and that `argon2AccessTrace` on a 2-pass `Argon2i` instance
(`m=8, t=2, p=1`) emits 14 identical coordinate traces across two distinct secret inputs. -/
private example :
    (argon2DataIndependentTrace paramsArgon2i).length = 88 ∧
    (argon2AccessTrace smallArgon2i rfcInput).length = 14 ∧
    (argon2AccessTrace smallArgon2i rfcInput).map accessCoords =
      (argon2AccessTrace smallArgon2i { password := [0xFF], salt := [0xAA] }).map
        accessCoords := by
  decide +kernel

/-- External `module` client check (without `import all`): `argon2MemoryDAG_adj_block_iff` and
`argon2MemoryDAG_adj_finalSink_iff` expose concrete incoming edges of `argon2iMemoryDAG` for
`smallArgon2i` (`m = 8, t = 2, p = 1`), including the pass-1 overwrite edge, the data-independent
reference edge at `(pass = 1, slice = 3, lane = 0, idx = 1)`, and the final-sink edge. -/
private example :
    have hval : smallArgon2i.Valid := by decide
    let G := argon2iMemoryDAG smallArgon2i hval
    let href := validRefSchedule_dataIndependent hval
    let vLast := argon2BlockVertex hval (pass := 1) (slice := 3) (lane := 0) (idx := 1)
      (by decide) (by decide) (by decide) (by decide)
    let vOld := argon2BlockVertex hval (pass := 0) (slice := 3) (lane := 0) (idx := 1)
      (by decide) (by decide) (by decide) (by decide)
    let vRef := argon2RefVertex hval href (pass := 1) (slice := 3) (lane := 0) (idx := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    G.Adj vOld vLast ∧ G.Adj vRef vLast ∧ G.Adj vLast (argon2FinalSink smallArgon2i) := by
  intro hval G href vLast vOld vRef
  refine ⟨?_, ?_, ?_⟩
  · exact (argon2MemoryDAG_adj_block_iff hval href (pass := 1) (slice := 3) (lane := 0) (idx := 1)
      (by decide) (by decide) (by decide) (by decide) vOld).mpr
      ⟨by decide, Or.inr (Or.inr ⟨by decide, rfl⟩)⟩
  · exact (argon2MemoryDAG_adj_block_iff hval href (pass := 1) (slice := 3) (lane := 0) (idx := 1)
      (by decide) (by decide) (by decide) (by decide) vRef).mpr
      ⟨by decide, Or.inr (Or.inl rfl)⟩
  · exact (argon2MemoryDAG_adj_finalSink_iff hval href vLast).mpr ⟨⟨0, by decide⟩, rfl⟩

end CslibFrontierTests.Crypto.Argon2
