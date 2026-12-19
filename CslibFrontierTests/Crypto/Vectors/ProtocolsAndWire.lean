/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat
public import CslibFrontier.Crypto.Protocols.PAKE.CPace.Framing

/-!
# Official RFC 9497 context/DST vectors and spec-derived protocol and wire boundary checks

Centralized kernel-checked test suite invoking the canonical wire-encoding, domain-separation,
framing, and compression definitions in `Cslib.Crypto` directly (zero local redefinitions, zero
`#guard`, zero `native_decide`, zero `maxHeartbeats` overrides, and zero duplication of inline
examples in `WireFormat.lean`, `CPace/Framing.lean`, or `CslibFrontierTests/Crypto/MLKEM.lean`).

This module combines published standard wire constants (RFC 9497 context strings and standalone
domain-separation tags) with spec-derived multi-byte boundary and layout checks:

1. **RFC 9497 (published context strings & DSTs; spec-derived framing & transcripts)
   [DavidsonFazHernandezSullivanWood2023] (locator not verified):**
   Exact byte-for-byte `createContextString` vectors across all five standardized ciphersuites and
   all three modes (`modeOPRF`, `modeVOPRF`, `modePOPRF`), all four standalone DST tags
   (`hashToGroupDST`, `hashToScalarDST`, no-hyphen `deriveKeyPairDST`, `seedDST`), non-duplicated
   `lenPrefixed`/`parseLenPrefixed`/`frameFields` checks, and exact raw hex layouts for all seven
   hash transcripts (`finalizeInput`, `poprfFinalizeInput`, `seedInput`, `compositeInput`,
   `challengeInput`, `framedInfo`, `deriveKeyPairInput`).
2. **`draft-irtf-cfrg-cpace` (spec-derived LEB128 and streaming parse; commit
   `8fb4056e1b9201927d9f651b9970d9d5660c7892`):**
   1-, 2-, and 3-byte unsigned LEB128 boundaries (`0`, `1`, `127`, `129`, `255`, `16383`, `16384`,
   and the standard 3-byte vector `624485 ↔ [0xe5, 0x8e, 0x26]`), malformed/overlong 2- and 3-byte
   rejections, and `parsePrependLen` streaming round-trips, rejections, and non-duplicated `lvCat`
   checks. (Appendix A `prepend_len`/`lv_cat`/`lexGreater`/`oCat` and Appendix B.1 `CPace255`
   vectors live inline in `CPace/Framing.lean`.)
3. **FIPS 203 (spec-derived ML-KEM compression boundaries for `d ∈ {4, 5, 10, 11}`) [NISTFIPS203]:**
   Section 4.2.1 `compress` and `decompress` at `q = 3329` across `d ∈ {4, 5, 10, 11}`
   (complementing the `d = 1` checks in `CslibFrontierTests.Crypto.MLKEM`).
-/

public section

namespace CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire

open Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Crypto.Protocols.PAKE
open Cslib.Crypto.MLKEM

/-! ### 1. RFC 9497: published context strings & DSTs; spec-derived framing & transcripts -/

/-- RFC 9497 [DavidsonFazHernandezSullivanWood2023] (locator not verified): exact raw byte
vectors of `CreateContextString(mode, suiteID)` across all five standardized ciphersuites (in
`modeOPRF = 0x00`) and across `modeVOPRF = 0x01` and `modePOPRF = 0x02`. -/
theorem rfc9497_context_strings_all_suites_and_modes :
    Wire.createContextString Wire.modeOPRF Wire.p256Sha256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.createContextString Wire.modeOPRF Wire.p384Sha384.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x33, 0x38, 0x34, 0x2d, 0x53, 0x48, 0x41, 0x33, 0x38, 0x34] ∧
    Wire.createContextString Wire.modeOPRF Wire.p521Sha512.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x35, 0x32, 0x31, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.createContextString Wire.modeOPRF Wire.ristretto255Sha512.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x72, 0x69, 0x73, 0x74, 0x72, 0x65, 0x74, 0x74, 0x6f,
       0x32, 0x35, 0x35, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.createContextString Wire.modeOPRF Wire.decaf448Shake256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x64, 0x65, 0x63, 0x61, 0x66, 0x34, 0x34, 0x38, 0x2d,
       0x53, 0x48, 0x41, 0x4b, 0x45, 0x32, 0x35, 0x36] ∧
    Wire.createContextString Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.createContextString Wire.modeVOPRF Wire.ristretto255Sha512.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x72, 0x69, 0x73, 0x74, 0x72, 0x65, 0x74, 0x74, 0x6f,
       0x32, 0x35, 0x35, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.createContextString Wire.modePOPRF Wire.p384Sha384.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x50, 0x33, 0x38, 0x34, 0x2d, 0x53, 0x48, 0x41, 0x33, 0x38, 0x34] ∧
    Wire.createContextString Wire.modePOPRF Wire.decaf448Shake256.suiteIDBytes =
      [0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x64, 0x65, 0x63, 0x61, 0x66, 0x34, 0x34, 0x38, 0x2d,
       0x53, 0x48, 0x41, 0x4b, 0x45, 0x32, 0x35, 0x36] := by
  decide

/-- RFC 9497 [DavidsonFazHernandezSullivanWood2023] (locator not verified): exact raw hex encodings
of all four standalone DST tags (`HashToGroup-`, `HashToScalar-`, no-hyphen `DeriveKeyPair`,
and `Seed-`). -/
theorem rfc9497_standalone_dst_vectors :
    Wire.hashToGroupDST Wire.modeOPRF Wire.p256Sha256.suiteIDBytes =
      [0x48, 0x61, 0x73, 0x68, 0x54, 0x6f, 0x47, 0x72, 0x6f, 0x75, 0x70, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x00, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.hashToScalarDST Wire.modePOPRF Wire.p384Sha384.suiteIDBytes =
      [0x48, 0x61, 0x73, 0x68, 0x54, 0x6f, 0x53, 0x63, 0x61, 0x6c, 0x61, 0x72, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x50, 0x33, 0x38, 0x34, 0x2d, 0x53, 0x48, 0x41, 0x33, 0x38, 0x34] ∧
    Wire.deriveKeyPairDST Wire.modeVOPRF Wire.ristretto255Sha512.suiteIDBytes =
      [0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x4b, 0x65, 0x79, 0x50, 0x61, 0x69, 0x72,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x72, 0x69, 0x73, 0x74, 0x72, 0x65, 0x74, 0x74, 0x6f,
       0x32, 0x35, 0x35, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32] ∧
    Wire.seedDST Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes =
      [0x53, 0x65, 0x65, 0x64, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
       0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.seedDST Wire.modePOPRF Wire.decaf448Shake256.suiteIDBytes =
      [0x53, 0x65, 0x65, 0x64, 0x2d,
       0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x02, 0x2d,
       0x64, 0x65, 0x63, 0x61, 0x66, 0x34, 0x34, 0x38, 0x2d,
       0x53, 0x48, 0x41, 0x4b, 0x45, 0x32, 0x35, 0x36] := by
  decide

/-- RFC 9497 [DavidsonFazHernandezSullivanWood2023] (locator not verified): spec-derived
`lenPrefixed`, `parseLenPrefixed` (trailing-byte preservation, empty input, and 256-byte
declared-length rejection), and multi-field `frameFields` checks (disjoint from
`RFC9497/WireFormat.lean`). -/
theorem rfc9497_lenPrefixed_and_frameFields_vectors :
    Wire.lenPrefixed [0x01, 0x02, 0x03, 0x04] = some [0x00, 0x04, 0x01, 0x02, 0x03, 0x04] ∧
    Wire.parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb, 0xcc, 0xdd] =
      some ([0xaa, 0xbb, 0xcc], [0xdd]) ∧
    Wire.parseLenPrefixed [] = none ∧
    Wire.parseLenPrefixed [0x01, 0x00, 0xaa] = none ∧
    Wire.frameFields [[0x01, 0x02], [], [0x03]] =
      some [0x00, 0x02, 0x01, 0x02, 0x00, 0x00, 0x00, 0x01, 0x03] := by
  decide

/-- RFC 9497 [DavidsonFazHernandezSullivanWood2023] (locator not verified): spec-derived exact raw
hex byte layouts for all seven RFC 9497 hash transcripts (`finalizeInput`, `poprfFinalizeInput`,
`seedInput`, `compositeInput`, `challengeInput`, `framedInfo`, and `deriveKeyPairInput`). -/
theorem rfc9497_hash_transcript_vectors :
    Wire.finalizeInput [0x00] [0x01, 0x02, 0x03] =
      some [0x00, 0x01, 0x00, 0x00, 0x03, 0x01, 0x02, 0x03,
            0x46, 0x69, 0x6e, 0x61, 0x6c, 0x69, 0x7a, 0x65] ∧
    Wire.poprfFinalizeInput [0x00] (Cslib.Crypto.asciiBytes "test info") [0x01, 0x02, 0x03] =
      some [0x00, 0x01, 0x00,
            0x00, 0x09, 0x74, 0x65, 0x73, 0x74, 0x20, 0x69, 0x6e, 0x66, 0x6f,
            0x00, 0x03, 0x01, 0x02, 0x03,
            0x46, 0x69, 0x6e, 0x61, 0x6c, 0x69, 0x7a, 0x65] ∧
    Wire.seedInput [0xaa, 0xbb] Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes =
      some [0x00, 0x02, 0xaa, 0xbb, 0x00, 0x19,
            0x53, 0x65, 0x65, 0x64, 0x2d,
            0x4f, 0x50, 0x52, 0x46, 0x56, 0x31, 0x2d, 0x01, 0x2d,
            0x50, 0x32, 0x35, 0x36, 0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36] ∧
    Wire.compositeInput [0x10, 0x20] 0 [0x30] [0x40, 0x50] =
      some [0x00, 0x02, 0x10, 0x20, 0x00, 0x00, 0x00, 0x01, 0x30, 0x00, 0x02, 0x40, 0x50,
            0x43, 0x6f, 0x6d, 0x70, 0x6f, 0x73, 0x69, 0x74, 0x65] ∧
    Wire.challengeInput [0x01] [0x02] [0x03] [0x04] [0x05] =
      some [0x00, 0x01, 0x01, 0x00, 0x01, 0x02, 0x00, 0x01, 0x03,
            0x00, 0x01, 0x04, 0x00, 0x01, 0x05,
            0x43, 0x68, 0x61, 0x6c, 0x6c, 0x65, 0x6e, 0x67, 0x65] ∧
    Wire.framedInfo (Cslib.Crypto.asciiBytes "test info") =
      some [0x49, 0x6e, 0x66, 0x6f, 0x00, 0x09,
            0x74, 0x65, 0x73, 0x74, 0x20, 0x69, 0x6e, 0x66, 0x6f] ∧
    Wire.deriveKeyPairInput [0x01, 0x02, 0x03, 0x04] (Cslib.Crypto.asciiBytes "test info") 0x00 =
      some [0x01, 0x02, 0x03, 0x04, 0x00, 0x09,
            0x74, 0x65, 0x73, 0x74, 0x20, 0x69, 0x6e, 0x66, 0x6f, 0x00] := by
  decide

/-! ### 2. `draft-irtf-cfrg-cpace`: LEB128 and streaming parse -/

/-- `draft-irtf-cfrg-cpace` Section 6.3 and Appendix A.1.1: spec-derived single-byte (`0`, `1`,
`127`), 2-byte (`129`, `255`, `16383`), and 3-byte (`16384`, and the standard DWARF/LEB128 vector
`624485 ↔ [0xe5, 0x8e, 0x26]`) encodings, streaming decode, and 0-, 2-, and 3-byte malformed or
overlong rejections (disjoint from the `[0x80]` / `[0x80, 0x00]` checks in `CPace/Framing.lean`). -/
theorem cpace_leb128_multibyte_vectors :
    CPace.leb128Encode 0 = [0x00] ∧
    CPace.leb128Encode 1 = [0x01] ∧
    CPace.leb128Encode 127 = [0x7f] ∧
    CPace.leb128Encode 129 = [0x81, 0x01] ∧
    CPace.leb128Encode 255 = [0xff, 0x01] ∧
    CPace.leb128Encode 16383 = [0xff, 0x7f] ∧
    CPace.leb128Encode 16384 = [0x80, 0x80, 0x01] ∧
    CPace.leb128Encode 624485 = [0xe5, 0x8e, 0x26] ∧
    CPace.leb128Decode [0xff, 0x7f, 0xbb] = some (16383, [0xbb]) ∧
    CPace.leb128Decode [0xe5, 0x8e, 0x26, 0xaa] = some (624485, [0xaa]) ∧
    CPace.leb128Decode [] = none ∧
    CPace.leb128Decode [0x80, 0x80] = none ∧
    CPace.leb128Decode [0x81, 0x80, 0x00] = none := by
  have h16383 : CPace.leb128Encode 16383 = [0xff, 0x7f] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_lt (by decide)]
    decide
  have h16384 : CPace.leb128Encode 16384 = [0x80, 0x80, 0x01] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_ge (by decide),
      CPace.leb128Encode_of_lt (by decide)]
    decide
  have h624485 : CPace.leb128Encode 624485 = [0xe5, 0x8e, 0x26] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_ge (by decide),
      CPace.leb128Encode_of_lt (by decide)]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, h16383, h16384, h624485,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `draft-irtf-cfrg-cpace` Section 6.3: spec-derived `parsePrependLen` streaming decode with
trailing bytes, truncated payload and overlong header rejection, and multi-field `lvCat` encoding
(disjoint from Appendix A.1.2/A.1.4 vectors inline in `CPace/Framing.lean`). -/
theorem cpace_parsePrependLen_and_lvCat_vectors :
    CPace.lvCat [[0xaa], [], [0xbb, 0xcc]] = [0x01, 0xaa, 0x00, 0x02, 0xbb, 0xcc] ∧
    CPace.parsePrependLen [0x04, 0x31, 0x32, 0x33, 0x34, 0xff] =
      some (Cslib.Crypto.asciiBytes "1234", [0xff]) ∧
    CPace.parsePrependLen [0x00, 0xaa] = some ([], [0xaa]) ∧
    CPace.parsePrependLen [0x04, 0x31, 0x32] = none ∧
    CPace.parsePrependLen [0x80, 0x00] = none := by
  decide

/-! ### 3. FIPS 203: ML-KEM compression boundaries (`q = 3329`, `d ∈ {4, 5, 10, 11}`) -/

/-- FIPS 203 Section 4.2.1 [NISTFIPS203]: spec-derived `Compress_d` and `Decompress_d` boundaries
at `q = 3329` across `d ∈ {4, 5, 10, 11}`, checking exact rounding-half-up points, midpoint
mapping `1665 ↔ 2^(d - 1)`, and wraparound at `q - 1 = 3328` (complementing the `d = 1` checks in
`CslibFrontierTests.Crypto.MLKEM`). -/
theorem fips203_mlkem_compress_decompress_boundaries :
    compress 3329 4 0 = 0 ∧ compress 3329 4 832 = 4 ∧ compress 3329 4 1665 = 8 ∧
    compress 3329 4 2496 = 12 ∧ compress 3329 4 3328 = 0 ∧
    decompress 3329 4 1 = 208 ∧ decompress 3329 4 8 = 1665 ∧ decompress 3329 4 15 = 3121 ∧
    compress 3329 5 832 = 8 ∧ compress 3329 5 1665 = 16 ∧ compress 3329 5 3328 = 0 ∧
    decompress 3329 5 1 = 104 ∧ decompress 3329 5 16 = 1665 ∧ decompress 3329 5 31 = 3225 ∧
    compress 3329 10 1665 = 512 ∧ compress 3329 10 3328 = 0 ∧
    decompress 3329 10 1 = 3 ∧ decompress 3329 10 512 = 1665 ∧ decompress 3329 10 1023 = 3326 ∧
    compress 3329 11 1 = 1 ∧ compress 3329 11 1665 = 1024 ∧ compress 3329 11 3328 = 2047 ∧
    decompress 3329 11 1 = 2 ∧ decompress 3329 11 1024 = 1665 ∧ decompress 3329 11 2047 = 3327 := by
  decide

end CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire
