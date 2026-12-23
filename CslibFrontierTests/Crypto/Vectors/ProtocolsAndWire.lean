/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Compress
public import CslibFrontier.Crypto.Protocols.DAP.Spec
public import CslibFrontier.Crypto.Protocols.DAP.VIDPF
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
4. **`draft-ietf-ppm-dap` & Mastic `VIDPF` / `masticVDAF` checks (locators not verified):**
   Spec-derived DAP role octets, `"dap-15 input share"` info separation, exact 25-byte
   `InputShareAad` framing and metadata distinction, `BatchSelector`/`acceptReport`/`acceptBatch`
   transitions under `BatchPolicy.strict 2`, depth-3 VIDPF incremental evaluation over all 24
   `(x, level)` pairs plus `vidpfVerify` honest acceptance and shared-`pub` tampered rejection, and
   library-specific positive/negative tests of this library's `masticVDAF` `vidpfClosureQueries`,
   `vidpfConservationShare`, and control-bit-bound `vidpfNodeProof` checks (not spec-derived from
   `draft-mouris-cfrg-mastic`: honest constant-weight reports across levels `0..2`, tampered
   higher-level `outCW` rejection, level-`0` and depth-`≥ 1` partial-query closure rejection under
   non-cancelling `hProof := id`, and rejection of the equal-seed / zero-`proofCW` control-bit
   split bypass).
-/

public section

namespace CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire

open Cslib.Crypto.Protocols.DAP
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

/-! ### 4. `draft-ietf-ppm-dap` & `draft-mouris-cfrg-mastic`: DAP framing & depth-3 VIDPF -/

/-- `draft-ietf-ppm-dap` (locator not verified): spec-derived role octets, `"dap-15 input share"`
HPKE `info` separation, exact 25-byte `InputShareAad` wire layout, and `BatchSelector` /
`acceptReport` / `acceptBatch` transitions under `BatchPolicy.strict 2`. -/
theorem dap_wire_framing_and_policy_vectors :
    let meta1 : ReportMetadata := ⟨[0x11, 0x22], 42, [⟨0x0001, [0xAA]⟩]⟩
    let meta2 : ReportMetadata := ⟨[0x55, 0x66], 142, []⟩
    let aad1 : List Cslib.Crypto.Byte :=
      [0xDE, 0xAD, 0x11, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2A,
       0x00, 0x01, 0x00, 0x01, 0x00, 0x01, 0xAA, 0x00, 0x00, 0x00, 0x02, 0x01, 0x02]
    Role.collector.toByte = 0x00 ∧
    Role.client.toByte = 0x01 ∧
    Role.leader.toByte = 0x02 ∧
    Role.helper.toByte = 0x03 ∧
    dapInputShareInfo (dapInputShareLabel "dap-15") .client .leader ≠
      dapInputShareInfo (dapInputShareLabel "dap-15") .client .helper ∧
    (InputShareAad.mk [0xDE, 0xAD] meta1 [0x01, 0x02]).encode = some aad1 ∧
    (InputShareAad.mk [0xDE, 0xAD] meta1 [0x01, 0x02]).encode ≠
      (InputShareAad.mk [0xDE, 0xAD] meta2 [0x01, 0x02]).encode ∧
    (BatchSelector.timeInterval 40 50).matches meta1 = true ∧
    (BatchSelector.timeInterval 40 50).matches meta2 = false ∧
    (match AggregatorState.empty.acceptReport (BatchPolicy.strict 2) meta1.reportId with
      | none => false
      | some st1 =>
        (st1.acceptReport (BatchPolicy.strict 2) meta1.reportId == none) &&
        (st1.acceptReport (BatchPolicy.strict 2) meta2.reportId).isSome) = true ∧
    (match AggregatorState.empty.acceptBatch (BatchPolicy.strict 2) [[0x01], [0x02]] with
      | none => false
      | some st1 =>
        (st1.acceptBatch (BatchPolicy.strict 2) [[0x03], [0x04]]).isSome &&
        (st1.acceptBatch (BatchPolicy.strict 2) [[0x02], [0x05]] == none) &&
        (st1.acceptBatch (BatchPolicy.strict 2) [[0x06], [0x06]] == none) &&
        (st1.acceptBatch (BatchPolicy.strict 2) [[0x07]] == none)) = true := by
  decide

/-- `draft-mouris-cfrg-mastic` (locator not verified): spec-derived depth-3 Mastic VIDPF vector
checking exact incremental point-function evaluation over all `8 × 3 = 24` `(x, level)` pairs over
`ZMod 7`, `vidpfVerify` acceptance on honest keys, and `vidpfVerify` rejection when both servers
receive a single shared tampered public share `pubBad`. -/
theorem mastic_vidpf_depth3_vectors :
    let prg : VIDPFPRG 4 :=
      { tree :=
          { toFun := fun s =>
              ((![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true], xor (s 0) (s 3)),
               (![s 2, xor (s 1) (s 3), !(s 0), s 1], xor (s 1) (s 2))) }
        outPad := fun s => ![s 3, !(s 0), xor (s 1) (s 2), s 1]
        proofPad := fun s => ![!(s 1), s 0, s 3, xor (s 2) (s 3)] }
    let conv : Cslib.BitString 4 → ZMod 7 := fun s => ((Cslib.BitString.equivFin 4 s).val : ZMod 7)
    let hNode : VIDPFNodeHash 4 4 := fun pref o p =>
      let b := pref.foldl xor false
      fun i => xor (xor (o i) (p i)) (if i.val = 0 then b else false)
    let hProof : List (Cslib.BitString 4) → Cslib.BitString 4 := fun xs => xs.foldl (· + ·) 0
    let α : Fin 3 → Bool := ![true, false, true]
    let β : Fin 3 → ZMod 7 := ![2, 4, 6]
    let ks := vidpfGenOfSeeds prg conv hNode ![true, false, true, false]
      ![false, true, true, true] α β
    let qs : List (VIDPFQuery 3) :=
      [⟨0, ![true, false, true]⟩, ⟨1, ![true, false, true]⟩, ⟨2, ![true, false, true]⟩,
       ⟨0, ![false, false, false]⟩, ⟨1, ![true, true, false]⟩, ⟨2, ![true, false, false]⟩]
    let δ : Cslib.BitString 4 := ![true, false, false, false]
    let pubBad : VIDPFPublicShare 4 3 (ZMod 7) 4 :=
      ⟨fun i => if i = 0 then
        { ks.1.pub.levels 0 with
          dpfCW := { (ks.1.pub.levels 0).dpfCW with
            seedCW := (ks.1.pub.levels 0).dpfCW.seedCW + δ } }
        else ks.1.pub.levels i⟩
    (∀ (x : Fin 3 → Bool) (k : Fin 3),
      vidpfEvalLevel prg conv false ks.1 x k + vidpfEvalLevel prg conv true ks.2 x k =
        if vidpfPrefixBits x k = vidpfPrefixBits α k then β k else 0) ∧
    vidpfVerify prg hNode hProof ks.1 ks.2 qs = true ∧
    vidpfVerify prg hNode hProof ⟨ks.1.initSeed, pubBad⟩ ⟨ks.2.initSeed, pubBad⟩ qs = false := by
  decide

/-- Library-specific positive and negative/boundary tests of this library's `masticVDAF`
`vidpfClosureQueries`, `vidpfConservationShare`, and control-bit-bound `vidpfNodeProof` checks over
`ZMod 7` (depth `3`, using non-cancelling `hProof := id`; not spec-derived from
`draft-mouris-cfrg-mastic`):
1. **Positive (honest constant-weight report across levels `0..2`):** constant-weight keys pass
   closure `vidpfVerify`, match `vidpfConservationShare`, and reconstruct the valid root weight
   across all levels `0..2`.
2. **Negative (tampered higher-level `outCW` at depth `k ≥ 1`):** keys with valid level-`0` weight
   `1` and invalid level-`1`/`2` weight `2` still pass `vidpfVerify` (even on
   `vidpfClosureQueries`) and root-weight validation, yet are rejected by `vidpfConservationShare`.
3. **Negative (partial level-`0` query omitting sibling):** a forged level-`0` CW with equal control
   bits and divergent seeds on the unqueried `false` branch passes unclosed `vidpfVerify` on
   `[⟨0, fun _ => true⟩]` and produces valid root sum `1` while releasing an invalid weight
   (`∉ {0, 1}`) at `⟨0, fun _ => true⟩`, yet is rejected by `vidpfVerify` on `vidpfClosureQueries`.
4. **Negative (partial depth-`1` query omitting sibling):** a key pair honest at level `0` with a
   forged level-`1` CW passes unclosed `vidpfVerify` on `[⟨1, ![true, true, false]⟩]`, produces
   valid root sum `1`, AND satisfies `vidpfConservationShare`, while releasing an invalid weight
   (`∉ {0, 1}`) at depth `1`, yet is rejected by `vidpfVerify` on `vidpfClosureQueries` (exercising
   the `q.level ≥ 1` sibling expansion under non-cancelling `hProof := id`).
5. **Negative (equal-seed / zero-`proofCW` control-bit bypass blocked):** with `s₀ = s₁`,
   `seedCW = 0`, `proofCW = 0`, and `ctrlL = ctrlR = true`, binding `st.ctrl` into `nodeHash`
   causes `vidpfVerify` (with `hProof := id`) to reject the split-weight forgery. -/
theorem mastic_closure_and_conservation_vectors :
    let prg : VIDPFPRG 4 :=
      { tree :=
          { toFun := fun s =>
              ((![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true], xor (s 0) (s 3)),
               (![s 2, xor (s 1) (s 3), !(s 0), s 1], xor (s 1) (s 2))) }
        outPad := fun s => ![s 3, !(s 0), xor (s 1) (s 2), s 1]
        proofPad := fun s => ![!(s 1), s 0, s 3, xor (s 2) (s 3)] }
    let convVec : Cslib.BitString 4 → (Fin 1 → ZMod 7) :=
      fun s _ => ((Cslib.BitString.equivFin 4 s).val : ZMod 7)
    let hNode : VIDPFNodeHash 4 4 := fun pref o p =>
      let b := pref.foldl xor false
      fun i => xor (xor (o i) (p i)) (if i.val = 0 then b else false)
    let hProof : List (Cslib.BitString 4) → List (Cslib.BitString 4) := id
    let s₀ : Cslib.BitString 4 := ![true, false, true, false]
    let s₁ : Cslib.BitString 4 := ![false, true, true, true]
    let α : Fin 3 → Bool := ![true, false, true]
    let wOk : Fin 1 → ZMod 7 := fun _ => 1
    let wBad : Fin 1 → ZMod 7 := fun _ => 2
    let qs : List (VIDPFQuery 3) :=
      [⟨0, ![true, false, true]⟩, ⟨1, ![true, false, true]⟩, ⟨2, ![true, false, true]⟩,
       ⟨0, ![false, false, false]⟩, ⟨1, ![true, true, false]⟩, ⟨2, ![true, false, false]⟩]
    -- 1. Honest Mastic report (constant weight `wOk` across levels `0..2`)
    let ksHonest := vidpfGenOfSeeds prg convVec hNode s₀ s₁ α (fun _ => wOk)
    -- 2. Tampered higher-level `outCW`: valid level-0 weight `1`, invalid level-1/2 weights `2`
    let ksTamperOut := vidpfGenOfSeeds prg convVec hNode s₀ s₁ α ![wOk, wBad, wBad]
    -- 3. Partial level-0 query `[⟨0, fun _ => true⟩]` with divergent unqueried sibling
    let ((s0L, t0L), (_, t0R)) := prg.tree s₀
    let ((s1L, t1L), (_, t1R)) := prg.tree s₁
    let dpfCW0 : Cslib.Crypto.Protocols.MPC.DPFCW 4 := ⟨0, xor t0L t1L, !(xor t0R t1R)⟩
    let st0R := Cslib.Crypto.Protocols.MPC.dpfStep prg.tree ⟨s₀, false⟩ dpfCW0 true
    let st1R := Cslib.Crypto.Protocols.MPC.dpfStep prg.tree ⟨s₁, true⟩ dpfCW0 true
    let delta : Fin 1 → ZMod 7 := convVec (prg.outPad s0L) - convVec (prg.outPad s1L)
    let outCW0 := Cslib.Crypto.Protocols.MPC.dpfCWOut convVec
      ⟨prg.outPad st0R.seed, st0R.ctrl⟩ ⟨prg.outPad st1R.seed, st1R.ctrl⟩ (wOk - delta)
    let proofCW0 :=
      hNode ([true, st0R.ctrl]) (prg.outPad st0R.seed) (prg.proofPad st0R.seed) +
      hNode ([true, st1R.ctrl]) (prg.outPad st1R.seed) (prg.proofPad st1R.seed)
    let pubPartial0 : VIDPFPublicShare 4 3 (Fin 1 → ZMod 7) 4 :=
      ⟨fun i => if i = 0 then ⟨dpfCW0, outCW0, proofCW0⟩ else ksHonest.1.pub.levels i⟩
    let k2₀ : VIDPFKey 4 3 (Fin 1 → ZMod 7) 4 := ⟨s₀, pubPartial0⟩
    let k2₁ : VIDPFKey 4 3 (Fin 1 → ZMod 7) 4 := ⟨s₁, pubPartial0⟩
    let qsPartial0 : List (VIDPFQuery 3) := [⟨0, fun _ => true⟩]
    let outPartial0 :=
      vidpfEvalLevel prg convVec false k2₀ (fun _ => true) 0 +
      vidpfEvalLevel prg convVec true k2₁ (fun _ => true) 0
    -- 4. Partial depth-1 query `[⟨1, ![true, true, false]⟩]` omitting depth-1 sibling
    let st0Lvl0 := vidpfEvalNode prg false ksHonest.1 ![true, true, false] 0
    let st1Lvl0 := vidpfEvalNode prg true ksHonest.2 ![true, true, false] 0
    let ((_, t01L), (_, t01R)) := prg.tree st0Lvl0.seed
    let ((_, t11L), (_, t11R)) := prg.tree st1Lvl0.seed
    let dpfCW1 : Cslib.Crypto.Protocols.MPC.DPFCW 4 :=
      ⟨![false, true, false, false], xor t01L t11L, !(xor t01R t11R)⟩
    let st01L := Cslib.Crypto.Protocols.MPC.dpfStep prg.tree st0Lvl0 dpfCW1 false
    let st11L := Cslib.Crypto.Protocols.MPC.dpfStep prg.tree st1Lvl0 dpfCW1 false
    let st01R := Cslib.Crypto.Protocols.MPC.dpfStep prg.tree st0Lvl0 dpfCW1 true
    let st11R := Cslib.Crypto.Protocols.MPC.dpfStep prg.tree st1Lvl0 dpfCW1 true
    let delta1 : Fin 1 → ZMod 7 := convVec (prg.outPad st01L.seed) - convVec (prg.outPad st11L.seed)
    let outCW1 := Cslib.Crypto.Protocols.MPC.dpfCWOut convVec
      ⟨prg.outPad st01R.seed, st01R.ctrl⟩ ⟨prg.outPad st11R.seed, st11R.ctrl⟩ (wOk - delta1)
    let proofCW1 :=
      hNode ([true, true, st01R.ctrl]) (prg.outPad st01R.seed) (prg.proofPad st01R.seed) +
      hNode ([true, true, st11R.ctrl]) (prg.outPad st11R.seed) (prg.proofPad st11R.seed)
    let pubPartial1 : VIDPFPublicShare 4 3 (Fin 1 → ZMod 7) 4 :=
      ⟨fun i => if i = 1 then ⟨dpfCW1, outCW1, proofCW1⟩ else ksHonest.1.pub.levels i⟩
    let k3₀ : VIDPFKey 4 3 (Fin 1 → ZMod 7) 4 := ⟨s₀, pubPartial1⟩
    let k3₁ : VIDPFKey 4 3 (Fin 1 → ZMod 7) 4 := ⟨s₁, pubPartial1⟩
    let qsPartial1 : List (VIDPFQuery 3) := [⟨1, ![true, true, false]⟩]
    let outPartial1 :=
      vidpfEvalLevel prg convVec false k3₀ ![true, true, false] 1 +
      vidpfEvalLevel prg convVec true k3₁ ![true, true, false] 1
    -- 5. Equal-seed / zero-`proofCW` control-bit bypass (`s₀ = s₁, seedCW = 0, proofCW = 0`)
    let pubEqSeed : VIDPFPublicShare 4 3 (Fin 1 → ZMod 7) 4 :=
      ⟨fun i => if i = 0 then ⟨⟨0, true, true⟩, wBad, 0⟩ else ksHonest.1.pub.levels i⟩
    let k4₀ : VIDPFKey 4 3 (Fin 1 → ZMod 7) 4 := ⟨s₀, pubEqSeed⟩
    let k4₁ : VIDPFKey 4 3 (Fin 1 → ZMod 7) 4 := ⟨s₀, pubEqSeed⟩
    -- Positive checks across all levels 0..2
    ((∀ (x : Fin 3 → Bool) (k : Fin 3),
        vidpfEvalLevel prg convVec false ksHonest.1 x k +
          vidpfEvalLevel prg convVec true ksHonest.2 x k =
          if vidpfPrefixBits x k = vidpfPrefixBits α k then wOk else 0) ∧
      vidpfVerify prg hNode hProof ksHonest.1 ksHonest.2 (vidpfClosureQueries qs) = true ∧
      vidpfConservationShare prg convVec false ksHonest.1 qs =
        vidpfConservationShare prg convVec true ksHonest.2 qs ∧
      vidpfRootWeightShare prg convVec false ksHonest.1 +
        vidpfRootWeightShare prg convVec true ksHonest.2 = wOk) ∧
    -- Tampered higher-level `outCW`: fools closed verify + root weight, rejected by conservation
    (vidpfVerify prg hNode hProof ksTamperOut.1 ksTamperOut.2 (vidpfClosureQueries qs) = true ∧
      vidpfRootWeightShare prg convVec false ksTamperOut.1 +
        vidpfRootWeightShare prg convVec true ksTamperOut.2 = wOk ∧
      vidpfEvalLevel prg convVec false ksTamperOut.1 α 1 +
        vidpfEvalLevel prg convVec true ksTamperOut.2 α 1 = wBad ∧
      vidpfConservationShare prg convVec false ksTamperOut.1 qs ≠
        vidpfConservationShare prg convVec true ksTamperOut.2 qs) ∧
    -- Partial level-0 query: fools unclosed vidpfVerify + root weight, rejected by closure
    (vidpfVerify prg hNode hProof k2₀ k2₁ qsPartial0 = true ∧
      vidpfRootWeightShare prg convVec false k2₀ +
        vidpfRootWeightShare prg convVec true k2₁ = wOk ∧
      outPartial0 0 ≠ 0 ∧ outPartial0 0 ≠ 1 ∧
      vidpfVerify prg hNode hProof k2₀ k2₁ (vidpfClosureQueries qsPartial0) = false) ∧
    -- Partial depth-1 query: fools unclosed vidpfVerify + conservation + root weight, caught by
    -- closure
    (vidpfVerify prg hNode hProof k3₀ k3₁ qsPartial1 = true ∧
      vidpfRootWeightShare prg convVec false k3₀ +
        vidpfRootWeightShare prg convVec true k3₁ = wOk ∧
      vidpfConservationShare prg convVec false k3₀ qsPartial1 =
        vidpfConservationShare prg convVec true k3₁ qsPartial1 ∧
      outPartial1 0 ≠ 0 ∧ outPartial1 0 ≠ 1 ∧
      vidpfVerify prg hNode hProof k3₀ k3₁ (vidpfClosureQueries qsPartial1) = false) ∧
    -- Equal-seed / zero-`proofCW` control-bit bypass rejected by control-bit binding in
    -- `vidpfNodeProof`
    (vidpfVerify prg hNode hProof k4₀ k4₁ (vidpfClosureQueries qsPartial0) = false) := by
  decide

end CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire
