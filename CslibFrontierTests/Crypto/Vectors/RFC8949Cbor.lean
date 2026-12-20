/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.IoT.CBOR

/-!
# Official RFC 8949 Appendix A Deterministic CBOR Test Vectors

Kernel-verified (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`) conformance test
suite exercising the canonical deterministic CBOR encoders in
`CslibFrontier.Crypto.Protocols.IoT.CBOR` (`cborHead`, `cborNull`, `cborUInt`, `cborBstr`,
`cborTstrBytes`, `cborOptBstr`, `cborArray`, `cborBstrBytes`) directly without local redefinitions.

This suite complements `CslibFrontierTests.Crypto.EDHOCGroupOSCORE` with zero overlap:
`EDHOCGroupOSCORE.lean` checks RFC 8613 OSCORE `info` arrays, RFC 10021 Group OSCORE key/nonce
derivations, and RFC 9528 EDHOC key schedules rather than standalone RFC 8949 Appendix A CBOR test
vectors.

* **Official published RFC 8949 Appendix A vectors (locator not verified):**
  - Unsigned integers (major type 0, `cborUInt`): `0`, `1`, `10`, `23`, `24`, `25`, `100`, `1000`,
    and `1000000`.
  - Simple value `null` (`cborNull` / `cborHead 7 22`): `0xf6`.
  - Byte strings (major type 2, `cborBstr` / `cborBstrBytes`): `h''` (`0x40`) and `h'01020304'`
    (`0x4401020304`).
  - Text strings (major type 3, `cborTstrBytes`): `""`, `"a"`, `"IETF"`, `"\"\\"`, and multi-byte
    UTF-8 vectors `"ü"` (`U+00FC`), `"水"` (`U+6C34`), and `"𐅑"` (`U+10151`).
  - Definite-length arrays (major type 4, `cborArray`): `[]`, `[1, 2, 3]`, nested
    `[1, [2, 3], [4, 5]]`, and the 25-element array `[1, 2, ..., 25]`.
* **Spec-derived deterministic CBOR boundary, overflow, and prefix-free witnesses (RFC 8949
  Sections 3 and 4.2, locator not verified):**
  - Exact 1/2/4-byte argument width boundaries (`255`, `256`, `65535`, `65536`, `0xffffffff`) and
    32-bit overflow rejection (`256 ^ 4`, `256 ^ 4 + 1`) across all eight major types `Fin 8`.
  - Nullable byte-string separation (`cborOptBstr none` vs. `cborOptBstr (some [])`), 23/24-byte
    and 255/256-byte byte-string and text-string width transitions, mixed-type and 23/24-element
    arrays, the full `8 × 7` major-type width-transition matrix for `cborHead`, non-canonical
    overlong-encoding separation, and concrete prefix-free concatenation collision-resistance
    witnesses.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC8949Cbor

open Cslib.Crypto Cslib.Crypto.Protocols.IoT

/-! ### 1. Official RFC 8949 Appendix A unsigned integers & 32-bit overflow boundaries -/

/-- Official RFC 8949 Appendix A (locator not verified) deterministic CBOR unsigned integer
vectors (`0`, `1`, `10`, `23`, `24`, `25`, `100`, `1000`, `1000000`) verified against `cborUInt`. -/
theorem rfc8949_appA_uint_vectors :
    cborUInt 0 = some [0x00] ∧
    cborUInt 1 = some [0x01] ∧
    cborUInt 10 = some [0x0a] ∧
    cborUInt 23 = some [0x17] ∧
    cborUInt 24 = some [0x18, 0x18] ∧
    cborUInt 25 = some [0x18, 0x19] ∧
    cborUInt 100 = some [0x18, 0x64] ∧
    cborUInt 1000 = some [0x19, 0x03, 0xe8] ∧
    cborUInt 1000000 = some [0x1a, 0x00, 0x0f, 0x42, 0x40] := by
  decide +kernel

/-- Spec-derived unsigned integer width boundaries (`255`, `256`, `65535`, `65536`, `0xffffffff`)
and exact 32-bit overflow rejection (`256 ^ 4`, `256 ^ 4 + 1`) across all eight major types. -/
theorem rfc8949_uint_boundaries_and_overflow :
    cborUInt 255 = some [0x18, 0xff] ∧
    cborUInt 256 = some [0x19, 0x01, 0x00] ∧
    cborUInt 65535 = some [0x19, 0xff, 0xff] ∧
    cborUInt 65536 = some [0x1a, 0x00, 0x01, 0x00, 0x00] ∧
    cborUInt 0xffffffff = some [0x1a, 0xff, 0xff, 0xff, 0xff] ∧
    cborUInt (256 ^ 4) = none ∧
    cborUInt (256 ^ 4 + 1) = none ∧
    cborHead 0 (256 ^ 4) = none ∧
    cborHead 1 (256 ^ 4) = none ∧
    cborHead 2 (256 ^ 4) = none ∧
    cborHead 3 (256 ^ 4) = none ∧
    cborHead 4 (256 ^ 4) = none ∧
    cborHead 5 (256 ^ 4) = none ∧
    cborHead 6 (256 ^ 4) = none ∧
    cborHead 7 (256 ^ 4) = none := by
  decide +kernel

/-! ### 2. Simple value `null` and nullable byte strings (`cborNull`, `cborOptBstr`) -/

/-- Official RFC 8949 Appendix A (locator not verified) `null` encoding (`0xf6`) and spec-derived
nullable byte-string separation between `none` (`null`) and `some []` (`h''`). -/
theorem rfc8949_null_and_optBstr_vectors :
    cborNull = [0xf6] ∧
    cborHead 7 22 = some [0xf6] ∧
    cborOptBstr none = some [0xf6] ∧
    cborOptBstr (some []) = some [0x40] ∧
    cborOptBstr (some [0x01, 0x02, 0x03, 0x04]) = some [0x44, 0x01, 0x02, 0x03, 0x04] ∧
    cborOptBstr none ≠ cborOptBstr (some []) := by
  decide +kernel

/-! ### 3. Official RFC 8949 Appendix A byte strings & width transitions (`cborBstr`) -/

private def bstr23 : List Byte := List.replicate 23 0xaa
private def bstr24 : List Byte := List.replicate 24 0xaa
private def bstr255 : List Byte := List.replicate 255 0x55
private def bstr256 : List Byte := List.replicate 256 0x55

/-- Official RFC 8949 Appendix A (locator not verified) byte strings (`h''`, `h'01020304'`),
spec-derived 23/24-byte and 255/256-byte header width transitions, and `cborBstrBytes` total
wrapper agreement. -/
theorem rfc8949_appA_bstr_and_width_transitions :
    cborBstr [] = some [0x40] ∧
    cborBstrBytes [] = [0x40] ∧
    cborBstr [0x01, 0x02, 0x03, 0x04] = some [0x44, 0x01, 0x02, 0x03, 0x04] ∧
    cborBstrBytes [0x01, 0x02, 0x03, 0x04] = [0x44, 0x01, 0x02, 0x03, 0x04] ∧
    cborBstr bstr23 = some (0x57 :: bstr23) ∧
    cborBstrBytes bstr23 = 0x57 :: bstr23 ∧
    cborBstr bstr24 = some (0x58 :: 0x18 :: bstr24) ∧
    cborBstrBytes bstr24 = 0x58 :: 0x18 :: bstr24 ∧
    cborBstr bstr255 = some (0x58 :: 0xff :: bstr255) ∧
    cborBstrBytes bstr255 = 0x58 :: 0xff :: bstr255 ∧
    cborBstr bstr256 = some (0x59 :: 0x01 :: 0x00 :: bstr256) ∧
    cborBstrBytes bstr256 = 0x59 :: 0x01 :: 0x00 :: bstr256 := by
  decide +kernel

/-! ### 4. Official RFC 8949 Appendix A text strings (`cborTstrBytes`) -/

private def tstr23 : List Byte := List.replicate 23 0x61
private def tstr24 : List Byte := List.replicate 24 0x61

/-- Official RFC 8949 Appendix A (locator not verified) ASCII and multi-byte UTF-8 text strings
(`""`, `"a"`, `"IETF"`, `"\"\\"`, `"ü"`, `"水"`, `"𐅑"`), plus 23/24-byte text-string header
width transition and byte-string vs. text-string major-type separation. -/
theorem rfc8949_appA_tstr_vectors :
    cborTstrBytes [] = some [0x60] ∧
    cborTstrBytes [0x61] = some [0x61, 0x61] ∧
    cborTstrBytes [0x49, 0x45, 0x54, 0x46] = some [0x64, 0x49, 0x45, 0x54, 0x46] ∧
    cborTstrBytes [0x22, 0x5c] = some [0x62, 0x22, 0x5c] ∧
    -- UTF-8 "ü" (U+00FC = c3 bc)
    cborTstrBytes [0xc3, 0xbc] = some [0x62, 0xc3, 0xbc] ∧
    -- UTF-8 "水" (U+6C34 = e6 b0 b4)
    cborTstrBytes [0xe6, 0xb0, 0xb4] = some [0x63, 0xe6, 0xb0, 0xb4] ∧
    -- UTF-8 "𐅑" (U+10151 = f0 90 85 91)
    cborTstrBytes [0xf0, 0x90, 0x85, 0x91] = some [0x64, 0xf0, 0x90, 0x85, 0x91] ∧
    -- 23-byte vs 24-byte width transition
    cborTstrBytes tstr23 = some (0x77 :: tstr23) ∧
    cborTstrBytes tstr24 = some (0x78 :: 0x18 :: tstr24) ∧
    -- Identical payload octets stay disjoint across major types 2 and 3
    cborBstr [0x49, 0x45, 0x54, 0x46] ≠ cborTstrBytes [0x49, 0x45, 0x54, 0x46] := by
  decide +kernel

/-! ### 5. Official RFC 8949 Appendix A definite-length arrays (`cborArray`) -/

private def encUIntItem (n : ℕ) : List Byte :=
  (cborUInt n).getD []

private def array1To25Items : List (List Byte) :=
  (List.range 25).map fun i => encUIntItem (i + 1)

private def array1To25Expected : List Byte :=
  [0x98, 0x19,
   0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10,
   0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x18, 0x18, 0x19]

/-- Official RFC 8949 Appendix A (locator not verified) definite-length arrays (`[]`, `[1, 2, 3]`,
nested `[1, [2, 3], [4, 5]]`, and 25-element `[1, ..., 25]`), plus spec-derived mixed-type array
`[1, h'0102', "IETF", null]` and 23/24-element array header width transition. -/
theorem rfc8949_appA_array_vectors :
    let arr23 := (cborArray [encUIntItem 2, encUIntItem 3]).getD []
    let arr45 := (cborArray [encUIntItem 4, encUIntItem 5]).getD []
    let mixed := [encUIntItem 1, cborBstrBytes [0x01, 0x02],
      (cborTstrBytes [0x49, 0x45, 0x54, 0x46]).getD [], cborNull]
    cborArray [] = some [0x80] ∧
    cborArray [encUIntItem 1, encUIntItem 2, encUIntItem 3] = some [0x83, 0x01, 0x02, 0x03] ∧
    cborArray [encUIntItem 1, arr23, arr45] =
      some [0x83, 0x01, 0x82, 0x02, 0x03, 0x82, 0x04, 0x05] ∧
    cborArray mixed =
      some [0x84, 0x01, 0x42, 0x01, 0x02, 0x64, 0x49, 0x45, 0x54, 0x46, 0xf6] ∧
    cborArray array1To25Items = some array1To25Expected ∧
    cborArray (List.replicate 23 [0x00]) = some (0x97 :: List.replicate 23 0x00) ∧
    cborArray (List.replicate 24 [0x00]) = some (0x98 :: 0x18 :: List.replicate 24 0x00) := by
  decide +kernel

/-! ### 6. Full major-type (`0..7`) × width-boundary (`0..65536`) transition matrix -/

private def headRowOk (m : Fin 8) : Bool :=
  let base := m.val * 32
  (cborHead m 0 == some [⟨base, by omega⟩]) &&
  (cborHead m 23 == some [⟨base + 23, by omega⟩]) &&
  (cborHead m 24 == some [⟨base + 24, by omega⟩, 0x18]) &&
  (cborHead m 255 == some [⟨base + 24, by omega⟩, 0xff]) &&
  (cborHead m 256 == some [⟨base + 25, by omega⟩, 0x01, 0x00]) &&
  (cborHead m 65535 == some [⟨base + 25, by omega⟩, 0xff, 0xff]) &&
  (cborHead m 65536 == some [⟨base + 26, by omega⟩, 0x00, 0x01, 0x00, 0x00])

/-- Spec-derived `8 × 7` deterministic CBOR header matrix verifying `cborHead` across all eight
major types `0..7` at every inline / 1-byte / 2-byte / 4-byte boundary (`0`, `23`, `24`, `255`,
`256`, `65535`, `65536`). -/
theorem rfc8949_major_type_width_matrix :
    headRowOk 0 = true ∧
    headRowOk 1 = true ∧
    headRowOk 2 = true ∧
    headRowOk 3 = true ∧
    headRowOk 4 = true ∧
    headRowOk 5 = true ∧
    headRowOk 6 = true ∧
    headRowOk 7 = true := by
  decide +kernel

/-! ### 7. Prefix-free concatenation separation & non-canonical encoding witnesses -/

/-- Spec-derived negative separation witnesses:
* Distinct byte-string and text-string partitions cannot collide under concatenation.
* Deterministic `cborUInt` never emits non-canonical overlong 1-, 2-, or 4-byte arguments
  (RFC 8949 Section 4.2.1, locator not verified).
* Distinct major types sharing the same argument value emit disjoint encodings. -/
theorem rfc8949_prefix_free_and_canonical_separation :
    -- Byte-string concatenation boundary separation
    cborBstrBytes [0x01] ++ cborBstrBytes [0x02, 0x03] ≠
      cborBstrBytes [0x01, 0x02] ++ cborBstrBytes [0x03] ∧
    cborBstrBytes [] ++ cborBstrBytes [0x01] ≠
      cborBstrBytes [0x01] ++ cborBstrBytes [] ∧
    -- Text-string concatenation boundary separation
    (cborTstrBytes [0x61]).getD [] ++ (cborTstrBytes [0x62, 0x63]).getD [] ≠
      (cborTstrBytes [0x61, 0x62]).getD [] ++ (cborTstrBytes [0x63]).getD [] ∧
    -- Non-canonical overlong argument rejection (preferred shortest encoding)
    cborUInt 0 ≠ some [0x18, 0x00] ∧
    cborUInt 23 ≠ some [0x18, 0x17] ∧
    cborUInt 24 ≠ some [0x19, 0x00, 0x18] ∧
    cborUInt 255 ≠ some [0x19, 0x00, 0xff] ∧
    cborUInt 65535 ≠ some [0x1a, 0x00, 0x00, 0xff, 0xff] ∧
    -- Cross-major-type separation on identical argument values
    cborUInt 0 ≠ cborBstr [] ∧
    cborBstr [] ≠ cborTstrBytes [] ∧
    cborTstrBytes [] ≠ cborArray [] ∧
    cborHead 0 22 ≠ cborHead 7 22 := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.RFC8949Cbor
