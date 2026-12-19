/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian

/-!
# Adversarial edge-case vectors: byte-string codecs

Kernel-checked adversarial edge-case theorems for `Cslib.Crypto` big-endian and little-endian
byte-string primitives (`i2osp`, `os2ip`, `byteBitsBE`, `natToFixedBytesBE`, `natToFixedBytesLE`,
and `fixedBytesToNatLE`), covering non-duplicated cases beyond the inline 0/1/2-byte checks in
`ByteString/BigEndian.lean` and `ByteString/LittleEndian.lean`:

* Leading-zero `os2ip` collisions and fixed-width `i2osp` width separation.
* Exact `i2osp` rejection thresholds at 3-, 4- (`u32`), and 8-byte (`u64`) boundaries.
* All-zero and all-`0xff` bit expansions and 4- and 8-byte little-endian extrema, plus zero-width
  little-endian collapse.
* Four-byte big-endian vs. little-endian confusion and single-bit LSB/MSB tamper checks.
* Direct kernel evaluation of silent modulo-`2 ^ (8 * k)` wraparound in `natToFixedBytesBE`
  (1/2/4/8 bytes) and `natToFixedBytesLE` (1/4/8 bytes).
-/

-- This test module exercises the exported byte-string API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdversarialVectors.ByteString

open Cslib.Crypto

/-! ### Non-canonical lengths & width boundaries -/

/-- Leading zero bytes create distinct byte strings that collapse to the same integer under `os2ip`,
and multi-zero byte strings decode to `0`. -/
theorem os2ip_leadingZero_collision :
    os2ip [0x00, 0x01] = os2ip [0x01] ∧
      ([0x00, 0x01] : List Byte) ≠ [0x01] ∧
      os2ip [0x00] = 0 ∧
      os2ip [0x00, 0x00, 0x00, 0x00] = 0 := by
  decide

/-- Fixed-width `i2osp` preserves width separation and encodes small values with leading zeros. -/
theorem i2osp_canonical_width_disjoint :
    i2osp 1 1 ≠ i2osp 2 1 ∧ i2osp 2 1 = some [0x00, 0x01] := by
  decide

/-- Three-byte `i2osp 3` accepts `256 ^ 3 - 1` and rejects `256 ^ 3`. -/
theorem i2osp_threeByte_oversized_rejected :
    i2osp 3 (256 ^ 3 - 1) = some [0xff, 0xff, 0xff] ∧ i2osp 3 (256 ^ 3) = none := by
  decide

/-- Four-byte (`u32`) `i2osp 4` encodes `0` and `2 ^ 32 - 1` and rejects `2 ^ 32`. -/
theorem i2osp_fourByte_u32_oversized_rejected :
    i2osp 4 0 = some [0x00, 0x00, 0x00, 0x00] ∧
      i2osp 4 (2 ^ 32 - 1) = some [0xff, 0xff, 0xff, 0xff] ∧
      i2osp 4 (2 ^ 32) = none := by
  decide

/-- Eight-byte (`u64`) `i2osp 8` accepts `2 ^ 64 - 1` and rejects `2 ^ 64`. -/
theorem i2osp_eightByte_u64_oversized_rejected :
    i2osp 8 (2 ^ 64 - 1) = some [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] ∧
      i2osp 8 (2 ^ 64) = none := by
  decide

/-! ### Zero / all-ones extrema & single-bit tamper -/

/-- Extreme single-byte values `0x00` and `0xff` expand to all-`false` and all-`true` bit words. -/
theorem allOnes_byteBitsBE_and_zero :
    byteBitsBE 0x00 = List.replicate 8 false ∧
      byteBitsBE 0xff = List.replicate 8 true := by
  decide

/-- All-zero and all-ones 4-byte (`u32`) and 8-byte (`u64`) little-endian words decode to `0`,
`2 ^ 32 - 1`, and `2 ^ 64 - 1`, while zero-width little-endian encoding collapses every value to
`0`. -/
theorem allZero_allOnes_littleEndian_u32_u64_and_zeroWidth :
    fixedBytesToNatLE (fun _ : Fin 4 => (0x00 : Byte)) = 0 ∧
      fixedBytesToNatLE (fun _ : Fin 4 => (0xff : Byte)) = 2 ^ 32 - 1 ∧
      fixedBytesToNatLE (fun _ : Fin 8 => (0x00 : Byte)) = 0 ∧
      fixedBytesToNatLE (fun _ : Fin 8 => (0xff : Byte)) = 2 ^ 64 - 1 ∧
      fixedBytesToNatLE (natToFixedBytesLE 0 0) = 0 ∧
      fixedBytesToNatLE (natToFixedBytesLE 0 42) = 0 := by
  decide

/-- Endianness confusion at `u32` width: `[0x01, 0x00, 0x00, 0x00]` decodes to `2 ^ 24` in
big-endian (`os2ip`) but encodes `1` in little-endian (`natToFixedBytesLE 4 1`). -/
theorem endianness_confusion_fourByte :
    os2ip [0x01, 0x00, 0x00, 0x00] = 2 ^ 24 ∧
      (natToFixedBytesLE 4 1).toList = [0x01, 0x00, 0x00, 0x00] ∧
      fixedBytesToNatLE (natToFixedBytesLE 4 1) = 1 := by
  decide

/-- Flipping either the LSB (`0x01`) or MSB (`0x80`) of a zero byte changes both its bit expansion
and its decoded big-endian value. -/
theorem singleBit_lsb_msb_tamper_be :
    os2ip [0x00, 0x01] = 1 ∧
      os2ip [0x80, 0x00] = 32768 ∧
      byteBitsBE 0x00 ≠ byteBitsBE 0x01 ∧
      byteBitsBE 0x00 ≠ byteBitsBE 0x80 := by
  decide

/-- Flipping either the least-significant bit or the most-significant bit of a 32-bit little-endian
word strictly alters `fixedBytesToNatLE`. -/
theorem singleBit_tamper_le_u32 :
    fixedBytesToNatLE (natToFixedBytesLE 4 0x12345678) ≠
        fixedBytesToNatLE (natToFixedBytesLE 4 0x12345679) ∧
      fixedBytesToNatLE (natToFixedBytesLE 4 0x12345678) ≠
        fixedBytesToNatLE (natToFixedBytesLE 4 0x92345678) := by
  decide

/-! ### Modular wraparound in total fixed-width encoders -/

/-- Direct kernel evaluation of silent modulo-`256 ^ k` wraparound in `natToFixedBytesBE` at
1-, 2-, 4-, and 8-byte boundaries. -/
theorem natToFixedBytesBE_silent_wraparound :
    (natToFixedBytesBE 1 256).toList = [0x00] ∧
      (natToFixedBytesBE 2 65536).toList = [0x00, 0x00] ∧
      (natToFixedBytesBE 4 (2 ^ 32)).toList = [0x00, 0x00, 0x00, 0x00] ∧
      (natToFixedBytesBE 8 (2 ^ 64)).toList = List.replicate 8 0x00 := by
  decide

/-- Direct kernel evaluation of silent modulo-`2 ^ (8 * k)` wraparound in `natToFixedBytesLE` at
byte (`k = 1`), `u32` (`k = 4`), and `u64` (`k = 8`) boundaries. -/
theorem natToFixedBytesLE_silent_wraparound_u8_u32_u64 :
    natToFixedBytesLE 1 256 = natToFixedBytesLE 1 0 ∧
      natToFixedBytesLE 4 (2 ^ 32) = natToFixedBytesLE 4 0 ∧
      natToFixedBytesLE 4 (2 ^ 32 + 7) = natToFixedBytesLE 4 7 ∧
      natToFixedBytesLE 8 (2 ^ 64) = natToFixedBytesLE 8 0 ∧
      natToFixedBytesLE 8 (2 ^ 64 + 0xdeadbeef) = natToFixedBytesLE 8 0xdeadbeef := by
  decide

end CslibFrontierTests.Crypto.AdversarialVectors.ByteString
