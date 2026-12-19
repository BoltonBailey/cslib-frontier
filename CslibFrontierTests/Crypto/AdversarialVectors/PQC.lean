/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Encoding
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Encoding
import CslibFrontier.Crypto.Primitives.SLHDSA.Address
import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits

/-!
# Adversarial edge-case vectors: FIPS 203 ML-KEM, FIPS 204 ML-DSA, and FIPS 205 SLH-DSA

Kernel-checked adversarial edge-case theorems for post-quantum wire codecs and address encodings,
covering non-duplicated cases beyond `MLKEM.lean`, `MLDSAFIPS204.lean`, `SLHDSAAddress.lean`, and
`Vectors/ProtocolsAndWire.lean`:

* **FIPS 203 ML-KEM:** all-`0xff` width-12 non-canonical coefficient (`4095`) rejected by
  `IsCanonical width12` yet colliding with `766` under raw `byteDecode`, and width-10 zero,
  single-bit tamper, and all-`0xff` (`1023`) raw-coefficient checks.
* **FIPS 204 ML-DSA:** kernel-checked `unpackHint` rejections across ML-DSA-44, ML-DSA-65, and
  ML-DSA-87 (truncated/oversized, non-monotone endpoints, over-limit weight, unsorted/duplicate
  indices, nonzero trailing padding), valid boundary hints (`0`, max index `255`, max weight `80`),
  and ML-DSA-44 `sigDecode` empty / `2419`-byte / `2421`-byte rejections.
* **FIPS 205 SLH-DSA:** `Address.WellFormed` nonzero-padding rejection across all six constrained
  address types, cross-type `toBits` domain separation, compressed-address `layer = 255`/`256`
  overflow collision and `tree = 2 ^ 64 - 1` upper bound, WOTS+ `Base2bInput` truncation and
  1-bit checksum shift (`479`), and per-word LSB tamper checks on `Address.toBits`.
-/

-- This test module exercises exported PQC codec APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdversarialVectors.PQC

open Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.MLDSA.FIPS204
open Cslib.Crypto.SLHDSA Cslib.Crypto.SLHDSA.WOTS

/-! ### FIPS 203 ML-KEM width-12 all-ones non-canonical & width-10 tamper -/

/-- All-`0xff` width-12 byte string whose raw 12-bit fields equal `4095 ≥ 3329`. -/
private def mlkemAllOnes12 : EncodedBytes width12 := fun _ => 0xff

/-- All-`0xff` width-12 bytes have raw field `4095`, fail `IsCanonical width12`, and reduce silently
to `4095 mod 3329 = 766` under `byteDecode`. -/
theorem mlkem_width12_allOnes_4095_rejected_and_collides :
    rawCoefficient width12 mlkemAllOnes12 0 = 4095 ∧
      ¬ IsCanonical width12 mlkemAllOnes12 ∧
      byteDecode width12 mlkemAllOnes12 0 = (766 : ZMod 3329) := by
  have hraw : rawCoefficient width12 mlkemAllOnes12 0 = 4095 := by decide +kernel
  refine ⟨hraw, ?_, ?_⟩
  · rw [isCanonical_width12_iff]
    intro h
    have h0 := h 0
    omega
  · rw [byteDecode, hraw]
    change (4095 : ZMod 3329) = 766
    decide

/-- ML-KEM width-10 ciphertext polynomial decoding maps all-`0x00` bytes to coefficient `0`,
all-`0xff` bytes to coefficient `1023`, and flipping bit 0 of byte 0 alters decoded coefficient `0`.
-/
theorem mlkem_width10_zero_allOnes_and_singleBit_tamper :
    let bZero : EncodedBytes width10 := fun _ => 0x00
    let bFlip : EncodedBytes width10 := fun r => if r.val = 0 then 0x01 else 0x00
    let bOnes : EncodedBytes width10 := fun _ => 0xff
    rawCoefficient width10 bZero 0 = 0 ∧
      rawCoefficient width10 bFlip 0 = 1 ∧
      rawCoefficient width10 bOnes 0 = 1023 := by
  decide +kernel

/-! ### FIPS 204 ML-DSA `HintBitUnpack` and `sigDecode` adversarial parsing -/

/-- ML-DSA-44 `unpackHint` (exact wire length `80 + 4 = 84` bytes) rejects empty, 1-byte truncated
(`83` bytes), and 1-byte oversized (`85` bytes) inputs. -/
theorem mldsa44_unpackHint_length_boundaries_rejected :
    unpackHint .mlDSA44 [] = none ∧
      unpackHint .mlDSA44 (List.replicate 83 0) = none ∧
      unpackHint .mlDSA44 (List.replicate 85 0) = none := by
  decide

/-- ML-DSA-44 `unpackHint` rejects non-monotone row endpoints (`end[0] = 2 > end[1] = 1`) and
endpoints exceeding `ω = 80` (`81` and `255`). -/
theorem mldsa44_unpackHint_nonMonotone_and_overLimit_rejected :
    let nonMono : List Byte := [0x01, 0x02] ++ List.replicate 78 0 ++ [2, 1, 1, 1]
    let over81 : List Byte := List.replicate 80 0 ++ [0, 0, 0, 81]
    let over255 : List Byte := List.replicate 80 0 ++ [0, 0, 0, 255]
    unpackHint .mlDSA44 nonMono = none ∧
      unpackHint .mlDSA44 over81 = none ∧
      unpackHint .mlDSA44 over255 = none := by
  decide

/-- ML-DSA-44 `unpackHint` rejects unsorted (`[10, 5]`) and duplicate (`[5, 5]`) hint indices within
a polynomial row. -/
theorem mldsa44_unpackHint_unsorted_and_duplicate_rejected :
    let unsorted : List Byte := [10, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2]
    let dup : List Byte := [5, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2]
    unpackHint .mlDSA44 unsorted = none ∧
      unpackHint .mlDSA44 dup = none := by
  decide

/-- ML-DSA-44 signature-malleability defense: any nonzero padding byte in the unused slots after
`end[k]` is rejected by `unpackHint`. -/
theorem mldsa44_unpackHint_nonzero_padding_rejected :
    let padAfterEmpty : List Byte := [0x01] ++ List.replicate 79 0 ++ [0, 0, 0, 0]
    let padAfterOne : List Byte := [0x07, 0x01] ++ List.replicate 78 0 ++ [1, 1, 1, 1]
    unpackHint .mlDSA44 padAfterEmpty = none ∧
      unpackHint .mlDSA44 padAfterOne = none := by
  decide

/-- Valid ML-DSA-44 `unpackHint` edge cases: all-zero empty hint, single hint at max index `255`
(`0xff`), and exact maximum weight `ω = 80` strictly increasing indices `0..79` are all accepted. -/
theorem mldsa44_unpackHint_valid_edges_accepted :
    let single255 : List Byte := [0xff] ++ List.replicate 79 0 ++ [1, 1, 1, 1]
    let maxWeight80 : List Byte :=
      ((List.range 80).map fun i => (⟨i % 256, Nat.mod_lt _ (by decide)⟩ : Byte)) ++
        [80, 80, 80, 80]
    (unpackHint .mlDSA44 (List.replicate 84 0)).isSome = true ∧
      (unpackHint .mlDSA44 single255).isSome = true ∧
      (unpackHint .mlDSA44 maxWeight80).isSome = true := by
  decide

/-- ML-DSA-44 `sigDecode` rejects empty, 1-byte truncated (`2419`), and 1-byte oversized (`2421`)
signature byte lists (exact ML-DSA-44 length is `2420`). -/
theorem mldsa44_sigDecode_length_rejected :
    sigDecode .mlDSA44 [] = none ∧
      (∀ bs : List Byte, bs.length = 2419 → sigDecode .mlDSA44 bs = none) ∧
      (∀ bs : List Byte, bs.length = 2421 → sigDecode .mlDSA44 bs = none) := by
  refine ⟨by decide, fun bs hbs => ?_, fun bs hbs => ?_⟩
  · simp [sigDecode, digestBytes, hintLimit, Level.params, MLDSA.Params.mldsa44, hbs]
  · simp [sigDecode, digestBytes, hintLimit, Level.params, MLDSA.Params.mldsa44, hbs]

/-- ML-DSA-65 (`ω = 55, k = 6`, exact length `61`) and ML-DSA-87 (`ω = 75, k = 8`, exact length
`83`) `unpackHint` reject truncated, oversized, over-limit, and nonzero-padding hint arrays while
accepting empty all-zero hints. -/
theorem mldsa65_mldsa87_unpackHint_boundaries :
    let over65 : List Byte := List.replicate 55 0 ++ [0, 0, 0, 0, 0, 56]
    let pad65 : List Byte := [0x01] ++ List.replicate 54 0 ++ List.replicate 6 0
    let over87 : List Byte := List.replicate 75 0 ++ [0, 0, 0, 0, 0, 0, 0, 76]
    let pad87 : List Byte := [0x01] ++ List.replicate 74 0 ++ List.replicate 8 0
    (unpackHint .mlDSA65 (List.replicate 61 0)).isSome = true ∧
      unpackHint .mlDSA65 (List.replicate 60 0) = none ∧
      unpackHint .mlDSA65 (List.replicate 62 0) = none ∧
      unpackHint .mlDSA65 over65 = none ∧
      unpackHint .mlDSA65 pad65 = none ∧
      (unpackHint .mlDSA87 (List.replicate 83 0)).isSome = true ∧
      unpackHint .mlDSA87 (List.replicate 82 0) = none ∧
      unpackHint .mlDSA87 (List.replicate 84 0) = none ∧
      unpackHint .mlDSA87 over87 = none ∧
      unpackHint .mlDSA87 pad87 = none := by
  decide

/-! ### FIPS 205 SLH-DSA address well-formedness, layer overflow, and WOTS+ boundaries -/

/-- `Address.WellFormed` rejects nonzero padding/fixed words across all six constrained FIPS 205
address types (`wotsPK`, `tree`, `forsTree`, `forsRoots`, `wotsPRF`, `forsPRF`). -/
theorem slhdsa_address_malformed_padding_allTypes_rejected :
    ¬ ({ Address.wotsPK 0 0 0 with word7 := 1 }).WellFormed ∧
      ¬ ({ Address.tree 0 0 0 0 with word5 := 1 }).WellFormed ∧
      ¬ ({ Address.forsTree 0 0 0 0 with layerAddress := 1 }).WellFormed ∧
      ¬ ({ Address.forsRoots 0 0 with layerAddress := 1 }).WellFormed ∧
      ¬ ({ Address.forsRoots 0 0 with word6 := 1 }).WellFormed ∧
      ¬ ({ Address.wotsPRF 0 0 0 0 with word7 := 1 }).WellFormed ∧
      ¬ ({ Address.forsPRF 0 0 0 with layerAddress := 1 }).WellFormed ∧
      ¬ ({ Address.forsPRF 0 0 0 with word6 := 1 }).WellFormed := by
  decide

/-- Distinct FIPS 205 address types produce distinct canonical 256-bit `Address.toBits` encodings
even when all payload words are zero. -/
theorem slhdsa_address_crossType_domainSeparation :
    (Address.wotsHash 0 0 0 0 0).toBits ≠ (Address.wotsPK 0 0 0).toBits ∧
      (Address.tree 0 0 0 0).toBits ≠ (Address.forsTree 0 0 0 0).toBits ∧
      (Address.wotsPRF 0 0 0 0).toBits ≠ (Address.forsPRF 0 0 0).toBits := by
  decide +kernel

/-- Compressed SHA2 address layer-overflow collision and tree upper bound: `layer = 255` and
`tree = 2 ^ 64 - 1` satisfy `FitsCompressed`, while `layer = 256` fails `FitsCompressed` and
silently collides with `layer = 0` in `toCompressedBits`. -/
theorem slhdsa_compressedAddress_layerOverflow_and_treeMax :
    let layer255 : AddressWord := ⟨255, by decide⟩
    let layer256 : AddressWord := ⟨256, by decide⟩
    let treeMax : TreeAddress := ⟨2 ^ 64 - 1, by decide⟩
    (Address.wotsHash layer255 0 0 0 0).FitsCompressed ∧
      ¬ (Address.wotsHash layer256 0 0 0 0).FitsCompressed ∧
      (Address.wotsHash layer256 0 0 0 0).toCompressedBits =
        (Address.wotsHash 0 0 0 0 0).toCompressedBits ∧
      (Address.wotsHash 0 treeMax 0 0 0).FitsCompressed := by
  decide +kernel

/-- WOTS+ `Base2bInput` truncation rejections (`[]` for 1 nibble, `[0x0f]` for 3 nibbles) and
single-bit message tamper dropping the all-zero checksum from `480` to `479`. -/
theorem slhdsa_wots_base2b_truncation_and_checksum_tamper :
    let oneBitMsg : Message .bytes16 := fun i => if i.val = 0 then 0x01 else 0x00
    ¬ Base2bInput [] 4 1 ∧
      ¬ Base2bInput [0x0f] 4 3 ∧
      checksum oneBitMsg = 479 := by
  decide +kernel

/-- Flipping the LSB of any canonical SLH-DSA address word (`layer`, `tree`, `keyPair`, `chain`,
or `hash`) changes the 256-bit `Address.toBits` encoding. -/
theorem slhdsa_address_singleBit_word_tamper :
    let base := Address.wotsHash 0 0 0 0 0
    (Address.wotsHash 1 0 0 0 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 1 0 0 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 0 1 0 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 0 0 1 0).toBits ≠ base.toBits ∧
      (Address.wotsHash 0 0 0 0 1).toBits ≠ base.toBits := by
  decide +kernel

end CslibFrontierTests.Crypto.AdversarialVectors.PQC
