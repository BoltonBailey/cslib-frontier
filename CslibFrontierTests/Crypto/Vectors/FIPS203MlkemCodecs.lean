/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.MLKEM.Encoding
import CslibFrontier.Crypto.Computational.SIS.MLKEM.Native
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.Hash.Keccak

/-!
# NIST FIPS 203 ML-KEM codecs, centered-binomial sampling, and native K-PKE test vectors

Pure-kernel conformance suite (`decide` / `decide +kernel`, zero `native_decide`, zero `#guard`,
zero `sorry`, default `maxHeartbeats`) exercising the canonical ML-KEM definitions in
`CslibFrontier.Crypto.Computational.SIS.MLKEM.{Compress,Encoding,Native}` ([NISTFIPS203]) directly,
with zero local redefinitions:

1. **FIPS 203 Section 4.2.1 Algorithms 5–6 (`byteEncode`, `byteDecode`, `rawCoefficient`,
   `byteEncodeVector`, `byteDecodeVector`, and Section 7.2 Eq. (7.1) `IsCanonical`):**
   - Full 256-coefficient bit-packing and unpacking vectors for `width10` (320 bytes, 4-coefficient
     to 5-byte straddling), `width11` (352 bytes, 8-coefficient to 11-byte straddling), and
     `width12` (384 bytes, 2-coefficient to 3-byte straddling at `q = 3329`), verifying exact
     packed bytes, multi-byte boundary bit straddling, and exact `byteDecode` recovery.
   - Row-major `k = 2` vector codecs `byteEncodeVector` / `byteDecodeVector` for `width10`
     (640 bytes, ML-KEM-512 ciphertext vector width) and `width12` (768 bytes, ML-KEM-512 key
     vector width) with distinct rows so row-order transposition is detected.
   - Width-12 canonicality (`IsCanonical width12`): accepts `3328 = q - 1` at even and odd
     positions (including index `255`), while rejecting `3329 = q` at both even (`i = 0`) and odd
     (`i = 1`, high-nibble straddling) positions and rejecting `4095 = 2^12 - 1` at `i = 255`
     (verifying reduction to `766 = 4095 mod 3329` and changed re-encoded bytes).
2. **FIPS 203 Section 4.2.2 Algorithm 8 (`SamplePolyCBD_η` via `cbdValue`, `cbdResidues`,
   `cbdVecResidues`):**
   - Exhaustive `η = 2` signed `cbdValue` table over all 16 4-bit inputs (`{-2, -1, 0, 1, 2}`) and
     exact `η = 3` boundary vectors (`{-3, -2, -1, 0, 1, 2, 3}`).
   - `cbdResidues` modulo `q = 3329` (verifying `-1 ≡ 3328`, `-2 ≡ 3327`, `-3 ≡ 3326`, plus
     short-input `false`-padding), and `cbdVecResidues` for `k = 2, η = 3` (ML-KEM-512 rank/width)
     and `k = 3, η = 2` (ML-KEM-768 rank/width).
3. **FIPS 203 `messageResidues`, `compressResidues`/`decompressResidues`, and Native Residue K-PKE
   (Section 5 Algorithms 13–15 via `publicKeyResidues`, `encryptResidues`, `decryptResidues`):**
   - `messageResidues` at `q = 3329` (`false ↦ 0`, `true ↦ 1665`, short-word padding, overlong
     truncation) and `compressResidues`/`decompressResidues` across `d ∈ {1, 4, 5, 10, 11}`.
   - End-to-end `q = 3329` K-PKE instance (`k = 2, n = 8, η₁ = 3, η₂ = 2, d_u = 10, d_v = 4`)
     driving `cbdVecResidues` / `cbdResidues` -> `publicKeyResidues` -> `encryptResidues` ->
     `decryptResidues`, verifying exact recovery for a message and its bitwise complement,
     wrong-secret-key decryption failure, and single-coefficient `c₁` and `c₂` tamper rejection.

## Complementarity with existing tests

This module has zero overlap with existing tests on `main`:
* `CslibFrontierTests.Crypto.MLKEM` checks `byteEncode`, `byteDecode`, and `IsCanonical` only via
  interpreter `#guard` (zero kernel proofs), omits `width11` and `byteEncodeVector`/
  `byteDecodeVector`, and exercises K-PKE only via typed `encrypt`/`decrypt` on a toy
  `n = 2, q = 17, k = 1` fixture (without `cbdValue`/`cbdResidues`/`cbdVecResidues` or
  `publicKeyResidues`/`encryptResidues`/`decryptResidues`).
* `CslibFrontierTests.Crypto.Vectors.ProtocolsAndWire` checks only scalar `compress`/`decompress`
  boundaries at `q = 3329` for `d ∈ {4, 5, 10, 11}` and does not test `byteEncode`, `byteDecode`,
  `byteEncodeVector`, `byteDecodeVector`, `IsCanonical`, `SamplePolyCBD_η`, or residue-list K-PKE.

## Vector provenance

All official FIPS 203 parameters (`q = 3329`, `d ∈ {1, 4, 5, 10, 11, 12}`, `η ∈ {2, 3}`,
`k ∈ {2, 3}`) come from [NISTFIPS203]. All concrete codec, CBD, compression, and K-PKE vector
outputs are spec-derived from [NISTFIPS203] and were independently cross-checked bit-for-bit
against a standalone Python FIPS 203 reference implementation before kernel verification.
-/

-- This test module verifies concrete ML-KEM codec and K-PKE vectors and exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.FIPS203MlkemCodecs

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM

/-! ### Proved-equivalent fast GMP-`Nat` kernel evaluators for `byteEncode` / `rawCoefficient` -/

private theorem ofListExact_apply {n : ℕ} (bs : List Byte) (hlen : bs.length = n) (i : Fin n) :
    FixedBytes.ofListExact bs hlen i = bs[i.val]'(by omega) := by
  have hi : i.val < bs.length := by omega
  have h := congrArg (fun l => l[i.val]?) (FixedBytes.toList_ofListExact bs hlen)
  simp only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    List.getElem?_eq_getElem hi, Option.some.injEq] at h
  exact h

private theorem testBit_bytesToNatLE (bs : List Byte) (k : ℕ) :
    (bytesToNatLE bs).testBit k = (bs.getD (k / 8) 0).val.testBit (k % 8) := by
  induction bs generalizing k with
  | nil => simp only [bytesToNatLE_nil, Nat.zero_testBit, List.getD_nil, Fin.val_zero]
  | cons b bs ih =>
    rw [bytesToNatLE_cons]
    have h256 : (256 : ℕ) = 2 ^ 8 := by decide
    rw [h256, Nat.add_comm, Nat.testBit_two_pow_mul_add _ b.isLt]
    by_cases hk : k < 8
    · rw [ite_eq_left hk, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      rfl
    · rw [ite_eq_right hk, ih]
      have hdiv : k / 8 = (k - 8) / 8 + 1 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      rw [hdiv, hmod]
      rfl

private theorem rawCoefficient_ofListExact (d : CodecWidth) (bs : List Byte)
    (hlen : bs.length = 32 * d.val) (i : Fin 256) :
    rawCoefficient d (FixedBytes.ofListExact bs hlen) i =
      (bytesToNatLE bs >>> (i.val * d.val)) % 2 ^ d.val := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < d.val
  · have ha : i.val * d.val + b < (32 * d.val) * 8 := by
      have hmul : (i.val + 1) * d.val ≤ 256 * d.val := Nat.mul_le_mul_right d.val i.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hlt : (i.val * d.val + b) / 8 < bs.length := by omega
    rw [rawCoefficient, BitString.readPackedField, Nat.testBit_ofBits_lt _ _ hb,
      BitString.readPackedBit_eq_word _ ha, Nat.testBit_mod_two_pow,
      decide_eq_true hb, Bool.true_and, Nat.testBit_shiftRight, testBit_bytesToNatLE,
      ofListExact_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  · rw [rawCoefficient, BitString.readPackedField, Nat.testBit_ofBits_ge _ _ (by omega),
      Nat.testBit_mod_two_pow, decide_eq_false hb, Bool.false_and]

/-- Tail-recursive little-endian packing of `n` width-`d` coefficients into one GMP `Nat`. -/
private def packCoeffsNatAux (d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => packCoeffsNatAux d f n ((acc <<< d) + f n)

private theorem testBit_packCoeffsNatAux {d : ℕ} (hd : 0 < d) (f : ℕ → ℕ) :
    ∀ (n acc k : ℕ), (∀ i < n, f i < 2 ^ d) →
      (packCoeffsNatAux d f n acc).testBit k =
        if k < n * d then (f (k / d)).testBit (k % d) else acc.testBit (k - n * d)
  | 0, acc, k, _ => by simp [packCoeffsNatAux]
  | n + 1, acc, k, hbound => by
    rw [packCoeffsNatAux, testBit_packCoeffsNatAux hd f n _ k (fun i hi => hbound i (by omega))]
    by_cases hkn : k < n * d
    · have hkn1 : k < (n + 1) * d := by nlinarith
      rw [ite_eq_left hkn, ite_eq_left hkn1]
    · rw [ite_eq_right hkn]
      have hshift : (acc <<< d) + f n = 2 ^ d * acc + f n := by
        rw [Nat.shiftLeft_eq, Nat.mul_comm acc]
      rw [hshift, Nat.testBit_two_pow_mul_add _ (hbound n (by omega))]
      by_cases hkd : k - n * d < d
      · have hkn1 : k < (n + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hk' : k = d * n + (k - n * d) := by rw [Nat.mul_comm]; omega
        have hdiv : k / d = n := by
          conv_lhs => rw [hk']
          rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hkd, Nat.add_zero]
        have hmod : k % d = k - n * d := by
          conv_lhs => rw [hk']
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkd]
        rw [ite_eq_left hkd, ite_eq_left hkn1, hdiv, hmod]
      · have hkn1 : ¬ k < (n + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hsub : k - n * d - d = k - (n + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [ite_eq_right hkd, ite_eq_right hkn1, hsub]

private theorem byteEncode_and_decode_of_pack {d : CodecWidth} {F : Coefficients d} {f : ℕ → ℕ}
    {bs : List Byte} (hlen : bs.length = 32 * d.val)
    (hF : F = fun i => (f i.val : ZMod (codecModulus d)))
    (hmod : ∀ i, f i < codecModulus d)
    (hbound : ∀ i < 256, f i < 2 ^ d.val)
    (hpack : packCoeffsNatAux d.val f 256 0 = bytesToNatLE bs)
    (hcheck : ∀ i : Fin 256,
      ((packCoeffsNatAux d.val f 256 0 >>> (i.val * d.val)) % 2 ^ d.val) % codecModulus d =
        f i.val) :
    (byteEncode d F).toList = bs ∧ byteDecode d (FixedBytes.ofListExact bs hlen) = F := by
  subst hF
  have hf : ∀ i : Fin 256, ((f i.val : ZMod (codecModulus d))).val = f i.val := fun i =>
    ZMod.val_natCast_of_lt (hmod i.val)
  constructor
  · refine List.ext_getElem (by simp [hlen]) fun r hr1 hr2 => ?_
    simp only [FixedBytes.toList, List.getElem_ofFn]
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 8
    · have ha : r * 8 + b < 256 * d.val := by
        simp only [FixedBytes.length_toList] at hr1
        omega
      have hidx : (r * 8 + b) / d.val < 256 := (Nat.div_lt_iff_lt_mul d.pos).mpr ha
      have hbit := congrArg (fun x => x.testBit (r * 8 + b)) hpack
      rw [testBit_packCoeffsNatAux d.pos f 256 0 (r * 8 + b) hbound, ite_eq_left ha,
        testBit_bytesToNatLE] at hbit
      have hdiv8 : (r * 8 + b) / 8 = r := by
        rw [Nat.mul_comm r 8, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
      have hmod8 : (r * 8 + b) % 8 = b := by
        rw [Nat.mul_comm r 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hdiv8, hmod8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2,
        Option.getD_some] at hbit
      dsimp only [byteEncode, BitString.packWords]
      rw [Nat.testBit_ofBits_lt _ _ hb,
        hf ⟨(r * 8 + b) / d.val % 256, Nat.mod_lt _ (by decide)⟩]
      dsimp only
      rw [Nat.mod_eq_of_lt hidx, hbit]
    · dsimp only [byteEncode, BitString.packWords]
      rw [Nat.testBit_ofBits_ge _ _ (by omega)]
      exact (Nat.testBit_lt_two_pow ((bs[r]'hr2).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · funext i
    apply ZMod.val_injective (codecModulus d)
    rw [byteDecode, ZMod.val_natCast, rawCoefficient_ofListExact, ← hpack, hf i]
    exact hcheck i

/-! ### 1. FIPS 203 Algorithms 5–6: `byteEncode`, `byteDecode`, vector codecs, and `IsCanonical` -/

private def coeff10Val (i : ℕ) : ℕ :=
  if i = 0 then 0x3a5
  else if i = 1 then 0x2c7
  else if i = 2 then 0x1e9
  else if i = 3 then 0x3fb
  else if i = 255 then 1023
  else (i * 37 + 13) % 1024

private def coeff10AltVal (i : ℕ) : ℕ :=
  if i = 0 then 0x155
  else if i = 255 then 0x201
  else (i * 53 + 7) % 1024

private def coeff11Val (i : ℕ) : ℕ :=
  if i = 0 then 0x555
  else if i = 1 then 0x2aa
  else if i = 2 then 0x7ff
  else if i = 3 then 0x400
  else if i = 4 then 0x001
  else if i = 5 then 0x3c9
  else if i = 6 then 0x6b4
  else if i = 7 then 0x7fe
  else if i = 255 then 2047
  else (i * 73 + 19) % 2048

private def coeff12Val (i : ℕ) : ℕ :=
  if i = 0 then 3328
  else if i = 1 then 3328
  else if i = 2 then 1665
  else if i = 3 then 2730
  else if i = 254 then 0
  else if i = 255 then 3328
  else (i * 131 + 29) % 3329

private def coeff12AltVal (i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 3327
  else if i = 255 then 1664
  else (i * 179 + 41) % 3329

private def vecF10 : Coefficients width10 :=
  fun i => (coeff10Val i.val : ZMod (codecModulus width10))
private def vecF10Alt : Coefficients width10 :=
  fun i => (coeff10AltVal i.val : ZMod (codecModulus width10))
private def vecF11 : Coefficients width11 :=
  fun i => (coeff11Val i.val : ZMod (codecModulus width11))
private def vecF12 : Coefficients width12 :=
  fun i => (coeff12Val i.val : ZMod (codecModulus width12))
private def vecF12Alt : Coefficients width12 :=
  fun i => (coeff12AltVal i.val : ZMod (codecModulus width12))

private def expectedB10 : List Byte :=
List.flatten [
  [0xa5, 0x1f, 0x9b, 0xde, 0xfe, 0xa1, 0x18, 0xb3, 0x0e, 0x44, 0x35, 0x69, 0xf5, 0x17],
  [0x69, 0xc9, 0xb9, 0x37, 0x21, 0x8e, 0x5d, 0x0a, 0x7a, 0x2a, 0xb3, 0xf1, 0x5a, 0xbc],
  [0x33, 0xd8, 0x85, 0xab, 0xfe, 0x3c, 0xfd, 0x19, 0xf8, 0x30, 0x06, 0x22, 0xad, 0x48],
  [0x73, 0x0f, 0x47, 0x41, 0x99, 0xb5, 0x18, 0x6c, 0xd5, 0xe9, 0xf7, 0x21, 0x91, 0x69],
  [0x3a, 0x3a, 0x2b, 0xb6, 0xfd, 0x8a, 0x7c, 0x34, 0xdb, 0x91, 0xdb, 0xbe, 0x3d, 0x00],
  [0x25, 0x28, 0xf1, 0x06, 0x25, 0xb9, 0x78, 0x33, 0x10, 0x4a, 0x4d, 0xc9, 0x75, 0x19],
  [0x6f, 0xe1, 0x19, 0xb8, 0x22, 0x94, 0x75, 0x6a, 0xfa, 0x2b, 0xb9, 0x09, 0xbb, 0x3c],
  [0x35, 0xde, 0x9d, 0x0b, 0x7f, 0x3e, 0x03, 0x31, 0x58, 0xb1, 0x07, 0x28, 0xc5, 0xa8],
  [0xf3, 0x10, 0x4d, 0x59, 0xf9, 0x35, 0x1a, 0x72, 0xed, 0x49, 0x78, 0x23, 0x97, 0x81],
  [0x9a, 0xba, 0x2c, 0xbc, 0x15, 0xeb, 0xfc, 0x35, 0xe1, 0xa9, 0x3b, 0x3f, 0x3f, 0x06],
  [0x3d, 0x88, 0x71, 0x08, 0x2b, 0xd1, 0xd8, 0xb3, 0x11, 0x50, 0x65, 0x29, 0xf6, 0x1a],
  [0x75, 0xf9, 0x79, 0x38, 0x24, 0x9a, 0x8d, 0xca, 0x7a, 0x2d, 0xbf, 0x21, 0x1b, 0xbd],
  [0x36, 0xe4, 0xb5, 0x6b, 0xff, 0x3f, 0x09, 0x49, 0xb8, 0x31, 0x09, 0x2e, 0xdd, 0x08],
  [0x74, 0x12, 0x53, 0x71, 0x59, 0xb6, 0x1b, 0x78, 0x05, 0xaa, 0xf8, 0x24, 0x9d, 0x99],
  [0xfa, 0x3a, 0x2e, 0xc2, 0x2d, 0x4b, 0x7d, 0x37, 0xe7, 0xc1, 0x9b, 0xbf, 0x00, 0x0c],
  [0x55, 0xe8, 0xf1, 0x09, 0x31, 0xe9, 0x38, 0x34, 0x13, 0x56, 0x7d, 0x89, 0x76, 0x1c],
  [0x7b, 0x11, 0xda, 0xb8, 0x25, 0xa0, 0xa5, 0x2a, 0xfb, 0x2e, 0xc5, 0x39, 0x7b, 0x3d],
  [0x38, 0xea, 0xcd, 0xcb, 0x7f, 0x01, 0x0f, 0x61, 0x18, 0xb2, 0x0a, 0x34, 0xf5, 0x68],
  [0xf4, 0x13, 0x59, 0x89, 0xb9, 0x36, 0x1d, 0x7e, 0x1d, 0x0a, 0x79, 0x26, 0xa3, 0xb1],
  [0x5a, 0xbb, 0x2f, 0xc8, 0x45, 0xab, 0xfd, 0x38, 0xed, 0xd9, 0xfb, 0x3f, 0x02, 0x12],
  [0x6d, 0x48, 0x72, 0x0b, 0x37, 0x01, 0x99, 0xb4, 0x14, 0x5c, 0x95, 0xe9, 0xf6, 0x1d],
  [0x81, 0x29, 0x3a, 0x39, 0x27, 0xa6, 0xbd, 0x8a, 0x7b, 0x30, 0xcb, 0x51, 0xdb, 0xbd],
  [0x39, 0xf0, 0xe5, 0x2b, 0xf0, 0x02, 0x15, 0x79, 0x78, 0x32, 0xcc, 0xff]
]

private def expectedB10Alt : List Byte :=
List.flatten [
  [0x55, 0xf1, 0x10, 0x87, 0x29, 0xdb, 0x40, 0x54, 0x94, 0x5e, 0xaf, 0x91, 0x97, 0xa1],
  [0x93, 0x83, 0xe2, 0xda, 0xae, 0xc8, 0x57, 0x33, 0x1e, 0xbc, 0xfd, 0x2b, 0x80, 0x51],
  [0x89, 0x32, 0xff, 0xd0, 0x94, 0x96, 0x67, 0xd3, 0x21, 0xd8, 0xa3, 0x9c, 0xa7, 0x72],
  [0x1b, 0xb1, 0xd1, 0x7b, 0xc3, 0x5e, 0xbe, 0x06, 0x4f, 0x10, 0x92, 0x8b, 0x3b, 0x23],
  [0x61, 0xd5, 0x98, 0x70, 0xf7, 0xb1, 0x18, 0xa6, 0xa5, 0xcb, 0x02, 0x5c, 0xb3, 0xda],
  [0x9f, 0x53, 0x9f, 0x80, 0x0f, 0x73, 0xa0, 0xd2, 0x8d, 0x44, 0x47, 0xf1, 0x15, 0x9b],
  [0x79, 0x1b, 0x42, 0x59, 0xa8, 0xae, 0xef, 0x92, 0x9c, 0xb5, 0xe3, 0xc3, 0xe3, 0xdf],
  [0x82, 0x18, 0x97, 0x30, 0x13, 0x90, 0x4d, 0x6b, 0x81, 0x56, 0x9d, 0x82, 0x3f, 0xd2],
  [0x99, 0xaa, 0xb7, 0x13, 0x23, 0xdd, 0xb7, 0xec, 0xe7, 0x73, 0x10, 0x85, 0x21, 0xbb],
  [0xc0, 0x53, 0x92, 0x56, 0x8f, 0x11, 0x97, 0x9f, 0x8b, 0x63, 0x62, 0xda, 0xac, 0xc0],
  [0x37, 0xb3, 0x1d, 0xba, 0xf5, 0x0b, 0x00, 0x51, 0x87, 0x2a, 0xdf, 0x50, 0x94, 0x94],
  [0x5f, 0xb3, 0xa1, 0xd7, 0xa1, 0x94, 0x87, 0xf2, 0x1a, 0xaf, 0xc9, 0x5b, 0x43, 0x5e],
  [0xbc, 0xfe, 0x2f, 0x90, 0x91, 0x89, 0x33, 0x03, 0xe1, 0xd4, 0x96, 0x68, 0xd7, 0x31],
  [0x18, 0xa4, 0x9d, 0xab, 0x82, 0x5b, 0xb1, 0xd2, 0x7f, 0xd3, 0x9e, 0xbe, 0x07, 0x53],
  [0x20, 0xd2, 0x8b, 0x3c, 0x27, 0x71, 0x15, 0x99, 0x71, 0xfb, 0xc1, 0x58, 0xa6, 0xa6],
  [0xcf, 0x12, 0x9c, 0xb3, 0xdb, 0xa3, 0x63, 0xdf, 0x80, 0x10, 0x77, 0xb0, 0x12, 0x8e],
  [0x45, 0x4b, 0x01, 0x56, 0x9b, 0x7a, 0x1f, 0x52, 0x99, 0xa8, 0xaf, 0xf3, 0xa2, 0xdc],
  [0xb5, 0xe4, 0xc7, 0xf3, 0x1f, 0x83, 0x19, 0x9b, 0x40, 0x53, 0x90, 0x4e, 0x6f, 0x91],
  [0x96, 0x9d, 0x83, 0x43, 0xe2, 0xd9, 0xaa, 0xb8, 0x17, 0x33, 0x1d, 0xb8, 0xed, 0xeb],
  [0x83, 0x50, 0x85, 0x22, 0xbf, 0xd0, 0x93, 0x92, 0x57, 0x93, 0x21, 0xd7, 0x9f, 0x8c],
  [0x67, 0x72, 0x1a, 0xad, 0xc1, 0x3b, 0xc3, 0x5d, 0xba, 0xf6, 0x0f, 0x10, 0x91, 0x87],
  [0x2b, 0xe3, 0x60, 0xd4, 0x94, 0x60, 0xb7, 0xb1, 0x17, 0xa2, 0x95, 0x8b, 0x02, 0x5b],
  [0xaf, 0xca, 0x5f, 0x53, 0x9e, 0xbc, 0xff, 0x33, 0xa0, 0xd1, 0x49, 0x80]
]

private def expectedB11 : List Byte :=
List.flatten [
  [0x55, 0x55, 0xd5, 0xff, 0x01, 0x18, 0x80, 0xe4, 0xd1, 0xda, 0xff, 0x5b, 0x22, 0x55],
  [0xbb, 0x6c, 0xf6, 0x37, 0xe4, 0x45, 0x50, 0x8b, 0xa3, 0x64, 0x67, 0x4d, 0xfd, 0x7a],
  [0x5c, 0x08, 0x67, 0x59, 0xd4, 0xeb, 0xa6, 0x79, 0xdf, 0x8d, 0xff, 0x00, 0x2c, 0x84],
  [0x42, 0x1d, 0x33, 0xe1, 0x4b, 0x71, 0x1c, 0x74, 0x25, 0x50, 0xa5, 0x4b, 0x66, 0x7b],
  [0x23, 0x5e, 0x03, 0xad, 0xf8, 0x49, 0x74, 0xc6, 0x54, 0xaf, 0xc3, 0x65, 0x70, 0x95],
  [0x3d, 0x7d, 0x6e, 0x98, 0xe7, 0x5d, 0xf8, 0x0b, 0xa0, 0x42, 0x27, 0xcc, 0xf1, 0x12],
  [0xbc, 0x04, 0x47, 0x41, 0x53, 0xe2, 0x54, 0xb9, 0x5c, 0x76, 0x37, 0xe0, 0x25, 0x50],
  [0x8a, 0x9b, 0x24, 0x67, 0x4b, 0xed, 0xfa, 0x5b, 0x04, 0x47, 0x59, 0xd3, 0xe3, 0x66],
  [0x79, 0xdd, 0x7d, 0x7f, 0x00, 0x28, 0x64, 0x42, 0x1c, 0x2b, 0xa1, 0x4b, 0x6f, 0x0c],
  [0xf4, 0x24, 0x4c, 0x85, 0x4b, 0x65, 0x73, 0xe3, 0x5d, 0x01, 0x9d, 0x78, 0x49, 0x70],
  [0xa6, 0x54, 0xae, 0xbb, 0x25, 0x70, 0x93, 0x2d, 0xfd, 0x6d, 0x94, 0xc7, 0x5d, 0xf7],
  [0x03, 0x60, 0x42, 0x25, 0xbc, 0x71, 0x12, 0xb8, 0xe4, 0x46, 0x40, 0x4b, 0xa2, 0x54],
  [0xb7, 0x4c, 0xf6, 0x36, 0xdc, 0x05, 0x50, 0x89, 0x93, 0xe4, 0x66, 0x49, 0xdd, 0x7a],
  [0x5b, 0x00, 0x27, 0x59, 0xd2, 0xdb, 0x26, 0x79, 0xdb, 0x6d, 0xff, 0x7f, 0x24, 0x44],
  [0x42, 0x1b, 0x23, 0x61, 0x4b, 0x6d, 0xfc, 0x73, 0x24, 0x48, 0x65, 0x4b, 0x64, 0x6b],
  [0xa3, 0x5d, 0xff, 0x8c, 0xf8, 0x48, 0x6c, 0x86, 0x54, 0xad, 0xb3, 0xe5, 0x6f, 0x91],
  [0x1d, 0x7d, 0x6d, 0x90, 0xa7, 0x5d, 0xf6, 0xfb, 0x27, 0x42, 0x23, 0xac, 0xf1, 0x11],
  [0xb4, 0xc4, 0x46, 0x3f, 0x43, 0x62, 0x54, 0xb5, 0x3c, 0x76, 0x36, 0xd8, 0xe5, 0x4f],
  [0x88, 0x8b, 0xa4, 0x66, 0x47, 0xcd, 0xfa, 0x5a, 0xfc, 0x06, 0x59, 0xd1, 0xd3, 0xe6],
  [0x78, 0xd9, 0x5d, 0x7f, 0x7f, 0x20, 0x24, 0x42, 0x1a, 0x1b, 0x21, 0x4b, 0x6b, 0xec],
  [0xf3, 0x23, 0x44, 0x45, 0x4b, 0x63, 0x63, 0x63, 0x5d, 0xfd, 0x7c, 0x78, 0x48, 0x68],
  [0x66, 0x54, 0xac, 0xab, 0xa5, 0x6f, 0x8f, 0x0d, 0xfd, 0x6c, 0x8c, 0x87, 0x5d, 0xf5],
  [0xf3, 0xe7, 0x41, 0x21, 0x9c, 0x71, 0x11, 0xb0, 0xa4, 0x46, 0x3e, 0x3b, 0x22, 0x54],
  [0xb3, 0x2c, 0xf6, 0x35, 0xd4, 0xc5, 0x4f, 0x87, 0x83, 0x64, 0x66, 0x45, 0xbd, 0x7a],
  [0x5a, 0xf8, 0xe6, 0x58, 0xd0, 0xcb, 0xa6, 0x78, 0xd7, 0x4d, 0xff, 0x7e, 0x1c, 0x04],
  [0xe2, 0xff]
]

private def expectedB12 : List Byte :=
List.flatten [
  [0x00, 0x0d, 0xd0, 0x81, 0xa6, 0xaa, 0x29, 0xc2, 0x2a, 0x2f, 0x23, 0x3b, 0x35, 0x84],
  [0x4b, 0x3b, 0xe5, 0x5b, 0x41, 0x46, 0x6c, 0x47, 0xa7, 0x7c, 0x4d, 0x08, 0x8d, 0x53],
  [0x69, 0x9d, 0x59, 0xca, 0xad, 0x5f, 0x2b, 0xbe, 0x65, 0x8c, 0xce, 0x6a, 0xd0, 0x0e],
  [0x70, 0x31, 0x1f, 0x76, 0x92, 0x2f, 0x7c, 0xf3, 0x3f, 0x82, 0x54, 0x50, 0x88, 0xb5],
  [0x60, 0x8e, 0x16, 0x71, 0x94, 0x77, 0x81, 0x9a, 0xd8, 0x91, 0xa0, 0x39, 0xa2, 0xa6],
  [0x9a, 0xb2, 0xac, 0xfb, 0xc2, 0xb2, 0x4c, 0x03, 0xb7, 0xa0, 0x13, 0xbd, 0x01, 0x24],
  [0xc3, 0x62, 0x34, 0xc9, 0xc3, 0x44, 0xcf, 0x24, 0x55, 0xd5, 0x85, 0x65, 0xdb, 0xe6],
  [0x75, 0xe1, 0x47, 0x86, 0xe7, 0xa8, 0x96, 0xed, 0x09, 0xa7, 0xf3, 0x6a, 0xb7, 0xf9],
  [0xcb, 0xc7, 0xff, 0x1c, 0x08, 0x04, 0x71, 0x18, 0x0a, 0xd2, 0x28, 0x10, 0x33, 0x39],
  [0x16, 0x94, 0x49, 0x1c, 0xf5, 0x59, 0x22, 0x56, 0x6a, 0x28, 0xb7, 0x7a, 0x2e, 0x18],
  [0x8b, 0x34, 0x79, 0x9b, 0x3a, 0xda, 0xab, 0x40, 0x3b, 0xbc, 0x46, 0x9c, 0xcc, 0x4b],
  [0xe0, 0x0c, 0x51, 0x41, 0x1d, 0x57, 0xa2, 0x2d, 0x5d, 0x03, 0x3e, 0x63, 0x64, 0x4e],
  [0x69, 0xc5, 0x5e, 0x6f, 0x26, 0x6f, 0x75, 0x87, 0x7f, 0x7b, 0xe8, 0x8f, 0x81, 0x49],
  [0xa0, 0x87, 0xaa, 0xb0, 0x8d, 0x0b, 0xc1, 0x93, 0x5c, 0x01, 0x98, 0xb0, 0x11, 0x9e],
  [0x11, 0x22, 0xa4, 0x72, 0x32, 0xaa, 0xd3, 0x42, 0xb0, 0x34, 0x53, 0xb6, 0x95, 0x63],
  [0xbc, 0xf6, 0x73, 0xc2, 0x57, 0x84, 0xc8, 0xb8, 0x94, 0xce, 0x19, 0xa5, 0xd4, 0x7a],
  [0xb5, 0xda, 0xdb, 0xc5, 0xe0, 0x2c, 0x06, 0xe5, 0x80, 0x16, 0xeb, 0xe1, 0x26, 0xf1],
  [0x42, 0x37, 0xf7, 0xa3, 0x47, 0xfd, 0x04, 0x58, 0x03, 0x66, 0x68, 0x09, 0xc7, 0x78],
  [0x0f, 0x28, 0x89, 0x15, 0x89, 0x99, 0x1b, 0xea, 0xa9, 0x21, 0x4b, 0xba, 0x27, 0xac],
  [0xca, 0x2c, 0xf0, 0x0a, 0x32, 0x51, 0x1b, 0x38, 0xb2, 0x2b, 0x3e, 0x13, 0x3c, 0x44],
  [0x74, 0x4c, 0x4a, 0xd5, 0x5c, 0x50, 0x36, 0x6d, 0x56, 0x97, 0x7d, 0x5c, 0xf8, 0x8d],
  [0x62, 0x59, 0x9e, 0x68, 0xba, 0xae, 0x6e, 0x1b, 0xbf, 0x74, 0x7c, 0xcf, 0x79, 0xc0],
  [0x0f, 0x7f, 0x21, 0x20, 0x85, 0x82, 0x30, 0x8b, 0xe3, 0x40, 0x91, 0x44, 0x51, 0x97],
  [0xa5, 0x61, 0x9d, 0x06, 0x72, 0xa3, 0x67, 0x82, 0xa9, 0xc8, 0x92, 0xaf, 0x29, 0xa3],
  [0xb5, 0x8a, 0xb3, 0xbb, 0xeb, 0xc3, 0xc1, 0x3c, 0x04, 0xc6, 0x90, 0x14, 0xcc, 0xf1],
  [0x24, 0xd2, 0x52, 0x35, 0xd8, 0xb3, 0x45, 0xde, 0x14, 0x56, 0xe4, 0x75, 0x66, 0xea],
  [0xd6, 0x76, 0xf0, 0x37, 0x87, 0xf6, 0x98, 0x97, 0xfc, 0xf9, 0xa7, 0x02, 0x5b, 0xb8],
  [0x08, 0xbc, 0xc8, 0x00, 0x00, 0xd0]
]

private def expectedB12Alt : List Byte :=
List.flatten [
  [0x01, 0xf0, 0xcf, 0x8f, 0x21, 0x24, 0xf5, 0x82, 0x3a, 0x5b, 0xe4, 0x50, 0xc1, 0x45],
  [0x67, 0x27, 0xa7, 0x7d, 0x8d, 0x08, 0x94, 0xf3, 0x69, 0xaa, 0x59, 0xcb, 0xc0, 0xbf],
  [0x1c, 0x07, 0x24, 0x71, 0x1d, 0x8a, 0xd2, 0x33, 0xf0, 0x33, 0x4a, 0x56, 0x95, 0x60],
  [0xbc, 0xf6, 0x76, 0x22, 0x58, 0x8d, 0x88, 0xb9, 0xa3, 0xee, 0x1a, 0xba, 0x54, 0x6c],
  [0x00, 0xb9, 0xc0, 0x16, 0x1f, 0x22, 0x2d, 0x85, 0x83, 0x43, 0xeb, 0xe4, 0x59, 0x51],
  [0x46, 0x70, 0xb7, 0xa7, 0x86, 0x1d, 0x09, 0x9d, 0x83, 0x6a, 0xb3, 0xe9, 0xcb, 0xc9],
  [0x4e, 0x10, 0x10, 0xb4, 0x71, 0x26, 0x1a, 0xd3, 0x3c, 0x80, 0x34, 0x53, 0xe6, 0x95],
  [0x69, 0x4c, 0xf7, 0x7f, 0xb2, 0x58, 0x96, 0x18, 0xba, 0xac, 0x7e, 0x1b, 0xc3, 0xe4],
  [0x6c, 0x09, 0x49, 0xc1, 0x1f, 0xaf, 0x22, 0x36, 0x15, 0x84, 0x4c, 0x7b, 0xe5, 0x62],
  [0xe1, 0x46, 0x79, 0x47, 0xa8, 0x8f, 0xad, 0x09, 0xa6, 0x13, 0x6b, 0xbc, 0x79, 0xbc],
  [0x02, 0xde, 0x10, 0x19, 0x44, 0x72, 0x2f, 0xaa, 0xd3, 0x45, 0x10, 0x35, 0x5c, 0x76],
  [0x96, 0x72, 0xdc, 0xf7, 0x88, 0x42, 0x59, 0x9f, 0xa8, 0xba, 0xb5, 0x0e, 0x1c, 0xcc],
  [0x73, 0x60, 0x12, 0xd9, 0xc1, 0x28, 0x3f, 0x23, 0x3f, 0xa5, 0x84, 0x55, 0x0b, 0xe6],
  [0x6b, 0x71, 0x47, 0x82, 0xd7, 0xa8, 0x98, 0x3d, 0x0a, 0xaf, 0xa3, 0x6b, 0xc5, 0x08],
  [0xb0, 0x0b, 0x6e, 0x11, 0x22, 0xd4, 0x72, 0x38, 0x3a, 0xd4, 0x4e, 0xa0, 0x35, 0x65],
  [0x06, 0x97, 0x7b, 0x6c, 0xf8, 0x91, 0xd2, 0x59, 0xa8, 0x38, 0xbb, 0xbe, 0x9e, 0x0c],
  [0x05, 0x03, 0x61, 0x1b, 0x69, 0xc2, 0x31, 0xcf, 0x23, 0x48, 0x35, 0x85, 0x5e, 0x9b],
  [0xe6, 0x74, 0x01, 0x48, 0x8b, 0x67, 0xa9, 0xa1, 0xcd, 0x0a, 0xb8, 0x33, 0x6c, 0xce],
  [0x98, 0xb0, 0x14, 0xfe, 0x11, 0x2b, 0x64, 0x73, 0x41, 0xca, 0xd4, 0x57, 0x30, 0x36],
  [0x6e, 0x96, 0x97, 0x84, 0xfc, 0xf8, 0x9a, 0x62, 0x5a, 0xb1, 0xc8, 0xbb, 0xc7, 0x2d],
  [0x00, 0x0e, 0x93, 0x61, 0x24, 0xf9, 0xc2, 0x3a, 0x5f, 0x24, 0x51, 0xc5, 0x85, 0x67],
  [0x2b, 0xe7, 0x7d, 0x91, 0x48, 0x94, 0xf7, 0xa9, 0xaa, 0x5d, 0x0b, 0xc1, 0xc3, 0x5c],
  [0x07, 0x28, 0xb1, 0x1d, 0x8e, 0x12, 0x34, 0xf4, 0x73, 0x4a, 0x5a, 0xd5, 0x60, 0xc0],
  [0x36, 0x77, 0x26, 0x98, 0x8d, 0x8c, 0xf9, 0xa3, 0xf2, 0x5a, 0xba, 0x58, 0xac, 0x00],
  [0xbd, 0x00, 0x17, 0x23, 0x62, 0x2d, 0x89, 0xc3, 0x43, 0xef, 0x24, 0x5a, 0x55, 0x86],
  [0x70, 0xbb, 0xe7, 0x86, 0x21, 0x49, 0x9d, 0x87, 0xaa, 0xb3, 0xed, 0x0b, 0xca, 0x52],
  [0x50, 0x10, 0xb8, 0xb1, 0x26, 0x1e, 0x13, 0x3d, 0x84, 0x74, 0x53, 0xea, 0xd5, 0x69],
  [0x50, 0x37, 0x80, 0xb6, 0x08, 0x68]
]

private theorem expectedB10_length : expectedB10.length = 32 * width10.val := by decide +kernel
private theorem expectedB10Alt_length : expectedB10Alt.length = 32 * width10.val := by
  decide +kernel
private theorem expectedB11_length : expectedB11.length = 32 * width11.val := by decide +kernel
private theorem expectedB12_length : expectedB12.length = 32 * width12.val := by decide +kernel
private theorem expectedB12Alt_length : expectedB12Alt.length = 32 * width12.val := by
  decide +kernel

private def bytesB10 : EncodedBytes width10 :=
  FixedBytes.ofListExact expectedB10 expectedB10_length
private def bytesB11 : EncodedBytes width11 :=
  FixedBytes.ofListExact expectedB11 expectedB11_length
private def bytesB12 : EncodedBytes width12 :=
  FixedBytes.ofListExact expectedB12 expectedB12_length

private theorem coeff10Val_lt (i : ℕ) : coeff10Val i < 1024 := by
  unfold coeff10Val
  split_ifs <;> omega

private theorem coeff10AltVal_lt (i : ℕ) : coeff10AltVal i < 1024 := by
  unfold coeff10AltVal
  split_ifs <;> omega

private theorem coeff11Val_lt (i : ℕ) : coeff11Val i < 2048 := by
  unfold coeff11Val
  split_ifs <;> omega

private theorem coeff12Val_lt (i : ℕ) : coeff12Val i < 3329 := by
  unfold coeff12Val
  split_ifs <;> omega

private theorem coeff12AltVal_lt (i : ℕ) : coeff12AltVal i < 3329 := by
  unfold coeff12AltVal
  split_ifs <;> omega

/-- FIPS 203 Algorithms 5–6 (`width10`): full 320-byte `byteEncode`, 5-byte multi-coefficient
bit-straddling boundary (`[0x3a5, 0x2c7, 0x1e9, 0x3fb] ↔ [0xa5, 0x1f, 0x9b, 0xde, 0xfe]`),
and full 256-coefficient `byteDecode` recovery. -/
theorem fips203_byteEncode_byteDecode_width10 :
    (byteEncode width10 vecF10).toList = expectedB10 ∧
    (byteEncode width10 vecF10).toList.take 5 = [0xa5, 0x1f, 0x9b, 0xde, 0xfe] ∧
    (byteEncode width10 vecF10).toList.drop 315 = [0x79, 0x78, 0x32, 0xcc, 0xff] ∧
    byteDecode width10 bytesB10 = vecF10 ∧
    byteDecode width10 (byteEncode width10 vecF10) = vecF10 := by
  have hpack : packCoeffsNatAux 10 coeff10Val 256 0 = bytesToNatLE expectedB10 := by
    decide +kernel
  obtain ⟨henc, hdec⟩ := byteEncode_and_decode_of_pack expectedB10_length (F := vecF10) rfl
    coeff10Val_lt (fun i _ => coeff10Val_lt i) hpack (by decide +kernel)
  have hrt : byteDecode width10 (byteEncode width10 vecF10) = vecF10 := by
    have hbytes : byteEncode width10 vecF10 = bytesB10 := by
      funext r
      have hr : r.val < expectedB10.length := by rw [expectedB10_length]; exact r.isLt
      have h := congrArg (fun l => l[r.val]?) henc
      rw [bytesB10, ofListExact_apply]
      simpa only [FixedBytes.toList, List.getElem?_ofFn, r.isLt, ↓reduceDIte,
        List.getElem?_eq_getElem hr, Option.some.injEq] using h
    rw [hbytes, bytesB10, hdec]
  refine ⟨henc, ?_, ?_, hdec, hrt⟩
  · rw [henc]
    decide +kernel
  · rw [henc]
    decide +kernel

/-- FIPS 203 Algorithms 5–6 (`width11`, ML-KEM-1024 ciphertext vector width): full 352-byte
`byteEncode`, 11-byte 8-coefficient bit-straddling boundary, and full 256-coefficient
`byteDecode` recovery. -/
theorem fips203_byteEncode_byteDecode_width11 :
    (byteEncode width11 vecF11).toList = expectedB11 ∧
    (byteEncode width11 vecF11).toList.take 11 =
      [0x55, 0x55, 0xd5, 0xff, 0x01, 0x18, 0x80, 0xe4, 0xd1, 0xda, 0xff] ∧
    (byteEncode width11 vecF11).toList.drop 341 =
      [0xcb, 0xa6, 0x78, 0xd7, 0x4d, 0xff, 0x7e, 0x1c, 0x04, 0xe2, 0xff] ∧
    byteDecode width11 bytesB11 = vecF11 := by
  have hpack : packCoeffsNatAux 11 coeff11Val 256 0 = bytesToNatLE expectedB11 := by
    decide +kernel
  obtain ⟨henc, hdec⟩ := byteEncode_and_decode_of_pack expectedB11_length (F := vecF11) rfl
    coeff11Val_lt (fun i _ => coeff11Val_lt i) hpack (by decide +kernel)
  refine ⟨henc, ?_, ?_, hdec⟩
  · rw [henc]
    decide +kernel
  · rw [henc]
    decide +kernel

/-- FIPS 203 Algorithms 5–6 (`width12`, `q = 3329`): full 384-byte `byteEncode`, 3-byte
2-coefficient straddling at `3328 = q - 1` (`[3328, 3328] ↔ [0x00, 0x0d, 0xd0]`), full
256-coefficient `byteDecode` recovery, and `IsCanonical width12` acceptance on maximum valid
coefficients `3328` at indices `0`, `1`, and `255`. -/
theorem fips203_byteEncode_byteDecode_width12_canonical :
    (byteEncode width12 vecF12).toList = expectedB12 ∧
    (byteEncode width12 vecF12).toList.take 6 = [0x00, 0x0d, 0xd0, 0x81, 0xa6, 0xaa] ∧
    (byteEncode width12 vecF12).toList.drop 381 = [0x00, 0x00, 0xd0] ∧
    byteDecode width12 bytesB12 = vecF12 ∧
    IsCanonical width12 bytesB12 := by
  have hpack : packCoeffsNatAux 12 coeff12Val 256 0 = bytesToNatLE expectedB12 := by
    decide +kernel
  obtain ⟨henc, hdec⟩ := byteEncode_and_decode_of_pack expectedB12_length (F := vecF12) rfl
    coeff12Val_lt (fun i _ => (coeff12Val_lt i).trans (by decide)) hpack (by decide +kernel)
  have hcan : IsCanonical width12 bytesB12 := by
    rw [isCanonical_width12_iff]
    intro i
    rw [bytesB12, rawCoefficient_ofListExact, ← hpack]
    revert i
    decide +kernel
  refine ⟨henc, ?_, ?_, hdec, hcan⟩
  · rw [henc]
    decide +kernel
  · rw [henc]
    decide +kernel

/-- Non-canonical `width12` input with `raw[0] = 3329 = q` (even slot) and `raw[1] = 3328`. -/
private def nonCanonEven3329List : List Byte := [0x01, 0x0d, 0xd0] ++ List.replicate 381 0x00
private def nonCanonEven3329 : EncodedBytes width12 :=
  FixedBytes.ofListExact nonCanonEven3329List
    (by simp only [nonCanonEven3329List, List.length_append, List.length_replicate]; rfl)

/-- Non-canonical `width12` input with `raw[0] = 3328` and `raw[1] = 3329 = q` (odd slot,
straddling the high nibble of byte 1 and byte 2). -/
private def nonCanonOdd3329List : List Byte := [0x00, 0x1d, 0xd0] ++ List.replicate 381 0x00
private def nonCanonOdd3329 : EncodedBytes width12 :=
  FixedBytes.ofListExact nonCanonOdd3329List
    (by simp only [nonCanonOdd3329List, List.length_append, List.length_replicate]; rfl)

/-- Non-canonical `width12` input with `raw[254] = 3328` and `raw[255] = 4095 = 2^12 - 1`. -/
private def nonCanonLast4095List : List Byte := List.replicate 381 0x00 ++ [0x00, 0xfd, 0xff]
private def nonCanonLast4095 : EncodedBytes width12 :=
  FixedBytes.ofListExact nonCanonLast4095List
    (by simp only [nonCanonLast4095List, List.length_append, List.length_replicate]; rfl)

/-- FIPS 203 Section 4.2.1 & Section 7.2 Eq. (7.1): `IsCanonical width12` rejects `3329 = q` in
both even (`i = 0`) and odd (`i = 1`) 12-bit slots and rejects `4095 = 2^12 - 1` at `i = 255`,
while `byteDecode width12` reduces them modulo `3329` (`3329 ↦ 0`, `4095 ↦ 766`) and re-encoding
produces canonical bytes distinct from the input. -/
theorem fips203_width12_noncanonical_rejections :
    rawCoefficient width12 nonCanonEven3329 0 = 3329 ∧
    rawCoefficient width12 nonCanonEven3329 1 = 3328 ∧
    (byteDecode width12 nonCanonEven3329 0).val = 0 ∧
    (byteDecode width12 nonCanonEven3329 1).val = 3328 ∧
    ¬ IsCanonical width12 nonCanonEven3329 ∧
    rawCoefficient width12 nonCanonOdd3329 0 = 3328 ∧
    rawCoefficient width12 nonCanonOdd3329 1 = 3329 ∧
    (byteDecode width12 nonCanonOdd3329 0).val = 3328 ∧
    (byteDecode width12 nonCanonOdd3329 1).val = 0 ∧
    ¬ IsCanonical width12 nonCanonOdd3329 ∧
    rawCoefficient width12 nonCanonLast4095 254 = 3328 ∧
    rawCoefficient width12 nonCanonLast4095 255 = 4095 ∧
    (byteDecode width12 nonCanonLast4095 255).val = 766 ∧
    ¬ IsCanonical width12 nonCanonLast4095 := by
  have he0 : rawCoefficient width12 nonCanonEven3329 0 = 3329 := by
    rw [nonCanonEven3329, rawCoefficient_ofListExact]
    decide +kernel
  have he1 : rawCoefficient width12 nonCanonEven3329 1 = 3328 := by
    rw [nonCanonEven3329, rawCoefficient_ofListExact]
    decide +kernel
  have ho0 : rawCoefficient width12 nonCanonOdd3329 0 = 3328 := by
    rw [nonCanonOdd3329, rawCoefficient_ofListExact]
    decide +kernel
  have ho1 : rawCoefficient width12 nonCanonOdd3329 1 = 3329 := by
    rw [nonCanonOdd3329, rawCoefficient_ofListExact]
    decide +kernel
  have hl0 : rawCoefficient width12 nonCanonLast4095 254 = 3328 := by
    rw [nonCanonLast4095, rawCoefficient_ofListExact]
    decide +kernel
  have hl1 : rawCoefficient width12 nonCanonLast4095 255 = 4095 := by
    rw [nonCanonLast4095, rawCoefficient_ofListExact]
    decide +kernel
  refine ⟨he0, he1, ?_, ?_, ?_, ho0, ho1, ?_, ?_, ?_, hl0, hl1, ?_, ?_⟩
  · simp only [byteDecode, he0]
    decide
  · simp only [byteDecode, he1]
    decide
  · intro h
    have hlt := (isCanonical_width12_iff nonCanonEven3329).mp h 0
    omega
  · simp only [byteDecode, ho0]
    decide
  · simp only [byteDecode, ho1]
    decide
  · intro h
    have hlt := (isCanonical_width12_iff nonCanonOdd3329).mp h 1
    omega
  · simp only [byteDecode, hl1]
    decide
  · intro h
    have hlt := (isCanonical_width12_iff nonCanonLast4095).mp h 255
    omega

private def vecPair10 : Fin 2 → Coefficients width10 := ![vecF10, vecF10Alt]
private def vecPair12 : Fin 2 → Coefficients width12 := ![vecF12, vecF12Alt]

private theorem vecBytes10_length :
    (expectedB10 ++ expectedB10Alt).length = 2 * (32 * width10.val) := by
  rw [List.length_append, expectedB10_length, expectedB10Alt_length]
  decide

private theorem vecBytes12_length :
    (expectedB12 ++ expectedB12Alt).length = 2 * (32 * width12.val) := by
  rw [List.length_append, expectedB12_length, expectedB12Alt_length]
  decide

private def vecBytes10 : FixedBytes (2 * (32 * width10.val)) :=
  FixedBytes.ofListExact (expectedB10 ++ expectedB10Alt) vecBytes10_length

private def vecBytes12 : FixedBytes (2 * (32 * width12.val)) :=
  FixedBytes.ofListExact (expectedB12 ++ expectedB12Alt) vecBytes12_length

private theorem byteEncodeVector_k2_toList {d : CodecWidth} (F : Fin 2 → Coefficients d)
    {b0 b1 : List Byte}
    (h0 : (byteEncode d (F 0)).toList = b0)
    (h1 : (byteEncode d (F 1)).toList = b1) :
    (byteEncodeVector d 2 F).toList = b0 ++ b1 := by
  have hb0 : b0.length = 32 * d.val := h0 ▸ FixedBytes.length_toList _
  have hb1 : b1.length = 32 * d.val := h1 ▸ FixedBytes.length_toList _
  have hdpos : 0 < 32 * d.val := by have := d.pos; omega
  refine List.ext_getElem (by simp [hb0, hb1]; omega) fun r hr1 hr2 => ?_
  simp only [FixedBytes.toList, List.getElem_ofFn, byteEncodeVector]
  have hrlt : r < 2 * (32 * d.val) := by simpa using hr1
  have hsymm : finProdFinEquiv.symm ⟨r, hrlt⟩ =
      (⟨r / (32 * d.val), (Nat.div_lt_iff_lt_mul hdpos).mpr hrlt⟩,
       ⟨r % (32 * d.val), Nat.mod_lt _ hdpos⟩) := rfl
  rw [hsymm]
  by_cases hlow : r < 32 * d.val
  · have hdiv : (⟨r / (32 * d.val), (Nat.div_lt_iff_lt_mul hdpos).mpr hrlt⟩ : Fin 2) = 0 :=
      Fin.ext (Nat.div_eq_of_lt hlow)
    have hmod : (⟨r % (32 * d.val), Nat.mod_lt _ hdpos⟩ : Fin (32 * d.val)) = ⟨r, hlow⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlow)
    have hget := congrArg (fun l => l.getD r 0) h0
    simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlow,
      ↓reduceDIte, Option.getD_some, List.getElem?_eq_getElem (hb0 ▸ hlow)] at hget
    rw [List.getElem_append_left (hb0 ▸ hlow), hdiv, hmod]
    exact hget
  · have hdivNat : r / (32 * d.val) = 1 := by
      have hlt2 : r / (32 * d.val) < 2 := (Nat.div_lt_iff_lt_mul hdpos).mpr hrlt
      have hge1 : 1 ≤ r / (32 * d.val) := (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
      omega
    have hdiv : (⟨r / (32 * d.val), (Nat.div_lt_iff_lt_mul hdpos).mpr hrlt⟩ : Fin 2) = 1 :=
      Fin.ext hdivNat
    have hsub : r - 32 * d.val < 32 * d.val := by omega
    have hmodNat : r % (32 * d.val) = r - 32 * d.val := by
      have := Nat.div_add_mod r (32 * d.val)
      rw [hdivNat, Nat.mul_one] at this
      omega
    have hmod : (⟨r % (32 * d.val), Nat.mod_lt _ hdpos⟩ : Fin (32 * d.val)) =
        ⟨r - 32 * d.val, hsub⟩ := Fin.ext hmodNat
    have hget := congrArg (fun l => l.getD (r - 32 * d.val) 0) h1
    simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hsub,
      ↓reduceDIte, Option.getD_some] at hget
    rw [List.getElem?_eq_getElem (by omega : r - 32 * d.val < b1.length), Option.getD_some] at hget
    rw [List.getElem_append_right (by omega : b0.length ≤ r), hdiv, hmod]
    simpa only [hb0] using hget

private theorem byteDecodeVector_k2_of_rows {d : CodecWidth} {b0 b1 : List Byte}
    {F : Fin 2 → Coefficients d}
    (hb0 : b0.length = 32 * d.val) (hb1 : b1.length = 32 * d.val)
    (hb : (b0 ++ b1).length = 2 * (32 * d.val))
    (h0 : byteDecode d (FixedBytes.ofListExact b0 hb0) = F 0)
    (h1 : byteDecode d (FixedBytes.ofListExact b1 hb1) = F 1) :
    byteDecodeVector d 2 (FixedBytes.ofListExact (b0 ++ b1) hb) = F := by
  funext j
  fin_cases j
  · refine Eq.trans ?_ h0
    dsimp only [byteDecodeVector]
    congr 1
    funext r
    have hidx : (finProdFinEquiv ((⟨0, by decide⟩ : Fin 2), r)).val = r.val := by
      change r.val + (32 * d.val) * 0 = r.val
      omega
    rw [ofListExact_apply, ofListExact_apply]
    simp only [hidx, List.getElem_append_left (by omega : r.val < b0.length)]
  · refine Eq.trans ?_ h1
    dsimp only [byteDecodeVector]
    congr 1
    funext r
    have hidx : (finProdFinEquiv ((⟨1, by decide⟩ : Fin 2), r)).val = 32 * d.val + r.val := by
      change r.val + (32 * d.val) * 1 = 32 * d.val + r.val
      omega
    rw [ofListExact_apply, ofListExact_apply]
    simp only [hidx, List.getElem_append_right (by omega : b0.length ≤ 32 * d.val + r.val), hb0,
      Nat.add_sub_cancel_left]

/-- FIPS 203 row-major `byteEncodeVector` and `byteDecodeVector` for `k = 2` at `width10`
(640 bytes, ML-KEM-512 ciphertext vector) and `width12` (768 bytes, ML-KEM-512 key vector)
with distinct rows verifying exact concatenation order and full round-trip decoding. -/
theorem fips203_byteEncodeVector_byteDecodeVector_k2 :
    (byteEncodeVector width10 2 vecPair10).toList = expectedB10 ++ expectedB10Alt ∧
    (byteEncodeVector width10 2 vecPair10).toList.length = 640 ∧
    byteDecodeVector width10 2 vecBytes10 = vecPair10 ∧
    (byteEncodeVector width12 2 vecPair12).toList = expectedB12 ++ expectedB12Alt ∧
    (byteEncodeVector width12 2 vecPair12).toList.length = 768 ∧
    byteDecodeVector width12 2 vecBytes12 = vecPair12 := by
  have hpack10Alt : packCoeffsNatAux 10 coeff10AltVal 256 0 = bytesToNatLE expectedB10Alt := by
    decide +kernel
  obtain ⟨he10Alt, hd10Alt⟩ := byteEncode_and_decode_of_pack expectedB10Alt_length (F := vecF10Alt)
    rfl coeff10AltVal_lt (fun i _ => coeff10AltVal_lt i) hpack10Alt (by decide +kernel)
  have hpack12Alt : packCoeffsNatAux 12 coeff12AltVal 256 0 = bytesToNatLE expectedB12Alt := by
    decide +kernel
  obtain ⟨he12Alt, hd12Alt⟩ := byteEncode_and_decode_of_pack expectedB12Alt_length (F := vecF12Alt)
    rfl coeff12AltVal_lt (fun i _ => (coeff12AltVal_lt i).trans (by decide)) hpack12Alt
    (by decide +kernel)
  have he10 : (byteEncodeVector width10 2 vecPair10).toList = expectedB10 ++ expectedB10Alt :=
    byteEncodeVector_k2_toList vecPair10 fips203_byteEncode_byteDecode_width10.1 he10Alt
  have hd10 : byteDecodeVector width10 2 vecBytes10 = vecPair10 :=
    byteDecodeVector_k2_of_rows expectedB10_length expectedB10Alt_length vecBytes10_length
      fips203_byteEncode_byteDecode_width10.2.2.2.1 hd10Alt
  have he12 : (byteEncodeVector width12 2 vecPair12).toList = expectedB12 ++ expectedB12Alt :=
    byteEncodeVector_k2_toList vecPair12 fips203_byteEncode_byteDecode_width12_canonical.1 he12Alt
  have hd12 : byteDecodeVector width12 2 vecBytes12 = vecPair12 :=
    byteDecodeVector_k2_of_rows expectedB12_length expectedB12Alt_length vecBytes12_length
      fips203_byteEncode_byteDecode_width12_canonical.2.2.2.1 hd12Alt
  refine ⟨he10, ?_, hd10, he12, ?_, hd12⟩
  · rw [he10]
    exact vecBytes10_length
  · rw [he12]
    exact vecBytes12_length

/-! ### 2. FIPS 203 Algorithm 8: `SamplePolyCBD_η` (`cbdValue`, `cbdResidues`, `cbdVecResidues`) -/

private def cbdEta2Bits : List Bool := [
  false, false, true, true,
  false, false, true, false,
  false, true, false, true,
  true, false, false, false,
  true, true, false, false,
  true, false, true, true,
  true, true, false, true,
  false, true, true, true
]

private def cbdEta3Bits : List Bool := [
  false, false, false, true, true, true,
  true, false, false, true, true, true,
  false, true, false, true, false, true,
  true, false, false, false, true, false,
  true, true, false, false, false, true,
  true, true, true, false, true, false,
  true, true, true, false, false, false,
  false, false, true, true, true, false
]

/-- FIPS 203 Section 4.2.2 Algorithm 8 (`cbdValue`): exhaustive check over all 16 4-bit inputs for
`η = 2` (`{-2, -1, 0, 1, 2}`) and exact boundary checks for `η = 3` (`{-3, -2, -1, 0, 1, 2, 3}`). -/
theorem fips203_cbdValue_eta2_and_eta3 :
    cbdValue 2 [false, false, false, false] = 0 ∧
    cbdValue 2 [true, false, false, false] = 1 ∧
    cbdValue 2 [false, true, false, false] = 1 ∧
    cbdValue 2 [true, true, false, false] = 2 ∧
    cbdValue 2 [false, false, true, false] = -1 ∧
    cbdValue 2 [true, false, true, false] = 0 ∧
    cbdValue 2 [false, true, true, false] = 0 ∧
    cbdValue 2 [true, true, true, false] = 1 ∧
    cbdValue 2 [false, false, false, true] = -1 ∧
    cbdValue 2 [true, false, false, true] = 0 ∧
    cbdValue 2 [false, true, false, true] = 0 ∧
    cbdValue 2 [true, true, false, true] = 1 ∧
    cbdValue 2 [false, false, true, true] = -2 ∧
    cbdValue 2 [true, false, true, true] = -1 ∧
    cbdValue 2 [false, true, true, true] = -1 ∧
    cbdValue 2 [true, true, true, true] = 0 ∧
    cbdValue 3 [false, false, false, true, true, true] = -3 ∧
    cbdValue 3 [true, false, false, true, true, true] = -2 ∧
    cbdValue 3 [false, true, false, true, false, true] = -1 ∧
    cbdValue 3 [false, false, false, false, false, false] = 0 ∧
    cbdValue 3 [true, false, false, false, true, false] = 0 ∧
    cbdValue 3 [true, true, true, true, true, true] = 0 ∧
    cbdValue 3 [true, true, false, false, false, true] = 1 ∧
    cbdValue 3 [true, true, true, false, true, false] = 2 ∧
    cbdValue 3 [true, true, true, false, false, false] = 3 := by
  decide

/-- FIPS 203 Section 4.2.2 Algorithm 8 (`cbdResidues` and `cbdVecResidues`): exact modular
reduction modulo `q = 3329` (`-1 ≡ 3328`, `-2 ≡ 3327`, `-3 ≡ 3326`), short-word `false`-padding,
and multi-lane polynomial vectors for `k = 2, η = 3` (ML-KEM-512) and `k = 3, η = 2`
(ML-KEM-768). -/
theorem fips203_cbdResidues_and_cbdVecResidues :
    cbdResidues 8 3329 2 cbdEta2Bits = [3327, 3328, 0, 1, 2, 3328, 1, 3328] ∧
    cbdResidues 8 3329 2 (cbdEta2Bits.take 12) = [3327, 3328, 0, 0, 0, 0, 0, 0] ∧
    cbdResidues 8 3329 3 cbdEta3Bits = [3326, 3327, 3328, 0, 1, 2, 3, 3328] ∧
    cbdVecResidues 2 8 3329 3 (cbdEta3Bits ++ cbdEta3Bits.reverse) =
      [[3326, 3327, 3328, 0, 1, 2, 3, 3328], [1, 3326, 3327, 3328, 0, 1, 2, 3]] ∧
    cbdVecResidues 3 8 3329 2
      (cbdEta2Bits ++ cbdEta2Bits.reverse ++ cbdEta2Bits.map (!·)) =
      [[3327, 3328, 0, 1, 2, 3328, 1, 3328],
       [1, 3328, 1, 3327, 3328, 0, 1, 2],
       [2, 1, 0, 3328, 3327, 1, 3328, 1]] := by
  decide

/-! ### 3. `messageResidues`, `compressResidues`/`decompressResidues`, and Native Residue K-PKE -/

private def sampleModQ : List ℕ := [0, 100, 416, 833, 1249, 1665, 2081, 2497, 2913, 3328]

/-- FIPS 203 Section 4.2.1 residue-list `messageResidues`, `compressResidues`, and
`decompressResidues` at `q = 3329` across `d ∈ {1, 4, 5, 10, 11}`, checking exact scaled rounding,
message bit mapping (`false ↦ 0`, `true ↦ 1665`), short-message padding, overlong truncation, and
`compressResidues q d (decompressResidues q d y) = y`. -/
theorem fips203_message_and_compress_decompress_residues :
    messageResidues 8 3329 [true, false, true, true, false, false, true, false] =
      [1665, 0, 1665, 1665, 0, 0, 1665, 0] ∧
    messageResidues 6 3329 [true, false, true] = [1665, 0, 1665, 0, 0, 0] ∧
    messageResidues 3 3329 [false, true, true, true, true] = [0, 1665, 1665] ∧
    compressResidues 3329 1 sampleModQ = [0, 0, 0, 1, 1, 1, 1, 0, 0, 0] ∧
    decompressResidues 3329 1 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0] =
      [0, 0, 0, 1665, 1665, 1665, 1665, 0, 0, 0] ∧
    compressResidues 3329 4 sampleModQ = [0, 0, 2, 4, 6, 8, 10, 12, 14, 0] ∧
    decompressResidues 3329 4 [0, 0, 2, 4, 6, 8, 10, 12, 14, 0] =
      [0, 0, 416, 832, 1248, 1665, 2081, 2497, 2913, 0] ∧
    compressResidues 3329 4 [0, 0, 416, 832, 1248, 1665, 2081, 2497, 2913, 0] =
      [0, 0, 2, 4, 6, 8, 10, 12, 14, 0] ∧
    compressResidues 3329 5 sampleModQ = [0, 1, 4, 8, 12, 16, 20, 24, 28, 0] ∧
    decompressResidues 3329 5 [0, 1, 4, 8, 12, 16, 20, 24, 28, 0] =
      [0, 104, 416, 832, 1248, 1665, 2081, 2497, 2913, 0] ∧
    compressResidues 3329 10 sampleModQ = [0, 31, 128, 256, 384, 512, 640, 768, 896, 0] ∧
    decompressResidues 3329 10 [0, 31, 128, 256, 384, 512, 640, 768, 896, 0] =
      [0, 101, 416, 832, 1248, 1665, 2081, 2497, 2913, 0] ∧
    compressResidues 3329 11 sampleModQ = [0, 62, 256, 512, 768, 1024, 1280, 1536, 1792, 2047] ∧
    decompressResidues 3329 11 [0, 62, 256, 512, 768, 1024, 1280, 1536, 1792, 2047] =
      [0, 101, 416, 832, 1248, 1665, 2081, 2497, 2913, 3327] ∧
    compressResidues 3329 11 [0, 101, 416, 832, 1248, 1665, 2081, 2497, 2913, 3327] =
      [0, 62, 256, 512, 768, 1024, 1280, 1536, 1792, 2047] := by
  decide

private def kpkeParamsQ3329 : Params :=
  { n := 8, q := 3329, k := 2, η₁ := 3, η₂ := 2, du := 10, dv := 4 }

private def kpkeMatrixA : List (List (List ℕ)) :=
  [ [(List.range 8).map fun i => (317 * i + 109) % 3329,
     (List.range 8).map fun i => (523 * i + 211) % 3329],
    [(List.range 8).map fun i => (733 * i + 401) % 3329,
     (List.range 8).map fun i => (911 * i + 613) % 3329] ]

private def kpkeSecretS : List (List ℕ) :=
  cbdVecResidues 2 8 3329 3 (Keccak.bytesToBitsLE
    [0x40, 0x39, 0xc6, 0x4f, 0x70, 0x8f, 0x5f, 0x0c, 0x62, 0xbc, 0xc5, 0xd5])

private def kpkeErrorE : List (List ℕ) :=
  cbdVecResidues 2 8 3329 3 (Keccak.bytesToBitsLE
    [0xeb, 0xb8, 0xe6, 0xdb, 0x09, 0x01, 0xea, 0x54, 0xef, 0x4e, 0x29, 0x8e])

private def kpkeCoinsR : List (List ℕ) :=
  cbdVecResidues 2 8 3329 3 (Keccak.bytesToBitsLE
    [0x74, 0x20, 0xa4, 0x9f, 0x63, 0xa7, 0x52, 0x8d, 0x68, 0xed, 0x83, 0x19])

private def kpkeCoinsE1 : List (List ℕ) :=
  cbdVecResidues 2 8 3329 2 (Keccak.bytesToBitsLE
    [0x44, 0x7e, 0x65, 0xfe, 0x28, 0x89, 0x4e, 0xda])

private def kpkeCoinsE2 : List ℕ :=
  cbdResidues 8 3329 2 (Keccak.bytesToBitsLE [0x6f, 0xf5, 0x15, 0xdd])

private def kpkeMsg : List Bool := [true, false, true, true, false, false, true, false]
private def kpkeMsgComp : List Bool := kpkeMsg.map (!·)

private def kpkeExpectedB : List (List ℕ) :=
  [[2881, 2789, 2283, 1237, 2402, 491, 1030, 2438],
   [3101, 3234, 3008, 554, 3004, 313, 526, 2241]]

private def kpkeExpectedC1 : List (List ℕ) :=
  [[112, 667, 390, 212, 59, 107, 394, 991],
   [538, 449, 110, 794, 929, 480, 845, 955]]

private def kpkeExpectedC2 : List ℕ := [4, 0, 3, 10, 11, 2, 10, 15]

/-- FIPS 203 Section 5 Algorithms 13–15 (`publicKeyResidues`, `encryptResidues`,
`decryptResidues`) at `q = 3329, k = 2, n = 8, η₁ = 3, η₂ = 2, d_u = 10, d_v = 4`: end-to-end
CBD-sampled key generation, encryption, and exact decryption for `kpkeMsg` and its bitwise
complement, plus wrong-secret-key failure and single-coefficient `c₁` / `c₂` tamper rejection. -/
theorem fips203_kpke_residues_q3329_end_to_end :
    let b := publicKeyResidues kpkeParamsQ3329 kpkeMatrixA kpkeSecretS kpkeErrorE
    let ct := encryptResidues kpkeParamsQ3329 kpkeMatrixA b kpkeMsg
      kpkeCoinsR kpkeCoinsE1 kpkeCoinsE2
    let ctComp := encryptResidues kpkeParamsQ3329 kpkeMatrixA b kpkeMsgComp
      kpkeCoinsR kpkeCoinsE1 kpkeCoinsE2
    let sWrong : List (List ℕ) :=
      [[100, 1, 1, 3328, 2, 1, 1, 1], [1, 3328, 3328, 3327, 3327, 1, 3328, 0]]
    let c2Tampered : List ℕ := [12, 0, 3, 10, 11, 2, 10, 15]
    let c1Tampered : List (List ℕ) :=
      [[624, 667, 390, 212, 59, 107, 394, 991], [538, 449, 110, 794, 929, 480, 845, 955]]
    kpkeSecretS = [[0, 1, 1, 3328, 2, 1, 1, 1], [1, 3328, 3328, 3327, 3327, 1, 3328, 0]] ∧
    b = kpkeExpectedB ∧
    ct = (kpkeExpectedC1, kpkeExpectedC2) ∧
    decryptResidues kpkeParamsQ3329 kpkeSecretS ct.1 ct.2 = kpkeMsg ∧
    decryptResidues kpkeParamsQ3329 kpkeSecretS ctComp.1 ctComp.2 = kpkeMsgComp ∧
    decryptResidues kpkeParamsQ3329 sWrong ct.1 ct.2 =
      [true, false, true, false, false, true, false, false] ∧
    decryptResidues kpkeParamsQ3329 sWrong ct.1 ct.2 ≠ kpkeMsg ∧
    decryptResidues kpkeParamsQ3329 kpkeSecretS ct.1 c2Tampered =
      [false, false, true, true, false, false, true, false] ∧
    decryptResidues kpkeParamsQ3329 kpkeSecretS ct.1 c2Tampered ≠ kpkeMsg ∧
    decryptResidues kpkeParamsQ3329 kpkeSecretS c1Tampered ct.2 =
      [true, true, false, false, false, true, false, true] ∧
    decryptResidues kpkeParamsQ3329 kpkeSecretS c1Tampered ct.2 ≠ kpkeMsg := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.FIPS203MlkemCodecs
