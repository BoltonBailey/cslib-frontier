/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.Basic

/-!
# NIST SP 800-90A Rev. 1 AES-256 `CTR_DRBG` test vectors

Kernel-verified conformance tests (`decide` / `decide +kernel`, zero `native_decide`, zero
`sorry`, default `maxHeartbeats`) instantiating the canonical `Cslib.CtrDrbg` state machine in
`CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.Basic` with:

* the canonical NIST SP 800-90A Rev. 1 ([BarkerKelsey2015], §10.2.1.1, §10.2.1.2, §10.2.1.5.1)
  big-endian 128-bit modular counter increment `V ↦ (V + 1) mod 2^128` (`ctrDrbgCounter`), and
* canonical FIPS 197 AES-256 block encryption (`AES.aes256Encrypt` from
  `CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher`, [NIST2023FIPS197]).

This suite complements existing tests with zero overlap: `CslibFrontierTests.Crypto.LFSR`
(`CslibFrontierTests.CtrDrbg`) tests `Cslib.CtrDrbg` only with a 3-bit toy counter on `Fin 8`
and linear cipher `x + k₁ + 2 k₂`, and `CslibFrontierTests.Crypto.SymmetricVectors` tests
single-block FIPS 197 Appendix C.3 AES-256 encryption/decryption rather than chained CTR_DRBG
Generate+Update transcripts.

## Vector provenance

* **Spec-derived NIST SP 800-90A Rev. 1 (§10.2.1.2, §10.2.1.5.1) single-block Generate+Update
  transcripts (cross-checked bit-for-bit against both a standalone Python FIPS 197 AES-256
  implementation and OpenSSL):**
  - Chained 3-step run (`T = 1, 2, 3`, 12 AES-256 evaluations) from the all-zero initial state
    `(Key = 0^256, V = 0^128)` through `CtrDrbg.step`, `CtrDrbg.run`, `CtrDrbg.Run.last`, and
    `CtrDrbg.Run.view`.
  - Chained 2-step run (`T = 1, 2`, 8 AES-256 evaluations) starting from the official FIPS 197
    Appendix C.3 AES-256 key (`000102..1f`) and counter block `V = 001122..ff`.
  - 128-bit big-endian counter wrap-around boundary (`V = ffff...fffe`) verifying carry-out modulo
    `2^128` (`V+1 = ff..ff`, `V+2 = 00..00`, `V+3 = 00..01`, `V+4 = 00..02`), recovering the
    standard AES-256 zero-key/zero-block output `dc95c078...` at `V+2` and matching the all-zero
    initial-state outputs at `V+3` and `V+4`.
  - 1-bit key and counter avalanche sensitivity checks: flipping bit 0 of byte 0 of `Key` or bit 0
    of byte 0 of `V` alters the output block and every component of the updated state `(Key, V)`.
-/

-- This test module verifies concrete CTR_DRBG vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.SP80090ACtrDrbg

open Cslib Cslib.Crypto Cslib.Crypto.AES Cslib.CtrDrbg

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def flipBit0Byte (b : Byte) : Byte :=
  ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩

private def flipFirstFixedByte {n : ℕ} (b : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = 0 then flipBit0Byte (b i) else b i

private def concatKey (k : FixedBytes 16 × FixedBytes 16) : FixedBytes 32 :=
  fun i => if h : i.val < 16 then k.1 ⟨i.val, h⟩ else k.2 ⟨i.val - 16, by omega⟩

private def aes256PairCipher (k : FixedBytes 16 × FixedBytes 16) (x : FixedBytes 16) :
    FixedBytes 16 :=
  AES.aes256Encrypt (concatKey k) x

private def ctrDrbgCounter : Cslib.CtrDrbg.Counter (FixedBytes 16) where
  next v i := natToFixedBytesBE 16 (os2ip v.toList + i.val + 1)
  injective v i j h := by
    have hos := congrArg (fun b => os2ip b.toList) h
    simp only [os2ip_natToFixedBytesBE] at hos
    have hM : 256 ^ 16 = 340282366920938463463374607431768211456 := by decide
    rw [hM] at hos
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    apply Fin.ext
    omega

/-! ### Proved-equivalent fast kernel evaluator for canonical `AES.aes256Encrypt` -/

private def pick16 (x a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) : ℕ :=
  if x < 8 then
    if x < 4 then
      if x < 2 then if x < 1 then a0 else a1 else if x < 3 then a2 else a3
    else
      if x < 6 then if x < 5 then a4 else a5 else if x < 7 then a6 else a7
  else
    if x < 12 then
      if x < 10 then if x < 9 then a8 else a9 else if x < 11 then a10 else a11
    else
      if x < 14 then if x < 13 then a12 else a13 else if x < 15 then a14 else a15

private def fastSboxNat (b : ℕ) : ℕ :=
  let hi := b >>> 4
  let lo := b &&& 15
  if hi < 8 then
    if hi < 4 then
      if hi < 2 then
        if hi < 1 then
          pick16 lo 0x63 0x7c 0x77 0x7b 0xf2 0x6b 0x6f 0xc5
            0x30 0x01 0x67 0x2b 0xfe 0xd7 0xab 0x76
        else
          pick16 lo 0xca 0x82 0xc9 0x7d 0xfa 0x59 0x47 0xf0
            0xad 0xd4 0xa2 0xaf 0x9c 0xa4 0x72 0xc0
      else if hi < 3 then
        pick16 lo 0xb7 0xfd 0x93 0x26 0x36 0x3f 0xf7 0xcc
          0x34 0xa5 0xe5 0xf1 0x71 0xd8 0x31 0x15
      else
        pick16 lo 0x04 0xc7 0x23 0xc3 0x18 0x96 0x05 0x9a
          0x07 0x12 0x80 0xe2 0xeb 0x27 0xb2 0x75
    else if hi < 6 then
      if hi < 5 then
        pick16 lo 0x09 0x83 0x2c 0x1a 0x1b 0x6e 0x5a 0xa0
          0x52 0x3b 0xd6 0xb3 0x29 0xe3 0x2f 0x84
      else
        pick16 lo 0x53 0xd1 0x00 0xed 0x20 0xfc 0xb1 0x5b
          0x6a 0xcb 0xbe 0x39 0x4a 0x4c 0x58 0xcf
    else if hi < 7 then
      pick16 lo 0xd0 0xef 0xaa 0xfb 0x43 0x4d 0x33 0x85
        0x45 0xf9 0x02 0x7f 0x50 0x3c 0x9f 0xa8
    else
      pick16 lo 0x51 0xa3 0x40 0x8f 0x92 0x9d 0x38 0xf5
        0xbc 0xb6 0xda 0x21 0x10 0xff 0xf3 0xd2
  else if hi < 12 then
    if hi < 10 then
      if hi < 9 then
        pick16 lo 0xcd 0x0c 0x13 0xec 0x5f 0x97 0x44 0x17
          0xc4 0xa7 0x7e 0x3d 0x64 0x5d 0x19 0x73
      else
        pick16 lo 0x60 0x81 0x4f 0xdc 0x22 0x2a 0x90 0x88
          0x46 0xee 0xb8 0x14 0xde 0x5e 0x0b 0xdb
    else if hi < 11 then
      pick16 lo 0xe0 0x32 0x3a 0x0a 0x49 0x06 0x24 0x5c
        0xc2 0xd3 0xac 0x62 0x91 0x95 0xe4 0x79
    else
      pick16 lo 0xe7 0xc8 0x37 0x6d 0x8d 0xd5 0x4e 0xa9
        0x6c 0x56 0xf4 0xea 0x65 0x7a 0xae 0x08
  else if hi < 14 then
    if hi < 13 then
      pick16 lo 0xba 0x78 0x25 0x2e 0x1c 0xa6 0xb4 0xc6
        0xe8 0xdd 0x74 0x1f 0x4b 0xbd 0x8b 0x8a
    else
      pick16 lo 0x70 0x3e 0xb5 0x66 0x48 0x03 0xf6 0x0e
        0x61 0x35 0x57 0xb9 0x86 0xc1 0x1d 0x9e
  else if hi < 15 then
    pick16 lo 0xe1 0xf8 0x98 0x11 0x69 0xd9 0x8e 0x94
      0x9b 0x1e 0x87 0xe9 0xce 0x55 0x28 0xdf
  else
    pick16 lo 0x8c 0xa1 0x89 0x0d 0xbf 0xe6 0x42 0x68
      0x41 0x99 0x2d 0x0f 0xb0 0x54 0xbb 0x16

private theorem fastSboxNat_eq {b : ℕ} (hb : b < 256) :
    fastSboxNat b = sboxTable.getD b 0 := by
  have h : (List.range 256).all (fun n => fastSboxNat n == sboxTable.getD n 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

private def fastSubByte (b : Byte) : Byte :=
  ⟨fastSboxNat b.val, by rw [fastSboxNat_eq b.isLt]; exact sboxTable_getD_lt b.isLt⟩

private theorem fastSubByte_eq (b : Byte) : fastSubByte b = subByte b :=
  Fin.ext (fastSboxNat_eq b.isLt)

private def fastMul2 (a : ℕ) : ℕ :=
  if a < 128 then a * 2 else (a * 2 - 256) ^^^ 0x1b

private def fastMul3 (a : ℕ) : ℕ :=
  fastMul2 a ^^^ a

private theorem fastMul2_eq {a : ℕ} (ha : a < 256) : fastMul2 a = AES.mul a 2 := by
  have h : (List.range 256).all (fun n => fastMul2 n == AES.mul n 2) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h a (List.mem_range.2 ha)

private theorem fastMul3_eq {a : ℕ} (ha : a < 256) : fastMul3 a = AES.mul a 3 := by
  have h : (List.range 256).all (fun n => fastMul3 n == AES.mul n 3) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h a (List.mem_range.2 ha)

private def fastSubWord (w : AESWord) : AESWord :=
  { b0 := fastSubByte w.b0, b1 := fastSubByte w.b1,
    b2 := fastSubByte w.b2, b3 := fastSubByte w.b3 }

private theorem fastSubWord_eq (w : AESWord) : fastSubWord w = subWord w := by
  cases w; simp only [fastSubWord, subWord, fastSubByte_eq]

private def fastSubBytes (s : AESState) : AESState :=
  { c0 := fastSubWord s.c0, c1 := fastSubWord s.c1,
    c2 := fastSubWord s.c2, c3 := fastSubWord s.c3 }

private theorem fastSubBytes_eq (s : AESState) : fastSubBytes s = subBytes s := by
  cases s; simp only [fastSubBytes, subBytes, fastSubWord_eq]

private def fastMixColumn (w : AESWord) : AESWord :=
  let a0 := w.b0.val
  let a1 := w.b1.val
  let a2 := w.b2.val
  let a3 := w.b3.val
  { b0 := ⟨fastMul2 a0 ^^^ fastMul3 a1 ^^^ a2 ^^^ a3, by
      rw [fastMul2_eq w.b0.isLt, fastMul3_eq w.b1.isLt]
      exact Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 2) (mul_lt a1 3)) w.b2.isLt) w.b3.isLt⟩
    b1 := ⟨a0 ^^^ fastMul2 a1 ^^^ fastMul3 a2 ^^^ a3, by
      rw [fastMul2_eq w.b1.isLt, fastMul3_eq w.b2.isLt]
      exact Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) w.b0.isLt (mul_lt a1 2)) (mul_lt a2 3)) w.b3.isLt⟩
    b2 := ⟨a0 ^^^ a1 ^^^ fastMul2 a2 ^^^ fastMul3 a3, by
      rw [fastMul2_eq w.b2.isLt, fastMul3_eq w.b3.isLt]
      exact Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) w.b0.isLt w.b1.isLt) (mul_lt a2 2)) (mul_lt a3 3)⟩
    b3 := ⟨fastMul3 a0 ^^^ a1 ^^^ a2 ^^^ fastMul2 a3, by
      rw [fastMul3_eq w.b0.isLt, fastMul2_eq w.b3.isLt]
      exact Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 3) w.b1.isLt) w.b2.isLt) (mul_lt a3 2)⟩ }

private theorem fastMixColumn_eq (w : AESWord) : fastMixColumn w = mixColumn w := by
  apply AESWord.ext <;> apply Fin.ext <;>
    simp only [fastMixColumn, mixColumn, fastMul2_eq w.b0.isLt, fastMul2_eq w.b1.isLt,
      fastMul2_eq w.b2.isLt, fastMul2_eq w.b3.isLt, fastMul3_eq w.b0.isLt, fastMul3_eq w.b1.isLt,
      fastMul3_eq w.b2.isLt, fastMul3_eq w.b3.isLt]

private def fastMixColumns (s : AESState) : AESState :=
  { c0 := fastMixColumn s.c0, c1 := fastMixColumn s.c1,
    c2 := fastMixColumn s.c2, c3 := fastMixColumn s.c3 }

private theorem fastMixColumns_eq (s : AESState) : fastMixColumns s = mixColumns s := by
  cases s; simp only [fastMixColumns, mixColumns, fastMixColumn_eq]

private def fastForwardRound (s rk : AESState) : AESState :=
  addRoundKey (fastMixColumns (shiftRows (fastSubBytes s))) rk

private theorem fastForwardRound_eq (s rk : AESState) :
    fastForwardRound s rk = aesForwardRound s rk := by
  simp only [fastForwardRound, aesForwardRound, fastMixColumns_eq, fastSubBytes_eq]

private def fastNextEvenKey (prev2 prev1 : AESState) (rc : Byte) : AESState :=
  let w0 := xorWord prev2.c0 (xorWord (fastSubWord (rotWord prev1.c3)) (rconWord rc))
  let w1 := xorWord prev2.c1 w0
  let w2 := xorWord prev2.c2 w1
  let w3 := xorWord prev2.c3 w2
  { c0 := w0, c1 := w1, c2 := w2, c3 := w3 }

private theorem fastNextEvenKey_eq (p2 p1 : AESState) (rc : Byte) :
    fastNextEvenKey p2 p1 rc = aes256NextEvenKey p2 p1 rc := by
  simp only [fastNextEvenKey, aes256NextEvenKey, fastSubWord_eq]

private def fastNextOddKey (prev2 prev1 : AESState) : AESState :=
  let w0 := xorWord prev2.c0 (fastSubWord prev1.c3)
  let w1 := xorWord prev2.c1 w0
  let w2 := xorWord prev2.c2 w1
  let w3 := xorWord prev2.c3 w2
  { c0 := w0, c1 := w1, c2 := w2, c3 := w3 }

private theorem fastNextOddKey_eq (p2 p1 : AESState) :
    fastNextOddKey p2 p1 = aes256NextOddKey p2 p1 := by
  simp only [fastNextOddKey, aes256NextOddKey, fastSubWord_eq]

private def fastEncryptWithKeys (rk0 : AESState) (midKeys : List AESState) (rkFinal : AESState)
    (s : AESState) : AESState :=
  let s0 := addRoundKey s rk0
  let sMid := midKeys.foldl fastForwardRound s0
  addRoundKey (shiftRows (fastSubBytes sMid)) rkFinal

private theorem fastEncryptWithKeys_eq (rk0 : AESState) (midKeys : List AESState)
    (rkFinal s : AESState) :
    fastEncryptWithKeys rk0 midKeys rkFinal s = aesEncryptWithKeys rk0 midKeys rkFinal s := by
  have hfold : ∀ (rks : List AESState) (st : AESState),
      rks.foldl fastForwardRound st = rks.foldl aesForwardRound st := by
    intro rks
    induction rks with
    | nil => intro _; rfl
    | cons rk rks ih => intro st; simp only [List.foldl_cons, fastForwardRound_eq, ih]
  simp only [fastEncryptWithKeys, aesEncryptWithKeys, hfold, fastSubBytes_eq]

private def fastAes256ExpandKey (key : FixedBytes 32) : List AESState :=
  let k0 := AESState.ofFixedBytes (fun i => key ⟨i.val, by omega⟩)
  let k1 := AESState.ofFixedBytes (fun i => key ⟨16 + i.val, by omega⟩)
  let k2 := fastNextEvenKey k0 k1 0x01
  let k3 := fastNextOddKey k1 k2
  let k4 := fastNextEvenKey k2 k3 0x02
  let k5 := fastNextOddKey k3 k4
  let k6 := fastNextEvenKey k4 k5 0x04
  let k7 := fastNextOddKey k5 k6
  let k8 := fastNextEvenKey k6 k7 0x08
  let k9 := fastNextOddKey k7 k8
  let k10 := fastNextEvenKey k8 k9 0x10
  let k11 := fastNextOddKey k9 k10
  let k12 := fastNextEvenKey k10 k11 0x20
  let k13 := fastNextOddKey k11 k12
  let k14 := fastNextEvenKey k12 k13 0x40
  [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14]

private theorem fastAes256ExpandKey_eq (key : FixedBytes 32) :
    fastAes256ExpandKey key = aes256ExpandKey key := by
  simp only [fastAes256ExpandKey, aes256ExpandKey, fastNextEvenKey_eq, fastNextOddKey_eq]

private def fastAes256Encrypt (key : FixedBytes 32) (block : FixedBytes 16) : FixedBytes 16 :=
  match fastAes256ExpandKey key with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] =>
    (fastEncryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13] k14
      (AESState.ofFixedBytes block)).toFixedBytes
  | _ => block

private theorem aes256Encrypt_eq_fast (key : FixedBytes 32) (block : FixedBytes 16) :
    AES.aes256Encrypt key block = fastAes256Encrypt key block := by
  simp only [AES.aes256Encrypt, fastAes256Encrypt, fastAes256ExpandKey_eq, aes256ExpandKey,
    fastEncryptWithKeys_eq]

private theorem aes256PairCipher_toList_eq_fast (k : FixedBytes 16 × FixedBytes 16)
    (x : FixedBytes 16) :
    (aes256PairCipher k x).toList = (fastAes256Encrypt (concatKey k) x).toList := by
  rw [aes256PairCipher, aes256Encrypt_eq_fast]

private theorem block16_eq_ofBytes_of_toList_eq {b : FixedBytes 16} {xs : List Byte}
    (h : b.toList = xs) : b = ofBytes xs := by
  funext i
  have hi := congrArg (fun l => l.getD i.val 0) h
  simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] at hi
  simpa only [ofBytes, List.getD_eq_getElem?_getD] using hi

private theorem step_eq_of_blocks {k0 k1 v out nk0 nk1 nv : List Byte}
    (hout : (aes256PairCipher (ofBytes k0, ofBytes k1)
      (ctrDrbgCounter.next (ofBytes v) 0)).toList = out)
    (hk0 : (aes256PairCipher (ofBytes k0, ofBytes k1)
      (ctrDrbgCounter.next (ofBytes v) 1)).toList = nk0)
    (hk1 : (aes256PairCipher (ofBytes k0, ofBytes k1)
      (ctrDrbgCounter.next (ofBytes v) 2)).toList = nk1)
    (hv : (aes256PairCipher (ofBytes k0, ofBytes k1)
      (ctrDrbgCounter.next (ofBytes v) 3)).toList = nv) :
    CtrDrbg.step ctrDrbgCounter aes256PairCipher ⟨(ofBytes k0, ofBytes k1), ofBytes v⟩ =
      (ofBytes out, ⟨(ofBytes nk0, ofBytes nk1), ofBytes nv⟩) := by
  change (aes256PairCipher (ofBytes k0, ofBytes k1) (ctrDrbgCounter.next (ofBytes v) 0),
    CtrDrbg.State.mk
      (aes256PairCipher (ofBytes k0, ofBytes k1) (ctrDrbgCounter.next (ofBytes v) 1),
       aes256PairCipher (ofBytes k0, ofBytes k1) (ctrDrbgCounter.next (ofBytes v) 2))
      (aes256PairCipher (ofBytes k0, ofBytes k1) (ctrDrbgCounter.next (ofBytes v) 3))) = _
  rw [block16_eq_ofBytes_of_toList_eq hout, block16_eq_ofBytes_of_toList_eq hk0,
    block16_eq_ofBytes_of_toList_eq hk1, block16_eq_ofBytes_of_toList_eq hv]

private theorem ofBytes_ne_of_list_ne {n : ℕ} {xs ys : List Byte}
    (hxs : xs.length = n) (hys : ys.length = n) (hne : xs ≠ ys) :
    (ofBytes xs : FixedBytes n) ≠ ofBytes ys := by
  intro heq
  apply hne
  have h1 : (ofBytes xs : FixedBytes n).toList = xs := by
    refine List.ext_getElem (by simp [hxs]) fun i hi _ => ?_
    have hi' : i < xs.length := by simpa [hxs] using hi
    simp only [FixedBytes.toList, List.getElem_ofFn, ofBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  have h2 : (ofBytes ys : FixedBytes n).toList = ys := by
    refine List.ext_getElem (by simp [hys]) fun i hi _ => ?_
    have hi' : i < ys.length := by simpa [hys] using hi
    simp only [FixedBytes.toList, List.getElem_ofFn, ofBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  rw [← h1, ← h2, heq]

/-! ### 1. Big-endian 128-bit counter blocks and wrap-around boundary -/

private def zero16Bytes : List Byte := List.replicate 16 0

private def fips197C3V0Bytes : List Byte :=
  [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
   0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]

private def wrapV0Bytes : List Byte :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe]

private def allFF16Bytes : List Byte := List.replicate 16 0xff

private def one16Bytes : List Byte :=
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]

private def two16Bytes : List Byte :=
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02]

/-- NIST SP 800-90A Rev. 1 (§10.2.1.2, §10.2.1.5.1) big-endian 128-bit counter increment
`V ↦ (V + 1) mod 2^128`: verifies exact blocks `V+1..V+4` on `0^128`, byte carry from `0xeeff`
to `0xef00` on `001122..ff`, and full 128-bit wrap-around from `ffff...fffe` through `ffff...ffff`
to `0000...0000`, `0000...0001`, and `0000...0002`. -/
theorem sp80090a_ctrDrbg_counter_wrapAround_blocks :
    (ctrDrbgCounter.next (ofBytes zero16Bytes) 0).toList = one16Bytes ∧
    (ctrDrbgCounter.next (ofBytes zero16Bytes) 1).toList = two16Bytes ∧
    (ctrDrbgCounter.next (ofBytes fips197C3V0Bytes) 0).toList =
      [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
       0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xef, 0x00] ∧
    (ctrDrbgCounter.next (ofBytes wrapV0Bytes) 0).toList = allFF16Bytes ∧
    (ctrDrbgCounter.next (ofBytes wrapV0Bytes) 1).toList = zero16Bytes ∧
    (ctrDrbgCounter.next (ofBytes wrapV0Bytes) 2).toList = one16Bytes ∧
    (ctrDrbgCounter.next (ofBytes wrapV0Bytes) 3).toList = two16Bytes := by
  decide +kernel

/-! ### 2. All-zero initial state `(Key = 0^256, V = 0^128)` chained 3-step run (`T = 1, 2, 3`) -/

private def runZeroOut0 : List Byte :=
  [0x53, 0x0f, 0x8a, 0xfb, 0xc7, 0x45, 0x36, 0xb9,
   0xa9, 0x63, 0xb4, 0xf1, 0xc4, 0xcb, 0x73, 0x8b]

private def runZeroK0_1 : List Byte :=
  [0xce, 0xa7, 0x40, 0x3d, 0x4d, 0x60, 0x6b, 0x6e,
   0x07, 0x4e, 0xc5, 0xd3, 0xba, 0xf3, 0x9d, 0x18]

private def runZeroK1_1 : List Byte :=
  [0x72, 0x60, 0x03, 0xca, 0x37, 0xa6, 0x2a, 0x74,
   0xd1, 0xa2, 0xf5, 0x8e, 0x75, 0x06, 0x35, 0x8e]

private def runZeroV1 : List Byte :=
  [0xdd, 0x4a, 0xb1, 0x28, 0x4d, 0x4a, 0xe1, 0x7b,
   0x41, 0xe8, 0x59, 0x24, 0x47, 0x0c, 0x36, 0xf7]

private def runZeroOut1 : List Byte :=
  [0xdb, 0xcf, 0xe7, 0x68, 0x69, 0x1b, 0x5c, 0x5f,
   0xec, 0x84, 0xa8, 0xd1, 0x25, 0xcb, 0x74, 0xed]

private def runZeroK0_2 : List Byte :=
  [0x77, 0x6c, 0x71, 0x5d, 0x87, 0x75, 0xc7, 0xb9,
   0xb9, 0x67, 0x2d, 0x8b, 0x3c, 0x24, 0x4d, 0x7f]

private def runZeroK1_2 : List Byte :=
  [0xeb, 0x3a, 0x5d, 0x6d, 0x4a, 0x49, 0xdf, 0x1f,
   0xfe, 0xe6, 0x69, 0xd7, 0xa0, 0x7e, 0xea, 0xf3]

private def runZeroV2 : List Byte :=
  [0x30, 0x21, 0x09, 0x8d, 0xa2, 0x55, 0x6a, 0xc4,
   0x0b, 0x18, 0x65, 0x59, 0xe5, 0xef, 0x11, 0x13]

private def runZeroOut2 : List Byte :=
  [0x55, 0x07, 0x79, 0x5c, 0xff, 0x3b, 0x0f, 0xc7,
   0x15, 0xe3, 0xfe, 0x3b, 0xf1, 0xd4, 0x7d, 0xdb]

private def runZeroK0_3 : List Byte :=
  [0xc6, 0x6d, 0x6f, 0x48, 0xaa, 0x66, 0x40, 0x94,
   0xbe, 0x3a, 0xe0, 0xc8, 0x52, 0xa9, 0xf7, 0xf9]

private def runZeroK1_3 : List Byte :=
  [0x13, 0x79, 0x23, 0xd8, 0xb9, 0xb6, 0x46, 0xe6,
   0xd1, 0xc5, 0xd9, 0x29, 0x16, 0xa8, 0x61, 0x90]

private def runZeroV3 : List Byte :=
  [0x09, 0xe5, 0x90, 0x7d, 0x56, 0xc7, 0x7b, 0x87,
   0xc7, 0x00, 0x1f, 0xf8, 0xe2, 0x7d, 0xbf, 0x39]

private def runZeroState0 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes zero16Bytes, ofBytes zero16Bytes), ofBytes zero16Bytes⟩

private def runZeroState1 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes runZeroK0_1, ofBytes runZeroK1_1), ofBytes runZeroV1⟩

private def runZeroState2 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes runZeroK0_2, ofBytes runZeroK1_2), ofBytes runZeroV2⟩

private def runZeroState3 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes runZeroK0_3, ofBytes runZeroK1_3), ofBytes runZeroV3⟩

private theorem aes_zero_one :
    (aes256PairCipher (ofBytes zero16Bytes, ofBytes zero16Bytes)
      (ofBytes one16Bytes)).toList = runZeroOut0 := by
  rw [aes256PairCipher_toList_eq_fast]; decide +kernel

private theorem aes_zero_two :
    (aes256PairCipher (ofBytes zero16Bytes, ofBytes zero16Bytes)
      (ofBytes two16Bytes)).toList = runZeroK0_1 := by
  rw [aes256PairCipher_toList_eq_fast]; decide +kernel

private theorem runZero_step0 :
    CtrDrbg.step ctrDrbgCounter aes256PairCipher runZeroState0 =
      (ofBytes runZeroOut0, runZeroState1) := by
  have hctr0 : ctrDrbgCounter.next (ofBytes zero16Bytes) 0 = ofBytes one16Bytes :=
    block16_eq_ofBytes_of_toList_eq sp80090a_ctrDrbg_counter_wrapAround_blocks.1
  have hctr1 : ctrDrbgCounter.next (ofBytes zero16Bytes) 1 = ofBytes two16Bytes :=
    block16_eq_ofBytes_of_toList_eq sp80090a_ctrDrbg_counter_wrapAround_blocks.2.1
  refine step_eq_of_blocks ?_ ?_
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
  · rw [hctr0]; exact aes_zero_one
  · rw [hctr1]; exact aes_zero_two

private theorem runZero_step1 :
    CtrDrbg.step ctrDrbgCounter aes256PairCipher runZeroState1 =
      (ofBytes runZeroOut1, runZeroState2) :=
  step_eq_of_blocks
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)

private theorem runZero_step2 :
    CtrDrbg.step ctrDrbgCounter aes256PairCipher runZeroState2 =
      (ofBytes runZeroOut2, runZeroState3) :=
  step_eq_of_blocks
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)

private theorem run_step {T : ℕ} {s s' : CtrDrbg.State (FixedBytes 16)} {out : FixedBytes 16}
    (hstep : CtrDrbg.step ctrDrbgCounter aes256PairCipher s = (out, s')) :
    CtrDrbg.run ctrDrbgCounter aes256PairCipher (T + 1) s =
      let r := CtrDrbg.run ctrDrbgCounter aes256PairCipher T s'
      ⟨Fin.cons (α := fun _ => CtrDrbg.State (FixedBytes 16)) s r.state,
        Fin.cons (α := fun _ => FixedBytes 16) out r.out⟩ := by
  have hdef :
      CtrDrbg.run ctrDrbgCounter aes256PairCipher (T + 1) s =
        let r := CtrDrbg.run ctrDrbgCounter aes256PairCipher T
          (CtrDrbg.step ctrDrbgCounter aes256PairCipher s).2
        ⟨Fin.cons (α := fun _ => CtrDrbg.State (FixedBytes 16)) s r.state,
          Fin.cons (α := fun _ => FixedBytes 16)
            (CtrDrbg.step ctrDrbgCounter aes256PairCipher s).1 r.out⟩ :=
    rfl
  rw [hdef, hstep]

/-- Spec-derived NIST SP 800-90A Rev. 1 (§10.2.1.2, §10.2.1.5.1) 3-step AES-256 `CTR_DRBG` run
from `(Key = 0^256, V = 0^128)` (12 AES-256 evaluations): verifies `CtrDrbg.run` at `T = 1, 2, 3`,
all intermediate outputs and chained `(Key, V)` states (`state 0..3`, `Run.last`), and exact
`CtrDrbg.Run.view` counter/output projections. -/
theorem sp80090a_ctrDrbg_allZero_run123_and_view :
    let r1 := CtrDrbg.run ctrDrbgCounter aes256PairCipher 1 runZeroState0
    let r2 := CtrDrbg.run ctrDrbgCounter aes256PairCipher 2 runZeroState0
    let r3 := CtrDrbg.run ctrDrbgCounter aes256PairCipher 3 runZeroState0
    let v3 := r3.view (3 : ℕ)
    (r1.out 0).toList = runZeroOut0 ∧
    r1.last.key.1.toList = runZeroK0_1 ∧
    r1.last.key.2.toList = runZeroK1_1 ∧
    r1.last.v.toList = runZeroV1 ∧
    (r2.out 1).toList = runZeroOut1 ∧
    r2.last.v.toList = runZeroV2 ∧
    (r3.out 0).toList = runZeroOut0 ∧
    (r3.out 1).toList = runZeroOut1 ∧
    (r3.out 2).toList = runZeroOut2 ∧
    r3.last.key.1.toList = runZeroK0_3 ∧
    r3.last.key.2.toList = runZeroK1_3 ∧
    r3.last.v.toList = runZeroV3 ∧
    (v3.counters 0).toList = zero16Bytes ∧
    (v3.counters 1).toList = runZeroV1 ∧
    (v3.counters 2).toList = runZeroV2 ∧
    (v3.counters 3).toList = runZeroV3 ∧
    (v3.outputs 0).toList = runZeroOut0 ∧
    (v3.outputs 1).toList = runZeroOut1 ∧
    (v3.outputs 2).toList = runZeroOut2 ∧
    v3.obs = 3 := by
  dsimp only
  have h1 : CtrDrbg.run ctrDrbgCounter aes256PairCipher 1 runZeroState0 = _ :=
    run_step (T := 0) runZero_step0
  have h2 : CtrDrbg.run ctrDrbgCounter aes256PairCipher 2 runZeroState0 = _ :=
    run_step (T := 1) runZero_step0
  have h2' : CtrDrbg.run ctrDrbgCounter aes256PairCipher 1 runZeroState1 = _ :=
    run_step (T := 0) runZero_step1
  have h3 : CtrDrbg.run ctrDrbgCounter aes256PairCipher 3 runZeroState0 = _ :=
    run_step (T := 2) runZero_step0
  have h3' : CtrDrbg.run ctrDrbgCounter aes256PairCipher 2 runZeroState1 = _ :=
    run_step (T := 1) runZero_step1
  have h3'' : CtrDrbg.run ctrDrbgCounter aes256PairCipher 1 runZeroState2 = _ :=
    run_step (T := 0) runZero_step2
  rw [h3, h3', h3'', h2, h2', h1]
  simp only [CtrDrbg.Run.last, CtrDrbg.Run.view]
  decide

/-! ### 3. FIPS 197 Appendix C.3 AES-256 key (`000102..1f`) + `V = 001122..ff` (`T = 1, 2`) -/

private def fips197C3K0Bytes : List Byte :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f]

private def fips197C3K1Bytes : List Byte :=
  [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]

private def c3Out0 : List Byte :=
  [0xf6, 0x7f, 0x8e, 0xf2, 0x4c, 0xf1, 0x8c, 0xca,
   0x79, 0x0d, 0xad, 0x52, 0x4e, 0x5d, 0xb9, 0x7b]

private def c3K0_1 : List Byte :=
  [0x20, 0xbb, 0x06, 0x13, 0x20, 0x30, 0xdc, 0x75,
   0x40, 0x76, 0xb9, 0x1f, 0xef, 0xcf, 0x0c, 0x8e]

private def c3K1_1 : List Byte :=
  [0xb1, 0x62, 0xf1, 0x10, 0xc2, 0x6b, 0x08, 0x28,
   0x14, 0x63, 0x68, 0xe8, 0x0b, 0x52, 0x50, 0x79]

private def c3V1 : List Byte :=
  [0xd1, 0x5d, 0x94, 0x73, 0xd4, 0xf6, 0x57, 0xe3,
   0x51, 0x25, 0xcd, 0xf4, 0x5a, 0x78, 0xb6, 0xff]

private def c3Out1 : List Byte :=
  [0x7f, 0xaa, 0x11, 0x17, 0xcf, 0x23, 0x68, 0x4e,
   0x06, 0xf1, 0xdf, 0x1f, 0x4a, 0xc3, 0x4b, 0x6d]

private def c3K0_2 : List Byte :=
  [0x03, 0xb8, 0x29, 0x4a, 0xd6, 0x17, 0xd8, 0xa9,
   0xfc, 0xab, 0xf6, 0xd6, 0x71, 0x75, 0xb2, 0xd8]

private def c3K1_2 : List Byte :=
  [0x0d, 0x77, 0xbc, 0x73, 0x7c, 0x03, 0x2b, 0xe4,
   0x45, 0x92, 0x8b, 0x6c, 0x4f, 0x87, 0x6d, 0xbf]

private def c3V2 : List Byte :=
  [0x0c, 0x9f, 0xda, 0x35, 0x76, 0x7c, 0x3a, 0x72,
   0x4d, 0xd8, 0x3b, 0xb9, 0x82, 0x63, 0x57, 0x99]

private def c3State0 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes fips197C3K0Bytes, ofBytes fips197C3K1Bytes), ofBytes fips197C3V0Bytes⟩

private def c3State1 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes c3K0_1, ofBytes c3K1_1), ofBytes c3V1⟩

private def c3State2 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes c3K0_2, ofBytes c3K1_2), ofBytes c3V2⟩

private theorem c3_step0 :
    CtrDrbg.step ctrDrbgCounter aes256PairCipher c3State0 = (ofBytes c3Out0, c3State1) :=
  step_eq_of_blocks
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)

private theorem c3_step1 :
    CtrDrbg.step ctrDrbgCounter aes256PairCipher c3State1 = (ofBytes c3Out1, c3State2) :=
  step_eq_of_blocks
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
    (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)

/-- Spec-derived 2-step AES-256 `CTR_DRBG` run starting from the official FIPS 197 Appendix C.3
key (`000102..1f`, [NIST2023FIPS197]) and `V = 001122..ff` (8 AES-256 evaluations): verifies
`CtrDrbg.run` (`T = 1, 2`), chained states, and `CtrDrbg.Run.view` projections. -/
theorem sp80090a_ctrDrbg_fips197C3_run2_and_view :
    let r2 := CtrDrbg.run ctrDrbgCounter aes256PairCipher 2 c3State0
    let v2 := r2.view true
    (r2.out 0).toList = c3Out0 ∧
    (r2.out 1).toList = c3Out1 ∧
    (r2.state 1).key.1.toList = c3K0_1 ∧
    (r2.state 1).key.2.toList = c3K1_1 ∧
    (r2.state 1).v.toList = c3V1 ∧
    r2.last.key.1.toList = c3K0_2 ∧
    r2.last.key.2.toList = c3K1_2 ∧
    r2.last.v.toList = c3V2 ∧
    (v2.counters 0).toList = fips197C3V0Bytes ∧
    (v2.counters 1).toList = c3V1 ∧
    (v2.counters 2).toList = c3V2 ∧
    (v2.outputs 0).toList = c3Out0 ∧
    (v2.outputs 1).toList = c3Out1 ∧
    v2.obs = true := by
  dsimp only
  have h2 : CtrDrbg.run ctrDrbgCounter aes256PairCipher 2 c3State0 = _ :=
    run_step (T := 1) c3_step0
  have h1 : CtrDrbg.run ctrDrbgCounter aes256PairCipher 1 c3State1 = _ :=
    run_step (T := 0) c3_step1
  rw [h2, h1]
  simp only [CtrDrbg.Run.last, CtrDrbg.Run.view]
  decide

/-! ### 4. 128-bit counter wrap-around across `CtrDrbg.step` -/

private def wrapOut : List Byte :=
  [0xac, 0xda, 0xce, 0x80, 0x78, 0xa3, 0x2b, 0x1a,
   0x18, 0x2b, 0xfa, 0x49, 0x87, 0xca, 0x13, 0x47]

private def wrapK0 : List Byte :=
  [0xdc, 0x95, 0xc0, 0x78, 0xa2, 0x40, 0x89, 0x89,
   0xad, 0x48, 0xa2, 0x14, 0x92, 0x84, 0x20, 0x87]

private def wrapState0 : CtrDrbg.State (FixedBytes 16) :=
  ⟨(ofBytes zero16Bytes, ofBytes zero16Bytes), ofBytes wrapV0Bytes⟩

/-- 128-bit modular wrap-around boundary (`V = ffff...fffe`, `Key = 0^256`) across `CtrDrbg.step`:
`V+1 = ff..ff` gives output `acdace80...`, `V+2 = 00..00` yields the standard AES-256 all-zero
block `dc95c078...` as `nk0`, and `V+3 = 00..01`, `V+4 = 00..02` wrap directly onto the first two
counter blocks of the all-zero initial-state step (`nk1 = (step runZeroState0).1`,
`nv = (step runZeroState0).2.key.1`). -/
theorem sp80090a_ctrDrbg_wrapAround_step :
    let res := CtrDrbg.step ctrDrbgCounter aes256PairCipher wrapState0
    let zres := CtrDrbg.step ctrDrbgCounter aes256PairCipher runZeroState0
    res.1.toList = wrapOut ∧
    res.2.key.1.toList = wrapK0 ∧
    res.2.key.2.toList = runZeroOut0 ∧
    res.2.v.toList = runZeroK0_1 ∧
    res.2.key.2 = zres.1 ∧
    res.2.v = zres.2.key.1 := by
  have hctr2 : ctrDrbgCounter.next (ofBytes wrapV0Bytes) 2 = ofBytes one16Bytes :=
    block16_eq_ofBytes_of_toList_eq sp80090a_ctrDrbg_counter_wrapAround_blocks.2.2.2.2.2.1
  have hctr3 : ctrDrbgCounter.next (ofBytes wrapV0Bytes) 3 = ofBytes two16Bytes :=
    block16_eq_ofBytes_of_toList_eq sp80090a_ctrDrbg_counter_wrapAround_blocks.2.2.2.2.2.2
  have hwrap : CtrDrbg.step ctrDrbgCounter aes256PairCipher wrapState0 =
      (ofBytes wrapOut, ⟨(ofBytes wrapK0, ofBytes runZeroOut0), ofBytes runZeroK0_1⟩) := by
    refine step_eq_of_blocks
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel) ?_ ?_
    · rw [hctr2]; exact aes_zero_one
    · rw [hctr3]; exact aes_zero_two
  dsimp only
  rw [hwrap, runZero_step0]
  exact ⟨by decide, by decide, by decide, by decide, rfl, rfl⟩

/-! ### 5. 1-bit key and counter avalanche sensitivity -/

private def keyFlipOut : List Byte :=
  [0x0d, 0xbb, 0xc8, 0xe9, 0x42, 0x69, 0x65, 0xef,
   0xb4, 0x30, 0x28, 0xdb, 0x8f, 0x63, 0x0b, 0x62]

private def keyFlipK0 : List Byte :=
  [0x15, 0x65, 0xc0, 0x43, 0x7a, 0xe5, 0x1f, 0xb5,
   0xe0, 0x6c, 0x3d, 0x94, 0xcc, 0x51, 0x1c, 0xe4]

private def keyFlipK1 : List Byte :=
  [0x34, 0xa9, 0xc7, 0x35, 0x56, 0xad, 0xb6, 0x36,
   0x42, 0xf1, 0x97, 0x42, 0xa0, 0x13, 0xed, 0x85]

private def keyFlipV : List Byte :=
  [0x58, 0xb5, 0x2d, 0x7c, 0x4a, 0x92, 0x15, 0x5f,
   0xff, 0x0d, 0x59, 0x32, 0xe9, 0xd3, 0xec, 0xf2]

private def vFlipOut : List Byte :=
  [0xdd, 0x9e, 0x44, 0xa8, 0x08, 0xfb, 0x06, 0xd8,
   0x48, 0x3c, 0x2e, 0x19, 0x3a, 0x57, 0xec, 0xe6]

private def vFlipK0 : List Byte :=
  [0xa6, 0x88, 0xa3, 0x3a, 0x6f, 0x63, 0xc3, 0x27,
   0x01, 0xec, 0x8d, 0x63, 0x56, 0x36, 0x6d, 0xef]

private def vFlipK1 : List Byte :=
  [0x80, 0xc2, 0xf3, 0x51, 0x01, 0x5b, 0x61, 0x61,
   0xe6, 0x7c, 0xd7, 0x6c, 0x44, 0xd6, 0xaf, 0xca]

private def vFlipV : List Byte :=
  [0xb6, 0xf9, 0x4e, 0x07, 0x97, 0x1b, 0xee, 0xaf,
   0x99, 0xb2, 0x19, 0xc4, 0xd7, 0x47, 0x1a, 0x94]

private def byte0Flip16Bytes : List Byte :=
  [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- 1-bit key and counter avalanche sensitivity on `CtrDrbg.step`: flipping bit 0 of byte 0 of
`Key` or bit 0 of byte 0 of `V` on `(Key = 0^256, V = 0^128)` yields exact distinct output blocks
and separates all three components `(k0, k1, v)` of the updated state. -/
theorem sp80090a_ctrDrbg_key_and_counter_avalanche :
    let base := CtrDrbg.step ctrDrbgCounter aes256PairCipher runZeroState0
    let kFlipped := CtrDrbg.step ctrDrbgCounter aes256PairCipher
      ⟨(flipFirstFixedByte (ofBytes zero16Bytes), ofBytes zero16Bytes), ofBytes zero16Bytes⟩
    let vFlipped := CtrDrbg.step ctrDrbgCounter aes256PairCipher
      ⟨(ofBytes zero16Bytes, ofBytes zero16Bytes), flipFirstFixedByte (ofBytes zero16Bytes)⟩
    kFlipped.1.toList = keyFlipOut ∧
    kFlipped.2.key.1.toList = keyFlipK0 ∧
    kFlipped.2.key.2.toList = keyFlipK1 ∧
    kFlipped.2.v.toList = keyFlipV ∧
    kFlipped.1 ≠ base.1 ∧
    kFlipped.2.key.1 ≠ base.2.key.1 ∧
    kFlipped.2.key.2 ≠ base.2.key.2 ∧
    kFlipped.2.v ≠ base.2.v ∧
    vFlipped.1.toList = vFlipOut ∧
    vFlipped.2.key.1.toList = vFlipK0 ∧
    vFlipped.2.key.2.toList = vFlipK1 ∧
    vFlipped.2.v.toList = vFlipV ∧
    vFlipped.1 ≠ base.1 ∧
    vFlipped.2.key.1 ≠ base.2.key.1 ∧
    vFlipped.2.key.2 ≠ base.2.key.2 ∧
    vFlipped.2.v ≠ base.2.v := by
  have hflip : flipFirstFixedByte (ofBytes zero16Bytes : FixedBytes 16) =
      ofBytes byte0Flip16Bytes :=
    block16_eq_ofBytes_of_toList_eq (by decide)
  have hkStep : CtrDrbg.step ctrDrbgCounter aes256PairCipher
      ⟨(ofBytes byte0Flip16Bytes, ofBytes zero16Bytes), ofBytes zero16Bytes⟩ =
      (ofBytes keyFlipOut, ⟨(ofBytes keyFlipK0, ofBytes keyFlipK1), ofBytes keyFlipV⟩) :=
    step_eq_of_blocks
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
  have hvStep : CtrDrbg.step ctrDrbgCounter aes256PairCipher
      ⟨(ofBytes zero16Bytes, ofBytes zero16Bytes), ofBytes byte0Flip16Bytes⟩ =
      (ofBytes vFlipOut, ⟨(ofBytes vFlipK0, ofBytes vFlipK1), ofBytes vFlipV⟩) :=
    step_eq_of_blocks
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
      (by rw [aes256PairCipher_toList_eq_fast]; decide +kernel)
  dsimp only
  rw [hflip, hkStep, hvStep, runZero_step0]
  refine ⟨by decide, by decide, by decide, by decide,
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    by decide, by decide, by decide, by decide,
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    ofBytes_ne_of_list_ne rfl rfl (by decide),
    ofBytes_ne_of_list_ne rfl rfl (by decide)⟩

end CslibFrontierTests.Crypto.Vectors.SP80090ACtrDrbg
