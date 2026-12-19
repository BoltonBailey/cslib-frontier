/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.SBox

/-!
# AES-128 and AES-256 block ciphers (FIPS 197)

This module formalizes the full AES-128 and AES-256 forward and inverse block ciphers and key
expansion routines of [NIST2023FIPS197], Sections 5.1–5.3, building directly on the `GF(2⁸)`
arithmetic and forward S-box of `CslibFrontier.Crypto.Primitives.BlockCipher.AES.SBox`.

The 4 × 4 byte state is stored in column-major order (FIPS 197 Section 3.4) as four 4-byte columns
(`Cslib.Crypto.AES.AESWord` inside `Cslib.Crypto.AES.AESState`). Exact two-sided invertibility is
proved for every round transformation (`invSubBytes`/`subBytes`, `invShiftRows`/`shiftRows`,
`invMixColumns`/`mixColumns`, and `addRoundKey`) and composed into exact two-sided block-cipher
invertibility for both AES-128 and AES-256 over all keys and all 16-byte blocks.

Rather than brute-forcing `256 ^ 4` column combinations, `invMixColumns_mixColumns` and
`mixColumns_invMixColumns` prove `GF(2⁸)` linearity (`mul_xor_left`) structurally over `AES.mul`
and combine it with eight single-byte (`< 256`) matrix-product identities verified by the kernel.

As a deliberate model boundary, this module is a total executable byte-level specification of
FIPS 197 AES-128 and AES-256; it does not cover AES-192, constant-time execution, machine cost,
or PRP security reductions.

## Main definitions

* `Cslib.Crypto.AES.invAffine`, `Cslib.Crypto.AES.invSbox`, `Cslib.Crypto.AES.invSboxTable`:
  the FIPS 197 Section 5.3.2 inverse S-box and Table 6 lookup table.
* `Cslib.Crypto.AES.AESWord`, `Cslib.Crypto.AES.AESState`: 4-byte columns and the 4 × 4
  column-major AES state matrix.
* `Cslib.Crypto.AES.subBytes`, `invSubBytes`, `shiftRows`, `invShiftRows`, `mixColumns`,
  `invMixColumns`, `addRoundKey`: the FIPS 197 round transformations.
* `Cslib.Crypto.AES.aes128ExpandKey`, `Cslib.Crypto.AES.aes256ExpandKey`: FIPS 197 Section 5.2
  key schedules (11 and 15 round keys respectively).
* `Cslib.Crypto.AES.aes128Encrypt`, `aes128Decrypt`, `aes256Encrypt`, `aes256Decrypt`: canonical
  AES-128 and AES-256 block encryption and decryption over `Cslib.Crypto.FixedBytes`.

## Main results

* `Cslib.Crypto.AES.invSbox_eq_invSboxTable`, `invSbox_sbox`, `sbox_invSbox`: agreement of
  `invSbox` with FIPS 197 Table 6 and two-sided inverse against `Cslib.Crypto.AES.sbox`.
* `Cslib.Crypto.AES.invSubBytes_subBytes`, `subBytes_invSubBytes`,
  `invShiftRows_shiftRows`, `shiftRows_invShiftRows`,
  `invMixColumns_mixColumns`, `mixColumns_invMixColumns`,
  `addRoundKey_addRoundKey`: exact invertibility of every AES round transformation.
* `Cslib.Crypto.AES.aes128Decrypt_aes128Encrypt`, `aes128Encrypt_aes128Decrypt`,
  `aes256Decrypt_aes256Encrypt`, `aes256Encrypt_aes256Decrypt`: exact two-sided invertibility of
  AES-128 and AES-256 for every key and every 16-byte block.

## References

* [National Institute of Standards and Technology, *Advanced Encryption Standard (AES)*, FIPS PUB
  197, updated May 2023][NIST2023FIPS197], Sections 3.4, 5.1–5.3, Tables 4–6, Appendices B and C.
-/

@[expose] public section

namespace Cslib.Crypto.AES

open Cslib.Crypto

/-! ### `GF(2⁸)` field bounds and linearity -/

/-- `xtime` always outputs a byte `< 256`. -/
theorem xtime_lt (a : ℕ) : xtime a < 256 :=
  Nat.mod_lt _ (by decide)

scoped grind_pattern xtime_lt => xtime a

private theorem mulAux_lt : ∀ (n a b : ℕ), a < 256 → mulAux n a b < 256
  | 0, _, _, _ => by simp [mulAux]
  | n + 1, a, b, ha => by
    unfold mulAux
    have h1 : (if b.testBit 0 = true then a else 0) < 2 ^ 8 := by
      split <;> omega
    exact Nat.xor_lt_two_pow h1 (mulAux_lt n (xtime a) (b >>> 1) (xtime_lt a))

/-- `GF(2⁸)` multiplication always outputs a byte `< 256`. -/
theorem mul_lt (a b : ℕ) : mul a b < 256 :=
  mulAux_lt 8 (a % 256) b (Nat.mod_lt _ (by decide))

scoped grind_pattern mul_lt => mul a b

/-- `xtime` is linear over bitwise XOR (`GF(2⁸)` addition). -/
theorem xtime_xor (a b : ℕ) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold xtime
  rw [show (256 : ℕ) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    cases a.testBit 7 <;> cases b.testBit 7 <;>
      simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_testBit] <;>
      cases decide (1 ≤ i) <;> cases a.testBit (i - 1) <;> cases b.testBit (i - 1) <;>
        cases Nat.testBit 283 i <;> rfl
  · simp [hi]

private theorem mulAux_xor_left : ∀ (n a₁ a₂ b : ℕ),
    mulAux n (a₁ ^^^ a₂) b = mulAux n a₁ b ^^^ mulAux n a₂ b
  | 0, _, _, _ => by simp [mulAux]
  | n + 1, a₁, a₂, b => by
    simp only [mulAux, xtime_xor, mulAux_xor_left n (xtime a₁) (xtime a₂) (b >>> 1)]
    cases b.testBit 0
    · simp
    · simp only [↓reduceIte]
      ac_rfl

/-- `GF(2⁸)` multiplication distributes over bitwise XOR on the left. -/
theorem mul_xor_left (a₁ a₂ b : ℕ) : mul (a₁ ^^^ a₂) b = mul a₁ b ^^^ mul a₂ b := by
  unfold mul
  have hmod : (a₁ ^^^ a₂) % 256 = a₁ % 256 ^^^ a₂ % 256 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (256 : ℕ) = 2 ^ 8 from rfl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
    by_cases hi : i < 8 <;> simp [hi]
  rw [hmod]
  exact mulAux_xor_left 8 (a₁ % 256) (a₂ % 256) b

/-! ### Inverse S-box (FIPS 197 Section 5.3.2 and Table 6) -/

/-- The inverse affine transformation of FIPS 197 Section 5.3.2. -/
def invAffine (b : ℕ) : ℕ :=
  rotr b 2 ^^^ rotr b 5 ^^^ rotr b 7 ^^^ 0x05

/-- **The AES inverse S-box**: inverse affine transformation followed by `GF(2⁸)` inversion
(with `0 ↦ 0`; FIPS 197 Section 5.3.2). -/
def invSbox (b : ℕ) : ℕ := inv (invAffine b)

/-- The inverse S-box lookup table of FIPS 197, Table 6: entry `16 x + y` is the value at row `x`,
column `y`. -/
def invSboxTable : List ℕ := [
  0x52, 0x09, 0x6A, 0xD5, 0x30, 0x36, 0xA5, 0x38, 0xBF, 0x40, 0xA3, 0x9E, 0x81, 0xF3, 0xD7, 0xFB,
  0x7C, 0xE3, 0x39, 0x82, 0x9B, 0x2F, 0xFF, 0x87, 0x34, 0x8E, 0x43, 0x44, 0xC4, 0xDE, 0xE9, 0xCB,
  0x54, 0x7B, 0x94, 0x32, 0xA6, 0xC2, 0x23, 0x3D, 0xEE, 0x4C, 0x95, 0x0B, 0x42, 0xFA, 0xC3, 0x4E,
  0x08, 0x2E, 0xA1, 0x66, 0x28, 0xD9, 0x24, 0xB2, 0x76, 0x5B, 0xA2, 0x49, 0x6D, 0x8B, 0xD1, 0x25,
  0x72, 0xF8, 0xF6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xD4, 0xA4, 0x5C, 0xCC, 0x5D, 0x65, 0xB6, 0x92,
  0x6C, 0x70, 0x48, 0x50, 0xFD, 0xED, 0xB9, 0xDA, 0x5E, 0x15, 0x46, 0x57, 0xA7, 0x8D, 0x9D, 0x84,
  0x90, 0xD8, 0xAB, 0x00, 0x8C, 0xBC, 0xD3, 0x0A, 0xF7, 0xE4, 0x58, 0x05, 0xB8, 0xB3, 0x45, 0x06,
  0xD0, 0x2C, 0x1E, 0x8F, 0xCA, 0x3F, 0x0F, 0x02, 0xC1, 0xAF, 0xBD, 0x03, 0x01, 0x13, 0x8A, 0x6B,
  0x3A, 0x91, 0x11, 0x41, 0x4F, 0x67, 0xDC, 0xEA, 0x97, 0xF2, 0xCF, 0xCE, 0xF0, 0xB4, 0xE6, 0x73,
  0x96, 0xAC, 0x74, 0x22, 0xE7, 0xAD, 0x35, 0x85, 0xE2, 0xF9, 0x37, 0xE8, 0x1C, 0x75, 0xDF, 0x6E,
  0x47, 0xF1, 0x1A, 0x71, 0x1D, 0x29, 0xC5, 0x89, 0x6F, 0xB7, 0x62, 0x0E, 0xAA, 0x18, 0xBE, 0x1B,
  0xFC, 0x56, 0x3E, 0x4B, 0xC6, 0xD2, 0x79, 0x20, 0x9A, 0xDB, 0xC0, 0xFE, 0x78, 0xCD, 0x5A, 0xF4,
  0x1F, 0xDD, 0xA8, 0x33, 0x88, 0x07, 0xC7, 0x31, 0xB1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xEC, 0x5F,
  0x60, 0x51, 0x7F, 0xA9, 0x19, 0xB5, 0x4A, 0x0D, 0x2D, 0xE5, 0x7A, 0x9F, 0x93, 0xC9, 0x9C, 0xEF,
  0xA0, 0xE0, 0x3B, 0x4D, 0xAE, 0x2A, 0xF5, 0xB0, 0xC8, 0xEB, 0xBB, 0x3C, 0x83, 0x53, 0x99, 0x61,
  0x17, 0x2B, 0x04, 0x7E, 0xBA, 0x77, 0xD6, 0x26, 0xE1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0C, 0x7D]

/-- `invSbox` agrees with FIPS 197 Table 6 (`invSboxTable`) on every byte. -/
theorem invSbox_eq_invSboxTable {b : ℕ} (hb : b < 256) :
    invSbox b = invSboxTable.getD b 0 := by
  have h : (List.range 256).all (fun n => invSbox n == invSboxTable.getD n 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

/-- Every entry of `sboxTable` at index `< 256` is strictly below `256`. -/
theorem sboxTable_getD_lt {b : ℕ} (hb : b < 256) : sboxTable.getD b 0 < 256 := by
  have h : (List.range 256).all (fun n => sboxTable.getD n 0 < 256) = true := by decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

/-- Every entry of `invSboxTable` at index `< 256` is strictly below `256`. -/
theorem invSboxTable_getD_lt {b : ℕ} (hb : b < 256) : invSboxTable.getD b 0 < 256 := by
  have h : (List.range 256).all (fun n => invSboxTable.getD n 0 < 256) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

/-- `invSbox` is a left inverse of `Cslib.Crypto.AES.sbox` on every byte `b < 256`. -/
@[scoped grind =] theorem invSbox_sbox {b : ℕ} (hb : b < 256) : invSbox (sbox b) = b := by
  rw [sbox_eq_sboxTable hb, invSbox_eq_invSboxTable (sboxTable_getD_lt hb)]
  have h : (List.range 256).all
      (fun n => invSboxTable.getD (sboxTable.getD n 0) 0 == n) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

/-- `Cslib.Crypto.AES.sbox` is a left inverse of `invSbox` on every byte `b < 256`. -/
@[scoped grind =] theorem sbox_invSbox {b : ℕ} (hb : b < 256) : sbox (invSbox b) = b := by
  rw [invSbox_eq_invSboxTable hb, sbox_eq_sboxTable (invSboxTable_getD_lt hb)]
  have h : (List.range 256).all
      (fun n => sboxTable.getD (invSboxTable.getD n 0) 0 == n) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

/-- Apply the AES forward S-box to a `Cslib.Crypto.Byte` via `sboxTable`. -/
def subByte (b : Byte) : Byte :=
  ⟨sboxTable.getD b.val 0, sboxTable_getD_lt b.isLt⟩

/-- Apply the AES inverse S-box to a `Cslib.Crypto.Byte` via `invSboxTable`. -/
def invSubByte (b : Byte) : Byte :=
  ⟨invSboxTable.getD b.val 0, invSboxTable_getD_lt b.isLt⟩

/-- `subByte` computes `Cslib.Crypto.AES.sbox`. -/
@[simp, scoped grind =] theorem subByte_val (b : Byte) : (subByte b).val = sbox b.val :=
  (sbox_eq_sboxTable b.isLt).symm

/-- `invSubByte` computes `Cslib.Crypto.AES.invSbox`. -/
@[simp, scoped grind =] theorem invSubByte_val (b : Byte) : (invSubByte b).val = invSbox b.val :=
  (invSbox_eq_invSboxTable b.isLt).symm

/-- `invSubByte` inverts `subByte` on every byte. -/
@[simp, scoped grind =] theorem invSubByte_subByte (b : Byte) : invSubByte (subByte b) = b :=
  Fin.ext (by rw [invSubByte_val, subByte_val, invSbox_sbox b.isLt])

/-- `subByte` inverts `invSubByte` on every byte. -/
@[simp, scoped grind =] theorem subByte_invSubByte (b : Byte) : subByte (invSubByte b) = b :=
  Fin.ext (by rw [subByte_val, invSubByte_val, sbox_invSbox b.isLt])

/-! ### AES column words and 4 × 4 column-major state (FIPS 197 Section 3.4) -/

/-- A 4-byte column of the AES state or 32-bit word of the AES key schedule. -/
@[ext]
structure AESWord where
  /-- Row 0 (byte 0). -/
  b0 : Byte
  /-- Row 1 (byte 1). -/
  b1 : Byte
  /-- Row 2 (byte 2). -/
  b2 : Byte
  /-- Row 3 (byte 3). -/
  b3 : Byte
  deriving DecidableEq, Repr

/-- The 4 × 4 AES state matrix in FIPS 197 Section 3.4 column-major order (four 4-byte columns). -/
@[ext]
structure AESState where
  /-- Column 0 (input bytes 0–3). -/
  c0 : AESWord
  /-- Column 1 (input bytes 4–7). -/
  c1 : AESWord
  /-- Column 2 (input bytes 8–11). -/
  c2 : AESWord
  /-- Column 3 (input bytes 12–15). -/
  c3 : AESWord
  deriving DecidableEq, Repr

/-- Load a 16-byte block into the 4 × 4 AES state in column-major order (FIPS 197 Section 3.4). -/
def AESState.ofFixedBytes (b : FixedBytes 16) : AESState :=
  { c0 := { b0 := b ⟨0, by decide⟩, b1 := b ⟨1, by decide⟩,
            b2 := b ⟨2, by decide⟩, b3 := b ⟨3, by decide⟩ }
    c1 := { b0 := b ⟨4, by decide⟩, b1 := b ⟨5, by decide⟩,
            b2 := b ⟨6, by decide⟩, b3 := b ⟨7, by decide⟩ }
    c2 := { b0 := b ⟨8, by decide⟩, b1 := b ⟨9, by decide⟩,
            b2 := b ⟨10, by decide⟩, b3 := b ⟨11, by decide⟩ }
    c3 := { b0 := b ⟨12, by decide⟩, b1 := b ⟨13, by decide⟩,
            b2 := b ⟨14, by decide⟩, b3 := b ⟨15, by decide⟩ } }

/-- Serialize an `AESState` as a 16-byte `FixedBytes 16` in column-major order. -/
def AESState.toFixedBytes (s : AESState) : FixedBytes 16 := fun i =>
  match i.val with
  | 0 => s.c0.b0
  | 1 => s.c0.b1
  | 2 => s.c0.b2
  | 3 => s.c0.b3
  | 4 => s.c1.b0
  | 5 => s.c1.b1
  | 6 => s.c1.b2
  | 7 => s.c1.b3
  | 8 => s.c2.b0
  | 9 => s.c2.b1
  | 10 => s.c2.b2
  | 11 => s.c2.b3
  | 12 => s.c3.b0
  | 13 => s.c3.b1
  | 14 => s.c3.b2
  | _ => s.c3.b3

/-- Loading a serialized state recovers the state identically. -/
@[simp, scoped grind =] theorem AESState.ofFixedBytes_toFixedBytes (s : AESState) :
    AESState.ofFixedBytes s.toFixedBytes = s := rfl

/-- Serializing a loaded 16-byte block recovers the block identically. -/
@[simp, scoped grind =] theorem AESState.toFixedBytes_ofFixedBytes (b : FixedBytes 16) :
    (AESState.ofFixedBytes b).toFixedBytes = b := by
  funext ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hv => omega

/-- Bytewise XOR of two 4-byte AES words. -/
def xorWord (u v : AESWord) : AESWord :=
  { b0 := xorByte u.b0 v.b0
    b1 := xorByte u.b1 v.b1
    b2 := xorByte u.b2 v.b2
    b3 := xorByte u.b3 v.b3 }

@[local simp, local grind =]
private theorem xorWord_cancel_right (u v : AESWord) : xorWord (xorWord u v) v = u := by
  cases u; cases v
  simp [xorWord]

/-- Cyclic one-byte upward rotation of a 4-byte word (`RotWord`, FIPS 197 Section 5.2). -/
def rotWord (w : AESWord) : AESWord :=
  { b0 := w.b1, b1 := w.b2, b2 := w.b3, b3 := w.b0 }

/-- Bytewise forward S-box substitution on a 4-byte word (`SubWord`, FIPS 197 Section 5.2). -/
def subWord (w : AESWord) : AESWord :=
  { b0 := subByte w.b0, b1 := subByte w.b1, b2 := subByte w.b2, b3 := subByte w.b3 }

/-- Bytewise inverse S-box substitution on a 4-byte word. -/
def invSubWord (w : AESWord) : AESWord :=
  { b0 := invSubByte w.b0, b1 := invSubByte w.b1, b2 := invSubByte w.b2, b3 := invSubByte w.b3 }

/-- Round-constant word `[rc, 0, 0, 0]` (`Rcon`, FIPS 197 Section 5.2). -/
def rconWord (rc : Byte) : AESWord :=
  { b0 := rc, b1 := 0, b2 := 0, b3 := 0 }

/-! ### Round transformations (FIPS 197 Sections 5.1 and 5.3) -/

/-- `SubBytes` transformation (FIPS 197 Section 5.1.1). -/
def subBytes (s : AESState) : AESState :=
  { c0 := subWord s.c0, c1 := subWord s.c1, c2 := subWord s.c2, c3 := subWord s.c3 }

/-- `InvSubBytes` transformation (FIPS 197 Section 5.3.2). -/
def invSubBytes (s : AESState) : AESState :=
  { c0 := invSubWord s.c0, c1 := invSubWord s.c1, c2 := invSubWord s.c2, c3 := invSubWord s.c3 }

/-- `InvSubBytes` inverts `SubBytes` on every state. -/
@[simp, scoped grind =] theorem invSubBytes_subBytes (s : AESState) :
    invSubBytes (subBytes s) = s := by
  cases s with | mk c0 c1 c2 c3 =>
    cases c0; cases c1; cases c2; cases c3
    simp [invSubBytes, subBytes, invSubWord, subWord]

/-- `SubBytes` inverts `InvSubBytes` on every state. -/
@[simp, scoped grind =] theorem subBytes_invSubBytes (s : AESState) :
    subBytes (invSubBytes s) = s := by
  cases s with | mk c0 c1 c2 c3 =>
    cases c0; cases c1; cases c2; cases c3
    simp [invSubBytes, subBytes, invSubWord, subWord]

/-- `ShiftRows` transformation (FIPS 197 Section 5.1.2): cyclically shifts row `r` left by `r`. -/
def shiftRows (s : AESState) : AESState :=
  { c0 := { b0 := s.c0.b0, b1 := s.c1.b1, b2 := s.c2.b2, b3 := s.c3.b3 }
    c1 := { b0 := s.c1.b0, b1 := s.c2.b1, b2 := s.c3.b2, b3 := s.c0.b3 }
    c2 := { b0 := s.c2.b0, b1 := s.c3.b1, b2 := s.c0.b2, b3 := s.c1.b3 }
    c3 := { b0 := s.c3.b0, b1 := s.c0.b1, b2 := s.c1.b2, b3 := s.c2.b3 } }

/-- `InvShiftRows` transformation (FIPS 197 Section 5.3.1): cyclically shifts row `r` right by
`r`. -/
def invShiftRows (s : AESState) : AESState :=
  { c0 := { b0 := s.c0.b0, b1 := s.c3.b1, b2 := s.c2.b2, b3 := s.c1.b3 }
    c1 := { b0 := s.c1.b0, b1 := s.c0.b1, b2 := s.c3.b2, b3 := s.c2.b3 }
    c2 := { b0 := s.c2.b0, b1 := s.c1.b1, b2 := s.c0.b2, b3 := s.c3.b3 }
    c3 := { b0 := s.c3.b0, b1 := s.c2.b1, b2 := s.c1.b2, b3 := s.c0.b3 } }

/-- `InvShiftRows` inverts `ShiftRows` on every state. -/
@[simp, scoped grind =] theorem invShiftRows_shiftRows (s : AESState) :
    invShiftRows (shiftRows s) = s := rfl

/-- `ShiftRows` inverts `InvShiftRows` on every state. -/
@[simp, scoped grind =] theorem shiftRows_invShiftRows (s : AESState) :
    shiftRows (invShiftRows s) = s := rfl

/-- `InvSubBytes` and `InvShiftRows` commute on every state. -/
theorem invSubBytes_invShiftRows_comm (s : AESState) :
    invSubBytes (invShiftRows s) = invShiftRows (invSubBytes s) := rfl

/-- `MixColumns` applied to a single 4-byte column (FIPS 197 Section 5.1.3). -/
def mixColumn (w : AESWord) : AESWord :=
  let a0 := w.b0.val
  let a1 := w.b1.val
  let a2 := w.b2.val
  let a3 := w.b3.val
  { b0 := ⟨mul a0 2 ^^^ mul a1 3 ^^^ a2 ^^^ a3,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 2) (mul_lt a1 3))
          w.b2.isLt) w.b3.isLt⟩
    b1 := ⟨a0 ^^^ mul a1 2 ^^^ mul a2 3 ^^^ a3,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) w.b0.isLt (mul_lt a1 2))
          (mul_lt a2 3)) w.b3.isLt⟩
    b2 := ⟨a0 ^^^ a1 ^^^ mul a2 2 ^^^ mul a3 3,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) w.b0.isLt w.b1.isLt)
          (mul_lt a2 2)) (mul_lt a3 3)⟩
    b3 := ⟨mul a0 3 ^^^ a1 ^^^ a2 ^^^ mul a3 2,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 3) w.b1.isLt)
          w.b2.isLt) (mul_lt a3 2)⟩ }

/-- `InvMixColumns` applied to a single 4-byte column (FIPS 197 Section 5.3.3). -/
def invMixColumn (w : AESWord) : AESWord :=
  let a0 := w.b0.val
  let a1 := w.b1.val
  let a2 := w.b2.val
  let a3 := w.b3.val
  { b0 := ⟨mul a0 0x0e ^^^ mul a1 0x0b ^^^ mul a2 0x0d ^^^ mul a3 0x09,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 0x0e)
          (mul_lt a1 0x0b)) (mul_lt a2 0x0d)) (mul_lt a3 0x09)⟩
    b1 := ⟨mul a0 0x09 ^^^ mul a1 0x0e ^^^ mul a2 0x0b ^^^ mul a3 0x0d,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 0x09)
          (mul_lt a1 0x0e)) (mul_lt a2 0x0b)) (mul_lt a3 0x0d)⟩
    b2 := ⟨mul a0 0x0d ^^^ mul a1 0x09 ^^^ mul a2 0x0e ^^^ mul a3 0x0b,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 0x0d)
          (mul_lt a1 0x09)) (mul_lt a2 0x0e)) (mul_lt a3 0x0b)⟩
    b3 := ⟨mul a0 0x0b ^^^ mul a1 0x0d ^^^ mul a2 0x09 ^^^ mul a3 0x0e,
      Nat.xor_lt_two_pow (n := 8)
        (Nat.xor_lt_two_pow (n := 8) (Nat.xor_lt_two_pow (n := 8) (mul_lt a0 0x0b)
          (mul_lt a1 0x0d)) (mul_lt a2 0x09)) (mul_lt a3 0x0e)⟩ }

private theorem invMix_mix_diag {x : ℕ} (hx : x < 256) :
    mul (mul x 2) 0x0e ^^^ mul x 0x0b ^^^ mul x 0x0d ^^^ mul (mul x 3) 0x09 = x := by
  have h : (List.range 256).all (fun n =>
      (mul (mul n 2) 0x0e ^^^ mul n 0x0b ^^^ mul n 0x0d ^^^ mul (mul n 3) 0x09) == n) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem invMix_mix_off1 {x : ℕ} (hx : x < 256) :
    mul (mul x 3) 0x0e ^^^ mul (mul x 2) 0x0b ^^^ mul x 0x0d ^^^ mul x 0x09 = 0 := by
  have h : (List.range 256).all (fun n =>
      (mul (mul n 3) 0x0e ^^^ mul (mul n 2) 0x0b ^^^ mul n 0x0d ^^^ mul n 0x09) == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem invMix_mix_off2 {x : ℕ} (hx : x < 256) :
    mul x 0x0e ^^^ mul (mul x 3) 0x0b ^^^ mul (mul x 2) 0x0d ^^^ mul x 0x09 = 0 := by
  have h : (List.range 256).all (fun n =>
      (mul n 0x0e ^^^ mul (mul n 3) 0x0b ^^^ mul (mul n 2) 0x0d ^^^ mul n 0x09) == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem invMix_mix_off3 {x : ℕ} (hx : x < 256) :
    mul x 0x0e ^^^ mul x 0x0b ^^^ mul (mul x 3) 0x0d ^^^ mul (mul x 2) 0x09 = 0 := by
  have h : (List.range 256).all (fun n =>
      (mul n 0x0e ^^^ mul n 0x0b ^^^ mul (mul n 3) 0x0d ^^^ mul (mul n 2) 0x09) == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem mix_invMix_diag {x : ℕ} (hx : x < 256) :
    mul (mul x 0x0e) 2 ^^^ mul (mul x 0x09) 3 ^^^ mul x 0x0d ^^^ mul x 0x0b = x := by
  have h : (List.range 256).all (fun n =>
      (mul (mul n 0x0e) 2 ^^^ mul (mul n 0x09) 3 ^^^ mul n 0x0d ^^^ mul n 0x0b) == n) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem mix_invMix_off1 {x : ℕ} (hx : x < 256) :
    mul (mul x 0x0b) 2 ^^^ mul (mul x 0x0e) 3 ^^^ mul x 0x09 ^^^ mul x 0x0d = 0 := by
  have h : (List.range 256).all (fun n =>
      (mul (mul n 0x0b) 2 ^^^ mul (mul n 0x0e) 3 ^^^ mul n 0x09 ^^^ mul n 0x0d) == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem mix_invMix_off2 {x : ℕ} (hx : x < 256) :
    mul (mul x 0x0d) 2 ^^^ mul (mul x 0x0b) 3 ^^^ mul x 0x0e ^^^ mul x 0x09 = 0 := by
  have h : (List.range 256).all (fun n =>
      (mul (mul n 0x0d) 2 ^^^ mul (mul n 0x0b) 3 ^^^ mul n 0x0e ^^^ mul n 0x09) == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem mix_invMix_off3 {x : ℕ} (hx : x < 256) :
    mul (mul x 0x09) 2 ^^^ mul (mul x 0x0d) 3 ^^^ mul x 0x0b ^^^ mul x 0x0e = 0 := by
  have h : (List.range 256).all (fun n =>
      (mul (mul n 0x09) 2 ^^^ mul (mul n 0x0d) 3 ^^^ mul n 0x0b ^^^ mul n 0x0e) == 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h x (List.mem_range.2 hx)

private theorem invMix_mix_row {a b c d : ℕ} (ha : a < 256) (hb : b < 256)
    (hc : c < 256) (hd : d < 256) :
    mul (mul a 2 ^^^ mul b 3 ^^^ c ^^^ d) 0x0e ^^^
      mul (a ^^^ mul b 2 ^^^ mul c 3 ^^^ d) 0x0b ^^^
      mul (a ^^^ b ^^^ mul c 2 ^^^ mul d 3) 0x0d ^^^
      mul (mul a 3 ^^^ b ^^^ c ^^^ mul d 2) 0x09 = a := by
  simp only [mul_xor_left]
  have hrearrange :
      mul (mul a 2) 0x0e ^^^ mul (mul b 3) 0x0e ^^^ mul c 0x0e ^^^ mul d 0x0e ^^^
        (mul a 0x0b ^^^ mul (mul b 2) 0x0b ^^^ mul (mul c 3) 0x0b ^^^ mul d 0x0b) ^^^
        (mul a 0x0d ^^^ mul b 0x0d ^^^ mul (mul c 2) 0x0d ^^^ mul (mul d 3) 0x0d) ^^^
        (mul (mul a 3) 0x09 ^^^ mul b 0x09 ^^^ mul c 0x09 ^^^ mul (mul d 2) 0x09) =
      (mul (mul a 2) 0x0e ^^^ mul a 0x0b ^^^ mul a 0x0d ^^^ mul (mul a 3) 0x09) ^^^
        (mul (mul b 3) 0x0e ^^^ mul (mul b 2) 0x0b ^^^ mul b 0x0d ^^^ mul b 0x09) ^^^
        (mul c 0x0e ^^^ mul (mul c 3) 0x0b ^^^ mul (mul c 2) 0x0d ^^^ mul c 0x09) ^^^
        (mul d 0x0e ^^^ mul d 0x0b ^^^ mul (mul d 3) 0x0d ^^^ mul (mul d 2) 0x09) := by
    ac_rfl
  rw [hrearrange, invMix_mix_diag ha, invMix_mix_off1 hb, invMix_mix_off2 hc, invMix_mix_off3 hd]
  simp

private theorem mix_invMix_row {a b c d : ℕ} (ha : a < 256) (hb : b < 256)
    (hc : c < 256) (hd : d < 256) :
    mul (mul a 0x0e ^^^ mul b 0x0b ^^^ mul c 0x0d ^^^ mul d 0x09) 2 ^^^
      mul (mul a 0x09 ^^^ mul b 0x0e ^^^ mul c 0x0b ^^^ mul d 0x0d) 3 ^^^
      (mul a 0x0d ^^^ mul b 0x09 ^^^ mul c 0x0e ^^^ mul d 0x0b) ^^^
      (mul a 0x0b ^^^ mul b 0x0d ^^^ mul c 0x09 ^^^ mul d 0x0e) = a := by
  simp only [mul_xor_left]
  have hrearrange :
      mul (mul a 0x0e) 2 ^^^ mul (mul b 0x0b) 2 ^^^ mul (mul c 0x0d) 2 ^^^ mul (mul d 0x09) 2 ^^^
        (mul (mul a 0x09) 3 ^^^ mul (mul b 0x0e) 3 ^^^ mul (mul c 0x0b) 3 ^^^
          mul (mul d 0x0d) 3) ^^^
        (mul a 0x0d ^^^ mul b 0x09 ^^^ mul c 0x0e ^^^ mul d 0x0b) ^^^
        (mul a 0x0b ^^^ mul b 0x0d ^^^ mul c 0x09 ^^^ mul d 0x0e) =
      (mul (mul a 0x0e) 2 ^^^ mul (mul a 0x09) 3 ^^^ mul a 0x0d ^^^ mul a 0x0b) ^^^
        (mul (mul b 0x0b) 2 ^^^ mul (mul b 0x0e) 3 ^^^ mul b 0x09 ^^^ mul b 0x0d) ^^^
        (mul (mul c 0x0d) 2 ^^^ mul (mul c 0x0b) 3 ^^^ mul c 0x0e ^^^ mul c 0x09) ^^^
        (mul (mul d 0x09) 2 ^^^ mul (mul d 0x0d) 3 ^^^ mul d 0x0b ^^^ mul d 0x0e) := by
    ac_rfl
  rw [hrearrange, mix_invMix_diag ha, mix_invMix_off1 hb, mix_invMix_off2 hc, mix_invMix_off3 hd]
  simp

private theorem mixColumn_rotWord (w : AESWord) :
    mixColumn (rotWord w) = rotWord (mixColumn w) := by
  cases w
  ext <;> simp only [mixColumn, rotWord] <;> ac_rfl

private theorem invMixColumn_rotWord (w : AESWord) :
    invMixColumn (rotWord w) = rotWord (invMixColumn w) := by
  cases w
  ext <;> simp only [invMixColumn, rotWord] <;> ac_rfl

private theorem invMixColumn_mixColumn_b0 (w : AESWord) :
    (invMixColumn (mixColumn w)).b0 = w.b0 :=
  Fin.ext (invMix_mix_row w.b0.isLt w.b1.isLt w.b2.isLt w.b3.isLt)

private theorem mixColumn_invMixColumn_b0 (w : AESWord) :
    (mixColumn (invMixColumn w)).b0 = w.b0 :=
  Fin.ext (mix_invMix_row w.b0.isLt w.b1.isLt w.b2.isLt w.b3.isLt)

/-- `invMixColumn` inverts `mixColumn` on every 4-byte column. -/
@[simp, scoped grind =] theorem invMixColumn_mixColumn (w : AESWord) :
    invMixColumn (mixColumn w) = w := by
  have h0 := invMixColumn_mixColumn_b0 w
  have h1 := invMixColumn_mixColumn_b0 (rotWord w)
  have h2 := invMixColumn_mixColumn_b0 (rotWord (rotWord w))
  have h3 := invMixColumn_mixColumn_b0 (rotWord (rotWord (rotWord w)))
  simp only [mixColumn_rotWord, invMixColumn_rotWord] at h1 h2 h3
  simp only [rotWord] at h1 h2 h3
  exact AESWord.ext h0 h1 h2 h3

/-- `mixColumn` inverts `invMixColumn` on every 4-byte column. -/
@[simp, scoped grind =] theorem mixColumn_invMixColumn (w : AESWord) :
    mixColumn (invMixColumn w) = w := by
  have h0 := mixColumn_invMixColumn_b0 w
  have h1 := mixColumn_invMixColumn_b0 (rotWord w)
  have h2 := mixColumn_invMixColumn_b0 (rotWord (rotWord w))
  have h3 := mixColumn_invMixColumn_b0 (rotWord (rotWord (rotWord w)))
  simp only [mixColumn_rotWord, invMixColumn_rotWord] at h1 h2 h3
  simp only [rotWord] at h1 h2 h3
  exact AESWord.ext h0 h1 h2 h3

/-- `MixColumns` transformation across all four columns (FIPS 197 Section 5.1.3). -/
def mixColumns (s : AESState) : AESState :=
  { c0 := mixColumn s.c0, c1 := mixColumn s.c1, c2 := mixColumn s.c2, c3 := mixColumn s.c3 }

/-- `InvMixColumns` transformation across all four columns (FIPS 197 Section 5.3.3). -/
def invMixColumns (s : AESState) : AESState :=
  { c0 := invMixColumn s.c0, c1 := invMixColumn s.c1,
    c2 := invMixColumn s.c2, c3 := invMixColumn s.c3 }

/-- `InvMixColumns` inverts `MixColumns` on every 16-byte AES state. -/
@[simp, scoped grind =] theorem invMixColumns_mixColumns (s : AESState) :
    invMixColumns (mixColumns s) = s := by
  cases s
  simp [invMixColumns, mixColumns]

/-- `MixColumns` inverts `InvMixColumns` on every 16-byte AES state. -/
@[simp, scoped grind =] theorem mixColumns_invMixColumns (s : AESState) :
    mixColumns (invMixColumns s) = s := by
  cases s
  simp [invMixColumns, mixColumns]

/-- `AddRoundKey` transformation (FIPS 197 Section 5.1.4): XORs the state with a round key. -/
def addRoundKey (s rk : AESState) : AESState :=
  { c0 := xorWord s.c0 rk.c0
    c1 := xorWord s.c1 rk.c1
    c2 := xorWord s.c2 rk.c2
    c3 := xorWord s.c3 rk.c3 }

/-- `AddRoundKey` is self-inverse on every state and round key. -/
@[simp, scoped grind =] theorem addRoundKey_addRoundKey (s rk : AESState) :
    addRoundKey (addRoundKey s rk) rk = s := by
  cases s; cases rk
  simp [addRoundKey]

/-! ### Key expansion (FIPS 197 Section 5.2) -/

/-- Advance one AES-128 round key using round constant `rc` (FIPS 197 Section 5.2, `Nk = 4`). -/
def aes128NextKey (rk : AESState) (rc : Byte) : AESState :=
  let w0 := xorWord rk.c0 (xorWord (subWord (rotWord rk.c3)) (rconWord rc))
  let w1 := xorWord rk.c1 w0
  let w2 := xorWord rk.c2 w1
  let w3 := xorWord rk.c3 w2
  { c0 := w0, c1 := w1, c2 := w2, c3 := w3 }

/-- FIPS 197 Section 5.2 AES-128 key expansion: produces the 11 round keys `[k0, …, k10]`. -/
def aes128ExpandKey (key : FixedBytes 16) : List AESState :=
  let k0 := AESState.ofFixedBytes key
  let k1 := aes128NextKey k0 0x01
  let k2 := aes128NextKey k1 0x02
  let k3 := aes128NextKey k2 0x04
  let k4 := aes128NextKey k3 0x08
  let k5 := aes128NextKey k4 0x10
  let k6 := aes128NextKey k5 0x20
  let k7 := aes128NextKey k6 0x40
  let k8 := aes128NextKey k7 0x80
  let k9 := aes128NextKey k8 0x1b
  let k10 := aes128NextKey k9 0x36
  [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]

/-- `aes128ExpandKey` always produces exactly 11 round keys. -/
@[simp, scoped grind =] theorem length_aes128ExpandKey (key : FixedBytes 16) :
    (aes128ExpandKey key).length = 11 := rfl

/-- Advance an even AES-256 round key (`i % 8 = 0`, applying `SubWord ∘ RotWord` and `Rcon`). -/
def aes256NextEvenKey (prev2 prev1 : AESState) (rc : Byte) : AESState :=
  let w0 := xorWord prev2.c0 (xorWord (subWord (rotWord prev1.c3)) (rconWord rc))
  let w1 := xorWord prev2.c1 w0
  let w2 := xorWord prev2.c2 w1
  let w3 := xorWord prev2.c3 w2
  { c0 := w0, c1 := w1, c2 := w2, c3 := w3 }

/-- Advance an odd AES-256 round key (`i % 8 = 4`, applying `SubWord` without `RotWord` or
`Rcon`). -/
def aes256NextOddKey (prev2 prev1 : AESState) : AESState :=
  let w0 := xorWord prev2.c0 (subWord prev1.c3)
  let w1 := xorWord prev2.c1 w0
  let w2 := xorWord prev2.c2 w1
  let w3 := xorWord prev2.c3 w2
  { c0 := w0, c1 := w1, c2 := w2, c3 := w3 }

/-- FIPS 197 Section 5.2 AES-256 key expansion: produces the 15 round keys `[k0, …, k14]`. -/
def aes256ExpandKey (key : FixedBytes 32) : List AESState :=
  let k0 := AESState.ofFixedBytes (fun i => key ⟨i.val, by omega⟩)
  let k1 := AESState.ofFixedBytes (fun i => key ⟨16 + i.val, by omega⟩)
  let k2 := aes256NextEvenKey k0 k1 0x01
  let k3 := aes256NextOddKey k1 k2
  let k4 := aes256NextEvenKey k2 k3 0x02
  let k5 := aes256NextOddKey k3 k4
  let k6 := aes256NextEvenKey k4 k5 0x04
  let k7 := aes256NextOddKey k5 k6
  let k8 := aes256NextEvenKey k6 k7 0x08
  let k9 := aes256NextOddKey k7 k8
  let k10 := aes256NextEvenKey k8 k9 0x10
  let k11 := aes256NextOddKey k9 k10
  let k12 := aes256NextEvenKey k10 k11 0x20
  let k13 := aes256NextOddKey k11 k12
  let k14 := aes256NextEvenKey k12 k13 0x40
  [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14]

/-- `aes256ExpandKey` always produces exactly 15 round keys. -/
@[simp, scoped grind =] theorem length_aes256ExpandKey (key : FixedBytes 32) :
    (aes256ExpandKey key).length = 15 := rfl

/-! ### Generic round schedule and AES-128 / AES-256 ciphers (FIPS 197 Sections 5.1 & 5.3) -/

/-- One full AES forward round (`SubBytes`, `ShiftRows`, `MixColumns`, `AddRoundKey`). -/
def aesForwardRound (s rk : AESState) : AESState :=
  addRoundKey (mixColumns (shiftRows (subBytes s))) rk

/-- One full AES inverse round (`AddRoundKey`, `InvMixColumns`, `InvShiftRows`, `InvSubBytes`). -/
def aesInverseRound (rk s : AESState) : AESState :=
  invSubBytes (invShiftRows (invMixColumns (addRoundKey s rk)))

@[local simp, local grind =]
private theorem aesInverseRound_aesForwardRound (s rk : AESState) :
    aesInverseRound rk (aesForwardRound s rk) = s := by
  simp [aesInverseRound, aesForwardRound]

@[local simp, local grind =]
private theorem aesForwardRound_aesInverseRound (s rk : AESState) :
    aesForwardRound (aesInverseRound rk s) rk = s := by
  simp [aesInverseRound, aesForwardRound]

private theorem foldr_inv_foldl_fwd (rks : List AESState) (s : AESState) :
    rks.foldr aesInverseRound (rks.foldl aesForwardRound s) = s := by
  induction rks generalizing s with
  | nil => rfl
  | cons rk rks ih =>
    simp [ih]

private theorem foldl_fwd_foldr_inv (rks : List AESState) (s : AESState) :
    rks.foldl aesForwardRound (rks.foldr aesInverseRound s) = s := by
  induction rks generalizing s with
  | nil => rfl
  | cons rk rks ih =>
    simp [ih]

/-- Generic FIPS 197 forward cipher over initial key `rk0`, middle round keys `midKeys`, and final
round key `rkFinal`. -/
def aesEncryptWithKeys (rk0 : AESState) (midKeys : List AESState) (rkFinal : AESState)
    (s : AESState) : AESState :=
  let s0 := addRoundKey s rk0
  let sMid := midKeys.foldl aesForwardRound s0
  addRoundKey (shiftRows (subBytes sMid)) rkFinal

/-- Generic FIPS 197 inverse cipher over initial key `rk0`, middle round keys `midKeys`, and final
round key `rkFinal`. Because `InvShiftRows` and `InvSubBytes` commute, this matches FIPS 197
Algorithm 3 (`InvCipher`) identically. -/
def aesDecryptWithKeys (rk0 : AESState) (midKeys : List AESState) (rkFinal : AESState)
    (s : AESState) : AESState :=
  let s0 := invSubBytes (invShiftRows (addRoundKey s rkFinal))
  let sMid := midKeys.foldr aesInverseRound s0
  addRoundKey sMid rk0

/-- `aesDecryptWithKeys` is a left inverse of `aesEncryptWithKeys` for any key schedule. -/
@[simp, scoped grind =] theorem aesDecryptWithKeys_aesEncryptWithKeys (rk0 : AESState)
    (midKeys : List AESState) (rkFinal s : AESState) :
    aesDecryptWithKeys rk0 midKeys rkFinal (aesEncryptWithKeys rk0 midKeys rkFinal s) = s := by
  simp [aesDecryptWithKeys, aesEncryptWithKeys, foldr_inv_foldl_fwd]

/-- `aesEncryptWithKeys` is a left inverse of `aesDecryptWithKeys` for any key schedule. -/
@[simp, scoped grind =] theorem aesEncryptWithKeys_aesDecryptWithKeys (rk0 : AESState)
    (midKeys : List AESState) (rkFinal s : AESState) :
    aesEncryptWithKeys rk0 midKeys rkFinal (aesDecryptWithKeys rk0 midKeys rkFinal s) = s := by
  simp [aesDecryptWithKeys, aesEncryptWithKeys, foldl_fwd_foldr_inv]

/-- Canonical FIPS 197 **AES-128 block encryption** on 16-byte key and 16-byte plaintext block. -/
def aes128Encrypt (key block : FixedBytes 16) : FixedBytes 16 :=
  match aes128ExpandKey key with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] =>
    (aesEncryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9] k10
      (AESState.ofFixedBytes block)).toFixedBytes
  | _ => block

/-- Canonical FIPS 197 **AES-128 block decryption** on 16-byte key and 16-byte ciphertext block. -/
def aes128Decrypt (key block : FixedBytes 16) : FixedBytes 16 :=
  match aes128ExpandKey key with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] =>
    (aesDecryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9] k10
      (AESState.ofFixedBytes block)).toFixedBytes
  | _ => block

/-- Canonical FIPS 197 **AES-256 block encryption** on 32-byte key and 16-byte plaintext block. -/
def aes256Encrypt (key : FixedBytes 32) (block : FixedBytes 16) : FixedBytes 16 :=
  match aes256ExpandKey key with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] =>
    (aesEncryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13] k14
      (AESState.ofFixedBytes block)).toFixedBytes
  | _ => block

/-- Canonical FIPS 197 **AES-256 block decryption** on 32-byte key and 16-byte ciphertext block. -/
def aes256Decrypt (key : FixedBytes 32) (block : FixedBytes 16) : FixedBytes 16 :=
  match aes256ExpandKey key with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] =>
    (aesDecryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13] k14
      (AESState.ofFixedBytes block)).toFixedBytes
  | _ => block

/-- **Exact AES-128 decryption-encryption invertibility**: decrypting an AES-128 ciphertext
recovers the original 16-byte plaintext block for every key and every block. -/
@[simp, scoped grind =] theorem aes128Decrypt_aes128Encrypt (key block : FixedBytes 16) :
    aes128Decrypt key (aes128Encrypt key block) = block := by
  simp [aes128Decrypt, aes128Encrypt, aes128ExpandKey]

/-- **Exact AES-128 encryption-decryption invertibility**: encrypting a decrypted AES-128 block
recovers the original 16-byte ciphertext block for every key and every block. -/
@[simp, scoped grind =] theorem aes128Encrypt_aes128Decrypt (key block : FixedBytes 16) :
    aes128Encrypt key (aes128Decrypt key block) = block := by
  simp [aes128Decrypt, aes128Encrypt, aes128ExpandKey]

/-- **Exact AES-256 decryption-encryption invertibility**: decrypting an AES-256 ciphertext
recovers the original 16-byte plaintext block for every 32-byte key and every 16-byte block. -/
@[simp, scoped grind =] theorem aes256Decrypt_aes256Encrypt (key : FixedBytes 32)
    (block : FixedBytes 16) :
    aes256Decrypt key (aes256Encrypt key block) = block := by
  simp [aes256Decrypt, aes256Encrypt, aes256ExpandKey]

/-- **Exact AES-256 encryption-decryption invertibility**: encrypting a decrypted AES-256 block
recovers the original 16-byte ciphertext block for every 32-byte key and every 16-byte block. -/
@[simp, scoped grind =] theorem aes256Encrypt_aes256Decrypt (key : FixedBytes 32)
    (block : FixedBytes 16) :
    aes256Encrypt key (aes256Decrypt key block) = block := by
  simp [aes256Decrypt, aes256Encrypt, aes256ExpandKey]

end Cslib.Crypto.AES
