/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.DataStructure.Memory.BitSlice
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Ring

/-!
# Pure tight bit-stream layout and invariants

This module defines the zero-slack ceiling word count `packedWords S w₁ w₂ = ⌈S * w₁ / w₂⌉`, the
continuous little-endian bit-stream read/write operations (`readBit`, `readWord`, `writeWord`) built
on `BitPackedArray.readBitSlice` and `BitPackedArray.writeBitSlice`, and the packed-memory invariant
`PackedMem` with canonical zero trailing bits (`TrailingZero`, `packMemPrefix`).

## Main definitions

* `Cslib.WordRAM.WordSize.packedWords`: tight ceiling word count `(S * w₁ + w₂ - 1) / w₂`.
* `Cslib.WordRAM.WordSize.readBit`, `Cslib.WordRAM.WordSize.readWord`,
  `Cslib.WordRAM.WordSize.writeWord`, `Cslib.WordRAM.WordSize.TrailingZero`,
  `Cslib.WordRAM.WordSize.PackedMem`, `Cslib.WordRAM.WordSize.packMemPrefix`: continuous
  little-endian bit-stream layout and canonical prefix packing.

## Main results

* `packedWords_zero`, `packedWords_mono`, `mul_le_mul_packedWords`, `bit_div_lt_packedWords`,
  `width_le_three_mul_half`, `packedWords_succ_le`, `mul_div_decomp`,
  `packedWords_eq_div_add_ite`: tight sizing, overflow-free division decomposition, and
  limb-capacity bounds.
* `readBit_eq_testBit`, `testBit_readWord`, `readBit_writeWord`: bit-level interface lemmas.
* `readWord_lt`, `readWord_writeWord_self`, `readWord_writeWord_of_ne`, `writeWord_lt_two_pow`,
  `writeWord_outside`, `readWord_congr`, `readWord_eq_readPacked`, `writeWord_eq_writePacked`,
  `PackedMem.write`, `PackedMem.congr`, `PackedMem.unique`, `packedMem_zero`, `packMemPrefix_spec`:
  pure bit-stream and invariant laws.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.DataStructure.Dictionary.WordRAM

/-! ## Section 1: Tight word-count and limb-capacity bounds -/

/-- Exact number of `w₂`-bit words `⌈S * w₁ / w₂⌉` storing `S` contiguous `w₁`-bit words with
zero trailing slack words. -/
@[expose] def packedWords (S w₁ w₂ : ℕ) : ℕ :=
  (S * w₁ + w₂ - 1) / w₂

/-- Zero logical words occupy zero physical words. -/
@[simp] theorem packedWords_zero (w₁ w₂ : ℕ) : packedWords 0 w₁ w₂ = 0 := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · simp [packedWords]
  · simp only [packedWords, Nat.zero_mul, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)

/-- `packedWords` is monotone in both the word count `S` and logical width `w₁`. -/
theorem packedWords_mono {S₁ S₂ w₁ w₁' w₂ : ℕ} (hS : S₁ ≤ S₂) (hw : w₁ ≤ w₁') :
    packedWords S₁ w₁ w₂ ≤ packedWords S₂ w₁' w₂ := by
  have h := BitPackedArray.packedWords_mono (w := w₂) hS hw
  simp only [BitPackedArray.packedWords, packedWords] at h ⊢
  omega

/-- Total active bits `S * w₁` never exceed `w₂ * packedWords S w₁ w₂` when `0 < w₂`. -/
theorem mul_le_mul_packedWords {S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) :
    S * w₁ ≤ w₂ * packedWords S w₁ w₂ := by
  rw [packedWords]
  stride_omega

/-- Every bit index `bit < S * w₁` falls in a physical word strictly below `packedWords S w₁ w₂`.
-/
theorem bit_div_lt_packedWords {S w₁ w₂ bit : ℕ} (hw₂ : 0 < w₂) (hbit : bit < S * w₁) :
    bit / w₂ < packedWords S w₁ w₂ := by
  rw [packedWords]
  have h := Nat.div_le_div_right (c := w₂) (show bit + w₂ ≤ S * w₁ + w₂ - 1 by omega)
  rw [Nat.add_div_right bit hw₂] at h
  omega

/-- Any logical width `w₁ ≤ C * w₂` fits in `3 * C` half-word (`2 ^ (w₂ / 2)`) limbs whenever
`2 ≤ w₂`, including odd widths such as `w₂ = 3` where `w₂ / 2 = 1`. -/
theorem width_le_three_mul_half {C w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    w₁ ≤ 3 * C * (w₂ / 2) := by
  calc w₁ ≤ C * w₂ := hC
    _ ≤ C * (3 * (w₂ / 2)) := Nat.mul_le_mul_left C (by omega)
    _ = 3 * C * (w₂ / 2) := by ring

/-- Extending the active prefix by one `w₁`-bit word (`w₁ ≤ C * w₂`) adds at most `C` physical
words. -/
theorem packedWords_succ_le {S w₁ w₂ C : ℕ} (hC : w₁ ≤ C * w₂) :
    packedWords (S + 1) w₁ w₂ ≤ packedWords S w₁ w₂ + C := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · simp [packedWords]
  · rw [packedWords, packedWords, ← Nat.add_mul_div_right _ _ hw₂]
    exact Nat.div_le_div_right (by
      rw [Nat.add_one_mul]
      omega)

/-! ## Section 2: Overflow-free offset decomposition for arbitrary `w₁` -/

/-- Overflow-free decomposition of `(N * w₁) / w₂` into `w₂`-quotient and remainder terms. -/
theorem mul_div_decomp {N w₁ w₂ : ℕ} (hw₂ : 0 < w₂) :
    (N * w₁) / w₂ = N * (w₁ / w₂) + ((N / w₂) * (w₁ % w₂) + ((N % w₂) * (w₁ % w₂)) / w₂) := by
  have h : N * w₁ = N * (w₁ % w₂) + (N * (w₁ / w₂)) * w₂ := by
    conv_lhs => rw [← Nat.div_add_mod w₁ w₂]
    ring
  rw [h, Nat.add_mul_div_right _ _ hw₂, Nat.add_comm, ← BitPackedArray.wordOffset_eq_mul_div hw₂]
  rfl

/-- Express `packedWords S w₁ w₂` as `(S * w₁) / w₂` plus `1` iff `(S * w₁) % w₂ ≠ 0`. -/
theorem packedWords_eq_div_add_ite {S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) :
    packedWords S w₁ w₂ = (S * w₁) / w₂ + if (S * w₁) % w₂ = 0 then 0 else 1 := by
  rw [packedWords]
  have := Nat.succ_mul (S * w₁ / w₂) w₂
  split_ifs <;> stride_omega

/-! ## Section 3: Pure continuous bit-stream layout -/

private theorem testBit_xor_field (word val a len bit : ℕ) :
    (word ^^^ ((((word >>> a) &&& (2 ^ len - 1)) ^^^ (val &&& (2 ^ len - 1))) <<< a)).testBit bit =
      if a ≤ bit ∧ bit < a + len then val.testBit (bit - a) else word.testBit bit := by
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases ha : a ≤ bit
  · by_cases hlt : bit - a < len
    · have hadd : a + (bit - a) = bit := by omega
      simp [ha, hlt, hadd, show bit < a + len by omega]
    · simp [ha, hlt, show ¬bit < a + len by omega]
  · simp [ha]

private theorem testBit_writeBitSlice {base wOff bOff k w₂ : ℕ} (hb : bOff < w₂) (hkw : k ≤ w₂)
    (mem : ℕ → ℕ) (val addr bit : ℕ) :
    (BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val addr).testBit bit =
      if base ≤ addr ∧ bit < w₂ ∧
          wOff * w₂ + bOff ≤ (addr - base) * w₂ + bit ∧
          (addr - base) * w₂ + bit < wOff * w₂ + bOff + k then
        val.testBit ((addr - base) * w₂ + bit - (wOff * w₂ + bOff))
      else
        (mem addr).testBit bit := by
  set k₀ := min k (w₂ - bOff)
  by_cases h0 : addr = base + wOff
  · subst h0
    have hne : base + wOff ≠ base + wOff + 1 := by omega
    simp only [BitPackedArray.writeBitSlice, Function.update_of_ne hne, Function.update_self,
      testBit_xor_field, Nat.add_sub_cancel_left]
    split_ifs <;> first | exact congrArg val.testBit (by omega) | rfl | omega
  · by_cases h1 : addr = base + wOff + 1
    · subst h1
      have hmul : (base + wOff + 1 - base) * w₂ = wOff * w₂ + w₂ := by
        rw [show base + wOff + 1 - base = wOff + 1 by omega, Nat.succ_mul]
      rw [BitPackedArray.writeBitSlice, Function.update_self, Function.update_of_ne h0,
        testBit_xor_field]
      simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, true_and, Nat.testBit_shiftRight, hmul]
      split_ifs <;> first | exact congrArg val.testBit (by omega) | rfl | omega
    · rw [BitPackedArray.writeBitSlice_outside h0 h1, eq_comm, ite_eq_right_iff]
      rintro ⟨hba, hbw, hlo, hhi⟩
      have := Nat.succ_mul wOff w₂
      rcases lt_or_gt_of_ne (show addr - base ≠ wOff by omega) with hlt | hgt <;> stride_omega

/-- Read global bit `bit` (`0`-indexed, little-endian within each `w₂`-bit word) from the packed
bit stream anchored at `base`. -/
@[expose] def readBit (base w₂ : ℕ) (mem : ℕ → ℕ) (bit : ℕ) : Bool :=
  BitPackedArray.readBitSlice base (bit / w₂) (bit % w₂) 1 w₂ mem = 1

/-- When `0 < w₂`, `readBit` inspects bit `bit % w₂` of word `base + bit / w₂`. -/
theorem readBit_eq_testBit {base w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (bit : ℕ) :
    readBit base w₂ mem bit = (mem (base + bit / w₂)).testBit (bit % w₂) := by
  have hlt := BitPackedArray.readBitSlice_lt base (bit / w₂) (bit % w₂) 1 w₂ mem
  have htb := BitPackedArray.testBit_readBitSlice (base := base) (wOff := bit / w₂)
    (Nat.mod_lt bit hw₂) hw₂ mem (j := 0) Nat.zero_lt_one
  rw [Nat.add_zero, Nat.div_add_mod'] at htb
  rw [readBit, ← htb]
  match h : BitPackedArray.readBitSlice base (bit / w₂) (bit % w₂) 1 w₂ mem with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => omega

private def readBits (base w₂ : ℕ) (mem : ℕ → ℕ) (pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    BitPackedArray.readBitSlice base (pos / w₂) (pos % w₂) 1 w₂ mem +
      2 * readBits base w₂ mem (pos + 1) k

private def writeBits (base w₂ : ℕ) (mem : ℕ → ℕ) (pos val : ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | k + 1 =>
    writeBits base w₂
      (BitPackedArray.writeBitSlice base (pos / w₂) (pos % w₂) 1 w₂ mem (val % 2))
      (pos + 1) (val / 2) k

private theorem testBit_readBits (base w₂ : ℕ) (mem : ℕ → ℕ) (pos k j : ℕ) :
    (readBits base w₂ mem pos k).testBit j = (decide (j < k) && readBit base w₂ mem (pos + j)) := by
  induction k generalizing pos j with
  | zero => simp [readBits]
  | succ k ih =>
    have hlt := BitPackedArray.readBitSlice_lt base (pos / w₂) (pos % w₂) 1 w₂ mem
    rw [readBits, Nat.add_comm, Nat.mul_comm]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.mul_add_mod_self_right, Nat.zero_lt_succ, decide_true,
        Nat.add_zero, Bool.true_and, readBit, decide_eq_decide]
      rw [Nat.mod_eq_of_lt (by simpa using hlt)]
    | succ j =>
      rw [Nat.testBit_succ, Nat.mul_comm _ 2, Nat.mul_add_div two_pos,
        Nat.div_eq_of_lt (by simpa using hlt), Nat.add_zero, ih, Nat.add_assoc]
      simp only [Nat.succ_lt_succ_iff, Nat.add_comm 1 j]

private theorem testBit_writeBits {base w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ)
    (pos val k addr bit : ℕ) :
    (writeBits base w₂ mem pos val k addr).testBit bit =
      if base ≤ addr ∧ bit < w₂ ∧
          pos ≤ (addr - base) * w₂ + bit ∧ (addr - base) * w₂ + bit < pos + k then
        val.testBit ((addr - base) * w₂ + bit - pos)
      else
        (mem addr).testBit bit := by
  induction k generalizing mem pos val with
  | zero => simp [writeBits]
  | succ k ih =>
    rw [writeBits, ih, testBit_writeBitSlice (Nat.mod_lt pos hw₂) hw₂, Nat.div_add_mod']
    split_ifs with h1 h2 h3
    · rw [Nat.testBit_div_two]
      congr 1
      omega
    · omega
    · have : (addr - base) * w₂ + bit = pos := by omega
      simp [this, Nat.testBit_zero]
    · omega
    · omega
    · rfl

/-- Read logical `w₁`-bit word `idx` from the tight packed bit stream anchored at `base`. -/
def readWord (base w₁ w₂ : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readBits base w₂ mem (idx * w₁) w₁

/-- Write the low `w₁` bits of `val` into logical word `idx` of the tight packed bit stream
anchored at `base`. -/
def writeWord (base w₁ w₂ : ℕ) (mem : ℕ → ℕ) (idx val : ℕ) : ℕ → ℕ :=
  writeBits base w₂ mem (idx * w₁) val w₁

/-- Bit-level characterization of `readWord`. -/
theorem testBit_readWord (base w₁ w₂ : ℕ) (mem : ℕ → ℕ) (idx j : ℕ) :
    (readWord base w₁ w₂ mem idx).testBit j =
      (decide (j < w₁) && readBit base w₂ mem (idx * w₁ + j)) :=
  testBit_readBits base w₂ mem (idx * w₁) w₁ j

/-- Bit-level characterization of `writeWord`. -/
theorem readBit_writeWord {base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (idx val bit : ℕ) :
    readBit base w₂ (writeWord base w₁ w₂ mem idx val) bit =
      if idx * w₁ ≤ bit ∧ bit < (idx + 1) * w₁ then
        val.testBit (bit - idx * w₁)
      else
        readBit base w₂ mem bit := by
  rw [readBit_eq_testBit hw₂, readBit_eq_testBit hw₂, writeWord, testBit_writeBits hw₂]
  simp only [Nat.le_add_right, Nat.add_sub_cancel_left, Nat.mod_lt bit hw₂, Nat.div_add_mod',
    true_and, Nat.add_one_mul]

/-- Every logical word returned by `readWord` fits in `w₁` bits. -/
theorem readWord_lt (base w₁ w₂ : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    readWord base w₁ w₂ mem idx < 2 ^ w₁ := by
  suffices readWord base w₁ w₂ mem idx % 2 ^ w₁ = readWord base w₁ w₂ mem idx by
    exact this ▸ Nat.mod_lt _ (Nat.two_pow_pos w₁)
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, testBit_readWord]
  by_cases hj : j < w₁ <;> simp [hj]

/-- Reading `idx` immediately after writing `val < 2 ^ w₁` at `idx` returns `val`. -/
theorem readWord_writeWord_self {base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (idx : ℕ)
    {val : ℕ} (hval : val < 2 ^ w₁) :
    readWord base w₁ w₂ (writeWord base w₁ w₂ mem idx val) idx = val := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, readBit_writeWord hw₂]
  by_cases hj : j < w₁
  · simp [hj, Nat.add_one_mul]
  · have hlt := hval.trans_le (Nat.pow_le_pow_right two_pos (Nat.not_lt.mp hj))
    simp [hj, Nat.testBit_lt_two_pow hlt]

/-- Writing logical word `idx` preserves every distinct logical word `idx' ≠ idx`. -/
theorem readWord_writeWord_of_ne {base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ)
    {idx idx' : ℕ} (hne : idx' ≠ idx) (val : ℕ) :
    readWord base w₁ w₂ (writeWord base w₁ w₂ mem idx val) idx' =
      readWord base w₁ w₂ mem idx' := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, testBit_readWord, readBit_writeWord hw₂]
  by_cases hj : j < w₁
  · have hout : ¬(idx * w₁ ≤ idx' * w₁ + j ∧ idx' * w₁ + j < (idx + 1) * w₁) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> stride_omega
    simp [hj, hout]
  · simp [hj]

/-- `writeWord` preserves the single-word bound `< 2 ^ w₂` at every address `addr`. -/
theorem writeWord_lt_two_pow {base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {mem : ℕ → ℕ} (idx val : ℕ)
    {addr : ℕ} (haddr : mem addr < 2 ^ w₂) :
    writeWord base w₁ w₂ mem idx val addr < 2 ^ w₂ := by
  suffices writeWord base w₁ w₂ mem idx val addr % 2 ^ w₂ =
      writeWord base w₁ w₂ mem idx val addr by
    exact this ▸ Nat.mod_lt _ (Nat.two_pow_pos w₂)
  refine Nat.eq_of_testBit_eq fun bit => ?_
  rw [Nat.testBit_mod_two_pow, writeWord, testBit_writeBits hw₂]
  by_cases hb : bit < w₂
  · simp [hb]
  · have hlt := haddr.trans_le (Nat.pow_le_pow_right two_pos (Nat.not_lt.mp hb))
    simp [hb, Nat.testBit_lt_two_pow hlt]

/-- Writing logical word `idx < S` leaves every address outside `[base, base + packedWords S w₁ w₂)`
unchanged. -/
theorem writeWord_outside {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < S) (val : ℕ) {addr : ℕ}
    (haddr : addr < base ∨ base + packedWords S w₁ w₂ ≤ addr) :
    writeWord base w₁ w₂ mem idx val addr = mem addr := by
  refine Nat.eq_of_testBit_eq fun bit => ?_
  rw [writeWord, testBit_writeBits hw₂, ite_eq_right_iff]
  rintro ⟨hba, _, _, hhi⟩
  have hmul := mul_le_mul_packedWords (S := S) (w₁ := w₁) hw₂
  have hge : w₂ * packedWords S w₁ w₂ ≤ (addr - base) * w₂ := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right w₂ (by omega)
  have hidx' : idx * w₁ + w₁ ≤ S * w₁ := by stride_omega
  omega

/-- `readWord` at `idx < S` depends only on addresses in `[base, base + packedWords S w₁ w₂)`. -/
theorem readWord_congr {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base ≤ addr → addr < base + packedWords S w₁ w₂ → mem₁ addr = mem₂ addr)
    {idx : ℕ} (hidx : idx < S) :
    readWord base w₁ w₂ mem₁ idx = readWord base w₁ w₂ mem₂ idx := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, testBit_readWord]
  by_cases hj : j < w₁
  · have hlt := bit_div_lt_packedWords hw₂ (show idx * w₁ + j < S * w₁ by stride_omega)
    simp [hj, readBit_eq_testBit hw₂, h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt base)]
  · simp [hj]

/-- When `w₁ ≤ w₂`, `readWord` agrees with `BitPackedArray.readPacked`. -/
theorem readWord_eq_readPacked {base w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    (mem : ℕ → ℕ) (idx : ℕ) :
    readWord base w₁ w₂ mem idx = BitPackedArray.readPacked base w₁ w₂ mem idx := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · obtain rfl := Nat.eq_zero_of_le_zero hle
    simp [readWord, readBits, BitPackedArray.readPacked, BitPackedArray.readBitSlice]
  · refine Nat.eq_of_testBit_eq fun j => ?_
    rw [testBit_readWord]
    by_cases hj : j < w₁
    · rw [BitPackedArray.readPacked, ← BitPackedArray.wordOffset_mul_add_bitOffset (w := w₂)]
      simp [hj, readBit_eq_testBit hw₂,
        BitPackedArray.testBit_readBitSlice (BitPackedArray.bitOffset_lt hw₂) hle mem hj]
    · have hlt := (BitPackedArray.readPacked_lt base w₁ w₂ mem idx).trans_le
        (Nat.pow_le_pow_right two_pos (Nat.not_lt.mp hj))
      simp [hj, Nat.testBit_lt_two_pow hlt]

/-- When `w₁ ≤ w₂`, `writeWord` agrees with `BitPackedArray.writePacked`. -/
theorem writeWord_eq_writePacked {base w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    (mem : ℕ → ℕ) (idx val : ℕ) :
    writeWord base w₁ w₂ mem idx val = BitPackedArray.writePacked base w₁ w₂ mem idx val := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · obtain rfl := Nat.eq_zero_of_le_zero hle
    simp [writeWord, writeBits, BitPackedArray.writePacked, BitPackedArray.writeBitSlice]
  · funext addr
    refine Nat.eq_of_testBit_eq fun bit => ?_
    rw [writeWord, BitPackedArray.writePacked, ← BitPackedArray.wordOffset_mul_add_bitOffset,
      testBit_writeBits hw₂, testBit_writeBitSlice (BitPackedArray.bitOffset_lt hw₂) hle]

/-! ## Section 4: Packed-memory invariants and prefix packing -/

/-- Unused trailing bits `[S * w₁, packedWords S w₁ w₂ * w₂)` in the final active word are zero. -/
@[expose] def TrailingZero (base S w₁ w₂ : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ bit, S * w₁ ≤ bit → bit < packedWords S w₁ w₂ * w₂ → readBit base w₂ mem bit = false

/-- Target memory `mem` tightly packs the active prefix `src[0, S)` of `w₁`-bit logical words
into `[base, base + packedWords S w₁ w₂)`, with words below `2 ^ w₂` and zero trailing bits. -/
structure PackedMem (base S w₁ w₂ : ℕ) (src mem : ℕ → ℕ) : Prop where
  /-- Every active index `i < S` decodes to `src i`. -/
  read_eq : ∀ i < S, readWord base w₁ w₂ mem i = src i
  /-- Every backing word in `[base, base + packedWords S w₁ w₂)` fits in `w₂` bits. -/
  mem_lt : ∀ addr, base ≤ addr → addr < base + packedWords S w₁ w₂ → mem addr < 2 ^ w₂
  /-- Unused trailing bits in the final active word are zero. -/
  trailing : TrailingZero base S w₁ w₂ mem

/-- `writeWord` updates `PackedMem` at `idx < S` and preserves canonical trailing zeros. -/
theorem PackedMem.write {base S w₁ w₂ : ℕ} {src mem : ℕ → ℕ}
    (h : PackedMem base S w₁ w₂ src mem) (hw₂ : 0 < w₂) {idx val : ℕ}
    (hidx : idx < S) (hval : val < 2 ^ w₁) :
    PackedMem base S w₁ w₂ (Function.update src idx val) (writeWord base w₁ w₂ mem idx val) where
  read_eq i hi := by
    rcases eq_or_ne i idx with rfl | hne
    · simpa only [Function.update_self] using readWord_writeWord_self hw₂ mem i hval
    · rw [Function.update_of_ne hne, readWord_writeWord_of_ne hw₂ mem hne val, h.read_eq i hi]
  mem_lt addr hlo hhi := writeWord_lt_two_pow hw₂ idx val (h.mem_lt addr hlo hhi)
  trailing bit hlo hhi := by
    rw [readBit_writeWord hw₂, ite_eq_right_iff.mpr (fun _ => by stride_omega)]
    exact h.trailing bit hlo hhi

/-- `PackedMem` depends only on addresses in `[base, base + packedWords S w₁ w₂)`. -/
theorem PackedMem.congr {base S w₁ w₂ : ℕ} {src mem₁ mem₂ : ℕ → ℕ}
    (h : PackedMem base S w₁ w₂ src mem₁) (hw₂ : 0 < w₂)
    (heq : ∀ addr, base ≤ addr → addr < base + packedWords S w₁ w₂ → mem₁ addr = mem₂ addr) :
    PackedMem base S w₁ w₂ src mem₂ where
  read_eq i hi := (readWord_congr hw₂ heq hi).symm.trans (h.read_eq i hi)
  mem_lt addr hlo hhi := heq addr hlo hhi ▸ h.mem_lt addr hlo hhi
  trailing bit hlo hhi := by
    have hlt : bit / w₂ < packedWords S w₁ w₂ := (Nat.div_lt_iff_lt_mul hw₂).mpr hhi
    rw [readBit_eq_testBit hw₂, ← heq _ (Nat.le_add_right _ _) (by omega), ← readBit_eq_testBit hw₂]
    exact h.trailing bit hlo hhi

/-- Two `PackedMem` representations of the same active slice agree word-for-word on
`[base, base + packedWords S w₁ w₂)`. -/
theorem PackedMem.unique {base S w₁ w₂ : ℕ} {src m₁ m₂ : ℕ → ℕ}
    (h₁ : PackedMem base S w₁ w₂ src m₁) (h₂ : PackedMem base S w₁ w₂ src m₂)
    {a : ℕ} (hlo : base ≤ a) (hhi : a < base + packedWords S w₁ w₂) : m₁ a = m₂ a := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · exact absurd (by simpa [packedWords] using hhi) (Nat.not_lt.mpr hlo)
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < w₂
  · set bit := (a - base) * w₂ + b
    have hr (m : ℕ → ℕ) : readBit base w₂ m bit = (m a).testBit b := by
      rw [readBit_eq_testBit hw₂, show bit / w₂ = a - base by stride_omega,
        show bit % w₂ = b by stride_omega, Nat.add_sub_cancel' hlo]
    rw [← hr m₁, ← hr m₂]
    by_cases hp : bit < S * w₁
    · have hw₁ : 0 < w₁ := Nat.pos_of_ne_zero fun h => by simp [h] at hp
      have hi : bit / w₁ < S := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have htb (m : ℕ → ℕ) : readBit base w₂ m bit =
          (readWord base w₁ w₂ m (bit / w₁)).testBit (bit % w₁) := by
        have hdm : bit / w₁ * w₁ + bit % w₁ = bit := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod _ _
        simp only [testBit_readWord, Nat.mod_lt _ hw₁, hdm, decide_true, Bool.true_and]
      rw [htb m₁, htb m₂, h₁.read_eq _ hi, h₂.read_eq _ hi]
    · have hpos_lt : bit < packedWords S w₁ w₂ * w₂ := by stride_omega
      rw [h₁.trailing _ (Nat.not_lt.mp hp) hpos_lt, h₂.trailing _ (Nat.not_lt.mp hp) hpos_lt]
  · have hpow : 2 ^ w₂ ≤ 2 ^ b := Nat.pow_le_pow_right two_pos (Nat.not_lt.mp hb)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (h₁.mem_lt a hlo hhi) hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (h₂.mem_lt a hlo hhi) hpow)]

/-- A zero-initialized segment `[base, base + packedWords S w₁ w₂)` packs the all-zero source
memory. -/
theorem packedMem_zero {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {mem : ℕ → ℕ}
    (hz : ∀ addr, base ≤ addr → addr < base + packedWords S w₁ w₂ → mem addr = 0) :
    PackedMem base S w₁ w₂ (fun _ => 0) mem where
  read_eq i hi := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [testBit_readWord, Nat.zero_testBit]
    by_cases hj : j < w₁
    · have hlt := bit_div_lt_packedWords hw₂ (show i * w₁ + j < S * w₁ by stride_omega)
      simp [hj, readBit_eq_testBit hw₂, hz _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt base)]
    · simp [hj]
  mem_lt addr hlo hhi := by
    rw [hz addr hlo hhi]
    exact Nat.two_pow_pos w₂
  trailing bit _ hhi := by
    have hlt : bit / w₂ < packedWords S w₁ w₂ := (Nat.div_lt_iff_lt_mul hw₂).mpr hhi
    simp [readBit_eq_testBit hw₂, hz _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt base)]

/-- Pack the first `k` `w₁`-bit words of `srcMem` into `[base, base + packedWords S w₁ w₂)`,
retaining `bgMem` outside that range. -/
@[expose] def packMemPrefix (base S w₁ w₂ : ℕ) (srcMem bgMem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun a => if base ≤ a ∧ a < base + packedWords S w₁ w₂ then 0 else bgMem a
  | k + 1 => writeWord base w₁ w₂ (packMemPrefix base S w₁ w₂ srcMem bgMem k) k (srcMem k)

/-- Packing the first `k ≤ S` words of `srcMem` yields a valid `PackedMem` image zeroed on `[k, S)`
whenever those `k` source words fit in `w₁` bits, and unconditionally keeps all `w₂`-bit memory
words bounded (given bounded `bgMem` outside the packed range) and preserves `bgMem` outside
`[base, base + packedWords S w₁ w₂)`. -/
theorem packMemPrefix_spec {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {srcMem bgMem : ℕ → ℕ} :
    ∀ k ≤ S,
      ((∀ i < k, Fits w₁ (srcMem i)) →
        PackedMem base S w₁ w₂ (fun i => if i < k then srcMem i else 0)
          (packMemPrefix base S w₁ w₂ srcMem bgMem k)) ∧
        ((∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a → Fits w₂ (bgMem a)) →
          ∀ a, Fits w₂ (packMemPrefix base S w₁ w₂ srcMem bgMem k a)) ∧
        (∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a →
          packMemPrefix base S w₁ w₂ srcMem bgMem k a = bgMem a)
  | 0, _ =>
    ⟨fun _ => packedMem_zero hw₂ fun a h1 h2 => by simp [packMemPrefix, h1, h2],
      fun hbg a => by
        dsimp only [packMemPrefix]
        split_ifs with h
        · exact fits_zero w₂
        · exact hbg a (by omega),
      fun a ha => by
        dsimp only [packMemPrefix]
        exact ite_eq_right (by omega)⟩
  | k + 1, hk => by
    obtain ⟨hp, hb, hout⟩ := packMemPrefix_spec (base := base) (S := S) (w₁ := w₁)
      (srcMem := srcMem) (bgMem := bgMem) hw₂ k (Nat.le_of_succ_le hk)
    refine ⟨fun hsrc => ?_,
      fun hbg a => writeWord_lt_two_pow hw₂ k (srcMem k) (hb hbg a),
      fun a ha => (writeWord_outside hw₂ _ hk _ ha).trans (hout a ha)⟩
    have hupd : Function.update (fun i => if i < k then srcMem i else 0) k (srcMem k) =
        fun i => if i < k + 1 then srcMem i else 0 := funext fun i => by
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Function.update_of_ne hik]
        split_ifs <;> first | rfl | omega
    exact hupd ▸ (hp fun i hi => hsrc i (Nat.lt_succ_of_lt hi)).write hw₂ hk
      (hsrc k (Nat.lt_succ_self k))

end Cslib.WordRAM.WordSize
