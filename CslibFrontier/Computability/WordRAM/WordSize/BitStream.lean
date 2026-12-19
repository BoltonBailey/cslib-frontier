/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Multiword.Digits
public import CslibFrontier.Computability.WordRAM.StoreFree
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tight unaligned bit-stream load, store, and packed-boundary helpers

This original module packs `S` contiguous `w₁`-bit logical words into the bit prefix
`[0, S * w₁)` of `packedWords S w₁ w₂ = ⌈S * w₁ / w₂⌉` consecutive `w₂`-bit physical words starting
at `base`, with zero trailing slack words beyond ceiling division.

Unlike `BitPackedArray.packedWords` (which adds two slack words and unconditionally touches the
second word of every pair), the runtime-width `Basis.exact` slice routines here branch on whether
`highWidth` is positive so that `addr₀ + 1` is neither computed to overflow `2 ^ w₂` nor accessed
when `bOff + k ≤ w₂`, and perform no memory accesses when `k = 0`. Programs target `Basis.exact`
and transfer to `Basis.standard` via `Basis.Simulates.exactStandard` (`ExecBounded.mapSimulates`).

## Main definitions

* `Cslib.WordRAM.WordSize.packedWords`: tight ceiling word count `(S * w₁ + w₂ - 1) / w₂`.
* `Cslib.WordRAM.WordSize.readBit`, `Cslib.WordRAM.WordSize.readWord`,
  `Cslib.WordRAM.WordSize.writeWord`, `Cslib.WordRAM.WordSize.TrailingZero`,
  `Cslib.WordRAM.WordSize.PackedMem`: continuous little-endian bit-stream layout built on
  `BitPackedArray.readBitSlice` and `BitPackedArray.writeBitSlice`.
* `Cslib.WordRAM.WordSize.readSliceCode`, `Cslib.WordRAM.WordSize.writeSliceCode`: guarded tight
  two-word `k`-bit slice load and store (`k ≤ w₂`) on `Data 10`.
* `Cslib.WordRAM.WordSize.readWordSingleCode`, `Cslib.WordRAM.WordSize.writeWordSingleCode`:
  single-register `w₁`-bit word load and store (`w₁ ≤ w₂`) on `Data 10`.
* `Cslib.WordRAM.WordSize.limbRegs`, `Cslib.WordRAM.WordSize.readWordLimbsCode`,
  `Cslib.WordRAM.WordSize.writeWordLimbsCode`: fixed-`d` half-word (`Multiword.radix w₂`) limb
  load and store (`w₁ ≤ d * (w₂ / 2)`, `2 ≤ w₂`) on `Data (14 + d)`.
* `Cslib.WordRAM.WordSize.packedEndCode`, `Cslib.WordRAM.WordSize.maskTailCode`,
  `Cslib.WordRAM.WordSize.clearTailMem`: runtime-width packed-end address and trailing-bit masking
  routines on `Data 10` plus the pure tail-clearing memory update. Port-parametric `growWordCode`
  and `shrinkWordCode` lift these in `WordSize.AddressSpace.ResizeWord`.

## Main results

* `packedWords_zero`, `packedWords_mono`, `mul_le_mul_packedWords`, `bit_div_lt_packedWords`,
  `width_le_three_mul_half`, `packedWords_succ_le`, `mul_div_decomp`,
  `packedWords_eq_div_add_ite`: tight sizing, overflow-free division decomposition, and
  limb-capacity bounds.
* `readBit_eq_testBit`, `testBit_readWord`, `readBit_writeWord`: bit-level interface lemmas.
* `readWord_lt`, `readWord_writeWord_self`, `readWord_writeWord_of_ne`, `writeWord_lt_two_pow`,
  `writeWord_outside`, `readWord_congr`, `readWord_eq_readPacked`, `writeWord_eq_writePacked`,
  `PackedMem.write`, `PackedMem.congr`, `PackedMem.unique`, `packedMem_zero`: pure bit-stream and
  invariant laws.
* `readSliceCode_execBounded`, `writeSliceCode_execBounded`: frontier-bounded `ExecBounded`
  specifications for an arbitrary frontier limit `L` guarded by `hact`.
* `readWordSingleCode_execBounded`, `writeWordSingleCode_execBounded`,
  `readWordLimbsCode_execBounded`, `writeWordLimbsCode_execBounded`: frontier-bounded `ExecBounded`
  specifications under the tight limit `base + packedWords S w₁ w₂`.
* `readWordSingleCode_storeFree`, `readWordLimbsCode_storeFree`: `readWordSingleCode` and
  `readWordLimbsCode d` contain no `store` instruction.
* `clearTailMem_spec`, `readWord_clearTailMem_eq`, `packedEndCode_execBounded`,
  `maskTailCode_execBounded`: tail-clearing invariants and `ExecBounded` boundary specifications.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded)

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
  have h3 : w₂ ≤ 3 * (w₂ / 2) := by omega
  calc w₁ ≤ C * w₂ := hC
    _ ≤ C * (3 * (w₂ / 2)) := Nat.mul_le_mul_left C h3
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

private def wideWordOffset (w₁ w₂ idx : ℕ) : ℕ :=
  idx * (w₁ / w₂) + BitPackedArray.wordOffset (w₁ % w₂) w₂ idx

private def wideBitOffset (w₁ w₂ idx : ℕ) : ℕ :=
  BitPackedArray.bitOffset (w₁ % w₂) w₂ idx

private theorem wideWordOffset_eq_mul_div {w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂) :
    wideWordOffset w₁ w₂ idx = (idx * w₁) / w₂ :=
  (mul_div_decomp hw₂).symm

private theorem wideBitOffset_eq_mul_mod (w₁ w₂ idx : ℕ) :
    wideBitOffset w₁ w₂ idx = (idx * w₁) % w₂ := by
  rw [wideBitOffset, BitPackedArray.bitOffset_eq_mul_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-! ## Section 3: Pure continuous bit-stream layout -/

private theorem readBitSlice_eq_low {base wOff bOff k w₂ : ℕ} (hle : bOff + k ≤ w₂)
    (mem : ℕ → ℕ) :
    BitPackedArray.readBitSlice base wOff bOff k w₂ mem =
      (mem (base + wOff) >>> bOff) &&& (2 ^ k - 1) := by
  simp [BitPackedArray.readBitSlice, Nat.min_eq_left (show k ≤ w₂ - bOff by omega)]

private theorem writeBitSlice_eq_low {base wOff bOff k w₂ : ℕ} (hle : bOff + k ≤ w₂)
    (mem : ℕ → ℕ) (val : ℕ) :
    let old₀ := (mem (base + wOff) >>> bOff) &&& (2 ^ k - 1)
    let val₀ := val &&& (2 ^ k - 1)
    BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val =
      Function.update mem (base + wOff) (mem (base + wOff) ^^^ ((old₀ ^^^ val₀) <<< bOff)) := by
  simp [BitPackedArray.writeBitSlice, Nat.min_eq_left (show k ≤ w₂ - bOff by omega)]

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
  set k₁ := k - k₀
  by_cases h0 : addr = base + wOff
  · subst h0
    have hne : base + wOff ≠ base + wOff + 1 := by omega
    simp only [BitPackedArray.writeBitSlice, Function.update_of_ne hne, Function.update_self,
      Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight, Nat.le_add_right, Nat.add_sub_cancel_left, true_and]
    by_cases hlo : bOff ≤ bit ∧ bit < bOff + k₀
    · have hsub1 : bit - bOff < k := by omega
      have hsub2 : bit - bOff < w₂ - bOff := by omega
      have hadd : bOff + (bit - bOff) = bit := by omega
      simp [hlo.1, hsub1, hsub2, hadd, Nat.add_sub_add_left, show bit < w₂ by omega,
        show wOff * w₂ + bit < wOff * w₂ + bOff + k by omega]
    · have hc : ¬(bit < w₂ ∧ bOff ≤ bit ∧ bit < bOff + k) := by omega
      by_cases hge : bOff ≤ bit
      · have hnotk : ¬(bit - bOff < k ∧ bit - bOff < w₂ - bOff) := by omega
        have hnot_if : ¬(bit < w₂ ∧ wOff * w₂ + bOff ≤ wOff * w₂ + bit ∧
            wOff * w₂ + bit < wOff * w₂ + bOff + k) := by omega
        simp only [hge, decide_true, Nat.lt_min, hnotk, decide_false,
          Bool.and_false, Bool.xor_self, Bool.xor_false, hnot_if, ↓reduceIte]
      · simp [hge, show ¬(wOff * w₂ + bOff ≤ wOff * w₂ + bit) by omega]
  · by_cases h1 : addr = base + wOff + 1
    · subst h1
      have hsub_base : base + wOff + 1 - base = wOff + 1 := by omega
      have hmul : (wOff + 1) * w₂ = wOff * w₂ + w₂ := Nat.succ_mul wOff w₂
      simp only [BitPackedArray.writeBitSlice, Function.update_self, Function.update_of_ne h0,
        Nat.shiftRight_zero, Nat.shiftLeft_zero, Nat.testBit_xor, Nat.testBit_and,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, hsub_base, hmul]
      by_cases hhi : bit < k₁
      · have hdiff : wOff * w₂ + w₂ + bit - (wOff * w₂ + bOff) = k₀ + bit := by omega
        have hlt_k : bit < k - min k (w₂ - bOff) := hhi
        simp only [hlt_k, decide_true, Bool.and_true, ← Bool.xor_assoc, Bool.xor_self,
          Bool.false_xor, hdiff, show base ≤ base + wOff + 1 by omega, show bit < w₂ by omega,
          show wOff * w₂ + bOff ≤ wOff * w₂ + w₂ + bit by omega,
          show wOff * w₂ + w₂ + bit < wOff * w₂ + bOff + k by omega, and_self, ↓reduceIte, k₀]
      · have hnotk : ¬bit < k - min k (w₂ - bOff) := hhi
        have hc : ¬(wOff * w₂ + w₂ + bit < wOff * w₂ + bOff + k) := by omega
        simp [hnotk, hc]
    · rw [BitPackedArray.writeBitSlice_outside h0 h1]
      have hnot : ¬(base ≤ addr ∧ bit < w₂ ∧
          wOff * w₂ + bOff ≤ (addr - base) * w₂ + bit ∧
          (addr - base) * w₂ + bit < wOff * w₂ + bOff + k) := by
        rintro ⟨hba, hbw, hlo, hhi⟩
        have := Nat.succ_mul wOff w₂
        rcases lt_or_gt_of_ne (show addr - base ≠ wOff by omega) with hlt | hgt <;> stride_omega
      simp [hnot]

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
  rw [Nat.add_zero, Nat.mul_comm _ w₂, Nat.div_add_mod] at htb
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
    rw [writeBits, ih, testBit_writeBitSlice (Nat.mod_lt pos hw₂) hw₂, Nat.mul_comm (pos / w₂),
      Nat.div_add_mod]
    by_cases hbase : base ≤ addr ∧ bit < w₂
    · by_cases hgt : pos + 1 ≤ (addr - base) * w₂ + bit ∧ (addr - base) * w₂ + bit < pos + 1 + k
      · simp only [hbase, hgt, true_and, ↓reduceIte,
          show pos ≤ (addr - base) * w₂ + bit ∧ (addr - base) * w₂ + bit < pos + (k + 1) by omega,
          Nat.testBit_div_two]
        congr 1
        omega
      · by_cases heq : (addr - base) * w₂ + bit = pos
        · simp [hbase, heq, Nat.testBit_zero]
        · have hnot0 : ¬(pos + 1 ≤ (addr - base) * w₂ + bit ∧
              (addr - base) * w₂ + bit < pos + 1 + k) := hgt
          have hnot1 : ¬(pos ≤ (addr - base) * w₂ + bit ∧
              (addr - base) * w₂ + bit < pos + 1) := by omega
          have hnot2 : ¬(pos ≤ (addr - base) * w₂ + bit ∧
              (addr - base) * w₂ + bit < pos + (k + 1)) := by omega
          simp only [hbase, hnot0, hnot1, hnot2, true_and, ↓reduceIte]
    · rcases not_and_or.mp hbase with h | h <;> simp [h]

private theorem readBits_add (base w₂ : ℕ) (mem : ℕ → ℕ) (pos k₁ k₂ : ℕ) :
    readBits base w₂ mem pos (k₁ + k₂) =
      readBits base w₂ mem pos k₁ + 2 ^ k₁ * readBits base w₂ mem (pos + k₁) k₂ := by
  induction k₁ generalizing pos with
  | zero => simp [readBits]
  | succ k₁ ih =>
    rw [Nat.succ_add, readBits, readBits, ih (pos + 1), Nat.add_assoc, Nat.add_comm 1 k₁,
      pow_succ]
    ring

private theorem writeBits_add (base w₂ : ℕ) (mem : ℕ → ℕ) (pos val k₁ k₂ : ℕ) :
    writeBits base w₂ mem pos val (k₁ + k₂) =
      writeBits base w₂ (writeBits base w₂ mem pos val k₁) (pos + k₁) (val / 2 ^ k₁) k₂ := by
  induction k₁ generalizing mem pos val with
  | zero => simp [writeBits]
  | succ k₁ ih =>
    rw [Nat.succ_add, writeBits, writeBits, ih, Nat.add_assoc, Nat.add_comm 1 k₁,
      Nat.div_div_eq_div_mul, pow_succ']

private theorem readBits_eq_readBitSlice {base wOff bOff k w₂ : ℕ} (hb : bOff < w₂) (hkw : k ≤ w₂)
    (mem : ℕ → ℕ) :
    readBits base w₂ mem (wOff * w₂ + bOff) k =
      BitPackedArray.readBitSlice base wOff bOff k w₂ mem := by
  have hw₂ : 0 < w₂ := Nat.zero_lt_of_lt hb
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readBits]
  by_cases hj : j < k
  · simp [hj, readBit_eq_testBit hw₂, BitPackedArray.testBit_readBitSlice hb hkw mem hj]
  · have hlt := (BitPackedArray.readBitSlice_lt base wOff bOff k w₂ mem).trans_le
      (Nat.pow_le_pow_right two_pos (by omega : k ≤ j))
    simp [hj, Nat.testBit_lt_two_pow hlt]

private theorem writeBits_eq_writeBitSlice {base wOff bOff k w₂ : ℕ} (hb : bOff < w₂) (hkw : k ≤ w₂)
    (mem : ℕ → ℕ) (val : ℕ) :
    writeBits base w₂ mem (wOff * w₂ + bOff) val k =
      BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val := by
  funext addr
  refine Nat.eq_of_testBit_eq fun bit => ?_
  rw [testBit_writeBits (Nat.zero_lt_of_lt hb), testBit_writeBitSlice hb hkw]

private theorem writeBits_mod_eq {base w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (pos val k : ℕ) :
    writeBits base w₂ mem pos (val % 2 ^ k) k = writeBits base w₂ mem pos val k := by
  funext addr
  refine Nat.eq_of_testBit_eq fun bit => ?_
  rw [testBit_writeBits hw₂, testBit_writeBits hw₂]
  split_ifs with h
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
  · rfl

private theorem readBits_lt (base w₂ : ℕ) (mem : ℕ → ℕ) (pos k : ℕ) :
    readBits base w₂ mem pos k < 2 ^ k := by
  induction k generalizing pos with
  | zero => simp [readBits]
  | succ k ih =>
    have hlt := BitPackedArray.readBitSlice_lt base (pos / w₂) (pos % w₂) 1 w₂ mem
    have ih' := ih (pos + 1)
    rw [readBits, pow_succ]
    omega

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
  simp only [Nat.le_add_right, Nat.add_sub_cancel_left, Nat.mod_lt bit hw₂, Nat.mul_comm _ w₂,
    Nat.div_add_mod, true_and, Nat.add_one_mul]

/-- Every logical word returned by `readWord` fits in `w₁` bits. -/
theorem readWord_lt (base w₁ w₂ : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    readWord base w₁ w₂ mem idx < 2 ^ w₁ :=
  readBits_lt base w₂ mem (idx * w₁) w₁

/-- Reading `idx` immediately after writing `val < 2 ^ w₁` at `idx` returns `val`. -/
theorem readWord_writeWord_self {base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (idx : ℕ)
    {val : ℕ} (hval : val < 2 ^ w₁) :
    readWord base w₁ w₂ (writeWord base w₁ w₂ mem idx val) idx = val := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, readBit_writeWord hw₂]
  by_cases hj : j < w₁
  · simp [hj, Nat.add_one_mul]
  · have hlt := hval.trans_le (Nat.pow_le_pow_right two_pos (by omega : w₁ ≤ j))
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
  let clamped : ℕ → ℕ := fun a => if a = addr then mem a else 0
  have hcl : ∀ a, clamped a < 2 ^ w₂ := fun a => by
    dsimp only [clamped]
    split_ifs with h
    · exact h ▸ haddr
    · positivity
  have hgo : ∀ m pos v k, (∀ a, m a < 2 ^ w₂) → ∀ a, writeBits base w₂ m pos v k a < 2 ^ w₂ := by
    intro m pos v k hm
    induction k generalizing m pos v with
    | zero => exact hm
    | succ k ih =>
      exact ih _ _ _ (BitPackedArray.writeBitSlice_lt_two_pow hw₂ hm (v % 2))
  have heq : writeWord base w₁ w₂ mem idx val addr = writeWord base w₁ w₂ clamped idx val addr := by
    refine Nat.eq_of_testBit_eq fun bit => ?_
    simp only [writeWord, testBit_writeBits hw₂, clamped, ↓reduceIte]
  rw [heq]
  exact hgo clamped (idx * w₁) val w₁ hcl addr

/-- Writing logical word `idx < S` leaves every address outside `[base, base + packedWords S w₁ w₂)`
unchanged. -/
theorem writeWord_outside {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < S) (val : ℕ) {addr : ℕ}
    (haddr : addr < base ∨ base + packedWords S w₁ w₂ ≤ addr) :
    writeWord base w₁ w₂ mem idx val addr = mem addr := by
  refine Nat.eq_of_testBit_eq fun bit => ?_
  rw [writeWord, testBit_writeBits hw₂]
  have hnot : ¬(base ≤ addr ∧ bit < w₂ ∧
      idx * w₁ ≤ (addr - base) * w₂ + bit ∧ (addr - base) * w₂ + bit < idx * w₁ + w₁) := by
    rintro ⟨hba, _, _, hhi⟩
    have hmul := mul_le_mul_packedWords (S := S) (w₁ := w₁) hw₂
    have hge : w₂ * packedWords S w₁ w₂ ≤ (addr - base) * w₂ := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right w₂ (by omega)
    have hidx' : idx * w₁ + w₁ ≤ S * w₁ := by stride_omega
    omega
  simp [hnot]

/-- `readWord` at `idx < S` depends only on addresses in `[base, base + packedWords S w₁ w₂)`. -/
theorem readWord_congr {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, base ≤ addr → addr < base + packedWords S w₁ w₂ → mem₁ addr = mem₂ addr)
    {idx : ℕ} (hidx : idx < S) :
    readWord base w₁ w₂ mem₁ idx = readWord base w₁ w₂ mem₂ idx := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, testBit_readWord]
  by_cases hj : j < w₁
  · have hlt : (idx * w₁ + j) / w₂ < packedWords S w₁ w₂ :=
      bit_div_lt_packedWords hw₂ (by stride_omega)
    simp [hj, readBit_eq_testBit hw₂, h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt base)]
  · simp [hj]

/-- When `w₁ ≤ w₂`, `readWord` agrees with `BitPackedArray.readPacked`. -/
theorem readWord_eq_readPacked {base w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    (mem : ℕ → ℕ) (idx : ℕ) :
    readWord base w₁ w₂ mem idx = BitPackedArray.readPacked base w₁ w₂ mem idx := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · obtain rfl := Nat.eq_zero_of_le_zero hle
    simp [readWord, readBits, BitPackedArray.readPacked, BitPackedArray.readBitSlice]
  · rw [readWord, BitPackedArray.readPacked, ← BitPackedArray.wordOffset_mul_add_bitOffset]
    exact readBits_eq_readBitSlice (BitPackedArray.bitOffset_lt hw₂) hle mem

/-- When `w₁ ≤ w₂`, `writeWord` agrees with `BitPackedArray.writePacked`. -/
theorem writeWord_eq_writePacked {base w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    (mem : ℕ → ℕ) (idx val : ℕ) :
    writeWord base w₁ w₂ mem idx val = BitPackedArray.writePacked base w₁ w₂ mem idx val := by
  rcases Nat.eq_zero_or_pos w₂ with rfl | hw₂
  · obtain rfl := Nat.eq_zero_of_le_zero hle
    simp [writeWord, writeBits, BitPackedArray.writePacked, BitPackedArray.writeBitSlice]
  · rw [writeWord, BitPackedArray.writePacked, ← BitPackedArray.wordOffset_mul_add_bitOffset]
    exact writeBits_eq_writeBitSlice (BitPackedArray.bitOffset_lt hw₂) hle mem val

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
    rw [readBit_writeWord hw₂, ite_eq_right_iff.mpr (fun h => by stride_omega)]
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
    have hpos_lt : bit < packedWords S w₁ w₂ * w₂ := by stride_omega
    have hdiv : bit / w₂ = a - base := by stride_omega
    have hmod : bit % w₂ = b := by stride_omega
    have hr (m : ℕ → ℕ) : readBit base w₂ m bit = (m a).testBit b := by
      rw [readBit_eq_testBit hw₂, hdiv, hmod, Nat.add_sub_cancel' hlo]
    rw [← hr m₁, ← hr m₂]
    by_cases hp : bit < S * w₁
    · have hw₁ : 0 < w₁ := Nat.pos_of_ne_zero fun h => by simp [h] at hp
      have hi : bit / w₁ < S := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hk : bit % w₁ < w₁ := Nat.mod_lt _ hw₁
      have heq : bit / w₁ * w₁ + bit % w₁ = bit := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod _ _
      have htb (m : ℕ → ℕ) : readBit base w₂ m bit =
          (readWord base w₁ w₂ m (bit / w₁)).testBit (bit % w₁) := by
        simp only [testBit_readWord, hk, heq, decide_true, Bool.true_and]
      rw [htb m₁, htb m₂, h₁.read_eq _ hi, h₂.read_eq _ hi]
    · rw [h₁.trailing _ (Nat.not_lt.mp hp) hpos_lt, h₂.trailing _ (Nat.not_lt.mp hp) hpos_lt]
  · have hpow : 2 ^ w₂ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)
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
    positivity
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
      fun a ha => by dsimp only [packMemPrefix]; rw [ite_eq_right_iff]; intro h; omega⟩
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

/-! ## Section 4: Guarded tight two-word slice programs (`Code .exact 10`) -/

attribute [scoped grind =] Data.set_regs_self Data.set_regs_of_ne Data.comap_regs
  Fin.val_castAdd Fin.val_natAdd

private theorem maskSetupCode_execBounded {bOff k w₂ L : ℕ} {x : Data 10}
    (hb : bOff < w₂) (hkw : k ≤ w₂) (hr5 : x.regs 5 = bOff) (hr8 : x.regs 8 = w₂)
    (hr9 : x.regs 9 = k) :
    let k₀ := min k (w₂ - bOff)
    let k₁ := k - k₀
    ∃ y : Data 10,
      ExecBounded w₂ L BitPackedArray.maskSetupCode x y 15 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 10, i.val ≤ 5 → y.regs i = x.regs i) ∧
      y.regs 6 = k₀ ∧ y.regs 7 = 2 ^ k₀ - 1 ∧ y.regs 8 = 2 ^ k₁ - 1 := by
  intro k₀ k₁
  have hk₁ : k₁ < w₂ := by omega
  have hsum : ¬k₀ = 0 → 2 ^ (k₀ - 1) + (2 ^ (k₀ - 1) - 1) = 2 ^ k₀ - 1 := fun h => by
    simpa only [Nat.one_shiftLeft] using Nat.two_pow_pred_add_sub_one (Nat.pos_of_ne_zero h)
  have hrun : ∃ y : Data 10, ExecWithin w₂ BitPackedArray.maskSetupCode x y 15 ∧
      y.mem = x.mem ∧ (∀ i : Fin 10, i.val ≤ 5 → y.regs i = x.regs i) ∧
      y.regs 6 = k₀ ∧ y.regs 7 = 2 ^ k₀ - 1 ∧ y.regs 8 = 2 ^ k₁ - 1 := by
    refine WP.exists_execWithin ?_
    unfold BitPackedArray.maskSetupCode
    wram_exec -split [hr5, hr8]
    refine WP.cut (fun y t => t ≤ 3 ∧ y = (x.set 6 (w₂ - bOff)).set 6 k₀) ?_ ?_
    · wram_exec [hr9]
      · dsimp only [k₀]
        rw [Nat.min_eq_left hc.le]
      · dsimp only [k₀]
        rw [Nat.min_eq_right (by omega)]
    · rintro y t ⟨ht, rfl⟩
      have hksub : k - k₀ = k₁ := rfl
      wram_exec [hr9, hksub, hsum, Nat.one_shiftLeft, Nat.one_le_two_pow]
      all_goals
        refine ⟨rfl, fun i hi => ?_, by wram_simp [hc, pow_zero]⟩
        fin_cases i
        all_goals first | (dsimp at hi; omega) | wram_simp
  obtain ⟨y, hy, hrest⟩ := hrun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hrest⟩

private def readSliceLow : Code .exact 10 :=
  .seq (.op (.load 9 3)) <|
  .seq (.op (.exactBin .shiftRight 9 9 5)) <|
  .seq (.op (.exactBin .and 2 9 7)) <|
  .op (.const 4 0)

private def readSliceHigh : Code .exact 10 :=
  .seq (.op (.load 9 4)) <|
  .seq (.op (.exactBin .and 9 9 8)) <|
  .seq (.op (.exactBin .shiftLeft 9 9 6)) <|
  .op (.exactBin .xor 2 2 9)

private def sliceSkeleton (zeroCode lowCode hiCode : Code .exact 10) : Code .exact 10 :=
  .seq (.op (.const 4 0)) <|
  .branch (.eq 9 4) zeroCode
    (.seq (.op (.exactWidth 8)) <|
    .seq BitPackedArray.maskSetupCode <|
    .seq lowCode <|
    .branch (.lt 4 8)
      (.seq (.seq (.op (.const 4 1)) (.op (.exactBin .add 4 3 4))) hiCode)
      .skip)

private theorem sliceSkeleton_execBounded {zeroCode lowCode hiCode : Code .exact 10}
    {Tlow Thi base wOff bOff k w₂ L : ℕ} {x : Data 10} {P : Data 10 → Prop}
    (hkw : k ≤ w₂) (hr5 : x.regs 5 = bOff) (hr9 : x.regs 9 = k)
    (hzero : k = 0 → ∃ y, ExecBounded w₂ L zeroCode (x.set 4 0) y 1 ∧ P y)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1)))
    (hbody : 0 < k → ∀ x₁ : Data 10,
      let k₀ := min k (w₂ - bOff)
      let k₁ := k - k₀
      x₁.mem = x.mem →
      (∀ i : Fin 10, i.val ≤ 5 → x₁.regs i = ((x.set 4 0).set 8 w₂).regs i) →
      x₁.regs 6 = k₀ → x₁.regs 7 = 2 ^ k₀ - 1 → x₁.regs 8 = 2 ^ k₁ - 1 →
      ∃ x₂, ExecBounded w₂ L lowCode x₁ x₂ Tlow ∧
        x₂.regs 3 = base + wOff ∧ x₂.regs 4 = 0 ∧ x₂.regs 8 = 2 ^ k₁ - 1 ∧
        (w₂ < bOff + k →
          ∃ y, ExecBounded w₂ L hiCode ((x₂.set 4 1).set 4 (base + wOff + 1)) y Thi ∧ P y) ∧
        (bOff + k ≤ w₂ → P x₂)) :
    ∃ y : Data 10,
      ExecBounded w₂ L (sliceSkeleton zeroCode lowCode hiCode) x y (Tlow + Thi + 22) ∧ P y := by
  have h0 : ExecBounded (B := .exact) w₂ L (.op (.const 4 0)) x (x.set 4 0) 1 :=
    ExecBounded.const (fits_zero w₂)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨y, hy, hp⟩ := hzero rfl
    exact ⟨y, (h0.seq (ExecBounded.branch_pos (by simp [Cond.Holds, hr9]) hy)).mono (by omega), hp⟩
  · obtain ⟨hb, _, hbd1⟩ := hact hk
    have hw : ExecBounded (B := .exact) w₂ L (.op (.exactWidth 8))
        (x.set 4 0) ((x.set 4 0).set 8 w₂) 1 := ExecBounded.alu rfl (fits_self w₂)
    obtain ⟨x₁, hmask, hm₁, hfr₁, hr6, hr7, hr8⟩ :=
      maskSetupCode_execBounded (L := L) (x := (x.set 4 0).set 8 w₂) hb hkw
        (by wram_simp [hr5]) (by wram_simp) (by wram_simp [hr9])
    obtain ⟨x₂, hlow, h23, h24, h28, hcross_fn, hnocross_fn⟩ := hbody hk x₁ hm₁ hfr₁ hr6 hr7 hr8
    set k₁ := k - min k (w₂ - bOff)
    have htail : ∃ y, ExecBounded w₂ L (.branch (.lt 4 8)
        (.seq (.seq (.op (.const 4 1)) (.op (.exactBin .add 4 3 4))) hiCode) .skip)
        x₂ y (Thi + 3) ∧ P y := by
      by_cases hcross : w₂ < bOff + k
      · obtain ⟨_, hfit1⟩ := hbd1 hcross
        obtain ⟨y, hhi, hp⟩ := hcross_fn hcross
        have hpos : 0 < 2 ^ k₁ - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
        have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
        have hprep : ExecWithin w₂ (.seq (.op (.const 4 1)) (.op (.exactBin .add 4 3 4)))
            x₂ ((x₂.set 4 1).set 4 (base + wOff + 1)) 2 := by
          refine WP.execWithin ?_
          wram_exec [h1f, h23, hfit1]
          rfl
        exact ⟨y, ExecBounded.branch_pos (by simp [Cond.Holds, h24, h28, hpos])
          (((ExecBounded.of_execWithin_regOnly (by decide) hprep).seq hhi).mono (by omega)), hp⟩
      · have hk1z : 2 ^ k₁ - 1 = 0 := by simp [show k₁ = 0 by omega]
        exact ⟨x₂, (ExecBounded.branch_neg (by simp [Cond.Holds, h24, h28, hk1z])
          ExecBoundedExact.skip.within).mono (by omega), hnocross_fn (by omega)⟩
    obtain ⟨y, htail_eb, hp⟩ := htail
    have hne : k ≠ 0 := by omega
    exact ⟨y, (h0.seq (ExecBounded.branch_neg (by simp [Cond.Holds, hr9, hne])
      (hw.seq (hmask.seq (hlow.seq htail_eb))))).mono (by omega), hp⟩

/-- Runtime-width guarded two-word bit-slice load on `Data 10`. Given `reg 3 = base + wOff`,
`reg 5 = bOff`, and `reg 9 = k` (`k ≤ w₂`), places `BitPackedArray.readBitSlice base wOff bOff k w₂
mem` in `reg 2` while preserving `mem` and registers `0, 1, 3, 5`. Touches no memory when `k = 0`
and neither forms nor loads `base + wOff + 1` when `bOff + k ≤ w₂`. -/
def readSliceCode : Code .exact 10 :=
  sliceSkeleton (.op (.const 2 0)) readSliceLow readSliceHigh

/-- `readSliceCode` executes in at most `30` exact-basis instructions with all loads strictly below
`L`, leaving `mem` and registers `0, 1, 3, 5` unchanged. -/
theorem readSliceCode_execBounded {base wOff bOff k w₂ L : ℕ} {x : Data 10}
    (hkw : k ≤ w₂) (hx : x.Bounded w₂)
    (hr3 : x.regs 3 = base + wOff) (hr5 : x.regs 5 = bOff) (hr9 : x.regs 9 = k)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1))) :
    ∃ y : Data 10,
      ExecBounded w₂ L readSliceCode x y 30 ∧
      y.mem = x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 3 = base + wOff ∧ y.regs 5 = bOff ∧
      y.regs 2 = BitPackedArray.readBitSlice base wOff bOff k w₂ x.mem := by
  refine sliceSkeleton_execBounded (Tlow := 4) (Thi := 4) hkw hr5 hr9
    (fun hk => ?_) hact fun hk x₁ hm₁ hfr₁ hr6 hr7 hr8 => ?_
  · subst hk
    exact ⟨(x.set 4 0).set 2 0, ExecBounded.const (fits_zero w₂), by
      simp [BitPackedArray.readBitSlice, hr3, hr5]⟩
  · set k₀ := min k (w₂ - bOff)
    set k₁ := k - k₀
    have hmem0 : Fits w₂ (x.mem (base + wOff)) := hx.2 _
    have haddr0 : x₁.regs 3 = base + wOff := by
      rw [hfr₁ 3 (by decide)]
      wram_simp [hr3]
    have hld0 : ExecBounded (B := .exact) w₂ L (.op (.load 9 3)) x₁
        (x₁.set 9 (x.mem (base + wOff))) 1 := by
      have h := ExecBounded.load (B := .exact) (w := w₂) (L := L) (x := x₁) (d := 9) (a := 3)
        (haddr0 ▸ (hact hk).2.1)
      rwa [hm₁, haddr0] at h
    obtain ⟨x₂, hlow_ew, hm₂, h20, h21, h23, h25, h24, h26, h28, h22⟩ : ∃ x₂ : Data 10,
        ExecWithin w₂ (.seq (.op (.exactBin .shiftRight 9 9 5)) <|
          .seq (.op (.exactBin .and 2 9 7)) (.op (.const 4 0)))
          (x₁.set 9 (x.mem (base + wOff))) x₂ 3 ∧
        x₂.mem = x.mem ∧ x₂.regs 0 = x.regs 0 ∧ x₂.regs 1 = x.regs 1 ∧
        x₂.regs 3 = base + wOff ∧ x₂.regs 5 = bOff ∧ x₂.regs 4 = 0 ∧ x₂.regs 6 = k₀ ∧
        x₂.regs 8 = 2 ^ k₁ - 1 ∧ x₂.regs 2 = (x.mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1) := by
      refine WP.exists_execWithin ?_
      wram_exec [hfr₁ 5 (by decide), hr7, hr5, hmem0]
      wram_simp [hfr₁ 0 (by decide), hfr₁ 1 (by decide), haddr0, hfr₁ 5 (by decide),
        hr5, hr6, hr8, hm₁]
    refine ⟨x₂, hld0.seq (ExecBounded.of_execWithin_regOnly (by decide) hlow_ew),
      h23, h24, h28, fun hcross => ?_, fun hle => ?_⟩
    · have hmem1 : Fits w₂ (x.mem (base + wOff + 1)) := hx.2 _
      let x₂' := (x₂.set 4 1).set 4 (base + wOff + 1)
      have hld1 : ExecBounded (B := .exact) w₂ L (.op (.load 9 4)) x₂'
          (x₂'.set 9 (x.mem (base + wOff + 1))) 1 := by
        simpa [x₂', hm₂] using ExecBounded.load (B := .exact) (w := w₂) (L := L)
          (x := x₂') (d := 9) (a := 4) (by simpa [x₂'] using ((hact hk).2.2 hcross).1)
      obtain ⟨y, hy_ew, hy_post⟩ : ∃ y : Data 10,
          ExecWithin w₂ (.seq (.op (.exactBin .and 9 9 8)) <|
            .seq (.op (.exactBin .shiftLeft 9 9 6)) (.op (.exactBin .xor 2 2 9)))
            (x₂'.set 9 (x.mem (base + wOff + 1))) y 3 ∧
          y.mem = x.mem ∧ y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 3 = base + wOff ∧
          y.regs 5 = bOff ∧ y.regs 2 = BitPackedArray.readBitSlice base wOff bOff k w₂ x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [x₂', h22, h26, h28, hmem1]
        wram_simp [x₂', hm₂, h20, h21, h23, h25, BitPackedArray.readBitSlice,
          Nat.shiftRight_zero, k₀, k₁]
      exact ⟨y, hld1.seq (ExecBounded.of_execWithin_regOnly (by decide) hy_ew), hy_post⟩
    · refine ⟨hm₂, h20, h21, h23, h25, ?_⟩
      rw [h22, readBitSlice_eq_low hle, show k₀ = k by omega]

private def loadXorStore (a : Fin 10) : Code .exact 10 :=
  .seq (.op (.load 7 a)) <|
  .seq (.op (.exactBin .xor 9 7 9)) <|
  .op (.store a 9)

private theorem loadXorStore_execBounded {a : Fin 10} {addr wVal delta w₂ L : ℕ} {x : Data 10}
    (ha7 : a ≠ 7) (ha9 : a ≠ 9) (haddr : x.regs a = addr) (hbd : addr < L)
    (hm : x.mem addr = wVal) (h9 : x.regs 9 = delta) (hw : Fits w₂ wVal) (hd : Fits w₂ delta) :
    ∃ y : Data 10, ExecBounded w₂ L (loadXorStore a) x y 3 ∧
      y.mem = Function.update x.mem addr (wVal ^^^ delta) ∧
      ∀ i : Fin 10, i ≠ 7 → i ≠ 9 → y.regs i = x.regs i := by
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.load 7 a)) x (x.set 7 wVal) 1 := by
    have h := ExecBounded.load (B := .exact) (w := w₂) (L := L) (x := x) (d := 7) (a := a)
      (haddr ▸ hbd)
    rwa [haddr, hm] at h
  have h2 : ExecBounded (B := .exact) w₂ L (.op (.exactBin .xor 9 7 9))
      (x.set 7 wVal) ((x.set 7 wVal).set 9 (wVal ^^^ delta)) 1 :=
    ExecBounded.alu (by simp [Basis.exact, StandardOp.evalExact, BinOp.evalExact, h9])
      (Nat.xor_lt_two_pow hw hd)
  have h3 : ExecBounded (B := .exact) w₂ L (.op (.store a 9))
      ((x.set 7 wVal).set 9 (wVal ^^^ delta))
      (((x.set 7 wVal).set 9 (wVal ^^^ delta)).write addr (wVal ^^^ delta)) 1 := by
    have ha' : ((x.set 7 wVal).set 9 (wVal ^^^ delta)).regs a = addr := by simp [ha7, ha9, haddr]
    have h := ExecBounded.store (B := .exact) (w := w₂) (L := L)
      (x := (x.set 7 wVal).set 9 (wVal ^^^ delta)) (a := a) (s := 9) (ha' ▸ hbd)
    simpa [ha'] using h
  exact ⟨_, h1.seq (h2.seq h3), rfl, fun i hi7 hi9 => by simp [hi7, hi9]⟩

private def writeSliceLow : Code .exact 10 :=
  .seq (.op (.load 9 3)) <|
  .seq (.seq (.op (.exactBin .shiftRight 9 9 5)) <|
    .seq (.op (.exactBin .and 9 9 7)) <|
    .seq (.op (.exactBin .and 7 2 7)) <|
    .seq (.op (.exactBin .xor 9 9 7)) <|
    .op (.exactBin .shiftLeft 9 9 5)) <|
  .seq (loadXorStore 3) <|
  .op (.const 4 0)

private def writeSliceHigh : Code .exact 10 :=
  .seq (.op (.load 9 4)) <|
  .seq (.seq (.op (.exactBin .and 9 9 8)) <|
    .seq (.op (.exactBin .shiftRight 7 2 6)) <|
    .seq (.op (.exactBin .and 7 7 8)) <|
    .op (.exactBin .xor 9 9 7)) <|
  loadXorStore 4

/-- Runtime-width guarded two-word bit-slice store on `Data 10`. Given `reg 2 = val`,
`reg 3 = base + wOff`, `reg 5 = bOff`, and `reg 9 = k` (`k ≤ w₂`), updates `mem` to
`BitPackedArray.writeBitSlice base wOff bOff k w₂ mem val` while preserving registers `0, 1, 2, 3,
5`. Touches no memory when `k = 0` and neither forms nor accesses `base + wOff + 1` when
`bOff + k ≤ w₂`. -/
def writeSliceCode : Code .exact 10 :=
  sliceSkeleton .skip writeSliceLow writeSliceHigh

/-- `writeSliceCode` executes in at most `40` exact-basis instructions with all accesses strictly
below `L`, preserving registers `0, 1, 2, 3, 5`. -/
theorem writeSliceCode_execBounded {base wOff bOff k w₂ val L : ℕ} {x : Data 10}
    (hkw : k ≤ w₂) (hx : x.Bounded w₂)
    (hr2 : x.regs 2 = val) (hr3 : x.regs 3 = base + wOff) (hr5 : x.regs 5 = bOff)
    (hr9 : x.regs 9 = k)
    (hact : 0 < k → bOff < w₂ ∧ base + wOff < L ∧
      (w₂ < bOff + k → base + wOff + 1 < L ∧ Fits w₂ (base + wOff + 1))) :
    ∃ y : Data 10,
      ExecBounded w₂ L writeSliceCode x y 40 ∧
      y.mem = BitPackedArray.writeBitSlice base wOff bOff k w₂ x.mem val ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = val ∧
      y.regs 3 = base + wOff ∧ y.regs 5 = bOff := by
  refine sliceSkeleton_execBounded (Tlow := 10) (Thi := 8) hkw hr5 hr9
    (fun hk => ?_) hact fun hk x₁ hm₁ hfr₁ hr6 hr7 hr8 => ?_
  · subst hk
    exact ⟨x.set 4 0, ExecBoundedExact.skip.within.mono (by omega), by
      simp [BitPackedArray.writeBitSlice, hr2, hr3, hr5]⟩
  · have hb : bOff < w₂ := (hact hk).1
    set k₀ := min k (w₂ - bOff)
    set k₁ := k - k₀
    set w0 := x.mem (base + wOff)
    set d0 := ((w0 >>> bOff &&& 2 ^ k₀ - 1) ^^^ (val &&& 2 ^ k₀ - 1)) <<< bOff
    set mem₁ := Function.update x.mem (base + wOff) (w0 ^^^ d0)
    have hval : Fits w₂ val := hr2 ▸ hx.1 2
    have hbo : bOff + k₀ ≤ w₂ := by omega
    have hmem0 : Fits w₂ w0 := hx.2 _
    have haddr0 : x₁.regs 3 = base + wOff := by
      rw [hfr₁ 3 (by decide)]
      wram_simp [hr3]
    have hld0 : ExecBounded (B := .exact) w₂ L (.op (.load 9 3)) x₁ (x₁.set 9 w0) 1 := by
      have h := ExecBounded.load (B := .exact) (w := w₂) (L := L) (x := x₁) (d := 9) (a := 3)
        (haddr0 ▸ (hact hk).2.1)
      rwa [hm₁, haddr0] at h
    obtain ⟨xb, hmid_ew, hbm, hb0, hb1, hb2, hb3, hb5, hb6, hb8, hb9⟩ : ∃ xb : Data 10,
        ExecWithin w₂ (.seq (.op (.exactBin .shiftRight 9 9 5)) <|
          .seq (.op (.exactBin .and 9 9 7)) <| .seq (.op (.exactBin .and 7 2 7)) <|
          .seq (.op (.exactBin .xor 9 9 7)) (.op (.exactBin .shiftLeft 9 9 5)))
          (x₁.set 9 w0) xb 5 ∧
        xb.mem = x.mem ∧ xb.regs 0 = x.regs 0 ∧ xb.regs 1 = x.regs 1 ∧ xb.regs 2 = val ∧
        xb.regs 3 = base + wOff ∧ xb.regs 5 = bOff ∧ xb.regs 6 = k₀ ∧ xb.regs 8 = 2 ^ k₁ - 1 ∧
        xb.regs 9 = d0 := by
      refine WP.exists_execWithin ?_
      wram_exec [hfr₁ 2 (by decide), hfr₁ 5 (by decide), hr7, hr2, hr5, hmem0, hval]
      wram_simp [hfr₁ 0 (by decide), hfr₁ 1 (by decide), hfr₁ 2 (by decide), haddr0,
        hfr₁ 5 (by decide), hr2, hr5, hr6, hr8, hm₁, d0]
    have hd0 : Fits w₂ d0 := by
      dsimp only [d0]
      fits
    obtain ⟨x₂, hxs0, hxsm0, hxsr0⟩ := loadXorStore_execBounded (L := L) (x := xb) (by decide)
      (by decide) hb3 (hact hk).2.1 (congrFun hbm _) hb9 hmem0 hd0
    refine ⟨x₂.set 4 0, (hld0.seq ((ExecBounded.of_execWithin_regOnly (by decide) hmid_ew).seq
      (hxs0.seq (ExecBounded.const (fits_zero w₂))))).mono (by omega),
      by simp [hxsr0 3 (by decide) (by decide), hb3], by simp,
      by simp [hxsr0 8 (by decide) (by decide), hb8], fun hcross => ?_, fun hle => ?_⟩
    · have hne : base + wOff + 1 ≠ base + wOff := by omega
      set w1 := x.mem (base + wOff + 1)
      set d1 := (w1 &&& 2 ^ k₁ - 1) ^^^ (val >>> k₀ &&& 2 ^ k₁ - 1)
      have hbd1 : base + wOff + 1 < L := ((hact hk).2.2 hcross).1
      let x₂' := ((x₂.set 4 0).set 4 1).set 4 (base + wOff + 1)
      have hm₂ : x₂'.mem = mem₁ := by simp [x₂', hxsm0, hbm, mem₁, w0]
      have hld2 : ExecBounded (B := .exact) w₂ L (.op (.load 9 4)) x₂' (x₂'.set 9 w1) 1 := by
        have h4 : x₂'.regs 4 = base + wOff + 1 := by simp [x₂']
        have h := ExecBounded.load (B := .exact) (w := w₂) (L := L) (x := x₂') (d := 9) (a := 4)
          (h4 ▸ hbd1)
        rwa [hm₂, h4, show mem₁ (base + wOff + 1) = w1 from Function.update_of_ne hne _ _] at h
      obtain ⟨yd, hy_ew, ydm, yd0, yd1, yd2, yd3, yd4, yd5, yd9⟩ : ∃ yd : Data 10,
          ExecWithin w₂ (.seq (.op (.exactBin .and 9 9 8)) <|
            .seq (.op (.exactBin .shiftRight 7 2 6)) <|
            .seq (.op (.exactBin .and 7 7 8)) (.op (.exactBin .xor 9 9 7)))
            (x₂'.set 9 w1) yd 4 ∧
          yd.mem = mem₁ ∧ yd.regs 0 = x.regs 0 ∧ yd.regs 1 = x.regs 1 ∧ yd.regs 2 = val ∧
          yd.regs 3 = base + wOff ∧ yd.regs 4 = base + wOff + 1 ∧ yd.regs 5 = bOff ∧
          yd.regs 9 = d1 := by
        have hm1f : Fits w₂ w1 := hx.2 _
        refine WP.exists_execWithin ?_
        wram_exec [x₂', hxsr0 2 (by decide) (by decide), hxsr0 6 (by decide) (by decide),
          hxsr0 8 (by decide) (by decide), hb2, hb6, hb8, hm1f, hval]
        wram_simp [x₂', hm₂, hxsr0 0 (by decide) (by decide), hxsr0 1 (by decide) (by decide),
          hxsr0 2 (by decide) (by decide), hxsr0 3 (by decide) (by decide),
          hxsr0 5 (by decide) (by decide), hb0, hb1, hb2, hb3, hb5, d1]
      have hd1 : Fits w₂ d1 := by
        dsimp only [d1]
        fits
      obtain ⟨y, hxs1, hxsm1, hxsr1⟩ := loadXorStore_execBounded (L := L) (x := yd) (by decide)
        (by decide) yd4 hbd1 (by rw [ydm]; exact Function.update_of_ne hne _ _) yd9 (hx.2 _) hd1
      exact ⟨y, (hld2.seq ((ExecBounded.of_execWithin_regOnly (by decide) hy_ew).seq hxs1)).mono
        (by omega), by simp only [hxsm1, ydm, mem₁, BitPackedArray.writeBitSlice,
          Function.update_of_ne hne, Nat.shiftRight_zero, Nat.shiftLeft_zero, w0, d0, w1, d1,
          k₀, k₁],
        by grind, by grind, by grind, by grind, by grind⟩
    · refine ⟨by rw [Data.set_mem, hxsm0, hbm, writeBitSlice_eq_low hle]; simp [w0, d0,
          show k₀ = k by omega], by grind, by grind, by grind, by grind, by grind⟩

/-! ## Section 5: Overflow-free offset setup and single-register word access -/

private def wideOffsetCode : Code .exact 10 :=
  .seq (.op (.exactWidth 8)) <|
  .seq (.op (.exactBin .div 6 9 8)) <|
  .seq (.op (.exactBin .mod 7 9 8)) <|
  .seq (.op (.exactBin .mul 6 1 6)) <|
  .seq (.op (.exactBin .div 3 1 8)) <|
  .seq (.op (.exactBin .mul 3 3 7)) <|
  .seq (.op (.exactBin .mod 5 1 8)) <|
  .seq (.op (.exactBin .mul 5 5 7)) <|
  .seq (.op (.exactBin .div 4 5 8)) <|
  .seq (.op (.exactBin .add 3 3 4)) <|
  .seq (.op (.exactBin .add 3 6 3)) <|
  .seq (.op (.exactBin .add 3 0 3)) <|
  .op (.exactBin .mod 5 5 8)

private theorem wideOffsetCode_execBounded {base idx w₁ w₂ L : ℕ} {x : Data 10}
    (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = idx) (hr9 : x.regs 9 = w₁)
    (hfit : Fits w₂ (base + wideWordOffset w₁ w₂ idx)) :
    ∃ y : Data 10,
      ExecBounded w₂ L wideOffsetCode x y 13 ∧
      y.mem = x.mem ∧
      y.regs 0 = base ∧ y.regs 1 = idx ∧ y.regs 2 = x.regs 2 ∧ y.regs 9 = w₁ ∧
      y.regs 3 = base + wideWordOffset w₁ w₂ idx ∧ y.regs 5 = wideBitOffset w₁ w₂ idx := by
  have hrmod : Fits w₂ ((idx % w₂) * (w₁ % w₂)) :=
    BitPackedArray.mod_mul_lt_two_pow hw₂ (Nat.le_of_lt (Nat.mod_lt w₁ hw₂)) idx
  have hw_def : idx * (w₁ / w₂) +
      ((idx / w₂) * (w₁ % w₂) + ((idx % w₂) * (w₁ % w₂)) / w₂) = wideWordOffset w₁ w₂ idx := rfl
  have h4 : Fits w₂ (wideWordOffset w₁ w₂ idx) := by fits
  have h4' : Fits w₂ (idx * (w₁ / w₂) +
      ((idx / w₂) * (w₁ % w₂) + ((idx % w₂) * (w₁ % w₂)) / w₂)) := h4
  have h1 : Fits w₂ (idx * (w₁ / w₂)) := by fits
  have h3 : Fits w₂ ((idx / w₂) * (w₁ % w₂) + ((idx % w₂) * (w₁ % w₂)) / w₂) := by fits
  have h2 : Fits w₂ ((idx / w₂) * (w₁ % w₂)) := by fits
  have hidx : Fits w₂ idx := hr1 ▸ hx.1 1
  have hw₁ : Fits w₂ w₁ := hr9 ▸ hx.1 9
  have hw₂f : Fits w₂ w₂ := fits_self w₂
  have hbo : ((idx % w₂) * (w₁ % w₂)) % w₂ = wideBitOffset w₁ w₂ idx := rfl
  have hrun : ∃ y : Data 10, ExecWithin w₂ wideOffsetCode x y 13 ∧ y.mem = x.mem ∧
      y.regs 0 = base ∧ y.regs 1 = idx ∧ y.regs 2 = x.regs 2 ∧ y.regs 9 = w₁ ∧
      y.regs 3 = base + wideWordOffset w₁ w₂ idx ∧ y.regs 5 = wideBitOffset w₁ w₂ idx := by
    refine WP.exists_execWithin ?_
    wram_exec [wideOffsetCode, hr0, hr1, hr9, hw₂f, hidx, hw₁, hrmod, h1, h2, h3, h4, hw_def, hbo]
    wram_simp [hr0, hr1, hr9]
  obtain ⟨y, hy, hrest⟩ := hrun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hrest⟩

private theorem sliceBounds_of_interval {base S w₁ w₂ pos k : ℕ} (hw₂ : 0 < w₂)
    (hk : 0 < k) (hend : pos + k ≤ S * w₁) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    pos % w₂ < w₂ ∧ base + pos / w₂ < base + packedWords S w₁ w₂ ∧
      (w₂ < pos % w₂ + k → base + pos / w₂ + 1 < base + packedWords S w₁ w₂ ∧
        Fits w₂ (base + pos / w₂ + 1)) := by
  have h0 := bit_div_lt_packedWords hw₂ (show pos < S * w₁ by omega)
  refine ⟨Nat.mod_lt pos hw₂, by omega, fun hcross => ?_⟩
  have h1 := bit_div_lt_packedWords hw₂ (show (pos / w₂ + 1) * w₂ < S * w₁ by
    rw [Nat.add_one_mul, Nat.mul_comm]; stride_omega)
  rw [Nat.mul_div_cancel _ hw₂] at h1
  exact ⟨by omega, by fits⟩

/-- Runtime-width single-register `w₁`-bit word load (`w₁ ≤ w₂`) on `Data 10`. Inputs:
`reg 0 = base`, `reg 1 = idx`, `reg 9 = w₁`. Output: `reg 2 = readWord base w₁ w₂ mem idx`. -/
def readWordSingleCode : Code .exact 10 :=
  .seq wideOffsetCode readSliceCode

/-- `readWordSingleCode` contains no `store` instruction and thus lifts onto read-only ports. -/
theorem readWordSingleCode_storeFree : readWordSingleCode.StoreFree := by decide

/-- Runtime-width single-register `w₁`-bit word store (`w₁ ≤ w₂`) on `Data 10`. Inputs:
`reg 0 = base`, `reg 1 = idx`, `reg 2 = val`, `reg 9 = w₁`. -/
def writeWordSingleCode : Code .exact 10 :=
  .seq wideOffsetCode writeSliceCode

private theorem startOffset_fits {base S w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂) (hidx : idx < S)
    (hbase : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    Fits w₂ (base + wideWordOffset w₁ w₂ idx) := by
  rcases Nat.eq_zero_or_pos w₁ with rfl | hw₁
  · simpa [wideWordOffset, BitPackedArray.wordOffset] using hbase
  · rw [wideWordOffset_eq_mul_div hw₂]
    have hlt := bit_div_lt_packedWords hw₂ (show idx * w₁ < S * w₁ by stride_omega)
    fits

/-- `readWordSingleCode` executes in at most `43` instructions under the tight frontier
`base + packedWords S w₁ w₂`, preserving `mem`, `reg 0`, and `reg 1`. -/
theorem readWordSingleCode_execBounded {base S w₁ w₂ idx : ℕ} {x : Data 10}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = idx) (hr9 : x.regs 9 = w₁) :
    ∃ y : Data 10,
      ExecBounded w₂ (base + packedWords S w₁ w₂) readWordSingleCode x y 43 ∧
      y.mem = x.mem ∧ y.regs 0 = base ∧ y.regs 1 = idx ∧
      y.regs 2 = readWord base w₁ w₂ x.mem idx := by
  obtain ⟨x₁, h1, hm₁, h10, h11, _, h19, h13, h15⟩ := wideOffsetCode_execBounded
    (L := base + packedWords S w₁ w₂) hw₂ hx hr0 hr1 hr9
    (startOffset_fits hw₂ hidx (hr0 ▸ hx.1 0) hfit)
  obtain ⟨y, h2, hm₂, hy0, hy1, _, _, hy2⟩ := readSliceCode_execBounded hle (h1.bounded hx)
    h13 h15 h19 fun hk => by
      rw [wideWordOffset_eq_mul_div hw₂, wideBitOffset_eq_mul_mod]
      exact sliceBounds_of_interval hw₂ hk (by stride_omega) hfit
  refine ⟨y, h1.seq h2, hm₂.trans hm₁, hy0.trans h10, hy1.trans h11, ?_⟩
  rw [hy2, hm₁, readWord_eq_readPacked hle, BitPackedArray.readPacked,
    wideWordOffset_eq_mul_div hw₂, wideBitOffset_eq_mul_mod,
    BitPackedArray.wordOffset_eq_mul_div hw₂, BitPackedArray.bitOffset_eq_mul_mod]

/-- `writeWordSingleCode` executes in at most `53` instructions under the tight frontier
`base + packedWords S w₁ w₂`, updating `mem` to `writeWord base w₁ w₂ x.mem idx val` and preserving
`reg 0`, `reg 1`, and `reg 2`. -/
theorem writeWordSingleCode_execBounded {base S w₁ w₂ idx val : ℕ} {x : Data 10}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = idx) (hr2 : x.regs 2 = val) (hr9 : x.regs 9 = w₁) :
    ∃ y : Data 10,
      ExecBounded w₂ (base + packedWords S w₁ w₂) writeWordSingleCode x y 53 ∧
      y.mem = writeWord base w₁ w₂ x.mem idx val ∧
      y.regs 0 = base ∧ y.regs 1 = idx ∧ y.regs 2 = val := by
  obtain ⟨x₁, h1, hm₁, h10, h11, h12, h19, h13, h15⟩ := wideOffsetCode_execBounded
    (L := base + packedWords S w₁ w₂) hw₂ hx hr0 hr1 hr9
    (startOffset_fits hw₂ hidx (hr0 ▸ hx.1 0) hfit)
  obtain ⟨y, h2, hm₂, hy0, hy1, hy2, _, _⟩ := writeSliceCode_execBounded hle (h1.bounded hx)
    (h12.trans hr2) h13 h15 h19 fun hk => by
      rw [wideWordOffset_eq_mul_div hw₂, wideBitOffset_eq_mul_mod]
      exact sliceBounds_of_interval hw₂ hk (by stride_omega) hfit
  refine ⟨y, h1.seq h2, ?_, hy0.trans h10, hy1.trans h11, hy2⟩
  rw [hm₂, hm₁, writeWord_eq_writePacked hle, BitPackedArray.writePacked,
    wideWordOffset_eq_mul_div hw₂, wideBitOffset_eq_mul_mod,
    BitPackedArray.wordOffset_eq_mul_div hw₂, BitPackedArray.bitOffset_eq_mul_mod]

/-! ## Section 6: Fixed-limb-count `w₁`-bit word load and store (`Code .exact (14 + d)`) -/

/-- The `d` little-endian half-word (`Multiword.radix w₂`) digit registers `14, …, 14 + d - 1`
used by `readWordLimbsCode d` and `writeWordLimbsCode d`. -/
abbrev limbRegs (d : ℕ) : List (Fin (14 + d)) :=
  List.ofFn (Fin.natAdd 14)

/-- `limbRegs d` contains no duplicate registers. -/
theorem limbRegs_nodup (d : ℕ) : (limbRegs d).Nodup :=
  List.nodup_ofFn.mpr (Fin.natAdd_injective d 14)

/-- A register belongs to `limbRegs d` iff its index is at least `14`. -/
@[scoped grind =] theorem mem_limbRegs_iff {d : ℕ} {g : Fin (14 + d)} :
    g ∈ limbRegs d ↔ 14 ≤ g.val := by
  constructor
  · intro hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    simp
  · intro hg
    exact List.mem_ofFn.mpr ⟨⟨g.val - 14, by omega⟩, Fin.ext (by dsimp; omega)⟩

private abbrev embed10 (d : ℕ) (i : Fin 10) : Fin (14 + d) :=
  Fin.castAdd d (Fin.castAdd 4 i)

private abbrev hreg (d : ℕ) (i : Fin 14) : Fin (14 + d) :=
  Fin.castAdd d i

private def limbsSetupCode (d : ℕ) : Code .exact (14 + d) :=
  .seq
    (.seq (.op (.exactWidth (hreg d 13))) <|
    .seq (.op (.const (hreg d 4) 2)) <|
    .seq (.op (.exactBin .div (hreg d 12) (hreg d 13) (hreg d 4))) <|
    .seq (.op (.copy (hreg d 11) (hreg d 10))) (.op (.copy (hreg d 9) (hreg d 10))))
    (wideOffsetCode.rename (embed10 d))

private def minRemCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (.op (.copy (hreg d 9) (hreg d 11))) <|
  .branch (.lt (hreg d 12) (hreg d 9)) (.op (.copy (hreg d 9) (hreg d 12))) .skip

private def advanceCursorCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (.op (.exactBin .sub (hreg d 11) (hreg d 11) (hreg d 9))) <|
  .seq (.op (.const (hreg d 4) 0)) <|
  .branch (.lt (hreg d 4) (hreg d 11))
    (.seq (.op (.exactBin .add (hreg d 5) (hreg d 5) (hreg d 9))) <|
    .branch (.lt (hreg d 5) (hreg d 13))
      .skip
      (.seq (.op (.exactBin .sub (hreg d 5) (hreg d 5) (hreg d 13))) <|
      .seq (.op (.const (hreg d 4) 1)) <|
      .op (.exactBin .add (hreg d 3) (hreg d 3) (hreg d 4))))
    .skip

private def limbStepCode (d : ℕ) (zeroC mid : Code .exact (14 + d)) : Code .exact (14 + d) :=
  .seq (.op (.const (hreg d 4) 0)) <|
  .branch (.eq (hreg d 11) (hreg d 4)) zeroC
    (.seq (minRemCode d) (.seq mid (.seq (minRemCode d) (advanceCursorCode d))))

private def readLimbStep (d : ℕ) (reg : Fin (14 + d)) : Code .exact (14 + d) :=
  limbStepCode d (.op (.const reg 0))
    (.seq (readSliceCode.rename (embed10 d)) (.op (.copy reg (hreg d 2))))

private def writeLimbStep (d : ℕ) (reg : Fin (14 + d)) : Code .exact (14 + d) :=
  limbStepCode d .skip
    (.seq (.op (.copy (hreg d 2) reg)) (writeSliceCode.rename (embed10 d)))

private def seqLimbs {r : ℕ} (step : Fin r → Code .exact r) : List (Fin r) → Code .exact r
  | [] => .skip
  | g :: gs => .seq (step g) (seqLimbs step gs)

/-- Runtime-width `d`-limb load on `Data (14 + d)`. Given `reg 0 = base`, `reg 1 = idx`, and
`reg 10 = w₁` (`2 ≤ w₂`, `w₁ ≤ d * (w₂ / 2)`), decodes `readWord base w₁ w₂ mem idx` into
little-endian `Multiword.radix w₂` digits in `limbRegs d`, preserving `mem` and regs `0, 1, 10`. -/
def readWordLimbsCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (limbsSetupCode d) (seqLimbs (readLimbStep d) (limbRegs d))

/-- `readWordLimbsCode d` contains no `store` instruction and thus lifts onto read-only ports. -/
theorem readWordLimbsCode_storeFree (d : ℕ) : (readWordLimbsCode d).StoreFree := by
  have ⟨hwo, hrs⟩ : wideOffsetCode.StoreFree ∧ readSliceCode.StoreFree :=
    readWordSingleCode_storeFree
  have hsetup : (limbsSetupCode d).StoreFree :=
    ⟨by simp [Code.StoreFree, Op.StoreFree, Op.exactBin, Op.exactWidth], hwo.rename⟩
  have hstep (reg : Fin (14 + d)) : (readLimbStep d reg).StoreFree := by
    simp [readLimbStep, limbStepCode, minRemCode, advanceCursorCode, Code.StoreFree, Op.StoreFree,
      Op.exactBin, hrs.rename]
  have hseq (gs : List (Fin (14 + d))) : (seqLimbs (readLimbStep d) gs).StoreFree := by
    induction gs with
    | nil => trivial
    | cons g _ ih => exact ⟨hstep g, ih⟩
  exact ⟨hsetup, hseq _⟩

/-- Runtime-width `d`-limb store on `Data (14 + d)`. Given `reg 0 = base`, `reg 1 = idx`,
`reg 10 = w₁` (`2 ≤ w₂`, `w₁ ≤ d * (w₂ / 2)`), and bounded `Multiword.radix w₂` digits in
`limbRegs d`, writes the low `w₁` bits of `Multiword.value (Multiword.radix w₂) x (limbRegs d)`
at logical index `idx`, preserving registers `0, 1, 10` and `limbRegs d`. -/
def writeWordLimbsCode (d : ℕ) : Code .exact (14 + d) :=
  .seq (limbsSetupCode d) (seqLimbs (writeLimbStep d) (limbRegs d))

private theorem embed10_inj (d : ℕ) : Function.Injective (embed10 d) :=
  (Fin.castAdd_injective 14 d).comp (Fin.castAdd_injective 10 4)

@[local grind =] private theorem embed10_eq_hreg {d : ℕ} (i : Fin 10) :
    embed10 d i = hreg d ⟨i.val, by omega⟩ := rfl

@[local grind =] private theorem ext_in {d : ℕ} (z : Data 10) (x : Data (14 + d)) (j : Fin 14)
    (hj : j.val < 10) : (z.extend (embed10 d) x).regs (hreg d j) = z.regs ⟨j.val, hj⟩ :=
  Data.extend_regs_of_eq (embed10_inj d) z x ⟨j.val, hj⟩ (hreg d j) (Fin.ext rfl)

@[local grind =] private theorem ext_outside {d : ℕ} {z : Data 10} {x : Data (14 + d)}
    {g : Fin (14 + d)} (hg : 10 ≤ g.val) : (z.extend (embed10 d) x).regs g = x.regs g :=
  Data.extend_regs_of_forall_ne z x g fun j h => by grind

private theorem bOff_add_chunk_lt {bOff chunk w₂ : ℕ} (hb : bOff < w₂)
    (hc : chunk ≤ w₂ / 2) : bOff + chunk < 2 ^ w₂ := by
  have h2 : 2 * w₂ ≤ 2 ^ w₂ := Nat.mul_le_pow (a := 2) (by omega) w₂
  omega

private theorem minRem_execBounded {d rem w₂ L : ℕ} {x : Data (14 + d)}
    (hr11 : x.regs (hreg d 11) = rem) (hr12 : x.regs (hreg d 12) = w₂ / 2) :
    ∃ y : Data (14 + d), ExecBounded w₂ L (minRemCode d) x y 4 ∧
      y.mem = x.mem ∧ y.regs (hreg d 9) = min rem (w₂ / 2) ∧
      ∀ g : Fin (14 + d), g ≠ hreg d 9 → y.regs g = x.regs g := by
  have hcopy : ExecBounded (B := .exact) w₂ L (.op (.copy (hreg d 9) (hreg d 11))) x
      (x.set (hreg d 9) rem) 1 := hr11 ▸ ExecBounded.copy
  by_cases hlt : w₂ / 2 < rem
  · refine ⟨(x.set (hreg d 9) rem).set (hreg d 9) (w₂ / 2),
      (hcopy.seq (ExecBounded.branch_pos (by simp [Cond.Holds, hr12, hlt])
        (by
          have hc : ExecBounded (B := .exact) w₂ L (.op (.copy (hreg d 9) (hreg d 12)))
              (x.set (hreg d 9) rem) ((x.set (hreg d 9) rem).set (hreg d 9) (w₂ / 2)) 1 := by
            simpa [hr12] using (ExecBounded.copy (B := .exact) (w := w₂) (L := L)
              (x := x.set (hreg d 9) rem) (d := hreg d 9) (s := hreg d 12))
          exact hc))).mono (by omega),
      rfl, by simp [Nat.min_eq_right hlt.le], fun g hg => by simp [hg]⟩
  · refine ⟨x.set (hreg d 9) rem,
      (hcopy.seq (ExecBounded.branch_neg (by simp [Cond.Holds, hr12, hlt])
        ExecBoundedExact.skip.within)).mono (by omega),
      rfl, by simp [Nat.min_eq_left (by omega : rem ≤ w₂ / 2)], fun g hg => by simp [hg]⟩

private theorem advanceCursor_execBounded {d base S w₁ w₂ pos rem : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hrem_fit : Fits w₂ rem) (hend : pos + rem ≤ S * w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hr3 : x.regs (hreg d 3) = base + pos / w₂) (hr5 : x.regs (hreg d 5) = pos % w₂)
    (hr9 : x.regs (hreg d 9) = min rem (w₂ / 2)) (hr11 : x.regs (hreg d 11) = rem)
    (hr13 : x.regs (hreg d 13) = w₂) :
    let chunk := min rem (w₂ / 2)
    ∃ y : Data (14 + d), ExecBounded w₂ (base + packedWords S w₁ w₂) (advanceCursorCode d) x y 9 ∧
      y.mem = x.mem ∧ y.regs (hreg d 11) = rem - chunk ∧
      (0 < rem - chunk → y.regs (hreg d 3) = base + (pos + chunk) / w₂ ∧
        y.regs (hreg d 5) = (pos + chunk) % w₂) ∧
      ∀ g : Fin (14 + d), g ≠ hreg d 3 → g ≠ hreg d 4 → g ≠ hreg d 5 → g ≠ hreg d 11 →
        y.regs g = x.regs g := by
  intro chunk
  have hwpos : 0 < w₂ := by omega
  have hrun : ∃ y : Data (14 + d), ExecWithin w₂ (advanceCursorCode d) x y 9 ∧
      y.mem = x.mem ∧ y.regs (hreg d 11) = rem - chunk ∧
      (0 < rem - chunk → y.regs (hreg d 3) = base + (pos + chunk) / w₂ ∧
        y.regs (hreg d 5) = (pos + chunk) % w₂) ∧
      ∀ g : Fin (14 + d), g ≠ hreg d 3 → g ≠ hreg d 4 → g ≠ hreg d 5 → g ≠ hreg d 11 →
        y.regs g = x.regs g := by
    have hsub_fit : Fits w₂ (rem - chunk) := hrem_fit.of_le (Nat.sub_le _ _)
    have hsum_lt : Fits w₂ (pos % w₂ + chunk) :=
      bOff_add_chunk_lt (Nat.mod_lt pos hwpos) (Nat.min_le_right rem (w₂ / 2))
    have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [advanceCursorCode, hr3, hr5, hr9, hr11, hr13, hsub_fit, hsum_lt, h1f]
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, fun g h3 h4 h5 h11 => by wram_simp⟩
      · wram_simp [hr3]
        stride_omega
      · wram_simp
        stride_omega
    · have := Nat.succ_mul (pos / w₂) w₂
      refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, fun g h3 h4 h5 h11 => by wram_simp⟩
      · wram_simp [hr3]
        stride_omega
      · wram_simp
        stride_omega
    · refine ⟨rfl, rfl, fun hpos => by omega, fun g h3 h4 h5 h11 => by wram_simp⟩
    · have hlt := bit_div_lt_packedWords hwpos (show (pos / w₂ + 1) * w₂ < S * w₁ by stride_omega)
      rw [Nat.mul_div_cancel _ hwpos] at hlt
      fits
  obtain ⟨y, hy, hrest⟩ := hrun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by simp [advanceCursorCode, IsRegOnlyCode,
    IsRegOnlyOp, Op.exactBin]) hy, hrest⟩

private theorem limbsSetup_execBounded {d base S w₁ w₂ idx : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hidx : idx < S) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hx : x.Bounded w₂) (hr0 : x.regs (hreg d 0) = base) (hr1 : x.regs (hreg d 1) = idx)
    (hr10 : x.regs (hreg d 10) = w₁) :
    ∃ y : Data (14 + d), ExecBounded w₂ (base + packedWords S w₁ w₂) (limbsSetupCode d) x y 18 ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ y.regs (hreg d 0) = base ∧ y.regs (hreg d 1) = idx ∧
      y.regs (hreg d 10) = w₁ ∧ y.regs (hreg d 11) = w₁ ∧ y.regs (hreg d 12) = w₂ / 2 ∧
      y.regs (hreg d 13) = w₂ ∧ y.regs (hreg d 3) = base + (idx * w₁) / w₂ ∧
      y.regs (hreg d 5) = (idx * w₁) % w₂ ∧
      ∀ g : Fin (14 + d), 14 ≤ g.val → y.regs g = x.regs g := by
  have hwpos : 0 < w₂ := by omega
  have htwo : Fits w₂ 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos hw₂)
  have hpre : ∃ x₁ : Data (14 + d), ExecWithin w₂
      (.seq (.op (.exactWidth (hreg d 13))) <| .seq (.op (.const (hreg d 4) 2)) <|
      .seq (.op (.exactBin .div (hreg d 12) (hreg d 13) (hreg d 4))) <|
      .seq (.op (.copy (hreg d 11) (hreg d 10))) (.op (.copy (hreg d 9) (hreg d 10)))) x x₁ 5 ∧
      x₁.mem = x.mem ∧ x₁.regs (hreg d 0) = base ∧ x₁.regs (hreg d 1) = idx ∧
      x₁.regs (hreg d 9) = w₁ ∧ x₁.regs (hreg d 10) = w₁ ∧ x₁.regs (hreg d 11) = w₁ ∧
      x₁.regs (hreg d 12) = w₂ / 2 ∧ x₁.regs (hreg d 13) = w₂ ∧
      ∀ g : Fin (14 + d), 14 ≤ g.val → x₁.regs g = x.regs g := by
    refine WP.exists_execWithin ?_
    wram_exec [fits_self w₂, htwo, hr10, hr0, hr1]
    refine ⟨rfl, by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr10], by wram_simp [hr10],
      by wram_simp [hr10], by wram_simp, by wram_simp, fun g hg => ?_⟩
    wram_simp
  obtain ⟨x₁, hpre_ew, hm₁, h0, h1, h9, h10, h11, h12, h13, hhi⟩ := hpre
  have hpre_eb : ExecBounded w₂ (base + packedWords S w₁ w₂) _ x x₁ 5 :=
    ExecBounded.of_execWithin_regOnly (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.exactBin,
      Op.exactWidth]) hpre_ew
  have hx₁ : x₁.Bounded w₂ := hpre_eb.bounded hx
  have hinj := embed10_inj d
  obtain ⟨z, hz, hzm, hz0, hz1, _, _, hz3, hz5⟩ := wideOffsetCode_execBounded
    (L := base + packedWords S w₁ w₂) (x := x₁.comap (embed10 d)) hwpos (hx₁.comap _) h0 h1 h9
    (startOffset_fits hwpos hidx (hr0 ▸ hx.1 _) hfit)
  have hren := hz.rename hinj
  have hseq : ExecBounded w₂ (base + packedWords S w₁ w₂) (limbsSetupCode d) x
      (z.extend (embed10 d) x₁) 18 := hpre_eb.seq hren
  refine ⟨z.extend (embed10 d) x₁, hseq, hseq.bounded hx, hzm.trans hm₁,
    by grind, by grind, by grind, by grind, by grind, by grind,
    by grind [wideWordOffset_eq_mul_div hwpos], by grind [wideBitOffset_eq_mul_mod], by grind⟩

private theorem limbTail_execBounded {d base S w₁ w₂ pos rem : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hrem_fit : Fits w₂ rem) (hend : pos + rem ≤ S * w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hr3 : x.regs (hreg d 3) = base + pos / w₂) (hr5 : x.regs (hreg d 5) = pos % w₂)
    (hr11 : x.regs (hreg d 11) = rem) (hr12 : x.regs (hreg d 12) = w₂ / 2)
    (hr13 : x.regs (hreg d 13) = w₂) :
    let chunk := min rem (w₂ / 2)
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (.seq (minRemCode d) (advanceCursorCode d))
        x y 13 ∧
      y.mem = x.mem ∧ y.regs (hreg d 11) = rem - chunk ∧
      (0 < rem - chunk → y.regs (hreg d 3) = base + (pos + chunk) / w₂ ∧
        y.regs (hreg d 5) = (pos + chunk) % w₂) ∧
      ∀ g : Fin (14 + d), g ≠ hreg d 3 → g ≠ hreg d 4 → g ≠ hreg d 5 → g ≠ hreg d 9 →
        g ≠ hreg d 11 → y.regs g = x.regs g := by
  obtain ⟨x₁, hm, h1m, h19, h1f⟩ := minRem_execBounded (L := base + packedWords S w₁ w₂) hr11 hr12
  obtain ⟨y, ha, hym, hy11, hycur, hyf⟩ := advanceCursor_execBounded hw₂ hrem_fit hend hfit
    (by grind) (by grind) h19 (by grind) (by grind)
  exact ⟨y, hm.seq ha, hym.trans h1m, hy11, hycur, by grind⟩

private structure LimbInv (d base w₁ w₂ pos rem : ℕ) (x : Data (14 + d)) : Prop where
  bdd : x.Bounded w₂
  r0 : x.regs (hreg d 0) = base
  r10 : x.regs (hreg d 10) = w₁
  r11 : x.regs (hreg d 11) = rem
  r12 : x.regs (hreg d 12) = w₂ / 2
  r13 : x.regs (hreg d 13) = w₂
  cur : 0 < rem → x.regs (hreg d 3) = base + pos / w₂ ∧ x.regs (hreg d 5) = pos % w₂

private theorem limbStep_execBounded {d base S w₁ w₂ pos rem Tmid : ℕ}
    {zeroC mid : Code .exact (14 + d)} {x : Data (14 + d)} {Q : Data (14 + d) → Prop}
    (hw₂ : 2 ≤ w₂) (hend : pos + rem ≤ S * w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hi : LimbInv d base w₁ w₂ pos rem x)
    (hzero : rem = 0 → ∃ x₁, ExecBounded w₂ (base + packedWords S w₁ w₂) zeroC
        (x.set (hreg d 4) 0) x₁ 1 ∧
      (∀ i : Fin 14, i ≠ 4 → x₁.regs (hreg d i) = x.regs (hreg d i)) ∧ Q x₁)
    (hmid : 0 < rem → ∀ x₁, x₁.Bounded w₂ → x₁.mem = x.mem →
      x₁.regs (hreg d 0) = base → x₁.regs (hreg d 1) = x.regs (hreg d 1) →
      x₁.regs (hreg d 3) = base + pos / w₂ → x₁.regs (hreg d 5) = pos % w₂ →
      x₁.regs (hreg d 9) = min rem (w₂ / 2) → x₁.regs (hreg d 10) = w₁ →
      x₁.regs (hreg d 11) = rem → x₁.regs (hreg d 12) = w₂ / 2 → x₁.regs (hreg d 13) = w₂ →
      (∀ g : Fin (14 + d), 14 ≤ g.val → x₁.regs g = x.regs g) →
      ∃ x₃, ExecBounded w₂ (base + packedWords S w₁ w₂) mid x₁ x₃ Tmid ∧
        x₃.regs (hreg d 0) = base ∧ x₃.regs (hreg d 1) = x.regs (hreg d 1) ∧
        x₃.regs (hreg d 3) = base + pos / w₂ ∧ x₃.regs (hreg d 5) = pos % w₂ ∧
        x₃.regs (hreg d 10) = w₁ ∧ x₃.regs (hreg d 11) = rem ∧
        x₃.regs (hreg d 12) = w₂ / 2 ∧ x₃.regs (hreg d 13) = w₂ ∧
        ∀ x₄, x₄.mem = x₃.mem → (∀ g : Fin (14 + d), 14 ≤ g.val → x₄.regs g = x₃.regs g) →
          Q x₄) :
    let chunk := min rem (w₂ / 2)
    ∃ x₄ : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (limbStepCode d zeroC mid) x x₄ (Tmid + 20) ∧
      LimbInv d base w₁ w₂ (pos + chunk) (rem - chunk) x₄ ∧
      x₄.regs (hreg d 1) = x.regs (hreg d 1) ∧ Q x₄ := by
  have hstep0 : ExecBounded (B := .exact) w₂ (base + packedWords S w₁ w₂)
      (.op (.const (hreg d 4) 0)) x (x.set (hreg d 4) 0) 1 := ExecBounded.const (fits_zero w₂)
  rcases Nat.eq_zero_or_pos rem with rfl | hrem
  · obtain ⟨x₁, hz, hkeep, hq⟩ := hzero rfl
    have hst : ExecBounded w₂ (base + packedWords S w₁ w₂) (limbStepCode d zeroC mid) x x₁
        (Tmid + 20) :=
      (hstep0.seq (ExecBounded.branch_pos (by simp [Cond.Holds, hi.r11]) hz)).mono (by omega)
    exact ⟨x₁, hst, ⟨hst.bounded hi.bdd, by grind [hi.r0], by grind [hi.r10], by grind [hi.r11],
      by grind [hi.r12], by grind [hi.r13], by omega⟩, hkeep 1 (by decide), hq⟩
  · obtain ⟨x₁, hm1, h1m, h1_9, h1f⟩ := minRem_execBounded (rem := rem) (w₂ := w₂)
      (L := base + packedWords S w₁ w₂) (x := x.set (hreg d 4) 0)
      (by simp [hi.r11]) (by simp [hi.r12])
    obtain ⟨h3, h5⟩ := hi.cur hrem
    obtain ⟨x₃, hmd, h30, h31, h33, h35, h3_10, h3_11, h3_12, h3_13, hq⟩ := hmid hrem x₁
      ((hstep0.seq hm1).bounded hi.bdd) h1m (by grind [hi.r0]) (by grind) (by grind) (by grind)
      h1_9 (by grind [hi.r10]) (by grind [hi.r11]) (by grind [hi.r12]) (by grind [hi.r13])
      (by grind)
    obtain ⟨x₄, htl, h4m, h4_11, h4cur, h4f⟩ :=
      limbTail_execBounded (x := x₃) hw₂ (hi.r11 ▸ hi.bdd.1 _)
      hend hfit h33 h35 h3_11 h3_12 h3_13
    have hst : ExecBounded w₂ (base + packedWords S w₁ w₂) (limbStepCode d zeroC mid) x x₄
        (Tmid + 20) :=
      (hstep0.seq (ExecBounded.branch_neg
        (by simp [Cond.Holds, hi.r11, Nat.ne_of_gt hrem]) (hm1.seq (hmd.seq htl)))).mono (by omega)
    exact ⟨x₄, hst, ⟨hst.bounded hi.bdd, by grind, by grind, h4_11, by grind, by grind, h4cur⟩,
      by grind, hq x₄ h4m (by grind)⟩

private theorem readLimbs_execBounded {d base S w₁ w₂ : ℕ} (regs : List (Fin (14 + d)))
    (hw₂ : 2 ≤ w₂) (hdisj : ∀ g ∈ regs, 14 ≤ g.val) (hnodup : regs.Nodup)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {pos rem : ℕ} (hcap : rem ≤ regs.length * (w₂ / 2))
    (hend : pos + rem ≤ S * w₁) {x : Data (14 + d)} (hi : LimbInv d base w₁ w₂ pos rem x) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (seqLimbs (readLimbStep d) regs) x y
        (51 * regs.length) ∧
      y.mem = x.mem ∧ y.regs (hreg d 0) = base ∧ y.regs (hreg d 1) = x.regs (hreg d 1) ∧
      y.regs (hreg d 10) = w₁ ∧ Bounded (radix w₂) y regs ∧
      value (radix w₂) y regs = readBits base w₂ x.mem pos rem ∧
      ∀ g : Fin (14 + d), 14 ≤ g.val → g ∉ regs → y.regs g = x.regs g := by
  have hwpos : 0 < w₂ := by omega
  induction regs generalizing pos rem x with
  | nil =>
    have hrz : rem = 0 := by simpa using hcap
    exact ⟨x, ExecBoundedExact.skip.within, rfl, hi.r0, rfl, hi.r10, fun _ h => by simp at h,
      by simp [value, hrz, readBits], fun _ _ _ => rfl⟩
  | cons reg gs ih =>
    simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnodup hdisj
    obtain ⟨hreg_not, hgs_nd⟩ := hnodup
    obtain ⟨hreg_ge, hgs_ge⟩ := hdisj
    set chunk := min rem (w₂ / 2)
    obtain ⟨x₄, hst, hi4, h41, h4m, h4r, h4hi⟩ := limbStep_execBounded (Tmid := 31)
      (zeroC := .op (.const reg 0))
      (Q := fun x₄ => x₄.mem = x.mem ∧ x₄.regs reg = readBits base w₂ x.mem pos chunk ∧
        ∀ g : Fin (14 + d), 14 ≤ g.val → g ≠ reg → x₄.regs g = x.regs g)
      hw₂ hend hfit hi
      (fun hrz => ⟨(x.set (hreg d 4) 0).set reg 0, ExecBounded.const (fits_zero w₂),
        by grind, rfl, by simp [chunk, hrz, readBits], by grind⟩)
      fun _ x₁ hx₁ h1m h10 h11 h13 h15 h19 h1_10 h1_11 h1_12 h1_13 h1hi => by
        obtain ⟨z, hz, hzm, hz0, hz1, hz3, hz5, hz2⟩ := readSliceCode_execBounded (by omega)
          (hx₁.comap (embed10 d)) h13 h15 h19 fun hk =>
            sliceBounds_of_interval hwpos hk (by omega) hfit
        let x₂ := z.extend (embed10 d) x₁
        refine ⟨x₂.set reg (x₂.regs (hreg d 2)), (hz.rename (embed10_inj d)).seq ExecBounded.copy,
          by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
          fun x₄ h4m h4f => ⟨h4m.trans (hzm.trans h1m), ?_, by grind⟩⟩
        have hz2' : x₄.regs reg = z.regs 2 := by grind
        rw [hz2', hz2, Data.comap_mem, h1m,
          ← readBits_eq_readBitSlice (Nat.mod_lt pos hwpos) (by omega), Nat.mul_comm,
          Nat.div_add_mod]
    have hcap' : rem - chunk ≤ gs.length * (w₂ / 2) := by
      simp only [List.length_cons, Nat.add_one_mul] at hcap
      omega
    obtain ⟨y, hy, hym, hy0, hy1, hy10, hyb, hyv, hyf⟩ := ih hgs_ge hgs_nd hcap' (by omega) hi4
    have hyr : y.regs reg = readBits base w₂ x.mem pos chunk :=
      (hyf reg hreg_ge hreg_not).trans h4r
    refine ⟨y, (hst.seq hy).mono (by simp only [List.length_cons]; omega), hym.trans h4m, hy0,
      hy1.trans h41, hy10, fun g hg => ?_, ?_, fun g hg hn => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact hyr ▸ (readBits_lt base w₂ x.mem pos chunk).trans_le
          (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _))
      · exact hyb g hg'
    · rw [Multiword.value_cons, hyr, hyv, h4m]
      rcases le_or_gt rem (w₂ / 2) with hle | hgt
      · simp [chunk, Nat.min_eq_left hle, readBits]
      · rw [show chunk = w₂ / 2 from Nat.min_eq_right hgt.le, Nat.min_eq_right hgt.le, radix,
          ← readBits_add, Nat.add_sub_cancel' hgt.le]
    · simp only [List.mem_cons, not_or] at hn
      exact (hyf g hg hn.2).trans (h4hi g hg hn.1)

private theorem writeLimbs_execBounded {d base S w₁ w₂ : ℕ} (regs : List (Fin (14 + d)))
    (hw₂ : 2 ≤ w₂) (hdisj : ∀ g ∈ regs, 14 ≤ g.val)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) {pos rem : ℕ} (hcap : rem ≤ regs.length * (w₂ / 2))
    (hend : pos + rem ≤ S * w₁) {x : Data (14 + d)} (hi : LimbInv d base w₁ w₂ pos rem x)
    (hbd : Bounded (radix w₂) x regs) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (seqLimbs (writeLimbStep d) regs) x y
        (61 * regs.length) ∧
      y.mem = writeBits base w₂ x.mem pos (value (radix w₂) x regs) rem ∧
      y.regs (hreg d 0) = base ∧ y.regs (hreg d 1) = x.regs (hreg d 1) ∧
      y.regs (hreg d 10) = w₁ ∧
      ∀ g : Fin (14 + d), 14 ≤ g.val → y.regs g = x.regs g := by
  have hwpos : 0 < w₂ := by omega
  induction regs generalizing pos rem x with
  | nil =>
    have hrz : rem = 0 := by simpa using hcap
    exact ⟨x, ExecBoundedExact.skip.within, by simp [hrz, writeBits], hi.r0, rfl, hi.r10,
      fun _ _ => rfl⟩
  | cons reg gs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hdisj
    obtain ⟨hreg_ge, hgs_ge⟩ := hdisj
    have hreg_lt : x.regs reg < radix w₂ := hbd reg (by simp)
    have hgs_bd : Bounded (radix w₂) x gs := fun g hg => hbd g (by simp [hg])
    set chunk := min rem (w₂ / 2)
    obtain ⟨x₄, hst, hi4, h41, h4m, h4hi⟩ := limbStep_execBounded (Tmid := 41) (zeroC := .skip)
      (Q := fun x₄ => x₄.mem = writeBits base w₂ x.mem pos (x.regs reg) chunk ∧
        ∀ g : Fin (14 + d), 14 ≤ g.val → x₄.regs g = x.regs g)
      hw₂ hend hfit hi
      (fun hrz => ⟨x.set (hreg d 4) 0, ExecBoundedExact.skip.within.mono (by omega),
        by grind, by simp [chunk, hrz, writeBits], by grind⟩)
      fun _ x₁ hx₁ h1m h10 h11 h13 h15 h19 h1_10 h1_11 h1_12 h1_13 h1hi => by
        let x₂ := x₁.set (hreg d 2) (x₁.regs reg)
        obtain ⟨z, hz, hzm, hz0, hz1, _, hz3, hz5⟩ := writeSliceCode_execBounded
          (base := base) (wOff := pos / w₂) (bOff := pos % w₂) (k := min rem (w₂ / 2))
          (by omega) ((hx₁.set (i := hreg d 2) (hx₁.1 reg)).comap (embed10 d))
          (by simpa [Data.comap_regs, embed10, hreg] using h1hi reg hreg_ge)
          (by grind) (by grind) (by grind) fun hk =>
            sliceBounds_of_interval hwpos hk (by omega) hfit
        refine ⟨z.extend (embed10 d) x₂, ExecBounded.copy.seq (hz.rename (embed10_inj d)),
          by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
          fun x₄ h4m h4f =>
          ⟨by rw [h4m, Data.extend_mem, hzm, Data.comap_mem, Data.set_mem, h1m,
            ← writeBits_eq_writeBitSlice (Nat.mod_lt pos hwpos) (by omega), Nat.mul_comm,
            Nat.div_add_mod], by grind⟩⟩
    have hcap' : rem - chunk ≤ gs.length * (w₂ / 2) := by
      simp only [List.length_cons, Nat.add_one_mul] at hcap
      omega
    obtain ⟨y, hy, hym, hy0, hy1, hy10, hyf⟩ := ih hgs_ge hcap' (by omega) hi4
      fun g hg => h4hi g (hgs_ge g hg) ▸ hgs_bd g hg
    have hval_gs : value (radix w₂) x₄ gs = value (radix w₂) x gs :=
      Multiword.value_congr fun g hg => h4hi g (hgs_ge g hg)
    refine ⟨y, (hst.seq hy).mono (by simp only [List.length_cons]; omega), ?_, hy0,
      hy1.trans h41, hy10, fun g hg => (hyf g hg).trans (h4hi g hg)⟩
    rw [hym, h4m, hval_gs, Multiword.value_cons]
    rcases le_or_gt rem (w₂ / 2) with hle | hgt
    · obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hle
      rw [show chunk = rem from Nat.min_eq_left hle, Nat.sub_self, writeBits,
        ← writeBits_mod_eq hwpos _ _ (x.regs reg),
        ← writeBits_mod_eq hwpos _ _ (x.regs reg + radix w₂ * value (radix w₂) x gs), radix, hq,
        Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · have hdv : (x.regs reg + 2 ^ (w₂ / 2) * value (2 ^ (w₂ / 2)) x gs) / 2 ^ (w₂ / 2) =
          value (2 ^ (w₂ / 2)) x gs := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (by simpa [radix] using hreg_lt), Nat.zero_add]
      rw [show chunk = w₂ / 2 from Nat.min_eq_right hgt.le, Nat.min_eq_right hgt.le]
      conv_rhs => rw [← Nat.add_sub_cancel' hgt.le, writeBits_add]
      simp only [radix]
      rw [hdv, ← writeBits_mod_eq hwpos _ _ (x.regs reg),
        ← writeBits_mod_eq hwpos _ _ (x.regs reg + 2 ^ (w₂ / 2) * value (2 ^ (w₂ / 2)) x gs),
        Nat.add_mul_mod_self_left]

/-- `readWordLimbsCode d` executes in at most `51 * d + 18` instructions under the tight frontier
`base + packedWords S w₁ w₂`, populating `limbRegs d` with bounded little-endian
`Multiword.radix w₂` digits whose value equals `readWord base w₁ w₂ x.mem idx`. -/
theorem readWordLimbsCode_execBounded {d base S w₁ w₂ idx : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hr0 : x.regs (Fin.castAdd d 0) = base) (hr1 : x.regs (Fin.castAdd d 1) = idx)
    (hr10 : x.regs (Fin.castAdd d 10) = w₁) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (readWordLimbsCode d) x y (51 * d + 18) ∧
      y.mem = x.mem ∧ y.regs (Fin.castAdd d 0) = base ∧ y.regs (Fin.castAdd d 1) = idx ∧
      y.regs (Fin.castAdd d 10) = w₁ ∧
      Bounded (radix w₂) y (limbRegs d) ∧
      value (radix w₂) y (limbRegs d) = readWord base w₁ w₂ x.mem idx := by
  obtain ⟨x₁, hs, hx₁, h1m, h10, h11, h1_10, h1_11, h1_12, h1_13, h13, h15, _⟩ :=
    limbsSetup_execBounded hw₂ hidx hfit hx hr0 hr1 hr10
  obtain ⟨y, hy, hym, hy0, hy1, hy10, hyb, hyv, _⟩ := readLimbs_execBounded (limbRegs d) hw₂
    (by grind) (limbRegs_nodup d) hfit (by simpa [limbRegs] using hcap) (by stride_omega)
    ⟨hx₁, h10, h1_10, h1_11, h1_12, h1_13, fun _ => ⟨h13, h15⟩⟩
  exact ⟨y, (hs.seq hy).mono (by simp [limbRegs]; omega), hym.trans h1m, hy0, hy1.trans h11, hy10,
    hyb, h1m ▸ hyv⟩

/-- `writeWordLimbsCode d` executes in at most `61 * d + 18` instructions under the tight frontier
`base + packedWords S w₁ w₂`, writing `writeWord base w₁ w₂ x.mem idx (value (radix w₂) x
(limbRegs d))` while preserving registers `0, 1, 10` and every limb register in `limbRegs d`. -/
theorem writeWordLimbsCode_execBounded {d base S w₁ w₂ idx : ℕ} {x : Data (14 + d)}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (hidx : idx < S)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hx : x.Bounded w₂)
    (hbd : Bounded (radix w₂) x (limbRegs d))
    (hr0 : x.regs (Fin.castAdd d 0) = base) (hr1 : x.regs (Fin.castAdd d 1) = idx)
    (hr10 : x.regs (Fin.castAdd d 10) = w₁) :
    ∃ y : Data (14 + d),
      ExecBounded w₂ (base + packedWords S w₁ w₂) (writeWordLimbsCode d) x y (61 * d + 18) ∧
      y.mem = writeWord base w₁ w₂ x.mem idx (value (radix w₂) x (limbRegs d)) ∧
      y.regs (Fin.castAdd d 0) = base ∧ y.regs (Fin.castAdd d 1) = idx ∧
      y.regs (Fin.castAdd d 10) = w₁ ∧
      ∀ i : Fin d, y.regs (Fin.natAdd 14 i) = x.regs (Fin.natAdd 14 i) := by
  obtain ⟨x₁, hs, hx₁, h1m, h10, h11, h1_10, h1_11, h1_12, h1_13, h13, h15, h1hi⟩ :=
    limbsSetup_execBounded hw₂ hidx hfit hx hr0 hr1 hr10
  obtain ⟨y, hy, hym, hy0, hy1, hy10, hyf⟩ := writeLimbs_execBounded (limbRegs d) hw₂
    (by grind) hfit (by simpa [limbRegs] using hcap) (by stride_omega)
    ⟨hx₁, h10, h1_10, h1_11, h1_12, h1_13, fun _ => ⟨h13, h15⟩⟩
    fun g hg => h1hi g (by grind) ▸ hbd g hg
  have hval : value (radix w₂) x₁ (limbRegs d) = value (radix w₂) x (limbRegs d) :=
    Multiword.value_congr fun g hg => h1hi g (by grind)
  exact ⟨y, (hs.seq hy).mono (by simp [limbRegs]; omega), h1m ▸ hval ▸ hym, hy0, hy1.trans h11,
    hy10, fun i => (hyf _ (by simp)).trans (h1hi _ (by simp))⟩

/-! ## Section 7: Packed-end address and tail-masking helpers (`Code .exact 10`) -/

/-- Runtime-width register-only routine computing the boundary word, bit remainder, and tight end
address `base + packedWords N w₁ w₂` on `Data 10`. Inputs: `reg 0 = base`, `reg 1 = N`,
`reg 9 = w₁`. Outputs: `reg 3 = base + (N * w₁) / w₂`, `reg 5 = (N * w₁) % w₂`,
`reg 6 = base + packedWords N w₁ w₂`. Executes `Op.exactWidth`. -/
def packedEndCode : Code .exact 10 :=
  .seq wideOffsetCode <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.copy 6 3)) <|
  .branch (.lt 4 5)
    (.seq (.op (.const 4 1)) (.op (.exactBin .add 6 6 4)))
    .skip

private def maskTailBody : Code .exact 10 :=
  .seq (.op (.load 7 3)) <|
  .seq (.op (.exactBin .and 7 7 6)) <|
  .op (.store 3 7)

/-- Conditionally clears the high `w₂ - rem` bits of the boundary word at `reg 3` when
`reg 5 = rem` is nonzero, performing no memory accesses when `rem = 0`. -/
def maskTailCode : Code .exact 10 :=
  .seq (.op (.const 4 0)) <|
  .branch (.lt 4 5)
    (.seq
      (.seq (.op (.const 6 1)) <|
      .seq (.op (.exactBin .shiftLeft 6 6 5)) <|
      .seq (.op (.const 4 1)) (.op (.exactBin .sub 6 6 4)))
      maskTailBody)
    .skip

/-- Pure memory update zeroing trailing bits `[N * w₁, packedWords N w₁ w₂ * w₂)` anchored at
`base` when `(N * w₁) % w₂ ≠ 0`, and leaving `mem` unchanged otherwise. -/
def clearTailMem (base N w₁ w₂ : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let rem := (N * w₁) % w₂
  if 0 < rem then
    Function.update mem (base + (N * w₁) / w₂) (mem (base + (N * w₁) / w₂) &&& (2 ^ rem - 1))
  else
    mem

/-- `clearTailMem` leaves words outside `[base, base + packedWords N w₁ w₂)` untouched, preserves
per-word boundedness and every bit below `N * w₁`, and establishes `TrailingZero`. -/
theorem clearTailMem_spec {base N w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) :
    (∀ addr, addr < base → clearTailMem base N w₁ w₂ mem addr = mem addr) ∧
    (∀ addr, base + packedWords N w₁ w₂ ≤ addr → clearTailMem base N w₁ w₂ mem addr = mem addr) ∧
    (∀ addr, mem addr < 2 ^ w₂ → clearTailMem base N w₁ w₂ mem addr < 2 ^ w₂) ∧
    (∀ bit < N * w₁, readBit base w₂ (clearTailMem base N w₁ w₂ mem) bit =
      readBit base w₂ mem bit) ∧
    TrailingZero base N w₁ w₂ (clearTailMem base N w₁ w₂ mem) := by
  dsimp only [clearTailMem]
  set rem := (N * w₁) % w₂
  split_ifs with hrem
  · have hend : packedWords N w₁ w₂ = (N * w₁) / w₂ + 1 := by
      rw [packedWords_eq_div_add_ite hw₂, ite_eq_right_iff.mpr (fun hn => by omega)]
    refine ⟨fun a ha =>
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))) _ _,
      fun a ha => Function.update_of_ne (by omega) _ _, fun a ha => ?_, fun bit hbit => ?_,
      fun bit hlo hhi => ?_⟩
    · rcases eq_or_ne a (base + (N * w₁) / w₂) with rfl | hne
      · rw [Function.update_self]
        exact (Nat.and_two_pow_sub_one_lt _ _).trans_le
          (Nat.pow_le_pow_right two_pos (Nat.le_of_lt (Nat.mod_lt _ hw₂)))
      · rw [Function.update_of_ne hne]
        exact ha
    · rw [readBit_eq_testBit hw₂, readBit_eq_testBit hw₂]
      rcases eq_or_ne (bit / w₂) ((N * w₁) / w₂) with hq | hq
      · have hmod : bit % w₂ < rem := by stride_omega
        simp [hq, hmod]
      · rw [Function.update_of_ne (by omega)]
    · rw [readBit_eq_testBit hw₂]
      have hq : bit / w₂ = (N * w₁) / w₂ := by
        rw [hend, Nat.add_one_mul] at hhi
        stride_omega
      have hmod : rem ≤ bit % w₂ := by stride_omega
      simp [hq, show ¬bit % w₂ < rem by omega]
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ ha => ha, fun _ _ => rfl,
      fun bit hlo hhi => ?_⟩
    have hdm := Nat.div_add_mod (N * w₁) w₂
    have hend : packedWords N w₁ w₂ * w₂ = N * w₁ := by
      rw [packedWords_eq_div_add_ite hw₂,
        ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn), Nat.add_zero, Nat.mul_comm]
      omega
    omega

/-- Clearing the tail at `N` leaves every logical word `i < N` unchanged. -/
theorem readWord_clearTailMem_eq {base N w₁ w₂ i : ℕ} (hw₂ : 0 < w₂) (mem : ℕ → ℕ) (hi : i < N) :
    readWord base w₁ w₂ (clearTailMem base N w₁ w₂ mem) i = readWord base w₁ w₂ mem i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_readWord, testBit_readWord]
  by_cases hj : j < w₁
  · simp only [hj, decide_true, Bool.true_and]
    exact (clearTailMem_spec (base := base) (N := N) (w₁ := w₁) hw₂ mem).2.2.2.1
      (i * w₁ + j) (by stride_omega)
  · simp [hj]

/-- `packedEndCode` executes in at most `18` instructions under any frontier `L` (no memory access)
whenever `base + packedWords N w₁ w₂` fits in `w₂` bits, preserving `mem` and registers `0`, `1`,
and `9`. -/
theorem packedEndCode_execBounded {base N w₁ w₂ L : ℕ} {x : Data 10} (hw₂ : 0 < w₂)
    (hx : x.Bounded w₂) (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = N) (hr9 : x.regs 9 = w₁)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) :
    ∃ y : Data 10, ExecBounded w₂ L packedEndCode x y 18 ∧ y.mem = x.mem ∧
      y.regs 0 = base ∧ y.regs 1 = N ∧ y.regs 9 = w₁ ∧
      y.regs 3 = base + (N * w₁) / w₂ ∧ y.regs 5 = (N * w₁) % w₂ ∧
      y.regs 6 = base + packedWords N w₁ w₂ := by
  have hpe := packedWords_eq_div_add_ite (S := N) (w₁ := w₁) hw₂
  have hfit_div : Fits w₂ (base + wideWordOffset w₁ w₂ N) := by
    rw [wideWordOffset_eq_mul_div hw₂]
    have : base + N * w₁ / w₂ ≤ base + packedWords N w₁ w₂ := by
      rw [hpe]
      omega
    fits
  obtain ⟨x₁, h1, hm₁, h0, h1', _, h9, h3, h5⟩ :=
    wideOffsetCode_execBounded (L := L) hw₂ hx hr0 hr1 hr9 hfit_div
  rw [wideWordOffset_eq_mul_div hw₂] at h3
  rw [wideBitOffset_eq_mul_mod] at h5
  have hsuf : ∃ y : Data 10, ExecWithin w₂
      (.seq (.op (.const 4 0)) <| .seq (.op (.copy 6 3)) <|
      .branch (.lt 4 5) (.seq (.op (.const 4 1)) (.op (.exactBin .add 6 6 4))) .skip) x₁ y 5 ∧
      y.mem = x.mem ∧ y.regs 0 = base ∧ y.regs 1 = N ∧ y.regs 9 = w₁ ∧
      y.regs 3 = base + (N * w₁) / w₂ ∧ y.regs 5 = (N * w₁) % w₂ ∧
      y.regs 6 = base + packedWords N w₁ w₂ := by
    have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [h3, h5, h1f]
    · wram_simp [hm₁, h0, h1', h9, h3, h5]
      rw [hpe, ite_eq_right_iff.mpr (fun hn => by omega), Nat.add_assoc]
    · wram_simp [hm₁, h0, h1', h9, h3, h5]
      rw [hpe, ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn), Nat.add_zero]
    · exact hfit.of_le (by
        rw [hpe, ite_eq_right_iff.mpr (fun hn => by omega)]
        omega)
  obtain ⟨y, hy, hrest⟩ := hsuf
  exact ⟨y, h1.seq (ExecBounded.of_execWithin_regOnly (by decide) hy), hrest⟩

/-- `maskTailCode` executes in at most `9` instructions under frontier
`base + packedWords N w₁ w₂`, realizing `clearTailMem` while preserving registers `0` and `9`. -/
theorem maskTailCode_execBounded {base N w₁ w₂ : ℕ} {x : Data 10} (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hr3 : x.regs 3 = base + (N * w₁) / w₂) (hr5 : x.regs 5 = (N * w₁) % w₂) :
    ∃ y : Data 10, ExecBounded w₂ (base + packedWords N w₁ w₂) maskTailCode x y 9 ∧
      y.mem = clearTailMem base N w₁ w₂ x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 9 = x.regs 9 := by
  have h0 : ExecBounded (B := .exact) w₂ (base + packedWords N w₁ w₂)
      (.op (.const 4 0)) x (x.set 4 0) 1 := ExecBounded.const (fits_zero w₂)
  set rem := (N * w₁) % w₂
  by_cases hrem : 0 < rem
  · have hrl : rem < w₂ := Nat.mod_lt _ hw₂
    have hpow : Fits w₂ (2 ^ rem) := Nat.pow_lt_pow_right Nat.one_lt_two hrl
    have h1f : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
    have hbd : base + (N * w₁) / w₂ < base + packedWords N w₁ w₂ := by
      have := packedWords_eq_div_add_ite (S := N) (w₁ := w₁) hw₂
      rw [ite_eq_right_iff.mpr (fun hn => by omega)] at this
      omega
    have hpre : ∃ x₁ : Data 10, ExecWithin w₂
        (.seq (.op (.const 6 1)) <| .seq (.op (.exactBin .shiftLeft 6 6 5)) <|
        .seq (.op (.const 4 1)) (.op (.exactBin .sub 6 6 4))) (x.set 4 0) x₁ 4 ∧
        x₁.mem = x.mem ∧ x₁.regs 0 = x.regs 0 ∧ x₁.regs 3 = base + (N * w₁) / w₂ ∧
        x₁.regs 6 = 2 ^ rem - 1 ∧ x₁.regs 9 = x.regs 9 := by
      refine WP.exists_execWithin ?_
      wram_exec [hr5, h1f, Nat.one_shiftLeft, hpow, Nat.one_le_two_pow]
      wram_simp [hr3]
    obtain ⟨x₁, hpre_ew, hm₁, h0₁, h3₁, h6₁, h9₁⟩ := hpre
    set w0 := x.mem (base + (N * w₁) / w₂)
    have hm_fit : Fits w₂ w0 := hx.2 _
    let x₂ := (x₁.set 7 w0).set 7 (w0 &&& (2 ^ rem - 1))
    have hld : ExecBounded (B := .exact) w₂ (base + packedWords N w₁ w₂) (.op (.load 7 3)) x₁
        (x₁.set 7 w0) 1 := by
      have h := ExecBounded.load (B := .exact) (w := w₂) (L := base + packedWords N w₁ w₂)
        (x := x₁) (d := 7) (a := 3) (h3₁ ▸ hbd)
      rwa [hm₁, h3₁] at h
    have hand : ExecBounded (B := .exact) w₂ (base + packedWords N w₁ w₂)
        (.op (.exactBin .and 7 7 6)) (x₁.set 7 w0) x₂ 1 :=
      ExecBounded.alu (by simp [Basis.exact, StandardOp.evalExact, BinOp.evalExact, h6₁])
        (Nat.lt_of_le_of_lt Nat.and_le_left hm_fit)
    have hst : ExecBounded (B := .exact) w₂ (base + packedWords N w₁ w₂) (.op (.store 3 7)) x₂
        (x₂.write (base + (N * w₁) / w₂) (w0 &&& (2 ^ rem - 1))) 1 := by
      simpa [x₂, h3₁] using ExecBounded.store (B := .exact) (w := w₂)
        (L := base + packedWords N w₁ w₂) (x := x₂) (a := 3) (s := 7) (by simpa [x₂, h3₁] using hbd)
    refine ⟨x₂.write (base + (N * w₁) / w₂) (w0 &&& (2 ^ rem - 1)),
      (h0.seq (ExecBounded.branch_pos (by simp [Cond.Holds, hr5, rem, hrem])
        ((ExecBounded.of_execWithin_regOnly (by decide) hpre_ew).seq
          (hld.seq (hand.seq hst))))).mono (by omega),
      by simp [clearTailMem, rem, hrem, x₂, hm₁, w0], by simp [x₂, h0₁], by simp [x₂, h9₁]⟩
  · refine ⟨x.set 4 0, (h0.seq (ExecBounded.branch_neg (by simp [Cond.Holds, hr5, rem, hrem])
      ExecBoundedExact.skip.within)).mono (by omega), by simp [clearTailMem, rem, hrem], by simp,
      by simp⟩

end Cslib.WordRAM.WordSize
