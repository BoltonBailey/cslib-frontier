/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Bits
public import Batteries.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Foundations.Data.Nat.Radix
import Mathlib.Tactic.Linarith

/-!
# Fixed-width packed words

A fixed tuple of bounded words stores an initial segment of a bit stream. Reading a field
constrains its entire value, including all bits outside the specified width.

`Cslib.BitString.readPackedBitImpl` computes `readPackedBit` directly by division and remainder,
and the `@[csimp]` theorem `Cslib.BitString.readPackedBit_eq_readPackedBitImpl` replaces
`readPackedBit` with it in compiled code (`#eval`, `#guard`, and downstream compiled callers such
as `readPackedField`). The logical definition `readPackedBit`, its lemmas, and kernel reduction
are unchanged. This module does not certify a runtime bound.

## Main definitions

* `Cslib.BitString.packRadix`: bounded fields in a common radix.
* `Cslib.BitString.packWords`: split a bit stream into a fixed tuple of words.
* `Cslib.BitString.readPackedBit`: read one bit of a fixed tuple of words by its address.
* `Cslib.BitString.readPackedBitImpl`: direct division/remainder compiler implementation of
  `readPackedBit`.
* `Cslib.BitString.readPackedField`: read a bounded-width field across word boundaries.

## Main results

* `Cslib.BitString.readPackedBit_eq_readPackedBitImpl`: proved compiler replacement of
  `readPackedBit` by `readPackedBitImpl`.
* `Cslib.BitString.packRadix_field`: exact radix-field decoding.
* `Cslib.BitString.packWords_congr`: packed words depend only on their in-range input bits.
* `Cslib.BitString.readPackedField_packWords`: exact field decoding.
* `Cslib.BitString.readPackedField_fields`: decoding fixed-width consecutive fields.
* `Cslib.BitString.packWords_readPackedField`: repacking consecutive fields recovers the words.
-/

@[expose] public section

namespace Cslib.BitString

open scoped BigOperators

/-- Pack a bit stream into `B` words of `h` bits each. -/
def packWords (f : ℕ → Bool) (h B : ℕ) (r : Fin B) : ℕ :=
  Nat.ofBits (fun b : Fin h => f (r.val * h + b.val))

/-- Each packed word is below `2 ^ h`. -/
theorem packWords_lt (f : ℕ → Bool) (h B : ℕ) (r : Fin B) :
    packWords f h B r < 2 ^ h := Nat.ofBits_lt_two_pow _

/-- Packed words agree when their input streams agree throughout the represented capacity. -/
theorem packWords_congr {f g : ℕ → Bool} {h B : ℕ}
    (heq : ∀ a < B * h, f a = g a) : packWords f h B = packWords g h B := by
  funext r
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < h
  · rw [packWords, packWords, Nat.testBit_ofBits_lt _ _ hb, Nat.testBit_ofBits_lt _ _ hb]
    exact heq _ ((Nat.add_lt_add_left hb _).trans_le
      (Nat.succ_mul r.val h ▸ Nat.mul_le_mul_right h r.isLt))
  · simp only [packWords, Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]

/-- Read one bit of a fixed tuple; unused addresses are false. -/
def readPackedBit {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (a : ℕ) : Bool :=
  decide (∃ r : Fin B, ∃ b : Fin h, r.val * h + b.val = a ∧ (w r).testBit b.val = true)

/-- An in-range packed bit is the corresponding bit of its containing word. -/
theorem readPackedBit_eq_word {B h a : ℕ} (w : Fin B → ℕ) (ha : a < B * h) :
    readPackedBit h w a =
      (w ⟨a / h, (Nat.div_lt_iff_lt_mul
        (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha))).mpr ha⟩).testBit (a % h) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
  apply Bool.eq_iff_iff.mpr
  simp only [readPackedBit, decide_eq_true_eq]
  refine ⟨?_, fun hbit => ⟨⟨a / h, (Nat.div_lt_iff_lt_mul hh).mpr ha⟩, ⟨a % h, Nat.mod_lt _ hh⟩,
    by simpa only [Nat.mul_comm] using Nat.div_add_mod a h, hbit⟩⟩
  rintro ⟨r, b, rfl, hbit⟩
  have hdiv : (r.val * h + b.val) / h = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (r.val * h + b.val) % h = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  rwa [show (⟨_, _⟩ : Fin B) = r from Fin.ext hdiv, hmod]

/-- Direct division/remainder compiler implementation of `readPackedBit`. -/
def readPackedBitImpl {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (a : ℕ) : Bool :=
  if 0 < h then
    let q := a / h
    if hr : q < B then
      (w ⟨q, hr⟩).testBit (a % h)
    else
      false
  else
    false

/-- Proved compiler replacement of `readPackedBit` by `readPackedBitImpl`. -/
@[csimp]
theorem readPackedBit_eq_readPackedBitImpl : @readPackedBit = @readPackedBitImpl := by
  funext B h w a
  unfold readPackedBitImpl
  dsimp only
  split_ifs with hh hr
  · exact readPackedBit_eq_word w ((Nat.div_lt_iff_lt_mul hh).mp hr)
  · simp only [readPackedBit, decide_eq_false_iff_not, not_exists, not_and]
    intro r b heq _
    have hdiv : a / h = r.val := by
      rw [← heq, Nat.mul_comm r.val h, Nat.mul_add_div hh, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    exact hr (hdiv ▸ r.isLt)
  · simp only [readPackedBit, decide_eq_false_iff_not, not_exists, not_and]
    intro _ b
    omega

/-- Decode exactly `s` bits starting at address `a`, with every higher bit zero. -/
def readPackedField {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (a s : ℕ) : ℕ :=
  Nat.ofBits (fun b : Fin s => readPackedBit h w (a + b.val))

/-- A field of width `s` is below `2 ^ s`. -/
theorem readPackedField_lt {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (a s : ℕ) :
    readPackedField h w a s < 2 ^ s := Nat.ofBits_lt_two_pow _

/-- Bit `b` of the field of width `s` at address `a` is set exactly when `b < s` and the packed
bit at address `a + b`, bit `t` of word `r` with `r * h + t = a + b`, is set. -/
theorem readPackedField_testBit {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (a s b : ℕ) :
    (readPackedField h w a s).testBit b = true ↔
      b < s ∧ ∃ r : Fin B, ∃ t : Fin h, r.val * h + t.val = a + b ∧
        (w r).testBit t.val = true := by
  by_cases hb : b < s <;> simp [readPackedField, Nat.testBit_ofBits, hb, readPackedBit]

/-- Every bit below the total capacity is recovered from the packed tuple. -/
theorem readPackedBit_packWords (f : ℕ → Bool) {h B a : ℕ} (ha : a < B * h) :
    readPackedBit h (packWords f h B) a = f a := by
  apply Bool.eq_iff_iff.mpr
  simp only [readPackedBit, decide_eq_true_eq]
  constructor
  · rintro ⟨r, b, he, hb⟩
    simpa only [packWords, Nat.testBit_ofBits_lt _ _ b.isLt, he] using hb
  · intro hf
    have hh : 0 < h := by nlinarith
    refine ⟨⟨a / h, (Nat.div_lt_iff_lt_mul hh).mpr ha⟩,
      ⟨a % h, Nat.mod_lt _ hh⟩, ?_, ?_⟩
    · simpa only [Nat.mul_comm] using Nat.div_add_mod a h
    · simpa only [packWords, Nat.testBit_ofBits_lt _ _ (Nat.mod_lt a hh),
        Nat.mul_comm (a / h), Nat.div_add_mod] using hf

/-- A fitting field is recovered exactly, including high zero bits. -/
theorem readPackedField_packWords (f : ℕ → Bool) {h B a s z : ℕ}
    (ha : a + s ≤ B * h) (hz : z < 2 ^ s) (hf : ∀ b < s, f (a + b) = z.testBit b) :
    readPackedField h (packWords f h B) a s = z := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < s
  · rw [readPackedField, Nat.testBit_ofBits_lt _ _ hb, readPackedBit_packWords f (by lia)]
    exact hf b hb
  · rw [readPackedField, Nat.testBit_ofBits_ge _ _ (by lia)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hz
      (Nat.pow_le_pow_right (by decide) (show s ≤ b by lia)))).symm

/-- Consecutive fixed-width fields can be packed and decoded without overlap. -/
theorem readPackedField_fields (v : ℕ → ℕ) {h B q s : ℕ}
    (ha : q * s + s ≤ B * h) (hv : v q < 2 ^ s) :
    readPackedField h (packWords (fun a => (v (a / s)).testBit (a % s)) h B)
      (q * s) s = v q := by
  apply readPackedField_packWords _ ha hv
  intro b hb
  have hs : 0 < s := Nat.zero_lt_of_lt hb
  rw [Nat.mul_comm q s, Nat.mul_add_div hs, Nat.div_eq_of_lt hb, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Splitting bounded words into consecutive fields and repacking those fields recovers every
word, including when a field crosses a word boundary. -/
theorem packWords_readPackedField {h B s : ℕ} (hs : 0 < s)
    (w : Fin B → ℕ) (hw : ∀ r, w r < 2 ^ h) :
    packWords
        (fun a => (readPackedField h w (a / s * s) s).testBit (a % s)) h B = w := by
  funext r
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < h
  · have hh : 0 < h := Nat.zero_lt_of_lt hb
    have ha : r.val * h + b < B * h := (Nat.add_lt_add_left hb _).trans_le
      (Nat.succ_mul r.val h ▸ Nat.mul_le_mul_right h r.isLt)
    have haddress : (r.val * h + b) / s * s + (r.val * h + b) % s = r.val * h + b := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (r.val * h + b) s
    rw [packWords, Nat.testBit_ofBits_lt _ _ hb, readPackedField,
      Nat.testBit_ofBits_lt _ _ (Nat.mod_lt _ hs), haddress, readPackedBit_eq_word w ha]
    have hdiv : (r.val * h + b) / h = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (r.val * h + b) % h = b := by
      rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [show (⟨_, _⟩ : Fin B) = r from Fin.ext hdiv, hmod]
  · rw [packWords, Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
    exact (Nat.testBit_lt_two_pow ((hw r).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb)))).symm

/-- Pack `n` radix-`base` fields, least significant field first. -/
def packRadix (base n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * base ^ i

/-- Bounded fields fit the total radix capacity, including the empty tuple. -/
theorem packRadix_lt {base n : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < base) : packRadix base n f < base ^ n := by
  have h := (finFunctionFinEquiv (fun i : Fin n => (⟨f i, hf i i.isLt⟩ : Fin base))).isLt
  rw [finFunctionFinEquiv_apply] at h
  rw [packRadix, ← Fin.sum_univ_eq_sum_range (fun i => f i * base ^ i)]
  exact h

/-- Reading a radix field recovers its entire value, with no contributions from other fields. -/
theorem packRadix_field {base n i : ℕ} (f : ℕ → ℕ)
    (hf : ∀ j < n, f j < base) (hi : i < n) :
    packRadix base n f / base ^ i % base = f i := by
  have h := Cslib.Radix.digit_ofDigits (List.ofFn fun j : Fin n => f j)
    (by simpa using fun j : Fin n => hf j j.isLt) i (by simpa using hi)
  simpa only [Cslib.Radix.digit_eq_div_pow_mod, Nat.ofDigits_ofFn_eq_sum,
    Fin.sum_univ_eq_sum_range (fun j => f j * base ^ j), List.getElem_ofFn, packRadix] using h

end Cslib.BitString
