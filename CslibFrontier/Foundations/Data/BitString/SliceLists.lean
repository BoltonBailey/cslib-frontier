/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Lists of bits from padded or truncated words

A slice keeps the available bits and fills every remaining position with false.
The input need not cover any part of the requested interval.
-/

public section

namespace Cslib.BitString

/-- Zero extension keeps the input prefix that fits, then appends the missing zeros. -/
theorem ofFn_zeroExtend {a b : ℕ} (x : BitString a) :
    List.ofFn (zeroExtend (d' := b) x) =
      (List.ofFn x).take b ++ List.replicate (b - a) false := by
  by_cases h : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp [List.ofFn_add, zeroExtend, List.take_of_length_le]
  · rw [← sliceBits_zero, ofFn_sliceBits_of_le x (by omega)]
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

/-- A slice starting at any offset has the requested length, with zeros beyond the input. -/
theorem ofFn_sliceBits {n : ℕ} (x : BitString n) (lo len : ℕ) :
    List.ofFn (sliceBits x lo len) =
      ((List.ofFn x).drop lo).take len ++ List.replicate (len - (n - lo)) false := by
  have sub := sliceBits_sliceBits (lo₁ := 0) (len₁ := lo + len) (lo₂ := lo)
    (len₂ := len) x le_rfl
  rw [Nat.zero_add, sliceBits_zero] at sub
  rw [← sub, ofFn_sliceBits_of_le _ le_rfl, ofFn_zeroExtend,
    List.drop_append, List.drop_replicate, List.take_append, List.take_replicate,
    List.drop_take, List.take_take, List.length_take, List.length_drop, List.length_ofFn]
  simp only [List.length_take, List.length_ofFn, Nat.add_sub_cancel_left, min_self]
  congr 2
  omega

end Cslib.BitString
