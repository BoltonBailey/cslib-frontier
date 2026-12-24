/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! # Pure binary-size facts

Moved from the legacy binary calculus. No computability predicate is imported or introduced here.
The size lemmas are independent of the computability predicates.
-/

namespace Turing.MultiTapeTM

/-- The length of `encNat` is monotone. -/
public lemma length_encNat_mono {m n : ℕ} (h : m ≤ n) : (encNat m).length ≤ (encNat n).length := by
  simpa [Nat.size_eq_bits_len] using Nat.size_le_size h

/-- A number is at least as large as its length. -/
public theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self n

/-- The binary length of a power is at most the exponent times the binary length of the base,
plus one. -/
public theorem length_encNat_pow_le (n d : ℕ) :
    (encNat (n ^ d)).length ≤ d * (encNat n).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_pow_le n d

/-- For positive `n`, the next power of two `2 ^ n.size` is at most `2 * n`. -/
public theorem two_pow_size_le_two_mul {n : ℕ} (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  calc
    2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    _ ≤ n * 2 := Nat.mul_le_mul_right 2 hlo
    _ = 2 * n := Nat.mul_comm _ _


-- upstream: vendored crei:crei/tidy-universal @9cce4cc7 (unsubmitted)
-- vendored: `length_encNat_add_le` below, from that revision's `CslibFrontier/Binary`

/-- Adding `i` adds at most `i` bits. -/
public lemma length_encNat_add_le (n i : ℕ) : (encNat (n + i)).length ≤ (encNat n).length + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine le_trans ?_ (Nat.add_le_add_right ih 1)
    simp only [encNat_apply, Nat.size_eq_bits_len, ← Nat.add_assoc]
    refine Nat.size_le.mpr ((Nat.succ_le_of_lt (Nat.lt_size_self _)).trans_lt ?_)
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := (n + i).size)
    omega

/-- The binary encoding length of `n` under `encNat` equals its bit-length `Nat.size n`. -/
public theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- The binary length of a sum is bounded by the sum of the input lengths plus one. -/
public theorem length_encNat_add_le_add (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [length_encNat_eq_size]
  exact Nat.size_add_le a b

/-- A product is at most as long as its factors together. -/
public theorem length_encNat_mul_le (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  simp only [length_encNat_eq_size]
  exact Nat.size_mul_le a b

end Turing.MultiTapeTM
