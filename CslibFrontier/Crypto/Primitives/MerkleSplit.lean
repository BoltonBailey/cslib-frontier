/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

/-!
# Left-Complete Binary Hash-Tree Split Size

This lightweight, low-fan-out module defines `Cslib.Crypto.largestPowerOfTwoLt`, the largest power
of two strictly smaller than `n` (`2 ^ ⌊log₂ (n - 1)⌋` for `n ≥ 2`, and `0` for `n ≤ 1`),
together with its arithmetic bounds and uniqueness characterization. Both unpadded RFC 6962 /
tiled transparency-log Merkle trees (`CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree`) and
BLAKE3 binary tree hashing mode (`CslibFrontier.Crypto.Protocols.Hash.Blake3Tree`) split a tree of
`n ≥ 2` leaves or chunks into a left subtree of size `largestPowerOfTwoLt n` and a right subtree
of the remaining `n - largestPowerOfTwoLt n` entries.

Uniform polynomial-time computability on unary counters lives in
`CslibFrontier.Crypto.Primitives.MerkleSplit.PolyTime`.

## Main definitions

* `Cslib.Crypto.largestPowerOfTwoLt`: largest power of two strictly less than `n` (`0` for
  `n ≤ 1`).

## Main results

* `Cslib.Crypto.largestPowerOfTwoLt_zero`, `Cslib.Crypto.largestPowerOfTwoLt_one`,
  `Cslib.Crypto.largestPowerOfTwoLt_add_two`, `Cslib.Crypto.largestPowerOfTwoLt_two_pow_succ`:
  normal-form equations.
* `Cslib.Crypto.largestPowerOfTwoLt_eq_two_pow_log`, `Cslib.Crypto.largestPowerOfTwoLt_eq_of_pow`:
  logarithmic formula and uniqueness characterization.
* `Cslib.Crypto.largestPowerOfTwoLt_pos`, `Cslib.Crypto.largestPowerOfTwoLt_lt`,
  `Cslib.Crypto.le_two_mul_largestPowerOfTwoLt`: positivity, strict upper bound, and half-size
  lower bound (registered as `scoped grind_pattern`s).

## References

* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Section 2.1.
* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Section 4.3.2.
-/

public section

namespace Cslib.Crypto

/-- The largest power of two strictly smaller than `n` (`2 ^ ⌊log₂ (n - 1)⌋` for `n ≥ 2`, and `0`
for `n ≤ 1`), giving the left-subtree split size in unpadded RFC 6962 Merkle trees ([RFC6962],
Section 2.1) and BLAKE3 binary tree mode ([C2SPBLAKE3], Section 4.3.2). -/
@[expose] def largestPowerOfTwoLt (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else 2 ^ (n - 1).log2

/-- No positive power of two is strictly smaller than `0`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_zero : largestPowerOfTwoLt 0 = 0 := rfl

/-- No positive power of two is strictly smaller than `1`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_one : largestPowerOfTwoLt 1 = 0 := rfl

/-- For `n ≥ 2` written as `n + 2`, `largestPowerOfTwoLt (n + 2) = 2 ^ Nat.log2 (n + 1)`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_add_two (n : ℕ) :
    largestPowerOfTwoLt (n + 2) = 2 ^ Nat.log2 (n + 1) := rfl

/-- For `n ≥ 2`, `largestPowerOfTwoLt n` equals `2 ^ Nat.log 2 (n - 1)`. -/
theorem largestPowerOfTwoLt_eq_two_pow_log {n : ℕ} (hn : 2 ≤ n) :
    largestPowerOfTwoLt n = 2 ^ Nat.log 2 (n - 1) := by
  have hnot : ¬ n ≤ 1 := by omega
  simp only [largestPowerOfTwoLt, hnot, ↓reduceIte, Nat.log2_eq_log_two]

/-- For `n ≥ 2`, `largestPowerOfTwoLt n` is positive. -/
theorem largestPowerOfTwoLt_pos {n : ℕ} (hn : 2 ≤ n) : 0 < largestPowerOfTwoLt n := by
  rw [largestPowerOfTwoLt_eq_two_pow_log hn]
  exact Nat.two_pow_pos _

scoped grind_pattern largestPowerOfTwoLt_pos => largestPowerOfTwoLt n

/-- For `n ≥ 1`, `largestPowerOfTwoLt n` is strictly less than `n`. -/
theorem largestPowerOfTwoLt_lt {n : ℕ} (hn : 1 ≤ n) : largestPowerOfTwoLt n < n := by
  by_cases h1 : n ≤ 1
  · simp only [largestPowerOfTwoLt, h1, ↓reduceIte]
    omega
  · rw [largestPowerOfTwoLt_eq_two_pow_log (by omega)]
    have hle : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    omega

scoped grind_pattern largestPowerOfTwoLt_lt => largestPowerOfTwoLt n

/-- For `n ≥ 2`, `n` is at most twice `largestPowerOfTwoLt n`. -/
theorem le_two_mul_largestPowerOfTwoLt {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 * largestPowerOfTwoLt n := by
  rw [largestPowerOfTwoLt_eq_two_pow_log hn]
  have hlt : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (n - 1)
  rw [Nat.pow_succ'] at hlt
  omega

scoped grind_pattern le_two_mul_largestPowerOfTwoLt => largestPowerOfTwoLt n

/-- Uniqueness characterization: if `2 ^ j < n ≤ 2 * 2 ^ j`, then `largestPowerOfTwoLt n = 2 ^ j`.
-/
theorem largestPowerOfTwoLt_eq_of_pow {n j : ℕ} (hlt : 2 ^ j < n) (hle : n ≤ 2 * 2 ^ j) :
    largestPowerOfTwoLt n = 2 ^ j := by
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [largestPowerOfTwoLt_eq_two_pow_log (by omega)]
  have hlog : Nat.log 2 (n - 1) = j := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ
        (Nat.log_lt_of_lt_pow (by omega) (by rw [Nat.pow_succ']; omega))
    · exact Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  rw [hlog]

/-- For a power of two `2 ^ (j + 1)`, the largest strictly smaller power of two is `2 ^ j`. -/
@[simp, scoped grind =]
theorem largestPowerOfTwoLt_two_pow_succ (j : ℕ) :
    largestPowerOfTwoLt (2 ^ (j + 1)) = 2 ^ j :=
  largestPowerOfTwoLt_eq_of_pow
    (by
      rw [Nat.pow_succ']
      have := Nat.two_pow_pos j
      omega)
    (by rw [Nat.pow_succ'])

end Cslib.Crypto
