/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic

/-!
# Little-endian natural-number encoding for fixed-length byte strings

This module complements `Cslib.Crypto.natToFixedBytesBE` with little-endian encoding and decoding
between `ℕ` and `Cslib.Crypto.FixedBytes k`. Round-trip, range, and injectivity properties are
derived directly from Mathlib's `finFunctionFinEquiv` at base `2 ^ 8`.

## Main definitions

* `Cslib.Crypto.natToFixedBytesLE`: encode the low `8 * k` bits of a natural number as `k`
  little-endian bytes.
* `Cslib.Crypto.fixedBytesToNatLE`: decode a `k`-byte little-endian string into `[0, 2 ^ (8 * k))`.
* `Cslib.Crypto.bytesToNatLE`: decode a variable-length byte list as a little-endian unsigned
  integer (little-endian counterpart of `Cslib.Crypto.os2ip`).
* `Cslib.Crypto.natToBytesLE`: encode the low `8 * len` bits of a natural number as `len`
  little-endian bytes in a `List Byte`.

## Main results

* `Cslib.Crypto.fixedBytesToNatLE_natToFixedBytesLE`: decoding inverts `natToFixedBytesLE k` below
  `2 ^ (8 * k)`.
* `Cslib.Crypto.natToFixedBytesLE_fixedBytesToNatLE`: encoding inverts `fixedBytesToNatLE`.
* `Cslib.Crypto.fixedBytesToNatLE_lt`: `fixedBytesToNatLE b < 2 ^ (8 * k)`.
* `Cslib.Crypto.natToFixedBytesLE_injOn`: `natToFixedBytesLE k` is injective on
  `Set.Iio (2 ^ (8 * k))`.
* `Cslib.Crypto.bytesToNatLE_lt_pow`, `Cslib.Crypto.bytesToNatLE_append`,
  `Cslib.Crypto.bytesToNatLE_toList`: range bound, concatenation splitting, and agreement with
  `fixedBytesToNatLE` on `FixedBytes.toList`.
* `Cslib.Crypto.length_natToBytesLE`, `Cslib.Crypto.bytesToNatLE_natToBytesLE`,
  `Cslib.Crypto.natToBytesLE_bytesToNatLE`, `Cslib.Crypto.bytesToNatLE_injective_of_length_eq`:
  length, two-sided round-trip, and equal-length injectivity laws for variable-length little-endian
  byte codecs.
-/

public section

namespace Cslib.Crypto

/-- Encode a natural number as `k` little-endian bytes, retaining `n % 2 ^ (8 * k)`. -/
@[expose] def natToFixedBytesLE (k n : ℕ) : FixedBytes k :=
  fun i => ⟨(n / 2 ^ (8 * i.val)) % 2 ^ 8, Nat.mod_lt _ (by decide)⟩

/-- Decode a `k`-byte little-endian string as a natural number in `[0, 2 ^ (8 * k))`. -/
@[expose] def fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) : ℕ :=
  ∑ i : Fin k, (b i).val * 2 ^ (8 * i.val)

private theorem fixedBytesToNatLE_eq_finFunctionFinEquiv {k : ℕ} (b : FixedBytes k) :
    fixedBytesToNatLE b = (finFunctionFinEquiv b : ℕ) := by
  simp only [fixedBytesToNatLE, finFunctionFinEquiv_apply, pow_mul]

private theorem finFunctionFinEquiv_symm_eq_natToFixedBytesLE {k n : ℕ}
    (hn : n < (2 ^ 8) ^ k) :
    finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin ((2 ^ 8) ^ k)) = natToFixedBytesLE k n := by
  ext i
  simpa only [natToFixedBytesLE, pow_mul] using
    finFunctionFinEquiv_symm_apply_val (⟨n, hn⟩ : Fin ((2 ^ 8) ^ k)) i

/-- `fixedBytesToNatLE` is a left inverse of `natToFixedBytesLE k` below `2 ^ (8 * k)`. -/
theorem fixedBytesToNatLE_natToFixedBytesLE {k n : ℕ} (hn : n < 2 ^ (8 * k)) :
    fixedBytesToNatLE (natToFixedBytesLE k n) = n := by
  have hn' : n < (2 ^ 8) ^ k := by rwa [← pow_mul]
  rw [← finFunctionFinEquiv_symm_eq_natToFixedBytesLE hn', fixedBytesToNatLE_eq_finFunctionFinEquiv,
    Equiv.apply_symm_apply]

/-- `natToFixedBytesLE k` is a left inverse of `fixedBytesToNatLE`. -/
@[simp, scoped grind =] theorem natToFixedBytesLE_fixedBytesToNatLE {k : ℕ} (b : FixedBytes k) :
    natToFixedBytesLE k (fixedBytesToNatLE b) = b := by
  rw [fixedBytesToNatLE_eq_finFunctionFinEquiv,
    ← finFunctionFinEquiv_symm_eq_natToFixedBytesLE (finFunctionFinEquiv b).isLt]
  exact finFunctionFinEquiv.symm_apply_apply b

/-- `fixedBytesToNatLE` always lies strictly below `2 ^ (8 * k)`. -/
theorem fixedBytesToNatLE_lt {k : ℕ} (b : FixedBytes k) :
    fixedBytesToNatLE b < 2 ^ (8 * k) := by
  rw [fixedBytesToNatLE_eq_finFunctionFinEquiv, pow_mul]
  exact (finFunctionFinEquiv b).isLt

/-- `natToFixedBytesLE k` is injective on `Set.Iio (2 ^ (8 * k))` (in particular on `u16` for
`k = 2` and `u64` for `k = 8`). -/
theorem natToFixedBytesLE_injOn (k : ℕ) :
    Set.InjOn (natToFixedBytesLE k) (Set.Iio (2 ^ (8 * k))) := fun _ hx _ hy hxy => by
  rw [← fixedBytesToNatLE_natToFixedBytesLE hx, ← fixedBytesToNatLE_natToFixedBytesLE hy, hxy]

/-- Decode a byte list as a little-endian unsigned integer. -/
@[expose] def bytesToNatLE : List Byte → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * bytesToNatLE bs

/-- The empty byte list decodes to `0`. -/
@[simp, scoped grind =] theorem bytesToNatLE_nil : bytesToNatLE [] = 0 := rfl

/-- Prepending a least-significant byte shifts the tail by `256`. -/
@[simp, scoped grind =] theorem bytesToNatLE_cons (b : Byte) (bs : List Byte) :
    bytesToNatLE (b :: bs) = b.val + 256 * bytesToNatLE bs := rfl

/-- Any `k`-byte list decodes strictly below `256 ^ k`. -/
theorem bytesToNatLE_lt_pow (bs : List Byte) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.val < 256 := b.isLt
    have hpow : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [bytesToNatLE_cons, List.length_cons, hpow]
    have hmul : 256 * (bytesToNatLE bs + 1) ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_left 256 ih
    omega

scoped grind_pattern bytesToNatLE_lt_pow => bytesToNatLE bs

/-- Little-endian decoding splits across list concatenation. -/
@[scoped grind =] theorem bytesToNatLE_append (xs ys : List Byte) :
    bytesToNatLE (xs ++ ys) = bytesToNatLE xs + 256 ^ xs.length * bytesToNatLE ys := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have hpow : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [List.cons_append, bytesToNatLE_cons, ih, List.length_cons, hpow]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega

/-- `bytesToNatLE` on `b.toList` agrees with `Cslib.Crypto.fixedBytesToNatLE b`. -/
@[simp, scoped grind =] theorem bytesToNatLE_toList {k : ℕ} (b : FixedBytes k) :
    bytesToNatLE b.toList = fixedBytesToNatLE b := by
  induction k with
  | zero => simp [FixedBytes.toList, fixedBytesToNatLE]
  | succ k ih =>
    rw [FixedBytes.toList, List.ofFn_succ, bytesToNatLE_cons]
    have htail : bytesToNatLE (List.ofFn fun i : Fin k => b i.succ) =
        fixedBytesToNatLE (fun i : Fin k => b i.succ) := ih (fun i => b i.succ)
    rw [htail, fixedBytesToNatLE, fixedBytesToNatLE, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Fin.val_succ,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm 256, Nat.mul_assoc, Nat.mul_comm (2 ^ (8 * i.val)) 256]

/-- Encode the low `8 * len` bits of a natural number as `len` little-endian bytes. -/
@[expose] def natToBytesLE : ℕ → ℕ → List Byte
  | 0, _ => []
  | k + 1, n => ⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: natToBytesLE k (n / 256)

/-- `natToBytesLE len n` has exact length `len`. -/
@[simp, scoped grind =] theorem length_natToBytesLE (len n : ℕ) :
    (natToBytesLE len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBytesLE, ih]

/-- Decoding `natToBytesLE len n` recovers `n % 256 ^ len`. -/
@[simp, scoped grind =] theorem bytesToNatLE_natToBytesLE (len n : ℕ) :
    bytesToNatLE (natToBytesLE len n) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [natToBytesLE, Nat.mod_one]
  | succ k ih =>
    simp only [natToBytesLE, bytesToNatLE_cons, ih]
    rw [Nat.pow_succ']
    have h1 := Nat.div_add_mod (n % (256 * 256 ^ k)) 256
    have h2 : n % (256 * 256 ^ k) / 256 = n / 256 % 256 ^ k := by
      rw [Nat.mul_comm]
      exact Nat.mod_mul_left_div_self n 256 (256 ^ k)
    have h3 : n % (256 * 256 ^ k) % 256 = n % 256 :=
      Nat.mod_mod_of_dvd n (dvd_mul_right 256 _)
    omega

/-- Encoding `bytesToNatLE bs` at width `bs.length` recovers `bs`. -/
@[simp, scoped grind =] theorem natToBytesLE_bytesToNatLE (bs : List Byte) :
    natToBytesLE bs.length (bytesToNatLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.val < 256 := b.isLt
    simp only [List.length_cons, bytesToNatLE_cons, natToBytesLE, List.cons.injEq]
    refine ⟨Fin.ext ?_, ?_⟩
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    · rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hb, Nat.zero_add]
      exact ih

/-- `bytesToNatLE` is injective on equal-length byte lists. -/
theorem bytesToNatLE_injective_of_length_eq {xs ys : List Byte}
    (hlen : xs.length = ys.length) (h : bytesToNatLE xs = bytesToNatLE ys) :
    xs = ys := by
  have hx := natToBytesLE_bytesToNatLE xs
  have hy := natToBytesLE_bytesToNatLE ys
  rw [hlen, h] at hx
  exact hx.symm.trans hy

private example :
    natToFixedBytesLE 2 0x1234 ⟨0, by decide⟩ = 0x34 ∧
    natToFixedBytesLE 2 0x1234 ⟨1, by decide⟩ = 0x12 ∧
    fixedBytesToNatLE (natToFixedBytesLE 2 0x1234) = 0x1234 ∧
    natToFixedBytesLE 2 (2 ^ 16) = natToFixedBytesLE 2 0 ∧
    bytesToNatLE [0x34, 0x12] = 0x1234 ∧
    natToBytesLE 2 0x1234 = [0x34, 0x12] := by
  decide

end Cslib.Crypto
