/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder

/-!
# Big-endian natural-number octet codecs (`I2OSP` and `OS2IP`)

This module complements `Cslib.Crypto.natToFixedBytesBE`
(`CslibFrontier.Crypto.Primitives.ByteString`) and `Cslib.Crypto.natToFixedBytesLE`
(`CslibFrontier.Crypto.Primitives.ByteString.LittleEndian`) with the exact big-endian
integer-to-octet-string (`i2osp`) and octet-string-to-integer (`os2ip`) codecs of RFC 8017
[RFC8017], Sections 4.1–4.2, over `List Cslib.Crypto.Byte`.

Unlike `natToFixedBytesBE` (which truncates modulo `2 ^ (8 * n)` into `FixedBytes n`), `i2osp`
rejects out-of-range inputs (`256 ^ len ≤ n`) with `none` and takes the octet length first so
`i2osp 2` partially applies as a 2-byte big-endian encoder. On the non-truncating range
`n < 256 ^ len`, `i2osp_eq_natToFixedBytesBE` proves exact agreement with
`(natToFixedBytesBE len n).toList`, and `os2ip_natToFixedBytesBE` relates `os2ip` to
`natToFixedBytesBE` for all `n`.

## Main definitions

* `Cslib.Crypto.i2osp`: big-endian integer-to-octet-string encoder (`I2OSP`), returning `none` when
  `256 ^ len ≤ n`.
* `Cslib.Crypto.os2ip`: big-endian octet-string-to-integer decoder (`OS2IP`).

## Main results

* `Cslib.Crypto.i2osp_eq_none_iff`, `Cslib.Crypto.i2osp_isSome_iff`, `Cslib.Crypto.i2osp_length`:
  exact failure set and output length of `i2osp`.
* `Cslib.Crypto.os2ip_lt_pow`, `Cslib.Crypto.os2ip_append`: range bound and concatenation law for
  `os2ip`.
* `Cslib.Crypto.os2ip_i2osp`, `Cslib.Crypto.i2osp_os2ip`: exact two-way round trip between `i2osp`
  and `os2ip`.
* `Cslib.Crypto.i2osp_injective`, `Cslib.Crypto.i2osp_append_inj`,
  `Cslib.Crypto.os2ip_injective_of_length_eq`: injectivity and prefix-freeness of `i2osp` on
  successful outputs, and injectivity of `os2ip` on equal-length byte lists.
* `Cslib.Crypto.os2ip_natToFixedBytesBE`, `Cslib.Crypto.i2osp_eq_natToFixedBytesBE`,
  `Cslib.Crypto.bytesToBitsBE_natToFixedBytesBE_eq_iff`: exact agreement between `i2osp` / `os2ip`,
  big-endian bits, and `Cslib.Crypto.natToFixedBytesBE`.

## References

* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Sections 4.1–4.2.
-/

public section

namespace Cslib.Crypto

open Cslib.BitString

/-- Encode a nonnegative integer `n` as a big-endian byte list of exact length `len`
(`I2OSP(n, len)` of [RFC8017], Section 4.1), returning `none` when `256 ^ len ≤ n`. Takes `len`
first so `i2osp 2` partially applies as a 2-byte big-endian encoder. -/
@[expose] def i2osp : ℕ → ℕ → Option (List Byte)
  | 0, n => if n = 0 then some [] else none
  | k + 1, n =>
      if n < 256 ^ (k + 1) then
        (i2osp k (n % 256 ^ k)).map (⟨n / 256 ^ k % 256, Nat.mod_lt _ (by decide)⟩ :: ·)
      else
        none

/-- Decode a big-endian byte list into a natural number (`OS2IP` of [RFC8017], Section 4.2). -/
@[expose] def os2ip : List Byte → ℕ
  | [] => 0
  | b :: bs => b.val * 256 ^ bs.length + os2ip bs

/-- `os2ip` of the empty byte list is `0`. -/
@[simp, scoped grind =] theorem os2ip_nil : os2ip [] = 0 := rfl

/-- `os2ip` peels the most-significant byte at base `256 ^ bs.length`. -/
@[simp, scoped grind =] theorem os2ip_cons (b : Byte) (bs : List Byte) :
    os2ip (b :: bs) = b.val * 256 ^ bs.length + os2ip bs := rfl

/-- Every `len`-byte big-endian integer lies strictly below `256 ^ len`. -/
theorem os2ip_lt_pow (bs : List Byte) : os2ip bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.val < 256 := b.isLt
    have hpow : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [os2ip_cons, List.length_cons, hpow]
    have hmul : (b.val + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

scoped grind_pattern os2ip_lt_pow => os2ip bs

/-- `os2ip` splits across concatenation by shifting the prefix by `256 ^ ys.length`. -/
theorem os2ip_append (xs ys : List Byte) :
    os2ip (xs ++ ys) = os2ip xs * 256 ^ ys.length + os2ip ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, os2ip_cons, List.length_append, ih, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

/-- `i2osp len n` fails if and only if `256 ^ len ≤ n`. -/
@[simp, scoped grind =] theorem i2osp_eq_none_iff {len n : ℕ} :
    i2osp len n = none ↔ 256 ^ len ≤ n := by
  induction len generalizing n with
  | zero =>
    simp only [i2osp, Nat.pow_zero]
    split
    · next h0 =>
      simp only [reduceCtorEq, false_iff, Nat.not_le]
      omega
    · next h0 =>
      simp only [true_iff]
      omega
  | succ k ih =>
    simp only [i2osp]
    by_cases h : n < 256 ^ (k + 1)
    · simp only [h, ↓reduceIte, Option.map_eq_none_iff]
      have hmod : ¬ 256 ^ k ≤ n % 256 ^ k :=
        Nat.not_le.mpr (Nat.mod_lt n (Nat.pow_pos (by decide : 0 < 256)))
      have hne : i2osp k (n % 256 ^ k) ≠ none := fun hnone => hmod (ih.mp hnone)
      exact ⟨fun hnone => absurd hnone hne, fun hle => absurd h (Nat.not_lt.mpr hle)⟩
    · simp only [h, ↓reduceIte, true_iff]
      exact Nat.le_of_not_lt h

/-- `i2osp len n` succeeds if and only if `n < 256 ^ len`. -/
@[simp, scoped grind =] theorem i2osp_isSome_iff {len n : ℕ} :
    (i2osp len n).isSome ↔ n < 256 ^ len := by
  rw [Option.isSome_iff_ne_none, ne_eq, i2osp_eq_none_iff, Nat.not_le]

/-- Every byte list produced by `i2osp len n` has exact length `len`. -/
theorem i2osp_length {len n : ℕ} {bs : List Byte} (h : i2osp len n = some bs) :
    bs.length = len := by
  induction len generalizing n bs with
  | zero =>
    simp only [i2osp] at h
    split at h
    · cases h
      rfl
    · cases h
  | succ k ih =>
    simp only [i2osp] at h
    split at h
    · obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.length_cons, ih htail]
    · cases h

/-- Decoding the output of `i2osp len n` via `os2ip` recovers `n` exactly. -/
theorem os2ip_i2osp {len n : ℕ} {bs : List Byte} (h : i2osp len n = some bs) :
    os2ip bs = n := by
  induction len generalizing n bs with
  | zero =>
    simp only [i2osp] at h
    split at h
    · next h0 =>
      cases h
      exact h0.symm
    · cases h
  | succ k ih =>
    simp only [i2osp] at h
    split at h
    · next hlt =>
      obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
      have hlen : tail.length = k := i2osp_length htail
      have hdiv_lt : n / 256 ^ k < 256 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 256))]
        rwa [← Nat.pow_succ']
      simp only [os2ip_cons, hlen, ih htail, Nat.mod_eq_of_lt hdiv_lt]
      exact Nat.div_add_mod' n (256 ^ k)
    · cases h

/-- Encoding `os2ip bs` at length `bs.length` via `i2osp` recovers `bs` for every byte list. -/
@[simp, scoped grind =] theorem i2osp_os2ip (bs : List Byte) :
    i2osp bs.length (os2ip bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlt : os2ip (b :: bs) < 256 ^ (bs.length + 1) := os2ip_lt_pow (b :: bs)
    have hpos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide : 0 < 256)
    have hrem : os2ip bs < 256 ^ bs.length := os2ip_lt_pow bs
    have hdiv : os2ip (b :: bs) / 256 ^ bs.length = b.val := by
      simp only [os2ip_cons]
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod : os2ip (b :: bs) % 256 ^ bs.length = os2ip bs := by
      simp only [os2ip_cons]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hbyte : (⟨b.val % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = b :=
      Fin.ext (Nat.mod_eq_of_lt b.isLt)
    simp only [List.length_cons, i2osp, hlt, ↓reduceIte, hdiv, hmod, hbyte, ih, Option.map_some]

/-- `i2osp len` is injective on successful outputs. -/
theorem i2osp_injective {len n₁ n₂ : ℕ} {bs : List Byte}
    (h₁ : i2osp len n₁ = some bs) (h₂ : i2osp len n₂ = some bs) : n₁ = n₂ := by
  rw [← os2ip_i2osp h₁, os2ip_i2osp h₂]

/-- Prefix-freeness of fixed-width `i2osp` encodings: matching prefixes of the same declared width
determine both the encoded natural number and the trailing suffix. -/
theorem i2osp_append_inj {len n₁ n₂ : ℕ} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : i2osp len n₁ = some b₁) (h₂ : i2osp len n₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : n₁ = n₂ ∧ r₁ = r₂ := by
  obtain ⟨hb, hr⟩ := List.append_inj heq ((i2osp_length h₁).trans (i2osp_length h₂).symm)
  subst hb
  exact ⟨i2osp_injective h₁ h₂, hr⟩

/-- `os2ip` is injective on equal-length byte lists. -/
theorem os2ip_injective_of_length_eq {xs ys : List Byte}
    (hlen : xs.length = ys.length) (h : os2ip xs = os2ip ys) : xs = ys :=
  Option.some.inj (by rw [← i2osp_os2ip xs, ← i2osp_os2ip ys, hlen, h])

/-- Big-endian bit serialization of any byte list is the `8 * bs.length`-bit binary word of
`os2ip bs`. -/
private theorem bytesToBitsBE_eq_binaryWord_os2ip (bs : List Byte) :
    bytesToBitsBE bs = binaryWord (8 * bs.length) (os2ip bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlt_bs : os2ip bs < 2 ^ (8 * bs.length) := by
      simpa only [Nat.pow_mul] using os2ip_lt_pow bs
    have hlt_cons : os2ip (b :: bs) < 2 ^ (8 * (b :: bs).length) := by
      simpa only [Nat.pow_mul] using os2ip_lt_pow (b :: bs)
    simp only [bytesToBitsBE, byteBitsBE, ih]
    refine binaryValue_injective_of_length_eq ?_ ?_
    · rw [List.length_append, length_binaryWord b.isLt, length_binaryWord hlt_bs,
        length_binaryWord hlt_cons]
      simp only [List.length_cons]
      omega
    · rw [binaryValue_append, binaryValue_binaryWord, binaryValue_binaryWord,
        binaryValue_binaryWord, length_binaryWord hlt_bs, os2ip_cons, Nat.pow_mul]

/-- Decoding `natToFixedBytesBE len n` with `os2ip` recovers `n % 256 ^ len`. -/
@[simp, scoped grind =] theorem os2ip_natToFixedBytesBE (len n : ℕ) :
    os2ip (natToFixedBytesBE len n).toList = n % 256 ^ len := by
  have h := congrArg binaryValue
    ((bytesToBitsBE_eq_binaryWord_os2ip (natToFixedBytesBE len n).toList).symm.trans
      (bytesToBitsBE_natToFixedBytesBE len n))
  rw [FixedBytes.length_toList, binaryValue_binaryWord, binaryValue_binaryWord, Nat.pow_mul] at h
  exact h

/-- On the non-truncating range `n < 256 ^ len`, `i2osp len n` agrees exactly with
`(natToFixedBytesBE len n).toList`. -/
theorem i2osp_eq_natToFixedBytesBE {len n : ℕ} (h : n < 256 ^ len) :
    i2osp len n = some (natToFixedBytesBE len n).toList := by
  have hlen : (natToFixedBytesBE len n).toList.length = len := FixedBytes.length_toList _
  have hos : os2ip (natToFixedBytesBE len n).toList = n := by
    rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt h]
  simpa only [hlen, hos] using i2osp_os2ip (natToFixedBytesBE len n).toList

/-- Big-endian bit serialization of `natToFixedBytesBE byteLen x` equals `z` iff `z` has length
`8 * byteLen` and `Cslib.BitString.binaryValue z = x` (for `x < 256 ^ byteLen`). -/
theorem bytesToBitsBE_natToFixedBytesBE_eq_iff {byteLen x : ℕ} (hx : x < 256 ^ byteLen)
    (z : List Bool) :
    bytesToBitsBE (natToFixedBytesBE byteLen x).toList = z ↔
      z.length = 8 * byteLen ∧ binaryValue z = x := by
  have hx2 : x < 2 ^ (8 * byteLen) := by simpa only [Nat.pow_mul] using hx
  have hval0 : binaryValue (binaryWord (8 * byteLen) x) = x := by rw [binaryValue_binaryWord]
  rw [bytesToBitsBE_natToFixedBytesBE, Nat.mod_eq_of_lt hx2]
  constructor
  · rintro rfl
    exact ⟨length_binaryWord hx2, hval0⟩
  · rintro ⟨hlen, hval⟩
    exact binaryValue_injective_of_length_eq ((length_binaryWord hx2).trans hlen.symm)
      (hval0.trans hval.symm)

/-! ### Concrete boundary evaluations -/

private example : i2osp 0 0 = some [] := rfl
private example : i2osp 0 1 = none := rfl
private example : i2osp 1 0 = some [0x00] := rfl
private example : i2osp 1 255 = some [0xff] := rfl
private example : i2osp 1 256 = none := rfl
private example : i2osp 2 0 = some [0x00, 0x00] := rfl
private example : i2osp 2 255 = some [0x00, 0xff] := rfl
private example : i2osp 2 256 = some [0x01, 0x00] := rfl
private example : i2osp 2 65535 = some [0xff, 0xff] := rfl
private example : i2osp 2 65536 = none := rfl

private example :
    os2ip [] = 0 ∧
    os2ip [0x00, 0x00] = 0 ∧
    os2ip [0x00, 0xff] = 255 ∧
    os2ip [0x01, 0x00] = 256 ∧
    os2ip [0xff, 0xff] = 65535 := by
  decide

end Cslib.Crypto
