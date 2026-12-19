/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian

/-!
# Poly1305 one-time authenticator (RFC 8439)

This module formalizes the Poly1305 one-time message authentication code from [RFC8439],
Section 2.5, over `Cslib.Crypto.Byte` and `Cslib.Crypto.FixedBytes`.

A 32-byte one-time key is split into the 16-byte evaluation point `r` (clamped by `clampR` so
that `r < 2 ^ 124`) and the 16-byte additive pad `s`. The message is partitioned into consecutive
blocks of at most 16 bytes; each block is decoded little-endian with a high `0x01` byte appended,
accumulated as a polynomial modulo `2 ^ 130 - 5`, added to `s` modulo `2 ^ 128`, and serialized as
16 little-endian bytes via `Cslib.Crypto.natToFixedBytesLE`.

As a deliberate model boundary, this module is a total executable byte-level specification of
[RFC8439], Section 2.5; it does not formalize constant-time verification, machine cost, or the
information-theoretic ε-almost-Δ-universal security bound for Poly1305.

## Main definitions

* `Cslib.Crypto.Poly1305.poly1305Prime`: the prime modulus `2 ^ 130 - 5`.
* `Cslib.Crypto.Poly1305.clampR`: RFC 8439 Section 2.5 clamping of the 16-byte `r` key half.
* `Cslib.Crypto.Poly1305.poly1305TagNat`: the Poly1305 tag integer in `[0, 2 ^ 128)`.
* `Cslib.Crypto.Poly1305.poly1305Mac`: the 16-byte Poly1305 authentication tag.
* `Cslib.Crypto.Poly1305.poly1305Verify`: Boolean tag verification predicate.

## Main results

* `Cslib.Crypto.Poly1305.clampR_idempotent`: clamping `r` is idempotent.
* `Cslib.Crypto.Poly1305.fixedBytesToNatLE_clampR_lt`: every clamped `r` decodes strictly below
  `2 ^ 124`.
* `Cslib.Crypto.Poly1305.poly1305Mac_nil`: the Poly1305 tag of the empty message is the key pad
  `keyS key`.
* `Cslib.Crypto.Poly1305.poly1305Verify_eq_true_iff`,
  `Cslib.Crypto.Poly1305.poly1305Verify_poly1305Mac`: verification is sound and complete with
  respect to `poly1305Mac`.
* `Cslib.Crypto.Poly1305.poly1305Loop_append_of_mod_eq_zero`: the polynomial accumulator splits
  across any 16-byte-aligned prefix.

## References

* [Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439, June 2018][RFC8439],
  Section 2.5.
-/

@[expose] public section

namespace Cslib.Crypto.Poly1305

open Cslib.Crypto

/-- The Poly1305 prime modulus `2 ^ 130 - 5` (RFC 8439 Section 2.5). -/
def poly1305Prime : ℕ := 2 ^ 130 - 5

/-- The first 16 bytes `r` of a 32-byte Poly1305 one-time key. -/
def keyR (key : FixedBytes 32) : FixedBytes 16 :=
  fun i => key ⟨i.val, by omega⟩

/-- The second 16 bytes `s` of a 32-byte Poly1305 one-time key. -/
def keyS (key : FixedBytes 32) : FixedBytes 16 :=
  fun i => key ⟨16 + i.val, by omega⟩

/-- Per-byte bitmask for RFC 8439 Section 2.5 Poly1305 `r` clamping. -/
def clampMask (idx : ℕ) : ℕ :=
  match idx with
  | 3 | 7 | 11 | 15 => 0x0f
  | 4 | 8 | 12 => 0xfc
  | _ => 0xff

/-- RFC 8439 Section 2.5 clamping of the 16-byte `r` portion of a Poly1305 key: clears the top
four bits of bytes 3, 7, 11, 15 and the bottom two bits of bytes 4, 8, 12. -/
def clampR (r : FixedBytes 16) : FixedBytes 16 := fun i =>
  ⟨(r i).val &&& clampMask i.val, Nat.lt_of_le_of_lt Nat.and_le_left (r i).isLt⟩

/-- Clamping `r` twice has the same effect as clamping once. -/
@[simp, scoped grind =] theorem clampR_idempotent (r : FixedBytes 16) :
    clampR (clampR r) = clampR r := by
  funext i
  exact Fin.ext (by simp [clampR, Nat.and_assoc])

/-- The high byte (index 15) of a clamped `r` is strictly below `16`. -/
theorem clampR_top_lt (r : FixedBytes 16) : (clampR r ⟨15, by decide⟩).val < 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

scoped grind_pattern clampR_top_lt => clampR r ⟨15, _⟩

/-- Every clamped 16-byte Poly1305 key half `r` decodes strictly below `2 ^ 124`. -/
theorem fixedBytesToNatLE_clampR_lt (r : FixedBytes 16) :
    fixedBytesToNatLE (clampR r) < 2 ^ 124 := by
  rw [← bytesToNatLE_toList]
  have hlen : (clampR r).toList.length = 16 := FixedBytes.length_toList _
  have hsplit : (clampR r).toList =
      (clampR r).toList.take 15 ++ [clampR r ⟨15, by decide⟩] := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    by_cases h15 : i < 15
    · simp [List.getElem_append_left, h15]
    · have hi15 : i = 15 := by omega
      subst hi15
      simp [FixedBytes.toList]
  have htake_len : ((clampR r).toList.take 15).length = 15 := by simp [hlen]
  have hlow : bytesToNatLE ((clampR r).toList.take 15) < 256 ^ 15 := by
    simpa [htake_len] using bytesToNatLE_lt_pow ((clampR r).toList.take 15)
  have htop : (clampR r ⟨15, by decide⟩).val < 16 := clampR_top_lt r
  rw [hsplit, bytesToNatLE_append, htake_len, bytesToNatLE_cons, bytesToNatLE_nil]
  have hpow : (256 : ℕ) ^ 15 * 16 = 2 ^ 124 := by decide
  have hmul : 256 ^ 15 * ((clampR r ⟨15, by decide⟩).val + 1) ≤ 256 ^ 15 * 16 :=
    Nat.mul_le_mul_left _ htop
  omega

scoped grind_pattern fixedBytesToNatLE_clampR_lt => fixedBytesToNatLE (clampR r)

/-- Structurally recursive Poly1305 block accumulation loop modulo `2 ^ 130 - 5`. -/
def poly1305Loop (r : ℕ) : ℕ → ℕ → List Byte → ℕ
  | 0, acc, _ => acc
  | _ + 1, acc, [] => acc
  | n + 1, acc, msg =>
    let chunk := msg.take 16
    let blockVal := bytesToNatLE chunk + 256 ^ chunk.length
    let acc' := ((acc + blockVal) * r) % poly1305Prime
    poly1305Loop r n acc' (msg.drop 16)

/-- Whenever the initial accumulator lies below `2 ^ 130 - 5`, the loop output also lies strictly
below `2 ^ 130 - 5`. -/
theorem poly1305Loop_lt_prime (r : ℕ) :
    ∀ (fuel acc : ℕ) (msg : List Byte), acc < poly1305Prime →
      poly1305Loop r fuel acc msg < poly1305Prime
  | 0, _, _, h => h
  | _ + 1, _, [], h => h
  | n + 1, acc, b :: bs, _ =>
    poly1305Loop_lt_prime r n _ ((b :: bs).drop 16) (Nat.mod_lt _ (by decide))

scoped grind_pattern poly1305Loop_lt_prime => poly1305Loop r fuel acc msg

/-- The integer Poly1305 tag in `[0, 2 ^ 128)` before little-endian byte serialization. -/
def poly1305TagNat (key : FixedBytes 32) (msg : List Byte) : ℕ :=
  let r := bytesToNatLE (clampR (keyR key)).toList
  let s := bytesToNatLE (keyS key).toList
  let acc := poly1305Loop r ((msg.length + 15) / 16) 0 msg
  (acc + s) % 2 ^ 128

/-- `poly1305TagNat` always lies strictly below `2 ^ 128`. -/
theorem poly1305TagNat_lt (key : FixedBytes 32) (msg : List Byte) :
    poly1305TagNat key msg < 2 ^ 128 :=
  Nat.mod_lt _ (by decide)

scoped grind_pattern poly1305TagNat_lt => poly1305TagNat key msg

/-- The canonical RFC 8439 Section 2.5 Poly1305 16-byte authentication tag. -/
def poly1305Mac (key : FixedBytes 32) (msg : List Byte) : FixedBytes 16 :=
  natToFixedBytesLE 16 (poly1305TagNat key msg)

/-- Decoding `poly1305Mac key msg` via `fixedBytesToNatLE` recovers `poly1305TagNat key msg`. -/
@[simp, scoped grind =] theorem fixedBytesToNatLE_poly1305Mac (key : FixedBytes 32)
    (msg : List Byte) : fixedBytesToNatLE (poly1305Mac key msg) = poly1305TagNat key msg :=
  fixedBytesToNatLE_natToFixedBytesLE (poly1305TagNat_lt key msg)

/-- The Poly1305 tag of the empty message is simply the second key half `keyS key`. -/
@[simp, scoped grind =] theorem poly1305Mac_nil (key : FixedBytes 32) :
    poly1305Mac key [] = keyS key := by
  unfold poly1305Mac poly1305TagNat
  have hlt : fixedBytesToNatLE (keyS key) < 2 ^ 128 := fixedBytesToNatLE_lt (keyS key)
  simp only [List.length_nil, Nat.zero_add, Nat.reduceDiv, poly1305Loop, bytesToNatLE_toList,
    Nat.mod_eq_of_lt hlt, natToFixedBytesLE_fixedBytesToNatLE]

/-- Canonical Boolean verification predicate for Poly1305 tags. -/
def poly1305Verify (key : FixedBytes 32) (msg : List Byte) (tag : FixedBytes 16) : Bool :=
  decide (poly1305TagNat key msg = bytesToNatLE tag.toList)

/-- `poly1305Verify` accepts a tag if and only if it equals `poly1305Mac key msg`. -/
@[simp, scoped grind =] theorem poly1305Verify_eq_true_iff (key : FixedBytes 32) (msg : List Byte)
    (tag : FixedBytes 16) :
    poly1305Verify key msg tag = true ↔ poly1305Mac key msg = tag := by
  unfold poly1305Verify
  rw [decide_eq_true_eq, bytesToNatLE_toList]
  constructor
  · intro h
    rw [poly1305Mac, h, natToFixedBytesLE_fixedBytesToNatLE]
  · intro h
    rw [← h, fixedBytesToNatLE_poly1305Mac]

/-- Every tag generated by `poly1305Mac` passes `poly1305Verify`. -/
@[simp, scoped grind =] theorem poly1305Verify_poly1305Mac (key : FixedBytes 32) (msg : List Byte) :
    poly1305Verify key msg (poly1305Mac key msg) = true :=
  (poly1305Verify_eq_true_iff key msg (poly1305Mac key msg)).2 rfl

/-- `poly1305Verify` rejects a tag if and only if it differs from `poly1305Mac key msg`. -/
theorem poly1305Verify_eq_false_iff (key : FixedBytes 32) (msg : List Byte)
    (tag : FixedBytes 16) :
    poly1305Verify key msg tag = false ↔ poly1305Mac key msg ≠ tag := by
  rw [Bool.eq_false_iff, ne_eq, poly1305Verify_eq_true_iff]

private theorem poly1305Loop_append_block (r : ℕ) :
    ∀ (k acc : ℕ) (xs ys : List Byte), xs.length = 16 * k →
      poly1305Loop r (k + (ys.length + 15) / 16) acc (xs ++ ys) =
        poly1305Loop r ((ys.length + 15) / 16) (poly1305Loop r k acc xs) ys
  | 0, acc, xs, ys, hxs => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [poly1305Loop]
  | k + 1, acc, xs, ys, hxs => by
    have hxs_ne : xs ≠ [] := by
      intro hnil
      simp [hnil] at hxs
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hxs_ne
    have htake : ((b :: bs) ++ ys).take 16 = (b :: bs).take 16 :=
      List.take_append_of_le_length (by omega)
    have hdrop : ((b :: bs) ++ ys).drop 16 = (b :: bs).drop 16 ++ ys :=
      List.drop_append_of_le_length (by omega)
    have hdrop_len : ((b :: bs).drop 16).length = 16 * k := by
      simp only [List.length_drop, hxs]
      omega
    have hadd : k + 1 + (ys.length + 15) / 16 = (k + (ys.length + 15) / 16) + 1 := by omega
    rw [hadd]
    have hstepL : poly1305Loop r ((k + (ys.length + 15) / 16) + 1) acc ((b :: bs) ++ ys) =
        poly1305Loop r (k + (ys.length + 15) / 16)
          (((acc + (bytesToNatLE (((b :: bs) ++ ys).take 16) +
            256 ^ (((b :: bs) ++ ys).take 16).length)) * r) % poly1305Prime)
          (((b :: bs) ++ ys).drop 16) := rfl
    have hstepR : poly1305Loop r (k + 1) acc (b :: bs) =
        poly1305Loop r k
          (((acc + (bytesToNatLE ((b :: bs).take 16) +
            256 ^ ((b :: bs).take 16).length)) * r) % poly1305Prime)
          ((b :: bs).drop 16) := rfl
    rw [hstepL, hstepR, htake, hdrop]
    exact poly1305Loop_append_block r k _ ((b :: bs).drop 16) ys hdrop_len

/-- **Incremental block-aligned accumulation**: when `prefixBytes` has length divisible by 16,
accumulating `prefixBytes ++ suffixBytes` equals accumulating `prefixBytes` and continuing on
`suffixBytes`. -/
@[scoped grind =] theorem poly1305Loop_append_of_mod_eq_zero (r acc : ℕ)
    {prefixBytes suffixBytes : List Byte} (hmod : prefixBytes.length % 16 = 0) :
    poly1305Loop r (((prefixBytes ++ suffixBytes).length + 15) / 16) acc
        (prefixBytes ++ suffixBytes) =
      poly1305Loop r ((suffixBytes.length + 15) / 16)
        (poly1305Loop r ((prefixBytes.length + 15) / 16) acc prefixBytes) suffixBytes := by
  set k := prefixBytes.length / 16
  have hlen : prefixBytes.length = 16 * k := by omega
  have hfuel_p : (prefixBytes.length + 15) / 16 = k := by omega
  have hfuel_all : ((prefixBytes ++ suffixBytes).length + 15) / 16 =
      k + (suffixBytes.length + 15) / 16 := by
    simp only [List.length_append]
    omega
  rw [hfuel_all, hfuel_p]
  exact poly1305Loop_append_block r k acc prefixBytes suffixBytes hlen

end Cslib.Crypto.Poly1305
