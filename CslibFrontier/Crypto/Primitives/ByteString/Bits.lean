/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
import CslibFrontier.Foundations.Data.List.Append

/-!
# Strict Big-Endian Bit-to-Byte Decoding and ISO/IEC 7816-4 (`10*`) Padding

This lightweight module extends `CslibFrontier.Crypto.Primitives.ByteString` with two canonical
bit-to-byte conversions over `List Bool` and `List Cslib.Crypto.Byte`:

1. **Strict exact-byte decoder (`bitsToBytesBE?`):** splits a bit string into 8-bit big-endian
   bytes and rejects (`none`) any bit string whose length is not divisible by 8, ruling out
   trailing-bit malleability when lifting byte-level primitives to word-level security games.
2. **Injective ISO/IEC 7816-4 (`10*`) encoder (`bitsToBytesISO`):** appends a `true` sentinel bit
   followed by `0..7` `false` bits to reach an exact 8-bit boundary and packs each 8-bit chunk via
   `Cslib.Crypto.bitsToFixedBytesBE`, giving an injective encoding from arbitrary bit strings
   (such as context/info words) into byte strings.

## Main definitions

* `Cslib.Crypto.bitsToBytesBE?`: strict big-endian 8-bit chunk decoder returning `none` on
  non-byte-aligned bit strings.
* `Cslib.Crypto.bitsToBytesISO`: injective ISO/IEC 7816-4 (`10*`) bit-to-byte encoder.

## Main results

* `Cslib.Crypto.bitsToBytesBE?_bytesToBitsBE`: `bitsToBytesBE?` left-inverts `bytesToBitsBE`.
* `Cslib.Crypto.bytesToBitsBE_of_bitsToBytesBE?_eq_some`: every accepted input round-trips
  exactly back to itself.
* `Cslib.Crypto.bitsToBytesBE?_eq_none_of_not_dvd`: non-byte-aligned bit strings are rejected.
* `Cslib.Crypto.bitsToBytesISO_injective`: `bitsToBytesISO` is injective on all `List Bool`.
-/

public section

namespace Cslib.Crypto

open Cslib.BitString

/-- Strict big-endian bit-to-byte decoder: splits a bit string into 8-bit big-endian bytes and
returns `none` whenever its length is not a multiple of 8 (preventing trailing-bit malleability). -/
@[expose] def bitsToBytesBE? : List Bool → Option (List Byte)
  | [] => some []
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: b₆ :: b₇ :: rest =>
      (bitsToBytesBE? rest).map (byteOfBitsBE [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] :: ·)
  | _ => none

/-- `bitsToBytesBE?` left-inverts `Cslib.Crypto.bytesToBitsBE`. -/
@[simp, scoped grind =] theorem bitsToBytesBE?_bytesToBitsBE (bs : List Byte) :
    bitsToBytesBE? (bytesToBitsBE bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hlen : (byteBitsBE b).length = 8 := length_binaryWord b.isLt
    have ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, hbits⟩ :
        ∃ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇, byteBitsBE b = [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] := by
      rcases h : byteBitsBE b with
        _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, _ | ⟨b₅, _ | ⟨b₆, _ | ⟨b₇, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [h] at hlen ⊢
    have hbyte : byteOfBitsBE [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] = b := by
      rw [← hbits, byteOfBitsBE_byteBitsBE]
    simp only [bytesToBitsBE, hbits, List.cons_append, List.nil_append, bitsToBytesBE?, ih,
      Option.map_some, hbyte]

/-- Every accepted input to `bitsToBytesBE?` round-trips back to the exact original bit string,
ruling out any trailing-bit aliasing. -/
theorem bytesToBitsBE_of_bitsToBytesBE?_eq_some :
    ∀ {bits : List Bool} {bs : List Byte}, bitsToBytesBE? bits = some bs →
      bytesToBitsBE bs = bits
  | [], _, h => by
    simp only [bitsToBytesBE?, Option.some.injEq] at h
    subst h; rfl
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: b₆ :: b₇ :: rest, _, h => by
    simp only [bitsToBytesBE?, Option.map_eq_some_iff] at h
    obtain ⟨tl, htl, rfl⟩ := h
    have ih := bytesToBitsBE_of_bitsToBytesBE?_eq_some htl
    simp only [bytesToBitsBE, byteBitsBE_byteOfBitsBE [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] rfl, ih,
      List.cons_append, List.nil_append]
  | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h
  | [_, _, _, _, _], _, h | [_, _, _, _, _, _], _, h | [_, _, _, _, _, _, _], _, h => by
    simp [bitsToBytesBE?] at h

/-- `bitsToBytesBE?` rejects every bit string whose length is not divisible by 8. -/
theorem bitsToBytesBE?_eq_none_of_not_dvd {bits : List Bool} (h : bits.length % 8 ≠ 0) :
    bitsToBytesBE? bits = none := by
  cases hdec : bitsToBytesBE? bits with
  | none => rfl
  | some bs =>
    exfalso
    have hbits := bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec
    have hlen : bits.length = 8 * bs.length := by rw [← hbits, length_bytesToBitsBE]
    omega

/-- Injective ISO/IEC 7816-4 (`10*`) encoding of an arbitrary bit string into a byte list: appends
a single `true` sentinel bit followed by `0..7` `false` bits to reach an exact 8-bit boundary, then
packs each 8-bit chunk via `Cslib.Crypto.bitsToFixedBytesBE`. -/
@[expose] def bitsToBytesISO (bits : List Bool) : List Byte :=
  let padded := bits ++ [true] ++ List.replicate (7 - bits.length % 8) false
  (bitsToFixedBytesBE (padded.length / 8) padded).toList

/-- `bitsToBytesISO` is injective across all bit strings, preventing trailing-bit collisions on
arbitrary bit-string contexts. -/
theorem bitsToBytesISO_injective : Function.Injective bitsToBytesISO := by
  intro u v h
  have hpadLen (w : List Bool) :
      (w ++ [true] ++ List.replicate (7 - w.length % 8) false).length =
        8 * ((w ++ [true] ++ List.replicate (7 - w.length % 8) false).length / 8) := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega
  have hu := bytesToBitsBE_bitsToFixedBytesBE _ _ (hpadLen u)
  have hv := bytesToBitsBE_bitsToFixedBytesBE _ _ (hpadLen v)
  have hbits : u ++ [true] ++ List.replicate (7 - u.length % 8) false =
      v ++ [true] ++ List.replicate (7 - v.length % 8) false := by
    rw [← hu, ← hv]
    exact congrArg bytesToBitsBE h
  have hrev := congrArg List.reverse hbits
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.nil_append, List.append_assoc, List.cons_append] at hrev
  have ⟨_, hrevEq⟩ := List.replicate_not_append_cons_inj (a := true) hrev
  exact List.reverse_injective hrevEq

end Cslib.Crypto
