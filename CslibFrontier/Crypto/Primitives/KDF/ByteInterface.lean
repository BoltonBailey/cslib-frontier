/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# Byte-Level Extract-and-Expand KDF Interface

This lightweight module factors the shared byte-level `Extract` / `Expand` KDF contract and its
domain-bound length consequences out of `HPKE`, `EDHOC`, and concrete byte KDF implementations
without pulling `HKDF`'s concrete SHA-2/HMAC/PPT dependency cone into abstract protocol
specifications.

* `Cslib.Crypto.KDF.ByteKDF` packages a byte-level Extract-and-Expand KDF with fixed extract output
  length `digestLen` (`Nh` in RFC 9180 / `HashLen` in RFC 5869) and a KDF-specific maximum expand
  output length `maxExpandLen`. By default `maxExpandLen := 255 * digestLen`, matching the RFC 5869
  Section 2.3 and RFC 9180 Section 5.3 bound for HKDF suites; future non-HKDF KDFs (RFC 9180
  Section 5.3) may supply their own `maxExpandLen`.
* `Cslib.Crypto.KDF.expand_isSome_iff_of_length` and
  `Cslib.Crypto.KDF.length_of_expand_eq_some_of_length` derive success characterization (`isSome ↔
  L ≤ maxLen`) and exact output length (`= some out → out.length = L`) once from any
  `(expand prk info L).map List.length = if L ≤ maxLen then some L else none` specification,
  shared by `ByteKDF` and length-guarded byte-expansion implementations.

## Main definitions

* `Cslib.Crypto.KDF.ByteKDF`: shared byte-level Extract-and-Expand KDF interface parameterized by
  `digestLen` and KDF-specific `maxExpandLen`.

## Main results

* `Cslib.Crypto.KDF.expand_isSome_iff_of_length`: generic `isSome` domain characterization for
  length-guarded byte expansion functions.
* `Cslib.Crypto.KDF.length_of_expand_eq_some_of_length`: exact output length for any successful
  length-guarded byte expansion.
* `Cslib.Crypto.KDF.ByteKDF.expand_isSome_iff`,
  `Cslib.Crypto.KDF.ByteKDF.length_of_expand_eq_some`: domain and exact-length interface theorems
  for `ByteKDF`.

## References

* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2--2.3.
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 4 and 5.3.
-/

@[expose] public section

namespace Cslib.Crypto.KDF

open Cslib.Crypto

/-- Any length-guarded byte `expand` satisfying
`(expand prk info L).map List.length = if L ≤ maxLen then some L else none` succeeds if and only
if `L ≤ maxLen`. -/
theorem expand_isSome_iff_of_length
    {expand : List Byte → List Byte → ℕ → Option (List Byte)} {maxLen : ℕ}
    (hlen : ∀ prk info L,
      (expand prk info L).map List.length = if L ≤ maxLen then some L else none)
    (prk info : List Byte) (L : ℕ) :
    (expand prk info L).isSome ↔ L ≤ maxLen := by
  have h := congrArg Option.isSome (hlen prk info L)
  simp only [Option.isSome_map] at h
  rw [h]
  split_ifs <;> simp_all

/-- Any successful output of a length-guarded byte `expand` satisfying
`(expand prk info L).map List.length = if L ≤ maxLen then some L else none` has exact length
`L`. -/
theorem length_of_expand_eq_some_of_length
    {expand : List Byte → List Byte → ℕ → Option (List Byte)} {maxLen : ℕ}
    (hlen : ∀ prk info L,
      (expand prk info L).map List.length = if L ≤ maxLen then some L else none)
    {prk info out : List Byte} {L : ℕ} (h : expand prk info L = some out) :
    out.length = L := by
  have hm := congrArg (Option.map List.length) h
  rw [hlen] at hm
  split_ifs at hm
  · exact Option.some.inj hm.symm
  · cases hm

/-- Byte-level Extract-and-Expand KDF interface with fixed extract digest length `digestLen`
(`Nh` in RFC 9180 / `HashLen` in RFC 5869) and KDF-specific maximum expand output length
`maxExpandLen` (defaulting to the RFC 5869 §2.3 / RFC 9180 §5.3 HKDF limit `255 * digestLen`;
non-HKDF KDFs specify their own bound per RFC 9180 §5.3). -/
structure ByteKDF where
  /-- Fixed output length (in bytes) of `extract` (`Nh` in RFC 9180 / `HashLen` in RFC 5869). -/
  digestLen : ℕ
  /-- Maximum admissible output byte length `L` accepted by `expand` (defaults to `255 * digestLen`
  for RFC 5869 §2.3 HKDF suites; non-HKDF KDFs supply their own bound per RFC 9180 §5.3). -/
  maxExpandLen : ℕ := 255 * digestLen
  /-- `Extract(salt, ikm)` producing a `digestLen`-byte pseudorandom key. -/
  extract : List Byte → List Byte → List Byte
  /-- `Expand(prk, info, L)` returning `some` of `L` bytes when `L ≤ maxExpandLen` and `none`
  when `L > maxExpandLen`. -/
  expand : List Byte → List Byte → ℕ → Option (List Byte)
  /-- Every output of `extract` has exact length `digestLen`. -/
  extract_length : ∀ salt ikm, (extract salt ikm).length = digestLen
  /-- `expand` returns `some` of length `L` when `L ≤ maxExpandLen` and `none` otherwise. -/
  expand_length : ∀ prk info L,
    (expand prk info L).map List.length = if L ≤ maxExpandLen then some L else none

attribute [simp, scoped grind =] ByteKDF.extract_length ByteKDF.expand_length

/-- `kdf.expand` succeeds if and only if `L ≤ kdf.maxExpandLen`. -/
@[simp] theorem ByteKDF.expand_isSome_iff (kdf : ByteKDF) (prk info : List Byte) (L : ℕ) :
    (kdf.expand prk info L).isSome ↔ L ≤ kdf.maxExpandLen :=
  expand_isSome_iff_of_length kdf.expand_length prk info L

/-- Any successful output of `kdf.expand` has exact length `L`. -/
theorem ByteKDF.length_of_expand_eq_some {kdf : ByteKDF} {prk info out : List Byte} {L : ℕ}
    (h : kdf.expand prk info L = some out) : out.length = L :=
  length_of_expand_eq_some_of_length kdf.expand_length h

/-- Concrete non-HKDF `ByteKDF` witness with custom `maxExpandLen = 64` exercising `extract_length`
and `expand_length` (both in-bound acceptance and out-of-bound rejection). -/
private example :
    let customKDF : ByteKDF :=
      { digestLen := 4
        maxExpandLen := 64
        extract := fun _ _ => List.replicate 4 0x00
        expand := fun _ _ L => if L ≤ 64 then some (List.replicate L 0x00) else none
        extract_length := fun _ _ => List.length_replicate
        expand_length := fun _ _ L => by split_ifs <;> simp }
    (customKDF.extract [] []).length = 4 ∧
      (customKDF.expand [] [] 64).map List.length = some 64 ∧
      (customKDF.expand [] [] 65).map List.length = none := by
  intro customKDF
  grind

end Cslib.Crypto.KDF
