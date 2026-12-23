/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian

/-!
# Deterministic CBOR Encoding Subset for IoT Protocol Framing

This module implements the deterministic (canonical) CBOR encoding subset (IETF RFC 8949,
Sections 3 and 4.2.1) needed by RFC 9528 EDHOC (`EDHOC_KDF` CBOR sequences and transcript framing)
and RFC 8613 / RFC 10021 Group OSCORE (`info` CBOR arrays) over `List Cslib.Crypto.Byte`, reusing
`Cslib.Crypto.i2osp` ([RFC8017], Section 4.1):

* `cborHead`: canonical major-type + argument header for unsigned arguments `< 256 ^ 4` (inline
  `< 24`, 1-byte `24`, 2-byte `25`, and 4-byte `26`), with exact prefix-free injectivity
  (`cborHead_append_inj`).
* `cborUInt`, `cborBstr`, `cborTstrBytes`, `cborNull`, `cborOptBstr`, and `cborArray`:
  deterministic CBOR encoders for unsigned integers (major type 0), byte strings (major type 2),
  UTF-8/ASCII text strings (major type 3), CBOR `null` (`0xf6`), nullable byte strings, and
  definite-length arrays (major type 4), together with prefix-free injectivity theorems.

All byte-level encoders are `@[expose]` so official RFC 8613 / RFC 9528 / RFC 10021 wire vectors
reduce directly in the Lean kernel (`decide +kernel`).

## Main definitions

* `Cslib.Crypto.Protocols.IoT.cborHead`: deterministic CBOR head encoder for major type `Fin 8`
  and argument `n < 256 ^ 4`.
* `Cslib.Crypto.Protocols.IoT.cborUInt`, `Cslib.Crypto.Protocols.IoT.cborBstr`,
  `Cslib.Crypto.Protocols.IoT.cborTstrBytes`,
  `Cslib.Crypto.Protocols.IoT.cborNull`, `Cslib.Crypto.Protocols.IoT.cborOptBstr`,
  `Cslib.Crypto.Protocols.IoT.cborArray`: canonical CBOR item encoders.
* `Cslib.Crypto.Protocols.IoT.cborBstrBytes`: total `.getD []` wrapper for byte-string pipelines.

## Main results

* `Cslib.Crypto.Protocols.IoT.cborHead_isSome_iff`: `cborHead major n` succeeds iff `n < 256 ^ 4`.
* `Cslib.Crypto.Protocols.IoT.cborHead_append_inj`: prefix-free injectivity of `cborHead` across
  both major types and argument values.
* `Cslib.Crypto.Protocols.IoT.cborUInt_append_inj`,
  `Cslib.Crypto.Protocols.IoT.cborBstr_append_inj`,
  `Cslib.Crypto.Protocols.IoT.cborTstrBytes_append_inj`,
  `Cslib.Crypto.Protocols.IoT.cborOptBstr_append_inj`: prefix-free injectivity of canonical CBOR
  unsigned integers, byte strings, text-string octets, and nullable byte strings.

## References

* C. Bormann and P. Hoffman, *Concise Binary Object Representation (CBOR)*, IETF RFC 8949
  (STD 94), December 2020, Section 3 (Sections 3.1 Major Types and 3.3 Table 4 simple value 22,
  `null = 0xf6`) and Section 4.2.1 (Core Deterministic Encoding Requirements).
* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Section 4.1 (`I2OSP`).
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib.Crypto

/-- Canonical deterministic CBOR initial byte + argument encoding (IETF RFC 8949, Sections 3 and
4.2.1) for major type `major : Fin 8` and unsigned argument `n < 256 ^ 4`:
* `n < 24` → `[major * 32 + n]`
* `24 ≤ n < 256` → `(major * 32 + 24) :: I2OSP(n, 1)`
* `256 ≤ n < 65536` → `(major * 32 + 25) :: I2OSP(n, 2)`
* `65536 ≤ n < 256 ^ 4` → `(major * 32 + 26) :: I2OSP(n, 4)`
* `256 ^ 4 ≤ n` → `none`. -/
@[expose] def cborHead (major : Fin 8) (n : ℕ) : Option (List Byte) :=
  if h24 : n < 24 then
    some [⟨major.val * 32 + n, by omega⟩]
  else if n < 256 then
    (i2osp 1 n).map (⟨major.val * 32 + 24, by omega⟩ :: ·)
  else if n < 65536 then
    (i2osp 2 n).map (⟨major.val * 32 + 25, by omega⟩ :: ·)
  else if n < 256 ^ 4 then
    (i2osp 4 n).map (⟨major.val * 32 + 26, by omega⟩ :: ·)
  else
    none

/-- CBOR `null` simple value (`0xf6`, major type 7, additional information 22). -/
@[expose] def cborNull : List Byte := [0xf6]

/-- Deterministic CBOR unsigned integer (major type 0) for `n < 256 ^ 4`. -/
@[expose] def cborUInt (n : ℕ) : Option (List Byte) :=
  cborHead 0 n

/-- Deterministic CBOR byte string (major type 2) for `bs.length < 256 ^ 4`. -/
@[expose] def cborBstr (bs : List Byte) : Option (List Byte) :=
  (cborHead 2 bs.length).map (· ++ bs)

/-- Deterministic CBOR text string (major type 3) from already-encoded UTF-8/ASCII octets. -/
@[expose] def cborTstrBytes (bs : List Byte) : Option (List Byte) :=
  (cborHead 3 bs.length).map (· ++ bs)

/-- Deterministic CBOR nullable byte string: `none` encodes to `null` (`0xf6`), `some bs` encodes
to `cborBstr bs`. -/
@[expose] def cborOptBstr : Option (List Byte) → Option (List Byte)
  | none => some cborNull
  | some bs => cborBstr bs

/-- Deterministic CBOR definite-length array (major type 4) wrapping already-encoded items. -/
@[expose] def cborArray (items : List (List Byte)) : Option (List Byte) :=
  (cborHead 4 items.length).map (· ++ items.flatten)

/-- Total wrapper around `cborBstr`, returning `[]` only for `bs.length ≥ 256 ^ 4`. -/
@[expose] def cborBstrBytes (bs : List Byte) : List Byte :=
  (cborBstr bs).getD []

/-- `cborNull` has exact byte length `1`. -/
@[simp, scoped grind =] theorem length_cborNull : cborNull.length = 1 := rfl

/-- `cborOptBstr none` returns `some cborNull`. -/
@[simp, scoped grind =] theorem cborOptBstr_none : cborOptBstr none = some cborNull := rfl

/-- `cborOptBstr (some bs)` delegates to `cborBstr bs`. -/
@[simp, scoped grind =] theorem cborOptBstr_some (bs : List Byte) :
    cborOptBstr (some bs) = cborBstr bs := rfl

/-- `cborHead major n` succeeds if and only if `n < 256 ^ 4`. -/
@[simp, scoped grind =] theorem cborHead_isSome_iff {major : Fin 8} {n : ℕ} :
    (cborHead major n).isSome ↔ n < 256 ^ 4 := by
  unfold cborHead
  split_ifs with h1 h2 h3 h4
  · simp only [Option.isSome_some, true_iff]
    omega
  · rw [Option.isSome_map, i2osp_isSome_iff]
    simp only [Nat.pow_one]
    omega
  · rw [Option.isSome_map, i2osp_isSome_iff]
    omega
  · rw [Option.isSome_map, i2osp_isSome_iff]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact h4

/-- `cborUInt n` succeeds if and only if `n < 256 ^ 4`. -/
@[simp, scoped grind =] theorem cborUInt_isSome_iff {n : ℕ} :
    (cborUInt n).isSome ↔ n < 256 ^ 4 :=
  cborHead_isSome_iff

/-- `cborBstr bs` succeeds if and only if `bs.length < 256 ^ 4`. -/
@[simp, scoped grind =] theorem cborBstr_isSome_iff {bs : List Byte} :
    (cborBstr bs).isSome ↔ bs.length < 256 ^ 4 := by
  simp only [cborBstr, Option.isSome_map, cborHead_isSome_iff]

/-- `cborTstrBytes bs` succeeds if and only if `bs.length < 256 ^ 4`. -/
@[simp, scoped grind =] theorem cborTstrBytes_isSome_iff {bs : List Byte} :
    (cborTstrBytes bs).isSome ↔ bs.length < 256 ^ 4 := by
  simp only [cborTstrBytes, Option.isSome_map, cborHead_isSome_iff]

/-- `cborArray items` succeeds if and only if `items.length < 256 ^ 4`. -/
@[simp, scoped grind =] theorem cborArray_isSome_iff {items : List (List Byte)} :
    (cborArray items).isSome ↔ items.length < 256 ^ 4 := by
  simp only [cborArray, Option.isSome_map, cborHead_isSome_iff]

private theorem cborHead_cases {major : Fin 8} {n : ℕ} {bs : List Byte}
    (h : cborHead major n = some bs) :
    (∃ h1 : n < 24, bs = [⟨major.val * 32 + n, by omega⟩]) ∨
    (∃ tail, 24 ≤ n ∧ n < 256 ∧ i2osp 1 n = some tail ∧
      bs = ⟨major.val * 32 + 24, by omega⟩ :: tail) ∨
    (∃ tail, 256 ≤ n ∧ n < 65536 ∧ i2osp 2 n = some tail ∧
      bs = ⟨major.val * 32 + 25, by omega⟩ :: tail) ∨
    (∃ tail, 65536 ≤ n ∧ n < 256 ^ 4 ∧ i2osp 4 n = some tail ∧
      bs = ⟨major.val * 32 + 26, by omega⟩ :: tail) := by
  unfold cborHead at h
  split_ifs at h with h1 h2 h3 h4
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inl ⟨tail, by omega, h2, htail, rfl⟩)
  · obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inr (Or.inl ⟨tail, by omega, h3, htail, rfl⟩))
  · obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inr (Or.inr ⟨tail, by omega, h4, htail, rfl⟩))

private theorem cborLead_inj {m₁ m₂ : Fin 8} {a₁ a₂ : ℕ} (ha₁ : a₁ < 32) (ha₂ : a₂ < 32)
    (h : (⟨m₁.val * 32 + a₁, by omega⟩ : Byte) = ⟨m₂.val * 32 + a₂, by omega⟩) :
    m₁ = m₂ ∧ a₁ = a₂ := by
  have hval : m₁.val * 32 + a₁ = m₂.val * 32 + a₂ := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), by omega⟩

/-- Prefix-free injectivity of `cborHead`: matching encoded prefixes recover the major type,
argument value, and trailing suffix. -/
theorem cborHead_append_inj {m₁ m₂ : Fin 8} {n₁ n₂ : ℕ} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : cborHead m₁ n₁ = some b₁) (h₂ : cborHead m₂ n₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : m₁ = m₂ ∧ n₁ = n₂ ∧ r₁ = r₂ := by
  rcases cborHead_cases h₁ with ⟨hn₁, rfl⟩ | ⟨t₁, _, _, ht₁, rfl⟩ |
    ⟨t₁, _, _, ht₁, rfl⟩ | ⟨t₁, _, _, ht₁, rfl⟩ <;>
  rcases cborHead_cases h₂ with ⟨hn₂, rfl⟩ | ⟨t₂, _, _, ht₂, rfl⟩ |
    ⟨t₂, _, _, ht₂, rfl⟩ | ⟨t₂, _, _, ht₂, rfl⟩
  all_goals
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    obtain ⟨hm, hai⟩ := cborLead_inj (by omega) (by omega) heq.1
  · exact ⟨hm, hai, heq.2⟩
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨hn, hr⟩ := i2osp_append_inj ht₁ ht₂ heq.2
    exact ⟨hm, hn, hr⟩
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨hn, hr⟩ := i2osp_append_inj ht₁ ht₂ heq.2
    exact ⟨hm, hn, hr⟩
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨hn, hr⟩ := i2osp_append_inj ht₁ ht₂ heq.2
    exact ⟨hm, hn, hr⟩

/-- Prefix-free injectivity of `cborUInt`. -/
theorem cborUInt_append_inj {n₁ n₂ : ℕ} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : cborUInt n₁ = some b₁) (h₂ : cborUInt n₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : n₁ = n₂ ∧ r₁ = r₂ := by
  obtain ⟨_, hn, hr⟩ := cborHead_append_inj h₁ h₂ heq
  exact ⟨hn, hr⟩

private theorem cborBytesMajor_append_inj {major : Fin 8} {x₁ x₂ b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : (cborHead major x₁.length).map (· ++ x₁) = some b₁)
    (h₂ : (cborHead major x₂.length).map (· ++ x₂) = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : x₁ = x₂ ∧ r₁ = r₂ := by
  obtain ⟨hd₁, hhd₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨hd₂, hhd₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨_, hlen, hrest⟩ := cborHead_append_inj hhd₁ hhd₂ heq
  exact List.append_inj hrest hlen

/-- Prefix-free injectivity of `cborBstr`. -/
theorem cborBstr_append_inj {x₁ x₂ b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : cborBstr x₁ = some b₁) (h₂ : cborBstr x₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : x₁ = x₂ ∧ r₁ = r₂ :=
  cborBytesMajor_append_inj h₁ h₂ heq

/-- Prefix-free injectivity of `cborTstrBytes`. -/
theorem cborTstrBytes_append_inj {x₁ x₂ b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : cborTstrBytes x₁ = some b₁) (h₂ : cborTstrBytes x₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : x₁ = x₂ ∧ r₁ = r₂ :=
  cborBytesMajor_append_inj h₁ h₂ heq

/-- Prefix-free injectivity of `cborOptBstr` (`null` vs major-type-2 byte string). -/
theorem cborOptBstr_append_inj {o₁ o₂ : Option (List Byte)} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : cborOptBstr o₁ = some b₁) (h₂ : cborOptBstr o₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      simp only [cborOptBstr_none, Option.some.injEq] at h₁ h₂
      subst h₁
      subst h₂
      simp only [cborNull, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | some x₂ =>
      simp only [cborOptBstr_none, Option.some.injEq] at h₁
      subst h₁
      obtain ⟨hd₂, hhd₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have hhead := cborHead_append_inj (m₁ := 7) (n₁ := 22) (b₁ := cborNull) rfl hhd₂
        (by simpa only [List.append_assoc] using heq)
      exact absurd hhead.1 (by decide)
  | some x₁ =>
    cases o₂ with
    | none =>
      simp only [cborOptBstr_none, Option.some.injEq] at h₂
      subst h₂
      obtain ⟨hd₁, hhd₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      have hhead := cborHead_append_inj (m₂ := 7) (n₂ := 22) (b₂ := cborNull) hhd₁ rfl
        (by simpa only [List.append_assoc] using heq)
      exact absurd hhead.1 (by decide)
    | some x₂ =>
      obtain ⟨hx, hr⟩ := cborBstr_append_inj h₁ h₂ heq
      exact ⟨congrArg some hx, hr⟩

end Cslib.Crypto.Protocols.IoT
