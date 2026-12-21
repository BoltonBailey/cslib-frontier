/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
public import CslibFrontier.Crypto.Primitives.MAC.Poly1305

/-!
# ChaCha20-Poly1305 AEAD (RFC 8439)

This module formalizes the IETF ChaCha20-Poly1305 Authenticated Encryption with Associated Data
(AEAD) construction from [RFC8439], Sections 2.6–2.8, composing
`CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20` and
`CslibFrontier.Crypto.Primitives.MAC.Poly1305`.

Given a 32-byte key, 12-byte nonce, associated data `aad`, and `plaintext`:

1. `poly1305KeyGen` derives the 32-byte one-time Poly1305 key as the first 32 bytes of
   `chacha20Block key 0 nonce` (RFC 8439 Section 2.6).
2. `chacha20Poly1305Seal` encrypts `plaintext` with `chacha20Encrypt key 1 nonce plaintext`,
   assembles `aad || pad16(aad) || ct || pad16(ct) || le64(aad.length) || le64(ct.length)`, and
   computes the 16-byte Poly1305 tag, returning a `SealedMessage`.
3. `chacha20Poly1305Open` verifies the tag with `poly1305Verify` and decrypts the ciphertext iff
   verification succeeds.

As a deliberate model boundary, this module is a total executable byte-level specification of
[RFC8439], Section 2.8 (encoding lengths modulo `2 ^ 64` via `natToFixedBytesLE 8`); it does not
model constant-time tag comparison, nonce-uniqueness state, or computational AEAD security games.

## Main definitions

* `Cslib.Crypto.ChaCha20Poly1305.SealedMessage`: ciphertext and 16-byte Poly1305 tag bundle.
* `Cslib.Crypto.ChaCha20Poly1305.poly1305KeyGen`: RFC 8439 Section 2.6 one-time key derivation.
* `Cslib.Crypto.ChaCha20Poly1305.pad16`: zero-byte padding to a 16-byte boundary.
* `Cslib.Crypto.ChaCha20Poly1305.macInput`: RFC 8439 Section 2.8 authenticated data framing.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal`: authenticated encryption.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open`: authenticated decryption.

## Main results

* `Cslib.Crypto.ChaCha20Poly1305.length_macInput_mod`: framed MAC input is always 16-byte aligned.
* `Cslib.Crypto.ChaCha20Poly1305.macInput_injective`,
  `Cslib.Crypto.ChaCha20Poly1305.macInput_injective_of_ciphertext_length_eq`: framing injectivity
  when associated data has length `< 2 ^ 64` (with no bound on ciphertext length) or when the two
  ciphertexts have equal length (with no length bounds).
* `Cslib.Crypto.ChaCha20Poly1305.length_chacha20Poly1305Seal_ciphertext`: sealing preserves
  plaintext length.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open_seal`: opening a sealed message recovers the
  exact plaintext.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open_eq_none_of_tag_ne`: any tag mismatch is
  rejected with `none`.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open_eq_some_iff`,
  `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open_eq_some_iff_eq_seal`: exact
  characterizations of successful opening.

## References

* [Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439, June 2018][RFC8439],
  Sections 2.6–2.8.
-/

@[expose] public section

namespace Cslib.Crypto.ChaCha20Poly1305

open Cslib.Crypto Cslib.Crypto.ChaCha20 Cslib.Crypto.Poly1305

/-- A sealed RFC 8439 ChaCha20-Poly1305 ciphertext together with its 16-byte authentication tag. -/
@[ext]
structure SealedMessage where
  /-- The ChaCha20-encrypted ciphertext bytes. -/
  ciphertext : List Byte
  /-- The 16-byte Poly1305 authentication tag. -/
  tag : FixedBytes 16

/-- Derive the 32-byte one-time Poly1305 key as the first 32 bytes of `chacha20Block key 0 nonce`
(RFC 8439 Section 2.6). -/
def poly1305KeyGen (key : FixedBytes 32) (nonce : FixedBytes 12) : FixedBytes 32 :=
  let block := chacha20Block key 0 nonce
  fun i => block.getD i.val 0

/-- Zero-byte padding bringing `data` to a multiple of 16 bytes (0 bytes when already aligned;
RFC 8439 Section 2.8). -/
def pad16 (data : List Byte) : List Byte :=
  List.replicate ((16 - data.length % 16) % 16) 0

/-- Exact length of `pad16 data`. -/
@[simp, scoped grind =] theorem length_pad16 (data : List Byte) :
    (pad16 data).length = (16 - data.length % 16) % 16 := by
  simp [pad16]

/-- `pad16` always emits fewer than 16 zero bytes. -/
theorem length_pad16_lt (data : List Byte) : (pad16 data).length < 16 := by
  rw [length_pad16]
  exact Nat.mod_lt _ (by decide)

scoped grind_pattern length_pad16_lt => pad16 data

/-- Appending `pad16 data` makes the byte length a multiple of 16. -/
@[scoped grind =] theorem length_append_pad16_mod (data : List Byte) :
    (data ++ pad16 data).length % 16 = 0 := by
  simp only [List.length_append, length_pad16]
  omega

/-- Construct the RFC 8439 Section 2.8 Poly1305 authenticated-data framing:
`aad || pad16(aad) || ciphertext || pad16(ciphertext) || le64(aad.length) || le64(ct.length)`. -/
def macInput (aad ciphertext : List Byte) : List Byte :=
  aad ++ pad16 aad ++ ciphertext ++ pad16 ciphertext ++
    (natToFixedBytesLE 8 aad.length).toList ++
    (natToFixedBytesLE 8 ciphertext.length).toList

/-- The RFC 8439 Section 2.8 Poly1305 MAC input is always 16-byte aligned. -/
@[simp, scoped grind =] theorem length_macInput_mod (aad ciphertext : List Byte) :
    (macInput aad ciphertext).length % 16 = 0 := by
  simp only [macInput, List.length_append, length_pad16, FixedBytes.length_toList]
  omega

private theorem natToFixedBytesLE_mod_two_pow_64 (n : ℕ) :
    natToFixedBytesLE 8 (n % 2 ^ 64) = natToFixedBytesLE 8 n := by
  funext i
  apply Fin.ext
  simp only [natToFixedBytesLE]
  have hi : i.val < 8 := i.isLt
  have h1 : 2 ^ 64 = 2 ^ (8 * i.val) * (2 ^ 8 * 2 ^ (56 - 8 * i.val)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hdiv :
      n = n % 2 ^ 64 + 2 ^ (8 * i.val) * (2 ^ 8 * (2 ^ (56 - 8 * i.val) * (n / 2 ^ 64))) := by
    calc n = n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64) := (Nat.mod_add_div n (2 ^ 64)).symm
      _ = n % 2 ^ 64 + 2 ^ (8 * i.val) * (2 ^ 8 * (2 ^ (56 - 8 * i.val) * (n / 2 ^ 64))) := by
          rw [h1, Nat.mul_assoc, Nat.mul_assoc]
  conv_rhs => rw [hdiv]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

private theorem mod_two_pow_64_eq_of_natToFixedBytesLE_toList_eq {a b : ℕ}
    (h : (natToFixedBytesLE 8 a).toList = (natToFixedBytesLE 8 b).toList) :
    a % 2 ^ 64 = b % 2 ^ 64 := by
  have hfb : natToFixedBytesLE 8 (a % 2 ^ 64) = natToFixedBytesLE 8 (b % 2 ^ 64) := by
    rw [natToFixedBytesLE_mod_two_pow_64, natToFixedBytesLE_mod_two_pow_64]
    exact List.ofFn_injective h
  exact natToFixedBytesLE_injOn 8 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hfb

private theorem macInput_parts_of_eq {aad₁ ct₁ aad₂ ct₂ : List Byte}
    (heq : macInput aad₁ ct₁ = macInput aad₂ ct₂) :
    aad₁.length + (pad16 aad₁).length + ct₁.length + (pad16 ct₁).length =
      aad₂.length + (pad16 aad₂).length + ct₂.length + (pad16 ct₂).length ∧
    aad₁.length % 2 ^ 64 = aad₂.length % 2 ^ 64 ∧
    ct₁.length % 2 ^ 64 = ct₂.length % 2 ^ 64 ∧
    (aad₁.length = aad₂.length → ct₁.length = ct₂.length → aad₁ = aad₂ ∧ ct₁ = ct₂) := by
  have hlen := congrArg List.length heq
  simp only [macInput, List.length_append, FixedBytes.length_toList] at hlen
  unfold macInput at heq
  have hctTail := List.append_inj_right' heq (by simp)
  have hpre1 := List.append_inj_left' heq (by simp)
  have haadTail := List.append_inj_right' hpre1 (by simp)
  have hpre2 := List.append_inj_left' hpre1 (by simp)
  refine ⟨by omega, mod_two_pow_64_eq_of_natToFixedBytesLE_toList_eq haadTail,
    mod_two_pow_64_eq_of_natToFixedBytesLE_toList_eq hctTail, fun haadLen hctLen => ?_⟩
  have hpre3 := List.append_inj_left' hpre2 (by simp [hctLen])
  have hct := List.append_inj_right' hpre3 hctLen
  have hpre4 := List.append_inj_left' hpre3 hctLen
  have haad := List.append_inj_left' hpre4 (by simp [haadLen])
  exact ⟨haad, hct⟩

/-- **Strict injectivity of RFC 8439 Section 2.8 MAC framing**: whenever both associated-data
inputs are shorter than `2 ^ 64` bytes, `macInput aad ct` uniquely determines `(aad, ct)` with no
upper bound required on `ct.length`. -/
theorem macInput_injective {aad₁ ct₁ aad₂ ct₂ : List Byte}
    (haad₁ : aad₁.length < 2 ^ 64) (haad₂ : aad₂.length < 2 ^ 64)
    (heq : macInput aad₁ ct₁ = macInput aad₂ ct₂) :
    aad₁ = aad₂ ∧ ct₁ = ct₂ := by
  obtain ⟨htot, haadMod, hctMod, hrecover⟩ := macInput_parts_of_eq heq
  have haadLen : aad₁.length = aad₂.length := by
    rwa [Nat.mod_eq_of_lt haad₁, Nat.mod_eq_of_lt haad₂] at haadMod
  have hp1 := length_pad16_lt ct₁
  have hp2 := length_pad16_lt ct₂
  have haadPad : (pad16 aad₁).length = (pad16 aad₂).length := by simp [haadLen]
  have hctLen : ct₁.length = ct₂.length := by omega
  exact hrecover haadLen hctLen

/-- **Unconditional injectivity of RFC 8439 Section 2.8 MAC framing at equal ciphertext length**:
whenever `ct₁.length = ct₂.length`, `macInput aad ct` uniquely determines `(aad, ct)` with no
`< 2 ^ 64` length bounds on either `aad` or `ct`. -/
theorem macInput_injective_of_ciphertext_length_eq {aad₁ ct₁ aad₂ ct₂ : List Byte}
    (hct : ct₁.length = ct₂.length)
    (heq : macInput aad₁ ct₁ = macInput aad₂ ct₂) :
    aad₁ = aad₂ ∧ ct₁ = ct₂ := by
  obtain ⟨htot, haadMod, _, hrecover⟩ := macInput_parts_of_eq heq
  have hp1 := length_pad16_lt aad₁
  have hp2 := length_pad16_lt aad₂
  have hctPad : (pad16 ct₁).length = (pad16 ct₂).length := by simp [hct]
  have haadLen : aad₁.length = aad₂.length := by omega
  exact hrecover haadLen hct

/-- Boundary witness showing that the `< 2 ^ 64` associated-data length bounds in
`macInput_injective` cannot be dropped when ciphertext lengths are unconstrained: swapping
`2 ^ 64` zero bytes between `aad` and `ct` yields identical `macInput` framing. -/
private example :
    ∃ aad₁ ct₁ aad₂ ct₂ : List Byte,
      macInput aad₁ ct₁ = macInput aad₂ ct₂ ∧ (aad₁, ct₁) ≠ (aad₂, ct₂) := by
  obtain ⟨z, hlen⟩ : ∃ z : List Byte, z.length = 2 ^ 64 :=
    ⟨List.replicate (2 ^ 64) 0, List.length_replicate⟩
  refine ⟨z, [], [], z, ?_, fun h => by
    have h0 := congrArg (List.length ∘ Prod.fst) h
    simp only [Function.comp_apply, List.length_nil, hlen] at h0
    exact (Nat.ne_of_gt (Nat.two_pow_pos 64)) h0⟩
  have hmod16 : 2 ^ 64 % 16 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))
  have hpadz : pad16 z = [] := by
    simp only [pad16, hlen, hmod16, Nat.sub_zero, Nat.mod_self, List.replicate_zero]
  have hpad0 : pad16 [] = [] := rfl
  have hle : natToFixedBytesLE 8 (2 ^ 64) = natToFixedBytesLE 8 0 := by
    rw [← natToFixedBytesLE_mod_two_pow_64 (2 ^ 64), Nat.mod_self]
  simp only [macInput, hpadz, hpad0, List.length_nil, hlen, hle, List.append_nil, List.nil_append]

/-- RFC 8439 Section 2.8 ChaCha20-Poly1305 authenticated encryption. -/
def chacha20Poly1305Seal (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad plaintext : List Byte) : SealedMessage :=
  let otk := poly1305KeyGen key nonce
  let ciphertext := chacha20Encrypt key 1 nonce plaintext
  let tag := poly1305Mac otk (macInput aad ciphertext)
  { ciphertext, tag }

/-- RFC 8439 Section 2.8 ChaCha20-Poly1305 authenticated decryption: verifies the Poly1305 tag
before decrypting, returning `none` on any authentication failure. -/
def chacha20Poly1305Open (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage) : Option (List Byte) :=
  let otk := poly1305KeyGen key nonce
  if poly1305Verify otk (macInput aad sealed.ciphertext) sealed.tag then
    some (chacha20Encrypt key 1 nonce sealed.ciphertext)
  else
    none

/-- Sealing preserves the byte length of the plaintext. -/
@[simp, scoped grind =] theorem length_chacha20Poly1305Seal_ciphertext (key : FixedBytes 32)
    (nonce : FixedBytes 12) (aad plaintext : List Byte) :
    (chacha20Poly1305Seal key nonce aad plaintext).ciphertext.length = plaintext.length :=
  length_chacha20Encrypt key 1 nonce plaintext

/-- **AEAD round-trip correctness**: opening a message sealed under the same key, nonce, and
associated data recovers the exact plaintext. -/
@[simp, scoped grind =] theorem chacha20Poly1305Open_seal (key : FixedBytes 32)
    (nonce : FixedBytes 12) (aad plaintext : List Byte) :
    chacha20Poly1305Open key nonce aad (chacha20Poly1305Seal key nonce aad plaintext) =
      some plaintext := by
  simp [chacha20Poly1305Open, chacha20Poly1305Seal]

/-- **Tag-mismatch rejection**: modifying the authentication tag so it differs from the expected
Poly1305 tag causes `chacha20Poly1305Open` to return `none`. -/
theorem chacha20Poly1305Open_eq_none_of_tag_ne (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage)
    (hne : sealed.tag ≠ poly1305Mac (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext)) :
    chacha20Poly1305Open key nonce aad sealed = none := by
  have hfalse : poly1305Verify (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext)
      sealed.tag = false :=
    (poly1305Verify_eq_false_iff _ _ _).2 hne.symm
  simp [chacha20Poly1305Open, hfalse]

/-- Exact characterization of when `chacha20Poly1305Open` returns `some pt`. -/
theorem chacha20Poly1305Open_eq_some_iff (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage) (pt : List Byte) :
    chacha20Poly1305Open key nonce aad sealed = some pt ↔
      poly1305Mac (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext) = sealed.tag ∧
        chacha20Encrypt key 1 nonce sealed.ciphertext = pt := by
  unfold chacha20Poly1305Open
  by_cases hv : poly1305Verify (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext)
      sealed.tag = true
  · have htag := (poly1305Verify_eq_true_iff _ _ _).1 hv
    simp [hv, htag]
  · have hne : poly1305Mac (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext) ≠
        sealed.tag := fun h => hv ((poly1305Verify_eq_true_iff _ _ _).2 h)
    simp [hv, hne]

/-- **Exact deterministic AEAD characterization**: `chacha20Poly1305Open` returns `some pt` if and
only if `sealed` is identically `chacha20Poly1305Seal key nonce aad pt`. -/
theorem chacha20Poly1305Open_eq_some_iff_eq_seal (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage) (pt : List Byte) :
    chacha20Poly1305Open key nonce aad sealed = some pt ↔
      sealed = chacha20Poly1305Seal key nonce aad pt := by
  rw [chacha20Poly1305Open_eq_some_iff]
  constructor
  · rintro ⟨htag, rfl⟩
    cases sealed with
    | mk ct tg =>
      simp only [chacha20Poly1305Seal, chacha20Encrypt_involutive] at htag ⊢
      exact congrArg (SealedMessage.mk ct) htag.symm
  · rintro rfl
    simp [chacha20Poly1305Seal]

/-- Successful decryption always yields a plaintext of the same byte length as the ciphertext. -/
theorem length_eq_of_chacha20Poly1305Open_eq_some {key : FixedBytes 32} {nonce : FixedBytes 12}
    {aad : List Byte} {sealed : SealedMessage} {pt : List Byte}
    (h : chacha20Poly1305Open key nonce aad sealed = some pt) :
    pt.length = sealed.ciphertext.length := by
  obtain ⟨_, rfl⟩ := (chacha20Poly1305Open_eq_some_iff key nonce aad sealed pt).1 h
  exact length_chacha20Encrypt key 1 nonce sealed.ciphertext

end Cslib.Crypto.ChaCha20Poly1305
