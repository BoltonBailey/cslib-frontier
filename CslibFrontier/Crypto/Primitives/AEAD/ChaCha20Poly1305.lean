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
4. `chacha20Poly1305Seal?` and `chacha20Poly1305Open?` enforce the RFC 8439 Section 2.8 input
   length domain `ValidLengths` (`aad.length < 2 ^ 64` and
   `plaintext.length ≤ maxPlaintextBytes = 64 * (2 ^ 32 - 1)`), returning `none` on out-of-range
   inputs.

As a deliberate model boundary, `chacha20Poly1305Seal` and `chacha20Poly1305Open` are total
unchecked byte-level functions over arbitrary `List Byte` inputs. Outside `ValidLengths`:
* `macInput` encodes lengths modulo `2 ^ 64` via `natToFixedBytesLE 8`, allowing distinct
  `(aad, ct)` pairs to collide in framing when `aad.length ≥ 2 ^ 64`; and
* `chacha20Encrypt` starts at block counter `1` and reduces the 32-bit counter modulo `2 ^ 32`,
  so plaintexts longer than `maxPlaintextBytes = 64 * (2 ^ 32 - 1) = 274,877,906,880` bytes wrap
  block index `2 ^ 32 - 1` (starting at byte offset `maxPlaintextBytes`) to counter
  `1 + (2 ^ 32 - 1) = 2 ^ 32 ≡ 0 (mod 2 ^ 32)`, reusing the block-0 keystream and exposing the
  one-time Poly1305 key `poly1305KeyGen key nonce` verbatim (witnessed in this module).

Callers requiring RFC 8439 Section 2.8 domain enforcement should use `chacha20Poly1305Seal?` and
`chacha20Poly1305Open?`. This module does not model constant-time tag comparison, nonce-uniqueness
state, or computational AEAD security games.

## Main definitions

* `Cslib.Crypto.ChaCha20Poly1305.SealedMessage`: ciphertext and 16-byte Poly1305 tag bundle.
* `Cslib.Crypto.ChaCha20Poly1305.poly1305KeyGen`: RFC 8439 Section 2.6 one-time key derivation.
* `Cslib.Crypto.ChaCha20Poly1305.pad16`: zero-byte padding to a 16-byte boundary.
* `Cslib.Crypto.ChaCha20Poly1305.macInput`: RFC 8439 Section 2.8 authenticated data framing.
* `Cslib.Crypto.ChaCha20Poly1305.maxPlaintextBytes`: RFC 8439 Section 2.8 maximum plaintext and
  ciphertext length `64 * (2 ^ 32 - 1)`.
* `Cslib.Crypto.ChaCha20Poly1305.ValidLengths`: RFC 8439 Section 2.8 input length bounds
  (`aad.length < 2 ^ 64` and `pt.length ≤ maxPlaintextBytes`).
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal`: total unchecked authenticated encryption.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open`: total unchecked authenticated decryption.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal?`: length-checked authenticated encryption.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open?`: length-checked authenticated decryption.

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
  characterizations of successful unchecked opening.
* `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal?_eq_some_iff`,
  `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open?_eq_some_iff`,
  `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open?_eq_some_iff_eq_seal?`,
  `Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open?_seal?`: exact characterizations and
  round-trip correctness for the length-checked entry points.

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

/-- The RFC 8439 Section 2.8 maximum plaintext (and ciphertext) byte length
`64 * (2 ^ 32 - 1) = 274,877,906,880`, corresponding to ChaCha20 block counters `1` through
`2 ^ 32 - 1` without wrapping the 32-bit block counter back to `0`. -/
def maxPlaintextBytes : ℕ :=
  64 * (2 ^ 32 - 1)

/-- The RFC 8439 Section 2.8 input-length domain for ChaCha20-Poly1305 AEAD: associated data is
strictly shorter than `2 ^ 64` bytes (preventing `mod 2 ^ 64` length truncation in `macInput`), and
the plaintext or ciphertext has at most `maxPlaintextBytes = 64 * (2 ^ 32 - 1)` bytes (preventing
32-bit ChaCha20 block-counter wraparound onto counter `0`, which derives
`poly1305KeyGen key nonce`). -/
def ValidLengths (aad pt : List Byte) : Prop :=
  aad.length < 2 ^ 64 ∧ pt.length ≤ maxPlaintextBytes

instance (aad pt : List Byte) : Decidable (ValidLengths aad pt) :=
  inferInstanceAs (Decidable (aad.length < 2 ^ 64 ∧ pt.length ≤ maxPlaintextBytes))

/-- Total (unchecked) RFC 8439 Section 2.8 ChaCha20-Poly1305 authenticated encryption over
arbitrary `List Byte` inputs. Outside `ValidLengths aad plaintext` (`aad.length < 2 ^ 64` and
`plaintext.length ≤ maxPlaintextBytes = 64 * (2 ^ 32 - 1)`), `macInput` reduces lengths modulo
`2 ^ 64` and `chacha20Encrypt` wraps its 32-bit block counter from `1 + (2 ^ 32 - 1) = 2 ^ 32` back
to `0`, reusing the block-0 keystream and exposing `poly1305KeyGen key nonce`. Use
`chacha20Poly1305Seal?` to enforce the RFC 8439 length bounds. -/
def chacha20Poly1305Seal (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad plaintext : List Byte) : SealedMessage :=
  let otk := poly1305KeyGen key nonce
  let ciphertext := chacha20Encrypt key 1 nonce plaintext
  let tag := poly1305Mac otk (macInput aad ciphertext)
  { ciphertext, tag }

/-- Total (unchecked) RFC 8439 Section 2.8 ChaCha20-Poly1305 authenticated decryption over
arbitrary `List Byte` inputs: verifies the Poly1305 tag before decrypting and returns `none` on
any authentication failure, without rejecting `aad` of length `≥ 2 ^ 64` or ciphertexts longer than
`maxPlaintextBytes = 64 * (2 ^ 32 - 1)` (where ChaCha20's 32-bit block counter wraps to `0` and
reuses the block-0 keystream holding `poly1305KeyGen key nonce`). Use `chacha20Poly1305Open?` to
enforce the RFC 8439 length bounds. -/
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

/-- Length-checked RFC 8439 Section 2.8 ChaCha20-Poly1305 authenticated encryption: returns `none`
unless `ValidLengths aad plaintext` holds (`aad.length < 2 ^ 64` and
`plaintext.length ≤ maxPlaintextBytes`), preventing `mod 2 ^ 64` MAC length truncation and 32-bit
ChaCha20 block-counter wraparound onto counter `0` (which would reuse the block-0 keystream
holding `poly1305KeyGen key nonce`). -/
def chacha20Poly1305Seal? (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad plaintext : List Byte) : Option SealedMessage :=
  if ValidLengths aad plaintext then
    some (chacha20Poly1305Seal key nonce aad plaintext)
  else
    none

/-- Length-checked RFC 8439 Section 2.8 ChaCha20-Poly1305 authenticated decryption: enforces
`ValidLengths aad sealed.ciphertext` before authenticating and decrypting, returning `none` if
either the RFC 8439 length bounds fail or Poly1305 tag verification fails. -/
def chacha20Poly1305Open? (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage) : Option (List Byte) :=
  if ValidLengths aad sealed.ciphertext then
    chacha20Poly1305Open key nonce aad sealed
  else
    none

/-- Exact characterization of when `chacha20Poly1305Seal?` returns `some sealed`. -/
theorem chacha20Poly1305Seal?_eq_some_iff (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad plaintext : List Byte) (sealed : SealedMessage) :
    chacha20Poly1305Seal? key nonce aad plaintext = some sealed ↔
      ValidLengths aad plaintext ∧ sealed = chacha20Poly1305Seal key nonce aad plaintext := by
  unfold chacha20Poly1305Seal?
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- Exact characterization of when `chacha20Poly1305Open?` returns `some pt`. -/
theorem chacha20Poly1305Open?_eq_some_iff (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage) (pt : List Byte) :
    chacha20Poly1305Open? key nonce aad sealed = some pt ↔
      ValidLengths aad sealed.ciphertext ∧
        poly1305Mac (poly1305KeyGen key nonce) (macInput aad sealed.ciphertext) = sealed.tag ∧
        chacha20Encrypt key 1 nonce sealed.ciphertext = pt := by
  unfold chacha20Poly1305Open?
  split_ifs with h
  · simp only [h, true_and, chacha20Poly1305Open_eq_some_iff]
  · simp [h]

/-- **Exact deterministic checked AEAD characterization**: `chacha20Poly1305Open?` returns
`some pt` if and only if `chacha20Poly1305Seal? key nonce aad pt = some sealed`. -/
theorem chacha20Poly1305Open?_eq_some_iff_eq_seal? (key : FixedBytes 32) (nonce : FixedBytes 12)
    (aad : List Byte) (sealed : SealedMessage) (pt : List Byte) :
    chacha20Poly1305Open? key nonce aad sealed = some pt ↔
      chacha20Poly1305Seal? key nonce aad pt = some sealed := by
  unfold chacha20Poly1305Open? chacha20Poly1305Seal?
  constructor
  · intro h
    split_ifs at h with hv
    have hseal := (chacha20Poly1305Open_eq_some_iff_eq_seal key nonce aad sealed pt).1 h
    have hv' : ValidLengths aad pt := by
      simpa only [hseal, ValidLengths, length_chacha20Poly1305Seal_ciphertext] using hv
    simp only [hv', ↓reduceIte, hseal]
  · intro h
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    have hv' : ValidLengths aad (chacha20Poly1305Seal key nonce aad pt).ciphertext := by
      simpa only [ValidLengths, length_chacha20Poly1305Seal_ciphertext] using hv
    simp only [hv', ↓reduceIte, chacha20Poly1305Open_seal]

/-- **Checked AEAD round-trip correctness**: within `ValidLengths`, sealing with
`chacha20Poly1305Seal?` and opening with `chacha20Poly1305Open?` under the same key, nonce, and
associated data recovers the exact plaintext. -/
@[simp, scoped grind =] theorem chacha20Poly1305Open?_seal? (key : FixedBytes 32)
    (nonce : FixedBytes 12) {aad plaintext : List Byte} (h : ValidLengths aad plaintext) :
    (chacha20Poly1305Seal? key nonce aad plaintext).bind
      (chacha20Poly1305Open? key nonce aad) = some plaintext := by
  have hseal : chacha20Poly1305Seal? key nonce aad plaintext =
      some (chacha20Poly1305Seal key nonce aad plaintext) := by
    simp only [chacha20Poly1305Seal?, h, ↓reduceIte]
  rw [hseal, Option.bind_some]
  exact (chacha20Poly1305Open?_eq_some_iff_eq_seal? key nonce aad _ plaintext).2 hseal

/-- Positive concrete witness: non-empty associated data and plaintext within `ValidLengths`
round-trip executably through `chacha20Poly1305Seal?` and `chacha20Poly1305Open?`. -/
private example :
    let key : FixedBytes 32 := fun _ => 0
    let nonce : FixedBytes 12 := fun _ => 0
    let aad : List Byte := [0x01, 0x02]
    let pt : List Byte := [0x61, 0x62, 0x63]
    ValidLengths aad pt ∧
      (chacha20Poly1305Seal? key nonce aad pt).bind
        (chacha20Poly1305Open? key nonce aad) = some pt := by
  decide +kernel

/-- Positive exact-boundary witness: a plaintext of length `maxPlaintextBytes` satisfies
`ValidLengths` and round-trips through `chacha20Poly1305Seal?` and `chacha20Poly1305Open?`. -/
private example (key : FixedBytes 32) (nonce : FixedBytes 12) :
    let pt : List Byte := List.replicate maxPlaintextBytes 0
    ValidLengths [] pt ∧
      (chacha20Poly1305Seal? key nonce [] pt).bind
        (chacha20Poly1305Open? key nonce []) = some pt := by
  have hvalid : ValidLengths [] (List.replicate maxPlaintextBytes 0) :=
    ⟨by decide, by simp⟩
  exact ⟨hvalid, by grind⟩

/-- Negative boundary witness showing why `ValidLengths` caps plaintext and ciphertext length at
`maxPlaintextBytes = 64 * (2 ^ 32 - 1)`: for every `key` and `nonce`, sealing the all-zero
plaintext of length `maxPlaintextBytes + 32` (`< 2 ^ 64`) with total `chacha20Poly1305Seal` wraps
ChaCha20's 32-bit block counter from `1 + (2 ^ 32 - 1) = 2 ^ 32` to `0`, exposing
`(poly1305KeyGen key nonce).toList` verbatim in the trailing 32 ciphertext bytes (enabling forgery
against total `chacha20Poly1305Open` on arbitrary `(aad', ct')`), while both
`chacha20Poly1305Seal?` and `chacha20Poly1305Open?` reject this input (and any `aad` of length
`2 ^ 64`) with `none`. -/
private example (key : FixedBytes 32) (nonce : FixedBytes 12) :
    let pt : List Byte := List.replicate maxPlaintextBytes 0 ++ List.replicate 32 0
    let sealed := chacha20Poly1305Seal key nonce [] pt
    pt.length < 2 ^ 64 ∧
    sealed.ciphertext.drop maxPlaintextBytes = (poly1305KeyGen key nonce).toList ∧
    (∀ (otk : FixedBytes 32), otk.toList = sealed.ciphertext.drop maxPlaintextBytes →
      ∀ (aad' ct' : List Byte),
        chacha20Poly1305Open key nonce aad'
          { ciphertext := ct', tag := poly1305Mac otk (macInput aad' ct') } =
          some (chacha20Encrypt key 1 nonce ct')) ∧
    chacha20Poly1305Seal? key nonce [] pt = none ∧
    chacha20Poly1305Open? key nonce [] sealed = none ∧
    chacha20Poly1305Seal? key nonce (List.replicate (2 ^ 64) 0) [] = none ∧
    chacha20Poly1305Open? key nonce (List.replicate (2 ^ 64) 0)
      (chacha20Poly1305Seal key nonce (List.replicate (2 ^ 64) 0) []) = none := by
  dsimp only
  set pref : List Byte := List.replicate maxPlaintextBytes 0
  set suff : List Byte := List.replicate 32 0
  set pt : List Byte := pref ++ suff
  set sealed := chacha20Poly1305Seal key nonce [] pt
  have hpref_len : pref.length = maxPlaintextBytes := List.length_replicate
  have hsuff_len : suff.length = 32 := List.length_replicate
  have hpt_len : pt.length = maxPlaintextBytes + 32 := by
    simp only [pt, List.length_append, hpref_len, hsuff_len]
  have hpt_lt64 : pt.length < 2 ^ 64 := by
    rw [hpt_len, maxPlaintextBytes]
    decide
  have hmod64 : pref.length % 64 = 0 := by
    rw [hpref_len, maxPlaintextBytes]
    exact Nat.mul_mod_right 64 _
  have hdiv64 : 1 + pref.length / 64 = 2 ^ 32 := by
    rw [hpref_len, maxPlaintextBytes, Nat.mul_div_cancel_left _ (by decide)]
    decide
  have hct_split : sealed.ciphertext =
      chacha20Encrypt key 1 nonce pref ++ chacha20Encrypt key (2 ^ 32) nonce suff := by
    dsimp only [sealed, chacha20Poly1305Seal]
    rw [chacha20Encrypt_append_of_mod_eq_zero key 1 nonce hmod64, hdiv64]
  have hdrop : sealed.ciphertext.drop maxPlaintextBytes =
      chacha20Encrypt key (2 ^ 32) nonce suff := by
    rw [hct_split, List.drop_append_of_le_length (by rw [length_chacha20Encrypt, hpref_len]),
      List.drop_eq_nil_of_le (by rw [length_chacha20Encrypt, hpref_len]), List.nil_append]
  have hleak : sealed.ciphertext.drop maxPlaintextBytes = (poly1305KeyGen key nonce).toList := by
    rw [hdrop, chacha20Encrypt_eq_xorBytes_of_length_le key (2 ^ 32) nonce (by omega),
      ← chacha20Block_mod_counter key (2 ^ 32) nonce, Nat.mod_self]
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp only [xorBytes_length, hsuff_len, length_chacha20Block, FixedBytes.length_toList]
      decide
    · have hi32 : i < 32 := by
        simpa only [FixedBytes.length_toList] using hi2
      have hi64 : i < (chacha20Block key 0 nonce).length := by
        rw [length_chacha20Block]
        omega
      simp only [xorBytes, List.getElem_zipWith, suff, List.getElem_replicate, xorByte_zero_left,
        FixedBytes.toList, List.getElem_ofFn, poly1305KeyGen, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi64, Option.getD_some]
  have hnot_pt : ¬ ValidLengths [] pt := by
    intro h
    have hle := h.2
    omega
  have hnot_ct : ¬ ValidLengths [] sealed.ciphertext := by
    intro h
    have hle := h.2
    rw [length_chacha20Poly1305Seal_ciphertext] at hle
    omega
  have hnot_aad (x : List Byte) : ¬ ValidLengths (List.replicate (2 ^ 64) 0) x := by
    intro h
    have hlt := h.1
    rw [List.length_replicate] at hlt
    exact Nat.lt_irrefl _ hlt
  refine ⟨hpt_lt64, hleak, ?_, ?_, ?_, ?_, ?_⟩
  · intro otk hotk aad' ct'
    have hotk_eq : otk = poly1305KeyGen key nonce :=
      List.ofFn_injective (hotk.trans hleak)
    rw [hotk_eq, chacha20Poly1305Open_eq_some_iff]
    exact ⟨rfl, rfl⟩
  · simp only [chacha20Poly1305Seal?, hnot_pt, ↓reduceIte]
  · simp only [chacha20Poly1305Open?, hnot_ct, ↓reduceIte]
  · simp only [chacha20Poly1305Seal?, hnot_aad, ↓reduceIte]
  · simp only [chacha20Poly1305Open?, hnot_aad, ↓reduceIte]

end Cslib.Crypto.ChaCha20Poly1305
