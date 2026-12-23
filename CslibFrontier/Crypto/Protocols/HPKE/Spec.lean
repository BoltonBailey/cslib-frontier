/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Primitives.KDF.ByteInterface
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs

/-!
# RFC 9180 Hybrid Public Key Encryption (HPKE): Specification and Functional Correctness

This module formalizes the core RFC 9180 (*Hybrid Public Key Encryption*, Barnes, Bhargavan, Lipp,
and Wood, February 2022; locator not verified) specification over `List Cslib.Crypto.Byte`, reusing
big-endian `I2OSP` (`Cslib.Crypto.i2osp`, [RFC8017]), byte-wise XOR (`Cslib.Crypto.xorBytes`),
ASCII octet encoding (`Cslib.Crypto.asciiBytes`), and deterministic nonce-based AEAD syntax
(`Cslib.Crypto.NonceCipher`, [BonehShoup2023]):

1. **KDF domain separation (RFC 9180, Sections 4 and 5.3):** reuses
   `Cslib.Crypto.KDF.ByteKDF` (`Extract`, `Expand`, extract length `Nh = digestLen`, and
   KDF-specific maximum expand output length `maxExpandLen`, which is `255 * Nh` for HKDF suites
   and KDF-specified for future non-HKDF KDFs per RFC 9180 Section 5.3), together with the version
   tag `"HPKE-v1"`, `kemSuiteId` (`"KEM" || I2OSP(kem_id, 2)`), `hpkeSuiteId`
   (`"HPKE" || I2OSP(kem_id, 2) || I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`), `HPKELabel`,
   `labeledExtract`, and `labeledExpand`, with prefix-free suite/label domain-separation injectivity
   (`hpkeSuiteTag_append_inj`, `hpkeLabel_append_inj`, `labeledExtract_input_injective`,
   `labeledExpand_input_injective`).
2. **`DHKEM` over a prime-order group (RFC 9180, Section 4.1, locator not verified):**
   `DHKEMParams` over an additive `ZMod q`-module `G` with validating public-key deserialization
   and neutral-element rejection, `extractAndExpand`, Base-mode `encap`/`decap`, and Auth-mode
   `authEncap`/`authDecap` (`dh = DH(skE, pkR) || DH(skS, pkR)`,
   `kem_context = enc || pkRm || pkSm`), proving exact honest-run correctness (`dhkem_decap_encap`,
   `dhkem_authDecap_authEncap`).
3. **Key schedule, nonce schedule, and context/single-shot API (RFC 9180, Sections 5–6, locator
   not verified):** `HPKEMode`, `verifyPSKInputs`, `HPKESuiteParams`, `keyScheduleContext`,
   `keySchedule`, `HPKEContext`, `computeNonce` (`xor(base_nonce, I2OSP(seq, Nn))`) with strict
   nonce injectivity (`computeNonce_injective`) and sequence-exhaustion guards
   (`seq < 2^(8 * Nn) - 1`), multi-message `HPKEContext.seal`/`HPKEContext.open`
   (`hpkeContext_open_seal`), and single-shot `sealBase`/`openBase` and `sealAuth`/`openAuth`
   (`hpke_openBase_sealBase`, `hpke_openAuth_sealAuth`).

## Scope and open follow-ups

This module covers deterministic byte-level RFC 9180 syntax, domain-separation injectivity, and
functional decryption correctness for Base and Auth modes. PSK/AuthPSK single-shot APIs,
end-to-end byte-level equivalence between `openBase`/`openAuth` and the word-level single-shot
reductions in `CslibFrontier.Crypto.Protocols.HPKE.Security`, multi-message/adaptive asymptotic
security, and independent primary-source verification against RFC 9180 with
`CslibFrontierResults/` registration remain open and are tracked in `#18314`.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.hpkeVersion`,
  `Cslib.Crypto.Protocols.HPKE.kemSuiteId`, `Cslib.Crypto.Protocols.HPKE.hpkeSuiteId`,
  `Cslib.Crypto.Protocols.HPKE.HPKESuiteTag`, `Cslib.Crypto.Protocols.HPKE.HPKELabel`,
  `Cslib.Crypto.Protocols.HPKE.labeledExtractInput`, `Cslib.Crypto.Protocols.HPKE.labeledExtract`,
  `Cslib.Crypto.Protocols.HPKE.labeledExpandInput`, `Cslib.Crypto.Protocols.HPKE.labeledExpand`:
  RFC 9180 Section 4 labeled extract/expand interface over `KDF.ByteKDF`.
* `Cslib.Crypto.Protocols.HPKE.DHKEMParams`, `Cslib.Crypto.Protocols.HPKE.DHKEMEncapOutput`,
  `Cslib.Crypto.Protocols.HPKE.DHKEMParams.encap`, `Cslib.Crypto.Protocols.HPKE.DHKEMParams.decap`,
  `Cslib.Crypto.Protocols.HPKE.DHKEMParams.authEncap`,
  `Cslib.Crypto.Protocols.HPKE.DHKEMParams.authDecap`: RFC 9180 Section 4.1 (locator not verified)
  Base and Auth `DHKEM`.
* `Cslib.Crypto.Protocols.HPKE.HPKEMode`, `Cslib.Crypto.Protocols.HPKE.verifyPSKInputs`,
  `Cslib.Crypto.Protocols.HPKE.HPKESuiteParams`, `Cslib.Crypto.Protocols.HPKE.KeyScheduleOutput`,
  `Cslib.Crypto.Protocols.HPKE.keyScheduleContext`, `Cslib.Crypto.Protocols.HPKE.keySchedule`,
  `Cslib.Crypto.Protocols.HPKE.HPKEContext`, `Cslib.Crypto.Protocols.HPKE.computeNonce`,
  `Cslib.Crypto.Protocols.HPKE.HPKEContext.seal`, `Cslib.Crypto.Protocols.HPKE.HPKEContext.open`,
  `Cslib.Crypto.Protocols.HPKE.sealBase`, `Cslib.Crypto.Protocols.HPKE.openBase`,
  `Cslib.Crypto.Protocols.HPKE.sealAuth`, `Cslib.Crypto.Protocols.HPKE.openAuth`:
  RFC 9180 Sections 5–6 (locator not verified) key schedule, context encryption, and single-shot
  Base/Auth APIs.

## Main results

* `Cslib.Crypto.Protocols.HPKE.hpkeSuiteTag_append_inj`,
  `Cslib.Crypto.Protocols.HPKE.hpkeLabel_append_inj`,
  `Cslib.Crypto.Protocols.HPKE.labeledExtract_input_injective`,
  `Cslib.Crypto.Protocols.HPKE.labeledExpand_input_injective`: suite, label, and output-length
  domain-separation injectivity for `LabeledExtract` and `LabeledExpand`.
* `Cslib.Crypto.Protocols.HPKE.dhkem_decap_encap`,
  `Cslib.Crypto.Protocols.HPKE.dhkem_authDecap_authEncap`: exact Base and Auth `DHKEM` correctness.
* `Cslib.Crypto.Protocols.HPKE.keyScheduleContext_injective`,
  `Cslib.Crypto.Protocols.HPKE.computeNonce_injective`,
  `Cslib.Crypto.Protocols.HPKE.hpkeContext_open_seal`,
  `Cslib.Crypto.Protocols.HPKE.hpkeContext_seal_exhausted`: key-schedule context binding,
  strict per-sequence nonce injectivity, multi-message context correctness, and sequence-limit
  rejection.
* `Cslib.Crypto.Protocols.HPKE.hpke_openBase_sealBase`,
  `Cslib.Crypto.Protocols.HPKE.hpke_openAuth_sealAuth`: end-to-end single-shot Base and Auth
  decryption correctness.

## References

* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 4, 4.1, 5, 5.1, 5.2, 6.1, and 6.2 (locator not verified).
* [K. Moriarty, B. Kaliski, J. Jonsson, and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Section 4.1 (`I2OSP`).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5 (nonce-based AEAD syntax).
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib.Crypto

/-! ### RFC 9180 Section 4 (locator not verified): KDF and labeled extract/expand -/

/-- RFC 9180 Section 4 (locator not verified) version identifier `"HPKE-v1"` (7 ASCII octets). -/
@[expose] def hpkeVersion : List Byte :=
  asciiBytes "HPKE-v1"

/-- KEM ciphersuite identifier `concat("KEM", I2OSP(kem_id, 2))` (RFC 9180, Section 4.1, locator
not verified), returning `none` when `65536 ≤ kemId`. -/
@[expose] def kemSuiteId (kemId : ℕ) : Option (List Byte) :=
  (i2osp 2 kemId).map (asciiBytes "KEM" ++ ·)

/-- HPKE ciphersuite identifier `concat("HPKE", I2OSP(kem_id, 2), I2OSP(kdf_id, 2),
I2OSP(aead_id, 2))` (RFC 9180, Section 5.1, locator not verified), returning `none` if any
identifier is at least `65536`. -/
@[expose] def hpkeSuiteId (kemId kdfId aeadId : ℕ) : Option (List Byte) := do
  let k ← i2osp 2 kemId
  let d ← i2osp 2 kdfId
  let a ← i2osp 2 aeadId
  return asciiBytes "HPKE" ++ k ++ d ++ a

/-- `kemSuiteId kemId` succeeds if and only if `kemId < 65536`. -/
@[simp, scoped grind =] theorem kemSuiteId_isSome_iff {kemId : ℕ} :
    (kemSuiteId kemId).isSome ↔ kemId < 65536 := by
  simp only [kemSuiteId, Option.isSome_map, i2osp_isSome_iff]

private theorem hpkeSuiteId_eq_some_iff {kemId kdfId aeadId : ℕ} {s : List Byte} :
    hpkeSuiteId kemId kdfId aeadId = some s ↔
      ∃ k d a, i2osp 2 kemId = some k ∧ i2osp 2 kdfId = some d ∧ i2osp 2 aeadId = some a ∧
        s = asciiBytes "HPKE" ++ k ++ d ++ a := by
  simp only [hpkeSuiteId, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq]
  constructor
  · rintro ⟨k, hk, d, hd, a, ha, rfl⟩
    exact ⟨k, d, a, hk, hd, ha, rfl⟩
  · rintro ⟨k, d, a, hk, hd, ha, rfl⟩
    exact ⟨k, hk, d, hd, a, ha, rfl⟩

/-- `hpkeSuiteId kemId kdfId aeadId` succeeds if and only if all three identifiers are below
`65536`. -/
@[simp, scoped grind =] theorem hpkeSuiteId_isSome_iff {kemId kdfId aeadId : ℕ} :
    (hpkeSuiteId kemId kdfId aeadId).isSome ↔
      kemId < 65536 ∧ kdfId < 65536 ∧ aeadId < 65536 := by
  rw [Option.isSome_iff_exists]
  simp only [hpkeSuiteId_eq_some_iff]
  constructor
  · rintro ⟨_, k, d, a, hk, hd, ha, _⟩
    exact ⟨by simpa using i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨k, hk⟩),
      by simpa using i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨d, hd⟩),
      by simpa using i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨a, ha⟩)⟩
  · rintro ⟨hk, hd, ha⟩
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp
      ((i2osp_isSome_iff (len := 2)).mpr (by simpa using hk))
    obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp
      ((i2osp_isSome_iff (len := 2)).mpr (by simpa using hd))
    obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp
      ((i2osp_isSome_iff (len := 2)).mpr (by simpa using ha))
    exact ⟨_, k, d, a, hk', hd', ha', rfl⟩

/-- Structured RFC 9180 suite tag distinguishing KEM suites (`"KEM" || I2OSP(kem_id, 2)`) from
HPKE suites (`"HPKE" || I2OSP(kem_id, 2) || I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`). -/
inductive HPKESuiteTag where
  /-- KEM-layer ciphersuite tag with 16-bit `kemId`. -/
  | kem (kemId : ℕ)
  /-- HPKE-layer ciphersuite tag with 16-bit `(kemId, kdfId, aeadId)`. -/
  | hpke (kemId kdfId aeadId : ℕ)
  deriving DecidableEq

/-- Serialize an `HPKESuiteTag` to its RFC 9180 `suite_id` octet string. -/
@[expose] def HPKESuiteTag.toSuiteId : HPKESuiteTag → Option (List Byte)
  | .kem kemId => kemSuiteId kemId
  | .hpke kemId kdfId aeadId => hpkeSuiteId kemId kdfId aeadId

/-- Prefix-free injectivity of RFC 9180 `suite_id`s across both KEM and HPKE layers: equal
concatenations `s₁ ++ t₁ = s₂ ++ t₂` force identical `HPKESuiteTag`s, identical `suite_id`s, and
identical trailing suffixes `t₁ = t₂`. -/
theorem hpkeSuiteTag_append_inj {tag₁ tag₂ : HPKESuiteTag} {s₁ s₂ t₁ t₂ : List Byte}
    (h₁ : tag₁.toSuiteId = some s₁) (h₂ : tag₂.toSuiteId = some s₂)
    (heq : s₁ ++ t₁ = s₂ ++ t₂) :
    tag₁ = tag₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  cases tag₁ with
  | kem k₁ =>
    obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    cases tag₂ with
    | kem k₂ =>
      obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have htail : b₁ ++ t₁ = b₂ ++ t₂ := by
        simpa only [List.append_assoc, List.append_cancel_left_eq] using heq
      obtain ⟨rfl, rfl⟩ := List.append_inj htail ((i2osp_length hb₁).trans (i2osp_length hb₂).symm)
      exact ⟨congrArg HPKESuiteTag.kem (i2osp_injective hb₁ hb₂), rfl, rfl⟩
    | hpke k₂ d₂ a₂ =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hpkeSuiteId_eq_some_iff.mp h₂
      have hhead := congrArg List.head? heq
      simp [asciiBytes] at hhead
  | hpke k₁ d₁ a₁ =>
    obtain ⟨bk₁, bd₁, ba₁, hk₁, hd₁, ha₁, rfl⟩ := hpkeSuiteId_eq_some_iff.mp h₁
    cases tag₂ with
    | kem k₂ =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₂
      have hhead := congrArg List.head? heq
      simp [asciiBytes] at hhead
    | hpke k₂ d₂ a₂ =>
      obtain ⟨bk₂, bd₂, ba₂, hk₂, hd₂, ha₂, rfl⟩ := hpkeSuiteId_eq_some_iff.mp h₂
      have hrest₁ : bk₁ ++ (bd₁ ++ (ba₁ ++ t₁)) = bk₂ ++ (bd₂ ++ (ba₂ ++ t₂)) := by
        simpa only [List.append_assoc, List.append_cancel_left_eq] using heq
      obtain ⟨rfl, hrest₂⟩ :=
        List.append_inj hrest₁ ((i2osp_length hk₁).trans (i2osp_length hk₂).symm)
      obtain ⟨rfl, hrest₃⟩ :=
        List.append_inj hrest₂ ((i2osp_length hd₁).trans (i2osp_length hd₂).symm)
      obtain ⟨rfl, rfl⟩ :=
        List.append_inj hrest₃ ((i2osp_length ha₁).trans (i2osp_length ha₂).symm)
      exact ⟨by rw [i2osp_injective hk₁ hk₂, i2osp_injective hd₁ hd₂, i2osp_injective ha₁ ha₂],
        rfl, rfl⟩

/-- Standard RFC 9180 domain-separation labels used by `DHKEM` and `KeySchedule` (Sections 4.1 and
5.1, locator not verified). -/
inductive HPKELabel where
  /-- `"eae_prk"` (`ExtractAndExpand` extract stage). -/
  | eaePrk
  /-- `"shared_secret"` (`ExtractAndExpand` expand stage). -/
  | sharedSecret
  /-- `"psk_id_hash"` (`KeySchedule` PSK identifier hash). -/
  | pskIdHash
  /-- `"info_hash"` (`KeySchedule` application info hash). -/
  | infoHash
  /-- `"secret"` (`KeySchedule` PSK extraction). -/
  | secret
  /-- `"key"` (`KeySchedule` AEAD key derivation). -/
  | key
  /-- `"base_nonce"` (`KeySchedule` AEAD base nonce derivation). -/
  | baseNonce
  /-- `"exp"` (`KeySchedule` exporter secret derivation). -/
  | exp
  deriving DecidableEq

/-- ASCII octet encoding of an `HPKELabel`. -/
@[expose] def HPKELabel.toBytes : HPKELabel → List Byte
  | .eaePrk => asciiBytes "eae_prk"
  | .sharedSecret => asciiBytes "shared_secret"
  | .pskIdHash => asciiBytes "psk_id_hash"
  | .infoHash => asciiBytes "info_hash"
  | .secret => asciiBytes "secret"
  | .key => asciiBytes "key"
  | .baseNonce => asciiBytes "base_nonce"
  | .exp => asciiBytes "exp"

/-- The eight RFC 9180 `DHKEM` and `KeySchedule` labels are pairwise prefix-free: equal
concatenations `l₁.toBytes ++ t₁ = l₂.toBytes ++ t₂` force `l₁ = l₂` and `t₁ = t₂`. -/
theorem hpkeLabel_append_inj {l₁ l₂ : HPKELabel} {t₁ t₂ : List Byte}
    (h : l₁.toBytes ++ t₁ = l₂.toBytes ++ t₂) : l₁ = l₂ ∧ t₁ = t₂ := by
  cases l₁ <;> cases l₂ <;> first
    | exact ⟨rfl, by simpa only [List.append_cancel_left_eq] using h⟩
    | simp [HPKELabel.toBytes, asciiBytes] at h

/-- Input `labeled_ikm = concat("HPKE-v1", suite_id, label, ikm)` passed to `Extract` by
`LabeledExtract` (RFC 9180, Section 4, locator not verified). -/
@[expose] def labeledExtractInput (suiteId label ikm : List Byte) : List Byte :=
  hpkeVersion ++ suiteId ++ label ++ ikm

/-- `LabeledExtract(salt, label, ikm)` (RFC 9180, Section 4, locator not verified). -/
@[expose] def labeledExtract (kdf : KDF.ByteKDF) (suiteId salt label ikm : List Byte) : List Byte :=
  kdf.extract salt (labeledExtractInput suiteId label ikm)

/-- Every output of `labeledExtract` has exact length `kdf.digestLen`. -/
@[simp, scoped grind =] theorem labeledExtract_length (kdf : KDF.ByteKDF)
    (suiteId salt label ikm : List Byte) :
    (labeledExtract kdf suiteId salt label ikm).length = kdf.digestLen :=
  kdf.extract_length _ _

/-- Input `labeled_info = concat(I2OSP(L, 2), "HPKE-v1", suite_id, label, info)` passed to `Expand`
by `LabeledExpand` (RFC 9180, Section 4, locator not verified), returning `none` when `65536 ≤ L`.
-/
@[expose] def labeledExpandInput (suiteId label info : List Byte) (L : ℕ) : Option (List Byte) :=
  (i2osp 2 L).map fun lenBytes => lenBytes ++ hpkeVersion ++ suiteId ++ label ++ info

/-- `LabeledExpand(prk, label, info, L)` (RFC 9180, Sections 4 and 5.3),
returning `none` when `65536 ≤ L` or `kdf.maxExpandLen < L` (`255 * kdf.digestLen` for HKDF
suites). -/
@[expose] def labeledExpand (kdf : KDF.ByteKDF) (suiteId prk label info : List Byte) (L : ℕ) :
    Option (List Byte) :=
  (labeledExpandInput suiteId label info L).bind fun labeledInfo => kdf.expand prk labeledInfo L

/-- `labeledExpand` succeeds if and only if `L < 65536` and `L ≤ kdf.maxExpandLen`. -/
@[simp, scoped grind =] theorem labeledExpand_isSome_iff {kdf : KDF.ByteKDF}
    {suiteId prk label info : List Byte} {L : ℕ} :
    (labeledExpand kdf suiteId prk label info L).isSome ↔ L < 65536 ∧ L ≤ kdf.maxExpandLen := by
  unfold labeledExpand labeledExpandInput
  cases hi : i2osp 2 L with
  | none =>
    have hge : 65536 ≤ L := by simpa using i2osp_eq_none_iff.mp hi
    simp [show ¬ L < 65536 by omega]
  | some bs =>
    have hlt : L < 65536 := by
      have his : (i2osp 2 L).isSome = true := by simp [hi]
      simpa using i2osp_isSome_iff.mp his
    simp [hlt]

/-- Every successful output of `labeledExpand` has exact length `L`. -/
theorem labeledExpand_length {kdf : KDF.ByteKDF} {suiteId prk label info : List Byte} {L : ℕ}
    {out : List Byte} (h : labeledExpand kdf suiteId prk label info L = some out) :
    out.length = L := by
  obtain ⟨_, _, hexp⟩ := Option.bind_eq_some_iff.mp h
  exact KDF.ByteKDF.length_of_expand_eq_some hexp

private example (kdf : KDF.ByteKDF) (suiteId salt prk label ikm info : List Byte) (L : ℕ)
    (hLt : L < 65536) (hLe : L ≤ kdf.maxExpandLen) :
    (labeledExtract kdf suiteId salt label ikm).length = kdf.digestLen ∧
    (labeledExpand kdf suiteId prk label info L).isSome := by
  grind

/-- **Suite/label domain-separation injectivity for `LabeledExtract` (RFC 9180, Section 4, locator
not verified):** for any prefix-compatible suite identifiers and prefix-compatible labels (in
particular, any RFC 9180 `HPKESuiteTag`s via `hpkeSuiteTag_append_inj` and any `HPKELabel`s via
`hpkeLabel_append_inj`), equal `labeledExtractInput` octet strings force identical
`(suiteId, label, ikm)`. -/
theorem labeledExtract_input_injective {s₁ s₂ l₁ l₂ ikm₁ ikm₂ : List Byte}
    (hs : ∀ t₁ t₂, s₁ ++ t₁ = s₂ ++ t₂ → s₁ = s₂ ∧ t₁ = t₂)
    (hl : ∀ t₁ t₂, l₁ ++ t₁ = l₂ ++ t₂ → l₁ = l₂ ∧ t₁ = t₂)
    (heq : labeledExtractInput s₁ l₁ ikm₁ = labeledExtractInput s₂ l₂ ikm₂) :
    s₁ = s₂ ∧ l₁ = l₂ ∧ ikm₁ = ikm₂ := by
  have h1 : s₁ ++ (l₁ ++ ikm₁) = s₂ ++ (l₂ ++ ikm₂) := by
    simpa only [labeledExtractInput, List.append_assoc, List.append_cancel_left_eq] using heq
  obtain ⟨rfl, h2⟩ := hs _ _ h1
  obtain ⟨rfl, rfl⟩ := hl _ _ h2
  exact ⟨rfl, rfl, rfl⟩

/-- **Suite/label/length domain-separation injectivity for `LabeledExpand` (RFC 9180, Section 4,
locator not verified):** equal successful `labeledExpandInput` octet strings unconditionally force
`L₁ = L₂` (via the 2-byte `I2OSP(L, 2)` prefix), and under prefix-compatible suite identifiers and
labels force identical `(suiteId, label, info, L)`. -/
theorem labeledExpand_input_injective {s₁ s₂ l₁ l₂ info₁ info₂ out : List Byte} {L₁ L₂ : ℕ}
    (hs : ∀ t₁ t₂, s₁ ++ t₁ = s₂ ++ t₂ → s₁ = s₂ ∧ t₁ = t₂)
    (hl : ∀ t₁ t₂, l₁ ++ t₁ = l₂ ++ t₂ → l₁ = l₂ ∧ t₁ = t₂)
    (h₁ : labeledExpandInput s₁ l₁ info₁ L₁ = some out)
    (h₂ : labeledExpandInput s₂ l₂ info₂ L₂ = some out) :
    s₁ = s₂ ∧ l₁ = l₂ ∧ info₁ = info₂ ∧ L₁ = L₂ := by
  obtain ⟨b₁, hb₁, hout₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, hout₂⟩ := Option.map_eq_some_iff.mp h₂
  have hcat : b₁ ++ (hpkeVersion ++ (s₁ ++ (l₁ ++ info₁))) =
      b₂ ++ (hpkeVersion ++ (s₂ ++ (l₂ ++ info₂))) := by
    simpa only [List.append_assoc] using hout₁.trans hout₂.symm
  obtain ⟨rfl, hver⟩ := List.append_inj hcat ((i2osp_length hb₁).trans (i2osp_length hb₂).symm)
  have hL : L₁ = L₂ := i2osp_injective hb₁ hb₂
  have hrest : s₁ ++ (l₁ ++ info₁) = s₂ ++ (l₂ ++ info₂) := by
    simpa only [List.append_cancel_left_eq] using hver
  obtain ⟨rfl, hrem⟩ := hs _ _ hrest
  obtain ⟨rfl, rfl⟩ := hl _ _ hrem
  exact ⟨rfl, rfl, rfl, hL⟩

/-! ### RFC 9180 Section 4.1 (locator not verified): `DHKEM` over a prime-order `ZMod q`-module -/

/-- Prime-order Diffie–Hellman KEM parameters (RFC 9180, Section 4.1, locator not verified). The
group carrier `G` is an additive `ZMod q`-module with base generator `g`, public-key serialization
`encode`, validating deserialization `decode`, and DH shared-secret serialization `encodeShared`
(supporting both full-point and x-coordinate-only encodings). -/
structure DHKEMParams (q : ℕ) (G : Type*) [AddCommGroup G] [Module (ZMod q) G] where
  /-- 16-bit KEM identifier `kem_id` (RFC 9180, Section 7.1, locator not verified). -/
  kemId : ℕ
  /-- `kemId` fits in `I2OSP(kem_id, 2)`. -/
  kemId_lt : kemId < 65536
  /-- Underlying KDF for `ExtractAndExpand`. -/
  kdf : KDF.ByteKDF
  /-- Shared-secret length `Nsecret` in bytes. -/
  nSecret : ℕ
  /-- `nSecret` fits in `I2OSP(Nsecret, 2)`. -/
  nSecret_lt : nSecret < 65536
  /-- `nSecret` lies within the selected KDF's expand bound `kdf.maxExpandLen`. -/
  nSecret_le : nSecret ≤ kdf.maxExpandLen
  /-- Base group generator `g`. -/
  g : G
  /-- Public-key wire encoding `SerializePublicKey`. -/
  encode : G → List Byte
  /-- Validating public-key decoder `DeserializePublicKey`. -/
  decode : List Byte → Option G
  /-- Every serialized public key decodes back to itself. -/
  decode_encode : ∀ x : G, decode (encode x) = some x
  /-- Shared-secret octet encoding of a DH group element. -/
  encodeShared : G → List Byte

/-- Output `(shared_secret, enc)` of `DHKEM.Encap` or `DHKEM.AuthEncap` (RFC 9180, Section 4.1,
locator not verified). -/
structure DHKEMEncapOutput where
  /-- Derived KEM shared secret `shared_secret` of length `nSecret`. -/
  sharedSecret : List Byte
  /-- Encapsulated ephemeral public key `enc`. -/
  enc : List Byte
  deriving DecidableEq

namespace DHKEMParams

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Unwrapped 5-byte KEM ciphersuite identifier `"KEM" || I2OSP(kem_id, 2)`. -/
@[expose] def suiteId (p : DHKEMParams q G) : List Byte :=
  (kemSuiteId p.kemId).get (kemSuiteId_isSome_iff.mpr p.kemId_lt)

/-- Public key wire encoding `SerializePublicKey(sk • g)` corresponding to secret scalar
`sk : (ZMod q)ˣ`. -/
@[expose] def pkOfSk (p : DHKEMParams q G) (sk : (ZMod q)ˣ) : List Byte :=
  p.encode (sk • p.g)

/-- Validated Diffie–Hellman operation `DH(sk, pkBytes)` (RFC 9180, Sections 4.1 and 7.1.3–7.1.4,
locator not verified): decodes `pkBytes` and rejects invalid encodings, the neutral element `0`, or
a neutral product `sk • pk = 0` with `none`; otherwise returns `some (p.encodeShared (sk • pk))`.
-/
@[expose] def dh [DecidableEq G] (p : DHKEMParams q G) (sk : (ZMod q)ˣ) (pkBytes : List Byte) :
    Option (List Byte) :=
  match p.decode pkBytes with
  | none => none
  | some pk =>
    let shared := sk • pk
    if pk = 0 ∨ shared = 0 then none else some (p.encodeShared shared)

/-- `ExtractAndExpand(dh, kem_context)` (RFC 9180, Section 4.1, locator not verified). -/
@[expose] def extractAndExpand (p : DHKEMParams q G) (dhBytes kemContext : List Byte) :
    List Byte :=
  let eaePrk := labeledExtract p.kdf p.suiteId [] HPKELabel.eaePrk.toBytes dhBytes
  (labeledExpand p.kdf p.suiteId eaePrk HPKELabel.sharedSecret.toBytes kemContext p.nSecret).get
    (labeledExpand_isSome_iff.mpr ⟨p.nSecret_lt, p.nSecret_le⟩)

/-- Every `extractAndExpand` output has exact length `p.nSecret`. -/
@[simp, scoped grind =] theorem extractAndExpand_length (p : DHKEMParams q G)
    (dhBytes kemContext : List Byte) :
    (p.extractAndExpand dhBytes kemContext).length = p.nSecret :=
  labeledExpand_length (Option.some_get _).symm

private theorem dh_pkOfSk_of_g_ne_zero [DecidableEq G] (p : DHKEMParams q G) (hg : p.g ≠ 0)
    (sk₁ sk₂ : (ZMod q)ˣ) :
    p.dh sk₁ (p.pkOfSk sk₂) = some (p.encodeShared ((sk₁ * sk₂) • p.g)) := by
  have hpk : sk₂ • p.g ≠ 0 := by simpa only [smul_zero] using (MulAction.injective sk₂).ne hg
  have hsh : sk₁ • (sk₂ • p.g) ≠ 0 := by
    simpa only [smul_zero] using (MulAction.injective sk₁).ne hpk
  simp only [dh, pkOfSk, p.decode_encode, hpk, hsh, or_self, ↓reduceIte, mul_smul]

/-- Base-mode `DHKEM.Encap(pkR)` parameterized by ephemeral scalar `skE : (ZMod q)ˣ`
(RFC 9180, Section 4.1, locator not verified). -/
@[expose] def encap [DecidableEq G] (p : DHKEMParams q G) (pkR : List Byte) (skE : (ZMod q)ˣ) :
    Option DHKEMEncapOutput :=
  (p.dh skE pkR).map fun dhBytes =>
    let enc := p.pkOfSk skE
    let kemContext := enc ++ pkR
    ⟨p.extractAndExpand dhBytes kemContext, enc⟩

/-- Base-mode `DHKEM.Decap(enc, skR)` (RFC 9180, Section 4.1, locator not verified). -/
@[expose] def decap [DecidableEq G] (p : DHKEMParams q G) (enc : List Byte) (skR : (ZMod q)ˣ) :
    Option (List Byte) :=
  (p.dh skR enc).map fun dhBytes =>
    let kemContext := enc ++ p.pkOfSk skR
    p.extractAndExpand dhBytes kemContext

/-- Auth-mode `DHKEM.AuthEncap(pkR, skS)` parameterized by ephemeral scalar `skE : (ZMod q)ˣ`
(RFC 9180, Section 4.1, locator not verified): computes `dh = DH(skE, pkR) || DH(skS, pkR)` and
`kem_context = enc || pkRm || pkSm`. -/
@[expose] def authEncap [DecidableEq G] (p : DHKEMParams q G) (pkR : List Byte)
    (skS skE : (ZMod q)ˣ) : Option DHKEMEncapOutput := do
  let dh1 ← p.dh skE pkR
  let dh2 ← p.dh skS pkR
  let enc := p.pkOfSk skE
  let pkSm := p.pkOfSk skS
  let kemContext := enc ++ pkR ++ pkSm
  return ⟨p.extractAndExpand (dh1 ++ dh2) kemContext, enc⟩

/-- Auth-mode `DHKEM.AuthDecap(enc, skR, pkS)` (RFC 9180, Section 4.1, locator not verified):
computes `dh = DH(skR, enc) || DH(skR, pkS)` and `kem_context = enc || pkRm || pkS`. -/
@[expose] def authDecap [DecidableEq G] (p : DHKEMParams q G) (enc : List Byte)
    (skR : (ZMod q)ˣ) (pkS : List Byte) : Option (List Byte) := do
  let dh1 ← p.dh skR enc
  let dh2 ← p.dh skR pkS
  let pkRm := p.pkOfSk skR
  let kemContext := enc ++ pkRm ++ pkS
  return p.extractAndExpand (dh1 ++ dh2) kemContext

end DHKEMParams

/-- **Base-mode `DHKEM` correctness (RFC 9180, Section 4.1, locator not verified):** for any nonzero
generator `p.g ≠ 0` and unit scalars `skR, skE : (ZMod q)ˣ`, `p.encap (p.pkOfSk skR) skE` succeeds
with some `out` and `p.decap out.enc skR` recovers `some out.sharedSecret`. -/
theorem dhkem_decap_encap {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) (skR skE : (ZMod q)ˣ) :
    ∃ out : DHKEMEncapOutput,
      p.encap (p.pkOfSk skR) skE = some out ∧
        p.decap out.enc skR = some out.sharedSecret := by
  refine ⟨⟨p.extractAndExpand (p.encodeShared ((skE * skR) • p.g))
      (p.pkOfSk skE ++ p.pkOfSk skR), p.pkOfSk skE⟩, ?_, ?_⟩
  · simp only [DHKEMParams.encap, DHKEMParams.dh_pkOfSk_of_g_ne_zero p hg skE skR, Option.map_some]
  · simp only [DHKEMParams.decap, DHKEMParams.dh_pkOfSk_of_g_ne_zero p hg skR skE, Option.map_some,
      mul_comm skR skE]

/-- **Auth-mode `DHKEM` correctness (RFC 9180, Section 4.1, locator not verified):** for any nonzero
generator `p.g ≠ 0` and unit scalars `skR, skS, skE : (ZMod q)ˣ`,
`p.authEncap (p.pkOfSk skR) skS skE` succeeds with some `out` and
`p.authDecap out.enc skR (p.pkOfSk skS)` recovers `some out.sharedSecret`. -/
theorem dhkem_authDecap_authEncap {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (p : DHKEMParams q G) (hg : p.g ≠ 0) (skR skS skE : (ZMod q)ˣ) :
    ∃ out : DHKEMEncapOutput,
      p.authEncap (p.pkOfSk skR) skS skE = some out ∧
        p.authDecap out.enc skR (p.pkOfSk skS) = some out.sharedSecret := by
  refine ⟨⟨p.extractAndExpand
      (p.encodeShared ((skE * skR) • p.g) ++ p.encodeShared ((skS * skR) • p.g))
      (p.pkOfSk skE ++ p.pkOfSk skR ++ p.pkOfSk skS), p.pkOfSk skE⟩, ?_, ?_⟩
  · simp only [DHKEMParams.authEncap, Option.bind_eq_bind, Option.pure_def,
      DHKEMParams.dh_pkOfSk_of_g_ne_zero p hg skE skR,
      DHKEMParams.dh_pkOfSk_of_g_ne_zero p hg skS skR, Option.bind_some]
  · simp only [DHKEMParams.authDecap, Option.bind_eq_bind, Option.pure_def,
      DHKEMParams.dh_pkOfSk_of_g_ne_zero p hg skR skE,
      DHKEMParams.dh_pkOfSk_of_g_ne_zero p hg skR skS, Option.bind_some,
      mul_comm skR skE, mul_comm skR skS]

/-! ### RFC 9180 Section 5 (locator not verified): Modes, KeySchedule, and Context -/

/-- RFC 9180 Section 5.1 (locator not verified) HPKE modes. -/
inductive HPKEMode where
  /-- Base mode (`0x00`). -/
  | modeBase
  /-- Pre-shared key mode (`0x01`). -/
  | modePSK
  /-- Asymmetric sender-authenticated mode (`0x02`). -/
  | modeAuth
  /-- Combined sender-authenticated and PSK mode (`0x03`). -/
  | modeAuthPSK
  deriving DecidableEq

/-- 1-byte mode identifier `I2OSP(mode, 1)` (RFC 9180, Table 1, locator not verified). -/
@[expose] def HPKEMode.toByte : HPKEMode → Byte
  | .modeBase => 0x00
  | .modePSK => 0x01
  | .modeAuth => 0x02
  | .modeAuthPSK => 0x03

/-- Distinct `HPKEMode` values map to distinct mode octets. -/
theorem HPKEMode.toByte_injective : Function.Injective HPKEMode.toByte := by
  intro m₁ m₂ h
  cases m₁ <;> cases m₂ <;> first | rfl | exact absurd h (by decide)

/-- `VerifyPSKInputs(mode, psk, psk_id)` (RFC 9180, Section 5.1, locator not verified): PSK modes
require both `psk` and `pskId` to be nonempty, while non-PSK modes require both to be empty. -/
@[expose] def verifyPSKInputs (mode : HPKEMode) (psk pskId : List Byte) : Bool :=
  let gotPsk := !psk.isEmpty
  let gotPskId := !pskId.isEmpty
  if gotPsk != gotPskId then false
  else match mode with
    | .modeBase | .modeAuth => !gotPsk
    | .modePSK | .modeAuthPSK => gotPsk

/-- RFC 9180 Section 5 (locator not verified) HPKE ciphersuite parameters combining KDF, AEAD
key/nonce lengths, and a deterministic nonce-based AEAD (`Cslib.Crypto.NonceCipher`). -/
structure HPKESuiteParams where
  /-- 16-bit KEM identifier `kem_id`. -/
  kemId : ℕ
  /-- `kemId` fits in 2 bytes. -/
  kemId_lt : kemId < 65536
  /-- 16-bit KDF identifier `kdf_id`. -/
  kdfId : ℕ
  /-- `kdfId` fits in 2 bytes. -/
  kdfId_lt : kdfId < 65536
  /-- 16-bit AEAD identifier `aead_id`. -/
  aeadId : ℕ
  /-- `aeadId` fits in 2 bytes. -/
  aeadId_lt : aeadId < 65536
  /-- HPKE-layer KDF (`KeySchedule`). -/
  kdf : KDF.ByteKDF
  /-- `kdf.digestLen` (`Nh`) fits in `I2OSP(Nh, 2)` for `exporter_secret`. -/
  nH_lt : kdf.digestLen < 65536
  /-- `kdf.digestLen` (`Nh`) lies within the selected KDF's expand bound `kdf.maxExpandLen`. -/
  nH_le : kdf.digestLen ≤ kdf.maxExpandLen
  /-- AEAD key length `Nk` in bytes. -/
  nK : ℕ
  /-- `nK` fits in `I2OSP(Nk, 2)`. -/
  nK_lt : nK < 65536
  /-- `nK` lies within the selected KDF's expand bound `kdf.maxExpandLen`. -/
  nK_le : nK ≤ kdf.maxExpandLen
  /-- AEAD nonce length `Nn` in bytes. -/
  nN : ℕ
  /-- `nN` fits in `I2OSP(Nn, 2)`. -/
  nN_lt : nN < 65536
  /-- `nN` lies within the selected KDF's expand bound `kdf.maxExpandLen`. -/
  nN_le : nN ≤ kdf.maxExpandLen
  /-- Deterministic nonce-based AEAD (`encrypt k pt aad nonce`, `decrypt k ct aad nonce`). -/
  aead : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)

/-- Unwrapped 10-byte HPKE ciphersuite identifier
`"HPKE" || I2OSP(kem_id, 2) || I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`. -/
@[expose] def HPKESuiteParams.suiteId (s : HPKESuiteParams) : List Byte :=
  (hpkeSuiteId s.kemId s.kdfId s.aeadId).get
    (hpkeSuiteId_isSome_iff.mpr ⟨s.kemId_lt, s.kdfId_lt, s.aeadId_lt⟩)

/-- Output `(key, base_nonce, exporter_secret)` of RFC 9180 `KeySchedule` (Section 5.1, locator not
verified). -/
structure KeyScheduleOutput where
  /-- AEAD symmetric key `key` of length `Nk`. -/
  key : List Byte
  /-- AEAD base nonce `base_nonce` of length `Nn`. -/
  baseNonce : List Byte
  /-- Exporter secret `exporter_secret` of length `Nh`. -/
  exporterSecret : List Byte
  deriving DecidableEq

/-- `key_schedule_context = concat(mode, psk_id_hash, info_hash)` (RFC 9180, Section 5.1, locator
not verified). -/
@[expose] def keyScheduleContext (suite : HPKESuiteParams) (mode : HPKEMode)
    (info pskId : List Byte) : List Byte :=
  let pskIdHash := labeledExtract suite.kdf suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId
  let infoHash := labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes info
  [mode.toByte] ++ pskIdHash ++ infoHash

/-- **`keyScheduleContext` injectivity:** equal `key_schedule_context` byte strings force identical
`HPKEMode`, identical `psk_id_hash`, and identical `info_hash`. -/
theorem keyScheduleContext_injective (suite : HPKESuiteParams) {m₁ m₂ : HPKEMode}
    {info₁ info₂ pskId₁ pskId₂ : List Byte}
    (h : keyScheduleContext suite m₁ info₁ pskId₁ = keyScheduleContext suite m₂ info₂ pskId₂) :
    m₁ = m₂ ∧
      labeledExtract suite.kdf suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId₁ =
        labeledExtract suite.kdf suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId₂ ∧
      labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes info₁ =
        labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes info₂ := by
  simp only [keyScheduleContext, List.cons_append, List.cons.injEq] at h
  obtain ⟨hm, hrest⟩ := h
  have hlen :
      (labeledExtract suite.kdf suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId₁).length =
      (labeledExtract suite.kdf suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId₂).length := by
    simp
  obtain ⟨hpsk, hinfo⟩ := List.append_inj hrest hlen
  exact ⟨HPKEMode.toByte_injective hm, hpsk, hinfo⟩

/-- Derive `(key, base_nonce, exporter_secret)` from `(mode, shared_secret, info, psk, psk_id)`
following RFC 9180 Section 5.1 (`KeySchedule`, locator not verified), returning `none` if
`verifyPSKInputs` rejects. -/
@[expose] def keySchedule (suite : HPKESuiteParams) (mode : HPKEMode)
    (sharedSecret info psk pskId : List Byte) : Option KeyScheduleOutput :=
  if verifyPSKInputs mode psk pskId then
    let ksContext := keyScheduleContext suite mode info pskId
    let secret := labeledExtract suite.kdf suite.suiteId sharedSecret HPKELabel.secret.toBytes psk
    let key := (labeledExpand suite.kdf suite.suiteId secret HPKELabel.key.toBytes ksContext
      suite.nK).get (labeledExpand_isSome_iff.mpr ⟨suite.nK_lt, suite.nK_le⟩)
    let baseNonce := (labeledExpand suite.kdf suite.suiteId secret HPKELabel.baseNonce.toBytes
      ksContext suite.nN).get (labeledExpand_isSome_iff.mpr ⟨suite.nN_lt, suite.nN_le⟩)
    let exporterSecret := (labeledExpand suite.kdf suite.suiteId secret HPKELabel.exp.toBytes
      ksContext suite.kdf.digestLen).get (labeledExpand_isSome_iff.mpr ⟨suite.nH_lt, suite.nH_le⟩)
    some ⟨key, baseNonce, exporterSecret⟩
  else
    none

/-- Exact output lengths of `keySchedule` when it succeeds. -/
theorem keySchedule_lengths {suite : HPKESuiteParams} {mode : HPKEMode}
    {sharedSecret info psk pskId : List Byte} {out : KeyScheduleOutput}
    (h : keySchedule suite mode sharedSecret info psk pskId = some out) :
    out.key.length = suite.nK ∧ out.baseNonce.length = suite.nN ∧
      out.exporterSecret.length = suite.kdf.digestLen := by
  simp only [keySchedule] at h
  split at h
  · cases h
    exact ⟨labeledExpand_length (Option.some_get _).symm,
      labeledExpand_length (Option.some_get _).symm,
      labeledExpand_length (Option.some_get _).symm⟩
  · cases h

/-- Stateful HPKE encryption/decryption context (RFC 9180, Section 5.2, locator not verified). -/
structure HPKEContext where
  /-- AEAD symmetric key `key`. -/
  key : List Byte
  /-- AEAD base nonce `base_nonce`. -/
  baseNonce : List Byte
  /-- Exporter secret `exporter_secret`. -/
  exporterSecret : List Byte
  /-- Monotonically incremented message sequence counter `seq`. -/
  seq : ℕ
  deriving DecidableEq

/-- Initialize an `HPKEContext` with `seq = 0` from a `KeyScheduleOutput`. -/
@[expose] def HPKEContext.ofKeySchedule (ks : KeyScheduleOutput) : HPKEContext :=
  ⟨ks.key, ks.baseNonce, ks.exporterSecret, 0⟩

/-- `ComputeNonce(seq) = xor(base_nonce, I2OSP(seq, Nn))` (RFC 9180, Section 5.2, locator not
verified), returning `none` when `2^(8 * nN) ≤ seq`. -/
@[expose] def computeNonce (nN : ℕ) (baseNonce : List Byte) (seq : ℕ) : Option (List Byte) :=
  (i2osp nN seq).map (xorBytes baseNonce)

/-- `computeNonce nN baseNonce seq` succeeds if and only if `seq < 2 ^ (8 * nN)`. -/
@[simp, scoped grind =] theorem computeNonce_isSome_iff {nN : ℕ} {baseNonce : List Byte}
    {seq : ℕ} :
    (computeNonce nN baseNonce seq).isSome ↔ seq < 2 ^ (8 * nN) := by
  simp only [computeNonce, Option.isSome_map, i2osp_isSome_iff]
  rw [show (256 : ℕ) ^ nN = 2 ^ (8 * nN) by rw [Nat.pow_mul]]

/-- At `seq = 0`, `computeNonce nN baseNonce 0 = some baseNonce` whenever
`baseNonce.length ≤ nN` (in particular, when `baseNonce.length = nN`). -/
theorem computeNonce_zero {nN : ℕ} {baseNonce : List Byte} (hlen : baseNonce.length ≤ nN) :
    computeNonce nN baseNonce 0 = some baseNonce := by
  have hos : ∀ k, os2ip (List.replicate k (0 : Byte)) = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  have hzero : i2osp nN 0 = some (List.replicate nN (0 : Byte)) := by
    simpa only [List.length_replicate, hos nN] using i2osp_os2ip (List.replicate nN (0 : Byte))
  have hxor : ∀ (bs : List Byte) (k : ℕ), bs.length ≤ k →
      xorBytes bs (List.replicate k (0 : Byte)) = bs := by
    intro bs
    induction bs with
    | nil => intro _ _; rfl
    | cons b bs ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [List.replicate_succ, ih k (by simpa using hk)]
  simp only [computeNonce, hzero, Option.map_some, Option.some.injEq]
  exact hxor baseNonce nN hlen

/-- **Strict nonce injectivity / zero nonce reuse (RFC 9180, Section 5.2, locator not verified):**
for any `baseNonce` with `nN ≤ baseNonce.length` (in particular, `baseNonce.length = nN`),
distinct sequence numbers `seq₁ ≠ seq₂` below `2 ^ (8 * nN)` produce strictly distinct nonces. -/
theorem computeNonce_injective {nN : ℕ} {baseNonce : List Byte} (hlen : nN ≤ baseNonce.length)
    {seq₁ seq₂ : ℕ} (h₁ : seq₁ < 2 ^ (8 * nN)) (h₂ : seq₂ < 2 ^ (8 * nN))
    (heq : computeNonce nN baseNonce seq₁ = computeNonce nN baseNonce seq₂) :
    seq₁ = seq₂ := by
  have hs₁ : (i2osp nN seq₁).isSome := by
    rw [i2osp_isSome_iff, show (256 : ℕ) ^ nN = 2 ^ (8 * nN) by rw [Nat.pow_mul]]
    exact h₁
  have hs₂ : (i2osp nN seq₂).isSome := by
    rw [i2osp_isSome_iff, show (256 : ℕ) ^ nN = 2 ^ (8 * nN) by rw [Nat.pow_mul]]
    exact h₂
  obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp hs₁
  obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp hs₂
  simp only [computeNonce, hb₁, hb₂, Option.map_some, Option.some.injEq] at heq
  have hcancel := congrArg (xorBytes baseNonce) heq
  rw [xorBytes_cancel_left (by rw [i2osp_length hb₁]; exact hlen),
    xorBytes_cancel_left (by rw [i2osp_length hb₂]; exact hlen)] at hcancel
  exact i2osp_injective hb₁ (hcancel ▸ hb₂)

/-- Multi-message context encryption `ContextS.Seal(aad, pt)` (RFC 9180, Section 5.2, locator not
verified): checks the sequence exhaustion bound `ctx.seq < 2 ^ (8 * suite.nN) - 1`, computes the
per-sequence nonce, seals with `suite.aead.encrypt`, and returns the ciphertext with the
incremented context. -/
@[expose] def HPKEContext.seal (suite : HPKESuiteParams) (ctx : HPKEContext)
    (aad pt : List Byte) : Option (List Byte × HPKEContext) :=
  if ctx.seq < 2 ^ (8 * suite.nN) - 1 then
    (computeNonce suite.nN ctx.baseNonce ctx.seq).map fun nonce =>
      (suite.aead.encrypt ctx.key pt aad nonce, { ctx with seq := ctx.seq + 1 })
  else
    none

/-- Multi-message context decryption `ContextR.Open(aad, ct)` (RFC 9180, Section 5.2, locator not
verified): checks the sequence exhaustion bound `ctx.seq < 2 ^ (8 * suite.nN) - 1`, computes the
per-sequence nonce, opens with `suite.aead.decrypt`, and advances `ctx.seq` on success. -/
@[expose] def HPKEContext.open (suite : HPKESuiteParams) (ctx : HPKEContext)
    (aad ct : List Byte) : Option (List Byte × HPKEContext) :=
  if ctx.seq < 2 ^ (8 * suite.nN) - 1 then do
    let nonce ← computeNonce suite.nN ctx.baseNonce ctx.seq
    let pt ← suite.aead.decrypt ctx.key ct aad nonce
    return (pt, { ctx with seq := ctx.seq + 1 })
  else
    none

/-- Once `ctx.seq` reaches the RFC 9180 message limit `2 ^ (8 * suite.nN) - 1`, `HPKEContext.seal`
rejects with `none`. -/
@[simp, scoped grind =] theorem hpkeContext_seal_exhausted (suite : HPKESuiteParams)
    (ctx : HPKEContext) (aad pt : List Byte) (h : 2 ^ (8 * suite.nN) - 1 ≤ ctx.seq) :
    ctx.seal suite aad pt = none := by
  simp [HPKEContext.seal, Nat.not_lt.mpr h]

/-- **Multi-message context decryption correctness (RFC 9180, Section 5.2, locator not verified):**
whenever `suite.aead.Correct` and `ctx.seq < 2 ^ (8 * suite.nN) - 1`, sealing returns
`some (ct, ctx')` and opening recovers `some (pt, ctx')` with the identical incremented context
`ctx'`. -/
theorem hpkeContext_open_seal (suite : HPKESuiteParams) (hAead : suite.aead.Correct)
    (ctx : HPKEContext) (aad pt : List Byte) (hseq : ctx.seq < 2 ^ (8 * suite.nN) - 1) :
    ∃ ct ctx',
      ctx.seal suite aad pt = some (ct, ctx') ∧
        ctx.open suite aad ct = some (pt, ctx') := by
  have hlt : ctx.seq < 2 ^ (8 * suite.nN) := Nat.lt_of_lt_of_le hseq (Nat.sub_le _ _)
  obtain ⟨nonce, hnonce⟩ := Option.isSome_iff_exists.mp
    ((computeNonce_isSome_iff (baseNonce := ctx.baseNonce)).mpr hlt)
  refine ⟨suite.aead.encrypt ctx.key pt aad nonce, { ctx with seq := ctx.seq + 1 }, ?_, ?_⟩
  · simp only [HPKEContext.seal, hseq, ↓reduceIte, hnonce, Option.map_some]
  · simp only [HPKEContext.open, hseq, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, hnonce,
      Option.bind_some, hAead ctx.key pt aad nonce]

/-! ### RFC 9180 Sections 5.1 & 6 (locator not verified): Setup and Single-Shot `Seal` / `Open` -/

/-- `SetupBaseS(pkR, info)` (RFC 9180, Section 5.1.1, locator not verified) parameterized by
ephemeral scalar `skE`. -/
@[expose] def setupBaseS {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (pkR info : List Byte) (skE : (ZMod q)ˣ) :
    Option (List Byte × HPKEContext) := do
  let out ← dhkem.encap pkR skE
  let ks ← keySchedule suite .modeBase out.sharedSecret info [] []
  return (out.enc, HPKEContext.ofKeySchedule ks)

/-- `SetupBaseR(enc, skR, info)` (RFC 9180, Section 5.1.1, locator not verified). -/
@[expose] def setupBaseR {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (enc : List Byte) (skR : (ZMod q)ˣ)
    (info : List Byte) : Option HPKEContext := do
  let ss ← dhkem.decap enc skR
  let ks ← keySchedule suite .modeBase ss info [] []
  return HPKEContext.ofKeySchedule ks

/-- Single-shot Base-mode `SealBase(pkR, info, aad, pt)` (RFC 9180, Section 6.1, locator not
verified). -/
@[expose] def sealBase {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (pkR info aad pt : List Byte)
    (skE : (ZMod q)ˣ) : Option (List Byte × List Byte) := do
  let (enc, ctx) ← setupBaseS dhkem suite pkR info skE
  let (ct, _) ← ctx.seal suite aad pt
  return (enc, ct)

/-- Single-shot Base-mode `OpenBase(enc, skR, info, aad, ct)` (RFC 9180, Section 6.1, locator not
verified). -/
@[expose] def openBase {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (enc : List Byte) (skR : (ZMod q)ˣ)
    (info aad ct : List Byte) : Option (List Byte) := do
  let ctx ← setupBaseR dhkem suite enc skR info
  let (pt, _) ← ctx.open suite aad ct
  return pt

/-- `SetupAuthS(pkR, info, skS)` (RFC 9180, Section 5.1.3, locator not verified) parameterized by
ephemeral scalar `skE`. -/
@[expose] def setupAuthS {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (pkR info : List Byte)
    (skS skE : (ZMod q)ˣ) : Option (List Byte × HPKEContext) := do
  let out ← dhkem.authEncap pkR skS skE
  let ks ← keySchedule suite .modeAuth out.sharedSecret info [] []
  return (out.enc, HPKEContext.ofKeySchedule ks)

/-- `SetupAuthR(enc, skR, info, pkS)` (RFC 9180, Section 5.1.3, locator not verified). -/
@[expose] def setupAuthR {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (enc : List Byte) (skR : (ZMod q)ˣ)
    (info pkS : List Byte) : Option HPKEContext := do
  let ss ← dhkem.authDecap enc skR pkS
  let ks ← keySchedule suite .modeAuth ss info [] []
  return HPKEContext.ofKeySchedule ks

/-- Single-shot Auth-mode `SealAuth(pkR, info, aad, pt, skS)` (RFC 9180, Section 6.2, locator not
verified). -/
@[expose] def sealAuth {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (pkR info aad pt : List Byte)
    (skS skE : (ZMod q)ˣ) : Option (List Byte × List Byte) := do
  let (enc, ctx) ← setupAuthS dhkem suite pkR info skS skE
  let (ct, _) ← ctx.seal suite aad pt
  return (enc, ct)

/-- Single-shot Auth-mode `OpenAuth(enc, skR, info, aad, ct, pkS)` (RFC 9180, Section 6.2, locator
not verified). -/
@[expose] def openAuth {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (enc : List Byte) (skR : (ZMod q)ˣ)
    (info aad ct pkS : List Byte) : Option (List Byte) := do
  let ctx ← setupAuthR dhkem suite enc skR info pkS
  let (pt, _) ← ctx.open suite aad ct
  return pt

private theorem zero_lt_seq_limit {nN : ℕ} (hnN : 0 < nN) : 0 < 2 ^ (8 * nN) - 1 := by
  have hpow : 2 ≤ 2 ^ (8 * nN) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (8 * nN) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **End-to-end Base-mode HPKE decryption correctness (RFC 9180, Section 6.1, locator not
verified):** whenever `dhkem.g ≠ 0`, `suite.aead.Correct`, and `0 < suite.nN`, `sealBase` succeeds
with `some (enc, ct)` and `openBase` recovers `some pt`. -/
theorem hpke_openBase_sealBase {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hnN : 0 < suite.nN)
    (skR skE : (ZMod q)ˣ) (info aad pt : List Byte) :
    ∃ enc ct,
      sealBase dhkem suite (dhkem.pkOfSk skR) info aad pt skE = some (enc, ct) ∧
        openBase dhkem suite enc skR info aad ct = some pt := by
  obtain ⟨out, henc, hdec⟩ := dhkem_decap_encap dhkem hg skR skE
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp
    (show (keySchedule suite .modeBase out.sharedSecret info [] []).isSome by
      simp [keySchedule, verifyPSKInputs])
  obtain ⟨ct, ctx', hseal, hopen⟩ := hpkeContext_open_seal suite hAead
    (HPKEContext.ofKeySchedule ks) aad pt (zero_lt_seq_limit hnN)
  refine ⟨out.enc, ct, ?_, ?_⟩
  · simp only [sealBase, setupBaseS, Option.bind_eq_bind, Option.pure_def, henc, hks, hseal,
      Option.bind_some]
  · simp only [openBase, setupBaseR, Option.bind_eq_bind, Option.pure_def, hdec, hks, hopen,
      Option.bind_some]

/-- **End-to-end Auth-mode HPKE decryption correctness (RFC 9180, Section 6.2, locator not
verified):** whenever `dhkem.g ≠ 0`, `suite.aead.Correct`, and `0 < suite.nN`, `sealAuth` succeeds
with `some (enc, ct)` and `openAuth` recovers `some pt`. -/
theorem hpke_openAuth_sealAuth {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hnN : 0 < suite.nN)
    (skR skS skE : (ZMod q)ˣ) (info aad pt : List Byte) :
    ∃ enc ct,
      sealAuth dhkem suite (dhkem.pkOfSk skR) info aad pt skS skE = some (enc, ct) ∧
        openAuth dhkem suite enc skR info aad ct (dhkem.pkOfSk skS) = some pt := by
  obtain ⟨out, henc, hdec⟩ := dhkem_authDecap_authEncap dhkem hg skR skS skE
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp
    (show (keySchedule suite .modeAuth out.sharedSecret info [] []).isSome by
      simp [keySchedule, verifyPSKInputs])
  obtain ⟨ct, ctx', hseal, hopen⟩ := hpkeContext_open_seal suite hAead
    (HPKEContext.ofKeySchedule ks) aad pt (zero_lt_seq_limit hnN)
  refine ⟨out.enc, ct, ?_, ?_⟩
  · simp only [sealAuth, setupAuthS, Option.bind_eq_bind, Option.pure_def, henc, hks, hseal,
      Option.bind_some]
  · simp only [openAuth, setupAuthR, Option.bind_eq_bind, Option.pure_def, hdec, hks, hopen,
      Option.bind_some]

/-! ### Concrete `ZMod 7` RFC 9180 boundary witness -/

private example :
    let toyKdf : KDF.ByteKDF :=
      { digestLen := 2
        extract := fun s i => [⟨(s.length + i.length) % 256, Nat.mod_lt _ (by decide)⟩, 0x42]
        expand := fun prk info L =>
          if L ≤ 255 * 2 then
            some (List.replicate L ⟨(prk.length + info.length) % 256, Nat.mod_lt _ (by decide)⟩)
          else none
        extract_length := fun _ _ => rfl
        expand_length := fun _ _ L => by
          split_ifs <;> simp }
    let pad (k n : List Byte) (len : ℕ) : List Byte :=
      List.replicate len ⟨(k.length + n.length) % 256, Nat.mod_lt _ (by decide)⟩
    let tag (k d n c : List Byte) : Byte :=
      ⟨(k.length + d.length + n.length + c.length) % 256, Nat.mod_lt _ (by decide)⟩
    let toyAead : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
      { encrypt := fun k m d n =>
          let body := xorBytes m (pad k n m.length)
          tag k d n body :: body
        decrypt := fun k c d n =>
          match c with
          | [] => none
          | t :: body => if t == tag k d n body then some (xorBytes body (pad k n body.length))
              else none }
    let dhkem : DHKEMParams 7 (ZMod 7) :=
      { kemId := 0x0020
        kemId_lt := by decide
        kdf := toyKdf
        nSecret := 2
        nSecret_lt := by decide
        nSecret_le := by decide
        g := (1 : ZMod 7)
        encode := fun x => [⟨x.val, by have := x.val_lt; omega⟩]
        decode := fun bs => match bs with
          | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
          | _ => none
        decode_encode := fun x => by simp [x.val_lt]
        encodeShared := fun x => [⟨x.val, by have := x.val_lt; omega⟩] }
    let suite : HPKESuiteParams :=
      { kemId := 0x0020, kemId_lt := by decide
        kdfId := 0x0001, kdfId_lt := by decide
        aeadId := 0x0001, aeadId_lt := by decide
        kdf := toyKdf, nH_lt := by decide, nH_le := by decide
        nK := 2, nK_lt := by decide, nK_le := by decide
        nN := 1, nN_lt := by decide, nN_le := by decide
        aead := toyAead }
    let skR : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let skS : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    let skE : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
    (∃ enc ct, sealBase dhkem suite (dhkem.pkOfSk skR) [0x01] [0x02] [0x0a, 0x0b] skE =
        some (enc, ct) ∧ openBase dhkem suite enc skR [0x01] [0x02] ct = some [0x0a, 0x0b]) ∧
    (∃ enc ct, sealAuth dhkem suite (dhkem.pkOfSk skR) [0x01] [0x02] [0x0a, 0x0b] skS skE =
        some (enc, ct) ∧ openAuth dhkem suite enc skR [0x01] [0x02] ct (dhkem.pkOfSk skS) =
        some [0x0a, 0x0b]) ∧
    computeNonce 1 [0xaa] 0 ≠ computeNonce 1 [0xaa] 1 ∧
    HPKEContext.seal suite ⟨[0x01, 0x02], [0xaa], [0x00, 0x00], 255⟩ [] [0x0a] = none ∧
    labeledExtractInput dhkem.suiteId HPKELabel.eaePrk.toBytes [0x01] ≠
      labeledExtractInput suite.suiteId HPKELabel.secret.toBytes [0x01] := by
  intro toyKdf pad tag toyAead dhkem suite skR skS skE
  have hAead : toyAead.Correct := by
    intro k m d n
    have hlen : (xorBytes m (pad k n m.length)).length = m.length := by
      simp [pad]
    simp only [toyAead, beq_self_eq_true, ↓reduceIte, hlen, Option.some.injEq]
    exact xorBytes_cancel_right (by simp [pad])
  have hg : dhkem.g ≠ 0 := by decide
  refine ⟨hpke_openBase_sealBase dhkem suite hg hAead (by decide) skR skE [0x01] [0x02]
      [0x0a, 0x0b],
    hpke_openAuth_sealAuth dhkem suite hg hAead (by decide) skR skS skE [0x01] [0x02]
      [0x0a, 0x0b],
    fun h => absurd (computeNonce_injective le_rfl (by decide) (by decide) h) (by decide),
    hpkeContext_seal_exhausted suite _ [] [0x0a] (by decide), ?_⟩
  intro h
  have hkem : (HPKESuiteTag.kem dhkem.kemId).toSuiteId = some dhkem.suiteId :=
    (Option.some_get _).symm
  have hhpke : (HPKESuiteTag.hpke suite.kemId suite.kdfId suite.aeadId).toSuiteId =
      some suite.suiteId := (Option.some_get _).symm
  have htag := (hpkeSuiteTag_append_inj hkem hhpke
    (by simpa only [labeledExtractInput, List.append_assoc, List.append_cancel_left_eq] using h)).1
  cases htag

end Cslib.Crypto.Protocols.HPKE
