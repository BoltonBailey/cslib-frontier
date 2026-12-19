/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Primitives.KDF.HKDF
public import CslibFrontier.Crypto.Protocols.HPKE.Spec
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat

/-!
# TLS Encrypted Client Hello (ECH, RFC 9849): Specification and Functional Correctness

This module formalizes the canonical byte-level wire formats, compression/padding algorithms,
HPKE Base-mode encapsulation, `accept_confirmation` derivation, and GREASE ECH payload synthesis
of IETF RFC 9849 (*TLS Encrypted Client Hello*, Rescorla, Oku, Sullivan, and Wood, March 2026)
over `List Cslib.Crypto.Byte`, stacking directly on `Cslib.Crypto.Protocols.HPKE`,
`Cslib.Crypto.Protocols.Handshake` (`TLS13Core`), `Cslib.Crypto.HKDF`, and `Cslib.Crypto.SHA2`:

1. **`ECHConfig` and HPKE `info` binding (RFC 9849, Sections 4, 4.2, 6.1, 7.1):**
   `HpkeSymmetricCipherSuite`, `HpkeKeyConfig`, `ECHConfigExtension`, `ECHConfigContents`,
   `ECHConfig`, exact wire encoders/parsers (`encodeECHConfig`, `parseECHConfig`) with round-trip
   injectivity (`parseECHConfig_encodeECHConfig`, `encodeECHConfig_injective`), and HPKE `info`
   binding `echHpkeInfo cfg = "tls ech" || 0x00 || ECHConfig` (`echHpkeInfo_injective`).
2. **Inner/outer `ClientHello`, padding, outer-extension compression, and `ClientHelloOuterAAD`
   (RFC 9849, Sections 5, 5.1, 5.2, 6.1.1, 6.1.3, 10.12.4, Appendix A):**
   `TLSExtension`, `ECHClientHelloType`, `ECHClientHelloPayload`, `TLSClientHelloBody`,
   the recommended padding scheme (`echTotalPaddingLen`) with exact 32-byte alignment
   (`echPaddedLength_dvd_32`) and SNI-length independence (`echPaddedLength_sni_independent`),
   linear-time `ech_outer_extensions` (`0xfd00`) decompression (`decompressOuterExtensions`) with
   sublist / anti-amplification guarantees (`decompressOuterExtensions_sublist`,
   `decompressOuterExtensions_rejects_ech`), zeroed-payload `ClientHelloOuterAAD` invariance
   (`clientHelloOuterAAD_replace_payload`), and end-to-end Base-mode HPKE seal/open correctness
   (`echOpen_echSeal_correct`, stacking directly on `HPKE.hpke_openBase_sealBase`).
3. **`accept_confirmation` and `hrr_accept_confirmation` (RFC 9849, Sections 6.1.4, 7.2, 7.2.1):**
   exact RFC 8446 Section 7.1 `hkdfLabel` / `hkdfExpandLabel`, 8-byte tail zeroing and overwriting
   of `ServerHello.random` (`zeroServerRandomTail`, `overwriteServerRandomTail`),
   `computeAcceptConfirmation`, `computeHrrAcceptConfirmation`, SHA-256 / HKDF-SHA-256 executable
   instantiations (`computeAcceptConfirmationSHA256`, `computeHrrAcceptConfirmationSHA256`),
   honest verification soundness (`verifyAcceptConfirmation_honest`), and label domain separation
   (`echAcceptConfLabel_ne_hrrLabel`).
4. **GREASE ECH payload synthesis (RFC 9849, Sections 6.2.1 and 10.10.4):**
   `greaseECHExtension` and exact wire-length parity with real ECH extensions
   (`greaseECHExtension_length_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.echVersion`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOuterExtensionsType`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echInfoPrefix`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echAcceptConfLabel`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echHrrAcceptConfLabel`: RFC 9849 constants and labels.
* `Cslib.Crypto.Protocols.Handshake.ECH.HpkeSymmetricCipherSuite`,
  `Cslib.Crypto.Protocols.Handshake.ECH.HpkeKeyConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHConfigExtension`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHConfigContents`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.encodeECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echHpkeInfo`: RFC 9849 Section 4 configuration wire codec
  and Section 6.1 HPKE `info` binding.
* `Cslib.Crypto.Protocols.Handshake.ECH.TLSExtension`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHClientHelloType`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHClientHelloPayload`,
  `Cslib.Crypto.Protocols.Handshake.ECH.TLSClientHelloBody`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echNamePaddingLen`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echBlockRoundPadLen`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echTotalPaddingLen`,
  `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions`,
  `Cslib.Crypto.Protocols.Handshake.ECH.encodeEncodedClientHelloInner`,
  `Cslib.Crypto.Protocols.Handshake.ECH.reconstructClientHelloInner`,
  `Cslib.Crypto.Protocols.Handshake.ECH.clientHelloOuterAAD`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echSealClientHello`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOpenClientHello`: RFC 9849 Sections 5–7 ClientHello
  encoding, padding, compression, AAD authentication, and HPKE sealing/opening.
* `Cslib.Crypto.Protocols.Handshake.ECH.hkdfLabel`,
  `Cslib.Crypto.Protocols.Handshake.ECH.hkdfExpandLabel`,
  `Cslib.Crypto.Protocols.Handshake.ECH.zeroServerRandomTail`,
  `Cslib.Crypto.Protocols.Handshake.ECH.overwriteServerRandomTail`,
  `Cslib.Crypto.Protocols.Handshake.ECH.computeAcceptConfirmation`,
  `Cslib.Crypto.Protocols.Handshake.ECH.computeHrrAcceptConfirmation`,
  `Cslib.Crypto.Protocols.Handshake.ECH.computeAcceptConfirmationSHA256`,
  `Cslib.Crypto.Protocols.Handshake.ECH.verifyAcceptConfirmation`: RFC 9849 Sections 6.1.4 and 7.2
  confirmation derivation and verification.
* `Cslib.Crypto.Protocols.Handshake.ECH.greaseECHExtension`: RFC 9849 Section 6.2.1 GREASE ECH
  extension constructor.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfig_encodeECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.encodeECHConfig_injective`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echHpkeInfo_injective`: `ECHConfig` wire round trip and
  HPKE `info` binding injectivity.
* `Cslib.Crypto.Protocols.Handshake.ECH.echPaddedLength_dvd_32`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echPaddedLength_sni_independent`: 32-byte alignment and
  SNI-length independence of RFC 9849 Section 6.1.3 padding.
* `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions_sublist`,
  `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions_length_le`,
  `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions_rejects_ech`: anti-amplification
  and security invariants of RFC 9849 Appendix A outer-extension decompression.
* `Cslib.Crypto.Protocols.Handshake.ECH.reconstructClientHelloInner_encode`,
  `Cslib.Crypto.Protocols.Handshake.ECH.clientHelloOuterAAD_replace_payload`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOpen_echSeal_correct`: end-to-end byte-level ECH
  encryption/decryption and inner-ClientHello reconstruction correctness.
* `Cslib.Crypto.Protocols.Handshake.ECH.computeAcceptConfirmation_length`,
  `Cslib.Crypto.Protocols.Handshake.ECH.verifyAcceptConfirmation_honest`,
  `Cslib.Crypto.Protocols.Handshake.ECH.hkdfLabel_injective`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echAcceptConfLabel_ne_hrrLabel`: exact 8-byte confirmation
  length, honest verification soundness, and `HkdfLabel` domain separation.
* `Cslib.Crypto.Protocols.Handshake.ECH.greaseECHExtension_length_eq`: exact wire-length parity
  between real ECH and GREASE ECH outer extensions.

## References

* E. Rescorla, K. Oku, N. Sullivan, and C. A. Wood, *TLS Encrypted Client Hello*, IETF RFC 9849,
  March 2026, Sections 4, 4.2, 5, 5.1, 5.2, 6.1, 6.1.1, 6.1.3, 6.1.4, 6.2.1, 7.1, 7.2, 7.2.1,
  10.10.4, 10.12.4, 11.1, and Appendix A.
* E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, IETF RFC 8446, August
  2018, Sections 4.1.2, 4.2, 4.4.1, and 7.1 (locator not verified).
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 4–6 (locator not verified).
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2--2.3.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.ECH

open Cslib.Crypto
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.OPRF.RFC9497

/-! ### 1. RFC 9849 Constants, Labels, and Framing Helpers -/

/-- RFC 9849 Sections 4 and 11.1 `encrypted_client_hello` extension type and ECH version
(`0xfe0d`). -/
@[expose] def echVersion : ℕ := 0xfe0d

/-- RFC 9849 Sections 5.1 and 11.1 `ech_outer_extensions` extension type (`0xfd00`). -/
@[expose] def echOuterExtensionsType : ℕ := 0xfd00

/-- RFC 9849 Sections 6.1 and 7.1 HPKE `info` domain-separation prefix `"tls ech" || 0x00`. -/
@[expose] def echInfoPrefix : List Byte :=
  asciiBytes "tls ech" ++ [0x00]

/-- RFC 9849 Section 7.2 `accept_confirmation` label `"ech accept confirmation"`. -/
@[expose] def echAcceptConfLabel : List Byte :=
  asciiBytes "ech accept confirmation"

/-- RFC 9849 Section 7.2.1 `hrr_accept_confirmation` label `"hrr ech accept confirmation"`. -/
@[expose] def echHrrAcceptConfLabel : List Byte :=
  asciiBytes "hrr ech accept confirmation"

/-- RFC 8446 Section 7.1 `HkdfLabel` prefix `"tls13 "`. -/
@[expose] def tls13LabelPrefix : List Byte :=
  asciiBytes "tls13 "

/-- Encode a 1-byte length-prefixed TLS opaque vector `opaque v<0..255>`. -/
@[expose] def frameOpaque1 (bs : List Byte) : Option (List Byte) :=
  if h : bs.length < 256 then some (⟨bs.length, h⟩ :: bs) else none

/-- Parse one 1-byte length-prefixed TLS opaque vector from the front of `stream`. -/
@[expose] def parseOpaque1 : List Byte → Option (List Byte × List Byte)
  | b :: tail =>
      if b.val ≤ tail.length then some (tail.take b.val, tail.drop b.val) else none
  | [] => none

private theorem parseOpaque1_append {bs framed : List Byte}
    (h : frameOpaque1 bs = some framed) (rest : List Byte) :
    parseOpaque1 (framed ++ rest) = some (bs, rest) := by
  simp only [frameOpaque1] at h
  split at h
  · next hlt =>
    cases h
    have hle : bs.length ≤ (bs ++ rest).length := by simp
    simp only [List.cons_append, parseOpaque1, hle, ↓reduceIte, List.take_left, List.drop_left]
  · cases h

/-- Parse one 2-byte big-endian unsigned integer from the front of `stream`. -/
@[expose] def parseUint16 : List Byte → Option (ℕ × List Byte)
  | b₀ :: b₁ :: tail => some (os2ip [b₀, b₁], tail)
  | _ => none

private theorem parseUint16_append {n : ℕ} {bs : List Byte}
    (h : i2osp 2 n = some bs) (rest : List Byte) :
    parseUint16 (bs ++ rest) = some (n, rest) := by
  have hlen : bs.length = 2 := i2osp_length h
  match bs, hlen, h with
  | [b₀, b₁], _, h =>
    simp only [List.cons_append, List.nil_append, parseUint16, os2ip_i2osp h]

/-- Encode a list of items by concatenating their individual encodings in order. -/
@[expose] def encodeListWith {α : Type*} (enc : α → Option (List Byte)) :
    List α → Option (List Byte)
  | [] => some []
  | x :: xs => do
      let bx ← enc x
      let bxs ← encodeListWith enc xs
      return bx ++ bxs

/-- Repeatedly parse items from `stream` using a strictly-consuming parser until empty. -/
@[expose] def parseListAux {α : Type*} (parseOne : List Byte → Option (α × List Byte)) :
    ℕ → List Byte → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs => do
      let (x, rest) ← parseOne bs
      let xs ← parseListAux parseOne fuel rest
      return x :: xs

private theorem parseListAux_encodeListWith {α : Type*}
    (enc : α → Option (List Byte)) (parseOne : List Byte → Option (α × List Byte))
    (hstep : ∀ x bx rest, enc x = some bx → parseOne (bx ++ rest) = some (x, rest))
    (hpos : ∀ x bx, enc x = some bx → 0 < bx.length)
    {xs : List α} {bs : List Byte} (h : encodeListWith enc xs = some bs)
    {fuel : ℕ} (hfuel : bs.length ≤ fuel) :
    parseListAux parseOne fuel bs = some xs := by
  induction xs generalizing bs fuel with
  | nil =>
    cases h
    cases fuel <;> rfl
  | cons x xs ih =>
    simp only [encodeListWith, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨bx, hbx, bxs, hbxs, rfl⟩ := h
    have hbxPos : 0 < bx.length := hpos x bx hbx
    cases hne : bx ++ bxs with
    | nil =>
      have := congrArg List.length hne
      simp only [List.length_append, List.length_nil] at this
      omega
    | cons hd tl =>
      cases fuel with
      | zero =>
        simp only [List.length_append] at hfuel
        omega
      | succ f =>
        have hparse : parseOne (hd :: tl) = some (x, bxs) := by
          rw [← hne]
          exact hstep x bx bxs hbx
        have hf : bxs.length ≤ f := by
          simp only [List.length_append] at hfuel
          omega
        simp only [parseListAux, Option.bind_eq_bind, Option.pure_def, hparse, Option.bind_some,
          ih hbxs hf]

/-! ### 2. `ECHConfig`, `ECHConfigContents`, and HPKE `info` Binding (RFC 9849 §4, §6.1) -/

/-- RFC 9849 Section 4 `HpkeSymmetricCipherSuite` pairing a 16-bit `kdf_id` and `aead_id`. -/
structure HpkeSymmetricCipherSuite where
  /-- 16-bit HPKE KDF identifier (`HpkeKdfId`). -/
  kdfId : ℕ
  /-- 16-bit HPKE AEAD identifier (`HpkeAeadId`). -/
  aeadId : ℕ
  deriving DecidableEq, Repr

/-- Serialize `HpkeSymmetricCipherSuite` as `I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`. -/
@[expose] def encodeCipherSuite (cs : HpkeSymmetricCipherSuite) : Option (List Byte) := do
  let k ← i2osp 2 cs.kdfId
  let a ← i2osp 2 cs.aeadId
  return k ++ a

/-- Parse one 4-byte `HpkeSymmetricCipherSuite` from the front of `stream`. -/
@[expose] def parseCipherSuite (stream : List Byte) :
    Option (HpkeSymmetricCipherSuite × List Byte) := do
  let (k, r₁) ← parseUint16 stream
  let (a, r₂) ← parseUint16 r₁
  return (⟨k, a⟩, r₂)

private theorem parseCipherSuite_append {cs : HpkeSymmetricCipherSuite} {bs : List Byte}
    (h : encodeCipherSuite cs = some bs) (rest : List Byte) :
    parseCipherSuite (bs ++ rest) = some (cs, rest) := by
  simp only [encodeCipherSuite, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨k, hk, a, ha, rfl⟩ := h
  simp only [parseCipherSuite, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hk, parseUint16_append ha, Option.bind_some]

private theorem encodeCipherSuite_length {cs : HpkeSymmetricCipherSuite} {bs : List Byte}
    (h : encodeCipherSuite cs = some bs) : bs.length = 4 := by
  simp only [encodeCipherSuite, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨k, hk, a, ha, rfl⟩ := h
  rw [List.length_append, i2osp_length hk, i2osp_length ha]

/-- RFC 9849 Section 4 `HpkeKeyConfig` carrying the client-facing server's HPKE public key,
1-byte `config_id`, 16-bit `kem_id`, and non-empty list of supported symmetric cipher suites. -/
structure HpkeKeyConfig where
  /-- One-byte configuration identifier `config_id`. -/
  configId : Byte
  /-- 16-bit HPKE KEM identifier `kem_id`. -/
  kemId : ℕ
  /-- Serialized HPKE public key (`opaque public_key<1..2^16-1>`). -/
  publicKey : List Byte
  /-- Non-empty list of supported `(kdf_id, aead_id)` pairs (`cipher_suites<4..2^16-4>`). -/
  cipherSuites : List HpkeSymmetricCipherSuite
  deriving DecidableEq, Repr

/-- Serialize `HpkeKeyConfig` per RFC 9849 Section 4, enforcing `1 ≤ publicKey.length < 65536`
and `4 ≤ 4 * cipherSuites.length ≤ 65532`. -/
@[expose] def encodeHpkeKeyConfig (kc : HpkeKeyConfig) : Option (List Byte) := do
  if kc.publicKey.isEmpty || kc.cipherSuites.isEmpty then none
  else
    let kem ← i2osp 2 kc.kemId
    let pk ← Wire.lenPrefixed kc.publicKey
    let csRaw ← encodeListWith encodeCipherSuite kc.cipherSuites
    if 65532 < csRaw.length then none
    else
      let csFramed ← Wire.lenPrefixed csRaw
      return kc.configId :: (kem ++ pk ++ csFramed)

/-- Parse one `HpkeKeyConfig` from the front of `stream`. -/
@[expose] def parseHpkeKeyConfig : List Byte → Option (HpkeKeyConfig × List Byte)
  | cid :: tail => do
      let (kemId, r₁) ← parseUint16 tail
      let (pk, r₂) ← Wire.parseLenPrefixed r₁
      let (csRaw, r₃) ← Wire.parseLenPrefixed r₂
      if pk.isEmpty || csRaw.isEmpty || 65532 < csRaw.length then none
      else
        let suites ← parseListAux parseCipherSuite csRaw.length csRaw
        return (⟨cid, kemId, pk, suites⟩, r₃)
  | [] => none

private theorem parseHpkeKeyConfig_append {kc : HpkeKeyConfig} {bs : List Byte}
    (h : encodeHpkeKeyConfig kc = some bs) (rest : List Byte) :
    parseHpkeKeyConfig (bs ++ rest) = some (kc, rest) := by
  simp only [encodeHpkeKeyConfig] at h
  split at h
  · cases h
  · next hne =>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨kem, hkem, pk, hpk, csRaw, hcsRaw, hcs⟩ := h
    split at hcs
    · cases hcs
    · next hcsLe =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hcs
      obtain ⟨csFramed, hcsFramed, rfl⟩ := hcs
      have hpkNe : kc.publicKey.isEmpty = false :=
        (by simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true] using hne :
          kc.publicKey.isEmpty = false ∧ kc.cipherSuites.isEmpty = false).1
      have hcsNonEmpty : csRaw.isEmpty = false := by
        cases hlist : kc.cipherSuites with
        | nil => simp [hlist] at hne
        | cons s ss =>
          rw [hlist] at hcsRaw
          simp only [encodeListWith, Option.bind_eq_bind, Option.pure_def,
            Option.bind_eq_some_iff, Option.some.injEq] at hcsRaw
          obtain ⟨bs₁, hbs₁, _, _, rfl⟩ := hcsRaw
          have hlen := encodeCipherSuite_length hbs₁
          cases bs₁ with
          | nil => simp at hlen
          | cons _ _ => rfl
      have hparseSuites : parseListAux parseCipherSuite csRaw.length csRaw =
          some kc.cipherSuites :=
        parseListAux_encodeListWith encodeCipherSuite parseCipherSuite
          (fun _ _ _ hx => parseCipherSuite_append hx _)
          (fun _ _ hx => by rw [encodeCipherSuite_length hx]; decide) hcsRaw le_rfl
      simp only [List.cons_append, List.append_assoc, parseHpkeKeyConfig, Option.bind_eq_bind,
        Option.pure_def, parseUint16_append hkem, Wire.parseLenPrefixed_append hpk,
        Wire.parseLenPrefixed_append hcsFramed, Option.bind_some, hpkNe, hcsNonEmpty,
        hcsLe, Bool.or_self, decide_false, Bool.false_eq_true, ↓reduceIte, hparseSuites]

/-- RFC 9849 Sections 4 and 4.2 `ECHConfigExtension` (`uint16 type; opaque data<0..2^16-1>`). -/
structure ECHConfigExtension where
  /-- 16-bit ECH configuration extension type (`ECHConfigExtensionType`). -/
  extType : ℕ
  /-- Opaque extension payload (`data<0..2^16-1>`). -/
  data : List Byte
  deriving DecidableEq, Repr

/-- RFC 9849 Section 4.2 mandatory extension bit: high-order bit of the 16-bit type is set
(`0x8000 ≤ extType`). -/
@[expose] def ECHConfigExtension.isMandatory (e : ECHConfigExtension) : Bool :=
  decide (0x8000 ≤ e.extType)

/-- Unfolding equation for `ECHConfigExtension.isMandatory`. -/
@[simp, scoped grind =] theorem ECHConfigExtension.isMandatory_eq_true_iff
    (e : ECHConfigExtension) : e.isMandatory = true ↔ 0x8000 ≤ e.extType := by
  simp [ECHConfigExtension.isMandatory]

/-- Serialize one `ECHConfigExtension` as `I2OSP(type, 2) || len2(data)`. -/
@[expose] def encodeECHConfigExtension (e : ECHConfigExtension) : Option (List Byte) := do
  let ty ← i2osp 2 e.extType
  let d ← Wire.lenPrefixed e.data
  return ty ++ d

/-- Parse one `ECHConfigExtension` from the front of `stream`. -/
@[expose] def parseECHConfigExtension (stream : List Byte) :
    Option (ECHConfigExtension × List Byte) := do
  let (ty, r₁) ← parseUint16 stream
  let (d, r₂) ← Wire.parseLenPrefixed r₁
  return (⟨ty, d⟩, r₂)

private theorem parseECHConfigExtension_append {e : ECHConfigExtension} {bs : List Byte}
    (h : encodeECHConfigExtension e = some bs) (rest : List Byte) :
    parseECHConfigExtension (bs ++ rest) = some (e, rest) := by
  simp only [encodeECHConfigExtension, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ty, hty, d, hd, rfl⟩ := h
  simp only [parseECHConfigExtension, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hty, Wire.parseLenPrefixed_append hd, Option.bind_some]

private theorem encodeECHConfigExtension_length_pos {e : ECHConfigExtension} {bs : List Byte}
    (h : encodeECHConfigExtension e = some bs) : 0 < bs.length := by
  simp only [encodeECHConfigExtension, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ty, hty, _, _, rfl⟩ := h
  rw [List.length_append, i2osp_length hty]
  omega

/-- RFC 9849 Section 4 `ECHConfigContents` body. -/
structure ECHConfigContents where
  /-- HPKE key configuration (`key_config`). -/
  keyConfig : HpkeKeyConfig
  /-- Maximum backend server name length hint used for padding (`maximum_name_length`). -/
  maximumNameLength : Byte
  /-- Client-facing server DNS name (`opaque public_name<1..255>`). -/
  publicName : List Byte
  /-- Configuration extensions (`ECHConfigExtension extensions<0..2^16-1>`). -/
  extensions : List ECHConfigExtension
  deriving DecidableEq, Repr

/-- Serialize `ECHConfigContents` per RFC 9849 Section 4, enforcing `1 ≤ publicName.length ≤ 255`
and `< 65536` serialized extension bytes. -/
@[expose] def encodeECHConfigContents (c : ECHConfigContents) : Option (List Byte) := do
  if c.publicName.isEmpty then none
  else
    let kc ← encodeHpkeKeyConfig c.keyConfig
    let pn ← frameOpaque1 c.publicName
    let extsRaw ← encodeListWith encodeECHConfigExtension c.extensions
    let extsFramed ← Wire.lenPrefixed extsRaw
    return kc ++ [c.maximumNameLength] ++ pn ++ extsFramed

/-- Parse `ECHConfigContents` consuming the entire `stream`. -/
@[expose] def parseECHConfigContents (stream : List Byte) : Option ECHConfigContents := do
  let (kc, r₁) ← parseHpkeKeyConfig stream
  match r₁ with
  | [] => none
  | maxLen :: r₂ =>
    let (pn, r₃) ← parseOpaque1 r₂
    if pn.isEmpty then none
    else
      let (extsRaw, rem) ← Wire.parseLenPrefixed r₃
      if rem.isEmpty then
        let exts ← parseListAux parseECHConfigExtension extsRaw.length extsRaw
        return ⟨kc, maxLen, pn, exts⟩
      else none

/-- `parseECHConfigContents` left-inverts `encodeECHConfigContents`. -/
theorem parseECHConfigContents_encode {c : ECHConfigContents} {bs : List Byte}
    (h : encodeECHConfigContents c = some bs) :
    parseECHConfigContents bs = some c := by
  simp only [encodeECHConfigContents] at h
  split at h
  · cases h
  · next hpnNe =>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨kc, hkc, pn, hpn, extsRaw, hextsRaw, extsFramed, hextsFramed, rfl⟩ := h
    have hparseExts := parseListAux_encodeListWith encodeECHConfigExtension parseECHConfigExtension
      (fun _ _ _ hx => parseECHConfigExtension_append hx _)
      (fun _ _ hx => encodeECHConfigExtension_length_pos hx) hextsRaw le_rfl
    have hpnFalse : c.publicName.isEmpty = false := Bool.eq_false_iff.mpr hpnNe
    have hcat : kc ++ [c.maximumNameLength] ++ pn ++ extsFramed =
        kc ++ (c.maximumNameLength :: (pn ++ extsFramed)) := by simp [List.append_assoc]
    have h1 := parseHpkeKeyConfig_append hkc (c.maximumNameLength :: (pn ++ extsFramed))
    have h2 := parseOpaque1_append hpn extsFramed
    have h3 := Wire.parseLenPrefixed_append hextsFramed []
    simp only [List.append_nil] at h3
    rw [hcat]
    simp only [parseECHConfigContents, Option.bind_eq_bind, Option.pure_def, h1, h2, h3,
      Option.bind_some, hpnFalse, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, hparseExts]

/-- RFC 9849 Section 4 `ECHConfig` envelope (`version`, `length`, `contents`). -/
structure ECHConfig where
  /-- 16-bit ECH version (`0xfe0d` for RFC 9849). -/
  version : ℕ
  /-- Version-specific configuration contents. -/
  contents : ECHConfigContents
  deriving DecidableEq, Repr

/-- Serialize `ECHConfig` as `I2OSP(version, 2) || len2(encodeECHConfigContents contents)`
(RFC 9849 Section 4). -/
@[expose] def encodeECHConfig (cfg : ECHConfig) : Option (List Byte) := do
  let ver ← i2osp 2 cfg.version
  let body ← encodeECHConfigContents cfg.contents
  let framed ← Wire.lenPrefixed body
  return ver ++ framed

/-- Parse one `ECHConfig` from the front of `stream`, returning `(cfg, rest)`. -/
@[expose] def parseECHConfig (stream : List Byte) : Option (ECHConfig × List Byte) := do
  let (ver, r₁) ← parseUint16 stream
  let (body, r₂) ← Wire.parseLenPrefixed r₁
  let contents ← parseECHConfigContents body
  return (⟨ver, contents⟩, r₂)

/-- Exact prefix-free round trip for `ECHConfig` serialization (RFC 9849 Section 4). -/
theorem parseECHConfig_encodeECHConfig {cfg : ECHConfig} {bs : List Byte}
    (h : encodeECHConfig cfg = some bs) (rest : List Byte) :
    parseECHConfig (bs ++ rest) = some (cfg, rest) := by
  simp only [encodeECHConfig, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ver, hver, body, hbody, framed, hframed, rfl⟩ := h
  simp only [parseECHConfig, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hver, Wire.parseLenPrefixed_append hframed,
    parseECHConfigContents_encode hbody, Option.bind_some]

/-- `encodeECHConfig` is injective on all successfully serialized configurations. -/
theorem encodeECHConfig_injective {c₁ c₂ : ECHConfig} {bs : List Byte}
    (h₁ : encodeECHConfig c₁ = some bs) (h₂ : encodeECHConfig c₂ = some bs) :
    c₁ = c₂ := by
  have hp₁ := parseECHConfig_encodeECHConfig h₁ []
  have hp₂ := parseECHConfig_encodeECHConfig h₂ []
  rw [hp₁] at hp₂
  exact (Prod.mk.inj (Option.some.inj hp₂)).1

/-- RFC 9849 Sections 6.1 and 7.1 HPKE `info` input `"tls ech" || 0x00 || ECHConfig`. -/
@[expose] def echHpkeInfo (cfg : ECHConfig) : Option (List Byte) :=
  (encodeECHConfig cfg).map (echInfoPrefix ++ ·)

/-- Distinct `ECHConfig`s bind to distinct HPKE `info` octet strings. -/
theorem echHpkeInfo_injective {c₁ c₂ : ECHConfig} {info : List Byte}
    (h₁ : echHpkeInfo c₁ = some info) (h₂ : echHpkeInfo c₂ = some info) :
    c₁ = c₂ := by
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  have hbytes : b₁ = b₂ := List.append_cancel_left heq.symm
  exact encodeECHConfig_injective hb₁ (hbytes ▸ hb₂)

/-! ### 3. TLS Extensions, `ECHClientHello`, and `TLSClientHelloBody` (RFC 9849 §5) -/

/-- RFC 8446 Section 4.2 TLS extension (`uint16 extension_type; opaque extension_data<0..2^16-1>`).
-/
structure TLSExtension where
  /-- 16-bit TLS `ExtensionType`. -/
  extType : ℕ
  /-- Opaque extension payload bytes (`<0..2^16-1>`). -/
  data : List Byte
  deriving DecidableEq, Repr

/-- Serialize one `TLSExtension` as `I2OSP(extType, 2) || len2(data)`. -/
@[expose] def encodeTLSExtension (e : TLSExtension) : Option (List Byte) := do
  let ty ← i2osp 2 e.extType
  let d ← Wire.lenPrefixed e.data
  return ty ++ d

/-- Parse one `TLSExtension` from the front of `stream`. -/
@[expose] def parseTLSExtension (stream : List Byte) : Option (TLSExtension × List Byte) := do
  let (ty, r₁) ← parseUint16 stream
  let (d, r₂) ← Wire.parseLenPrefixed r₁
  return (⟨ty, d⟩, r₂)

private theorem parseTLSExtension_append {e : TLSExtension} {bs : List Byte}
    (h : encodeTLSExtension e = some bs) (rest : List Byte) :
    parseTLSExtension (bs ++ rest) = some (e, rest) := by
  simp only [encodeTLSExtension, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ty, hty, d, hd, rfl⟩ := h
  simp only [parseTLSExtension, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hty, Wire.parseLenPrefixed_append hd, Option.bind_some]

private theorem encodeTLSExtension_length {e : TLSExtension} {bs : List Byte}
    (h : encodeTLSExtension e = some bs) : bs.length = 4 + e.data.length := by
  simp only [encodeTLSExtension, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ty, hty, d, hd, rfl⟩ := h
  rw [List.length_append, i2osp_length hty, Wire.lenPrefixed_length hd]
  omega

/-- RFC 9849 Section 5 `ECHClientHelloType` (`outer(0)`, `inner(1)`). -/
inductive ECHClientHelloType where
  /-- Outer `ClientHello` carrying encrypted inner payload (`0x00`). -/
  | outer
  /-- Inner `ClientHello` marker with empty body (`0x01`). -/
  | inner
  deriving DecidableEq, Repr

/-- Wire byte of `ECHClientHelloType`. -/
@[expose] def ECHClientHelloType.toByte : ECHClientHelloType → Byte
  | .outer => 0x00
  | .inner => 0x01

/-- RFC 9849 Section 5 `ECHClientHello` extension payload. -/
inductive ECHClientHelloPayload where
  /-- Outer ECH payload carrying chosen suite, `config_id`, `enc`, and encrypted `payload`. -/
  | outer (cipherSuite : HpkeSymmetricCipherSuite) (configId : Byte)
      (enc : List Byte) (payload : List Byte)
  /-- Inner ECH marker (`type = inner`, empty remainder). -/
  | inner
  deriving DecidableEq, Repr

/-- Serialize `ECHClientHelloPayload` per RFC 9849 Section 5 (`payload` must be non-empty for
`outer`). -/
@[expose] def encodeECHClientHello : ECHClientHelloPayload → Option (List Byte)
  | .inner => some [ECHClientHelloType.inner.toByte]
  | .outer cs cid enc payload =>
      if payload.isEmpty then none
      else do
        let csBytes ← encodeCipherSuite cs
        let encFramed ← Wire.lenPrefixed enc
        let payFramed ← Wire.lenPrefixed payload
        return ECHClientHelloType.outer.toByte :: (csBytes ++ [cid] ++ encFramed ++ payFramed)

/-- Parse `ECHClientHelloPayload` consuming the entire extension payload bytes. -/
@[expose] def parseECHClientHello : List Byte → Option ECHClientHelloPayload
  | [0x01] => some .inner
  | 0x00 :: tail => do
      let (cs, r₁) ← parseCipherSuite tail
      match r₁ with
      | [] => none
      | cid :: r₂ =>
        let (enc, r₃) ← Wire.parseLenPrefixed r₂
        let (payload, rem) ← Wire.parseLenPrefixed r₃
        if payload.isEmpty || !rem.isEmpty then none
        else some (.outer cs cid enc payload)
  | _ => none

/-- Exact round trip for `ECHClientHelloPayload` serialization (RFC 9849 Section 5). -/
theorem parseECHClientHello_encode {p : ECHClientHelloPayload} {bs : List Byte}
    (h : encodeECHClientHello p = some bs) :
    parseECHClientHello bs = some p := by
  cases p with
  | inner =>
    cases h
    rfl
  | outer cs cid enc payload =>
    simp only [encodeECHClientHello] at h
    split at h
    · cases h
    · next hpay =>
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨csBytes, hcs, encF, hencF, payF, hpayF, rfl⟩ := h
      have hpayFalse : payload.isEmpty = false := Bool.eq_false_iff.mpr hpay
      have hcat : csBytes ++ [cid] ++ encF ++ payF = csBytes ++ (cid :: (encF ++ payF)) := by
        simp [List.append_assoc]
      have h1 := parseCipherSuite_append hcs (cid :: (encF ++ payF))
      have h2 := Wire.parseLenPrefixed_append hencF payF
      have h3 := Wire.parseLenPrefixed_append hpayF []
      simp only [List.append_nil] at h3
      rw [hcat]
      simp only [parseECHClientHello, ECHClientHelloType.toByte, Option.bind_eq_bind, h1, h2, h3,
        Option.bind_some, hpayFalse, List.isEmpty_nil, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]

/-- Wire length of an outer `ECHClientHelloPayload`: `10 + enc.length + payload.length` bytes. -/
theorem encodeECHClientHello_outer_length {cs : HpkeSymmetricCipherSuite} {cid : Byte}
    {enc payload bs : List Byte}
    (h : encodeECHClientHello (.outer cs cid enc payload) = some bs) :
    bs.length = 10 + enc.length + payload.length := by
  simp only [encodeECHClientHello] at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨csBytes, hcs, encF, hencF, payF, hpayF, rfl⟩ := h
    simp only [List.length_cons, List.length_append, List.length_nil,
      encodeCipherSuite_length hcs, Wire.lenPrefixed_length hencF, Wire.lenPrefixed_length hpayF]
    omega

/-- RFC 8446 Section 4.1.2 `ClientHello` body (without the 4-byte `Handshake` header), used in
both `EncodedClientHelloInner` (RFC 9849 §5.1) and `ClientHelloOuterAAD` (RFC 9849 §5.2). -/
structure TLSClientHelloBody where
  /-- Two-byte `legacy_version` (must have length 2, typically `[0x03, 0x03]`). -/
  legacyVersion : List Byte
  /-- 32-byte `random` nonce (`ClientHello.random`). -/
  random : List Byte
  /-- `legacy_session_id<0..32>` (zeroed to `[]` inside `EncodedClientHelloInner`). -/
  legacySessionId : List Byte
  /-- Raw `cipher_suites` payload bytes (serialized with 2-byte length prefix). -/
  cipherSuites : List Byte
  /-- Raw `legacy_compression_methods` bytes (serialized with 1-byte length prefix). -/
  legacyCompressionMethods : List Byte
  /-- Ordered list of TLS extensions. -/
  extensions : List TLSExtension
  deriving DecidableEq, Repr

/-- Serialize `TLSClientHelloBody` per RFC 8446 Section 4.1.2 (without the 4-byte `Handshake`
header), enforcing `legacyVersion.length = 2`, `random.length = 32`,
`legacySessionId.length ≤ 32`, `1 ≤ legacyCompressionMethods.length ≤ 255`, and 2-byte length
bounds on `cipherSuites` and `extensions`. -/
@[expose] def encodeClientHelloBody (ch : TLSClientHelloBody) : Option (List Byte) :=
  if ch.legacyVersion.length != 2 || ch.random.length != 32 ||
      32 < ch.legacySessionId.length || ch.cipherSuites.isEmpty ||
      ch.legacyCompressionMethods.isEmpty then none
  else do
    let sid ← frameOpaque1 ch.legacySessionId
    let cs ← Wire.lenPrefixed ch.cipherSuites
    let cm ← frameOpaque1 ch.legacyCompressionMethods
    let extsRaw ← encodeListWith encodeTLSExtension ch.extensions
    let extsFramed ← Wire.lenPrefixed extsRaw
    return ch.legacyVersion ++ ch.random ++ sid ++ cs ++ cm ++ extsFramed

/-- Parse one `TLSClientHelloBody` from the front of `stream`, returning `(ch, trailingBytes)` so
`EncodedClientHelloInner` can inspect trailing zero padding bytes directly (RFC 9849 §5.1). -/
@[expose] def parseClientHelloBodyPrefix (stream : List Byte) :
    Option (TLSClientHelloBody × List Byte) :=
  if stream.length < 34 then none
  else
    let ver := stream.take 2
    let rest0 := stream.drop 2
    let rnd := rest0.take 32
    let rest1 := rest0.drop 32
    do
      let (sid, r₂) ← parseOpaque1 rest1
      if 32 < sid.length then none
      else
        let (cs, r₃) ← Wire.parseLenPrefixed r₂
        if cs.isEmpty then none
        else
          let (cm, r₄) ← parseOpaque1 r₃
          if cm.isEmpty then none
          else
            let (extsRaw, trailing) ← Wire.parseLenPrefixed r₄
            let exts ← parseListAux parseTLSExtension extsRaw.length extsRaw
            return (⟨ver, rnd, sid, cs, cm, exts⟩, trailing)

/-- Exact prefix-free round trip for `TLSClientHelloBody` serialization: parsing
`encodedBody ++ trailing` recovers `(ch, trailing)`. -/
theorem parseClientHelloBodyPrefix_append {ch : TLSClientHelloBody} {bs : List Byte}
    (h : encodeClientHelloBody ch = some bs) (trailing : List Byte) :
    parseClientHelloBodyPrefix (bs ++ trailing) = some (ch, trailing) := by
  simp only [encodeClientHelloBody] at h
  split at h
  · cases h
  · next hok =>
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_not,
      Bool.not_eq_true] at hok
    obtain ⟨⟨⟨⟨hver, hrnd⟩, hsidLe⟩, hcsNe⟩, hcmNe⟩ := hok
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨sid, hsid, cs, hcs, cm, hcm, extsRaw, hextsRaw, extsF, hextsF, rfl⟩ := h
    have hparseExts := parseListAux_encodeListWith encodeTLSExtension parseTLSExtension
      (fun _ _ _ hx => parseTLSExtension_append hx _)
      (fun _ _ hx => by rw [encodeTLSExtension_length hx]; omega) hextsRaw le_rfl
    have hlen34 : ¬ ((ch.legacyVersion ++ ch.random ++ sid ++ cs ++ cm ++ extsF ++ trailing).length
        < 34) := by
      simp only [List.length_append, hver, hrnd]
      omega
    have htake2 : (ch.legacyVersion ++ ch.random ++ sid ++ cs ++ cm ++ extsF ++ trailing).take 2 =
        ch.legacyVersion := by
      simpa only [List.append_assoc, ← hver] using
        List.take_left (l₁ := ch.legacyVersion)
          (l₂ := ch.random ++ (sid ++ (cs ++ (cm ++ (extsF ++ trailing)))))
    have hdrop2 : (ch.legacyVersion ++ ch.random ++ sid ++ cs ++ cm ++ extsF ++ trailing).drop 2 =
        ch.random ++ (sid ++ (cs ++ (cm ++ (extsF ++ trailing)))) := by
      simpa only [List.append_assoc, ← hver] using
        List.drop_left (l₁ := ch.legacyVersion)
          (l₂ := ch.random ++ (sid ++ (cs ++ (cm ++ (extsF ++ trailing)))))
    have htake32 : (ch.random ++ (sid ++ (cs ++ (cm ++ (extsF ++ trailing))))).take 32 =
        ch.random := by
      simpa only [← hrnd] using
        List.take_left (l₁ := ch.random) (l₂ := sid ++ (cs ++ (cm ++ (extsF ++ trailing))))
    have hdrop32 : (ch.random ++ (sid ++ (cs ++ (cm ++ (extsF ++ trailing))))).drop 32 =
        sid ++ (cs ++ (cm ++ (extsF ++ trailing))) := by
      simpa only [← hrnd] using
        List.drop_left (l₁ := ch.random) (l₂ := sid ++ (cs ++ (cm ++ (extsF ++ trailing))))
    simp only [parseClientHelloBodyPrefix, hlen34, ↓reduceIte, htake2, hdrop2, htake32, hdrop32,
      Option.bind_eq_bind, Option.pure_def, parseOpaque1_append hsid,
      Wire.parseLenPrefixed_append hcs, parseOpaque1_append hcm,
      Wire.parseLenPrefixed_append hextsF, Option.bind_some, hsidLe, hcsNe, hcmNe,
      Bool.false_eq_true, hparseExts]

/-- `encodeClientHelloBody` is injective on all successfully serialized `ClientHello` bodies. -/
theorem encodeClientHelloBody_injective {ch₁ ch₂ : TLSClientHelloBody} {bs : List Byte}
    (h₁ : encodeClientHelloBody ch₁ = some bs) (h₂ : encodeClientHelloBody ch₂ = some bs) :
    ch₁ = ch₂ := by
  have hp₁ := parseClientHelloBodyPrefix_append h₁ []
  have hp₂ := parseClientHelloBodyPrefix_append h₂ []
  rw [hp₁] at hp₂
  exact (Prod.mk.inj (Option.some.inj hp₂)).1

/-! ### 4. RFC 9849 §6.1.3 Recommended Padding Scheme -/

/-- RFC 9849 Section 6.1.3 step 1–2 SNI-length padding: `max(0, M - D)` when an SNI of length `D`
is present, and `M + 9` when no `server_name` extension is present. -/
@[expose] def echNamePaddingLen (maxNameLen : ℕ) : Option ℕ → ℕ
  | some sniLen => maxNameLen - sniLen
  | none => maxNameLen + 9

/-- Unfolding equation for `echNamePaddingLen` with a present SNI. -/
@[simp, scoped grind =] theorem echNamePaddingLen_some (maxNameLen sniLen : ℕ) :
    echNamePaddingLen maxNameLen (some sniLen) = maxNameLen - sniLen := rfl

/-- Unfolding equation for `echNamePaddingLen` when no SNI is present. -/
@[simp, scoped grind =] theorem echNamePaddingLen_none (maxNameLen : ℕ) :
    echNamePaddingLen maxNameLen none = maxNameLen + 9 := rfl

/-- RFC 9849 Section 6.1.3 final 32-byte block rounding: `N = 31 - ((L - 1) % 32)` for `0 < L`
(and `0` at the degenerate boundary `L = 0`). -/
@[expose] def echBlockRoundPadLen (len : ℕ) : ℕ :=
  if len = 0 then 0 else 31 - ((len - 1) % 32)

/-- Total padding length prescribed by RFC 9849 Section 6.1.3 given `maximum_name_length`,
optional SNI length, and unpadded `EncodedClientHelloInner` byte length. -/
@[expose] def echTotalPaddingLen (maxNameLen : ℕ) (sniLen? : Option ℕ) (unpaddedLen : ℕ) : ℕ :=
  let sniPad := echNamePaddingLen maxNameLen sniLen?
  sniPad + echBlockRoundPadLen (unpaddedLen + sniPad)

/-- **32-byte alignment of RFC 9849 Section 6.1.3 padding:** for any positive unpadded
`EncodedClientHelloInner` length, adding `echTotalPaddingLen` produces an exact multiple of 32
bytes. -/
theorem echPaddedLength_dvd_32 (maxNameLen : ℕ) (sniLen? : Option ℕ) {unpaddedLen : ℕ}
    (hpos : 0 < unpaddedLen) :
    (unpaddedLen + echTotalPaddingLen maxNameLen sniLen? unpaddedLen) % 32 = 0 := by
  simp only [echTotalPaddingLen, echBlockRoundPadLen]
  set L := unpaddedLen + echNamePaddingLen maxNameLen sniLen?
  have hL : L ≠ 0 := by omega
  simp only [hL, ↓reduceIte]
  omega

/-- **SNI-length independence of RFC 9849 Section 6.1.3 padding:** two `ClientHelloInner`
messages sharing the same non-SNI byte length `baseLen` and carrying SNIs of lengths
`d₁ ≤ maxNameLen` and `d₂ ≤ maxNameLen` pad to the exact same `EncodedClientHelloInner` length,
hiding SNI length from ciphertext-length observers (RFC 9849, Section 10.11). -/
theorem echPaddedLength_sni_independent (maxNameLen baseLen d₁ d₂ : ℕ)
    (hd₁ : d₁ ≤ maxNameLen) (hd₂ : d₂ ≤ maxNameLen) :
    (baseLen + d₁) + echTotalPaddingLen maxNameLen (some d₁) (baseLen + d₁) =
      (baseLen + d₂) + echTotalPaddingLen maxNameLen (some d₂) (baseLen + d₂) := by
  simp only [echTotalPaddingLen, echNamePaddingLen_some]
  have h₁ : baseLen + d₁ + (maxNameLen - d₁) = baseLen + maxNameLen := by omega
  have h₂ : baseLen + d₂ + (maxNameLen - d₂) = baseLen + maxNameLen := by omega
  have h₃ : baseLen + d₁ + (maxNameLen - d₁ + echBlockRoundPadLen (baseLen + d₁ +
      (maxNameLen - d₁))) =
      baseLen + maxNameLen + echBlockRoundPadLen (baseLen + maxNameLen) := by
    rw [← Nat.add_assoc, h₁]
  have h₄ : baseLen + d₂ + (maxNameLen - d₂ + echBlockRoundPadLen (baseLen + d₂ +
      (maxNameLen - d₂))) =
      baseLen + maxNameLen + echBlockRoundPadLen (baseLen + maxNameLen) := by
    rw [← Nat.add_assoc, h₂]
  rw [h₃, h₄]

/-! ### 5. Outer-Extension Compression & Appendix A Linear-Time Decompression (RFC 9849 §5.1) -/

/-- Serialize `OuterExtensions<2..254>` (RFC 9849 Section 5.1) as
`uint8 (2 * |types|) || uint16 types[0] || ...`, rejecting empty lists and lists with more than
127 extension types. -/
@[expose] def encodeOuterExtensions (types : List ℕ) : Option (List Byte) :=
  if types.isEmpty || 127 < types.length then none
  else do
    let raw ← encodeListWith (i2osp 2) types
    frameOpaque1 raw

/-- Parse `OuterExtensions<2..254>` payload bytes back to the list of referenced 16-bit
`ExtensionType` values. -/
@[expose] def parseOuterExtensions (payload : List Byte) : Option (List ℕ) := do
  let (raw, rem) ← parseOpaque1 payload
  if !rem.isEmpty || raw.isEmpty || raw.length % 2 ≠ 0 || 254 < raw.length then none
  else parseListAux parseUint16 raw.length raw

/-- Exact round trip for `OuterExtensions` encoding (RFC 9849 Section 5.1). -/
theorem parseOuterExtensions_encode {types : List ℕ} {bs : List Byte}
    (h : encodeOuterExtensions types = some bs) :
    parseOuterExtensions bs = some types := by
  simp only [encodeOuterExtensions] at h
  split at h
  · cases h
  · next hok =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, not_lt] at hok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨raw, hraw, hframed⟩ := h
    have hrawLen : raw.length = 2 * types.length := by
      clear hok hframed
      induction types generalizing raw with
      | nil => cases hraw; rfl
      | cons t ts ih =>
        simp only [encodeListWith, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
          Option.some.injEq] at hraw
        obtain ⟨b, hb, rest, hrest, rfl⟩ := hraw
        rw [List.length_append, i2osp_length hb, ih rest hrest, List.length_cons]
        omega
    have hparse := parseListAux_encodeListWith (i2osp 2) parseUint16
      (fun _ _ _ hx => parseUint16_append hx _)
      (fun _ _ hx => by rw [i2osp_length hx]; decide) hraw le_rfl
    have hrawNonEmpty : raw.isEmpty = false := by
      cases hrawCases : raw with
      | nil =>
        rw [hrawCases, List.length_nil] at hrawLen
        cases types with
        | nil => simp at hok
        | cons _ _ => simp at hrawLen
      | cons _ _ => rfl
    have heven : ¬ (raw.length % 2 ≠ 0) := by omega
    have hbound : ¬ (254 < raw.length) := by omega
    have h1 := parseOpaque1_append hframed []
    simp only [List.append_nil] at h1
    simp only [parseOuterExtensions, Option.bind_eq_bind, h1, Option.bind_some, List.isEmpty_nil,
      Bool.not_true, hrawNonEmpty, heven, hbound, decide_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hparse]

/-- Linear-time scan matching RFC 9849 Appendix A: advances through `outerExts` monotonically to
locate each requested type in `types`, rejecting `encrypted_client_hello` (`0xfe0d`),
`ech_outer_extensions` (`0xfd00`), missing extensions, duplicates, and out-of-order references in
one pass. -/
@[expose] def decompressOuterExtensions : List TLSExtension → List ℕ → Option (List TLSExtension)
  | _, [] => some []
  | [], _ :: _ => none
  | ext :: tail, ty :: rest =>
      if ty = echVersion ∨ ty = echOuterExtensionsType then none
      else if ext.extType = ty then
        (decompressOuterExtensions tail rest).map (ext :: ·)
      else
        decompressOuterExtensions tail (ty :: rest)

/-- **Anti-amplification sublist invariant (RFC 9849 Section 10.12.4 and Appendix A):** every
decompressed extension list returned by `decompressOuterExtensions` is a strict order-preserving
`List.Sublist` of `outerExts`. -/
theorem decompressOuterExtensions_sublist :
    ∀ (outerExts : List TLSExtension) (types : List ℕ) {expanded : List TLSExtension},
      decompressOuterExtensions outerExts types = some expanded →
      expanded.Sublist outerExts
  | outerExts, [], _, h => by
    simp only [decompressOuterExtensions, Option.some.injEq] at h
    subst h
    exact List.nil_sublist _
  | [], ty :: rest, _, h => by
    simp [decompressOuterExtensions] at h
  | ext :: tail, ty :: rest, expanded, h => by
    simp only [decompressOuterExtensions] at h
    split at h
    · cases h
    · split at h
      · obtain ⟨sub, hsub, rfl⟩ := Option.map_eq_some_iff.mp h
        exact List.Sublist.cons_cons ext (decompressOuterExtensions_sublist tail rest hsub)
      · exact List.Sublist.cons ext (decompressOuterExtensions_sublist tail (ty :: rest) h)

/-- **Anti-amplification length bound (RFC 9849 Section 10.12.4):** decompression can never emit
more extensions than `ClientHelloOuter` contains. -/
theorem decompressOuterExtensions_length_le {outerExts : List TLSExtension} {types : List ℕ}
    {expanded : List TLSExtension}
    (h : decompressOuterExtensions outerExts types = some expanded) :
    expanded.length ≤ outerExts.length :=
  (decompressOuterExtensions_sublist outerExts types h).length_le

/-- Referencing `encrypted_client_hello` (`0xfe0d`) anywhere in `OuterExtensions` is rejected
(RFC 9849 Section 5.1 and Appendix A). -/
theorem decompressOuterExtensions_rejects_ech (outerExts : List TLSExtension) :
    ∀ {types : List ℕ}, echVersion ∈ types →
      decompressOuterExtensions outerExts types = none := by
  intro types hmem
  induction outerExts generalizing types with
  | nil =>
    cases types with
    | nil => cases hmem
    | cons ty rest => simp [decompressOuterExtensions]
  | cons ext tail ih =>
    cases types with
    | nil => cases hmem
    | cons ty rest =>
      simp only [decompressOuterExtensions]
      split
      · rfl
      · next hne =>
        have hmemRest : echVersion ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd (Or.inl rfl) hne
          · exact hrest
        split
        · simp [ih hmemRest]
        · exact ih hmem

/-- Expand at most one `ech_outer_extensions` (`0xfd00`) entry inside an inner extension list using
`decompressOuterExtensions`; rejects nested/duplicate `ech_outer_extensions` occurrences. -/
@[expose] def expandInnerExtensions (outerExts : List TLSExtension) :
    List TLSExtension → Option (List TLSExtension)
  | [] => some []
  | ext :: rest =>
      if ext.extType = echOuterExtensionsType then
        if rest.any (fun e => decide (e.extType = echOuterExtensionsType)) then none
        else do
          let types ← parseOuterExtensions ext.data
          let expanded ← decompressOuterExtensions outerExts types
          return expanded ++ rest
      else
        (expandInnerExtensions outerExts rest).map (ext :: ·)

/-- Encode `EncodedClientHelloInner` (RFC 9849 Section 5.1): clears `legacy_session_id` to `[]`,
serializes the `ClientHello` body, and appends `padLen` zero bytes. -/
@[expose] def encodeEncodedClientHelloInner (inner : TLSClientHelloBody) (padLen : ℕ) :
    Option (List Byte) :=
  (encodeClientHelloBody { inner with legacySessionId := [] }).map
    (· ++ List.replicate padLen 0x00)

/-- Reconstruct `ClientHelloInner` from `ClientHelloOuter` and decrypted `EncodedClientHelloInner`
bytes per RFC 9849 Section 5.1: parses the inner `ClientHello` body, verifies all trailing padding
bytes are `0x00`, copies `outer.legacySessionId`, and expands any `ech_outer_extensions` entry. -/
@[expose] def reconstructClientHelloInner (outer : TLSClientHelloBody)
    (encodedInner : List Byte) : Option TLSClientHelloBody := do
  let (ch, padding) ← parseClientHelloBodyPrefix encodedInner
  if !(padding.all (· == 0x00)) then none
  else if !ch.legacySessionId.isEmpty then none
  else
    let exts ← expandInnerExtensions outer.extensions ch.extensions
    return { ch with legacySessionId := outer.legacySessionId, extensions := exts }

private theorem expandInnerExtensions_of_no_outerExt (outerExts : List TLSExtension) :
    ∀ {exts : List TLSExtension}, (∀ e ∈ exts, e.extType ≠ echOuterExtensionsType) →
      expandInnerExtensions outerExts exts = some exts
  | [], _ => rfl
  | ext :: rest, h => by
    have hne : ext.extType ≠ echOuterExtensionsType := h ext (by simp)
    have hrest : ∀ e ∈ rest, e.extType ≠ echOuterExtensionsType := fun e he => h e (by simp [he])
    simp only [expandInnerExtensions, hne, ↓reduceIte,
      expandInnerExtensions_of_no_outerExt outerExts hrest, Option.map_some]

/-- **Exact `EncodedClientHelloInner` reconstruction round trip (RFC 9849 Section 5.1):** for any
uncompressed `ClientHelloInner` sharing `outer.legacySessionId` (with no `ech_outer_extensions`
entry) and any padding length `padLen`, `reconstructClientHelloInner` recovers the exact original
`ClientHelloInner`. -/
theorem reconstructClientHelloInner_encode {outer inner : TLSClientHelloBody} {padLen : ℕ}
    {encoded : List Byte} (hsid : inner.legacySessionId = outer.legacySessionId)
    (hnoComp : ∀ e ∈ inner.extensions, e.extType ≠ echOuterExtensionsType)
    (henc : encodeEncodedClientHelloInner inner padLen = some encoded) :
    reconstructClientHelloInner outer encoded = some inner := by
  obtain ⟨bodyBytes, hbody, rfl⟩ := Option.map_eq_some_iff.mp henc
  have hparse := parseClientHelloBodyPrefix_append hbody (List.replicate padLen 0x00)
  have hallZero : (List.replicate padLen (0x00 : Byte)).all (· == 0x00) = true := by
    simp [List.all_replicate]
  simp only [reconstructClientHelloInner, Option.bind_eq_bind, Option.pure_def, hparse,
    Option.bind_some, hallZero, Bool.not_true, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
    expandInnerExtensions_of_no_outerExt outer.extensions hnoComp, Option.some.injEq]
  cases inner
  simpa using hsid.symm

/-! ### 6. `ClientHelloOuterAAD` and HPKE Base Sealing/Opening (RFC 9849 §5.2, §6.1.1, §7.1) -/

/-- Replace the `payload` field of an outer `encrypted_client_hello` (`0xfe0d`) extension with
`newPayload` (returning `none` if the extension is missing, duplicated, or not of type `outer`). -/
@[expose] def replaceOuterECHPayload (exts : List TLSExtension) (newPayload : List Byte) :
    Option (List TLSExtension) :=
  match exts with
  | [] => none
  | ext :: rest =>
      if ext.extType = echVersion then
        if rest.any (fun e => decide (e.extType = echVersion)) then none
        else do
          match parseECHClientHello ext.data with
          | some (.outer cs cid enc _) =>
              let newData ← encodeECHClientHello (.outer cs cid enc newPayload)
              return { ext with data := newData } :: rest
          | _ => none
      else
        (replaceOuterECHPayload rest newPayload).map (ext :: ·)

/-- Compute `ClientHelloOuterAAD` (RFC 9849 Section 5.2): replaces the `encrypted_client_hello`
outer extension's `payload` with an equal-length string of zero bytes and serializes the resulting
`ClientHello` body (without the 4-byte `Handshake` header). -/
@[expose] def clientHelloOuterAAD (outer : TLSClientHelloBody) : Option (List Byte) := do
  let echExt ← outer.extensions.find? (fun e => decide (e.extType = echVersion))
  match parseECHClientHello echExt.data with
  | some (.outer _ _ _ payload) =>
      let extsZero ← replaceOuterECHPayload outer.extensions (List.replicate payload.length 0x00)
      encodeClientHelloBody { outer with extensions := extsZero }
  | _ => none

private theorem replaceOuterECHPayload_props {exts exts' : List TLSExtension}
    {newPayload : List Byte} (h : replaceOuterECHPayload exts newPayload = some exts') :
    ∃ cs cid enc oldPayload oldData newData,
      exts.find? (fun e => decide (e.extType = echVersion)) = some ⟨echVersion, oldData⟩ ∧
      parseECHClientHello oldData = some (.outer cs cid enc oldPayload) ∧
      encodeECHClientHello (.outer cs cid enc newPayload) = some newData ∧
      exts'.find? (fun e => decide (e.extType = echVersion)) = some ⟨echVersion, newData⟩ ∧
      ∀ p, replaceOuterECHPayload exts' p = replaceOuterECHPayload exts p := by
  induction exts generalizing exts' with
  | nil => cases h
  | cons ext rest ih =>
    simp only [replaceOuterECHPayload] at h
    split at h
    · next heq =>
      split at h
      · cases h
      · next hnodup =>
        cases hp : parseECHClientHello ext.data with
        | none => simp [hp] at h
        | some p =>
          cases p with
          | inner => simp [hp] at h
          | outer cs cid enc oldPayload =>
            simp only [hp, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
              Option.some.injEq] at h
            obtain ⟨newData, hnewData, rfl⟩ := h
            refine ⟨cs, cid, enc, oldPayload, ext.data, newData, ?_, hp, hnewData, ?_, ?_⟩
            · cases ext; simp_all
            · simp [heq]
            · intro q
              simp only [replaceOuterECHPayload, heq, ↓reduceIte, hnodup,
                parseECHClientHello_encode hnewData, hp]
    · next hne =>
      obtain ⟨rest', hrest', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨cs, cid, enc, oldPayload, oldData, newData, hf, hp, hn, hf', hrep⟩ := ih hrest'
      refine ⟨cs, cid, enc, oldPayload, oldData, newData, ?_, hp, hn, ?_, ?_⟩
      · simp [hne, hf]
      · simp [hne, hf']
      · intro q
        simp [replaceOuterECHPayload, hne, hrep q]

/-- **RFC 9849 Section 6.1.1 AAD invariance:** replacing the outer ECH `payload` with a ciphertext
`ct` of the exact same byte length preserves `clientHelloOuterAAD` identically (so the client's
zeroed-payload `ClientHelloOuterAAD` matches the server's recomputed `ClientHelloOuterAAD`). -/
theorem clientHelloOuterAAD_replace_payload {outer : TLSClientHelloBody}
    {exts' : List TLSExtension} {ct : List Byte}
    (hrep : replaceOuterECHPayload outer.extensions ct = some exts')
    (hlen : ∀ e, outer.extensions.find? (fun x => decide (x.extType = echVersion)) = some e →
      ∀ cs cid enc p, parseECHClientHello e.data = some (.outer cs cid enc p) →
        ct.length = p.length) :
    clientHelloOuterAAD { outer with extensions := exts' } = clientHelloOuterAAD outer := by
  obtain ⟨cs, cid, enc, oldPayload, oldData, newData, hf, hp, hnewData, hf', hsame⟩ :=
    replaceOuterECHPayload_props hrep
  have hcl : ct.length = oldPayload.length :=
    hlen ⟨echVersion, oldData⟩ hf cs cid enc oldPayload hp
  simp only [clientHelloOuterAAD, Option.bind_eq_bind, hf, hf', Option.bind_some, hp,
    parseECHClientHello_encode hnewData, hcl, hsame]

/-- **RFC 9849 Sections 6.1 and 6.1.1 client ECH encryption:** encapsulates
`EncodedClientHelloInner` using HPKE Base mode (`setupBaseS` + `ctx.seal`) under
`info = "tls ech\0" || ECHConfig` and `aad = ClientHelloOuterAAD`, returning the completed
`ClientHelloOuter` carrying `(enc, ct)`. -/
@[expose] def echSealClientHello {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (cfg : ECHConfig) (chosenSuite : HpkeSymmetricCipherSuite)
    (outerTemplate inner : TLSClientHelloBody) (padLen aeadOverhead : ℕ) (skE : (ZMod q)ˣ) :
    Option TLSClientHelloBody := do
  let info ← echHpkeInfo cfg
  let encodedInner ← encodeEncodedClientHelloInner inner padLen
  let (enc, ctx) ← setupBaseS dhkem suite cfg.contents.keyConfig.publicKey info skE
  let placeholderLen := encodedInner.length + aeadOverhead
  if placeholderLen = 0 then none
  else
    let zeroPayload := List.replicate placeholderLen (0x00 : Byte)
    let echPlaceholderData ←
      encodeECHClientHello (.outer chosenSuite cfg.contents.keyConfig.configId enc zeroPayload)
    let outerWithZero : TLSClientHelloBody :=
      { outerTemplate with
        extensions := outerTemplate.extensions ++ [⟨echVersion, echPlaceholderData⟩] }
    let aad ← clientHelloOuterAAD outerWithZero
    let (ct, _) ← ctx.seal suite aad encodedInner
    if ct.length != placeholderLen then none
    else
      let finalExts ← replaceOuterECHPayload outerWithZero.extensions ct
      return { outerWithZero with extensions := finalExts }

/-- **RFC 9849 Section 7.1 client-facing server ECH decryption:** parses the outer
`encrypted_client_hello` extension from `ClientHelloOuter`, computes `ClientHelloOuterAAD`, opens
the ciphertext using HPKE Base mode (`openBase`) with `"tls ech\0" || ECHConfig`, and reconstructs
`ClientHelloInner`. -/
@[expose] def echOpenClientHello {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (cfg : ECHConfig) (skR : (ZMod q)ˣ) (outer : TLSClientHelloBody) :
    Option TLSClientHelloBody := do
  let info ← echHpkeInfo cfg
  let echExt ← outer.extensions.find? (fun e => decide (e.extType = echVersion))
  match parseECHClientHello echExt.data with
  | some (.outer _ _ enc ct) =>
      let aad ← clientHelloOuterAAD outer
      let encodedInner ← openBase dhkem suite enc skR info aad ct
      reconstructClientHelloInner outer encodedInner
  | _ => none

private theorem find_append_ech {exts : List TLSExtension}
    (hno : ∀ e ∈ exts, e.extType ≠ echVersion) (d : List Byte) :
    (exts ++ [(⟨echVersion, d⟩ : TLSExtension)]).find? (fun e => decide (e.extType = echVersion)) =
      some ⟨echVersion, d⟩ := by
  induction exts with
  | nil => simp
  | cons x xs ih =>
    have hx : x.extType ≠ echVersion := hno x (by simp)
    simp [hx, ih (fun e he => hno e (by simp [he]))]

/-- **End-to-end RFC 9849 byte-level ECH correctness:** whenever the HPKE suite has a nonzero
generator, correct AEAD, positive nonce length, and a valid `ECHConfig` whose public key matches
`skR`, any successful `echSealClientHello` is inverted by `echOpenClientHello` to recover the exact
`ClientHelloInner`. -/
theorem echOpen_echSeal_correct {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hnN : 0 < suite.nN)
    (skR skE : (ZMod q)ˣ) (cfg : ECHConfig) (chosenSuite : HpkeSymmetricCipherSuite)
    (outerTemplate inner : TLSClientHelloBody) (padLen aeadOverhead : ℕ)
    (hpk : cfg.contents.keyConfig.publicKey = dhkem.pkOfSk skR)
    (hsid : inner.legacySessionId = outerTemplate.legacySessionId)
    (hnoEch : ∀ e ∈ outerTemplate.extensions, e.extType ≠ echVersion)
    (hnoComp : ∀ e ∈ inner.extensions, e.extType ≠ echOuterExtensionsType)
    {outer : TLSClientHelloBody}
    (hseal : echSealClientHello dhkem suite cfg chosenSuite outerTemplate inner padLen
      aeadOverhead skE = some outer) :
    echOpenClientHello dhkem suite cfg skR outer = some inner := by
  simp only [echSealClientHello, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff] at hseal
  obtain ⟨info, hinfo, encodedInner, hencInner, ⟨enc, ctx⟩, hsetup, hrest⟩ := hseal
  split at hrest
  · cases hrest
  · simp only [Option.bind_eq_some_iff] at hrest
    obtain ⟨echPlData, hechPl, aad, haad, ⟨ct, ctx'⟩, hctxSeal, hrest2⟩ := hrest
    split at hrest2
    · cases hrest2
    · next hctLen =>
      simp only [bne_iff_ne, ne_eq, not_not] at hctLen
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hrest2
      obtain ⟨finalExts, hrep, rfl⟩ := hrest2
      obtain ⟨enc', ct', hsealBase, hopenBase⟩ :=
        hpke_openBase_sealBase dhkem suite hg hAead hnN skR skE info aad encodedInner
      have hsame : enc' = enc ∧ ct' = ct := by
        simp only [sealBase, Option.bind_eq_bind, Option.pure_def, ← hpk, hsetup, hctxSeal,
          Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hsealBase
        exact ⟨hsealBase.1.symm, hsealBase.2.symm⟩
      rcases hsame with ⟨rfl, rfl⟩
      let outerZero : TLSClientHelloBody :=
        { outerTemplate with
          extensions := outerTemplate.extensions ++ [⟨echVersion, echPlData⟩] }
      have haadEq : clientHelloOuterAAD { outerTemplate with extensions := finalExts } =
          some aad := by
        rw [← haad]
        refine clientHelloOuterAAD_replace_payload (outer := outerZero) hrep
          fun e he cs' cid' enc'' p' hp' => ?_
        rw [find_append_ech hnoEch echPlData] at he
        cases he
        have heq := (parseECHClientHello_encode hechPl).symm.trans hp'
        cases heq
        simpa only [List.length_replicate] using hctLen
      obtain ⟨cs, cid, enc'', oldP, oldD, newD, hf0, hp0, hnewD, hfFinal, _⟩ :=
        replaceOuterECHPayload_props hrep
      rw [find_append_ech hnoEch echPlData] at hf0
      cases hf0
      have hpar := (parseECHClientHello_encode hechPl).symm.trans hp0
      cases hpar
      simp only [echOpenClientHello, Option.bind_eq_bind, hinfo, Option.bind_some, hfFinal,
        parseECHClientHello_encode hnewD, haadEq, hopenBase]
      exact reconstructClientHelloInner_encode hsid hnoComp hencInner

/-! ### 7. `accept_confirmation` and `hrr_accept_confirmation` (RFC 9849 §6.1.4, §7.2) -/

/-- RFC 8446 Section 7.1 `HkdfLabel` encoding:
`I2OSP(length, 2) || len1("tls13 " || label) || len1(context)`. -/
@[expose] def hkdfLabel (label context : List Byte) (length : ℕ) : Option (List Byte) := do
  let lenBytes ← i2osp 2 length
  let fullLabel ← frameOpaque1 (tls13LabelPrefix ++ label)
  let ctx ← frameOpaque1 context
  return lenBytes ++ fullLabel ++ ctx

/-- `hkdfLabel` is jointly injective in `(label, context, length)` on all valid encodings. -/
theorem hkdfLabel_injective {l₁ l₂ c₁ c₂ out : List Byte} {n₁ n₂ : ℕ}
    (h₁ : hkdfLabel l₁ c₁ n₁ = some out) (h₂ : hkdfLabel l₂ c₂ n₂ = some out) :
    l₁ = l₂ ∧ c₁ = c₂ ∧ n₁ = n₂ := by
  simp only [hkdfLabel, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  obtain ⟨lb₁, hlb₁, fl₁, hfl₁, ctx₁, hctx₁, rfl⟩ := h₁
  obtain ⟨lb₂, hlb₂, fl₂, hfl₂, ctx₂, hctx₂, heq⟩ := h₂
  have hu₁ := parseUint16_append hlb₁ (fl₁ ++ ctx₁)
  have hu₂ := parseUint16_append hlb₂ (fl₂ ++ ctx₂)
  simp only [List.append_assoc] at heq hu₁ hu₂
  rw [heq] at hu₂
  obtain ⟨hn, hrest⟩ := Prod.mk.inj (Option.some.inj (hu₁.symm.trans hu₂))
  have hf₁ := parseOpaque1_append hfl₁ ctx₁
  have hf₂ := parseOpaque1_append hfl₂ ctx₂
  rw [hrest] at hf₁
  obtain ⟨hl, hctxEq⟩ := Prod.mk.inj (Option.some.inj (hf₁.symm.trans hf₂))
  have hc₁ := parseOpaque1_append hctx₁ []
  have hc₂ := parseOpaque1_append hctx₂ []
  rw [hctxEq] at hc₁
  obtain ⟨hc, _⟩ := Prod.mk.inj (Option.some.inj (hc₁.symm.trans hc₂))
  exact ⟨List.append_cancel_left hl, hc, hn⟩

/-- Domain separation between RFC 9849 Section 7.2 `"ech accept confirmation"` and Section 7.2.1
`"hrr ech accept confirmation"`. -/
theorem echAcceptConfLabel_ne_hrrLabel : echAcceptConfLabel ≠ echHrrAcceptConfLabel := by
  decide

/-- RFC 8446 Section 7.1 `HKDF-Expand-Label(Secret, Label, Context, Length)` parameterized by an
abstract byte-level `expand` function. -/
@[expose] def hkdfExpandLabel (expand : List Byte → List Byte → ℕ → List Byte)
    (secret label context : List Byte) (length : ℕ) : Option (List Byte) :=
  (hkdfLabel label context length).map fun info => expand secret info length

/-- Zero the last 8 bytes of a 32-byte `ServerHello.random` (RFC 9849 Section 7.2), returning
`none` when `serverRandom.length ≠ 32`. -/
@[expose] def zeroServerRandomTail (serverRandom : List Byte) : Option (List Byte) :=
  if serverRandom.length = 32 then some (serverRandom.take 24 ++ List.replicate 8 0x00)
  else none

/-- Overwrite the last 8 bytes of a 32-byte `ServerHello.random` with an 8-byte confirmation tag
(RFC 9849 Section 7.2), returning `none` if `serverRandom.length ≠ 32` or `conf.length ≠ 8`. -/
@[expose] def overwriteServerRandomTail (serverRandom conf : List Byte) : Option (List Byte) :=
  if serverRandom.length = 32 ∧ conf.length = 8 then some (serverRandom.take 24 ++ conf)
  else none

/-- `zeroServerRandomTail` always returns 32 bytes when it succeeds. -/
theorem zeroServerRandomTail_length {r z : List Byte} (h : zeroServerRandomTail r = some z) :
    z.length = 32 := by
  simp only [zeroServerRandomTail] at h
  split at h
  · next hr => cases h; simp [hr]
  · cases h

/-- `overwriteServerRandomTail` always returns 32 bytes when it succeeds. -/
theorem overwriteServerRandomTail_length {r conf out : List Byte}
    (h : overwriteServerRandomTail r conf = some out) : out.length = 32 := by
  simp only [overwriteServerRandomTail] at h
  split at h
  · next hrc => cases h; simp [hrc.1, hrc.2]
  · cases h

/-- Zeroing the tail of `overwriteServerRandomTail r conf` recovers `zeroServerRandomTail r`
identically (the core idempotence enabling client verification in RFC 9849 §6.1.4). -/
theorem zeroServerRandomTail_overwrite {r conf out : List Byte}
    (h : overwriteServerRandomTail r conf = some out) :
    zeroServerRandomTail out = zeroServerRandomTail r := by
  simp only [overwriteServerRandomTail] at h
  split at h
  · next hrc =>
    cases h
    have hlen : (r.take 24 ++ conf).length = 32 := by simp [hrc.1, hrc.2]
    have htake : (r.take 24 ++ conf).take 24 = r.take 24 := by
      rw [List.take_append_of_le_length (by simp [hrc.1]), List.take_take, Nat.min_self]
    simp [zeroServerRandomTail, hrc.1, hlen, htake]
  · cases h

/-- Extracting the last 8 bytes of `overwriteServerRandomTail r conf` recovers `conf`. -/
theorem drop_overwriteServerRandomTail {r conf out : List Byte}
    (h : overwriteServerRandomTail r conf = some out) :
    out.drop 24 = conf := by
  simp only [overwriteServerRandomTail] at h
  split at h
  · next hrc =>
    cases h
    have ht : (r.take 24).length = 24 := by simp [hrc.1]
    simpa only [ht] using List.drop_left (l₁ := r.take 24) (l₂ := conf)
  · cases h

/-- **RFC 9849 Section 7.2 `accept_confirmation` derivation:**
`HKDF-Expand-Label(HKDF-Extract(0, ClientHelloInner.random), "ech accept confirmation",`
`H(frame(.clientHello, innerCHBody) || frame(.serverHello, zeroedSHBody)), 8)`. -/
@[expose] def computeAcceptConfirmation
    (hash : List Byte → List Byte)
    (extract : List Byte → List Byte → List Byte)
    (expand : List Byte → List Byte → ℕ → List Byte)
    (hashLen : ℕ) (innerRandom innerCHBody zeroedSHBody : List Byte) : Option (List Byte) := do
  let framedCH ← frameHandshakeMessage .clientHello innerCHBody
  let framedSH ← frameHandshakeMessage .serverHello zeroedSHBody
  let transcriptConf := hash (framedCH ++ framedSH)
  let prk := extract (List.replicate hashLen 0x00) innerRandom
  hkdfExpandLabel expand prk echAcceptConfLabel transcriptConf 8

/-- **RFC 9849 Section 7.2.1 `hrr_accept_confirmation` derivation:**
`HKDF-Expand-Label(HKDF-Extract(0, ClientHelloInner1.random), "hrr ech accept confirmation",`
`transcript_hrr_ech_conf, 8)`. -/
@[expose] def computeHrrAcceptConfirmation
    (extract : List Byte → List Byte → List Byte)
    (expand : List Byte → List Byte → ℕ → List Byte)
    (hashLen : ℕ) (innerRandom transcriptHrrConf : List Byte) : Option (List Byte) :=
  let prk := extract (List.replicate hashLen 0x00) innerRandom
  hkdfExpandLabel expand prk echHrrAcceptConfLabel transcriptHrrConf 8

/-- Canonical SHA-256 / HKDF-SHA-256 instantiation of RFC 9849 Section 7.2 `accept_confirmation`,
executable directly in the Lean kernel. -/
@[expose] def computeAcceptConfirmationSHA256
    (innerRandom innerCHBody zeroedSHBody : List Byte) : Option (List Byte) :=
  computeAcceptConfirmation SHA2.sha256Bytes HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
    innerRandom innerCHBody zeroedSHBody

/-- Canonical SHA-256 / HKDF-SHA-256 instantiation of RFC 9849 Section 7.2.1
`hrr_accept_confirmation`, executable directly in the Lean kernel. -/
@[expose] def computeHrrAcceptConfirmationSHA256
    (innerRandom transcriptHrrConf : List Byte) : Option (List Byte) :=
  computeHrrAcceptConfirmation HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
    innerRandom transcriptHrrConf

/-- Every successful `computeAcceptConfirmation` output has exact length `8` bytes whenever
`expand` respects requested lengths. -/
theorem computeAcceptConfirmation_length
    {hash : List Byte → List Byte} {extract : List Byte → List Byte → List Byte}
    {expand : List Byte → List Byte → ℕ → List Byte}
    (hexpLen : ∀ prk info L, (expand prk info L).length = L)
    {hashLen : ℕ} {innerRandom innerCHBody zeroedSHBody conf : List Byte}
    (h : computeAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
      zeroedSHBody = some conf) : conf.length = 8 := by
  simp only [computeAcceptConfirmation, hkdfExpandLabel, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact hexpLen _ _ 8

/-- **RFC 9849 Section 6.1.4 client verification of `accept_confirmation`:** given `innerRandom`,
`innerCHBody`, a function `withRandom` inserting `ServerHello.random` into the serialized
`ServerHello` body, and the received 32-byte `receivedRandom`, checks that the last 8 bytes equal
`computeAcceptConfirmation` computed over the zeroed-tail `ServerHello`. -/
@[expose] def verifyAcceptConfirmation
    (hash : List Byte → List Byte)
    (extract : List Byte → List Byte → List Byte)
    (expand : List Byte → List Byte → ℕ → List Byte)
    (hashLen : ℕ) (innerRandom innerCHBody : List Byte)
    (withRandom : List Byte → List Byte) (receivedRandom : List Byte) : Bool :=
  match zeroServerRandomTail receivedRandom with
  | none => false
  | some zRand =>
      match computeAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
          (withRandom zRand) with
      | none => false
      | some expected => decide (receivedRandom.drop 24 = expected)

/-- **Honest `accept_confirmation` verification soundness (RFC 9849 §§6.1.4, 7.2):** whenever a
backend server computes `conf` over the zeroed-tail `ServerHello` and overwrites the last 8 bytes
of `serverRandom` with `conf`, `verifyAcceptConfirmation` returns `true`. -/
theorem verifyAcceptConfirmation_honest
    {hash : List Byte → List Byte} {extract : List Byte → List Byte → List Byte}
    {expand : List Byte → List Byte → ℕ → List Byte}
    {hashLen : ℕ} {innerRandom innerCHBody : List Byte}
    {withRandom : List Byte → List Byte} {serverRandom zRand conf finalRandom : List Byte}
    (hz : zeroServerRandomTail serverRandom = some zRand)
    (hconf : computeAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
      (withRandom zRand) = some conf)
    (hover : overwriteServerRandomTail serverRandom conf = some finalRandom) :
    verifyAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
      withRandom finalRandom = true := by
  simp only [verifyAcceptConfirmation, zeroServerRandomTail_overwrite hover, hz, hconf,
    drop_overwriteServerRandomTail hover, decide_true]

/-! ### 8. GREASE ECH Payload Synthesis (RFC 9849 §6.2.1, §10.10.4) -/

/-- Construct a GREASE `encrypted_client_hello` (`0xfe0d`) outer extension (RFC 9849 §6.2.1)
carrying a plausible `cipherSuite`, random `configId`, valid KEM `enc`, and random `payload`. -/
@[expose] def greaseECHExtension (cipherSuite : HpkeSymmetricCipherSuite) (configId : Byte)
    (enc randomPayload : List Byte) : Option TLSExtension :=
  (encodeECHClientHello (.outer cipherSuite configId enc randomPayload)).map (⟨echVersion, ·⟩)

/-- **GREASE ECH wire-length parity (RFC 9849 §§6.2.1, 10.10.4):** when `greaseEnc` matches the
real KEM encapsulation length `enc.length` and `greasePayload` has length `realPayload.length`
(`L + C`), the serialized GREASE `encrypted_client_hello` extension has the exact same wire byte
length as a real ECH extension. -/
theorem greaseECHExtension_length_eq
    {cs₁ cs₂ : HpkeSymmetricCipherSuite} {cid₁ cid₂ : Byte}
    {enc₁ enc₂ pay₁ pay₂ bs₁ bs₂ : List Byte} {ext₁ ext₂ : TLSExtension}
    (h₁ : greaseECHExtension cs₁ cid₁ enc₁ pay₁ = some ext₁)
    (h₂ : greaseECHExtension cs₂ cid₂ enc₂ pay₂ = some ext₂)
    (he₁ : encodeTLSExtension ext₁ = some bs₁)
    (he₂ : encodeTLSExtension ext₂ = some bs₂)
    (henc : enc₁.length = enc₂.length) (hpay : pay₁.length = pay₂.length) :
    bs₁.length = bs₂.length := by
  obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨d₂, hd₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  rw [encodeTLSExtension_length he₁, encodeTLSExtension_length he₂,
    encodeECHClientHello_outer_length hd₁, encodeECHClientHello_outer_length hd₂, henc, hpay]

end Cslib.Crypto.Protocols.Handshake.ECH
