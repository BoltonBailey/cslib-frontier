/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Primitives.KDF.ByteInterface
public import CslibFrontier.Crypto.Protocols.IoT.CBOR
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.FinEnum

/-!
# RFC 9528 EDHOC (SIGMA-I) and AuthKEM-EDHOC Protocol Specifications

This module defines the single canonical specifications for:

1. **Part A — Canonical byte-level RFC 9528 SHA-2/HKDF key schedule and exporter (`@[expose]`):**
   Scoped to **SHA-2/HKDF cipher suites and the single-expansion `EDHOC_KDF` path** in RFC 9528
   Section 4.1.2; RFC 9528 SHAKE/KMAC suites and the optional Appendix G long-plaintext path
   (`|PLAINTEXT_2| > 255 * HashLen`) are out of scope here.
   * `EDHOCLabel` (`0..10`, RFC 9528 Section 4.1.2, locator not verified): `KEYSTREAM_2`,
     `SALT_3e2m`, `MAC_2`, `K_3`, `IV_3`, `SALT_4e3m`, `MAC_3`, `PRK_out`, `K_4`, `IV_4`,
     `PRK_exporter`, with `edhocKDFInfo` formatting the deterministic CBOR sequence
     `(label, context, length)` and proved injectivity (`edhocKDFInfo_injective`).
   * Transcript hash pipeline (`edhocTH2`, `edhocContext2`, `edhocTH3`, `edhocContext3`,
     `edhocTH4`) binding `message_1`, `G_Y`, `C_R`, `ID_CRED_R`, `CRED_R`, `EAD_2`, `ID_CRED_I`,
     `CRED_I`, and `EAD_3`.
   * Single-expansion SHA-2/HKDF key schedule (`deriveEDHOCByteSchedule`) computing `PRK_2e`,
     `PRK_3e2m`, `PRK_4e3m`, `MAC_2`, `K_3`, `IV_3`, `MAC_3`, `PRK_out`, `PRK_exporter`, and
     `EDHOC_Exporter` for OSCORE Master Secret (`label = 0`) and Master Salt (`label = 1`),
     parameterized over `EDHOCHashKDF` (extending `Cslib.Crypto.KDF.ByteKDF` with transcript hash
     `hash`, instantiated with SHA-256 / HKDF-SHA-256 in
     `CslibFrontier.Crypto.Protocols.IoT.SHA256Suite`).
2. **Part B — Typed RFC 9528 EDHOC SIGMA-I 3-message handshake (`EDHOCSigmaScheme`):**
   * Ephemeral Diffie–Hellman over an additive `ZMod q`-module `G`, XOR-masked `message_2`
     (`KEYSTREAM_2`), AEAD-protected `message_3` (`Cslib.Crypto.NonceCipher`), signature-based
     authentication (`Cslib.Crypto.Signature.Scheme`) over role-separated MAC-binding payloads,
     and exact honest-run agreement (`edhocSigma_honest_agreement`).
3. **Part C — Typed `AuthKEM-EDHOC` KEM-authenticated 3-message handshake (`AuthKEMEDHOCScheme`):**
   * Signature-free post-quantum variant modeled on IETF LAKE `AuthKEM-EDHOC`
     (`draft-ietf-lake-authkem-edhoc`, locator not verified) with pre-known static peer KEM public
     keys (`pkR`, `pkI`), replacing signatures with three `Cslib.Crypto.KEM` encapsulations:
     ephemeral `kemE` into `PRK_2e`, static responder `kemR` into `PRK_3e2m` (implicit responder
     authentication), and static initiator `kemI` into `PRK_4e3m` (explicit initiator
     authentication via `MAC_3`), with exact honest-run agreement (`authKEMEDHOC_honest_agreement`).

## Main definitions

* `Cslib.Crypto.Protocols.IoT.EDHOCLabel`, `Cslib.Crypto.Protocols.IoT.edhocKDFInfo`,
  `Cslib.Crypto.Protocols.IoT.EDHOCHashKDF`, `Cslib.Crypto.Protocols.IoT.edhocKDF`,
  `Cslib.Crypto.Protocols.IoT.edhocExporter`,
  `Cslib.Crypto.Protocols.IoT.edhocExportOSCOREMasterSecret`,
  `Cslib.Crypto.Protocols.IoT.edhocExportOSCOREMasterSalt`,
  `Cslib.Crypto.Protocols.IoT.deriveEDHOCByteSchedule`: RFC 9528 §4.1.2 SHA-2/HKDF single-expansion
  byte-level KDF, transcript hashes, key schedule, and OSCORE exporter.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme`, `Cslib.Crypto.Protocols.IoT.EDHOCMsg1`,
  `Cslib.Crypto.Protocols.IoT.EDHOCMsg2`, `Cslib.Crypto.Protocols.IoT.EDHOCMsg3`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSession`, `Cslib.Crypto.Protocols.IoT.EDHOCSessionParams`:
  canonical 3-message EDHOC SIGMA-I protocol and shared session metadata.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme`, `Cslib.Crypto.Protocols.IoT.AuthKEMMsg1`,
  `Cslib.Crypto.Protocols.IoT.AuthKEMMsg2`, `Cslib.Crypto.Protocols.IoT.AuthKEMMsg3`:
  canonical 3-message `AuthKEM-EDHOC` protocol.

## Main results

* `Cslib.Crypto.Protocols.IoT.edhocKDFInfo_injective`: exact domain separation of `EDHOC_KDF`
  CBOR sequence inputs across `(label, context, length)`.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaScheme.edhocSigma_honest_agreement`: honest initiator and
  responder in `EDHOCSigmaScheme` agree on peer identity, EADs, transcript hashes, `PRK_out`,
  `PRK_exporter`, and exported OSCORE master secret and salt.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEDHOCScheme.authKEMEDHOC_honest_agreement`: honest initiator
  and responder in `AuthKEMEDHOCScheme` agree on all session outputs under `KEM.Correct` and
  `NonceCipher.Correct`.

## References

* G. Selander, J. Preuß Mattsson, and F. Palombini, *Ephemeral Diffie-Hellman Over COSE (EDHOC)*,
  IETF RFC 9528, March 2024, Sections 4–5 and Appendix A.1 (SHAKE/KMAC suites and the optional
  Appendix G long-plaintext path are out of scope).
* G. Selander, J. Preuß Mattsson, M. Serafin, M. Tiloca, and M. Vučinić, *Traces of Ephemeral
  Diffie-Hellman Over COSE (EDHOC)*, IETF RFC 9529, March 2024 (locator not verified).
* J. Preuß Mattsson et al., *KEM-based Authentication for EDHOC (AuthKEM-EDHOC)*, IETF LAKE WG
  draft (locator not verified).
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869].
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Probability

/-! ## Part A: Canonical Byte-Level RFC 9528 Key Schedule and Exporter -/

@[expose] section ByteLevel

/-- RFC 9528 Section 4.1.2 (locator not verified) `EDHOC_KDF` integer info labels `0..10`. -/
inductive EDHOCLabel where
  /-- Label `0`: `KEYSTREAM_2` (message 2 XOR keystream). -/
  | keystream2
  /-- Label `1`: `SALT_3e2m` (salt for `PRK_3e2m`). -/
  | salt3e2m
  /-- Label `2`: `MAC_2` (responder authentication tag). -/
  | mac2
  /-- Label `3`: `K_3` (message 3 AEAD key). -/
  | k3
  /-- Label `4`: `IV_3` (message 3 AEAD IV/nonce). -/
  | iv3
  /-- Label `5`: `SALT_4e3m` (salt for `PRK_4e3m`). -/
  | salt4e3m
  /-- Label `6`: `MAC_3` (initiator authentication tag). -/
  | mac3
  /-- Label `7`: `PRK_out` (session output PRK). -/
  | prkOut
  /-- Label `8`: `K_4` (message 4 AEAD key). -/
  | k4
  /-- Label `9`: `IV_4` (message 4 AEAD IV/nonce). -/
  | iv4
  /-- Label `10`: `PRK_exporter` (application exporter PRK). -/
  | prkExporter
  deriving DecidableEq, Repr

instance : FinEnum EDHOCLabel :=
  FinEnum.ofList
    [.keystream2, .salt3e2m, .mac2, .k3, .iv3, .salt4e3m, .mac3, .prkOut, .k4, .iv4, .prkExporter]
    (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Numeric RFC 9528 Section 4.1.2 code point for each `EDHOCLabel`. -/
def EDHOCLabel.toNat : EDHOCLabel → ℕ
  | .keystream2 => 0
  | .salt3e2m => 1
  | .mac2 => 2
  | .k3 => 3
  | .iv3 => 4
  | .salt4e3m => 5
  | .mac3 => 6
  | .prkOut => 7
  | .k4 => 8
  | .iv4 => 9
  | .prkExporter => 10

/-- Distinct `EDHOCLabel` values have distinct RFC 9528 integer codes. -/
theorem EDHOCLabel.toNat_injective : Function.Injective EDHOCLabel.toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Two `(EDHOCLabel, D)` PRF query keys with distinct labels compare unequal via `BEq`. -/
theorem edhocLabel_pair_beq_false {D : Type} [DecidableEq D] {l₁ l₂ : EDHOCLabel}
    (h : l₁ ≠ l₂) (d₁ d₂ : D) : ((l₁, d₁) == (l₂, d₂)) = false :=
  beq_eq_false_iff_ne.mpr fun hEq => h (congrArg Prod.fst hEq)

/-- Exact RFC 9528 Section 4.1.2 (locator not verified) `EDHOC_KDF` info parameter: the
deterministic CBOR sequence `(info_label : uint, context : bstr, length : uint)`. -/
def edhocKDFInfo (label : ℕ) (context : List Byte) (length : ℕ) : Option (List Byte) := do
  let lb ← cborUInt label
  let ctx ← cborBstr context
  let len ← cborUInt length
  pure (lb ++ ctx ++ len)

/-- Total byte wrapper for `edhocKDFInfo`, returning `[]` when an argument exceeds `256 ^ 4`. -/
def edhocKDFInfoBytes (label : ℕ) (context : List Byte) (length : ℕ) : List Byte :=
  (edhocKDFInfo label context length).getD []

/-- `edhocKDFInfo` succeeds iff `label`, `context.length`, and `length` are `< 256 ^ 4`. -/
@[simp, scoped grind =] theorem edhocKDFInfo_isSome_iff {label : ℕ} {context : List Byte}
    {length : ℕ} :
    (edhocKDFInfo label context length).isSome ↔
      label < 256 ^ 4 ∧ context.length < 256 ^ 4 ∧ length < 256 ^ 4 := by
  unfold edhocKDFInfo
  simp only [Option.bind_eq_bind, Option.pure_def, Option.isSome_iff_exists,
    Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨_, lb, hlb, ctx, hctx, len, hlen, rfl⟩
    exact ⟨cborUInt_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨lb, hlb⟩),
      cborBstr_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨ctx, hctx⟩),
      cborUInt_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨len, hlen⟩)⟩
  · rintro ⟨hlb, hctx, hlen⟩
    obtain ⟨lb, hlb'⟩ := Option.isSome_iff_exists.mp (cborUInt_isSome_iff.mpr hlb)
    obtain ⟨ctx, hctx'⟩ := Option.isSome_iff_exists.mp (cborBstr_isSome_iff.mpr hctx)
    obtain ⟨len, hlen'⟩ := Option.isSome_iff_exists.mp (cborUInt_isSome_iff.mpr hlen)
    exact ⟨_, lb, hlb', ctx, hctx', len, hlen', rfl⟩

/-- Exact domain separation of `edhocKDFInfo`: equal CBOR sequences determine identical
`(label, context, length)` triples. -/
theorem edhocKDFInfo_injective {l₁ l₂ len₁ len₂ : ℕ} {c₁ c₂ out : List Byte}
    (h₁ : edhocKDFInfo l₁ c₁ len₁ = some out) (h₂ : edhocKDFInfo l₂ c₂ len₂ = some out) :
    l₁ = l₂ ∧ c₁ = c₂ ∧ len₁ = len₂ := by
  unfold edhocKDFInfo at h₁ h₂
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  obtain ⟨lb₁, hlb₁, ctx₁, hctx₁, ln₁, hln₁, rfl⟩ := h₁
  obtain ⟨lb₂, hlb₂, ctx₂, hctx₂, ln₂, hln₂, heq⟩ := h₂
  have h1 : lb₁ ++ (ctx₁ ++ ln₁) = lb₂ ++ (ctx₂ ++ ln₂) := by
    simpa only [List.append_assoc] using heq.symm
  obtain ⟨rfl, h2⟩ := cborUInt_append_inj hlb₁ hlb₂ h1
  obtain ⟨rfl, h3⟩ := cborBstr_append_inj hctx₁ hctx₂ h2
  have h3' : ln₁ ++ [] = ln₂ ++ [] := by simpa only [List.append_nil] using h3
  obtain ⟨rfl, _⟩ := cborUInt_append_inj hln₁ hln₂ h3'
  exact ⟨rfl, rfl, rfl⟩

/-- Byte-level transcript hash and HKDF ciphersuite bundle for RFC 9528 Section 4.1.2 (locator not
verified) SHA-2/HKDF EDHOC suites, extending `Cslib.Crypto.KDF.ByteKDF` (`extract`, `expand`,
`digestLen`, and `maxExpandLen`) with the transcript hash function `hash`. RFC 9528 SHAKE/KMAC
suites are out of scope here. -/
structure EDHOCHashKDF extends KDF.ByteKDF where
  /-- Cryptographic hash function `H`. -/
  hash : List Byte → List Byte
  /-- Every hash output has length `digestLen`. -/
  hash_length : ∀ m, (hash m).length = digestLen

attribute [simp, scoped grind =] EDHOCHashKDF.hash_length

/-- RFC 9528 Section 4.1.2 single-expansion `EDHOC_KDF(PRK, label, context, length)` for SHA-2/HKDF
suites, returning `none` when `length > suite.maxExpandLen` (`255 * suite.digestLen` for HKDF; the
optional Appendix G long-plaintext path is out of scope). -/
def edhocKDF (suite : EDHOCHashKDF) (prk : List Byte) (label : ℕ) (context : List Byte)
    (length : ℕ) : Option (List Byte) :=
  suite.expand prk (edhocKDFInfoBytes label context length) length

/-- `edhocKDF` returns `some` of length `length` when `length ≤ suite.maxExpandLen`, and `none`
otherwise. -/
@[simp, scoped grind =] theorem length_edhocKDF (suite : EDHOCHashKDF) (prk : List Byte)
    (label : ℕ) (context : List Byte) (length : ℕ) :
    (edhocKDF suite prk label context length).map List.length =
      if length ≤ suite.maxExpandLen then some length else none :=
  suite.expand_length _ _ _

/-- RFC 9528 Section 4.2 `EDHOC_Exporter(exporter_label, context, length)` expanding from
`PRK_exporter`, returning `none` when `length > suite.maxExpandLen`. -/
def edhocExporter (suite : EDHOCHashKDF) (prkExporter : List Byte) (exporterLabel : ℕ)
    (context : List Byte) (length : ℕ) : Option (List Byte) :=
  edhocKDF suite prkExporter exporterLabel context length

/-- `edhocExporter` returns `some` of length `length` when `length ≤ suite.maxExpandLen`, and
`none` otherwise. -/
@[simp, scoped grind =] theorem length_edhocExporter (suite : EDHOCHashKDF)
    (prkExporter : List Byte) (exporterLabel : ℕ) (context : List Byte) (length : ℕ) :
    (edhocExporter suite prkExporter exporterLabel context length).map List.length =
      if length ≤ suite.maxExpandLen then some length else none :=
  length_edhocKDF suite prkExporter exporterLabel context length

/-- RFC 9528 Appendix A.1 (locator not verified) OSCORE Master Secret export
`EDHOC_Exporter(0, h'', keyLen)`. -/
def edhocExportOSCOREMasterSecret (suite : EDHOCHashKDF) (prkExporter : List Byte)
    (keyLen : ℕ := 16) : Option (List Byte) :=
  edhocExporter suite prkExporter 0 [] keyLen

/-- RFC 9528 Appendix A.1 (locator not verified) OSCORE Master Salt export
`EDHOC_Exporter(1, h'', saltLen)`. -/
def edhocExportOSCOREMasterSalt (suite : EDHOCHashKDF) (prkExporter : List Byte)
    (saltLen : ℕ := 8) : Option (List Byte) :=
  edhocExporter suite prkExporter 1 [] saltLen

/-- `edhocExportOSCOREMasterSecret` returns `some` of length `keyLen` when
`keyLen ≤ suite.maxExpandLen`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_edhocExportOSCOREMasterSecret (suite : EDHOCHashKDF)
    (prkExporter : List Byte) (keyLen : ℕ) :
    (edhocExportOSCOREMasterSecret suite prkExporter keyLen).map List.length =
      if keyLen ≤ suite.maxExpandLen then some keyLen else none :=
  length_edhocExporter suite prkExporter 0 [] keyLen

/-- `edhocExportOSCOREMasterSalt` returns `some` of length `saltLen` when
`saltLen ≤ suite.maxExpandLen`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_edhocExportOSCOREMasterSalt (suite : EDHOCHashKDF)
    (prkExporter : List Byte) (saltLen : ℕ) :
    (edhocExportOSCOREMasterSalt suite prkExporter saltLen).map List.length =
      if saltLen ≤ suite.maxExpandLen then some saltLen else none :=
  length_edhocExporter suite prkExporter 1 [] saltLen

/-- RFC 9528 Section 5.3.2 (locator not verified) transcript hash `TH_2 = H(G_Y, H(message_1))`
using CBOR byte-string framing. -/
def edhocTH2 (suite : EDHOCHashKDF) (gY msg1 : List Byte) : List Byte :=
  suite.hash (cborBstrBytes gY ++ cborBstrBytes (suite.hash msg1))

private example (suite : EDHOCHashKDF) (gY msg1 : List Byte) :
    (edhocTH2 suite gY msg1).length = suite.digestLen := by
  grind [edhocTH2]

/-- RFC 9528 Section 5.3.2 (locator not verified) `context_2` sequence
`C_R || ID_CRED_R || TH_2 || CRED_R [|| EAD_2]` with CBOR framing. -/
def edhocContext2 (cR idCredR th2 credR : List Byte) (ead2 : Option (List Byte)) : List Byte :=
  cborBstrBytes cR ++ cborBstrBytes idCredR ++ cborBstrBytes th2 ++ cborBstrBytes credR ++
    match ead2 with
    | none => []
    | some e => cborBstrBytes e

/-- Modeled transcript hash `TH_3 = H(TH_2, PLAINTEXT_2, CRED_R)` following RFC 9528 Section
5.3.2 / 5.4.2 (locator not verified) using abstract CBOR byte-string framing around each field
(in the wire format, `PLAINTEXT_2` is an unboxed CBOR sequence rather than a single `bstr`). -/
def edhocTH3 (suite : EDHOCHashKDF) (th2 plaintext2 credR : List Byte) : List Byte :=
  suite.hash (cborBstrBytes th2 ++ cborBstrBytes plaintext2 ++ cborBstrBytes credR)

/-- RFC 9528 Section 5.4.2 (locator not verified) `context_3` sequence
`ID_CRED_I || TH_3 || CRED_I [|| EAD_3]` with CBOR framing. -/
def edhocContext3 (idCredI th3 credI : List Byte) (ead3 : Option (List Byte)) : List Byte :=
  cborBstrBytes idCredI ++ cborBstrBytes th3 ++ cborBstrBytes credI ++
    match ead3 with
    | none => []
    | some e => cborBstrBytes e

/-- Modeled transcript hash `TH_4 = H(TH_3, PLAINTEXT_3, CRED_I)` following RFC 9528 Section 5.4.2
(locator not verified) using abstract CBOR byte-string framing around each field (in the wire
format, `PLAINTEXT_3` is an unboxed CBOR sequence rather than a single `bstr`). -/
def edhocTH4 (suite : EDHOCHashKDF) (th3 plaintext3 credI : List Byte) : List Byte :=
  suite.hash (cborBstrBytes th3 ++ cborBstrBytes plaintext3 ++ cborBstrBytes credI)

/-- Input record for the byte-level RFC 9528 Section 4.1.2 SHA-2/HKDF EDHOC key schedule
(single-expansion path; SHAKE/KMAC suites and optional Appendix G long-plaintext chunking are out
of scope). Setting `ikm3e2m` or `ikm4e3m` to `none` models signature-only authentication
(`PRK_3e2m = PRK_2e` / `PRK_4e3m = PRK_3e2m`), while `some ss` mixes static DH or AuthKEM shared
secrets into `PRK_3e2m` / `PRK_4e3m`. -/
structure EDHOCByteInputs where
  /-- Encoded `message_1` bytes. -/
  msg1 : List Byte
  /-- Responder ephemeral key share `G_Y` (or ephemeral KEM ciphertext in AuthKEM-EDHOC). -/
  gY : List Byte
  /-- Ephemeral shared secret `G_XY` (or `ssE`). -/
  gXY : List Byte
  /-- Responder connection identifier `C_R`. -/
  cR : List Byte
  /-- Responder credential identifier `ID_CRED_R`. -/
  idCredR : List Byte
  /-- Responder credential `CRED_R`. -/
  credR : List Byte
  /-- Optional external authorization data `EAD_2`. -/
  ead2 : Option (List Byte)
  /-- Optional static responder secret (`G_RX` or AuthKEM `ssR`) mixed into `PRK_3e2m`. -/
  ikm3e2m : Option (List Byte)
  /-- Message 2 plaintext bytes `PLAINTEXT_2`. -/
  plaintext2 : List Byte
  /-- Initiator credential identifier `ID_CRED_I`. -/
  idCredI : List Byte
  /-- Initiator credential `CRED_I`. -/
  credI : List Byte
  /-- Optional external authorization data `EAD_3`. -/
  ead3 : Option (List Byte)
  /-- Optional static initiator secret (`G_IY` or AuthKEM `ssI`) mixed into `PRK_4e3m`. -/
  ikm4e3m : Option (List Byte)
  /-- Message 3 plaintext bytes `PLAINTEXT_3`. -/
  plaintext3 : List Byte
  /-- AEAD key byte length (e.g. `16`). -/
  aeadKeyLen : ℕ := 16
  /-- AEAD IV byte length (e.g. `13`). -/
  aeadIVLen : ℕ := 13
  /-- MAC_2 / MAC_3 byte length (e.g. `8` or `16`). -/
  macLen : ℕ := 8
  /-- Exported OSCORE Master Secret length in bytes (`16`). -/
  oscoreKeyLen : ℕ := 16
  /-- Exported OSCORE Master Salt length in bytes (`8`). -/
  oscoreSaltLen : ℕ := 8
  deriving DecidableEq, Repr

/-- Derived byte-level RFC 9528 Section 4.1.2 SHA-2/HKDF EDHOC key schedule (single-expansion path)
and OSCORE exporter outputs. -/
structure EDHOCByteSchedule where
  /-- `TH_2`. -/
  th2 : List Byte
  /-- `PRK_2e = Extract(TH_2, G_XY)`. -/
  prk2e : List Byte
  /-- `KEYSTREAM_2 = EDHOC_KDF(PRK_2e, 0, TH_2, |PLAINTEXT_2|)`. -/
  keystream2 : List Byte
  /-- `SALT_3e2m = EDHOC_KDF(PRK_2e, 1, TH_2, hashLen)`. -/
  salt3e2m : List Byte
  /-- `PRK_3e2m`. -/
  prk3e2m : List Byte
  /-- `MAC_2 = EDHOC_KDF(PRK_3e2m, 2, context_2, macLen)`. -/
  mac2 : List Byte
  /-- `CIPHERTEXT_2 = XOR(PLAINTEXT_2, KEYSTREAM_2)`. -/
  ciphertext2 : List Byte
  /-- `TH_3`. -/
  th3 : List Byte
  /-- `K_3 = EDHOC_KDF(PRK_3e2m, 3, TH_3, aeadKeyLen)`. -/
  k3 : List Byte
  /-- `IV_3 = EDHOC_KDF(PRK_3e2m, 4, TH_3, aeadIVLen)`. -/
  iv3 : List Byte
  /-- `SALT_4e3m = EDHOC_KDF(PRK_3e2m, 5, TH_3, hashLen)`. -/
  salt4e3m : List Byte
  /-- `PRK_4e3m`. -/
  prk4e3m : List Byte
  /-- `MAC_3 = EDHOC_KDF(PRK_4e3m, 6, context_3, macLen)`. -/
  mac3 : List Byte
  /-- `TH_4`. -/
  th4 : List Byte
  /-- `PRK_out = EDHOC_KDF(PRK_4e3m, 7, TH_4, hashLen)`. -/
  prkOut : List Byte
  /-- `PRK_exporter = EDHOC_KDF(PRK_out, 10, [], hashLen)`. -/
  prkExporter : List Byte
  /-- Exported OSCORE Master Secret. -/
  oscoreMasterSecret : List Byte
  /-- Exported OSCORE Master Salt. -/
  oscoreMasterSalt : List Byte
  deriving DecidableEq, Repr

/-- Derive the byte-level RFC 9528 Section 4.1.2 SHA-2/HKDF EDHOC key schedule (single-expansion
path) and OSCORE exports from `inp`, returning `none` if any requested KDF output length exceeds
`suite.maxExpandLen` (`255 * suite.digestLen` for HKDF suites). RFC 9528 SHAKE/KMAC suites and the
optional Appendix G long-plaintext path are out of scope. -/
def deriveEDHOCByteSchedule (suite : EDHOCHashKDF) (inp : EDHOCByteInputs) :
    Option EDHOCByteSchedule := do
  let th2 := edhocTH2 suite inp.gY inp.msg1
  let prk2e := suite.extract th2 inp.gXY
  let keystream2 ← edhocKDF suite prk2e EDHOCLabel.keystream2.toNat th2 inp.plaintext2.length
  let salt3e2m ← edhocKDF suite prk2e EDHOCLabel.salt3e2m.toNat th2 suite.digestLen
  let prk3e2m := match inp.ikm3e2m with
    | none => prk2e
    | some ss => suite.extract salt3e2m ss
  let ctx2 := edhocContext2 inp.cR inp.idCredR th2 inp.credR inp.ead2
  let mac2 ← edhocKDF suite prk3e2m EDHOCLabel.mac2.toNat ctx2 inp.macLen
  let ciphertext2 := xorBytes inp.plaintext2 keystream2
  let th3 := edhocTH3 suite th2 inp.plaintext2 inp.credR
  let k3 ← edhocKDF suite prk3e2m EDHOCLabel.k3.toNat th3 inp.aeadKeyLen
  let iv3 ← edhocKDF suite prk3e2m EDHOCLabel.iv3.toNat th3 inp.aeadIVLen
  let salt4e3m ← edhocKDF suite prk3e2m EDHOCLabel.salt4e3m.toNat th3 suite.digestLen
  let prk4e3m := match inp.ikm4e3m with
    | none => prk3e2m
    | some ss => suite.extract salt4e3m ss
  let ctx3 := edhocContext3 inp.idCredI th3 inp.credI inp.ead3
  let mac3 ← edhocKDF suite prk4e3m EDHOCLabel.mac3.toNat ctx3 inp.macLen
  let th4 := edhocTH4 suite th3 inp.plaintext3 inp.credI
  let prkOut ← edhocKDF suite prk4e3m EDHOCLabel.prkOut.toNat th4 suite.digestLen
  let prkExporter ← edhocKDF suite prkOut EDHOCLabel.prkExporter.toNat [] suite.digestLen
  let masterSecret ← edhocExportOSCOREMasterSecret suite prkExporter inp.oscoreKeyLen
  let masterSalt ← edhocExportOSCOREMasterSalt suite prkExporter inp.oscoreSaltLen
  pure ⟨th2, prk2e, keystream2, salt3e2m, prk3e2m, mac2, ciphertext2, th3, k3, iv3, salt4e3m,
    prk4e3m, mac3, th4, prkOut, prkExporter, masterSecret, masterSalt⟩

/-- XOR-unmasking `ciphertext2` with `keystream2` recovers `plaintext2` exactly on any valid
derived `EDHOCByteSchedule`. -/
theorem edhocByteSchedule_unmask_ciphertext2 {suite : EDHOCHashKDF} {inp : EDHOCByteInputs}
    {sc : EDHOCByteSchedule} (h : deriveEDHOCByteSchedule suite inp = some sc) :
    xorBytes sc.ciphertext2 sc.keystream2 = inp.plaintext2 := by
  simp only [deriveEDHOCByteSchedule, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ks2, hks2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact xorBytes_cancel_right (KDF.ByteKDF.length_of_expand_eq_some hks2).symm.le

end ByteLevel

/-! ## Part B: Typed RFC 9528 EDHOC SIGMA-I 3-Message Handshake -/

section TypedProtocols

/-- Authentication role tag separating responder (`message_2`) and initiator (`message_3`)
signatures in EDHOC SIGMA-I. -/
inductive EDHOCRole where
  /-- Responder signing in `message_2`. -/
  | responder
  /-- Initiator signing in `message_3`. -/
  | initiator
  deriving DecidableEq, Repr

instance : FinEnum EDHOCRole :=
  FinEnum.ofList [.responder, .initiator] (by rintro (_ | _) <;> decide)

/-- Typed RFC 9528 `message_1`: method, ciphersuite, ephemeral DH share `G_X`, connection ID `C_I`,
and external authorization data `EAD_1`. -/
structure EDHOCMsg1 (G CID EAD : Type) where
  /-- Authentication method identifier. -/
  method : ℕ
  /-- Selected cipher suite identifier. -/
  suite : ℕ
  /-- Initiator ephemeral DH public key `G_X = x • g`. -/
  gX : G
  /-- Initiator connection identifier `C_I`. -/
  cI : CID
  /-- External authorization data `EAD_1`. -/
  ead1 : EAD
  deriving DecidableEq

/-- Typed plaintext protected inside RFC 9528 `message_2`. -/
structure EDHOCPlaintext2 (CID Cred Sig EAD : Type) where
  /-- Responder connection identifier `C_R`. -/
  cR : CID
  /-- Responder credential identifier `ID_CRED_R`. -/
  idCredR : Cred
  /-- Responder signature `Signature_or_MAC_2`. -/
  sig2 : Sig
  /-- Responder external authorization data `EAD_2`. -/
  ead2 : EAD
  deriving DecidableEq

/-- Typed RFC 9528 `message_2`: responder ephemeral share `G_Y` and XOR-masked `CIPHERTEXT_2`. -/
structure EDHOCMsg2 (G PT2 : Type) where
  /-- Responder ephemeral DH public key `G_Y = y • g`. -/
  gY : G
  /-- Masked `CIPHERTEXT_2 = mask2(KEYSTREAM_2, PLAINTEXT_2)`. -/
  ciphertext2 : PT2
  deriving DecidableEq

/-- Typed plaintext AEAD-encrypted inside RFC 9528 `message_3`. -/
structure EDHOCPlaintext3 (Cred Sig EAD : Type) where
  /-- Initiator credential identifier `ID_CRED_I`. -/
  idCredI : Cred
  /-- Initiator signature `Signature_or_MAC_3`. -/
  sig3 : Sig
  /-- Initiator external authorization data `EAD_3`. -/
  ead3 : EAD
  deriving DecidableEq

/-- Typed RFC 9528 `message_3`: AEAD ciphertext `CIPHERTEXT_3`. -/
structure EDHOCMsg3 (CT3 : Type) where
  /-- AEAD ciphertext encrypting `EDHOCPlaintext3` under `(K_3, IV_3)` with AAD `TH_3`. -/
  ciphertext3 : CT3
  deriving DecidableEq

/-- Role-tagged signing payload `(role, contextHash, mac)` signed in `message_2` and `message_3`,
matching RFC 9528 COSE `Sig_structure` binding both the context (`TH`, `ID_CRED`, `CRED`, `EAD`)
and the symmetric `MAC_2` / `MAC_3` tag. -/
structure EDHOCSignMsg (D K : Type) where
  /-- Role separating `message_2` (responder) and `message_3` (initiator) signatures. -/
  role : EDHOCRole
  /-- Context digest binding transcript hash, credential ID, credential, and EAD. -/
  contextDigest : D
  /-- Symmetric authentication tag `MAC_2` or `MAC_3`. -/
  macTag : K
  deriving DecidableEq

/-- Completed EDHOC session state produced by both `EDHOCSigmaScheme` and `AuthKEMEDHOCScheme`,
carrying authenticated peer identity, bound EADs, transcript hashes, `PRK_out`, `PRK_exporter`,
and exported OSCORE Master Secret and Master Salt. -/
structure EDHOCSession (Cred EAD K D : Type) where
  /-- Authenticated peer credential identifier. -/
  peerIdCred : Cred
  /-- Bound responder `EAD_2`. -/
  ead2 : EAD
  /-- Bound initiator `EAD_3`. -/
  ead3 : EAD
  /-- Transcript hash `TH_2`. -/
  th2 : D
  /-- Transcript hash `TH_3`. -/
  th3 : D
  /-- Transcript hash `TH_4`. -/
  th4 : D
  /-- Session output key `PRK_out`. -/
  prkOut : K
  /-- Exporter key `PRK_exporter`. -/
  prkExporter : K
  /-- Exported OSCORE Master Secret (`EDHOC_Exporter(0, "", keyLen)`). -/
  oscoreMasterSecret : K
  /-- Exported OSCORE Master Salt (`EDHOC_Exporter(1, "", saltLen)`). -/
  oscoreMasterSalt : K
  deriving DecidableEq

/-- Fixed public handshake metadata shared across EDHOC SIGMA-I and `AuthKEM-EDHOC` sessions. -/
structure EDHOCSessionParams (CID Cred EAD : Type) where
  /-- Authentication method identifier. -/
  method : ℕ
  /-- Selected cipher suite identifier. -/
  suite : ℕ
  /-- Initiator connection identifier `C_I`. -/
  cI : CID
  /-- Responder connection identifier `C_R`. -/
  cR : CID
  /-- Initiator credential identifier `ID_CRED_I`. -/
  idCredI : Cred
  /-- Responder credential identifier `ID_CRED_R`. -/
  idCredR : Cred
  /-- Initiator `EAD_1`. -/
  ead1 : EAD
  /-- Responder `EAD_2`. -/
  ead2 : EAD
  /-- Initiator `EAD_3`. -/
  ead3 : EAD

/-- Canonical typed RFC 9528 EDHOC SIGMA-I 3-message handshake scheme over an additive
`ZMod q`-module `G`, signature scheme `Signature.Scheme`, and AEAD `NonceCipher`. -/
structure EDHOCSigmaScheme (G : Type) (q : ℕ) (K D CID Cred EAD PK SK Sig CT3 : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Signature scheme authenticating `EDHOCSignMsg D K`. -/
  sigScheme : Signature.Scheme PK SK (EDHOCSignMsg D K) Sig
  /-- Hash for `TH_2 = H(G_Y, message_1)`. -/
  hashTH2 : G → EDHOCMsg1 G CID EAD → D
  /-- Context digest for `message_2` binding `(C_R, ID_CRED_R, TH_2, EAD_2)`. -/
  hashCtx2 : CID → Cred → D → EAD → D
  /-- Hash for `TH_3 = H(TH_2, PLAINTEXT_2)`. -/
  hashTH3 : D → EDHOCPlaintext2 CID Cred Sig EAD → D
  /-- Context digest for `message_3` binding `(ID_CRED_I, TH_3, EAD_3)`. -/
  hashCtx3 : Cred → D → EAD → D
  /-- Hash for `TH_4 = H(TH_3, PLAINTEXT_3)`. -/
  hashTH4 : D → EDHOCPlaintext3 Cred Sig EAD → D
  /-- `PRK_2e = HKDF-Extract(TH_2, G_XY)`. -/
  extractDH : D → G → K
  /-- `EDHOC_KDF(prk, label, contextDigest)`. -/
  expand : K → EDHOCLabel → D → K
  /-- `EDHOC_Exporter(prkExporter, exporterLabel)` deriving OSCORE Master Secret (`0`) and
  Master Salt (`1`). -/
  exportKey : K → Bool → K
  /-- Empty context digest constant `H("")` used for `PRK_exporter`. -/
  emptyDigest : D
  /-- Symmetric keystream involution modeling `XOR(PLAINTEXT_2, KEYSTREAM_2)`. -/
  mask2 : K → EDHOCPlaintext2 CID Cred Sig EAD → EDHOCPlaintext2 CID Cred Sig EAD
  /-- AEAD protecting `message_3` with external AAD `TH_3` and nonce `IV_3`. -/
  aead3 : NonceCipher K (EDHOCPlaintext3 Cred Sig EAD) D CT3 K

namespace EDHOCSigmaScheme

variable {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  (S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)

/-- Initiator step 1: emit `message_1` with ephemeral share `x • g`. -/
@[expose] def init1 (method suite : ℕ) (x : ZMod q) (cI : CID) (ead1 : EAD) :
    EDHOCMsg1 G CID EAD :=
  ⟨method, suite, x • S.g, cI, ead1⟩

/-- Responder intermediate state retained between sending `message_2` and receiving `message_3`. -/
structure RespState (G K D CID Cred EAD : Type) where
  /-- Responder ephemeral secret `y`. -/
  y : ZMod q
  /-- Initiator `message_1`. -/
  msg1 : EDHOCMsg1 G CID EAD
  /-- Transcript hash `TH_2`. -/
  th2 : D
  /-- Transcript hash `TH_3`. -/
  th3 : D
  /-- Responder `EAD_2`. -/
  ead2 : EAD
  /-- Derived `PRK_3e2m` (equal to `PRK_2e` in SIGMA-I). -/
  prk3e2m : K
  /-- Message 3 AEAD key `K_3`. -/
  k3 : K
  /-- Message 3 AEAD nonce `IV_3`. -/
  iv3 : K

/-- Responder step 1: given `msg1` and a chosen responder signature `sig2` (or sampled via
`resp1`), construct `message_2` and intermediate responder state. -/
@[expose] def resp1WithSig (y : ZMod q) (cR : CID) (idCredR : Cred) (ead2 : EAD)
    (msg1 : EDHOCMsg1 G CID EAD) (sig2 : Sig) :
    EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) × RespState (q := q) G K D CID Cred EAD :=
  let gY := y • S.g
  let th2 := S.hashTH2 gY msg1
  let prk2e := S.extractDH th2 (y • msg1.gX)
  let ks2 := S.expand prk2e .keystream2 th2
  let pt2 : EDHOCPlaintext2 CID Cred Sig EAD := ⟨cR, idCredR, sig2, ead2⟩
  let ct2 := S.mask2 ks2 pt2
  let th3 := S.hashTH3 th2 pt2
  let k3 := S.expand prk2e .k3 th3
  let iv3 := S.expand prk2e .iv3 th3
  (⟨gY, ct2⟩, ⟨y, msg1, th2, th3, ead2, prk2e, k3, iv3⟩)

/-- Responder step 1 (probabilistic): compute `TH_2`, `PRK_2e`, `MAC_2`, sign with `skR`, and
produce `message_2` plus retained responder state. -/
@[expose] def resp1 (skR : SK) (y : ZMod q) (cR : CID) (idCredR : Cred) (ead2 : EAD)
    (msg1 : EDHOCMsg1 G CID EAD) :
    ProbComp (EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) ×
      RespState (q := q) G K D CID Cred EAD) := do
  let gY := y • S.g
  let th2 := S.hashTH2 gY msg1
  let prk2e := S.extractDH th2 (y • msg1.gX)
  let ctx2 := S.hashCtx2 cR idCredR th2 ead2
  let mac2 := S.expand prk2e .mac2 ctx2
  let sig2 ← S.sigScheme.sign skR ⟨.responder, ctx2, mac2⟩
  return S.resp1WithSig y cR idCredR ead2 msg1 sig2

/-- Initiator step 2 (given `sig3`): verify `message_2`, emit `message_3`, and output the
completed `EDHOCSession` (`none` if responder signature verification fails). -/
@[expose] def init2WithSig (pkR : PK) (x : ZMod q) (idCredI : Cred) (ead3 : EAD)
    (msg1 : EDHOCMsg1 G CID EAD) (msg2 : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD))
    (sig3 : Sig) : Option (EDHOCMsg3 CT3 × EDHOCSession Cred EAD K D) :=
  let th2 := S.hashTH2 msg2.gY msg1
  let prk2e := S.extractDH th2 (x • msg2.gY)
  let ks2 := S.expand prk2e .keystream2 th2
  let pt2 := S.mask2 ks2 msg2.ciphertext2
  let ctx2 := S.hashCtx2 pt2.cR pt2.idCredR th2 pt2.ead2
  let mac2 := S.expand prk2e .mac2 ctx2
  if S.sigScheme.verify pkR ⟨.responder, ctx2, mac2⟩ pt2.sig2 then
    let th3 := S.hashTH3 th2 pt2
    let k3 := S.expand prk2e .k3 th3
    let iv3 := S.expand prk2e .iv3 th3
    let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨idCredI, sig3, ead3⟩
    let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
    let th4 := S.hashTH4 th3 pt3
    let prkOut := S.expand prk2e .prkOut th4
    let prkExp := S.expand prkOut .prkExporter S.emptyDigest
    some (⟨ct3⟩,
      ⟨pt2.idCredR, pt2.ead2, ead3, th2, th3, th4, prkOut, prkExp,
        S.exportKey prkExp false, S.exportKey prkExp true⟩)
  else
    none

/-- Initiator step 2 (probabilistic): verify responder's `sig2`, compute `MAC_3`, sign with `skI`,
encrypt `message_3`, and output the completed `EDHOCSession`. -/
@[expose] def init2 (pkR : PK) (skI : SK) (x : ZMod q) (idCredI : Cred) (ead3 : EAD)
    (msg1 : EDHOCMsg1 G CID EAD) (msg2 : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD)) :
    ProbComp (Option (EDHOCMsg3 CT3 × EDHOCSession Cred EAD K D)) := do
  let th2 := S.hashTH2 msg2.gY msg1
  let prk2e := S.extractDH th2 (x • msg2.gY)
  let ks2 := S.expand prk2e .keystream2 th2
  let pt2 := S.mask2 ks2 msg2.ciphertext2
  let ctx2 := S.hashCtx2 pt2.cR pt2.idCredR th2 pt2.ead2
  let mac2 := S.expand prk2e .mac2 ctx2
  if S.sigScheme.verify pkR ⟨.responder, ctx2, mac2⟩ pt2.sig2 then
    let th3 := S.hashTH3 th2 pt2
    let ctx3 := S.hashCtx3 idCredI th3 ead3
    let mac3 := S.expand prk2e .mac3 ctx3
    let sig3 ← S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩
    return S.init2WithSig pkR x idCredI ead3 msg1 msg2 sig3
  else
    return none

/-- Responder step 2: AEAD-decrypt `message_3`, verify initiator's `sig3` over `(ctx3, MAC_3)`,
and output the completed `EDHOCSession`. -/
@[expose] def resp2 (pkI : PK) (st : RespState (q := q) G K D CID Cred EAD)
    (msg3 : EDHOCMsg3 CT3) : Option (EDHOCSession Cred EAD K D) :=
  match S.aead3.decrypt st.k3 msg3.ciphertext3 st.th3 st.iv3 with
  | none => none
  | some pt3 =>
    let ctx3 := S.hashCtx3 pt3.idCredI st.th3 pt3.ead3
    let mac3 := S.expand st.prk3e2m .mac3 ctx3
    if S.sigScheme.verify pkI ⟨.initiator, ctx3, mac3⟩ pt3.sig3 then
      let th4 := S.hashTH4 st.th3 pt3
      let prkOut := S.expand st.prk3e2m .prkOut th4
      let prkExp := S.expand prkOut .prkExporter S.emptyDigest
      some ⟨pt3.idCredI, st.ead2, pt3.ead3, st.th2, st.th3, th4, prkOut, prkExp,
        S.exportKey prkExp false, S.exportKey prkExp true⟩
    else
      none

/-- **Exact honest-run agreement for RFC 9528 EDHOC SIGMA-I:** whenever `mask2` is an involution,
`aead3` is correct, and both `sig2` and `sig3` verify, honest initiator and responder accept with
identical transcript hashes (`TH_2`, `TH_3`, `TH_4`), bound EADs (`EAD_2`, `EAD_3`), peer
credential identifiers (`ID_CRED_R` / `ID_CRED_I`), `PRK_out`, `PRK_exporter`, and exported OSCORE
Master Secret and Master Salt. -/
theorem edhocSigma_honest_agreement
    (hmask : ∀ k pt, S.mask2 k (S.mask2 k pt) = pt)
    (haead : S.aead3.Correct)
    (pkR pkI : PK) (method suite : ℕ) (x y : ZMod q)
    (cI cR : CID) (idCredI idCredR : Cred) (ead1 ead2 ead3 : EAD)
    (sig2 sig3 : Sig)
    (hver2 :
      let msg1 := S.init1 method suite x cI ead1
      let th2 := S.hashTH2 (y • S.g) msg1
      let prk2e := S.extractDH th2 ((x * y) • S.g)
      let ctx2 := S.hashCtx2 cR idCredR th2 ead2
      S.sigScheme.verify pkR ⟨.responder, ctx2, S.expand prk2e .mac2 ctx2⟩ sig2 = true)
    (hver3 :
      let msg1 := S.init1 method suite x cI ead1
      let th2 := S.hashTH2 (y • S.g) msg1
      let prk2e := S.extractDH th2 ((x * y) • S.g)
      let th3 := S.hashTH3 th2 ⟨cR, idCredR, sig2, ead2⟩
      let ctx3 := S.hashCtx3 idCredI th3 ead3
      S.sigScheme.verify pkI ⟨.initiator, ctx3, S.expand prk2e .mac3 ctx3⟩ sig3 = true) :
    let msg1 := S.init1 method suite x cI ead1
    let (msg2, stR) := S.resp1WithSig y cR idCredR ead2 msg1 sig2
    ∃ msg3 sessI sessR,
      S.init2WithSig pkR x idCredI ead3 msg1 msg2 sig3 = some (msg3, sessI) ∧
      S.resp2 pkI stR msg3 = some sessR ∧
      sessI.peerIdCred = idCredR ∧
      sessR.peerIdCred = idCredI ∧
      sessI.ead2 = sessR.ead2 ∧
      sessI.ead3 = sessR.ead3 ∧
      sessI.th2 = sessR.th2 ∧
      sessI.th3 = sessR.th3 ∧
      sessI.th4 = sessR.th4 ∧
      sessI.prkOut = sessR.prkOut ∧
      sessI.prkExporter = sessR.prkExporter ∧
      sessI.oscoreMasterSecret = sessR.oscoreMasterSecret ∧
      sessI.oscoreMasterSalt = sessR.oscoreMasterSalt := by
  dsimp only [init1] at hver2 hver3 ⊢
  have hdh : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
  have hdhR : y • (x • S.g) = (x * y) • S.g := by rw [smul_smul, mul_comm]
  let msg1 : EDHOCMsg1 G CID EAD := ⟨method, suite, x • S.g, cI, ead1⟩
  let th2 := S.hashTH2 (y • S.g) msg1
  let prk2e := S.extractDH th2 ((x * y) • S.g)
  let pt2 : EDHOCPlaintext2 CID Cred Sig EAD := ⟨cR, idCredR, sig2, ead2⟩
  let th3 := S.hashTH3 th2 pt2
  let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨idCredI, sig3, ead3⟩
  let ct3 := S.aead3.encrypt (S.expand prk2e .k3 th3) pt3 th3 (S.expand prk2e .iv3 th3)
  let th4 := S.hashTH4 th3 pt3
  let prkOut := S.expand prk2e .prkOut th4
  let prkExp := S.expand prkOut .prkExporter S.emptyDigest
  let sessI : EDHOCSession Cred EAD K D :=
    ⟨idCredR, ead2, ead3, th2, th3, th4, prkOut, prkExp,
      S.exportKey prkExp false, S.exportKey prkExp true⟩
  let sessR : EDHOCSession Cred EAD K D :=
    ⟨idCredI, ead2, ead3, th2, th3, th4, prkOut, prkExp,
      S.exportKey prkExp false, S.exportKey prkExp true⟩
  refine ⟨⟨ct3⟩, sessI, sessR, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [resp1WithSig, init2WithSig, msg1, th2, prk2e, pt2, th3, pt3, ct3, th4, prkOut,
      prkExp, sessI, hdh, hdhR, hmask, hver2, ↓reduceIte]
  · dsimp only [resp1WithSig, resp2, msg1, th2, prk2e, pt2, th3, pt3, ct3, th4, prkOut, prkExp,
      sessR]
    rw [hdhR, haead]
    simp only [hver3, ↓reduceIte]

end EDHOCSigmaScheme

/-! ## Part C: Typed `AuthKEM-EDHOC` KEM-Authenticated 3-Message Handshake -/

/-- Typed `AuthKEM-EDHOC` `message_1`: ephemeral KEM public key `pkE`, CID, and `EAD_1`. -/
structure AuthKEMMsg1 (PKE CID EAD : Type) where
  /-- Authentication method identifier. -/
  method : ℕ
  /-- Selected cipher suite identifier. -/
  suite : ℕ
  /-- Initiator ephemeral KEM public key `pkE`. -/
  pkE : PKE
  /-- Initiator connection identifier `C_I`. -/
  cI : CID
  /-- External authorization data `EAD_1`. -/
  ead1 : EAD
  deriving DecidableEq

/-- Plaintext XOR-masked inside `AuthKEM-EDHOC` `message_2`, carrying `ctI` (encapsulation to
initiator's static KEM public key `pkI`). -/
structure AuthKEMPlaintext2 (CID Cred CTI EAD : Type) where
  /-- Responder connection identifier `C_R`. -/
  cR : CID
  /-- Responder credential identifier `ID_CRED_R`. -/
  idCredR : Cred
  /-- KEM ciphertext `ctI` encapsulating `ssI` to initiator's static public key `pkI`. -/
  ctI : CTI
  /-- Responder external authorization data `EAD_2`. -/
  ead2 : EAD
  deriving DecidableEq

/-- Typed `AuthKEM-EDHOC` `message_2`: ephemeral KEM ciphertext `ctE` and masked `ciphertext2`. -/
structure AuthKEMMsg2 (CTE PT2 : Type) where
  /-- Ephemeral KEM ciphertext `ctE` encapsulating `ssE` to `pkE`. -/
  ctE : CTE
  /-- Masked `CIPHERTEXT_2 = mask2(KEYSTREAM_2, PLAINTEXT_2)`. -/
  ciphertext2 : PT2
  deriving DecidableEq

/-- Plaintext AEAD-encrypted inside `AuthKEM-EDHOC` `message_3`, carrying explicit authentication
tag `MAC_3` computed under `PRK_4e3m`. -/
structure AuthKEMPlaintext3 (Cred K EAD : Type) where
  /-- Initiator credential identifier `ID_CRED_I`. -/
  idCredI : Cred
  /-- Explicit initiator authentication tag `MAC_3 = Expand(PRK_4e3m, .mac3, ctx3)`. -/
  mac3 : K
  /-- Initiator external authorization data `EAD_3`. -/
  ead3 : EAD
  deriving DecidableEq

/-- Typed `AuthKEM-EDHOC` `message_3`: static responder KEM ciphertext `ctR` (mixed into
`PRK_3e2m`) and AEAD-encrypted `ciphertext3`. -/
structure AuthKEMMsg3 (CTR CT3 : Type) where
  /-- Static responder KEM ciphertext `ctR` encapsulating `ssR` to `pkR`. -/
  ctR : CTR
  /-- AEAD ciphertext encrypting `AuthKEMPlaintext3` under `(K_3, IV_3)` with AAD `TH_3`. -/
  ciphertext3 : CT3
  deriving DecidableEq

/-- Canonical typed `AuthKEM-EDHOC` 3-message KEM-authenticated handshake scheme replacing
signatures with three `Cslib.Crypto.KEM` instances (`kemE`, `kemR`, `kemI`) chained into
`PRK_2e`, `PRK_3e2m`, and `PRK_4e3m`. -/
structure AuthKEMEDHOCScheme
    (PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 : Type) where
  /-- Ephemeral KEM providing forward secrecy (`ssE` → `PRK_2e`). -/
  kemE : KEM PKE SKE CTE SS
  /-- Responder static KEM providing implicit responder authentication (`ssR` → `PRK_3e2m`). -/
  kemR : KEM PKR SKR CTR SS
  /-- Initiator static KEM providing explicit initiator authentication (`ssI` → `PRK_4e3m`). -/
  kemI : KEM PKI SKI CTI SS
  /-- Hash for `TH_2 = H(ctE, message_1)`. -/
  hashTH2 : CTE → AuthKEMMsg1 PKE CID EAD → D
  /-- Hash for `TH_3 = H(TH_2, PLAINTEXT_2, ctR)`. -/
  hashTH3 : D → AuthKEMPlaintext2 CID Cred CTI EAD → CTR → D
  /-- Context digest for `MAC_3` binding `(ID_CRED_I, TH_3, EAD_3)`. -/
  hashCtx3 : Cred → D → EAD → D
  /-- Hash for `TH_4 = H(TH_3, PLAINTEXT_3)`. -/
  hashTH4 : D → AuthKEMPlaintext3 Cred K EAD → D
  /-- `PRK_2e = Extract(TH_2, ssE)`. -/
  extract2e : D → SS → K
  /-- `PRK_3e2m = Extract(SALT_3e2m, ssR)` and `PRK_4e3m = Extract(SALT_4e3m, ssI)`. -/
  extractNext : K → SS → K
  /-- `EDHOC_KDF(prk, label, contextDigest)`. -/
  expand : K → EDHOCLabel → D → K
  /-- `EDHOC_Exporter(prkExporter, isSalt)`. -/
  exportKey : K → Bool → K
  /-- Empty digest `H("")` for `PRK_exporter`. -/
  emptyDigest : D
  /-- Keystream XOR involution for `message_2`. -/
  mask2 : K → AuthKEMPlaintext2 CID Cred CTI EAD → AuthKEMPlaintext2 CID Cred CTI EAD
  /-- AEAD protecting `message_3`. -/
  aead3 : NonceCipher K (AuthKEMPlaintext3 Cred K EAD) D CT3 K

namespace AuthKEMEDHOCScheme

variable {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 : Type}
  (S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3)

/-- Retained responder state between `message_2` and `message_3` in `AuthKEM-EDHOC`. -/
structure RespState (CID Cred CTI SS K D EAD : Type) where
  /-- Transcript hash `TH_2`. -/
  th2 : D
  /-- Plaintext of `message_2` (needed for `TH_3`). -/
  pt2 : AuthKEMPlaintext2 CID Cred CTI EAD
  /-- Derived `SALT_3e2m = Expand(PRK_2e, .salt3e2m, TH_2)`. -/
  salt3e2m : K
  /-- Shared secret `ssI` encapsulated to initiator's static public key `pkI`. -/
  ssI : SS

/-- `AuthKEM-EDHOC` responder step 1 (deterministic given ephemeral/static encapsulations). -/
@[expose] def resp1Det (cR : CID) (idCredR : Cred) (ead2 : EAD)
    (msg1 : AuthKEMMsg1 PKE CID EAD) (encE : CTE × SS) (encI : CTI × SS) :
    AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) ×
      RespState CID Cred CTI SS K D EAD :=
  let th2 := S.hashTH2 encE.1 msg1
  let prk2e := S.extract2e th2 encE.2
  let ks2 := S.expand prk2e .keystream2 th2
  let salt3e2m := S.expand prk2e .salt3e2m th2
  let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨cR, idCredR, encI.1, ead2⟩
  (⟨encE.1, S.mask2 ks2 pt2⟩, ⟨th2, pt2, salt3e2m, encI.2⟩)

/-- `AuthKEM-EDHOC` initiator step 2 (deterministic given static responder encapsulation `encR`). -/
@[expose] def init2Det (skE : SKE) (skI : SKI) (idCredI : Cred) (ead3 : EAD)
    (msg1 : AuthKEMMsg1 PKE CID EAD)
    (msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD))
    (encR : CTR × SS) : Option (AuthKEMMsg3 CTR CT3 × EDHOCSession Cred EAD K D) :=
  match S.kemE.decaps skE msg2.ctE with
  | none => none
  | some ssE =>
    let th2 := S.hashTH2 msg2.ctE msg1
    let prk2e := S.extract2e th2 ssE
    let ks2 := S.expand prk2e .keystream2 th2
    let pt2 := S.mask2 ks2 msg2.ciphertext2
    match S.kemI.decaps skI pt2.ctI with
    | none => none
    | some ssI =>
      let salt3e2m := S.expand prk2e .salt3e2m th2
      let prk3e2m := S.extractNext salt3e2m encR.2
      let th3 := S.hashTH3 th2 pt2 encR.1
      let k3 := S.expand prk3e2m .k3 th3
      let iv3 := S.expand prk3e2m .iv3 th3
      let salt4e3m := S.expand prk3e2m .salt4e3m th3
      let prk4e3m := S.extractNext salt4e3m ssI
      let ctx3 := S.hashCtx3 idCredI th3 ead3
      let mac3 := S.expand prk4e3m .mac3 ctx3
      let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
      let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
      let th4 := S.hashTH4 th3 pt3
      let prkOut := S.expand prk4e3m .prkOut th4
      let prkExp := S.expand prkOut .prkExporter S.emptyDigest
      some (⟨encR.1, ct3⟩,
        ⟨pt2.idCredR, pt2.ead2, ead3, th2, th3, th4, prkOut, prkExp,
          S.exportKey prkExp false, S.exportKey prkExp true⟩)

/-- `AuthKEM-EDHOC` responder step 2: decapsulate `ctR` into `PRK_3e2m`, decrypt `message_3`,
mix `ssI` into `PRK_4e3m`, verify `MAC_3`, and output the completed `EDHOCSession`. -/
@[expose] def resp2 [DecidableEq K] (skR : SKR) (st : RespState CID Cred CTI SS K D EAD)
    (msg3 : AuthKEMMsg3 CTR CT3) : Option (EDHOCSession Cred EAD K D) :=
  match S.kemR.decaps skR msg3.ctR with
  | none => none
  | some ssR =>
    let prk3e2m := S.extractNext st.salt3e2m ssR
    let th3 := S.hashTH3 st.th2 st.pt2 msg3.ctR
    let k3 := S.expand prk3e2m .k3 th3
    let iv3 := S.expand prk3e2m .iv3 th3
    match S.aead3.decrypt k3 msg3.ciphertext3 th3 iv3 with
    | none => none
    | some pt3 =>
      let salt4e3m := S.expand prk3e2m .salt4e3m th3
      let prk4e3m := S.extractNext salt4e3m st.ssI
      let ctx3 := S.hashCtx3 pt3.idCredI th3 pt3.ead3
      let expectedMac3 := S.expand prk4e3m .mac3 ctx3
      if pt3.mac3 = expectedMac3 then
        let th4 := S.hashTH4 th3 pt3
        let prkOut := S.expand prk4e3m .prkOut th4
        let prkExp := S.expand prkOut .prkExporter S.emptyDigest
        some ⟨pt3.idCredI, st.pt2.ead2, pt3.ead3, st.th2, th3, th4, prkOut, prkExp,
          S.exportKey prkExp false, S.exportKey prkExp true⟩
      else
        none

/-- **Exact honest-run agreement for `AuthKEM-EDHOC`:** under `KEM.Correct` on `kemE`, `kemR`,
`kemI`, `NonceCipher.Correct` on `aead3`, and involution `mask2`, honest initiator and responder
complete the 3-message handshake and output identical transcript hashes, bound EADs, peer
identities, `PRK_out`, `PRK_exporter`, and exported OSCORE keys. -/
theorem authKEMEDHOC_honest_agreement [DecidableEq K]
    (hE : S.kemE.Correct) (hR : S.kemR.Correct) (hI : S.kemI.Correct)
    (hmask : ∀ k pt, S.mask2 k (S.mask2 k pt) = pt)
    (haead : S.aead3.Correct)
    {keysE : PKE × SKE} (hkeysE : keysE ∈ (ProbComp.eval S.kemE.keyGen).support)
    {keysR : PKR × SKR} (hkeysR : keysR ∈ (ProbComp.eval S.kemR.keyGen).support)
    {keysI : PKI × SKI} (hkeysI : keysI ∈ (ProbComp.eval S.kemI.keyGen).support)
    {encE : CTE × SS} (hencE : encE ∈ (ProbComp.eval (S.kemE.encaps keysE.1)).support)
    {encR : CTR × SS} (hencR : encR ∈ (ProbComp.eval (S.kemR.encaps keysR.1)).support)
    {encI : CTI × SS} (hencI : encI ∈ (ProbComp.eval (S.kemI.encaps keysI.1)).support)
    (method suite : ℕ) (cI cR : CID) (idCredI idCredR : Cred) (ead1 ead2 ead3 : EAD) :
    let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨method, suite, keysE.1, cI, ead1⟩
    let (msg2, stR) := S.resp1Det cR idCredR ead2 msg1 encE encI
    ∃ msg3 sessI sessR,
      S.init2Det keysE.2 keysI.2 idCredI ead3 msg1 msg2 encR = some (msg3, sessI) ∧
      S.resp2 keysR.2 stR msg3 = some sessR ∧
      sessI.peerIdCred = idCredR ∧
      sessR.peerIdCred = idCredI ∧
      sessI.ead2 = sessR.ead2 ∧
      sessI.ead3 = sessR.ead3 ∧
      sessI.th2 = sessR.th2 ∧
      sessI.th3 = sessR.th3 ∧
      sessI.th4 = sessR.th4 ∧
      sessI.prkOut = sessR.prkOut ∧
      sessI.prkExporter = sessR.prkExporter ∧
      sessI.oscoreMasterSecret = sessR.oscoreMasterSecret ∧
      sessI.oscoreMasterSalt = sessR.oscoreMasterSalt := by
  dsimp only
  have hdE := hE keysE hkeysE encE hencE
  have hdR := hR keysR hkeysR encR hencR
  have hdI := hI keysI hkeysI encI hencI
  let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨method, suite, keysE.1, cI, ead1⟩
  let th2 := S.hashTH2 encE.1 msg1
  let prk2e := S.extract2e th2 encE.2
  let salt3e2m := S.expand prk2e .salt3e2m th2
  let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨cR, idCredR, encI.1, ead2⟩
  let prk3e2m := S.extractNext salt3e2m encR.2
  let th3 := S.hashTH3 th2 pt2 encR.1
  let salt4e3m := S.expand prk3e2m .salt4e3m th3
  let prk4e3m := S.extractNext salt4e3m encI.2
  let mac3 := S.expand prk4e3m .mac3 (S.hashCtx3 idCredI th3 ead3)
  let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
  let ct3 := S.aead3.encrypt (S.expand prk3e2m .k3 th3) pt3 th3 (S.expand prk3e2m .iv3 th3)
  let th4 := S.hashTH4 th3 pt3
  let prkOut := S.expand prk4e3m .prkOut th4
  let prkExp := S.expand prkOut .prkExporter S.emptyDigest
  let sessI : EDHOCSession Cred EAD K D :=
    ⟨idCredR, ead2, ead3, th2, th3, th4, prkOut, prkExp,
      S.exportKey prkExp false, S.exportKey prkExp true⟩
  let sessR : EDHOCSession Cred EAD K D :=
    ⟨idCredI, ead2, ead3, th2, th3, th4, prkOut, prkExp,
      S.exportKey prkExp false, S.exportKey prkExp true⟩
  refine ⟨⟨encR.1, ct3⟩, sessI, sessR, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  · simp only [resp1Det, init2Det, msg1, th2, prk2e, salt3e2m, pt2, prk3e2m, th3, salt4e3m,
      prk4e3m, mac3, pt3, ct3, th4, prkOut, prkExp, sessI, hdE, hdI, hmask]
  · dsimp only [resp1Det, resp2, msg1, th2, prk2e, salt3e2m, pt2, prk3e2m, th3, salt4e3m,
      prk4e3m, mac3, pt3, ct3, th4, prkOut, prkExp, sessR]
    rw [hdR]
    dsimp only
    rw [haead]
    simp only [↓reduceIte]

end AuthKEMEDHOCScheme

end TypedProtocols

end Cslib.Crypto.Protocols.IoT
