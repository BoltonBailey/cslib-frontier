/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# RFC 9605 Secure Frame (SFrame): Wire Format, Key Derivation, AEAD, and Key Ratchet

This module formalizes the canonical byte-level specification and functional correctness of
**SFrame** (E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024; primary text
verified at `https://www.rfc-editor.org/rfc/rfc9605.txt`), reusing the repository's canonical
RFC 5869 HKDF (`Cslib.Crypto.HKDF`), FIPS 198-1 HMAC (`Cslib.Crypto.HMAC`), FIPS 197 AES-128
(`Cslib.Crypto.AES`), RFC 8017 big-endian codecs (`Cslib.Crypto.i2osp`, `Cslib.Crypto.os2ip`),
byte-wise XOR (`Cslib.Crypto.xorBytes`), ASCII label encoding (`Cslib.Crypto.asciiBytes`), and
nonce-based AEAD syntax (`Cslib.Crypto.NonceCipher`):

1. **Cipher Suites (RFC 9605, Section 4.5, Table 1, and Section 8.1, Table 2):**
   `CipherSuite` enumerates all five IANA-registered RFC 9605 cipher suites
   (`AES_128_CTR_HMAC_SHA256_80` / `_64` / `_32`, `AES_128_GCM_SHA256_128`, and
   `AES_256_GCM_SHA512_128`) with exact `(suiteId, Nh, Nka, Nk, Nn, Nt)` parameters and tag bit
   lengths `τ ∈ {32, 64, 80, 128}`.
2. **Variable-Length SFrame Header (RFC 9605, Section 4.3, Figures 3-4):**
   `Header`, `encodeHeader`, `parseHeader`, and `decodeHeader` implement the exact config-byte
   bit layout (`X` [bit 7, extended KID flag], `K` [bits 6..4, KID or `KLEN - 1`], `Y` [bit 3,
   extended CTR flag], `C` [bits 2..0, CTR or `CLEN - 1`]) with minimal big-endian encoding of
   `KID` and `CTR` in `0 ≤ v < 2^64`. `encodeHeader` validates `Header.Valid` (`kid, ctr < 2^64`)
   and returns `none` on out-of-range fields so values `≥ 2^64` never truncate modulo `2^64`. We
   prove exact domain characterization (`encodeHeader_isSome_iff`, `encodeHeader_eq_none_iff`),
   prefix-free parsing (`parseHeader_encodeHeader_append`, `parseHeader_of_encodeHeader_append`),
   two-sided canonical round-trips (`decodeHeader_encodeHeader`, `encodeHeader_decodeHeader`),
   prefix-free injectivity (`encodeHeader_append_inj`), and header byte-length bounds
   `1 ≤ len ≤ 17`.
3. **HKDF Key & Salt Derivation and Label Domain Separation (RFC 9605, Section 4.4.2):**
   `sframeKeyLabel`, `sframeSaltLabel`, `sframeRatchetLabel`, `deriveSecret`, and `deriveKeySalt`
   implement `"SFrame 1.0 Secret key " || I2OSP(KID, 8) || I2OSP(cipher_suite, 2)` and
   `"SFrame 1.0 Secret salt " || I2OSP(KID, 8) || I2OSP(cipher_suite, 2)` over `HKDF-SHA256` and
   `HKDF-SHA512`, proving pairwise label separation (`sframeKeyLabel_ne_sframeSaltLabel`,
   `sframeKeyLabel_ne_sframeRatchetLabel`, `sframeSaltLabel_ne_sframeRatchetLabel`), label
   injectivity (`sframeKeyLabel_injective`, `sframeSaltLabel_injective`), and exact derived key
   and salt lengths.
4. **Salt-XOR Counter Nonce and Header+Metadata AAD Framing (RFC 9605, Sections 4.4.3–4.4.4):**
   `deriveNonce` (`xor(sframe_salt, I2OSP(CTR, Nn))`, validating `salt.length = nonceLen`) and
   `frameAAD` (`header || metadata`), proving exact domain characterization
   (`deriveNonce_isSome_iff`), nonce length preservation (`deriveNonce_length`), exact counter
   injectivity (`deriveNonce_injective`), and unambiguous header+metadata AAD injectivity
   (`frameAAD_injective`).
5. **Truncated-Tag `AES-128-CTR + HMAC-SHA256` AEAD and SFrame Framing (RFC 9605, Section 4.5.1):**
   `deriveCtrHmacSubkeys`, `aes128CtrKeystream`, `aes128CtrCrypt`, `computeCtrHmacTag`,
   `ctrHmacEncrypt`, `ctrHmacDecrypt`, `sframeEncryptWith`, `sframeDecryptWith`,
   `sframeCtrHmacEncrypt`, and `sframeCtrHmacDecrypt`, validating provisioned key/salt lengths
   (`AEAD.Nk`, `AEAD.Nn`), positive tag length (`0 < tagLen ≤ 32`), and the 32-bit AES-CTR
   block-counter uniqueness cap `2^36 = 16 * 2^32` bytes (`aes128CtrBlock_injective`,
   `ctrHmacEncrypt_isSome_iff`, `ctrHmacEncrypt_eq_none_of_length_gt`), and proving exact
   decryption correctness both generically for any `NonceCipher.Correct` base AEAD and concretely
   for the RFC 9605 Section 4.5.1 truncated-tag cipher suites (`0x0001`, `0x0002`, `0x0003`).
6. **Epoch / KID Forward-Secure Key Ratcheting (RFC 9605, Sections 5.1-5.2):**
   `ratchetBaseKey`, `ratchetBaseKeyIter`, `senderKeysKid`, and `mlsKid` formalize the Sender Keys
   HKDF ratchet `base_key[i+1] = HKDF-Expand(HKDF-Extract("", base_key[i]), "SFrame 1.0 Ratchet",
   Nh)` together with bounds-checked Sender Keys and MLS bit-packed `KID` layouts (`senderKeysKid`
   enforcing `rBits ≤ 64` and `keyGen < 2^(64 - rBits)`, and `mlsKid` enforcing
   `sBits + eBits ≤ 64`, `senderIndex < 2^sBits`, and `context < 2^(64 - (sBits + eBits))`, so
   neither `senderIndex` carries into `context` bits nor `KID` exceeds `2^64`), together with exact
   field-extraction, injectivity, and Figure 7 / Figure 8 agreement identities.

As a deliberate model boundary, this module specifies executable byte-level SFrame algorithms and
structural correctness; constant-time tag comparison, hardware timing, and GCM multiplication for
suites `0x0004`/`0x0005` are outside this module (for `0x0004`/`0x0005`, key/salt/nonce/AAD
derivation and generic `NonceCipher` framing are provided). The low-level helpers
`aes128CtrKeystream` and `aes128CtrCrypt` are total over arbitrary `List Byte` inputs, while the
RFC 9605 Section 4.5.1 AEAD entry points `ctrHmacEncrypt` and `ctrHmacDecrypt` enforce the exact
32-bit block-counter uniqueness bound `2^36 = 16 * 2^32` bytes (left implicit in RFC 9605
Section 4.5.1's `AES-CTR.Encrypt` pseudocode) together with `nonce.length = 12` and
`0 < tagLen ≤ 32`. Multi-user confidentiality, truncated-tag forgery, forward-secrecy reductions,
and defensive counterexamples live in the companion modules under
`CslibFrontier/Crypto/Protocols/SFrame/`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.CipherSuite`: the five IANA-registered RFC 9605 cipher suites and
  their constants (`suiteId`, `hashLen`, `encKeyLen`, `keyLen`, `nonceLen`, `tagLen`, `tagBits`).
* `Cslib.Crypto.Protocols.SFrame.Header`, `Header.Valid`, `encodeHeader`, `parseHeader`,
  `decodeHeader`: RFC 9605 Section 4.3 variable-length SFrame header codec.
* `Cslib.Crypto.Protocols.SFrame.sframeKeyLabel`, `sframeSaltLabel`, `sframeRatchetLabel`,
  `KeyMaterial`, `deriveSecret`, `deriveKeySalt`: RFC 9605 Section 4.4.2 HKDF key/salt derivation.
* `Cslib.Crypto.Protocols.SFrame.deriveNonce`, `frameAAD`: RFC 9605 Section 4.4.3 salt-XOR nonce
  and header+metadata AAD framing.
* `Cslib.Crypto.Protocols.SFrame.deriveCtrHmacSubkeys`, `aes128CtrKeystream`, `aes128CtrCrypt`,
  `computeCtrHmacTag`, `ctrHmacEncrypt`, `ctrHmacDecrypt`, `sframeEncryptWith`,
  `sframeDecryptWith`, `sframeCtrHmacEncrypt`, `sframeCtrHmacDecrypt`: RFC 9605 Section 4.5.1
  synthetic truncated-tag AEAD and end-to-end SFrame framing.
* `Cslib.Crypto.Protocols.SFrame.ratchetBaseKey`, `ratchetBaseKeyIter`, `senderKeysKid`,
  `mlsKid`: RFC 9605 Sections 5.1–5.2 key ratcheting and Sender Keys / MLS `KID` packing.

## Main results

* `Cslib.Crypto.Protocols.SFrame.CipherSuite.fromId_suiteId`: exact cipher-suite ID round-trip.
* `Cslib.Crypto.Protocols.SFrame.encodeHeader_isSome_iff`,
  `Cslib.Crypto.Protocols.SFrame.encodeHeader_eq_none_iff`,
  `Cslib.Crypto.Protocols.SFrame.parseHeader_encodeHeader_append`,
  `Cslib.Crypto.Protocols.SFrame.parseHeader_of_encodeHeader_append`,
  `Cslib.Crypto.Protocols.SFrame.decodeHeader_encodeHeader`,
  `Cslib.Crypto.Protocols.SFrame.encodeHeader_decodeHeader`,
  `Cslib.Crypto.Protocols.SFrame.encodeHeader_append_inj`,
  `Cslib.Crypto.Protocols.SFrame.length_encodeHeader_bounds`: bounds-checked header domain,
  canonical round-trip, prefix-freeness, and `1..17` byte-length bounds.
* `Cslib.Crypto.Protocols.SFrame.sframeKeyLabel_ne_sframeSaltLabel`,
  `Cslib.Crypto.Protocols.SFrame.sframeKeyLabel_ne_sframeRatchetLabel`,
  `Cslib.Crypto.Protocols.SFrame.sframeSaltLabel_ne_sframeRatchetLabel`,
  `Cslib.Crypto.Protocols.SFrame.sframeKeyLabel_injective`,
  `Cslib.Crypto.Protocols.SFrame.sframeSaltLabel_injective`,
  `Cslib.Crypto.Protocols.SFrame.deriveKeySalt_lengths`: HKDF label domain separation and exact
  derived key/salt lengths.
* `Cslib.Crypto.Protocols.SFrame.deriveNonce_isSome_iff`,
  `Cslib.Crypto.Protocols.SFrame.deriveNonce_length`,
  `Cslib.Crypto.Protocols.SFrame.deriveNonce_injective`,
  `Cslib.Crypto.Protocols.SFrame.frameAAD_injective`: salt-length-checked counter-to-nonce domain,
  length preservation, injectivity, and unambiguous header+metadata AAD binding.
* `Cslib.Crypto.Protocols.SFrame.aes128Ctr_numBlocks_le`,
  `Cslib.Crypto.Protocols.SFrame.aes128CtrBlock_injective`,
  `Cslib.Crypto.Protocols.SFrame.ctrHmacEncrypt_isSome_iff`,
  `Cslib.Crypto.Protocols.SFrame.ctrHmacEncrypt_eq_none_of_length_gt`,
  `Cslib.Crypto.Protocols.SFrame.ctrHmacDecrypt_ctrHmacEncrypt`,
  `Cslib.Crypto.Protocols.SFrame.ctrHmacDecrypt_sound`,
  `Cslib.Crypto.Protocols.SFrame.ctrHmacDecrypt_eq_none_of_tag_ne`,
  `Cslib.Crypto.Protocols.SFrame.sframeEncryptWith_isSome_iff`,
  `Cslib.Crypto.Protocols.SFrame.sframeDecryptWith_sound`,
  `Cslib.Crypto.Protocols.SFrame.sframeDecryptWith_encryptWith`,
  `Cslib.Crypto.Protocols.SFrame.sframeCtrHmacDecrypt_encrypt`: counter-block injectivity,
  exact domain characterization, decryption correctness, key/salt/plaintext length validation
  soundness, and full-tag authentication soundness.
* `Cslib.Crypto.Protocols.SFrame.length_ratchetBaseKey`,
  `Cslib.Crypto.Protocols.SFrame.senderKeysKid_isSome_iff`,
  `Cslib.Crypto.Protocols.SFrame.senderKeysKid_lt_two_pow_64`,
  `Cslib.Crypto.Protocols.SFrame.senderKeysKid_extract`,
  `Cslib.Crypto.Protocols.SFrame.senderKeysKid_injective`,
  `Cslib.Crypto.Protocols.SFrame.senderKeysKid_eq_mlsKid`,
  `Cslib.Crypto.Protocols.SFrame.mlsKid_isSome_iff`,
  `Cslib.Crypto.Protocols.SFrame.mlsKid_lt_two_pow_64`,
  `Cslib.Crypto.Protocols.SFrame.mlsKid_extract`,
  `Cslib.Crypto.Protocols.SFrame.mlsKid_injective`: ratchet length invariant and bounds-checked
  `KID` domain characterization, 64-bit bounds, field extraction, injectivity, and Figure 7 /
  Figure 8 agreement.

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.2–4.5, 5.1–5.2, 8.1, and Appendix C (primary text verified).
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2–2.3.
* [National Institute of Standards and Technology, *Advanced Encryption Standard (AES)*, FIPS PUB
  197, May 2023][NIST2023FIPS197], Section 5.1.
* [National Institute of Standards and Technology, *The Keyed-Hash Message Authentication Code
  (HMAC)*, FIPS PUB 198-1, July 2008][NISTFIPS1981], Sections 3–4.
* [K. Moriarty, B. Kaliski, J. Jonsson, and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Sections 4.1–4.2.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Crypto.HKDF Cslib.Crypto.HMAC Cslib.Crypto.AES

/-! ## 1. RFC 9605 Cipher Suites (Section 4.5, Table 1, and Section 8.1, Table 2) -/

/-- The five IANA-registered SFrame 1.0 cipher suites (RFC 9605, Section 4.5, Table 1, and
Section 8.1, Table 2). -/
inductive CipherSuite where
  /-- `0x0001`: `AES_128_CTR_HMAC_SHA256_80` (`Nh = 32`, `Nka = 16`, `Nk = 48`, `Nn = 12`,
  `Nt = 10`, 80-bit truncated HMAC-SHA-256 tag). -/
  | aes128CtrHmacSha256_80
  /-- `0x0002`: `AES_128_CTR_HMAC_SHA256_64` (`Nh = 32`, `Nka = 16`, `Nk = 48`, `Nn = 12`,
  `Nt = 8`, 64-bit truncated HMAC-SHA-256 tag). -/
  | aes128CtrHmacSha256_64
  /-- `0x0003`: `AES_128_CTR_HMAC_SHA256_32` (`Nh = 32`, `Nka = 16`, `Nk = 48`, `Nn = 12`,
  `Nt = 4`, 32-bit truncated HMAC-SHA-256 tag). -/
  | aes128CtrHmacSha256_32
  /-- `0x0004`: `AES_128_GCM_SHA256_128` (`Nh = 32`, `Nk = 16`, `Nn = 12`, `Nt = 16`, 128-bit
  GCM tag). -/
  | aes128GcmSha256_128
  /-- `0x0005`: `AES_256_GCM_SHA512_128` (`Nh = 64`, `Nk = 32`, `Nn = 12`, `Nt = 16`, 128-bit
  GCM tag). -/
  | aes256GcmSha512_128
  deriving DecidableEq, Repr

namespace CipherSuite

/-- IANA 16-bit numeric identifier for `s` (RFC 9605, Section 8.1, Table 2). -/
def suiteId : CipherSuite → ℕ
  | aes128CtrHmacSha256_80 => 0x0001
  | aes128CtrHmacSha256_64 => 0x0002
  | aes128CtrHmacSha256_32 => 0x0003
  | aes128GcmSha256_128 => 0x0004
  | aes256GcmSha512_128 => 0x0005

/-- Parse a 16-bit IANA SFrame cipher-suite identifier (RFC 9605, Section 8.1, Table 2). -/
def fromId : ℕ → Option CipherSuite
  | 0x0001 => some aes128CtrHmacSha256_80
  | 0x0002 => some aes128CtrHmacSha256_64
  | 0x0003 => some aes128CtrHmacSha256_32
  | 0x0004 => some aes128GcmSha256_128
  | 0x0005 => some aes256GcmSha512_128
  | _ => none

/-- `Hash.Nh`: HKDF hash digest length in bytes (RFC 9605, Section 4.5, Table 1). -/
def hashLen : CipherSuite → ℕ
  | aes256GcmSha512_128 => 64
  | _ => 32

/-- `AEAD.Nka`: underlying AES-CTR encryption subkey length in bytes (`some 16` for CTR+HMAC
suites, `none` for GCM suites; RFC 9605, Section 4.5, Table 1). -/
def encKeyLen : CipherSuite → Option ℕ
  | aes128CtrHmacSha256_80 => some 16
  | aes128CtrHmacSha256_64 => some 16
  | aes128CtrHmacSha256_32 => some 16
  | aes128GcmSha256_128 => none
  | aes256GcmSha512_128 => none

/-- `AEAD.Nk`: total derived `sframe_key` length in bytes (RFC 9605, Section 4.5, Table 1). -/
def keyLen : CipherSuite → ℕ
  | aes128CtrHmacSha256_80 => 48
  | aes128CtrHmacSha256_64 => 48
  | aes128CtrHmacSha256_32 => 48
  | aes128GcmSha256_128 => 16
  | aes256GcmSha512_128 => 32

/-- `AEAD.Nn`: nonce and `sframe_salt` length in bytes (`12` for all RFC 9605 suites; Section 4.5,
Table 1). -/
def nonceLen : CipherSuite → ℕ
  | _ => 12

/-- `AEAD.Nt`: authentication tag overhead in bytes (RFC 9605, Section 4.5, Table 1). -/
def tagLen : CipherSuite → ℕ
  | aes128CtrHmacSha256_80 => 10
  | aes128CtrHmacSha256_64 => 8
  | aes128CtrHmacSha256_32 => 4
  | aes128GcmSha256_128 => 16
  | aes256GcmSha512_128 => 16

/-- Authentication tag length in bits (`8 * s.tagLen`, taking values in `{32, 64, 80, 128}`). -/
def tagBits (s : CipherSuite) : ℕ := 8 * s.tagLen

/-- Whether `s` uses SHA-512 (rather than SHA-256) for HKDF. -/
def usesSHA512 : CipherSuite → Bool
  | aes256GcmSha512_128 => true
  | _ => false

/-- Whether `s` is one of the Section 4.5.1 AES-128-CTR + truncated HMAC-SHA-256 suites. -/
def isCtrHmac : CipherSuite → Bool
  | aes128CtrHmacSha256_80 | aes128CtrHmacSha256_64 | aes128CtrHmacSha256_32 => true
  | aes128GcmSha256_128 | aes256GcmSha512_128 => false

/-- Parsing `s.suiteId` recovers `s`. -/
@[simp, scoped grind =] theorem fromId_suiteId (s : CipherSuite) :
    fromId s.suiteId = some s := by
  cases s <;> rfl

/-- `suiteId` is injective on `CipherSuite`. -/
theorem suiteId_injective : Function.Injective suiteId := by
  intro s₁ s₂ h
  have := congrArg fromId h
  simpa only [fromId_suiteId, Option.some.injEq] using this

/-- Every RFC 9605 cipher-suite ID fits in 2 big-endian bytes (`< 65536`). -/
theorem suiteId_lt (s : CipherSuite) : s.suiteId < 65536 := by
  cases s <;> decide

scoped grind_pattern suiteId_lt => s.suiteId

/-- Every RFC 9605 cipher suite has `nonceLen = 12`. -/
@[simp, scoped grind =] theorem nonceLen_eq (s : CipherSuite) : s.nonceLen = 12 := by
  cases s <;> rfl

/-- Every RFC 9605 cipher suite has positive hash length (`32` or `64`). -/
theorem hashLen_pos (s : CipherSuite) : 0 < s.hashLen := by
  cases s <;> decide

scoped grind_pattern hashLen_pos => s.hashLen

/-- Every CTR+HMAC cipher suite has `keyLen = 48 = 16 + 32` and `tagLen ≤ 32`. -/
theorem ctrHmac_params {s : CipherSuite} (h : s.isCtrHmac = true) :
    s.keyLen = 48 ∧ s.hashLen = 32 ∧ s.tagLen ≤ 32 := by
  cases s <;> simp_all [isCtrHmac, keyLen, hashLen, tagLen]

end CipherSuite

/-! ## 2. Variable-Length SFrame Header Codec (RFC 9605, Section 4.3, Figures 3–4) -/

/-- An SFrame header carrying Key ID (`kid`) and frame Counter (`ctr`) (RFC 9605, Section 4.3). -/
structure Header where
  /-- Key identifier (`KID`), an unsigned integer in `0 ≤ kid < 2 ^ 64`. -/
  kid : ℕ
  /-- Frame counter (`CTR`), an unsigned integer in `0 ≤ ctr < 2 ^ 64`. -/
  ctr : ℕ
  deriving DecidableEq, Repr

/-- Validity domain of an RFC 9605 Section 4.3 SFrame header: both `kid` and `ctr` fit in 64-bit
unsigned integers (`< 2 ^ 64 = 256 ^ 8`). -/
def Header.Valid (h : Header) : Prop :=
  h.kid < 2 ^ 64 ∧ h.ctr < 2 ^ 64

instance (h : Header) : Decidable h.Valid := by
  unfold Header.Valid
  infer_instance

/-- Minimum big-endian byte length in `1..8` required to represent an integer `v < 2 ^ 64`
(RFC 9605, Section 4.3). -/
def compactByteLen (v : ℕ) : ℕ :=
  if v < 256 ^ 1 then 1
  else if v < 256 ^ 2 then 2
  else if v < 256 ^ 3 then 3
  else if v < 256 ^ 4 then 4
  else if v < 256 ^ 5 then 5
  else if v < 256 ^ 6 then 6
  else if v < 256 ^ 7 then 7
  else 8

/-- `compactByteLen v` always lies in `1..8`. -/
theorem compactByteLen_bounds (v : ℕ) : 1 ≤ compactByteLen v ∧ compactByteLen v ≤ 8 := by
  unfold compactByteLen
  split_ifs <;> omega

scoped grind_pattern compactByteLen_bounds => compactByteLen v

/-- Any `v < 2 ^ 64` fits strictly below `256 ^ compactByteLen v`. -/
theorem lt_pow_compactByteLen {v : ℕ} (hv : v < 2 ^ 64) : v < 256 ^ compactByteLen v := by
  unfold compactByteLen
  split_ifs <;> omega

/-- Any nonzero `v` satisfies `256 ^ (compactByteLen v - 1) ≤ v`. -/
theorem pow_compactByteLen_sub_one_le {v : ℕ} (hv : 1 ≤ v) :
    256 ^ (compactByteLen v - 1) ≤ v := by
  unfold compactByteLen
  split_ifs <;> omega

/-- Any canonical `k`-byte value (`1 ≤ k ≤ 8`, `256 ^ (k - 1) ≤ v < 256 ^ k`) has
`compactByteLen v = k`. -/
theorem compactByteLen_eq_of_bounds {k v : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hlo : 256 ^ (k - 1) ≤ v) (hhi : v < 256 ^ k) : compactByteLen v = k := by
  unfold compactByteLen
  interval_cases k <;> split_ifs <;> omega

/-- Encode a single header field (`KID` or `CTR`) as `(extFlag, threeBitField, extraBytes)` per
RFC 9605, Section 4.3, returning `none` when `2 ^ 64 ≤ v`:
* If `v < 8`, returns `some (false, v, [])`.
* If `8 ≤ v < 2 ^ 64`, returns `some (true, len - 1, (natToFixedBytesBE len v).toList)` where
  `len = compactByteLen v`. -/
def encodeHeaderField (v : ℕ) : Option (Bool × ℕ × List Byte) :=
  if v < 8 then
    some (false, v, [])
  else if v < 2 ^ 64 then
    let len := compactByteLen v
    some (true, len - 1, (natToFixedBytesBE len v).toList)
  else
    none

/-- Encode an SFrame header `(kid, ctr)` into its RFC 9605 Section 4.3 byte string, returning
`none` whenever `¬ h.Valid` (`2 ^ 64 ≤ h.kid` or `2 ^ 64 ≤ h.ctr`):
* Config byte = `(X << 7) | (K << 4) | (Y << 3) | C` (bits `0..7` in network order).
* Appended minimal big-endian `KID` bytes (if `kid ≥ 8`), then `CTR` bytes (if `ctr ≥ 8`). -/
def encodeHeader (h : Header) : Option (List Byte) := do
  let (xFlag, kVal, kBytes) ← encodeHeaderField h.kid
  let (yFlag, cVal, cBytes) ← encodeHeaderField h.ctr
  let cfgNat : ℕ :=
    (if xFlag then 128 else 0) + (kVal % 8) * 16 + (if yFlag then 8 else 0) + (cVal % 8)
  let cfg : Byte := ⟨cfgNat % 256, Nat.mod_lt _ (by decide)⟩
  return cfg :: (kBytes ++ cBytes)

/-- `encodeHeader h` succeeds if and only if `h.Valid` (`h.kid < 2 ^ 64 ∧ h.ctr < 2 ^ 64`). -/
@[simp, scoped grind =] theorem encodeHeader_isSome_iff (h : Header) :
    (encodeHeader h).isSome ↔ h.Valid := by
  unfold encodeHeader encodeHeaderField Header.Valid
  split_ifs <;>
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_none,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true, true_iff, false_iff] <;>
    omega

/-- `encodeHeader h` fails with `none` if and only if `¬ h.Valid`. -/
@[simp, scoped grind =] theorem encodeHeader_eq_none_iff (h : Header) :
    encodeHeader h = none ↔ ¬ h.Valid := by
  rw [← Option.not_isSome_iff_eq_none]
  grind

/-- Decode a canonical extended header field (`extFlag = true`, declared byte length `len ∈ 1..8`)
from the prefix of `bs`, enforcing RFC 9605 Section 4.3 minimal-length encoding (leading byte
nonzero and value `≥ 8`). -/
def parseExtendedField (len : ℕ) (bs : List Byte) : Option (ℕ × List Byte) :=
  if len ≤ bs.length then
    let field := bs.take len
    let rest := bs.drop len
    match field with
    | [] => none
    | b₀ :: _ =>
      let v := os2ip field
      if b₀.val ≠ 0 ∧ 8 ≤ v then some (v, rest) else none
  else
    none

/-- Parse a canonical RFC 9605 Section 4.3 SFrame header from the start of a byte stream,
returning `some (header, trailingBytes)` on valid canonical input and `none` otherwise. -/
def parseHeader (bs : List Byte) : Option (Header × List Byte) :=
  match bs with
  | [] => none
  | cfg :: tail =>
    let xFlag := 128 ≤ cfg.val
    let kBits := (cfg.val / 16) % 8
    let yFlag := (cfg.val / 8) % 2 = 1
    let cBits := cfg.val % 8
    let kidRes : Option (ℕ × List Byte) :=
      if xFlag then parseExtendedField (kBits + 1) tail else some (kBits, tail)
    match kidRes with
    | none => none
    | some (kid, afterKid) =>
      let ctrRes : Option (ℕ × List Byte) :=
        if yFlag then parseExtendedField (cBits + 1) afterKid else some (cBits, afterKid)
      match ctrRes with
      | none => none
      | some (ctr, rest) => some (⟨kid, ctr⟩, rest)

/-- Decode an exact canonical RFC 9605 Section 4.3 SFrame header with no trailing bytes. -/
def decodeHeader (bs : List Byte) : Option Header :=
  match parseHeader bs with
  | some (h, []) => some h
  | _ => none

private theorem parseExtendedField_natToFixedBytesBE {v : ℕ} (h8 : 8 ≤ v) (h64 : v < 2 ^ 64)
    (rest : List Byte) :
    parseExtendedField (compactByteLen v)
      ((natToFixedBytesBE (compactByteLen v) v).toList ++ rest) = some (v, rest) := by
  set len := compactByteLen v
  set bs := (natToFixedBytesBE len v).toList
  have hlen : bs.length = len := FixedBytes.length_toList _
  have hlen1 : 1 ≤ len := (compactByteLen_bounds v).1
  have hvlt : v < 256 ^ len := lt_pow_compactByteLen h64
  have hvge : 256 ^ (len - 1) ≤ v := pow_compactByteLen_sub_one_le (by omega)
  have hos : os2ip bs = v := by
    rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hvlt]
  cases hbs : bs with
  | nil =>
    rw [hbs] at hlen
    simp at hlen
    omega
  | cons b₀ tl =>
    have hlen' : (b₀ :: tl).length = len := hbs ▸ hlen
    have htl : tl.length = len - 1 := by
      simp only [List.length_cons] at hlen'
      omega
    have hos' : os2ip (b₀ :: tl) = v := hbs ▸ hos
    have hb₀ : b₀.val ≠ 0 := by
      intro hzero
      rw [os2ip_cons, hzero, Nat.zero_mul, Nat.zero_add] at hos'
      have htl_lt : os2ip tl < 256 ^ (len - 1) := by
        simpa only [htl] using os2ip_lt_pow tl
      omega
    have htake : ((b₀ :: tl) ++ rest).take len = b₀ :: tl := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : ((b₀ :: tl) ++ rest).drop len = rest := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    have hle_app : len ≤ ((b₀ :: tl) ++ rest).length := by
      simp only [List.length_append, hlen']
      omega
    unfold parseExtendedField
    simp only [hle_app, ↓reduceIte]
    rw [htake, hdrop]
    dsimp only
    simp only [hos', hb₀, h8, and_self, ne_eq, not_false_eq_true, ↓reduceIte]

private theorem parseExtendedField_eq_some {len : ℕ} {bs rest : List Byte} {v : ℕ}
    (hlen1 : 1 ≤ len) (hlen8 : len ≤ 8)
    (h : parseExtendedField len bs = some (v, rest)) :
    8 ≤ v ∧ v < 2 ^ 64 ∧ compactByteLen v = len ∧
      bs = (natToFixedBytesBE len v).toList ++ rest := by
  unfold parseExtendedField at h
  split_ifs at h with hle
  cases htake : bs.take len with
  | nil => simp [htake] at h
  | cons b₀ tl =>
    simp only [htake] at h
    split_ifs at h with hcond
    rcases Option.some.inj h with ⟨rfl, rfl⟩
    have hlen_f : (b₀ :: tl).length = len := by
      rw [← htake, List.length_take, Nat.min_eq_left hle]
    have htl : tl.length = len - 1 := by
      simp only [List.length_cons] at hlen_f
      omega
    have hhi : os2ip (b₀ :: tl) < 256 ^ len := by
      simpa only [hlen_f] using os2ip_lt_pow (b₀ :: tl)
    have hlo : 256 ^ (len - 1) ≤ os2ip (b₀ :: tl) := by
      simp only [os2ip_cons, htl]
      have h1 : 1 * 256 ^ (len - 1) ≤ b₀.val * 256 ^ (len - 1) :=
        Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hcond.1)
      omega
    have h64 : os2ip (b₀ :: tl) < 2 ^ 64 := by
      have hpow : 256 ^ len ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hlen8
      omega
    have hcl : compactByteLen (os2ip (b₀ :: tl)) = len :=
      compactByteLen_eq_of_bounds hlen1 hlen8 hlo hhi
    have hnat : (natToFixedBytesBE len (os2ip (b₀ :: tl))).toList = b₀ :: tl := by
      have h1 := i2osp_eq_natToFixedBytesBE hhi
      have h2 := i2osp_os2ip (b₀ :: tl)
      rw [hlen_f] at h2
      exact Option.some.inj (h1.symm.trans h2)
    refine ⟨hcond.2, h64, hcl, ?_⟩
    rw [hnat, ← htake, List.take_append_drop]

private theorem parseHeader_config_unpack (xFlag yFlag : Bool) {kVal cVal : ℕ}
    (hk : kVal < 8) (hc : cVal < 8) :
    let cfgVal :=
      ((if xFlag then 128 else 0) + (kVal % 8) * 16 + (if yFlag then 8 else 0) + (cVal % 8)) % 256
    (128 ≤ cfgVal ↔ xFlag = true) ∧ (cfgVal / 16) % 8 = kVal ∧
      ((cfgVal / 8) % 2 = 1 ↔ yFlag = true) ∧ cfgVal % 8 = cVal := by
  dsimp only
  cases xFlag <;> cases yFlag <;>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_true, iff_false] <;> omega

/-- **Prefix-free SFrame header round-trip**: parsing `hdr ++ rest` for the canonical encoding
`encodeHeader h` recovers `h` and the exact trailing payload `rest` for every valid RFC 9605
header `h`. -/
@[simp, scoped grind =]
theorem parseHeader_encodeHeader_append {h : Header} (hv : h.Valid) (rest : List Byte) :
    parseHeader ((encodeHeader h).get ((encodeHeader_isSome_iff h).mpr hv) ++ rest) =
      some (h, rest) := by
  rcases h with ⟨kid, ctr⟩
  rcases hv with ⟨hkid, hctr⟩
  dsimp only at hkid hctr
  have heq : ∀ hdr, encodeHeader ⟨kid, ctr⟩ = some hdr → parseHeader (hdr ++ rest) =
      some (⟨kid, ctr⟩, rest) := by
    intro hdr hhdr
    simp only [encodeHeader, encodeHeaderField, hkid, hctr, ↓reduceIte, Option.bind_eq_bind,
      Option.pure_def] at hhdr
    by_cases hk : kid < 8 <;> by_cases hc : ctr < 8
    · simp only [hk, hc, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
        Option.some.injEq] at hhdr
      subst hhdr
      simp only [List.nil_append, List.cons_append, parseHeader]
      have hu := parseHeader_config_unpack false false hk hc
      dsimp only at hu
      simp only [Bool.false_eq_true, ↓reduceIte, iff_false] at hu
      simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, ↓reduceIte]
    · simp only [hk, hc, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
        Option.some.injEq] at hhdr
      subst hhdr
      simp only [List.nil_append, List.cons_append, parseHeader]
      have hcb := compactByteLen_bounds ctr
      have hu := parseHeader_config_unpack false true hk (show compactByteLen ctr - 1 < 8 by omega)
      dsimp only at hu
      simp only [Bool.false_eq_true, ↓reduceIte, iff_false, iff_true] at hu
      have hsub : compactByteLen ctr - 1 + 1 = compactByteLen ctr := by omega
      simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, ↓reduceIte, hsub]
      rw [parseExtendedField_natToFixedBytesBE (by omega) hctr rest]
    · simp only [hk, hc, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
        Option.some.injEq] at hhdr
      subst hhdr
      simp only [List.append_nil, List.cons_append, parseHeader]
      have hkb := compactByteLen_bounds kid
      have hu := parseHeader_config_unpack true false (show compactByteLen kid - 1 < 8 by omega) hc
      dsimp only at hu
      simp only [Bool.false_eq_true, ↓reduceIte, iff_false, iff_true] at hu
      have hsub : compactByteLen kid - 1 + 1 = compactByteLen kid := by omega
      simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, ↓reduceIte, hsub]
      rw [parseExtendedField_natToFixedBytesBE (by omega) hkid rest]
    · simp only [hk, hc, ↓reduceIte, Option.bind_some, Option.some.injEq] at hhdr
      subst hhdr
      simp only [List.cons_append, List.append_assoc, parseHeader]
      have hkb := compactByteLen_bounds kid
      have hcb := compactByteLen_bounds ctr
      have hu := parseHeader_config_unpack true true (show compactByteLen kid - 1 < 8 by omega)
        (show compactByteLen ctr - 1 < 8 by omega)
      dsimp only at hu
      simp only [↓reduceIte, iff_true] at hu
      have hsubK : compactByteLen kid - 1 + 1 = compactByteLen kid := by omega
      have hsubC : compactByteLen ctr - 1 + 1 = compactByteLen ctr := by omega
      simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, ↓reduceIte, hsubK, hsubC]
      rw [parseExtendedField_natToFixedBytesBE (by omega) hkid _]
      dsimp only
      rw [parseExtendedField_natToFixedBytesBE (by omega) hctr rest]
  exact heq _ (Option.some_get _).symm

/-- Parsing `hdr ++ rest` for any successfully encoded header `encodeHeader h = some hdr` recovers
`(h, rest)`. -/
theorem parseHeader_of_encodeHeader_append {h : Header} {hdr : List Byte}
    (he : encodeHeader h = some hdr) (rest : List Byte) :
    parseHeader (hdr ++ rest) = some (h, rest) := by
  have hv : h.Valid := (encodeHeader_isSome_iff h).mp (by simp only [he, Option.isSome_some])
  have hget : (encodeHeader h).get ((encodeHeader_isSome_iff h).mpr hv) = hdr :=
    Option.some.inj ((Option.some_get _).trans he)
  simpa only [hget] using parseHeader_encodeHeader_append hv rest

/-- Decoding an encoded valid RFC 9605 header recovers the header exactly. -/
@[simp, scoped grind =]
theorem decodeHeader_encodeHeader {h : Header} (hv : h.Valid) :
    (encodeHeader h).bind decodeHeader = some h := by
  obtain ⟨hdr, he⟩ := Option.isSome_iff_exists.mp ((encodeHeader_isSome_iff h).mpr hv)
  simp only [he, Option.bind_some, decodeHeader]
  have hp := parseHeader_of_encodeHeader_append he []
  rw [List.append_nil] at hp
  rw [hp]

private theorem parseHeaderField_eq_some {flag : Prop} [Decidable flag] {bits : ℕ}
    {bs rest : List Byte} {v : ℕ} (hbits : bits < 8)
    (hp : (if flag then parseExtendedField (bits + 1) bs else some (bits, bs)) = some (v, rest)) :
    v < 2 ^ 64 ∧
      encodeHeaderField v =
        some (decide flag, bits,
          if decide flag then (natToFixedBytesBE (bits + 1) v).toList else []) ∧
      bs = (if decide flag then (natToFixedBytesBE (bits + 1) v).toList else []) ++ rest := by
  by_cases hf : flag
  · simp only [hf, ↓reduceIte] at hp
    have ⟨h8, h64, hcl, hbs⟩ := parseExtendedField_eq_some (by omega) (by omega) hp
    refine ⟨h64, ?_, by simp [hf, hbs]⟩
    simp only [encodeHeaderField, show ¬ v < 8 by omega, h64, ↓reduceIte, hf, decide_true, hcl,
      Nat.add_sub_cancel]
    rw [hcl]
  · simp only [hf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨by omega, by simp [encodeHeaderField, hbits, hf], by simp [hf]⟩

/-- Canonical parsing implies valid header bounds and exact re-encoding. -/
theorem parseHeader_eq_some_imp {bs rest : List Byte} {h : Header}
    (hp : parseHeader bs = some (h, rest)) :
    h.Valid ∧ ∃ hdr, encodeHeader h = some hdr ∧ bs = hdr ++ rest := by
  cases bs with
  | nil => simp [parseHeader] at hp
  | cons cfg tail =>
    simp only [parseHeader] at hp
    set xFlag := decide (128 ≤ cfg.val)
    set kBits := (cfg.val / 16) % 8
    set yFlag := decide ((cfg.val / 8) % 2 = 1)
    set cBits := cfg.val % 8
    have hcfg : cfg.val =
        ((if xFlag then 128 else 0) + (kBits % 8) * 16 + (if yFlag then 8 else 0) +
          (cBits % 8)) % 256 := by
      have hlt := cfg.isLt
      by_cases hx : 128 ≤ cfg.val <;> by_cases hy : (cfg.val / 8) % 2 = 1 <;>
        simp only [xFlag, yFlag, kBits, cBits, hx, hy, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
    cases hkidRes : (if 128 ≤ cfg.val then parseExtendedField (kBits + 1) tail
        else some (kBits, tail)) with
    | none => simp [hkidRes] at hp
    | some p =>
      rcases p with ⟨kid, afterKid⟩
      simp only [hkidRes] at hp
      cases hctrRes : (if (cfg.val / 8) % 2 = 1 then parseExtendedField (cBits + 1) afterKid
          else some (cBits, afterKid)) with
      | none => simp [hctrRes] at hp
      | some q =>
        rcases q with ⟨ctr, r⟩
        simp only [hctrRes, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have hkPart := parseHeaderField_eq_some (by omega) hkidRes
        have hcPart := parseHeaderField_eq_some (by omega) hctrRes
        let kBytes := if xFlag then (natToFixedBytesBE (kBits + 1) kid).toList else []
        let cBytes := if yFlag then (natToFixedBytesBE (cBits + 1) ctr).toList else []
        refine ⟨⟨hkPart.1, hcPart.1⟩, cfg :: (kBytes ++ cBytes), ?_, ?_⟩
        · simp only [encodeHeader, hkPart.2.1, hcPart.2.1, Option.bind_eq_bind, Option.pure_def,
            Option.bind_some, Option.some.injEq, List.cons.injEq]
          exact ⟨Fin.ext hcfg.symm, rfl⟩
        · simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
          rw [hkPart.2.2, hcPart.2.2]

/-- Canonical uniqueness: if `decodeHeader bs = some h`, then `h.Valid` and
`encodeHeader h = some bs`. -/
theorem encodeHeader_decodeHeader {bs : List Byte} {h : Header}
    (hd : decodeHeader bs = some h) : h.Valid ∧ encodeHeader h = some bs := by
  unfold decodeHeader at hd
  cases hp : parseHeader bs with
  | none => simp [hp] at hd
  | some p =>
    rcases p with ⟨h', rest⟩
    cases rest with
    | nil =>
      simp only [hp, Option.some.injEq] at hd
      subst hd
      obtain ⟨hv, hdr, hhdr, hbs⟩ := parseHeader_eq_some_imp hp
      rw [List.append_nil] at hbs
      exact ⟨hv, hbs ▸ hhdr⟩
    | cons _ _ => simp [hp] at hd

/-- Prefix-freeness of encoded RFC 9605 headers: if `hdr₁ ++ r₁ = hdr₂ ++ r₂` for successfully
encoded headers `encodeHeader h₁ = some hdr₁` and `encodeHeader h₂ = some hdr₂`, then `h₁ = h₂`
and `r₁ = r₂`. -/
theorem encodeHeader_append_inj {h₁ h₂ : Header} {hdr₁ hdr₂ r₁ r₂ : List Byte}
    (he₁ : encodeHeader h₁ = some hdr₁) (he₂ : encodeHeader h₂ = some hdr₂)
    (heq : hdr₁ ++ r₁ = hdr₂ ++ r₂) :
    h₁ = h₂ ∧ r₁ = r₂ := by
  have h1 := parseHeader_of_encodeHeader_append he₁ r₁
  have h2 := parseHeader_of_encodeHeader_append he₂ r₂
  rw [heq] at h1
  exact Prod.mk.inj (Option.some.inj (h1.symm.trans h2))

/-- Every successfully encoded SFrame header has byte length between `1` and `17` bytes (1 config
byte plus `0..8` bytes for `KID` and `0..8` bytes for `CTR`). -/
theorem length_encodeHeader_bounds {h : Header} {hdr : List Byte}
    (he : encodeHeader h = some hdr) :
    1 ≤ hdr.length ∧ hdr.length ≤ 17 := by
  have hv : h.Valid := (encodeHeader_isSome_iff h).mp (by simp only [he, Option.isSome_some])
  simp only [encodeHeader, encodeHeaderField, hv.1, hv.2, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def] at he
  have hkb := compactByteLen_bounds h.kid
  have hcb := compactByteLen_bounds h.ctr
  split_ifs at he <;>
    simp only [Option.bind_some, Option.some.injEq] at he <;>
    subst he <;>
    simp only [List.length_cons, List.length_append, List.length_nil,
      FixedBytes.length_toList] <;> omega

/-! ## 3. HKDF Key & Salt Derivation and Label Domain Separation (RFC 9605, Section 4.4.2) -/

/-- Derived SFrame per-KID key material `(sframe_key, sframe_salt)` (RFC 9605, Section 4.4.2). -/
structure KeyMaterial where
  /-- AEAD encryption key (`sframe_key`, length `suite.keyLen`). -/
  key : List Byte
  /-- Nonce-masking salt (`sframe_salt`, length `suite.nonceLen = 12`). -/
  salt : List Byte
  deriving DecidableEq, Repr

/-- RFC 9605 Section 4.4.2 key derivation label:
`"SFrame 1.0 Secret key " || I2OSP(KID, 8) || I2OSP(cipher_suite, 2)`. -/
def sframeKeyLabel (suite : CipherSuite) (kid : ℕ) : Option (List Byte) := do
  let kidBytes ← i2osp 8 kid
  let suiteBytes ← i2osp 2 suite.suiteId
  return asciiBytes "SFrame 1.0 Secret key " ++ kidBytes ++ suiteBytes

/-- RFC 9605 Section 4.4.2 salt derivation label:
`"SFrame 1.0 Secret salt " || I2OSP(KID, 8) || I2OSP(cipher_suite, 2)`. -/
def sframeSaltLabel (suite : CipherSuite) (kid : ℕ) : Option (List Byte) := do
  let kidBytes ← i2osp 8 kid
  let suiteBytes ← i2osp 2 suite.suiteId
  return asciiBytes "SFrame 1.0 Secret salt " ++ kidBytes ++ suiteBytes

/-- RFC 9605 Section 5.1 Sender Keys forward-ratchet label `"SFrame 1.0 Ratchet"` (18 ASCII
octets). -/
def sframeRatchetLabel : List Byte :=
  asciiBytes "SFrame 1.0 Ratchet"

/-- `sframeKeyLabel suite kid` succeeds if and only if `kid < 2 ^ 64`. -/
@[simp, scoped grind =] theorem sframeKeyLabel_isSome_iff (suite : CipherSuite) (kid : ℕ) :
    (sframeKeyLabel suite kid).isSome ↔ kid < 2 ^ 64 := by
  have hs : (i2osp 2 suite.suiteId).isSome := i2osp_isSome_iff.mpr (suite.suiteId_lt)
  obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp hs
  simp only [sframeKeyLabel, Option.bind_eq_bind, Option.pure_def]
  cases hk : i2osp 8 kid with
  | none =>
    have hge : 256 ^ 8 ≤ kid := i2osp_eq_none_iff.mp hk
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    omega
  | some kb =>
    have hlt : kid < 256 ^ 8 := i2osp_isSome_iff.mp (by simp [hk])
    simp only [Option.bind_some, hsb, Option.isSome_some, true_iff]
    omega

/-- `sframeSaltLabel suite kid` succeeds if and only if `kid < 2 ^ 64`. -/
@[simp, scoped grind =] theorem sframeSaltLabel_isSome_iff (suite : CipherSuite) (kid : ℕ) :
    (sframeSaltLabel suite kid).isSome ↔ kid < 2 ^ 64 := by
  have hs : (i2osp 2 suite.suiteId).isSome := i2osp_isSome_iff.mpr (suite.suiteId_lt)
  obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp hs
  simp only [sframeSaltLabel, Option.bind_eq_bind, Option.pure_def]
  cases hk : i2osp 8 kid with
  | none =>
    have hge : 256 ^ 8 ≤ kid := i2osp_eq_none_iff.mp hk
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    omega
  | some kb =>
    have hlt : kid < 256 ^ 8 := i2osp_isSome_iff.mp (by simp [hk])
    simp only [Option.bind_some, hsb, Option.isSome_some, true_iff]
    omega

/-- Every `sframeKeyLabel` has exact byte length `32` (`22 + 8 + 2`). -/
theorem length_sframeKeyLabel {suite : CipherSuite} {kid : ℕ} {lbl : List Byte}
    (h : sframeKeyLabel suite kid = some lbl) : lbl.length = 32 := by
  simp only [sframeKeyLabel, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  rcases h with ⟨kb, hkb, sb, hsb, rfl⟩
  simp only [List.length_append, i2osp_length hkb, i2osp_length hsb]
  decide

/-- Every `sframeSaltLabel` has exact byte length `33` (`23 + 8 + 2`). -/
theorem length_sframeSaltLabel {suite : CipherSuite} {kid : ℕ} {lbl : List Byte}
    (h : sframeSaltLabel suite kid = some lbl) : lbl.length = 33 := by
  simp only [sframeSaltLabel, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  rcases h with ⟨kb, hkb, sb, hsb, rfl⟩
  simp only [List.length_append, i2osp_length hkb, i2osp_length hsb]
  decide

/-- `sframeRatchetLabel` has exact byte length `18`. -/
@[simp, scoped grind =] theorem length_sframeRatchetLabel : sframeRatchetLabel.length = 18 := rfl

/-- Domain separation between key and salt labels (32 bytes vs. 33 bytes). -/
theorem sframeKeyLabel_ne_sframeSaltLabel {s₁ s₂ : CipherSuite} {k₁ k₂ : ℕ}
    {l₁ l₂ : List Byte} (h₁ : sframeKeyLabel s₁ k₁ = some l₁)
    (h₂ : sframeSaltLabel s₂ k₂ = some l₂) : l₁ ≠ l₂ := by
  intro heq
  have hl1 := length_sframeKeyLabel h₁
  have hl2 := length_sframeSaltLabel h₂
  rw [heq] at hl1
  omega

/-- Domain separation between key label (32 bytes) and ratchet label (18 bytes). -/
theorem sframeKeyLabel_ne_sframeRatchetLabel {s : CipherSuite} {k : ℕ} {l : List Byte}
    (h : sframeKeyLabel s k = some l) : l ≠ sframeRatchetLabel := by
  intro heq
  have hl := length_sframeKeyLabel h
  rw [heq, length_sframeRatchetLabel] at hl
  omega

/-- Domain separation between salt label (33 bytes) and ratchet label (18 bytes). -/
theorem sframeSaltLabel_ne_sframeRatchetLabel {s : CipherSuite} {k : ℕ} {l : List Byte}
    (h : sframeSaltLabel s k = some l) : l ≠ sframeRatchetLabel := by
  intro heq
  have hl := length_sframeSaltLabel h
  rw [heq, length_sframeRatchetLabel] at hl
  omega

/-- `sframeKeyLabel` uniquely binds both `suite` and `kid`. -/
theorem sframeKeyLabel_injective {s₁ s₂ : CipherSuite} {k₁ k₂ : ℕ} {l : List Byte}
    (h₁ : sframeKeyLabel s₁ k₁ = some l) (h₂ : sframeKeyLabel s₂ k₂ = some l) :
    s₁ = s₂ ∧ k₁ = k₂ := by
  simp only [sframeKeyLabel, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  rcases h₁ with ⟨kb₁, hkb₁, sb₁, hsb₁, rfl⟩
  rcases h₂ with ⟨kb₂, hkb₂, sb₂, hsb₂, heq⟩
  simp only [List.append_assoc, List.append_cancel_left_eq] at heq
  obtain ⟨hk, hsb⟩ := i2osp_append_inj hkb₁ hkb₂ heq.symm
  have hs : s₁.suiteId = s₂.suiteId := i2osp_injective hsb₁ (hsb ▸ hsb₂)
  exact ⟨CipherSuite.suiteId_injective hs, hk⟩

/-- `sframeSaltLabel` uniquely binds both `suite` and `kid`. -/
theorem sframeSaltLabel_injective {s₁ s₂ : CipherSuite} {k₁ k₂ : ℕ} {l : List Byte}
    (h₁ : sframeSaltLabel s₁ k₁ = some l) (h₂ : sframeSaltLabel s₂ k₂ = some l) :
    s₁ = s₂ ∧ k₁ = k₂ := by
  simp only [sframeSaltLabel, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  rcases h₁ with ⟨kb₁, hkb₁, sb₁, hsb₁, rfl⟩
  rcases h₂ with ⟨kb₂, hkb₂, sb₂, hsb₂, heq⟩
  simp only [List.append_assoc, List.append_cancel_left_eq] at heq
  obtain ⟨hk, hsb⟩ := i2osp_append_inj hkb₁ hkb₂ heq.symm
  have hs : s₁.suiteId = s₂.suiteId := i2osp_injective hsb₁ (hsb ▸ hsb₂)
  exact ⟨CipherSuite.suiteId_injective hs, hk⟩

/-- Suite-dispatched RFC 5869 `HKDF-Extract` (`SHA-256` or `SHA-512`). -/
def suiteHkdfExtract (suite : CipherSuite) (salt ikm : List Byte) : List Byte :=
  if suite.usesSHA512 then hkdfExtractSHA512 salt ikm else hkdfExtractSHA256 salt ikm

/-- Suite-dispatched RFC 5869 `HKDF-Expand` (`SHA-256` or `SHA-512`), returning `none` whenever
`len > 255 * suite.hashLen`. -/
def suiteHkdfExpand (suite : CipherSuite) (prk info : List Byte) (len : ℕ) : Option (List Byte) :=
  if suite.usesSHA512 then hkdfExpandSHA512 prk info len else hkdfExpandSHA256 prk info len

/-- `suiteHkdfExtract` always outputs `suite.hashLen` bytes. -/
@[simp, scoped grind =] theorem length_suiteHkdfExtract (suite : CipherSuite)
    (salt ikm : List Byte) : (suiteHkdfExtract suite salt ikm).length = suite.hashLen := by
  cases suite <;> simp [suiteHkdfExtract, CipherSuite.usesSHA512, CipherSuite.hashLen]

/-- `suiteHkdfExpand` returns `some` of length `len` when `len ≤ 255 * suite.hashLen`, and `none`
otherwise. -/
@[simp, scoped grind =] theorem length_suiteHkdfExpand (suite : CipherSuite)
    (prk info : List Byte) (len : ℕ) :
    (suiteHkdfExpand suite prk info len).map List.length =
      if len ≤ 255 * suite.hashLen then some len else none := by
  cases suite <;>
    simp only [suiteHkdfExpand, CipherSuite.usesSHA512, CipherSuite.hashLen, Bool.false_eq_true,
      ↓reduceIte, length_hkdfExpandSHA256, length_hkdfExpandSHA512] <;>
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- `suiteHkdfExpand` succeeds if and only if `len ≤ 255 * suite.hashLen`. -/
@[simp] theorem suiteHkdfExpand_isSome_iff (suite : CipherSuite)
    (prk info : List Byte) (len : ℕ) :
    (suiteHkdfExpand suite prk info len).isSome ↔ len ≤ 255 * suite.hashLen :=
  KDF.expand_isSome_iff_of_length (length_suiteHkdfExpand suite) prk info len

/-- Any successful output of `suiteHkdfExpand` has exact length `len`. -/
theorem length_of_suiteHkdfExpand_eq_some {suite : CipherSuite} {prk info out : List Byte} {len : ℕ}
    (h : suiteHkdfExpand suite prk info len = some out) : out.length = len :=
  KDF.length_of_expand_eq_some_of_length (length_suiteHkdfExpand suite) h

/-- RFC 9605 Section 4.4.2 `sframe_secret = HKDF-Extract("", base_key)`. -/
def deriveSecret (suite : CipherSuite) (baseKey : List Byte) : List Byte :=
  suiteHkdfExtract suite [] baseKey

/-- `deriveSecret` always outputs `suite.hashLen` bytes. -/
@[simp, scoped grind =] theorem length_deriveSecret (suite : CipherSuite) (baseKey : List Byte) :
    (deriveSecret suite baseKey).length = suite.hashLen :=
  length_suiteHkdfExtract suite [] baseKey

/-- RFC 9605 Section 4.4.2 `derive_key_salt(KID, base_key)`: derives `(sframe_key, sframe_salt)`
of lengths `(suite.keyLen, suite.nonceLen)` from `baseKey` and `kid < 2 ^ 64`. -/
def deriveKeySalt (suite : CipherSuite) (kid : ℕ) (baseKey : List Byte) : Option KeyMaterial := do
  let keyLabel ← sframeKeyLabel suite kid
  let saltLabel ← sframeSaltLabel suite kid
  let secret := deriveSecret suite baseKey
  let key ← suiteHkdfExpand suite secret keyLabel suite.keyLen
  let salt ← suiteHkdfExpand suite secret saltLabel suite.nonceLen
  return { key, salt }

/-- `deriveKeySalt` succeeds if and only if `kid < 2 ^ 64`. -/
@[simp, scoped grind =] theorem deriveKeySalt_isSome_iff (suite : CipherSuite) (kid : ℕ)
    (baseKey : List Byte) : (deriveKeySalt suite kid baseKey).isSome ↔ kid < 2 ^ 64 := by
  simp only [deriveKeySalt, Option.bind_eq_bind, Option.pure_def]
  cases hk : sframeKeyLabel suite kid with
  | none =>
    have hnot : ¬ kid < 2 ^ 64 := by
      intro hlt
      have := (sframeKeyLabel_isSome_iff suite kid).mpr hlt
      simp [hk] at this
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hnot
  | some kl =>
    have hlt : kid < 2 ^ 64 := (sframeKeyLabel_isSome_iff suite kid).mp (by simp [hk])
    obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp ((sframeSaltLabel_isSome_iff suite kid).mpr hlt)
    have hkeyLen : suite.keyLen ≤ 255 * suite.hashLen := by cases suite <;> decide
    have hnonceLen : suite.nonceLen ≤ 255 * suite.hashLen := by cases suite <;> decide
    obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.mp
      ((suiteHkdfExpand_isSome_iff suite (deriveSecret suite baseKey) kl suite.keyLen).mpr hkeyLen)
    obtain ⟨salt, hsalt⟩ := Option.isSome_iff_exists.mp
      ((suiteHkdfExpand_isSome_iff suite (deriveSecret suite baseKey) sl suite.nonceLen).mpr
        hnonceLen)
    simp only [Option.bind_some, hsl, hkey, hsalt, Option.isSome_some, true_iff]
    exact hlt

/-- Derived `sframe_key` and `sframe_salt` have exact lengths `suite.keyLen` and
`suite.nonceLen`. -/
theorem deriveKeySalt_lengths {suite : CipherSuite} {kid : ℕ} {baseKey : List Byte}
    {km : KeyMaterial} (h : deriveKeySalt suite kid baseKey = some km) :
    km.key.length = suite.keyLen ∧ km.salt.length = suite.nonceLen := by
  simp only [deriveKeySalt, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  rcases h with ⟨kl, -, sl, -, key, hkey, salt, hsalt, rfl⟩
  exact ⟨length_of_suiteHkdfExpand_eq_some hkey, length_of_suiteHkdfExpand_eq_some hsalt⟩

/-! ## 4. Salt-XOR Counter Nonce and Header+Metadata AAD Framing (RFC 9605, Sections 4.4.3–4.4.4) -/

/-- RFC 9605 Section 4.4.3 counter-to-nonce derivation:
`nonce = xor(sframe_salt, I2OSP(ctr, nonceLen))`. Returns `none` whenever
`salt.length ≠ nonceLen` or `256 ^ nonceLen ≤ ctr` so mismatched salts cannot silently truncate
counters via `xorBytes`. -/
def deriveNonce (nonceLen : ℕ) (salt : List Byte) (ctr : ℕ) : Option (List Byte) :=
  if salt.length = nonceLen then
    (i2osp nonceLen ctr).map (xorBytes salt)
  else none

/-- RFC 9605 Section 4.4.3 AAD framing: `aad = header || metadata`. -/
def frameAAD (header metadata : List Byte) : List Byte :=
  header ++ metadata

/-- `deriveNonce` succeeds if and only if `salt.length = nonceLen` and `ctr < 256 ^ nonceLen`. -/
@[simp, scoped grind =] theorem deriveNonce_isSome_iff (nonceLen : ℕ) (salt : List Byte) (ctr : ℕ) :
    (deriveNonce nonceLen salt ctr).isSome ↔ salt.length = nonceLen ∧ ctr < 256 ^ nonceLen := by
  unfold deriveNonce
  split_ifs with hsalt
  · simp only [Option.isSome_map, i2osp_isSome_iff, hsalt, true_and]
  · simp [hsalt]

/-- Every derived nonce has exact length `nonceLen`. -/
theorem deriveNonce_length {nonceLen : ℕ} {salt nonce : List Byte} {ctr : ℕ}
    (h : deriveNonce nonceLen salt ctr = some nonce) :
    nonce.length = nonceLen := by
  unfold deriveNonce at h
  split_ifs at h with hsalt
  obtain ⟨cb, hcb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [xorBytes_length, hsalt, i2osp_length hcb, Nat.min_self]

/-- **Salt-XOR counter injectivity**: for any `salt`, whenever `deriveNonce nonceLen salt ctr₁`
and `deriveNonce nonceLen salt ctr₂` succeed with the same nonce, `ctr₁ = ctr₂`. -/
theorem deriveNonce_injective {nonceLen : ℕ} {salt nonce : List Byte} {ctr₁ ctr₂ : ℕ}
    (h₁ : deriveNonce nonceLen salt ctr₁ = some nonce)
    (h₂ : deriveNonce nonceLen salt ctr₂ = some nonce) : ctr₁ = ctr₂ := by
  unfold deriveNonce at h₁ h₂
  split_ifs at h₁ with hsalt
  simp only [hsalt, ↓reduceIte] at h₂
  obtain ⟨c₁, hc₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨c₂, hc₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  have hlen₁ : c₁.length = nonceLen := i2osp_length hc₁
  have hlen₂ : c₂.length = nonceLen := i2osp_length hc₂
  have hcancel : c₁ = c₂ := by
    have := congrArg (xorBytes salt) heq
    rw [xorBytes_cancel_left (by omega), xorBytes_cancel_left (by omega)] at this
    exact this.symm
  subst hcancel
  exact i2osp_injective hc₁ hc₂

/-- **Unambiguous AAD framing**: because RFC 9605 headers are prefix-free, `frameAAD` uniquely
determines both the valid header `(KID, CTR)` and the application `metadata`. -/
theorem frameAAD_injective {h₁ h₂ : Header} {hdr₁ hdr₂ m₁ m₂ : List Byte}
    (he₁ : encodeHeader h₁ = some hdr₁) (he₂ : encodeHeader h₂ = some hdr₂)
    (heq : frameAAD hdr₁ m₁ = frameAAD hdr₂ m₂) :
    h₁ = h₂ ∧ m₁ = m₂ :=
  encodeHeader_append_inj he₁ he₂ heq

/-! ## 5. Truncated-Tag AES-128-CTR + HMAC-SHA256 AEAD and SFrame Framing (Section 4.5.1) -/

/-- RFC 9605 Section 4.5.1 subkey splitting: the first `16` bytes form `enc_key` (AES-128) and the
remaining bytes form `auth_key` (32 bytes for HMAC-SHA-256). -/
def deriveCtrHmacSubkeys (sframeKey : List Byte) : List Byte × List Byte :=
  (sframeKey.take 16, sframeKey.drop 16)

/-- Length of `enc_key` and `auth_key` when `sframeKey` has length `48`. -/
theorem deriveCtrHmacSubkeys_lengths {k : List Byte} (hk : k.length = 48) :
    (deriveCtrHmacSubkeys k).1.length = 16 ∧ (deriveCtrHmacSubkeys k).2.length = 32 := by
  simp only [deriveCtrHmacSubkeys, List.length_take, List.length_drop, hk]
  decide

/-- Low-level total helper generating `numBytes` of RFC 9605 Section 4.5.1 AES-128-CTR keystream
from `encKey` and `nonce` using initial counter block `nonce || 0x00000000` with big-endian block
increments. Callers must enforce `nonce.length = 12` and `numBytes ≤ 2 ^ 36` (`16 * 2 ^ 32` bytes,
i.e., at most `2 ^ 32` AES blocks) so the 32-bit block counter neither carries into the 96-bit
nonce nor wraps modulo `2 ^ 128`; `ctrHmacEncrypt` and `ctrHmacDecrypt` enforce both bounds. -/
def aes128CtrKeystream (encKey : FixedBytes 16) (nonce : List Byte) (numBytes : ℕ) : List Byte :=
  let baseCtr := os2ip nonce * 2 ^ 32
  let numBlocks := numBytes ⌈/⌉ 16
  let raw := (List.range numBlocks).flatMap fun i =>
    (aes128Encrypt encKey (natToFixedBytesBE 16 (baseCtr + i))).toList
  raw.take numBytes

/-- `aes128CtrKeystream` always outputs exactly `numBytes` bytes. -/
@[simp, scoped grind =] theorem length_aes128CtrKeystream (encKey : FixedBytes 16)
    (nonce : List Byte) (numBytes : ℕ) :
    (aes128CtrKeystream encKey nonce numBytes).length = numBytes := by
  simp only [aes128CtrKeystream, List.length_take, List.length_flatMap, FixedBytes.length_toList,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  exact Nat.min_eq_left (Nat.le_ceilDiv_mul (by decide : 0 < 16))

/-- Any plaintext of length at most `2 ^ 36 = 16 * 2 ^ 32` bytes uses at most `2 ^ 32` AES blocks,
so every block index `i ∈ List.range (numBytes ⌈/⌉ 16)` satisfies `i < 2 ^ 32`. -/
theorem aes128Ctr_numBlocks_le {numBytes : ℕ} (h : numBytes ≤ 2 ^ 36) :
    numBytes ⌈/⌉ 16 ≤ 2 ^ 32 :=
  (Nat.ceilDiv_le_iff (by decide : 0 < 16)).mpr (by omega)

/-- **RFC 9605 Section 4.5.1 AES-128-CTR counter-block injectivity**: for 12-byte nonces
`nonce₁, nonce₂` and 32-bit block indices `i₁, i₂ < 2 ^ 32`, the 16-byte counter block
`natToFixedBytesBE 16 (os2ip nonce * 2 ^ 32 + i)` uniquely determines both `nonce` and `i`.
Together with `aes128Ctr_numBlocks_le`, this ensures no block-counter carry into the 96-bit nonce
and no wraparound modulo `2 ^ 128` within the `2 ^ 36`-byte per-frame plaintext cap. -/
theorem aes128CtrBlock_injective {nonce₁ nonce₂ : List Byte} {i₁ i₂ : ℕ}
    (hn₁ : nonce₁.length = 12) (hn₂ : nonce₂.length = 12)
    (hi₁ : i₁ < 2 ^ 32) (hi₂ : i₂ < 2 ^ 32)
    (heq : natToFixedBytesBE 16 (os2ip nonce₁ * 2 ^ 32 + i₁) =
      natToFixedBytesBE 16 (os2ip nonce₂ * 2 ^ 32 + i₂)) :
    nonce₁ = nonce₂ ∧ i₁ = i₂ := by
  have hpow : 256 ^ 12 * 2 ^ 32 = 256 ^ 16 := by decide
  have hbound : ∀ (n : List Byte) (i : ℕ), n.length = 12 → i < 2 ^ 32 →
      os2ip n * 2 ^ 32 + i < 256 ^ 16 := by
    intro n i hn hi
    have hlt : os2ip n < 256 ^ 12 := by simpa only [hn] using os2ip_lt_pow n
    have hm : (os2ip n + 1) * 2 ^ 32 ≤ 256 ^ 12 * 2 ^ 32 := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul, hpow] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hm
  have hos := congrArg (fun fb => os2ip fb.toList) heq
  rw [os2ip_natToFixedBytesBE, os2ip_natToFixedBytesBE,
    Nat.mod_eq_of_lt (hbound nonce₁ i₁ hn₁ hi₁),
    Nat.mod_eq_of_lt (hbound nonce₂ i₂ hn₂ hi₂)] at hos
  have hni : os2ip nonce₁ = os2ip nonce₂ ∧ i₁ = i₂ := by omega
  exact ⟨os2ip_injective_of_length_eq (hn₁.trans hn₂.symm) hni.1, hni.2⟩

/-- Low-level total RFC 9605 Section 4.5.1 AES-128-CTR encryption/decryption (involutive byte-wise
XOR with `aes128CtrKeystream`). Callers must enforce `nonce.length = 12` and `data.length ≤ 2 ^ 36`
for counter-block uniqueness; `ctrHmacEncrypt` and `ctrHmacDecrypt` enforce both bounds. -/
def aes128CtrCrypt (encKey : FixedBytes 16) (nonce data : List Byte) : List Byte :=
  xorBytes data (aes128CtrKeystream encKey nonce data.length)

/-- `aes128CtrCrypt` preserves message length. -/
@[simp, scoped grind =] theorem length_aes128CtrCrypt (encKey : FixedBytes 16)
    (nonce data : List Byte) : (aes128CtrCrypt encKey nonce data).length = data.length := by
  simp [aes128CtrCrypt]

/-- `aes128CtrCrypt` is an exact involution. -/
@[simp, scoped grind =] theorem aes128CtrCrypt_involutive (encKey : FixedBytes 16)
    (nonce data : List Byte) :
    aes128CtrCrypt encKey nonce (aes128CtrCrypt encKey nonce data) = data := by
  simp only [aes128CtrCrypt, length_aes128CtrKeystream, xorBytes_length, Nat.min_self]
  exact xorBytes_cancel_right (by simp)

/-- RFC 9605 Section 4.5.1 authenticated input encoding for `compute_tag`:
`I2OSP(len(aad), 8) || I2OSP(len(ct), 8) || I2OSP(tagLen, 8) || nonce || aad || ct`. -/
def ctrHmacAuthData (tagLen : ℕ) (nonce aad ct : List Byte) : Option (List Byte) := do
  let aadLenBytes ← i2osp 8 aad.length
  let ctLenBytes ← i2osp 8 ct.length
  let tagLenBytes ← i2osp 8 tagLen
  return aadLenBytes ++ ctLenBytes ++ tagLenBytes ++ nonce ++ aad ++ ct

/-- `ctrHmacAuthData` is injective on equal-length nonces: fixed-width 8-byte length prefixes
unambiguously delimit `nonce`, `aad`, and `ct`. -/
theorem ctrHmacAuthData_injective {t₁ t₂ : ℕ} {n₁ n₂ a₁ a₂ c₁ c₂ d : List Byte}
    (hn : n₁.length = n₂.length)
    (h₁ : ctrHmacAuthData t₁ n₁ a₁ c₁ = some d)
    (h₂ : ctrHmacAuthData t₂ n₂ a₂ c₂ = some d) :
    t₁ = t₂ ∧ n₁ = n₂ ∧ a₁ = a₂ ∧ c₁ = c₂ := by
  simp only [ctrHmacAuthData, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  rcases h₁ with ⟨al₁, hal₁, cl₁, hcl₁, tl₁, htl₁, rfl⟩
  rcases h₂ with ⟨al₂, hal₂, cl₂, hcl₂, tl₂, htl₂, heq⟩
  simp only [List.append_assoc] at heq
  obtain ⟨haLen, r₁⟩ := i2osp_append_inj hal₁ hal₂ heq.symm
  obtain ⟨hcLen, r₂⟩ := i2osp_append_inj hcl₁ hcl₂ r₁
  obtain ⟨ht, r₃⟩ := i2osp_append_inj htl₁ htl₂ r₂
  obtain ⟨rfl, r₄⟩ := List.append_inj r₃ hn
  obtain ⟨rfl, rfl⟩ := List.append_inj r₄ haLen
  exact ⟨ht, rfl, rfl, rfl⟩

/-- RFC 9605 Section 4.5.1 `compute_tag(auth_key, nonce, aad, ct)`: computes
`HMAC-SHA-256(auth_key, auth_data)` and truncates to the first `tagLen` bytes. -/
def computeCtrHmacTag (tagLen : ℕ) (authKey nonce aad ct : List Byte) : Option (List Byte) :=
  (ctrHmacAuthData tagLen nonce aad ct).map fun authData =>
    (hmacSHA256Bytes authKey authData).take tagLen

/-- `computeCtrHmacTag` returns `tagLen` bytes whenever `tagLen ≤ 32`. -/
theorem length_computeCtrHmacTag {tagLen : ℕ} (ht : tagLen ≤ 32)
    {authKey nonce aad ct tag : List Byte}
    (h : computeCtrHmacTag tagLen authKey nonce aad ct = some tag) : tag.length = tagLen := by
  obtain ⟨ad, -, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.length_take, length_hmacSHA256Bytes]
  exact Nat.min_eq_left ht

/-- RFC 9605 Section 4.5.1 `AEAD.Encrypt(key, nonce, aad, pt)` for `AES-128-CTR + HMAC-SHA-256`
with tag byte length `tagLen` (`10` for 80-bit, `8` for 64-bit, `4` for 32-bit). Returns `none` if
`key.length ≠ 48`, `nonce.length ≠ 12`, `tagLen = 0`, `32 < tagLen`, `2 ^ 36 < pt.length` (the
exact 32-bit block-counter uniqueness bound `16 * 2 ^ 32`, left implicit in RFC 9605 Section
4.5.1's `AES-CTR.Encrypt` pseudocode), or `2 ^ 64 ≤ aad.length`. -/
def ctrHmacEncrypt (tagLen : ℕ) (key nonce aad pt : List Byte) : Option (List Byte) :=
  if key.length = 48 then
    if nonce.length = 12 ∧ 0 < tagLen ∧ tagLen ≤ 32 ∧ pt.length ≤ 2 ^ 36 then
      let sub := deriveCtrHmacSubkeys key
      let encKey : FixedBytes 16 := fun i => sub.1.getD i.val 0
      let innerCt := aes128CtrCrypt encKey nonce pt
      (computeCtrHmacTag tagLen sub.2 nonce aad innerCt).map (innerCt ++ ·)
    else none
  else none

/-- RFC 9605 Section 4.5.1 `AEAD.Decrypt(key, nonce, aad, ct)` for `AES-128-CTR + HMAC-SHA-256`
with tag byte length `tagLen`. Enforces `key.length = 48`, `nonce.length = 12`, `0 < tagLen ≤ 32`,
`tagLen ≤ ct.length`, and inner ciphertext length `ct.length - tagLen ≤ 2 ^ 36`, then verifies the
truncated HMAC tag before decrypting `inner_ct`. -/
def ctrHmacDecrypt (tagLen : ℕ) (key nonce aad ct : List Byte) : Option (List Byte) :=
  if key.length = 48 then
    if nonce.length = 12 ∧ 0 < tagLen ∧ tagLen ≤ 32 ∧ tagLen ≤ ct.length ∧
        ct.length - tagLen ≤ 2 ^ 36 then
      let innerLen := ct.length - tagLen
      let innerCt := ct.take innerLen
      let tag := ct.drop innerLen
      let sub := deriveCtrHmacSubkeys key
      match computeCtrHmacTag tagLen sub.2 nonce aad innerCt with
      | none => none
      | some expectedTag =>
        if tag == expectedTag then
          let encKey : FixedBytes 16 := fun i => sub.1.getD i.val 0
          some (aes128CtrCrypt encKey nonce innerCt)
        else none
    else none
  else none

/-- `ctrHmacEncrypt` succeeds if and only if `key.length = 48`, `nonce.length = 12`,
`0 < tagLen ≤ 32`, `pt.length ≤ 2 ^ 36`, and `aad.length < 2 ^ 64`. -/
@[simp, scoped grind =]
theorem ctrHmacEncrypt_isSome_iff (tagLen : ℕ) (key nonce aad pt : List Byte) :
    (ctrHmacEncrypt tagLen key nonce aad pt).isSome ↔
      key.length = 48 ∧ nonce.length = 12 ∧ 0 < tagLen ∧ tagLen ≤ 32 ∧
        pt.length ≤ 2 ^ 36 ∧ aad.length < 2 ^ 64 := by
  unfold ctrHmacEncrypt
  split_ifs with hkey hpar
  · simp only [Option.isSome_map, computeCtrHmacTag, ctrHmacAuthData, Option.bind_eq_bind,
      Option.pure_def, hkey, hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2, true_and]
    have hct : (aes128CtrCrypt (fun i => (deriveCtrHmacSubkeys key).1.getD i.val 0) nonce pt).length
        < 256 ^ 8 := by
      simp only [length_aes128CtrCrypt]
      omega
    have ht : tagLen < 256 ^ 8 := by omega
    obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hct)
    obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr ht)
    cases ha : i2osp 8 aad.length with
    | none =>
      have hge : 256 ^ 8 ≤ aad.length := i2osp_eq_none_iff.mp ha
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
    | some ab =>
      have hlt : aad.length < 256 ^ 8 := i2osp_isSome_iff.mp (by simp only [ha, Option.isSome_some])
      simp only [Option.bind_some, hcb, htb, Option.isSome_some, true_iff]
      omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro h
    exact hpar ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro h
    exact hkey h.1

/-- `ctrHmacEncrypt` returns `none` whenever `2 ^ 36 < pt.length`, preventing 32-bit AES-CTR
block-counter carry into the 96-bit nonce and wraparound modulo `2 ^ 128`. -/
theorem ctrHmacEncrypt_eq_none_of_length_gt {tagLen : ℕ} {key nonce aad pt : List Byte}
    (hgt : 2 ^ 36 < pt.length) :
    ctrHmacEncrypt tagLen key nonce aad pt = none := by
  rw [← Option.not_isSome_iff_eq_none]
  grind

/-- **Exact RFC 9605 Section 4.5.1 AEAD correctness**: decrypting any ciphertext produced by
`ctrHmacEncrypt` under the same `(tagLen, key, nonce, aad)` recovers `pt`. -/
theorem ctrHmacDecrypt_ctrHmacEncrypt {tagLen : ℕ} {key nonce aad pt ct : List Byte}
    (henc : ctrHmacEncrypt tagLen key nonce aad pt = some ct) :
    ctrHmacDecrypt tagLen key nonce aad ct = some pt := by
  unfold ctrHmacEncrypt at henc
  split_ifs at henc with hkey hpar
  obtain ⟨tag, htag, rfl⟩ := Option.map_eq_some_iff.mp henc
  have htlen : tag.length = tagLen := length_computeCtrHmacTag hpar.2.2.1 htag
  set encKey : FixedBytes 16 := fun i => (deriveCtrHmacSubkeys key).1.getD i.val 0
  set innerCt := aes128CtrCrypt encKey nonce pt
  have hctlen : (innerCt ++ tag).length = innerCt.length + tagLen := by
    simp [htlen]
  have hinnerLe : innerCt.length ≤ 2 ^ 36 := by
    simpa only [innerCt, length_aes128CtrCrypt] using hpar.2.2.2
  unfold ctrHmacDecrypt
  simp only [hkey, hpar.1, hpar.2.1, hpar.2.2.1, hctlen, Nat.le_add_left, Nat.add_sub_cancel,
    hinnerLe, and_self, ↓reduceIte, List.take_left, List.drop_left]
  rw [htag]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact congrArg some (aes128CtrCrypt_involutive encKey nonce pt)

/-- **RFC 9605 Section 4.5.1 authentication soundness**: `ctrHmacDecrypt` returns `some pt` only
when the key, nonce, tag, and `2 ^ 36`-byte inner-ciphertext length bounds hold,
`computeCtrHmacTag` succeeds on `ct.take (ct.length - tagLen)`, the full trailing `tagLen`-byte
tag `ct.drop (ct.length - tagLen)` matches `expectedTag` byte-for-byte, and `pt` is the
AES-128-CTR decryption of the inner ciphertext. -/
theorem ctrHmacDecrypt_sound {tagLen : ℕ} {key nonce aad ct pt : List Byte}
    (hdec : ctrHmacDecrypt tagLen key nonce aad ct = some pt) :
    key.length = 48 ∧ nonce.length = 12 ∧ 0 < tagLen ∧ tagLen ≤ 32 ∧
      tagLen ≤ ct.length ∧ ct.length - tagLen ≤ 2 ^ 36 ∧
      ∃ expectedTag,
        computeCtrHmacTag tagLen (deriveCtrHmacSubkeys key).2 nonce aad
          (ct.take (ct.length - tagLen)) = some expectedTag ∧
        ct.drop (ct.length - tagLen) = expectedTag ∧
        pt = aes128CtrCrypt (fun i => (deriveCtrHmacSubkeys key).1.getD i.val 0) nonce
          (ct.take (ct.length - tagLen)) := by
  unfold ctrHmacDecrypt at hdec
  split_ifs at hdec with hkey hpar
  cases htag : computeCtrHmacTag tagLen (deriveCtrHmacSubkeys key).2 nonce aad
      (ct.take (ct.length - tagLen)) with
  | none =>
    simp only [htag, reduceCtorEq] at hdec
  | some expectedTag =>
    simp only [htag] at hdec
    split_ifs at hdec with heq
    exact ⟨hkey, hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, hpar.2.2.2.2, expectedTag, rfl,
      beq_iff_eq.mp heq, (Option.some.inj hdec).symm⟩

/-- **RFC 9605 Section 4.5.1 tag-mismatch rejection**: if the trailing `tagLen` bytes of `ct`
differ from the expected truncated HMAC tag at any byte (including byte `0`), `ctrHmacDecrypt`
returns `none`. -/
theorem ctrHmacDecrypt_eq_none_of_tag_ne {tagLen : ℕ} {key nonce aad ct expectedTag : List Byte}
    (htag : computeCtrHmacTag tagLen (deriveCtrHmacSubkeys key).2 nonce aad
      (ct.take (ct.length - tagLen)) = some expectedTag)
    (hne : ct.drop (ct.length - tagLen) ≠ expectedTag) :
    ctrHmacDecrypt tagLen key nonce aad ct = none := by
  cases h : ctrHmacDecrypt tagLen key nonce aad ct with
  | none => rfl
  | some pt =>
    obtain ⟨-, -, -, -, -, -, tag', htag', heq, -⟩ := ctrHmacDecrypt_sound h
    rw [htag] at htag'
    exact absurd (heq.trans (Option.some.inj htag').symm) hne

/-- Generic RFC 9605 Section 4.4.3 SFrame encryption parameterized by any deterministic
`NonceCipher` over byte lists. Validates header bounds (`h.Valid` via `encodeHeader`) and
provisioned key-material lengths (`km.key.length = suite.keyLen`, `km.salt.length = suite.nonceLen`;
RFC 9605, Sections 4.4.2-4.4.3 and Section 4.5, Table 1), returning `none` on mismatch. -/
def sframeEncryptWith (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (suite : CipherSuite) (keyStore : ℕ → Option KeyMaterial)
    (h : Header) (metadata pt : List Byte) : Option (List Byte) := do
  let hdr ← encodeHeader h
  let km ← keyStore h.kid
  if km.key.length = suite.keyLen ∧ km.salt.length = suite.nonceLen then
    let nonce ← deriveNonce suite.nonceLen km.salt h.ctr
    let aad := frameAAD hdr metadata
    let ct := E.encrypt km.key pt aad nonce
    return hdr ++ ct
  else none

/-- Generic RFC 9605 Section 4.4.4 SFrame decryption parameterized by any deterministic
`NonceCipher` over byte lists. Validates the canonical header and provisioned key-material lengths
(`km.key.length = suite.keyLen`, `km.salt.length = suite.nonceLen`; RFC 9605, Sections 4.4.2,
4.4.4, and 4.5, Table 1), returning `none` on mismatch. -/
def sframeDecryptWith (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (suite : CipherSuite) (keyStore : ℕ → Option KeyMaterial)
    (metadata sframeCt : List Byte) : Option (List Byte) := do
  let (h, ct) ← parseHeader sframeCt
  let km ← keyStore h.kid
  if km.key.length = suite.keyLen ∧ km.salt.length = suite.nonceLen then
    let nonce ← deriveNonce suite.nonceLen km.salt h.ctr
    let hdr ← encodeHeader h
    let aad := frameAAD hdr metadata
    E.decrypt km.key ct aad nonce
  else none

/-- `sframeEncryptWith` succeeds if and only if `h.Valid` holds and `keyStore h.kid` provisions
key material with exact lengths `suite.keyLen` and `suite.nonceLen`. -/
theorem sframeEncryptWith_isSome_iff
    (E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (suite : CipherSuite) (keyStore : ℕ → Option KeyMaterial)
    (h : Header) (metadata pt : List Byte) :
    (sframeEncryptWith E suite keyStore h metadata pt).isSome ↔
      h.Valid ∧ ∃ km, keyStore h.kid = some km ∧
        km.key.length = suite.keyLen ∧ km.salt.length = suite.nonceLen := by
  unfold sframeEncryptWith
  simp only [Option.bind_eq_bind]
  cases hhdr : encodeHeader h with
  | none =>
    have hnot : ¬ h.Valid := (encodeHeader_eq_none_iff h).mp hhdr
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    exact fun hv => absurd hv hnot
  | some hdr =>
    have hv : h.Valid := (encodeHeader_isSome_iff h).mp (by simp only [hhdr, Option.isSome_some])
    simp only [Option.bind_some, hv, true_and]
    cases hkm : keyStore h.kid with
    | none => simp
    | some km =>
      simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
      split_ifs with hlen
      · have hctr : h.ctr < 256 ^ suite.nonceLen := by
          have h2 : h.ctr < 2 ^ 64 := hv.2
          rw [suite.nonceLen_eq]
          omega
        obtain ⟨nonce, hnonce⟩ := Option.isSome_iff_exists.mp
          ((deriveNonce_isSome_iff suite.nonceLen km.salt h.ctr).mpr ⟨hlen.2, hctr⟩)
        simp only [Option.pure_def, hnonce, Option.bind_some, Option.isSome_some, hlen, and_self]
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        exact hlen

/-- **Generic SFrame decryption soundness**: `sframeDecryptWith` returns `some pt` only when
`sframeCt` parses into a canonical valid header `h` (with canonical encoding `hdr`) and ciphertext
`ct`, `keyStore h.kid` provisions key material with exact lengths `suite.keyLen` and
`suite.nonceLen`, `deriveNonce` succeeds, and `E.decrypt` accepts
`(km.key, ct, frameAAD hdr metadata, nonce)`. -/
theorem sframeDecryptWith_sound
    {E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {suite : CipherSuite} {keyStore : ℕ → Option KeyMaterial}
    {metadata sframeCt pt : List Byte}
    (hdec : sframeDecryptWith E suite keyStore metadata sframeCt = some pt) :
    ∃ h hdr ct km nonce,
      parseHeader sframeCt = some (h, ct) ∧ h.Valid ∧ encodeHeader h = some hdr ∧
      keyStore h.kid = some km ∧
      km.key.length = suite.keyLen ∧ km.salt.length = suite.nonceLen ∧
      deriveNonce suite.nonceLen km.salt h.ctr = some nonce ∧
      E.decrypt km.key ct (frameAAD hdr metadata) nonce = some pt := by
  unfold sframeDecryptWith at hdec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hdec
  rcases hdec with ⟨⟨h, ct⟩, hp, km, hkm, hrest⟩
  split_ifs at hrest with hlen
  simp only [Option.bind_eq_some_iff] at hrest
  rcases hrest with ⟨nonce, hnonce, hdr, hhdr, hE⟩
  exact ⟨h, hdr, ct, km, nonce, hp, (parseHeader_eq_some_imp hp).1, hhdr, hkm, hlen.1, hlen.2,
    hnonce, hE⟩

/-- **Generic SFrame decryption correctness**: for any `NonceCipher.Correct` base AEAD `E`,
`sframeDecryptWith` inverts `sframeEncryptWith` on every valid header and provisioned `KID`. -/
theorem sframeDecryptWith_encryptWith
    {E : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (hE : E.Correct) (suite : CipherSuite) (keyStore : ℕ → Option KeyMaterial)
    {h : Header} {metadata pt sframeCt : List Byte}
    (henc : sframeEncryptWith E suite keyStore h metadata pt = some sframeCt) :
    sframeDecryptWith E suite keyStore metadata sframeCt = some pt := by
  unfold sframeEncryptWith at henc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at henc
  rcases henc with ⟨hdr, hhdr, km, hkm, hrest⟩
  split_ifs at hrest with hlen
  simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hrest
  rcases hrest with ⟨nonce, hnonce, rfl⟩
  simp only [sframeDecryptWith, Option.bind_eq_bind,
    parseHeader_of_encodeHeader_append hhdr, Option.bind_some, hkm, hlen, and_self, ↓reduceIte,
    hnonce, hhdr]
  exact hE _ _ _ _

/-- Concrete end-to-end RFC 9605 Section 4.4.3 + 4.5.1 SFrame encryption for CTR+HMAC suites
(`0x0001`, `0x0002`, `0x0003`) directly from `baseKey`. -/
def sframeCtrHmacEncrypt (suite : CipherSuite) (baseKey : List Byte)
    (h : Header) (metadata pt : List Byte) : Option (List Byte) :=
  if suite.isCtrHmac then do
    let hdr ← encodeHeader h
    let km ← deriveKeySalt suite h.kid baseKey
    let nonce ← deriveNonce suite.nonceLen km.salt h.ctr
    let aad := frameAAD hdr metadata
    let ct ← ctrHmacEncrypt suite.tagLen km.key nonce aad pt
    return hdr ++ ct
  else none

/-- Concrete end-to-end RFC 9605 Section 4.4.4 + 4.5.1 SFrame decryption for CTR+HMAC suites
(`0x0001`, `0x0002`, `0x0003`) directly from a `kid ↦ baseKey` lookup table. -/
def sframeCtrHmacDecrypt (suite : CipherSuite) (baseKeys : ℕ → Option (List Byte))
    (metadata sframeCt : List Byte) : Option (List Byte) :=
  if suite.isCtrHmac then do
    let (h, ct) ← parseHeader sframeCt
    let baseKey ← baseKeys h.kid
    let km ← deriveKeySalt suite h.kid baseKey
    let nonce ← deriveNonce suite.nonceLen km.salt h.ctr
    let hdr ← encodeHeader h
    let aad := frameAAD hdr metadata
    ctrHmacDecrypt suite.tagLen km.key nonce aad ct
  else none

/-- **Exact concrete SFrame decryption correctness** for all three RFC 9605 Section 4.5.1
truncated-tag cipher suites (`AES_128_CTR_HMAC_SHA256_{80,64,32}`). -/
theorem sframeCtrHmacDecrypt_encrypt {suite : CipherSuite} {baseKey : List Byte}
    {baseKeys : ℕ → Option (List Byte)} {h : Header} {metadata pt sframeCt : List Byte}
    (hkey : baseKeys h.kid = some baseKey)
    (henc : sframeCtrHmacEncrypt suite baseKey h metadata pt = some sframeCt) :
    sframeCtrHmacDecrypt suite baseKeys metadata sframeCt = some pt := by
  unfold sframeCtrHmacEncrypt at henc
  split_ifs at henc with hsuite
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at henc
  rcases henc with ⟨hdr, hhdr, km, hkm, nonce, hnonce, ct, hct, rfl⟩
  simp only [sframeCtrHmacDecrypt, hsuite, ↓reduceIte, Option.bind_eq_bind,
    parseHeader_of_encodeHeader_append hhdr, Option.bind_some, hkey, hkm, hnonce, hhdr,
    ctrHmacDecrypt_ctrHmacEncrypt hct]

/-! ## 6. Epoch / KID Forward-Secure Key Ratcheting (RFC 9605, Sections 5.1–5.2) -/

/-- One step of the RFC 9605 Section 5.1 Sender Keys forward-secure key ratchet:
`base_key[i+1] = HKDF-Expand(HKDF-Extract("", base_key[i]), "SFrame 1.0 Ratchet", Nh)`. -/
def ratchetBaseKey (suite : CipherSuite) (baseKey : List Byte) : List Byte :=
  (suiteHkdfExpand suite (deriveSecret suite baseKey) sframeRatchetLabel suite.hashLen).get
    ((suiteHkdfExpand_isSome_iff ..).mpr (by omega))

/-- Iterated RFC 9605 Section 5.1 key ratchet applying `ratchetBaseKey` `steps` times. -/
def ratchetBaseKeyIter (suite : CipherSuite) (baseKey : List Byte) : ℕ → List Byte
  | 0 => baseKey
  | n + 1 => ratchetBaseKey suite (ratchetBaseKeyIter suite baseKey n)

/-- Zero ratchet steps leave `baseKey` unchanged. -/
@[simp, scoped grind =] theorem ratchetBaseKeyIter_zero (suite : CipherSuite)
    (baseKey : List Byte) : ratchetBaseKeyIter suite baseKey 0 = baseKey := rfl

/-- Unfolding one step of `ratchetBaseKeyIter`. -/
@[simp, scoped grind =] theorem ratchetBaseKeyIter_succ (suite : CipherSuite)
    (baseKey : List Byte) (n : ℕ) :
    ratchetBaseKeyIter suite baseKey (n + 1) =
      ratchetBaseKey suite (ratchetBaseKeyIter suite baseKey n) := rfl

/-- `ratchetBaseKey` always outputs `suite.hashLen` bytes. -/
@[simp, scoped grind =] theorem length_ratchetBaseKey (suite : CipherSuite)
    (baseKey : List Byte) : (ratchetBaseKey suite baseKey).length = suite.hashLen :=
  length_of_suiteHkdfExpand_eq_some (Option.some_get _).symm

/-- RFC 9605 Section 5.1 Sender Keys `KID` bit packing (Figure 7):
`KID = (key_generation << rBits) + (ratchet_step % (1 << rBits))`.
Returns `none` unless `rBits ≤ 64` and `keyGen < 2 ^ (64 - rBits)`, ensuring the packed `KID` fits
in RFC 9605's 64-bit `KID` range (`< 2 ^ 64`). -/
def senderKeysKid (rBits keyGen ratchetStep : ℕ) : Option ℕ :=
  if rBits ≤ 64 ∧ keyGen < 2 ^ (64 - rBits) then
    some ((keyGen <<< rBits) + (ratchetStep % (1 <<< rBits)))
  else
    none

/-- `senderKeysKid` succeeds if and only if `rBits ≤ 64` and `keyGen < 2 ^ (64 - rBits)`. -/
@[simp, scoped grind =]
theorem senderKeysKid_isSome_iff (rBits keyGen ratchetStep : ℕ) :
    (senderKeysKid rBits keyGen ratchetStep).isSome ↔
      rBits ≤ 64 ∧ keyGen < 2 ^ (64 - rBits) := by
  unfold senderKeysKid
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hsome => by simp only [Option.isSome_none, Bool.false_eq_true] at hsome,
      fun hdom => absurd hdom h⟩

/-- Every successfully packed Sender Keys `KID` fits in RFC 9605's 64-bit `KID` domain
(`< 2 ^ 64`). -/
theorem senderKeysKid_lt_two_pow_64 {rBits keyGen ratchetStep kid : ℕ}
    (h : senderKeysKid rBits keyGen ratchetStep = some kid) : kid < 2 ^ 64 := by
  unfold senderKeysKid at h
  split_ifs at h with hdom
  rcases Option.some.inj h with rfl
  have hlt : ratchetStep % (1 <<< rBits) < 2 ^ rBits := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using
      Nat.mod_lt ratchetStep (Nat.two_pow_pos rBits)
  have hpow : 2 ^ (64 - rBits) * 2 ^ rBits = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hdom.1]
  have hle : (keyGen + 1) * 2 ^ rBits ≤ 2 ^ 64 :=
    hpow ▸ Nat.mul_le_mul_right (2 ^ rBits) hdom.2
  rw [Nat.shiftLeft_eq]
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

/-- Exact extraction of `keyGen` and `ratchetStep mod 2^rBits` from any successfully packed
`senderKeysKid`. -/
theorem senderKeysKid_extract {rBits keyGen ratchetStep kid : ℕ}
    (h : senderKeysKid rBits keyGen ratchetStep = some kid) :
    kid >>> rBits = keyGen ∧ kid % (1 <<< rBits) = ratchetStep % (1 <<< rBits) := by
  unfold senderKeysKid at h
  split_ifs at h
  rcases Option.some.inj h with rfl
  have hpow : 1 <<< rBits = 2 ^ rBits := by simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 0 < 2 ^ rBits := Nat.two_pow_pos rBits
  have hlt : ratchetStep % 2 ^ rBits < 2 ^ rBits := Nat.mod_lt _ hpos
  simp only [hpow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Sender Keys `KID` packing injectivity**: for fixed `rBits`, any collision between successful
`senderKeysKid` calls forces identical `keyGen` and identical low `rBits` of `ratchetStep`. -/
theorem senderKeysKid_injective {rBits g₁ g₂ r₁ r₂ kid : ℕ}
    (h₁ : senderKeysKid rBits g₁ r₁ = some kid)
    (h₂ : senderKeysKid rBits g₂ r₂ = some kid) :
    g₁ = g₂ ∧ r₁ % (1 <<< rBits) = r₂ % (1 <<< rBits) := by
  have ex₁ := senderKeysKid_extract h₁
  have ex₂ := senderKeysKid_extract h₂
  exact ⟨ex₁.1.symm.trans ex₂.1, ex₁.2.symm.trans ex₂.2⟩

/-- RFC 9605 Section 5.2 MLS `KID` bit packing (Figure 8):
`KID = (context << (sBits + eBits)) + (sender_index << eBits) + (epoch % (1 << eBits))`.
Returns `none` unless `sBits + eBits ≤ 64`, `senderIndex < 2 ^ sBits`, and
`context < 2 ^ (64 - (sBits + eBits))`, preventing out-of-range `senderIndex` values from carrying
into `context` bits and ensuring the packed `KID` fits in RFC 9605's 64-bit `KID` range
(`< 2 ^ 64`). -/
def mlsKid (sBits eBits context senderIndex epoch : ℕ) : Option ℕ :=
  if sBits + eBits ≤ 64 ∧ senderIndex < 2 ^ sBits ∧ context < 2 ^ (64 - (sBits + eBits)) then
    some ((context <<< (sBits + eBits)) + (senderIndex <<< eBits) + (epoch % (1 <<< eBits)))
  else
    none

/-- `mlsKid` succeeds if and only if `sBits + eBits ≤ 64`, `senderIndex < 2 ^ sBits`, and
`context < 2 ^ (64 - (sBits + eBits))`. -/
@[simp, scoped grind =]
theorem mlsKid_isSome_iff (sBits eBits context senderIndex epoch : ℕ) :
    (mlsKid sBits eBits context senderIndex epoch).isSome ↔
      sBits + eBits ≤ 64 ∧ senderIndex < 2 ^ sBits ∧ context < 2 ^ (64 - (sBits + eBits)) := by
  unfold mlsKid
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hsome => by simp at hsome, fun hdom => absurd hdom h⟩

/-- Every successfully packed MLS `KID` fits in RFC 9605's 64-bit `KID` domain (`< 2 ^ 64`). -/
theorem mlsKid_lt_two_pow_64 {sBits eBits context senderIndex epoch kid : ℕ}
    (h : mlsKid sBits eBits context senderIndex epoch = some kid) : kid < 2 ^ 64 := by
  unfold mlsKid at h
  split_ifs at h with hdom
  rcases Option.some.inj h with rfl
  rcases hdom with ⟨hsum, hidx, hctx⟩
  have hltE : epoch % (1 <<< eBits) < 2 ^ eBits := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using Nat.mod_lt epoch (Nat.two_pow_pos eBits)
  have hshC : context <<< (sBits + eBits) = context * 2 ^ (sBits + eBits) := by
    simp [Nat.shiftLeft_eq]
  have hshI : senderIndex <<< eBits = senderIndex * 2 ^ eBits := by simp [Nat.shiftLeft_eq]
  have hpow64 : 2 ^ (64 - (sBits + eBits)) * 2 ^ (sBits + eBits) = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hsum]
  have hcLe : (context + 1) * 2 ^ (sBits + eBits) ≤ 2 ^ 64 := by
    calc (context + 1) * 2 ^ (sBits + eBits)
        ≤ 2 ^ (64 - (sBits + eBits)) * 2 ^ (sBits + eBits) := Nat.mul_le_mul_right _ hctx
      _ = 2 ^ 64 := hpow64
  have hiLe : (senderIndex + 1) * 2 ^ eBits ≤ 2 ^ (sBits + eBits) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hidx
  rw [hshC, hshI]
  rw [Nat.add_mul, Nat.one_mul] at hcLe hiLe
  omega

/-- Exact extraction of `(epoch mod 2^eBits, senderIndex, context)` from any successfully packed
`mlsKid`. -/
theorem mlsKid_extract {sBits eBits context senderIndex epoch kid : ℕ}
    (h : mlsKid sBits eBits context senderIndex epoch = some kid) :
    kid % (1 <<< eBits) = epoch % (1 <<< eBits) ∧
    (kid >>> eBits) % (1 <<< sBits) = senderIndex ∧
    kid >>> (sBits + eBits) = context := by
  unfold mlsKid at h
  split_ifs at h with hdom
  rcases Option.some.inj h with rfl
  have hidx : senderIndex < 2 ^ sBits := hdom.2.1
  have he : 1 <<< eBits = 2 ^ eBits := by simp [Nat.shiftLeft_eq]
  have hs : 1 <<< sBits = 2 ^ sBits := by simp [Nat.shiftLeft_eq]
  have hposE : 0 < 2 ^ eBits := Nat.two_pow_pos eBits
  have hposS : 0 < 2 ^ sBits := Nat.two_pow_pos sBits
  have hltE : epoch % 2 ^ eBits < 2 ^ eBits := Nat.mod_lt _ hposE
  have hshC : context <<< (sBits + eBits) = context * 2 ^ sBits * 2 ^ eBits := by
    simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
  have hshI : senderIndex <<< eBits = senderIndex * 2 ^ eBits := by simp [Nat.shiftLeft_eq]
  have hcomb : context * 2 ^ sBits * 2 ^ eBits + senderIndex * 2 ^ eBits =
      (context * 2 ^ sBits + senderIndex) * 2 ^ eBits := (Nat.add_mul _ _ _).symm
  simp only [he, hs, hshC, hshI, hcomb, Nat.shiftRight_eq_div_pow]
  have hdivE : ((context * 2 ^ sBits + senderIndex) * 2 ^ eBits + epoch % 2 ^ eBits) / 2 ^ eBits =
      context * 2 ^ sBits + senderIndex := by
    rw [Nat.mul_comm, Nat.mul_add_div hposE, Nat.div_eq_of_lt hltE, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltE]
  · rw [hdivE, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx]
  · rw [Nat.pow_add, Nat.mul_comm (2 ^ sBits) (2 ^ eBits), ← Nat.div_div_eq_div_mul, hdivE,
      Nat.mul_comm, Nat.mul_add_div hposS, Nat.div_eq_of_lt hidx, Nat.add_zero]

/-- **MLS `KID` packing injectivity**: for fixed `(sBits, eBits)`, any collision between successful
`mlsKid` calls forces identical `context`, identical `senderIndex`, and identical low `eBits` of
`epoch`. -/
theorem mlsKid_injective {sBits eBits c₁ c₂ s₁ s₂ e₁ e₂ kid : ℕ}
    (h₁ : mlsKid sBits eBits c₁ s₁ e₁ = some kid)
    (h₂ : mlsKid sBits eBits c₂ s₂ e₂ = some kid) :
    c₁ = c₂ ∧ s₁ = s₂ ∧ e₁ % (1 <<< eBits) = e₂ % (1 <<< eBits) := by
  have ex₁ := mlsKid_extract h₁
  have ex₂ := mlsKid_extract h₂
  exact ⟨ex₁.2.2.symm.trans ex₂.2.2, ex₁.2.1.symm.trans ex₂.2.1, ex₁.1.symm.trans ex₂.1⟩

/-- RFC 9605 Figure 7 (`senderKeysKid`) agrees identically with the `sBits = 0, senderIndex = 0`
specialization of Figure 8 (`mlsKid`), including 64-bit domain validation. -/
theorem senderKeysKid_eq_mlsKid (rBits keyGen ratchetStep : ℕ) :
    senderKeysKid rBits keyGen ratchetStep = mlsKid 0 rBits keyGen 0 ratchetStep := by
  unfold senderKeysKid mlsKid
  simp only [Nat.zero_add, Nat.pow_zero, Nat.zero_lt_one, true_and, Nat.zero_shiftLeft,
    Nat.add_zero]

end Cslib.Crypto.Protocols.SFrame
