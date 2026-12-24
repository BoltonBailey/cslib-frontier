/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.KDF.HKDF
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
public import Mathlib.Data.FinEnum

/-!
# TLS 1.3 PQ/T Hybrid Key Exchange (RFC 9954 / RFC 10024) and Role/Identity Context Framing

Canonical byte-level specification for Post-Quantum / Traditional (PQ/T) hybrid key exchange in
TLS 1.3 (RFC 9954 §3 concatenation construction; RFC 10024 §§4.1--4.3, 7.1--7.3 `ecdhe-mlkem`
hybrid groups) together with RFC 8446 §4.4.3 / RFC 9846 §4.5.2 `CertificateVerify` role
framing and library-defined custom role/identity context encodings inspired by the Selfie
reflection discussion in RFC 9846 (`tls13bis`, Appendix F.8, "External PSKs and Rerouting") and
RFC 9257 §4.1 ("Shared PSKs"), contrasted with RFC 9258 §5.1 (`ImportedIdentity`) external-PSK
diversification:

* **Hybrid named groups (`HybridNamedGroup`)**: `X25519MLKEM768` (`0x11EC`, PQ-first),
  `SecP256r1MLKEM768` (`0x11EB`, traditional-first), and `SecP384r1MLKEM1024` (`0x11ED`,
  traditional-first), with exact component byte lengths, 2-byte big-endian `codepointBytes`,
  client/server `key_exchange` concatenation/parsing (`encodeClientKeyShare`,
  `decodeClientKeyShare`, `encodeServerKeyShare`, `decodeServerKeyShare`), RFC 8446 §4.2.8 /
  RFC 9846 §4.3.8 `KeyShareEntry` wire framing (`encodeKeyShareEntry`, enforcing
  `1 ≤ |key_exchange| < 2^16`), and bare shared-secret concatenation (`combineSharedSecret`).
* **TLS 1.3 `HkdfLabel` and SHA-256 hybrid key schedule (`encodeHkdfLabel`,
  `tls13ExpandLabelSHA256`, `tls13DeriveSecretSHA256`, `tls13HybridKeyScheduleSHA256`)**: enforces
  RFC 8446 §7.1 / RFC 9846 §7.1 `HkdfLabel` bounds (`1 ≤ |label| < 250`, `|context| < 256`),
  32-byte digest-length checks on the caller-supplied precomputed SHA-256 digests in
  `tls13DeriveSecretSHA256` and `tls13HybridKeyScheduleSHA256` (used as `HkdfLabel` context for
  traffic-secret derivation rather than hashing raw handshake messages internally), and exact
  RFC 10024 §4.3 component shared-secret lengths (`|ssPQ| = group.pqSsLen`,
  `|ssTrad| = group.tradSsLen`) and concatenation order before feeding
  `combineSharedSecret group ssPQ ssTrad` directly into `Cslib.Crypto.HKDF.hkdfExtractSHA256` with
  no intermediate pre-hash combiner, propagating `Option` rejection on out-of-range inputs and
  returning `Option (Cslib.Crypto.Protocols.Handshake.TLS13KeySchedule (List Byte))`.
* **RFC 8446 / RFC 9846 `CertificateVerify` framing (`EndpointRole`, `roleCertVerifyInput`)**:
  unifies client and server `CertificateVerify` signing inputs (agreeing on `.server` with
  `TLS13Core.certVerifyInput`) and proves joint injectivity in `(role, transcriptHash)`.
* **Library-defined custom role and identity context encodings (`RoleBoundContext`,
  `encodeRoleBoundContext`, `encodeExternalPskContext`)**: custom prefix-free encodings inspired by
  RFC 9846 Appendix F.8 (security-considerations prose pointing to RFC 9257, not a wire format) and
  RFC 9257 / RFC 9258 external-PSK guidance. These are **not** RFC wire formats: RFC 9258 §5.1
  instead diversifies external PSKs at import time via `ImportedIdentity` carrying non-empty
  `external_identity<1..2^16-1>`, `context<0..2^16-1>`, `target_protocol`, and `target_kdf`.

All byte-level definitions are `@[expose]` so test vectors in
`CslibFrontierTests.Crypto.TLS13PQHybrid` reduce directly in the Lean kernel (`decide +kernel`).
As an executable byte specification, this module makes no cryptographic hardness claim on SHA-256
or HMAC-SHA-256; computational security reductions live in sibling modules `HybridKEX`, `Selfie`,
`Efficiency`, and `Asymptotic`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridNamedGroup`: RFC 10024 PQ/T hybrid named
  groups with wire codepoints, concatenation order, and component lengths.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridClientKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridServerKeyShare`: typed byte share records.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeClientKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.decodeClientKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeServerKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.decodeServerKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeKeyShareEntry`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.combineSharedSecret`: RFC 9954 / RFC 10024 wire
  and shared-secret concatenation codecs.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeHkdfLabel`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.tls13ExpandLabelSHA256`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.tls13DeriveSecretSHA256`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.tls13HybridKeyScheduleSHA256`: RFC 8446 /
  RFC 9846 / RFC 9954 / RFC 10024 SHA-256 hybrid key schedule over precomputed digests.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.EndpointRole`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.roleCertVerifyInput`: client/server roles and
  RFC 8446 §4.4.3 / RFC 9846 §4.5.2 `CertificateVerify` signing inputs.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.RoleBoundContext`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeRoleBoundContext`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeExternalPskContext`: library-defined custom
  role- and identity-binding context encodings inspired by RFC 9257 / RFC 9258 / RFC 9846
  Appendix F.8 (not RFC wire formats).

## Main results

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridNamedGroup.codepoint_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.decodeClientKeyShare_encodeClientKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.decodeServerKeyShare_encodeServerKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.combineSharedSecret_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeKeyShareEntry_isSome_iff`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeKeyShareEntry_append_inj`: exact wire
  round-trips, domain bounds, prefix-free injectivity, and secret-concatenation injectivity.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeHkdfLabel_append_inj`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeHkdfLabel_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.length_tls13DeriveSecretSHA256`: prefix-free
  `HkdfLabel` injectivity and exact 32-byte SHA-256 key-schedule lengths.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.roleCertVerifyInput_server`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.roleCertVerifyInput_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeRoleBoundContext_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeRoleBoundContext_ne_swap_roles`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeRoleBoundContext_ne_swap_ids`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeExternalPskContext_ne_swap`: role and
  identity separation theorems preventing reflection collisions.

## References

* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2--2.3.
* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Sections 4.1--4.2 (`i2osp`).
* Standards with verified section locators cited above:
  E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, RFC 8446 (2018),
  Sections 4.2.8 (`KeyShareEntry`), 4.4.3 (`CertificateVerify`), and 7.1 (`HkdfLabel` / key
  schedule), and RFC 9846 (`tls13bis`, July 2026), Sections 4.3.8 (`KeyShareEntry`), 4.5.2
  (`CertificateVerify`), 7.1 and Figure 5 (`HkdfLabel` / key schedule), and Appendix F.8
  ("External PSKs and Rerouting"); D. Stebila, S. Fluhrer, S. Gueron, *Hybrid key exchange in
  TLS 1.3*, RFC 9954 (`draft-ietf-tls-hybrid-design`), Section 3 (Section 3.3 fixed-length
  shared-secret concatenation construction); K. Kwiatkowski, P. Kampanakis, B. E. Westerbaan,
  D. Stebila, *Post-Quantum Traditional (PQ/T) Hybrid Key Agreement Mechanisms for TLS 1.3*,
  RFC 10024 (`draft-ietf-tls-ecdhe-mlkem`, August 2026), Sections 4.1--4.2 (client and server key
  shares), 4.3 (shared-secret component lengths and concatenation orders), and 7.1--7.3
  (`NamedGroup` codepoints); R. Housley, J. Hoyland, M. Sethi, C. A. Wood, *Guidance for External
  Pre-Shared Key (PSK) Usage in TLS*, RFC 9257, Section 4.1 ("Shared PSKs"); D. Benjamin,
  C. A. Wood, *Importing External Pre-Shared Keys (PSKs) for TLS 1.3*, RFC 9258, Section 5.1
  ("External PSK Diversification" / `ImportedIdentity`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.HKDF Cslib.Crypto.Protocols.Handshake

/-! ### 1. RFC 10024 PQ/T Hybrid Named Groups -/

/-- Standard PQ/T hybrid `NamedGroup` instantiations for TLS 1.3 (RFC 10024 §§4.1--4.3,
7.1--7.3). -/
inductive HybridNamedGroup where
  /-- `X25519MLKEM768` (`0x11EC`): ML-KEM-768 concatenated before X25519 in shares and secret. -/
  | x25519MLKEM768
  /-- `SecP256r1MLKEM768` (`0x11EB`): secp256r1 concatenated before ML-KEM-768. -/
  | secP256r1MLKEM768
  /-- `SecP384r1MLKEM1024` (`0x11ED`): secp384r1 concatenated before ML-KEM-1024. -/
  | secP384r1MLKEM1024
  deriving DecidableEq, Repr

instance : FinEnum HybridNamedGroup :=
  FinEnum.ofList [.x25519MLKEM768, .secP256r1MLKEM768, .secP384r1MLKEM1024]
    (by rintro (_ | _ | _) <;> decide)

namespace HybridNamedGroup

/-- Two-byte TLS `NamedGroup` IANA codepoint (`uint16`, RFC 10024 §§7.1--7.3). -/
def codepoint : HybridNamedGroup → ℕ
  | .x25519MLKEM768 => 0x11EC
  | .secP256r1MLKEM768 => 0x11EB
  | .secP384r1MLKEM1024 => 0x11ED

/-- Whether the post-quantum component precedes the traditional ECDHE component in the wire share
and combined shared secret. `X25519MLKEM768` places ML-KEM-768 first (`true`), while
`SecP256r1MLKEM768` and `SecP384r1MLKEM1024` place ECDHE first (`false`). -/
def pqFirst : HybridNamedGroup → Bool
  | .x25519MLKEM768 => true
  | .secP256r1MLKEM768 => false
  | .secP384r1MLKEM1024 => false

/-- Byte length of the post-quantum encapsulation key (`ek`, FIPS 203 ML-KEM-768 / ML-KEM-1024). -/
def pqPkLen : HybridNamedGroup → ℕ
  | .x25519MLKEM768 => 1184
  | .secP256r1MLKEM768 => 1184
  | .secP384r1MLKEM1024 => 1568

/-- Byte length of the post-quantum ciphertext (`ct`, FIPS 203 ML-KEM-768 / ML-KEM-1024). -/
def pqCtLen : HybridNamedGroup → ℕ
  | .x25519MLKEM768 => 1088
  | .secP256r1MLKEM768 => 1088
  | .secP384r1MLKEM1024 => 1568

/-- Byte length of the post-quantum shared secret (`32` bytes for all ML-KEM parameter sets,
RFC 10024 §4.3). -/
def pqSsLen : HybridNamedGroup → ℕ
  | .x25519MLKEM768 => 32
  | .secP256r1MLKEM768 => 32
  | .secP384r1MLKEM1024 => 32

/-- Byte length of the traditional ECDHE public key share (`32` for X25519, `65` uncompressed P-256,
`97` uncompressed P-384). -/
def tradShareLen : HybridNamedGroup → ℕ
  | .x25519MLKEM768 => 32
  | .secP256r1MLKEM768 => 65
  | .secP384r1MLKEM1024 => 97

/-- Byte length of the traditional ECDHE shared secret (`32` for X25519 / P-256, `48` for P-384,
RFC 10024 §4.3). -/
def tradSsLen : HybridNamedGroup → ℕ
  | .x25519MLKEM768 => 32
  | .secP256r1MLKEM768 => 32
  | .secP384r1MLKEM1024 => 48

/-- Total byte length of a `ClientHello` hybrid `key_exchange` share. -/
def clientShareLen (g : HybridNamedGroup) : ℕ :=
  g.pqPkLen + g.tradShareLen

/-- Total byte length of a `ServerHello` hybrid `key_exchange` share. -/
def serverShareLen (g : HybridNamedGroup) : ℕ :=
  g.pqCtLen + g.tradShareLen

/-- Total byte length of the concatenated hybrid shared secret. -/
def combinedSsLen (g : HybridNamedGroup) : ℕ :=
  g.pqSsLen + g.tradSsLen

/-- Exact 2-byte big-endian wire encoding of `g.codepoint`. -/
def codepointBytes : HybridNamedGroup → List Byte
  | .x25519MLKEM768 => [0x11, 0xEC]
  | .secP256r1MLKEM768 => [0x11, 0xEB]
  | .secP384r1MLKEM1024 => [0x11, 0xED]

/-- `codepointBytes g` always has length `2`. -/
@[simp, scoped grind =] theorem length_codepointBytes (g : HybridNamedGroup) :
    g.codepointBytes.length = 2 := by
  cases g <;> rfl

/-- `codepointBytes g` agrees with `i2osp 2 g.codepoint`. -/
theorem i2osp_codepoint (g : HybridNamedGroup) :
    i2osp 2 g.codepoint = some g.codepointBytes := by
  cases g <;> decide

/-- Distinct hybrid groups have distinct `NamedGroup` codepoints. -/
theorem codepoint_injective : Function.Injective codepoint := by
  rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | cases h

/-- Distinct hybrid groups have distinct 2-byte wire codepoints. -/
theorem codepointBytes_injective : Function.Injective codepointBytes := by
  rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | cases h

/-- `clientShareLen` linear unfolding equation for `grind`. -/
@[scoped grind =] theorem clientShareLen_eq (g : HybridNamedGroup) :
    g.clientShareLen = g.pqPkLen + g.tradShareLen := rfl

/-- `serverShareLen` linear unfolding equation for `grind`. -/
@[scoped grind =] theorem serverShareLen_eq (g : HybridNamedGroup) :
    g.serverShareLen = g.pqCtLen + g.tradShareLen := rfl

/-- `combinedSsLen` linear unfolding equation for `grind`. -/
@[scoped grind =] theorem combinedSsLen_eq (g : HybridNamedGroup) :
    g.combinedSsLen = g.pqSsLen + g.tradSsLen := rfl

end HybridNamedGroup

/-! ### 2. Hybrid Key Shares, `KeyShareEntry`, and Shared-Secret Concatenation -/

/-- Structured components of a hybrid `ClientHello` key share. -/
structure HybridClientKeyShare where
  /-- Post-quantum KEM encapsulation key bytes. -/
  pqPK : List Byte
  /-- Traditional ECDHE ephemeral public share bytes. -/
  tradShare : List Byte
  deriving DecidableEq, Repr

/-- Exact byte-length validity predicate for a `HybridClientKeyShare` under group `g`. -/
structure HybridClientKeyShare.Valid (g : HybridNamedGroup) (ks : HybridClientKeyShare) : Prop where
  /-- Post-quantum public key matches `g.pqPkLen`. -/
  pqPK_length : ks.pqPK.length = g.pqPkLen
  /-- Traditional public share matches `g.tradShareLen`. -/
  tradShare_length : ks.tradShare.length = g.tradShareLen

/-- Structured components of a hybrid `ServerHello` key share. -/
structure HybridServerKeyShare where
  /-- Post-quantum KEM ciphertext bytes. -/
  pqCT : List Byte
  /-- Traditional ECDHE ephemeral public share bytes. -/
  tradShare : List Byte
  deriving DecidableEq, Repr

/-- Exact byte-length validity predicate for a `HybridServerKeyShare` under group `g`. -/
structure HybridServerKeyShare.Valid (g : HybridNamedGroup) (ks : HybridServerKeyShare) : Prop where
  /-- Post-quantum ciphertext matches `g.pqCtLen`. -/
  pqCT_length : ks.pqCT.length = g.pqCtLen
  /-- Traditional public share matches `g.tradShareLen`. -/
  tradShare_length : ks.tradShare.length = g.tradShareLen

/-- Serialize a hybrid `ClientHello` key share in the exact RFC 10024 §4.1 concatenation order for
`g`: `pqPK ‖ tradShare` when `g.pqFirst = true` (`X25519MLKEM768`), and `tradShare ‖ pqPK`
otherwise. -/
def encodeClientKeyShare (g : HybridNamedGroup) (ks : HybridClientKeyShare) : List Byte :=
  if g.pqFirst then ks.pqPK ++ ks.tradShare else ks.tradShare ++ ks.pqPK

/-- Parse a hybrid `ClientHello` key share of exact length `g.clientShareLen`. -/
def decodeClientKeyShare (g : HybridNamedGroup) (bs : List Byte) : Option HybridClientKeyShare :=
  if bs.length = g.clientShareLen then
    if g.pqFirst then
      some ⟨bs.take g.pqPkLen, bs.drop g.pqPkLen⟩
    else
      some ⟨bs.drop g.tradShareLen, bs.take g.tradShareLen⟩
  else
    none

/-- Serialize a hybrid `ServerHello` key share in the exact RFC 10024 §4.2 concatenation order for
`g`: `pqCT ‖ tradShare` when `g.pqFirst = true` (`X25519MLKEM768`), and `tradShare ‖ pqCT`
otherwise. -/
def encodeServerKeyShare (g : HybridNamedGroup) (ks : HybridServerKeyShare) : List Byte :=
  if g.pqFirst then ks.pqCT ++ ks.tradShare else ks.tradShare ++ ks.pqCT

/-- Parse a hybrid `ServerHello` key share of exact length `g.serverShareLen`. -/
def decodeServerKeyShare (g : HybridNamedGroup) (bs : List Byte) : Option HybridServerKeyShare :=
  if bs.length = g.serverShareLen then
    if g.pqFirst then
      some ⟨bs.take g.pqCtLen, bs.drop g.pqCtLen⟩
    else
      some ⟨bs.drop g.tradShareLen, bs.take g.tradShareLen⟩
  else
    none

/-- RFC 9954 §3.3 / RFC 10024 §4.3 bare hybrid shared-secret concatenation fed directly into
`HKDF-Extract`: `ssPQ ‖ ssTrad` when `g.pqFirst = true` (`X25519MLKEM768`), and `ssTrad ‖ ssPQ`
otherwise (`SecP256r1MLKEM768`, `SecP384r1MLKEM1024`). -/
def combineSharedSecret (g : HybridNamedGroup) (ssPQ ssTrad : List Byte) : List Byte :=
  if g.pqFirst then ssPQ ++ ssTrad else ssTrad ++ ssPQ

/-- Encoded byte length of `encodeClientKeyShare`. -/
@[simp, scoped grind =] theorem length_encodeClientKeyShare (g : HybridNamedGroup)
    (ks : HybridClientKeyShare) :
    (encodeClientKeyShare g ks).length = ks.pqPK.length + ks.tradShare.length := by
  cases h : g.pqFirst <;> simp [encodeClientKeyShare, h, Nat.add_comm]

/-- Encoded byte length of `encodeServerKeyShare`. -/
@[simp, scoped grind =] theorem length_encodeServerKeyShare (g : HybridNamedGroup)
    (ks : HybridServerKeyShare) :
    (encodeServerKeyShare g ks).length = ks.pqCT.length + ks.tradShare.length := by
  cases h : g.pqFirst <;> simp [encodeServerKeyShare, h, Nat.add_comm]

/-- Encoded byte length of `combineSharedSecret`. -/
@[simp, scoped grind =] theorem length_combineSharedSecret (g : HybridNamedGroup)
    (ssPQ ssTrad : List Byte) :
    (combineSharedSecret g ssPQ ssTrad).length = ssPQ.length + ssTrad.length := by
  cases h : g.pqFirst <;> simp [combineSharedSecret, h, Nat.add_comm]

/-- Exact round-trip decoding of any valid `HybridClientKeyShare`. -/
@[simp, scoped grind =] theorem decodeClientKeyShare_encodeClientKeyShare {g : HybridNamedGroup}
    {ks : HybridClientKeyShare} (h : ks.Valid g) :
    decodeClientKeyShare g (encodeClientKeyShare g ks) = some ks := by
  cases hpf : g.pqFirst <;>
    simp [decodeClientKeyShare, encodeClientKeyShare, HybridNamedGroup.clientShareLen,
      h.pqPK_length, h.tradShare_length, hpf, Nat.add_comm]

/-- Exact round-trip decoding of any valid `HybridServerKeyShare`. -/
@[simp, scoped grind =] theorem decodeServerKeyShare_encodeServerKeyShare {g : HybridNamedGroup}
    {ks : HybridServerKeyShare} (h : ks.Valid g) :
    decodeServerKeyShare g (encodeServerKeyShare g ks) = some ks := by
  cases hpf : g.pqFirst <;>
    simp [decodeServerKeyShare, encodeServerKeyShare, HybridNamedGroup.serverShareLen,
      h.pqCT_length, h.tradShare_length, hpf, Nat.add_comm]

/-- Injectivity of `combineSharedSecret` on inputs with matching component lengths. -/
theorem combineSharedSecret_injective {g : HybridNamedGroup}
    {pq₁ trad₁ pq₂ trad₂ : List Byte}
    (hpq : pq₁.length = pq₂.length) (htrad : trad₁.length = trad₂.length)
    (heq : combineSharedSecret g pq₁ trad₁ = combineSharedSecret g pq₂ trad₂) :
    pq₁ = pq₂ ∧ trad₁ = trad₂ := by
  cases hpf : g.pqFirst <;>
    simp only [combineSharedSecret, hpf, Bool.false_eq_true, ↓reduceIte] at heq
  · exact (List.append_inj heq htrad).symm
  · exact List.append_inj heq hpq

private theorem i2osp_lenPrefix_append_inj {k : ℕ} {l₁ l₂ x₁ x₂ r₁ r₂ : List Byte}
    (h₁ : i2osp k x₁.length = some l₁) (h₂ : i2osp k x₂.length = some l₂)
    (heq : l₁ ++ (x₁ ++ r₁) = l₂ ++ (x₂ ++ r₂)) : x₁ = x₂ ∧ r₁ = r₂ :=
  let ⟨hlen, hrest⟩ := i2osp_append_inj h₁ h₂ heq
  List.append_inj hrest hlen

/-- RFC 8446 §4.2.8 / RFC 9846 §4.3.8 `KeyShareEntry` wire framing
(`opaque key_exchange<1..2^16-1>`): `NamedGroup (2B) ‖ uint16 length (2B) ‖ share`, returning
`none` when `keyExchange` is empty or `65536 ≤ keyExchange.length`. -/
def encodeKeyShareEntry (g : HybridNamedGroup) (keyExchange : List Byte) : Option (List Byte) :=
  if 1 ≤ keyExchange.length then
    (i2osp 2 keyExchange.length).map fun lenBytes => g.codepointBytes ++ lenBytes ++ keyExchange
  else
    none

/-- `encodeKeyShareEntry` succeeds iff `1 ≤ keyExchange.length` and `keyExchange.length < 65536`
(RFC 8446 §4.2.8 / RFC 9846 §4.3.8 `opaque key_exchange<1..2^16-1>`). -/
@[simp, scoped grind =] theorem encodeKeyShareEntry_isSome_iff
    (g : HybridNamedGroup) (keyExchange : List Byte) :
    (encodeKeyShareEntry g keyExchange).isSome ↔
      1 ≤ keyExchange.length ∧ keyExchange.length < 256 ^ 2 := by
  by_cases h : 1 ≤ keyExchange.length <;> simp [encodeKeyShareEntry, h]

/-- Prefix-free injectivity of `encodeKeyShareEntry`: matching prefixes recover group, payload, and
trailing suffix. -/
theorem encodeKeyShareEntry_append_inj {g₁ g₂ : HybridNamedGroup}
    {k₁ k₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : encodeKeyShareEntry g₁ k₁ = some f₁) (h₂ : encodeKeyShareEntry g₂ k₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : g₁ = g₂ ∧ k₁ = k₂ ∧ r₁ = r₂ := by
  simp only [encodeKeyShareEntry] at h₁ h₂
  split at h₁
  · split at h₂
    · obtain ⟨len₁, hlen₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨len₂, hlen₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      simp only [List.append_assoc] at heq
      obtain ⟨hcp, hrest⟩ := List.append_inj heq (by simp)
      exact ⟨HybridNamedGroup.codepointBytes_injective hcp,
        i2osp_lenPrefix_append_inj hlen₁ hlen₂ hrest⟩
    · cases h₂
  · cases h₁

/-! ### 3. RFC 8446 / RFC 9846 `HkdfLabel` and SHA-256 Hybrid Key Schedule -/

/-- Exact 6-byte TLS 1.3 `HkdfLabel` prefix `"tls13 "`. -/
def tls13LabelPrefix : List Byte :=
  asciiBytes "tls13 "

/-- `tls13LabelPrefix` has exact length `6`. -/
@[simp, scoped grind =] theorem length_tls13LabelPrefix : tls13LabelPrefix.length = 6 := rfl

/-- Exact RFC 8446 / RFC 9846 §7.1 `HkdfLabel` wire encoding
(`uint16 length; opaque label<7..255>; opaque context<0..255>;`):
`uint16 length ‖ uint8 (6 + |label|) ‖ "tls13 " ‖ label ‖ uint8 |context| ‖ context`.
Returns `none` if `length ≥ 256 ^ 2`, `label` is empty (`6 + |label| < 7`),
`6 + label.length ≥ 256`, or `context.length ≥ 256`. -/
def encodeHkdfLabel (outLen : ℕ) (label context : List Byte) : Option (List Byte) :=
  if 1 ≤ label.length then
    let fullLabel := tls13LabelPrefix ++ label
    (i2osp 2 outLen).bind fun lenB =>
      (i2osp 1 fullLabel.length).bind fun lblLenB =>
        (i2osp 1 context.length).map fun ctxLenB =>
          lenB ++ lblLenB ++ fullLabel ++ ctxLenB ++ context
  else
    none

private theorem isSome_bind_eq {α β : Type} (o : Option α) (f : α → Option β) (b : Bool)
    (hf : ∀ a, (f a).isSome = b) : (o.bind f).isSome = (o.isSome && b) := by
  cases o <;> simp [hf]

/-- `encodeHkdfLabel` succeeds iff `outLen < 65536`, `1 ≤ label.length`, `label.length < 250`,
and `context.length < 256` (RFC 8446 / RFC 9846 §7.1 `opaque label<7..255>`). -/
@[simp, scoped grind =] theorem encodeHkdfLabel_isSome_iff
    (outLen : ℕ) (label context : List Byte) :
    (encodeHkdfLabel outLen label context).isSome ↔
      outLen < 256 ^ 2 ∧ 1 ≤ label.length ∧ label.length < 250 ∧ context.length < 256 := by
  by_cases h : 1 ≤ label.length
  · simp only [encodeHkdfLabel, h, ↓reduceIte, true_and]
    rw [isSome_bind_eq _ _ _ fun _ => isSome_bind_eq _ _ _ fun _ => Option.isSome_map]
    simp only [Bool.and_eq_true, i2osp_isSome_iff, List.length_append, length_tls13LabelPrefix,
      pow_one]
    omega
  · simp [encodeHkdfLabel, h]

/-- Prefix-free injectivity of `encodeHkdfLabel`: matching prefixes uniquely determine output
length, label, context, and remaining suffix. -/
theorem encodeHkdfLabel_append_inj {n₁ n₂ : ℕ} {l₁ l₂ c₁ c₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : encodeHkdfLabel n₁ l₁ c₁ = some f₁) (h₂ : encodeHkdfLabel n₂ l₂ c₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : n₁ = n₂ ∧ l₁ = l₂ ∧ c₁ = c₂ ∧ r₁ = r₂ := by
  simp only [encodeHkdfLabel] at h₁ h₂
  split at h₁
  · split at h₂
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨len₁, hlen₁, lbl₁, hlbl₁, ctx₁, hctx₁, rfl⟩ := h₁
      obtain ⟨len₂, hlen₂, lbl₂, hlbl₂, ctx₂, hctx₂, rfl⟩ := h₂
      simp only [List.append_assoc] at heq
      obtain ⟨hn, hrest⟩ := i2osp_append_inj hlen₁ hlen₂ heq
      rw [← List.append_assoc tls13LabelPrefix l₁, ← List.append_assoc tls13LabelPrefix l₂] at hrest
      obtain ⟨hfl, hrest⟩ := i2osp_lenPrefix_append_inj hlbl₁ hlbl₂ hrest
      exact ⟨hn, List.append_cancel_left hfl, i2osp_lenPrefix_append_inj hctx₁ hctx₂ hrest⟩
    · cases h₂
  · cases h₁

/-- `encodeHkdfLabel` is injective on all valid `(outLen, label, context)` triples. -/
theorem encodeHkdfLabel_injective {n₁ n₂ : ℕ} {l₁ l₂ c₁ c₂ bs : List Byte}
    (h₁ : encodeHkdfLabel n₁ l₁ c₁ = some bs) (h₂ : encodeHkdfLabel n₂ l₂ c₂ = some bs) :
    n₁ = n₂ ∧ l₁ = l₂ ∧ c₁ = c₂ :=
  let ⟨hn, hl, hc, _⟩ := encodeHkdfLabel_append_inj (r₁ := []) (r₂ := []) h₁ h₂ (by simp)
  ⟨hn, hl, hc⟩

/-- RFC 8446 / RFC 9846 §7.1 `HKDF-Expand-Label` instantiated with `HKDF-SHA256`, returning `none`
when `encodeHkdfLabel` or RFC 5869 `HKDF-Expand` rejects out-of-range lengths (`outLen > 255 * 32`,
`label` empty or `≥ 250` bytes, or `context.length ≥ 256`). -/
def tls13ExpandLabelSHA256 (secret label context : List Byte) (outLen : ℕ) : Option (List Byte) :=
  (encodeHkdfLabel outLen label context).bind fun info =>
    hkdfExpandSHA256 secret info outLen

/-- `tls13ExpandLabelSHA256` succeeds iff `ValidHKDFExpandLen 32 outLen` (`outLen ≤ 255 * 32`),
`1 ≤ label.length`, `label.length < 250`, and `context.length < 256`. -/
@[simp] theorem tls13ExpandLabelSHA256_isSome_iff
    (secret label context : List Byte) (outLen : ℕ) :
    (tls13ExpandLabelSHA256 secret label context outLen).isSome ↔
      ValidHKDFExpandLen 32 outLen ∧ 1 ≤ label.length ∧ label.length < 250 ∧
        context.length < 256 := by
  unfold tls13ExpandLabelSHA256
  rw [isSome_bind_eq _ _ (decide (ValidHKDFExpandLen 32 outLen)) fun info =>
    Bool.eq_iff_iff.mpr (by simp)]
  simp only [Bool.and_eq_true, encodeHkdfLabel_isSome_iff, decide_eq_true_eq]
  unfold ValidHKDFExpandLen
  omega

/-- Any successful output of `tls13ExpandLabelSHA256` has exact length `outLen`. -/
theorem length_of_tls13ExpandLabelSHA256_eq_some {secret label context okm : List Byte}
    {outLen : ℕ} (h : tls13ExpandLabelSHA256 secret label context outLen = some okm) :
    okm.length = outLen := by
  obtain ⟨_, _, hexp⟩ := Option.bind_eq_some_iff.mp h
  exact length_of_hkdfExpandSHA256_eq_some hexp

/-- `tls13ExpandLabelSHA256` returns `some` of length `outLen` on valid RFC 5869 / `HkdfLabel`
bounds, and `none` otherwise. -/
@[scoped grind =] theorem length_tls13ExpandLabelSHA256 (secret label context : List Byte)
    (outLen : ℕ) :
    (tls13ExpandLabelSHA256 secret label context outLen).map List.length =
      if ValidHKDFExpandLen 32 outLen ∧ 1 ≤ label.length ∧ label.length < 250 ∧
          context.length < 256 then
        some outLen
      else none := by
  by_cases h : ValidHKDFExpandLen 32 outLen ∧ 1 ≤ label.length ∧ label.length < 250 ∧
      context.length < 256
  · obtain ⟨okm, hokm⟩ := Option.isSome_iff_exists.mp
      ((tls13ExpandLabelSHA256_isSome_iff secret label context outLen).mpr h)
    simp [h, hokm, length_of_tls13ExpandLabelSHA256_eq_some hokm]
  · have hnone : tls13ExpandLabelSHA256 secret label context outLen = none :=
      Option.not_isSome_iff_eq_none.mp fun hs =>
        h ((tls13ExpandLabelSHA256_isSome_iff secret label context outLen).mp hs)
    simp [h, hnone]

/-- Precomputed-digest step for RFC 8446 §7.1 / RFC 9846 §7.1 `Derive-Secret` with SHA-256
(`Hash.length = 32`). Whereas the RFC's `Derive-Secret(Secret, Label, Messages)` takes raw
handshake `Messages` and hashes them via `Transcript-Hash(Messages)`, this byte-level helper takes
a caller-supplied precomputed SHA-256 digest `transcriptHash`, checks `transcriptHash.length = 32`,
and passes the supplied bytes directly as the `HkdfLabel` context to `tls13ExpandLabelSHA256`,
returning `none` when `label` is empty or `≥ 250` bytes, or when `transcriptHash.length ≠ 32`. -/
def tls13DeriveSecretSHA256 (secret label transcriptHash : List Byte) : Option (List Byte) :=
  if transcriptHash.length = 32 then
    tls13ExpandLabelSHA256 secret label transcriptHash 32
  else
    none

/-- `tls13DeriveSecretSHA256` succeeds iff `1 ≤ label.length`, `label.length < 250`, and
`transcriptHash.length = 32`. -/
@[simp] theorem tls13DeriveSecretSHA256_isSome_iff (secret label transcriptHash : List Byte) :
    (tls13DeriveSecretSHA256 secret label transcriptHash).isSome ↔
      1 ≤ label.length ∧ label.length < 250 ∧ transcriptHash.length = 32 := by
  by_cases h : transcriptHash.length = 32
  · simp [tls13DeriveSecretSHA256, h, show ValidHKDFExpandLen 32 32 by decide]
  · simp [tls13DeriveSecretSHA256, h]

/-- Any successful output of `tls13DeriveSecretSHA256` has exact length 32 bytes. -/
theorem length_of_tls13DeriveSecretSHA256_eq_some {secret label transcriptHash okm : List Byte}
    (h : tls13DeriveSecretSHA256 secret label transcriptHash = some okm) : okm.length = 32 := by
  simp only [tls13DeriveSecretSHA256] at h
  split at h
  · exact length_of_tls13ExpandLabelSHA256_eq_some h
  · cases h

/-- `tls13DeriveSecretSHA256` returns `some` of length 32 for labels of length `1..249` and exact
32-byte precomputed SHA-256 digests, and `none` otherwise. -/
@[scoped grind =] theorem length_tls13DeriveSecretSHA256
    (secret label transcriptHash : List Byte) :
    (tls13DeriveSecretSHA256 secret label transcriptHash).map List.length =
      if 1 ≤ label.length ∧ label.length < 250 ∧ transcriptHash.length = 32 then some 32
      else none := by
  by_cases h : transcriptHash.length = 32
  · simpa only [tls13DeriveSecretSHA256, h, ↓reduceIte, show ValidHKDFExpandLen 32 32 by decide,
      true_and, and_true, show (32 : ℕ) < 256 by decide] using
      length_tls13ExpandLabelSHA256 secret label transcriptHash 32
  · simp [tls13DeriveSecretSHA256, h]

/-- Exact SHA-256 digest of the empty transcript `H("")`. -/
def sha256EmptyHash : List Byte :=
  SHA2.sha256Bytes []

/-- `sha256EmptyHash` has exact length 32 bytes. -/
@[simp, scoped grind =] theorem length_sha256EmptyHash : sha256EmptyHash.length = 32 :=
  SHA2.length_sha256Bytes []

/-- Byte-level TLS 1.3 PQ/T hybrid SHA-256 key schedule (RFC 8446 §7.1; RFC 9846 §7.1 and
Figure 5; RFC 9954 §3.3; RFC 10024 §4.3) over precomputed transcript digests `thHs` and `thAp`.
Unlike the RFC `Derive-Secret` presentation that hashes raw handshake messages, this schedule takes
caller-supplied precomputed 32-byte digests, checks `thHs.length = 32` and `thAp.length = 32`
together with the RFC 10024 §4.3 component shared-secret lengths (`ssPQ.length = group.pqSsLen`,
`ssTrad.length = group.tradSsLen`), feeds the RFC 10024 §4.3 concatenation
`combineSharedSecret group ssPQ ssTrad` directly into `HKDF-Extract(derivedEarly, combinedSS)`
(RFC 9954 §3.3), and uses the supplied `thHs` and `thAp` bytes as `HkdfLabel` context for
traffic-secret derivation. In a TLS 1.3 handshake, the caller supplies the SHA-256 transcript
digest through `ServerHello` for `thHs` and through server `Finished` for `thAp` (each including
the handshake's negotiated `NamedGroup`), which binds the handshake and application traffic secrets
to the transcript and separates same-length groups on those traffic secrets (whereas the
intermediate extracted secrets carry no transcript context). Empty `psk` defaults to 32 zero bytes
(non-PSK handshake, RFC 8446 §7.1 / RFC 9846 §7.1). -/
def tls13HybridKeyScheduleSHA256 (group : HybridNamedGroup)
    (psk ssPQ ssTrad thHs thAp : List Byte) : Option (TLS13KeySchedule (List Byte)) :=
  if ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
      thHs.length = 32 ∧ thAp.length = 32 then do
    let zero32 := List.replicate 32 0
    let early := hkdfExtractSHA256 zero32 (if psk.isEmpty then zero32 else psk)
    let dEarly ← tls13DeriveSecretSHA256 early (asciiBytes "derived") sha256EmptyHash
    let combined := combineSharedSecret group ssPQ ssTrad
    let hs := hkdfExtractSHA256 dEarly combined
    let cHTS ← tls13DeriveSecretSHA256 hs (asciiBytes "c hs traffic") thHs
    let sHTS ← tls13DeriveSecretSHA256 hs (asciiBytes "s hs traffic") thHs
    let sFK ← tls13ExpandLabelSHA256 sHTS (asciiBytes "finished") [] 32
    let dHS ← tls13DeriveSecretSHA256 hs (asciiBytes "derived") sha256EmptyHash
    let ms := hkdfExtractSHA256 dHS zero32
    let cATS ← tls13DeriveSecretSHA256 ms (asciiBytes "c ap traffic") thAp
    let sATS ← tls13DeriveSecretSHA256 ms (asciiBytes "s ap traffic") thAp
    return ⟨early, dEarly, hs, cHTS, sHTS, sFK, dHS, ms, cATS, sATS⟩
  else
    none

/-- `tls13HybridKeyScheduleSHA256` succeeds iff both component shared secrets match the exact
RFC 10024 §4.3 byte lengths for `group` and both precomputed transcript digests have length `32`. -/
@[simp] theorem tls13HybridKeyScheduleSHA256_isSome_iff (group : HybridNamedGroup)
    (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).isSome ↔
      ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
        thHs.length = 32 ∧ thAp.length = 32 := by
  by_cases h : ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
      thHs.length = 32 ∧ thAp.length = 32
  · simp only [tls13HybridKeyScheduleSHA256, h, and_self, ↓reduceIte, iff_true]
    obtain ⟨_, _, hHs, hAp⟩ := h
    refine Option.isSome_iff_exists.mpr ?_
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
    let early := hkdfExtractSHA256 (List.replicate 32 0)
      (if psk.isEmpty then List.replicate 32 0 else psk)
    have hDer (s : List Byte) :
        ∃ x, tls13DeriveSecretSHA256 s (asciiBytes "derived") sha256EmptyHash = some x :=
      Option.isSome_iff_exists.mp
        ((tls13DeriveSecretSHA256_isSome_iff ..).mpr ⟨by decide, by decide, by simp⟩)
    obtain ⟨dEarly, hdEarly⟩ := hDer early
    let hs := hkdfExtractSHA256 dEarly (combineSharedSecret group ssPQ ssTrad)
    obtain ⟨cHTS, hcHTS⟩ := Option.isSome_iff_exists.mp
      ((tls13DeriveSecretSHA256_isSome_iff hs (asciiBytes "c hs traffic") thHs).mpr
        ⟨by decide, by decide, hHs⟩)
    obtain ⟨sHTS, hsHTS⟩ := Option.isSome_iff_exists.mp
      ((tls13DeriveSecretSHA256_isSome_iff hs (asciiBytes "s hs traffic") thHs).mpr
        ⟨by decide, by decide, hHs⟩)
    obtain ⟨sFK, hsFK⟩ := Option.isSome_iff_exists.mp
      ((tls13ExpandLabelSHA256_isSome_iff sHTS (asciiBytes "finished") [] 32).mpr (by decide))
    obtain ⟨dHS, hdHS⟩ := hDer hs
    let ms := hkdfExtractSHA256 dHS (List.replicate 32 0)
    obtain ⟨cATS, hcATS⟩ := Option.isSome_iff_exists.mp
      ((tls13DeriveSecretSHA256_isSome_iff ms (asciiBytes "c ap traffic") thAp).mpr
        ⟨by decide, by decide, hAp⟩)
    obtain ⟨sATS, hsATS⟩ := Option.isSome_iff_exists.mp
      ((tls13DeriveSecretSHA256_isSome_iff ms (asciiBytes "s ap traffic") thAp).mpr
        ⟨by decide, by decide, hAp⟩)
    exact ⟨_, dEarly, hdEarly, cHTS, hcHTS, sHTS, hsHTS, sFK, hsFK, dHS, hdHS, cATS, hcATS,
      sATS, hsATS, rfl⟩
  · simp [tls13HybridKeyScheduleSHA256, h]

private theorem tls13HybridKeyScheduleSHA256_lengths
    {group : HybridNamedGroup} {psk ssPQ ssTrad thHs thAp : List Byte}
    {ks : TLS13KeySchedule (List Byte)}
    (h : tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp = some ks) :
    ks.handshakeSecret.length = 32 ∧ ks.serverFinishedKey.length = 32 ∧
      ks.clientAppTrafficSecret.length = 32 ∧ ks.serverAppTrafficSecret.length = 32 := by
  simp only [tls13HybridKeyScheduleSHA256] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, sFK, hsFK, _, _, cATS, hcATS, sATS, hsATS, rfl⟩ := h
    exact ⟨length_hkdfExtractSHA256 _ _, length_of_tls13ExpandLabelSHA256_eq_some hsFK,
      length_of_tls13DeriveSecretSHA256_eq_some hcATS,
      length_of_tls13DeriveSecretSHA256_eq_some hsATS⟩
  · cases h

private theorem map_length_tls13HybridKeyScheduleSHA256
    {group : HybridNamedGroup} {psk ssPQ ssTrad thHs thAp : List Byte}
    {proj : TLS13KeySchedule (List Byte) → List Byte}
    (hlen : ∀ ks, tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp = some ks →
      (proj ks).length = 32) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).map
        (fun ks => (proj ks).length) =
      if ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
          thHs.length = 32 ∧ thAp.length = 32 then some 32 else none := by
  cases h : tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp with
  | none =>
    have hnot : ¬ (ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
        thHs.length = 32 ∧ thAp.length = 32) := fun hok => by
      have := (tls13HybridKeyScheduleSHA256_isSome_iff group psk ssPQ ssTrad thHs thAp).mpr hok
      simp [h] at this
    simp [hnot]
  | some ks =>
    have hok : ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
        thHs.length = 32 ∧ thAp.length = 32 :=
      (tls13HybridKeyScheduleSHA256_isSome_iff group psk ssPQ ssTrad thHs thAp).mp (by simp [h])
    simp [hok, hlen ks h]

/-- `handshakeSecret` in `tls13HybridKeyScheduleSHA256` has length 32 bytes whenever both
component shared secrets match `group.pqSsLen` / `group.tradSsLen` and both transcript hashes have
length 32 bytes, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_hybridKeySchedule_handshakeSecret
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).map
        (fun ks => ks.handshakeSecret.length) =
      if ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
          thHs.length = 32 ∧ thAp.length = 32 then some 32 else none :=
  map_length_tls13HybridKeyScheduleSHA256 fun _ h => (tls13HybridKeyScheduleSHA256_lengths h).1

/-- `serverFinishedKey` in `tls13HybridKeyScheduleSHA256` has length 32 bytes whenever both
component shared secrets match `group.pqSsLen` / `group.tradSsLen` and both transcript hashes have
length 32 bytes, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_hybridKeySchedule_serverFinishedKey
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).map
        (fun ks => ks.serverFinishedKey.length) =
      if ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
          thHs.length = 32 ∧ thAp.length = 32 then some 32 else none :=
  map_length_tls13HybridKeyScheduleSHA256 fun _ h => (tls13HybridKeyScheduleSHA256_lengths h).2.1

/-- `clientAppTrafficSecret` in `tls13HybridKeyScheduleSHA256` has length 32 bytes whenever both
component shared secrets match `group.pqSsLen` / `group.tradSsLen` and both transcript hashes have
length 32 bytes, and `none` otherwise. -/
@[scoped grind =] theorem length_hybridKeySchedule_clientAppTrafficSecret
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).map
        (fun ks => ks.clientAppTrafficSecret.length) =
      if ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
          thHs.length = 32 ∧ thAp.length = 32 then some 32 else none :=
  map_length_tls13HybridKeyScheduleSHA256 fun _ h => (tls13HybridKeyScheduleSHA256_lengths h).2.2.1

/-- `serverAppTrafficSecret` in `tls13HybridKeyScheduleSHA256` has length 32 bytes whenever both
component shared secrets match `group.pqSsLen` / `group.tradSsLen` and both transcript hashes have
length 32 bytes, and `none` otherwise. -/
@[scoped grind =] theorem length_hybridKeySchedule_serverAppTrafficSecret
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).map
        (fun ks => ks.serverAppTrafficSecret.length) =
      if ssPQ.length = group.pqSsLen ∧ ssTrad.length = group.tradSsLen ∧
          thHs.length = 32 ∧ thAp.length = 32 then some 32 else none :=
  map_length_tls13HybridKeyScheduleSHA256 fun _ h =>
    (tls13HybridKeyScheduleSHA256_lengths h).2.2.2

private example (g : HybridNamedGroup) (k s l c psk ssPQ ssTrad thHs thAp : List Byte)
    (hk₁ : 1 ≤ k.length) (hk₂ : k.length < 256 ^ 2)
    (hl₁ : 1 ≤ l.length) (hl₂ : l.length < 250) (hc : c.length = 32)
    (hpq : ssPQ.length = g.pqSsLen) (htrad : ssTrad.length = g.tradSsLen)
    (hHs : thHs.length = 32) (hAp : thAp.length = 32) :
    (encodeKeyShareEntry g k).isSome ∧
    (tls13DeriveSecretSHA256 s l c).map List.length = some 32 ∧
    (tls13HybridKeyScheduleSHA256 g psk ssPQ ssTrad thHs thAp).map
        (fun ks => ks.handshakeSecret.length) = some 32 ∧
    (tls13HybridKeyScheduleSHA256 g psk ssPQ ssTrad thHs thAp).map
        (fun ks => ks.serverAppTrafficSecret.length) = some 32 := by
  grind

/-! ### 4. CertificateVerify Role Separation and Custom Identity-Bound Context Encodings -/

/-- Endpoint role in a TLS 1.3 handshake (`client` or `server`). -/
inductive EndpointRole where
  /-- Initiator / client role. -/
  | client
  /-- Responder / server role. -/
  | server
  deriving DecidableEq, Repr

instance : FinEnum EndpointRole :=
  FinEnum.ofList [.client, .server] (by rintro (_ | _) <;> decide)

namespace EndpointRole

/-- Library-defined 1-byte tag for each endpoint role (`0x01` client, `0x02` server; custom
encoding used by `encodeRoleBoundContext`, not an RFC wire enum). -/
def toByte : EndpointRole → Byte
  | .client => 0x01
  | .server => 0x02

/-- `EndpointRole.toByte` is injective. -/
theorem toByte_injective : Function.Injective toByte := by
  rintro (_ | _) (_ | _) h <;> first | rfl | cases h

/-- Flip client and server roles. -/
def flip : EndpointRole → EndpointRole
  | .client => .server
  | .server => .client

/-- Flipping a role always yields a distinct role. -/
@[simp] theorem flip_ne_self (r : EndpointRole) : r.flip ≠ r := by
  cases r <;> decide

/-- Flipping twice is the identity. -/
@[simp, scoped grind =] theorem flip_flip (r : EndpointRole) : r.flip.flip = r := by
  cases r <;> rfl

end EndpointRole

/-- Exact RFC 8446 §4.4.3 / RFC 9846 §4.5.2 `CertificateVerify` context string for `role`. -/
def certVerifyContextBytes : EndpointRole → List Byte
  | .client => asciiBytes "TLS 1.3, client CertificateVerify"
  | .server => asciiBytes "TLS 1.3, server CertificateVerify"

/-- Exact RFC 8446 §4.4.3 / RFC 9846 §4.5.2 `CertificateVerify` signing input: 64 spaces (`0x20`),
role-specific context string, `0x00` separator byte, and `transcriptHash`. -/
def roleCertVerifyInput (role : EndpointRole) (transcriptHash : List Byte) : List Byte :=
  List.replicate 64 (0x20 : Byte) ++ certVerifyContextBytes role ++ [0x00] ++ transcriptHash

/-- On `.server`, `roleCertVerifyInput` agrees definitionally with `TLS13Core.certVerifyInput`. -/
@[simp, scoped grind =] theorem roleCertVerifyInput_server (transcriptHash : List Byte) :
    roleCertVerifyInput .server transcriptHash = certVerifyInput transcriptHash := rfl

/-- `roleCertVerifyInput` is jointly injective in `(role, transcriptHash)`: client and server
`CertificateVerify` inputs never collide even on identical transcript hashes. -/
theorem roleCertVerifyInput_injective :
    Function.Injective (fun p : EndpointRole × List Byte => roleCertVerifyInput p.1 p.2) := by
  rintro ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ heq
  simp only [roleCertVerifyInput, List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  cases r₁ <;> cases r₂ <;> simp_all [certVerifyContextBytes, asciiBytes]

/-- Library-defined custom role- and peer-identity-bound handshake context inspired by the Selfie
reflection discussion in RFC 9846 (`tls13bis`, Appendix F.8) and RFC 9257 / RFC 9258 (not an RFC
wire format: RFC 9846 Appendix F.8 is security-considerations prose pointing to RFC 9257, and
RFC 9258 §5.1 diversifies external PSKs at import time via `ImportedIdentity`). Binds ordered
`(clientId, serverId)`, active `role`, negotiated `group`, and `transcript` bytes. -/
structure RoleBoundContext where
  /-- Authenticated or expected client endpoint identity bytes. -/
  clientId : List Byte
  /-- Authenticated or expected server endpoint identity bytes. -/
  serverId : List Byte
  /-- Role of the party authenticating or deriving keys under this context. -/
  role : EndpointRole
  /-- Negotiated PQ/T hybrid named group. -/
  group : HybridNamedGroup
  /-- Handshake transcript payload bytes (raw framed messages or a transcript digest). -/
  transcript : List Byte
  deriving DecidableEq, Repr

/-- Library-defined custom prefix-free encoding of `RoleBoundContext` (not an RFC wire format):
`i2osp 2 |clientId| ‖ clientId ‖ i2osp 2 |serverId| ‖ serverId ‖ [role.toByte] ‖`
`group.codepointBytes ‖ i2osp 2 |transcript| ‖ transcript`. -/
def encodeRoleBoundContext (ctx : RoleBoundContext) : Option (List Byte) :=
  (i2osp 2 ctx.clientId.length).bind fun cLen =>
    (i2osp 2 ctx.serverId.length).bind fun sLen =>
      (i2osp 2 ctx.transcript.length).map fun tLen =>
        cLen ++ ctx.clientId ++ sLen ++ ctx.serverId ++
          (ctx.role.toByte :: (ctx.group.codepointBytes ++ tLen ++ ctx.transcript))

/-- `encodeRoleBoundContext` succeeds iff `clientId`, `serverId`, and `transcript` each fit in
16-bit lengths (`< 65536`). -/
@[simp, scoped grind =] theorem encodeRoleBoundContext_isSome_iff (ctx : RoleBoundContext) :
    (encodeRoleBoundContext ctx).isSome ↔
      ctx.clientId.length < 256 ^ 2 ∧ ctx.serverId.length < 256 ^ 2 ∧
        ctx.transcript.length < 256 ^ 2 := by
  unfold encodeRoleBoundContext
  rw [isSome_bind_eq _ _ _ fun _ => isSome_bind_eq _ _ _ fun _ => Option.isSome_map]
  simp

/-- Prefix-free injectivity of `encodeRoleBoundContext`. -/
theorem encodeRoleBoundContext_append_inj {ctx₁ ctx₂ : RoleBoundContext} {f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : encodeRoleBoundContext ctx₁ = some f₁) (h₂ : encodeRoleBoundContext ctx₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : ctx₁ = ctx₂ ∧ r₁ = r₂ := by
  simp only [encodeRoleBoundContext, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨c₁, hc₁, s₁, hs₁, t₁, ht₁, rfl⟩ := h₁
  obtain ⟨c₂, hc₂, s₂, hs₂, t₂, ht₂, rfl⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hcid, hrest⟩ := i2osp_lenPrefix_append_inj hc₁ hc₂ heq
  obtain ⟨hsid, hrest⟩ := i2osp_lenPrefix_append_inj hs₁ hs₂ hrest
  simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hrest
  obtain ⟨hroleB, hrest⟩ := hrest
  obtain ⟨hcp, hrest⟩ := List.append_inj hrest (by simp)
  obtain ⟨hth, hr⟩ := i2osp_lenPrefix_append_inj ht₁ ht₂ hrest
  cases ctx₁
  cases ctx₂
  simp only [RoleBoundContext.mk.injEq]
  exact ⟨⟨hcid, hsid, EndpointRole.toByte_injective hroleB,
    HybridNamedGroup.codepointBytes_injective hcp, hth⟩, hr⟩

/-- `encodeRoleBoundContext` is injective on all valid contexts. -/
theorem encodeRoleBoundContext_injective {ctx₁ ctx₂ : RoleBoundContext} {bs : List Byte}
    (h₁ : encodeRoleBoundContext ctx₁ = some bs) (h₂ : encodeRoleBoundContext ctx₂ = some bs) :
    ctx₁ = ctx₂ :=
  (encodeRoleBoundContext_append_inj (r₁ := []) (r₂ := []) h₁ h₂ (by simp)).1

/-- Flipping the endpoint role strictly separates encoded `RoleBoundContext`s. -/
theorem encodeRoleBoundContext_ne_swap_roles {ctx : RoleBoundContext} {bs₁ bs₂ : List Byte}
    (h₁ : encodeRoleBoundContext ctx = some bs₁)
    (h₂ : encodeRoleBoundContext { ctx with role := ctx.role.flip } = some bs₂) :
    bs₁ ≠ bs₂ := fun heq =>
  EndpointRole.flip_ne_self ctx.role
    (congrArg RoleBoundContext.role (encodeRoleBoundContext_injective h₁ (heq ▸ h₂))).symm

/-- Swapping distinct `(clientId, serverId)` strictly separates encoded `RoleBoundContext`s even
under identical role, group, and transcript payload. -/
theorem encodeRoleBoundContext_ne_swap_ids {ctx : RoleBoundContext} {bs₁ bs₂ : List Byte}
    (hne : ctx.clientId ≠ ctx.serverId)
    (h₁ : encodeRoleBoundContext ctx = some bs₁)
    (h₂ : encodeRoleBoundContext
      { ctx with clientId := ctx.serverId, serverId := ctx.clientId } = some bs₂) :
    bs₁ ≠ bs₂ := fun heq =>
  hne (congrArg RoleBoundContext.clientId (encodeRoleBoundContext_injective h₁ (heq ▸ h₂)))

/-- Library-defined custom directional external-PSK context encoding inspired by RFC 9257 / RFC 9258
and RFC 9846 Appendix F.8 (not the RFC 9258 §5.1 `ImportedIdentity` wire format, which binds
non-empty `external_identity<1..2^16-1>`, `context<0..2^16-1>`, `target_protocol`, and `target_kdf`
at PSK import time). Prefixes `"tls13-ext-psk"` before 2-byte length-prefixed
`(clientId, serverId, externalIdentity)` (permitting empty inputs). -/
def encodeExternalPskContext (clientId serverId externalIdentity : List Byte) :
    Option (List Byte) :=
  (i2osp 2 clientId.length).bind fun cLen =>
    (i2osp 2 serverId.length).bind fun sLen =>
      (i2osp 2 externalIdentity.length).map fun eLen =>
        asciiBytes "tls13-ext-psk" ++ cLen ++ clientId ++ sLen ++ serverId ++
          eLen ++ externalIdentity

/-- `encodeExternalPskContext` is injective in `(clientId, serverId, externalIdentity)`. -/
theorem encodeExternalPskContext_injective {c₁ s₁ e₁ c₂ s₂ e₂ bs : List Byte}
    (h₁ : encodeExternalPskContext c₁ s₁ e₁ = some bs)
    (h₂ : encodeExternalPskContext c₂ s₂ e₂ = some bs) :
    c₁ = c₂ ∧ s₁ = s₂ ∧ e₁ = e₂ := by
  simp only [encodeExternalPskContext, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨cl₁, hcl₁, sl₁, hsl₁, el₁, hel₁, rfl⟩ := h₁
  obtain ⟨cl₂, hcl₂, sl₂, hsl₂, el₂, hel₂, hcat⟩ := h₂
  simp only [List.append_assoc] at hcat
  obtain ⟨hc, hrest⟩ := i2osp_lenPrefix_append_inj hcl₁ hcl₂ (List.append_cancel_left hcat.symm)
  obtain ⟨hs, hrest⟩ := i2osp_lenPrefix_append_inj hsl₁ hsl₂ hrest
  exact ⟨hc, hs, (i2osp_append_inj hel₁ hel₂ hrest).2⟩

/-- Reversing client and server identities in `encodeExternalPskContext` always produces a distinct
imported-PSK context whenever `clientId ≠ serverId` (blocking symmetric PSK reflection). -/
theorem encodeExternalPskContext_ne_swap {c s ext bs₁ bs₂ : List Byte} (hne : c ≠ s)
    (h₁ : encodeExternalPskContext c s ext = some bs₁)
    (h₂ : encodeExternalPskContext s c ext = some bs₂) : bs₁ ≠ bs₂ := fun heq =>
  hne (encodeExternalPskContext_injective h₁ (heq ▸ h₂)).1

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
