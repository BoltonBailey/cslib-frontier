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
# TLS 1.3 PQ/T Hybrid Key Exchange (RFC 9954 / RFC 10024) and RFC 9846 Context Specification

Canonical byte-level specification for Post-Quantum / Traditional (PQ/T) hybrid key exchange in
TLS 1.3 (RFC 9954 hybrid framework, locator not verified; RFC 10024 `ecdhe-mlkem` hybrid groups,
locator not verified) together with RFC 9846 (`tls13bis`, Appendix F.8, locator not verified) role
and peer-identity transcript/PSK context framing:

* **Hybrid named groups (`HybridNamedGroup`)**: `X25519MLKEM768` (`0x11EC`, PQ-first),
  `SecP256r1MLKEM768` (`0x11EB`, traditional-first), and `SecP384r1MLKEM1024` (`0x11ED`,
  traditional-first), with exact component byte lengths, 2-byte big-endian `codepointBytes`,
  client/server `key_exchange` concatenation/parsing (`encodeClientKeyShare`,
  `decodeClientKeyShare`, `encodeServerKeyShare`, `decodeServerKeyShare`), `KeyShareEntry` wire
  framing (`encodeKeyShareEntry`), and bare shared-secret concatenation (`combineSharedSecret`).
* **TLS 1.3 `HkdfLabel` and SHA-256 hybrid key schedule (`encodeHkdfLabel`,
  `tls13ExpandLabelSHA256`, `tls13DeriveSecretSHA256`, `tls13HybridKeyScheduleSHA256`)**: feeds
  `combineSharedSecret group ssPQ ssTrad` directly into `Cslib.Crypto.HKDF.hkdfExtractSHA256` with
  no intermediate pre-hash combiner, returning `Cslib.Crypto.Protocols.Handshake.TLS13KeySchedule`.
* **RFC 9846 role and identity separation (`EndpointRole`, `roleCertVerifyInput`,
  `RoleBoundContext`, `encodeRoleBoundContext`, `encodeExternalPskContext`)**: unifies client and
  server `CertificateVerify` signing inputs (agreeing on `.server` with `TLS13Core.certVerifyInput`)
  and defines prefix-free identity/role-bound transcript and external-PSK context encodings proved
  injective and resistant to role/identity reflection.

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
  RFC 9846 / RFC 9954 SHA-256 hybrid key schedule.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.EndpointRole`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.roleCertVerifyInput`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.RoleBoundContext`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeRoleBoundContext`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeExternalPskContext`: RFC 9846 role and
  identity binding encodings.

## Main results

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridNamedGroup.codepoint_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.decodeClientKeyShare_encodeClientKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.decodeServerKeyShare_encodeServerKeyShare`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.combineSharedSecret_injective`,
  `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.encodeKeyShareEntry_append_inj`: exact wire
  round-trips, prefix-free injectivity, and secret-concatenation injectivity.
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
* Background standards (primary-source section locators not verified in this file):
  E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, RFC 8446 (2018) and
  RFC 9846 (`tls13bis`, Appendix F.8); D. Stebila, S. Fluhrer, S. Gueron, *Hybrid key exchange in
  TLS 1.3*, RFC 9954 (`draft-ietf-tls-hybrid-design`); D. Kwiatkowski, P. Kampanakis, B. Westerbaan,
  D. Stebila, *Post-Quantum Traditional (PQ/T) Hybrid Key Agreement Mechanisms for TLS 1.3*,
  RFC 10024 (`draft-ietf-tls-ecdhe-mlkem`); R. Housley, J. Hoyland, M. Sethi, C. A. Wood,
  *Guidance for External Pre-Shared Key (PSK) Usage in TLS*, RFC 9257, and *Importing External
  Pre-Shared Keys (PSKs) for TLS 1.3*, RFC 9258.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.HKDF Cslib.Crypto.Protocols.Handshake

/-! ### 1. RFC 10024 PQ/T Hybrid Named Groups -/

/-- Standard PQ/T hybrid `NamedGroup` instantiations for TLS 1.3 (RFC 10024 `ecdhe-mlkem`,
locator not verified). -/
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

/-- Two-byte TLS `NamedGroup` IANA codepoint (`uint16`, RFC 10024). -/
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

/-- Byte length of the post-quantum shared secret (`32` bytes for all ML-KEM parameter sets). -/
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

/-- Byte length of the traditional ECDHE shared secret (`32` for X25519 / P-256, `48` for P-384). -/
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
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Distinct hybrid groups have distinct 2-byte wire codepoints. -/
theorem codepointBytes_injective : Function.Injective codepointBytes := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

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

/-- Serialize a hybrid `ClientHello` key share in the exact RFC 10024 concatenation order for `g`:
`pqPK ‖ tradShare` when `g.pqFirst = true` (`X25519MLKEM768`), and `tradShare ‖ pqPK` otherwise. -/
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

/-- Serialize a hybrid `ServerHello` key share in the exact RFC 10024 concatenation order for `g`:
`pqCT ‖ tradShare` when `g.pqFirst = true` (`X25519MLKEM768`), and `tradShare ‖ pqCT` otherwise. -/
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

/-- RFC 9954 / RFC 10024 bare hybrid shared-secret concatenation fed directly into `HKDF-Extract`:
`ssPQ ‖ ssTrad` when `g.pqFirst = true` (`X25519MLKEM768`), and `ssTrad ‖ ssPQ` otherwise
(`SecP256r1MLKEM768`, `SecP384r1MLKEM1024`). -/
def combineSharedSecret (g : HybridNamedGroup) (ssPQ ssTrad : List Byte) : List Byte :=
  if g.pqFirst then ssPQ ++ ssTrad else ssTrad ++ ssPQ

/-- Encoded byte length of `encodeClientKeyShare`. -/
@[simp, scoped grind =] theorem length_encodeClientKeyShare (g : HybridNamedGroup)
    (ks : HybridClientKeyShare) :
    (encodeClientKeyShare g ks).length = ks.pqPK.length + ks.tradShare.length := by
  unfold encodeClientKeyShare
  cases g.pqFirst <;> simp [Nat.add_comm]

/-- Encoded byte length of `encodeServerKeyShare`. -/
@[simp, scoped grind =] theorem length_encodeServerKeyShare (g : HybridNamedGroup)
    (ks : HybridServerKeyShare) :
    (encodeServerKeyShare g ks).length = ks.pqCT.length + ks.tradShare.length := by
  unfold encodeServerKeyShare
  cases g.pqFirst <;> simp [Nat.add_comm]

/-- Encoded byte length of `combineSharedSecret`. -/
@[simp, scoped grind =] theorem length_combineSharedSecret (g : HybridNamedGroup)
    (ssPQ ssTrad : List Byte) :
    (combineSharedSecret g ssPQ ssTrad).length = ssPQ.length + ssTrad.length := by
  unfold combineSharedSecret
  cases g.pqFirst <;> simp [Nat.add_comm]

/-- Exact round-trip decoding of any valid `HybridClientKeyShare`. -/
@[simp, scoped grind =] theorem decodeClientKeyShare_encodeClientKeyShare {g : HybridNamedGroup}
    {ks : HybridClientKeyShare} (h : ks.Valid g) :
    decodeClientKeyShare g (encodeClientKeyShare g ks) = some ks := by
  cases ks with
  | mk pq trad =>
    unfold decodeClientKeyShare encodeClientKeyShare
    cases hpf : g.pqFirst <;>
      simp [HybridNamedGroup.clientShareLen, h.pqPK_length, h.tradShare_length, Nat.add_comm]

/-- Exact round-trip decoding of any valid `HybridServerKeyShare`. -/
@[simp, scoped grind =] theorem decodeServerKeyShare_encodeServerKeyShare {g : HybridNamedGroup}
    {ks : HybridServerKeyShare} (h : ks.Valid g) :
    decodeServerKeyShare g (encodeServerKeyShare g ks) = some ks := by
  cases ks with
  | mk pq trad =>
    unfold decodeServerKeyShare encodeServerKeyShare
    cases hpf : g.pqFirst <;>
      simp [HybridNamedGroup.serverShareLen, h.pqCT_length, h.tradShare_length, Nat.add_comm]

/-- Injectivity of `combineSharedSecret` on inputs with matching component lengths. -/
theorem combineSharedSecret_injective {g : HybridNamedGroup}
    {pq₁ trad₁ pq₂ trad₂ : List Byte}
    (hpq : pq₁.length = pq₂.length) (htrad : trad₁.length = trad₂.length)
    (heq : combineSharedSecret g pq₁ trad₁ = combineSharedSecret g pq₂ trad₂) :
    pq₁ = pq₂ ∧ trad₁ = trad₂ := by
  unfold combineSharedSecret at heq
  cases hpf : g.pqFirst
  · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at heq
    obtain ⟨ht, hp⟩ := List.append_inj heq htrad
    exact ⟨hp, ht⟩
  · simp only [hpf, ↓reduceIte] at heq
    exact List.append_inj heq hpq

/-- RFC 8446 §4.2.8 `KeyShareEntry` wire framing: `NamedGroup (2B) ‖ uint16 length (2B) ‖ share`,
returning `none` when `65536 ≤ keyExchange.length`. -/
def encodeKeyShareEntry (g : HybridNamedGroup) (keyExchange : List Byte) : Option (List Byte) :=
  (i2osp 2 keyExchange.length).map fun lenBytes => g.codepointBytes ++ lenBytes ++ keyExchange

/-- Prefix-free injectivity of `encodeKeyShareEntry`: matching prefixes recover group, payload, and
trailing suffix. -/
theorem encodeKeyShareEntry_append_inj {g₁ g₂ : HybridNamedGroup}
    {k₁ k₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : encodeKeyShareEntry g₁ k₁ = some f₁) (h₂ : encodeKeyShareEntry g₂ k₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : g₁ = g₂ ∧ k₁ = k₂ ∧ r₁ = r₂ := by
  obtain ⟨len₁, hlen₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨len₂, hlen₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  simp only [List.append_assoc] at heq
  have hcpLen : g₁.codepointBytes.length = g₂.codepointBytes.length := by simp
  obtain ⟨hcp, hrest⟩ := List.append_inj heq hcpLen
  have hg : g₁ = g₂ := HybridNamedGroup.codepointBytes_injective hcp
  obtain ⟨hkLen, htail⟩ := i2osp_append_inj hlen₁ hlen₂ hrest
  obtain ⟨hk, hr⟩ := List.append_inj htail hkLen
  exact ⟨hg, hk, hr⟩

/-! ### 3. RFC 8446 / RFC 9846 `HkdfLabel` and SHA-256 Hybrid Key Schedule -/

/-- Exact 6-byte TLS 1.3 `HkdfLabel` prefix `"tls13 "`. -/
def tls13LabelPrefix : List Byte :=
  asciiBytes "tls13 "

/-- `tls13LabelPrefix` has exact length `6`. -/
@[simp, scoped grind =] theorem length_tls13LabelPrefix : tls13LabelPrefix.length = 6 := rfl

/-- Exact RFC 8446 §7.1 / RFC 9846 `HkdfLabel` wire encoding:
`uint16 length ‖ uint8 (6 + |label|) ‖ "tls13 " ‖ label ‖ uint8 |context| ‖ context`.
Returns `none` if `length ≥ 256 ^ 2`, `6 + label.length ≥ 256`, or `context.length ≥ 256`. -/
def encodeHkdfLabel (outLen : ℕ) (label context : List Byte) : Option (List Byte) :=
  let fullLabel := tls13LabelPrefix ++ label
  (i2osp 2 outLen).bind fun lenB =>
    (i2osp 1 fullLabel.length).bind fun lblLenB =>
      (i2osp 1 context.length).map fun ctxLenB =>
        lenB ++ lblLenB ++ fullLabel ++ ctxLenB ++ context

/-- `encodeHkdfLabel` succeeds iff `outLen < 65536`, `label.length < 250`, and
`context.length < 256`. -/
@[simp, scoped grind =] theorem encodeHkdfLabel_isSome_iff
    (outLen : ℕ) (label context : List Byte) :
    (encodeHkdfLabel outLen label context).isSome ↔
      outLen < 256 ^ 2 ∧ label.length < 250 ∧ context.length < 256 := by
  unfold encodeHkdfLabel
  simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, lenB, hlenB, lblB, hlblB, ctxB, hctxB, _⟩
    have h1 := i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨lenB, hlenB⟩)
    have h2 := i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨lblB, hlblB⟩)
    have h3 := i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨ctxB, hctxB⟩)
    simp only [List.length_append, length_tls13LabelPrefix, pow_one] at h2 h3
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨lenB, hlenB⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr h1)
    have h2' : (tls13LabelPrefix ++ label).length < 256 ^ 1 := by simp; omega
    obtain ⟨lblB, hlblB⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr h2')
    have h3' : context.length < 256 ^ 1 := by simpa using h3
    obtain ⟨ctxB, hctxB⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr h3')
    exact ⟨_, lenB, hlenB, lblB, hlblB, ctxB, hctxB, rfl⟩

/-- Prefix-free injectivity of `encodeHkdfLabel`: matching prefixes uniquely determine output
length, label, context, and remaining suffix. -/
theorem encodeHkdfLabel_append_inj {n₁ n₂ : ℕ} {l₁ l₂ c₁ c₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : encodeHkdfLabel n₁ l₁ c₁ = some f₁) (h₂ : encodeHkdfLabel n₂ l₂ c₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : n₁ = n₂ ∧ l₁ = l₂ ∧ c₁ = c₂ ∧ r₁ = r₂ := by
  unfold encodeHkdfLabel at h₁ h₂
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨len₁, hlen₁, lbl₁, hlbl₁, ctx₁, hctx₁, rfl⟩ := h₁
  obtain ⟨len₂, hlen₂, lbl₂, hlbl₂, ctx₂, hctx₂, rfl⟩ := h₂
  simp only [List.append_assoc] at heq
  have hlenEq : len₁.length = len₂.length := by rw [i2osp_length hlen₁, i2osp_length hlen₂]
  obtain ⟨hln, hrest₁⟩ := List.append_inj heq hlenEq
  have hn : n₁ = n₂ := i2osp_injective hlen₁ (hln ▸ hlen₂)
  obtain ⟨hlblLen, hrest₂⟩ := i2osp_append_inj hlbl₁ hlbl₂ hrest₁
  simp only [List.length_append, length_tls13LabelPrefix] at hlblLen
  have hflEq : (tls13LabelPrefix ++ l₁).length = (tls13LabelPrefix ++ l₂).length := by
    simp [hlblLen]
  rw [← List.append_assoc tls13LabelPrefix l₁, ← List.append_assoc tls13LabelPrefix l₂] at hrest₂
  obtain ⟨hfl, hrest₃⟩ := List.append_inj hrest₂ hflEq
  have hl : l₁ = l₂ := List.append_cancel_left hfl
  obtain ⟨hctxLen, hrest₄⟩ := i2osp_append_inj hctx₁ hctx₂ hrest₃
  obtain ⟨hc, hr⟩ := List.append_inj hrest₄ hctxLen
  exact ⟨hn, hl, hc, hr⟩

/-- `encodeHkdfLabel` is injective on all valid `(outLen, label, context)` triples. -/
theorem encodeHkdfLabel_injective {n₁ n₂ : ℕ} {l₁ l₂ c₁ c₂ bs : List Byte}
    (h₁ : encodeHkdfLabel n₁ l₁ c₁ = some bs) (h₂ : encodeHkdfLabel n₂ l₂ c₂ = some bs) :
    n₁ = n₂ ∧ l₁ = l₂ ∧ c₁ = c₂ := by
  obtain ⟨hn, hl, hc, _⟩ := encodeHkdfLabel_append_inj (r₁ := []) (r₂ := []) h₁ h₂ (by simp)
  exact ⟨hn, hl, hc⟩

/-- RFC 8446 §7.1 `HKDF-Expand-Label` instantiated with `HKDF-SHA256`, returning `[]` only when
`encodeHkdfLabel` rejects out-of-range lengths. -/
def tls13ExpandLabelSHA256 (secret label context : List Byte) (outLen : ℕ) : List Byte :=
  match encodeHkdfLabel outLen label context with
  | some info => hkdfExpandSHA256 secret info outLen
  | none => []

/-- Length of `tls13ExpandLabelSHA256` on valid `HkdfLabel` bounds. -/
@[scoped grind =] theorem length_tls13ExpandLabelSHA256 (secret label context : List Byte)
    (outLen : ℕ) (h1 : outLen < 256 ^ 2) (h2 : label.length < 250) (h3 : context.length < 256) :
    (tls13ExpandLabelSHA256 secret label context outLen).length = outLen := by
  obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp
    ((encodeHkdfLabel_isSome_iff outLen label context).mpr ⟨h1, h2, h3⟩)
  simp only [tls13ExpandLabelSHA256, hinfo, length_hkdfExpandSHA256]

/-- RFC 8446 §7.1 `Derive-Secret(Secret, Label, TranscriptHash)` for SHA-256 (`HashLen = 32`). -/
def tls13DeriveSecretSHA256 (secret label transcriptHash : List Byte) : List Byte :=
  tls13ExpandLabelSHA256 secret label transcriptHash 32

/-- `tls13DeriveSecretSHA256` always returns 32 bytes for labels `< 250` bytes and digests `< 256`
bytes. -/
@[scoped grind =] theorem length_tls13DeriveSecretSHA256 (secret label transcriptHash : List Byte)
    (hl : label.length < 250) (ht : transcriptHash.length < 256) :
    (tls13DeriveSecretSHA256 secret label transcriptHash).length = 32 :=
  length_tls13ExpandLabelSHA256 secret label transcriptHash 32 (by decide) hl ht

/-- Exact SHA-256 digest of the empty transcript `H("")`. -/
def sha256EmptyHash : List Byte :=
  SHA2.sha256Bytes []

/-- `sha256EmptyHash` has exact length 32 bytes. -/
@[simp, scoped grind =] theorem length_sha256EmptyHash : sha256EmptyHash.length = 32 :=
  SHA2.length_sha256Bytes []

/-- Canonical RFC 9954 / RFC 10024 / RFC 9846 TLS 1.3 PQ/T hybrid SHA-256 key schedule.
Feeds the bare concatenation `combineSharedSecret group ssPQ ssTrad` directly into
`HKDF-Extract(derivedEarly, combinedSS)` and derives all 10 stage secrets of `TLS13KeySchedule`.
Empty `psk` defaults to 32 zero bytes (non-PSK handshake). -/
def tls13HybridKeyScheduleSHA256 (group : HybridNamedGroup)
    (psk ssPQ ssTrad thHs thAp : List Byte) : TLS13KeySchedule (List Byte) :=
  let zero32 := List.replicate 32 0
  let early := hkdfExtractSHA256 zero32 (if psk.isEmpty then zero32 else psk)
  let dEarly := tls13DeriveSecretSHA256 early (asciiBytes "derived") sha256EmptyHash
  let combined := combineSharedSecret group ssPQ ssTrad
  let hs := hkdfExtractSHA256 dEarly combined
  let cHTS := tls13DeriveSecretSHA256 hs (asciiBytes "c hs traffic") thHs
  let sHTS := tls13DeriveSecretSHA256 hs (asciiBytes "s hs traffic") thHs
  let sFK := tls13ExpandLabelSHA256 sHTS (asciiBytes "finished") [] 32
  let dHS := tls13DeriveSecretSHA256 hs (asciiBytes "derived") sha256EmptyHash
  let ms := hkdfExtractSHA256 dHS zero32
  let cATS := tls13DeriveSecretSHA256 ms (asciiBytes "c ap traffic") thAp
  let sATS := tls13DeriveSecretSHA256 ms (asciiBytes "s ap traffic") thAp
  ⟨early, dEarly, hs, cHTS, sHTS, sFK, dHS, ms, cATS, sATS⟩

/-- `handshakeSecret` in `tls13HybridKeyScheduleSHA256` always has length 32 bytes. -/
@[simp, scoped grind =] theorem length_hybridKeySchedule_handshakeSecret
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).handshakeSecret.length = 32 :=
  length_hkdfExtractSHA256 _ _

/-- `serverFinishedKey` in `tls13HybridKeyScheduleSHA256` always has length 32 bytes. -/
@[simp, scoped grind =] theorem length_hybridKeySchedule_serverFinishedKey
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).serverFinishedKey.length =
      32 := by
  dsimp only [tls13HybridKeyScheduleSHA256]
  exact length_tls13ExpandLabelSHA256 _ (asciiBytes "finished") [] 32
    (by decide) (by decide) (by decide)

/-- `clientAppTrafficSecret` in `tls13HybridKeyScheduleSHA256` has length 32 bytes whenever
`thAp.length < 256`. -/
@[scoped grind =] theorem length_hybridKeySchedule_clientAppTrafficSecret
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) (h : thAp.length < 256) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).clientAppTrafficSecret.length =
      32 :=
  length_tls13DeriveSecretSHA256 _ _ _ (by decide) h

/-- `serverAppTrafficSecret` in `tls13HybridKeyScheduleSHA256` has length 32 bytes whenever
`thAp.length < 256`. -/
@[scoped grind =] theorem length_hybridKeySchedule_serverAppTrafficSecret
    (group : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte) (h : thAp.length < 256) :
    (tls13HybridKeyScheduleSHA256 group psk ssPQ ssTrad thHs thAp).serverAppTrafficSecret.length =
      32 :=
  length_tls13DeriveSecretSHA256 _ _ _ (by decide) h

/-! ### 4. RFC 9846 (`tls13bis`) Role and Identity-Bound Contexts -/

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

/-- Distinct 1-byte wire tag for each endpoint role (`0x01` client, `0x02` server). -/
def toByte : EndpointRole → Byte
  | .client => 0x01
  | .server => 0x02

/-- `EndpointRole.toByte` is injective. -/
theorem toByte_injective : Function.Injective toByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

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

/-- Exact RFC 8446 / RFC 9846 §4.4.3 `CertificateVerify` context string for `role`. -/
def certVerifyContextBytes : EndpointRole → List Byte
  | .client => asciiBytes "TLS 1.3, client CertificateVerify"
  | .server => asciiBytes "TLS 1.3, server CertificateVerify"

/-- Exact RFC 8446 / RFC 9846 §4.4.3 `CertificateVerify` signing input: 64 spaces (`0x20`),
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
  unfold roleCertVerifyInput at heq
  simp only [List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  cases r₁ <;> cases r₂
  · simp only [Prod.mk.injEq, true_and]
    exact List.append_cancel_left (List.append_cancel_left htail)
  · exfalso
    have hdrop := congrArg (List.drop 9) htail
    simp [certVerifyContextBytes, asciiBytes] at hdrop
  · exfalso
    have hdrop := congrArg (List.drop 9) htail
    simp [certVerifyContextBytes, asciiBytes] at hdrop
  · simp only [Prod.mk.injEq, true_and]
    exact List.append_cancel_left (List.append_cancel_left htail)

/-- RFC 9846 (`tls13bis`) / RFC 9257 / RFC 9258 role- and peer-identity-bound handshake context
binding ordered `(clientId, serverId)`, active `role`, negotiated `group`, and `transcriptHash`. -/
structure RoleBoundContext where
  /-- Authenticated or expected client endpoint identity bytes. -/
  clientId : List Byte
  /-- Authenticated or expected server endpoint identity bytes. -/
  serverId : List Byte
  /-- Role of the party authenticating or deriving keys under this context. -/
  role : EndpointRole
  /-- Negotiated PQ/T hybrid named group. -/
  group : HybridNamedGroup
  /-- Handshake transcript hash bytes. -/
  transcriptHash : List Byte
  deriving DecidableEq, Repr

/-- Prefix-free encoding of `RoleBoundContext`:
`i2osp 2 |clientId| ‖ clientId ‖ i2osp 2 |serverId| ‖ serverId ‖ [role.toByte] ‖`
`group.codepointBytes ‖ i2osp 2 |transcriptHash| ‖ transcriptHash`. -/
def encodeRoleBoundContext (ctx : RoleBoundContext) : Option (List Byte) :=
  (i2osp 2 ctx.clientId.length).bind fun cLen =>
    (i2osp 2 ctx.serverId.length).bind fun sLen =>
      (i2osp 2 ctx.transcriptHash.length).map fun tLen =>
        cLen ++ ctx.clientId ++ sLen ++ ctx.serverId ++
          (ctx.role.toByte :: (ctx.group.codepointBytes ++ tLen ++ ctx.transcriptHash))

/-- `encodeRoleBoundContext` succeeds iff `clientId`, `serverId`, and `transcriptHash` each fit in
16-bit lengths (`< 65536`). -/
@[simp, scoped grind =] theorem encodeRoleBoundContext_isSome_iff (ctx : RoleBoundContext) :
    (encodeRoleBoundContext ctx).isSome ↔
      ctx.clientId.length < 256 ^ 2 ∧ ctx.serverId.length < 256 ^ 2 ∧
        ctx.transcriptHash.length < 256 ^ 2 := by
  unfold encodeRoleBoundContext
  simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, cLen, hc, sLen, hs, tLen, ht, _⟩
    exact ⟨i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨cLen, hc⟩),
      i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨sLen, hs⟩),
      i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨tLen, ht⟩)⟩
  · rintro ⟨hc, hs, ht⟩
    obtain ⟨cLen, hc'⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hc)
    obtain ⟨sLen, hs'⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hs)
    obtain ⟨tLen, ht'⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr ht)
    exact ⟨_, cLen, hc', sLen, hs', tLen, ht', rfl⟩

/-- Prefix-free injectivity of `encodeRoleBoundContext`. -/
theorem encodeRoleBoundContext_append_inj {ctx₁ ctx₂ : RoleBoundContext} {f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : encodeRoleBoundContext ctx₁ = some f₁) (h₂ : encodeRoleBoundContext ctx₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : ctx₁ = ctx₂ ∧ r₁ = r₂ := by
  unfold encodeRoleBoundContext at h₁ h₂
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨c₁, hc₁, s₁, hs₁, t₁, ht₁, rfl⟩ := h₁
  obtain ⟨c₂, hc₂, s₂, hs₂, t₂, ht₂, rfl⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hcLen, hrest₁⟩ := i2osp_append_inj hc₁ hc₂ heq
  obtain ⟨hcid, hrest₂⟩ := List.append_inj hrest₁ hcLen
  obtain ⟨hsLen, hrest₃⟩ := i2osp_append_inj hs₁ hs₂ hrest₂
  obtain ⟨hsid, hrest₄⟩ := List.append_inj hrest₃ hsLen
  simp only [List.cons_append, List.cons.injEq] at hrest₄
  obtain ⟨hroleB, hrest₅⟩ := hrest₄
  have hrole := EndpointRole.toByte_injective hroleB
  simp only [List.append_assoc] at hrest₅
  have hcpLen : ctx₁.group.codepointBytes.length = ctx₂.group.codepointBytes.length := by simp
  obtain ⟨hcp, hrest₆⟩ := List.append_inj hrest₅ hcpLen
  have hgrp := HybridNamedGroup.codepointBytes_injective hcp
  obtain ⟨htLen, hrest₇⟩ := i2osp_append_inj ht₁ ht₂ hrest₆
  obtain ⟨hth, hr⟩ := List.append_inj hrest₇ htLen
  cases ctx₁
  cases ctx₂
  simp only [RoleBoundContext.mk.injEq] at *
  exact ⟨⟨hcid, hsid, hrole, hgrp, hth⟩, hr⟩

/-- `encodeRoleBoundContext` is injective on all valid contexts. -/
theorem encodeRoleBoundContext_injective {ctx₁ ctx₂ : RoleBoundContext} {bs : List Byte}
    (h₁ : encodeRoleBoundContext ctx₁ = some bs) (h₂ : encodeRoleBoundContext ctx₂ = some bs) :
    ctx₁ = ctx₂ :=
  (encodeRoleBoundContext_append_inj (r₁ := []) (r₂ := []) h₁ h₂ (by simp)).1

/-- Flipping the endpoint role strictly separates encoded `RoleBoundContext`s. -/
theorem encodeRoleBoundContext_ne_swap_roles {ctx : RoleBoundContext} {bs₁ bs₂ : List Byte}
    (h₁ : encodeRoleBoundContext ctx = some bs₁)
    (h₂ : encodeRoleBoundContext { ctx with role := ctx.role.flip } = some bs₂) :
    bs₁ ≠ bs₂ := by
  intro heq
  have hctx := encodeRoleBoundContext_injective h₁ (heq ▸ h₂)
  exact EndpointRole.flip_ne_self ctx.role (congrArg RoleBoundContext.role hctx).symm

/-- Swapping distinct `(clientId, serverId)` strictly separates encoded `RoleBoundContext`s even
under identical role, group, and transcript hash. -/
theorem encodeRoleBoundContext_ne_swap_ids {ctx : RoleBoundContext} {bs₁ bs₂ : List Byte}
    (hne : ctx.clientId ≠ ctx.serverId)
    (h₁ : encodeRoleBoundContext ctx = some bs₁)
    (h₂ : encodeRoleBoundContext
      { ctx with clientId := ctx.serverId, serverId := ctx.clientId } = some bs₂) :
    bs₁ ≠ bs₂ := by
  intro heq
  have hctx := encodeRoleBoundContext_injective h₁ (heq ▸ h₂)
  exact hne (congrArg RoleBoundContext.clientId hctx)

/-- RFC 9846 Appendix F.8 / RFC 9258 directional external-PSK importer context binding ordered
`(clientId, serverId, externalIdentity)` with 2-byte length prefixes. -/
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
  unfold encodeExternalPskContext at h₁ h₂
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨cl₁, hcl₁, sl₁, hsl₁, el₁, hel₁, rfl⟩ := h₁
  obtain ⟨cl₂, hcl₂, sl₂, hsl₂, el₂, hel₂, hcat⟩ := h₂
  simp only [List.append_assoc] at hcat
  have h1 := List.append_cancel_left hcat.symm
  obtain ⟨hcLen, h2⟩ := i2osp_append_inj hcl₁ hcl₂ h1
  obtain ⟨hc, h3⟩ := List.append_inj h2 hcLen
  obtain ⟨hsLen, h4⟩ := i2osp_append_inj hsl₁ hsl₂ h3
  obtain ⟨hs, h5⟩ := List.append_inj h4 hsLen
  obtain ⟨_, h6⟩ := i2osp_append_inj hel₁ hel₂ h5
  exact ⟨hc, hs, h6⟩

/-- Reversing client and server identities in `encodeExternalPskContext` always produces a distinct
imported-PSK context whenever `clientId ≠ serverId` (blocking symmetric PSK reflection). -/
theorem encodeExternalPskContext_ne_swap {c s ext bs₁ bs₂ : List Byte} (hne : c ≠ s)
    (h₁ : encodeExternalPskContext c s ext = some bs₁)
    (h₂ : encodeExternalPskContext s c ext = some bs₂) : bs₁ ≠ bs₂ := by
  intro heq
  exact hne (encodeExternalPskContext_injective h₁ (heq ▸ h₂)).1

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
