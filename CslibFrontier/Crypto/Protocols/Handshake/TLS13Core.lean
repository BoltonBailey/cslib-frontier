/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.FinEnum
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# RFC 8446 TLS 1.3 1-RTT Handshake Core

Formalization of the RFC 8446 (Rescorla, 2018) TLS 1.3 1-RTT ephemeral Diffie–Hellman handshake
core over an additive `ZMod q`-module `G`, following Dowling–Fischlin–Günther–Stebila
(*A Cryptographic Analysis of the TLS 1.3 Handshake Protocol*, J. Cryptology 34(4):37, 2021):

* **RFC 8446 framing (`frameHandshakeMessage`, `certVerifyInput`)**: 1-byte `HandshakeType` +
  3-byte big-endian `i2osp 3` length-prefixed framing and RFC 8446 §4.4.3 `CertificateVerify`
  prefix, with prefix-free injectivity proofs.
* **Key schedule & honest agreement (`TLS13KeySchedule`, `tls13_honest_agreement`)**: 10-stage
  server-authenticated 1-RTT secret derivation bound to `H(CH || SH)`, `H(CH || SH || EE || Cert)`,
  `H(CH || SH || EE || Cert || CV)`, and `H(CH || SH || EE || Cert || CV || Fin)`.
* **Forward secrecy (`tls13_forwardSecrecy_adv_le`)**: active single-session forward secrecy in
  `ℝ≥0` under post-handshake server signing-key reveal, reducing to 1-time EUF-CMA, CRHF, DDH,
  HKDF-Extract KDF, and HKDF-Expand PRF.
* **Transcript binding (`tls13_transcriptBinding_dichotomy`, `tls13_transcriptBinding_adv_le`)**:
  active MITM reduction to CRHF, 1-time EUF-CMA, DDH, KDF/PRF, and 1-time `Finished` MAC forgery.

## Scope

Single-session 1-RTT server-authenticated ephemeral-DH handshake core at fixed parameters (the
protocol experiments draw exact `$ᵗ ZMod q` scalars matching `ddhAdvantage`, while every reduction
and security bound is parameterized by an arbitrary exponent sampler `sampleExp : ProbComp (ZMod q)`
with `CloseTo` statistical-distance transfer, enabling strict fair-coin PPT realization on odd
prime-order groups). Omitted from the model: PSK/0-RTT, client certificates, client `Finished`
and `client_finished_key`, `exporter_master_secret`, `resumption_master_secret`, key updates, and
multi-session concurrent server oracle queries. `TLS13ServerFlight` models `EE`, `Cert`, `CV`, and
`Fin` in plaintext rather than AEAD-encrypted under `serverHandshakeTrafficSecret`. RFC 8446
§4.4.4 `finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)` (0-byte empty
context `""`, not `H("")`) is modeled via the dedicated `TLS13Scheme.deriveFinishedKey : K → K`
field, separate from the RFC 8446 §7.1 `Derive-Secret` labels in `TLS13Label`. Uniform
`(1^n, d)`-indexed strict-PPT and strict oracle-PPT efficiency certificates for every reduction
over `PrimeOrderGroupFamily` live in
`CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency`.

## References

* E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, RFC 8446, 2018, §§4, 7.1.
* B. Dowling, M. Fischlin, F. Günther, D. Stebila, *A Cryptographic Analysis of the TLS 1.3
  Handshake Protocol*, J. Cryptology 34(4):37, 2021.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§4.4, 8.10.1.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. RFC 8446 wire framing and domain separation -/

/-- Handshake message type tags of RFC 8446 §4 (`HandshakeType`). -/
inductive TLS13HandshakeType where
  /-- `client_hello(1)`. -/
  | clientHello
  /-- `server_hello(2)`. -/
  | serverHello
  /-- `encrypted_extensions(8)`. -/
  | encryptedExtensions
  /-- `certificate(11)`. -/
  | certificate
  /-- `certificate_verify(15)`. -/
  | certificateVerify
  /-- `finished(20)`. -/
  | finished
  deriving DecidableEq, Repr

/-- Wire byte for each RFC 8446 §4 `HandshakeType`. -/
@[expose] def TLS13HandshakeType.toByte : TLS13HandshakeType → Byte
  | .clientHello => 0x01
  | .serverHello => 0x02
  | .encryptedExtensions => 0x08
  | .certificate => 0x0b
  | .certificateVerify => 0x0f
  | .finished => 0x14

/-- Distinct RFC 8446 handshake types have distinct wire tag bytes. -/
theorem TLS13HandshakeType.toByte_injective : Function.Injective TLS13HandshakeType.toByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Frame a handshake message payload with its 1-byte `HandshakeType` and `lenBytes`-byte
big-endian length, returning `none` when `256 ^ lenBytes ≤ body.length`. RFC 8446 §4 uses
`lenBytes = 3` (`uint24`, see `frameHandshakeMessage`). -/
@[expose] def frameHandshakeMessageWith (lenBytes : ℕ) (ty : TLS13HandshakeType)
    (body : List Byte) : Option (List Byte) :=
  (i2osp lenBytes body.length).map fun lb => ty.toByte :: (lb ++ body)

/-- Prefix-free injectivity of `frameHandshakeMessageWith`: equal concatenations at a common
length-field width `lenBytes` recover the type, payload, and remaining suffix. -/
theorem frameHandshakeMessageWith_append_inj {lenBytes : ℕ} {ty₁ ty₂ : TLS13HandshakeType}
    {b₁ b₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : frameHandshakeMessageWith lenBytes ty₁ b₁ = some f₁)
    (h₂ : frameHandshakeMessageWith lenBytes ty₂ b₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : ty₁ = ty₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  obtain ⟨len₁, hlen₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨len₂, hlen₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  simp only [List.cons_append, List.cons.injEq] at heq
  obtain ⟨hty, hrest⟩ := heq
  have hty' : ty₁ = ty₂ := TLS13HandshakeType.toByte_injective hty
  rw [List.append_assoc, List.append_assoc] at hrest
  have hlenEq : len₁.length = len₂.length := by
    rw [i2osp_length hlen₁, i2osp_length hlen₂]
  obtain ⟨hbytes, htail⟩ := List.append_inj hrest hlenEq
  have hblen : b₁.length = b₂.length := i2osp_injective hlen₁ (hbytes ▸ hlen₂)
  obtain ⟨hb, hr⟩ := List.append_inj htail hblen
  exact ⟨hty', hb, hr⟩

/-- Total wrapper around `frameHandshakeMessageWith` returning `[]` only for bodies of length
`≥ 256 ^ lenBytes`. -/
@[expose] def frameHandshakeMessageBytesWith (lenBytes : ℕ) (ty : TLS13HandshakeType)
    (body : List Byte) : List Byte :=
  (frameHandshakeMessageWith lenBytes ty body).getD []

/-- On payloads shorter than `256 ^ lenBytes`, `frameHandshakeMessageBytesWith lenBytes` is
prefix-free injective. -/
theorem frameHandshakeMessageBytesWith_append_inj {lenBytes : ℕ} {ty₁ ty₂ : TLS13HandshakeType}
    {b₁ b₂ r₁ r₂ : List Byte}
    (hb₁ : b₁.length < 256 ^ lenBytes) (hb₂ : b₂.length < 256 ^ lenBytes)
    (heq : frameHandshakeMessageBytesWith lenBytes ty₁ b₁ ++ r₁ =
      frameHandshakeMessageBytesWith lenBytes ty₂ b₂ ++ r₂) :
    ty₁ = ty₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  obtain ⟨len₁, hlen₁⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hb₁)
  obtain ⟨len₂, hlen₂⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr hb₂)
  have hf₁ : frameHandshakeMessageWith lenBytes ty₁ b₁ = some (ty₁.toByte :: (len₁ ++ b₁)) := by
    simp only [frameHandshakeMessageWith, hlen₁, Option.map_some]
  have hf₂ : frameHandshakeMessageWith lenBytes ty₂ b₂ = some (ty₂.toByte :: (len₂ ++ b₂)) := by
    simp only [frameHandshakeMessageWith, hlen₂, Option.map_some]
  rw [frameHandshakeMessageBytesWith, frameHandshakeMessageBytesWith, hf₁, hf₂,
    Option.getD_some, Option.getD_some] at heq
  exact frameHandshakeMessageWith_append_inj hf₁ hf₂ heq

/-- Frame a handshake message payload with its 1-byte `HandshakeType` and 3-byte big-endian
length (`uint24`, RFC 8446 §4), returning `none` when `256 ^ 3 ≤ body.length`. -/
@[expose] def frameHandshakeMessage (ty : TLS13HandshakeType) (body : List Byte) :
    Option (List Byte) :=
  (i2osp 3 body.length).map fun lenBytes => ty.toByte :: (lenBytes ++ body)

/-- Prefix-free injectivity of RFC 8446 `Handshake` framing: equal concatenations recover the
type, payload, and remaining suffix. -/
theorem frameHandshakeMessage_append_inj {ty₁ ty₂ : TLS13HandshakeType}
    {b₁ b₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : frameHandshakeMessage ty₁ b₁ = some f₁)
    (h₂ : frameHandshakeMessage ty₂ b₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : ty₁ = ty₂ ∧ b₁ = b₂ ∧ r₁ = r₂ :=
  frameHandshakeMessageWith_append_inj h₁ h₂ heq

/-- Total wrapper around `frameHandshakeMessage` returning `[]` only for bodies of length
`≥ 256 ^ 3`. -/
@[expose] def frameHandshakeMessageBytes (ty : TLS13HandshakeType) (body : List Byte) :
    List Byte :=
  (frameHandshakeMessage ty body).getD []

/-- On payloads shorter than `256 ^ 3`, `frameHandshakeMessageBytes` is prefix-free injective. -/
theorem frameHandshakeMessageBytes_append_inj {ty₁ ty₂ : TLS13HandshakeType}
    {b₁ b₂ r₁ r₂ : List Byte} (hb₁ : b₁.length < 256 ^ 3) (hb₂ : b₂.length < 256 ^ 3)
    (heq : frameHandshakeMessageBytes ty₁ b₁ ++ r₁ = frameHandshakeMessageBytes ty₂ b₂ ++ r₂) :
    ty₁ = ty₂ ∧ b₁ = b₂ ∧ r₁ = r₂ :=
  frameHandshakeMessageBytesWith_append_inj hb₁ hb₂ heq

/-- Exact RFC 8446 §4.4.3 server `CertificateVerify` signing content: 64 ASCII spaces (`0x20`),
`"TLS 1.3, server CertificateVerify"`, a single `0x00` separator byte, and `transcriptHash`. -/
@[expose] def certVerifyInput (transcriptHash : List Byte) : List Byte :=
  List.replicate 64 (0x20 : Byte) ++
    ("TLS 1.3, server CertificateVerify".toList.map fun c =>
      ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩) ++
    [0x00] ++ transcriptHash

/-- `certVerifyInput` is injective in the transcript hash. -/
theorem certVerifyInput_injective : Function.Injective certVerifyInput := by
  intro a b h
  simp only [certVerifyInput, List.append_assoc] at h
  exact List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h))

/-- `Derive-Secret` labels used in the RFC 8446 §7.1 1-RTT handshake key schedule. Each label
takes a transcript digest `D` (specifically `H("")` for `.derived`). RFC 8446 §4.4.4
`finished_key` uses the empty 0-byte context `""` and is modeled separately by
`TLS13Scheme.deriveFinishedKey`. -/
inductive TLS13Label where
  /-- `"derived"` (stage transition salt). -/
  | derived
  /-- `"c hs traffic"` (`client_handshake_traffic_secret`). -/
  | cHsTraffic
  /-- `"s hs traffic"` (`server_handshake_traffic_secret`). -/
  | sHsTraffic
  /-- `"c ap traffic"` (`client_application_traffic_secret_0`). -/
  | cApTraffic
  /-- `"s ap traffic"` (`server_application_traffic_secret_0`). -/
  | sApTraffic
  deriving DecidableEq, Repr

instance : FinEnum TLS13Label :=
  FinEnum.ofList [.derived, .cHsTraffic, .sHsTraffic, .cApTraffic, .sApTraffic]
    (by rintro (_ | _ | _ | _ | _) <;> decide)

/-! ### 2. Handshake messages, transcripts, key schedule, and protocol execution -/

/-- TLS 1.3 `ClientHello` core: client random nonce and ephemeral DH key share `x • g`. -/
structure TLS13ClientHello (G R : Type) where
  /-- Client random nonce. -/
  clientRandom : R
  /-- Client ephemeral DH share `x • g`. -/
  ephemeralShare : G
  deriving DecidableEq

/-- TLS 1.3 `ServerHello` core: server random nonce and ephemeral DH key share `y • g`. -/
structure TLS13ServerHello (G R : Type) where
  /-- Server random nonce. -/
  serverRandom : R
  /-- Server ephemeral DH share `y • g`. -/
  ephemeralShare : G
  deriving DecidableEq

/-- Server handshake flight (`SH, EE, Cert, CV, Fin`) in TLS 1.3 1-RTT. -/
structure TLS13ServerFlight (G R Aux Sig K : Type) where
  /-- Server hello message. -/
  sh : TLS13ServerHello G R
  /-- `EncryptedExtensions` payload. -/
  ee : Aux
  /-- Server `Certificate` payload. -/
  cert : Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- Pre-`CertificateVerify` transcript `(CH, SH, EE, Cert)`. -/
structure TLS13CVTranscript (G R Aux : Type) where
  /-- Client hello. -/
  ch : TLS13ClientHello G R
  /-- Server hello. -/
  sh : TLS13ServerHello G R
  /-- Encrypted extensions. -/
  ee : Aux
  /-- Server certificate. -/
  cert : Aux
  deriving DecidableEq

/-- Pre-`Finished` transcript `(CH, SH, EE, Cert, CV)`. -/
structure TLS13FinTranscript (G R Aux Sig : Type) where
  /-- Prefix hashed into `CertificateVerify`. -/
  cv : TLS13CVTranscript G R Aux
  /-- Server `CertificateVerify` signature. -/
  certVerify : Sig
  deriving DecidableEq

/-- Full 1-RTT server-authentication transcript `(CH, SH, EE, Cert, CV, Fin)`. -/
structure TLS13FullTranscript (G R Aux Sig K : Type) where
  /-- Prefix hashed into `Finished`. -/
  fin : TLS13FinTranscript G R Aux Sig
  /-- Server `Finished` MAC tag. -/
  finished : K
  deriving DecidableEq

/-- 10-stage server-authenticated RFC 8446 §7.1 1-RTT key schedule (omitting
`client_finished_key`, `exporter_master_secret`, and `resumption_master_secret`). -/
structure TLS13KeySchedule (K : Type) where
  /-- `Early Secret = HKDF-Extract(0, 0)`. -/
  earlySecret : K
  /-- `Derived Early Secret = Derive-Secret(earlySecret, "derived", "")`. -/
  derivedEarly : K
  /-- `Handshake Secret = HKDF-Extract(derivedEarly, DH)`. -/
  handshakeSecret : K
  /-- `client_handshake_traffic_secret`. -/
  clientHandshakeTrafficSecret : K
  /-- `server_handshake_traffic_secret`. -/
  serverHandshakeTrafficSecret : K
  /-- RFC 8446 §4.4.4 `finished_key = HKDF-Expand-Label(sHTS, "finished", "", Hash.length)`
  with empty 0-byte context `""`, derived via `TLS13Scheme.deriveFinishedKey`. -/
  serverFinishedKey : K
  /-- `Derived Handshake Secret = Derive-Secret(handshakeSecret, "derived", "")`. -/
  derivedHandshake : K
  /-- `Master Secret = HKDF-Extract(derivedHandshake, 0)`. -/
  masterSecret : K
  /-- `client_application_traffic_secret_0`. -/
  clientAppTrafficSecret : K
  /-- `server_application_traffic_secret_0`. -/
  serverAppTrafficSecret : K
  deriving DecidableEq

/-- Injective, length-bounded byte serializers for TLS 1.3 handshake fields. RFC 8446 §4 uses the
default 3-byte (`uint24`) length field (`lenBytes := 3`); asymptotic group-family instantiations
whose element encodings can exceed `256 ^ 3` bytes may widen `lenBytes` with the security
parameter. -/
structure TLS13WireFormat (G R Aux Sig K : Type) where
  /-- Width in bytes of each handshake length prefix (RFC 8446 §4 `uint24` is `3`). -/
  lenBytes : ℕ := 3
  /-- Serialize `ClientHello` body bytes. -/
  encodeCH : TLS13ClientHello G R → List Byte
  /-- Serialize `ServerHello` body bytes. -/
  encodeSH : TLS13ServerHello G R → List Byte
  /-- Serialize `EncryptedExtensions` / `Certificate` body bytes. -/
  encodeAux : Aux → List Byte
  /-- Serialize `CertificateVerify` body bytes. -/
  encodeSig : Sig → List Byte
  /-- Serialize `Finished` body bytes. -/
  encodeTag : K → List Byte
  /-- Injectivity of `encodeCH`. -/
  encodeCH_injective : Function.Injective encodeCH
  /-- Injectivity of `encodeSH`. -/
  encodeSH_injective : Function.Injective encodeSH
  /-- Injectivity of `encodeAux`. -/
  encodeAux_injective : Function.Injective encodeAux
  /-- Injectivity of `encodeSig`. -/
  encodeSig_injective : Function.Injective encodeSig
  /-- Injectivity of `encodeTag`. -/
  encodeTag_injective : Function.Injective encodeTag
  /-- Payload length bound for `ClientHello`. -/
  encodeCH_lt : ∀ ch, (encodeCH ch).length < 256 ^ lenBytes
  /-- Payload length bound for `ServerHello`. -/
  encodeSH_lt : ∀ sh, (encodeSH sh).length < 256 ^ lenBytes
  /-- Payload length bound for `Aux` payloads. -/
  encodeAux_lt : ∀ a, (encodeAux a).length < 256 ^ lenBytes
  /-- Payload length bound for `CertificateVerify`. -/
  encodeSig_lt : ∀ s, (encodeSig s).length < 256 ^ lenBytes
  /-- Payload length bound for `Finished`. -/
  encodeTag_lt : ∀ k, (encodeTag k).length < 256 ^ lenBytes

namespace TLS13WireFormat

variable {G R Aux Sig K : Type} (W : TLS13WireFormat G R Aux Sig K)

/-- Framed bytes of `CH || SH`. -/
@[expose] def encodeHsTranscript (ch : TLS13ClientHello G R) (sh : TLS13ServerHello G R) :
    List Byte :=
  frameHandshakeMessageBytesWith W.lenBytes .clientHello (W.encodeCH ch) ++
    frameHandshakeMessageBytesWith W.lenBytes .serverHello (W.encodeSH sh)

/-- Framed bytes of `CH || SH || EE || Cert`. -/
@[expose] def encodeCVTranscript (t : TLS13CVTranscript G R Aux) : List Byte :=
  W.encodeHsTranscript t.ch t.sh ++
    frameHandshakeMessageBytesWith W.lenBytes .encryptedExtensions (W.encodeAux t.ee) ++
    frameHandshakeMessageBytesWith W.lenBytes .certificate (W.encodeAux t.cert)

/-- Framed bytes of `CH || SH || EE || Cert || CV`. -/
@[expose] def encodeFinTranscript (t : TLS13FinTranscript G R Aux Sig) : List Byte :=
  W.encodeCVTranscript t.cv ++
    frameHandshakeMessageBytesWith W.lenBytes .certificateVerify (W.encodeSig t.certVerify)

/-- Framed bytes of `CH || SH || EE || Cert || CV || Fin`. -/
@[expose] def encodeFullTranscript (t : TLS13FullTranscript G R Aux Sig K) : List Byte :=
  W.encodeFinTranscript t.fin ++
    frameHandshakeMessageBytesWith W.lenBytes .finished (W.encodeTag t.finished)

private theorem encodeCVTranscript_append_inj {t₁ t₂ r₁ r₂ : _}
    (heq : W.encodeCVTranscript t₁ ++ r₁ = W.encodeCVTranscript t₂ ++ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  simp only [encodeCVTranscript, encodeHsTranscript, List.append_assoc] at heq
  obtain ⟨_, hch, hr₁⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeCH_lt _) (W.encodeCH_lt _) heq
  obtain ⟨_, hsh, hr₂⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeSH_lt _) (W.encodeSH_lt _) hr₁
  obtain ⟨_, hee, hr₃⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeAux_lt _) (W.encodeAux_lt _) hr₂
  obtain ⟨_, hcert, hr₄⟩ :=
    frameHandshakeMessageBytesWith_append_inj (W.encodeAux_lt _) (W.encodeAux_lt _) hr₃
  cases t₁
  cases t₂
  simp only [TLS13CVTranscript.mk.injEq]
  exact ⟨⟨W.encodeCH_injective hch, W.encodeSH_injective hsh, W.encodeAux_injective hee,
    W.encodeAux_injective hcert⟩, hr₄⟩

/-- Framed `CH || SH || EE || Cert` serialization is injective. -/
theorem encodeCVTranscript_injective : Function.Injective W.encodeCVTranscript := by
  intro t₁ t₂ h
  exact (W.encodeCVTranscript_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Framed `CH || SH || EE || Cert || CV` serialization is injective. -/
theorem encodeFinTranscript_injective : Function.Injective W.encodeFinTranscript := by
  intro t₁ t₂ h
  simp only [encodeFinTranscript] at h
  obtain ⟨hcv, hr⟩ := W.encodeCVTranscript_append_inj h
  have hr' : frameHandshakeMessageBytesWith W.lenBytes .certificateVerify
        (W.encodeSig t₁.certVerify) ++ [] =
      frameHandshakeMessageBytesWith W.lenBytes .certificateVerify
        (W.encodeSig t₂.certVerify) ++ [] := by
    simpa only [List.append_nil] using hr
  obtain ⟨_, hsig, _⟩ := frameHandshakeMessageBytesWith_append_inj (W.encodeSig_lt _)
    (W.encodeSig_lt _) hr'
  cases t₁
  cases t₂
  simp only [TLS13FinTranscript.mk.injEq]
  exact ⟨hcv, W.encodeSig_injective hsig⟩

end TLS13WireFormat

/-- Complete fixed-parameter specification of the TLS 1.3 1-RTT ephemeral-DH handshake core. -/
structure TLS13Scheme (G : Type) (q : ℕ) (R Aux K D PK SK Sig : Type) where
  /-- Prime-order group generator `g`. -/
  g : G
  /-- Constant `Early Secret = HKDF-Extract(0, 0)`. -/
  earlySecret : K
  /-- Constant empty-transcript hash `H("")` (RFC-conformant instances set
  `emptyHash = hash []`). -/
  emptyHash : D
  /-- HKDF-Extract taking salt and DH group element. -/
  extractDH : K → G → K
  /-- HKDF-Extract taking salt and zero IKM (`Master Secret` stage). -/
  extractZero : K → K
  /-- RFC 8446 §4.4.4 `finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)`
  using the empty 0-byte context `""` (not `H("")`). -/
  deriveFinishedKey : K → K
  /-- Domain-separated RFC 8446 §7.1 `Derive-Secret` / `HKDF-Expand-Label` keyed by secret,
  `TLS13Label`, and transcript hash `D`. -/
  expand : K → TLS13Label → D → K
  /-- Transcript hash function `H`. -/
  hash : List Byte → D
  /-- Injective byte representation of a digest `D` fed to `certVerifyInput`. -/
  digestBytes : D → List Byte
  /-- Injectivity of `digestBytes`. -/
  digestBytes_injective : Function.Injective digestBytes
  /-- `Finished` MAC (`HMAC(finished_key, thFin)`). -/
  mac : K → D → K
  /-- Server long-term signature key generator. -/
  sigKeyGen : ProbComp (PK × SK)
  /-- Server long-term signing algorithm. -/
  sigSign : SK → List Byte → ProbComp Sig
  /-- Server long-term signature verification algorithm. -/
  sigVerify : PK → List Byte → Sig → Bool
  /-- Honest server `EncryptedExtensions` payload. -/
  serverEE : Aux
  /-- Honest server `Certificate` payload. -/
  serverCert : Aux
  /-- RFC 8446 wire-framing serializers. -/
  wire : TLS13WireFormat G R Aux Sig K

namespace TLS13Scheme

section Core

variable {G R Aux K D PK SK Sig : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  (S : TLS13Scheme G q R Aux K D PK SK Sig)

/-- `Derived Early Secret = HKDF-Expand-Label(earlySecret, "derived", H(""))`. -/
@[expose] def derivedEarly : K :=
  S.expand S.earlySecret .derived S.emptyHash

/-- Transcript hash `H(CH || SH)`. -/
@[expose] def hsHash (ch : TLS13ClientHello G R) (sh : TLS13ServerHello G R) : D :=
  S.hash (S.wire.encodeHsTranscript ch sh)

/-- Transcript hash `H(CH || SH || EE || Cert)`. -/
@[expose] def cvHash (t : TLS13CVTranscript G R Aux) : D :=
  S.hash (S.wire.encodeCVTranscript t)

/-- Domain-separated `CertificateVerify` signing message for `t`. -/
@[expose] def cvSignMsg (t : TLS13CVTranscript G R Aux) : List Byte :=
  certVerifyInput (S.digestBytes (S.cvHash t))

/-- Transcript hash `H(CH || SH || EE || Cert || CV)`. -/
@[expose] def finHash (t : TLS13FinTranscript G R Aux Sig) : D :=
  S.hash (S.wire.encodeFinTranscript t)

/-- Transcript hash `H(CH || SH || EE || Cert || CV || Fin)`. -/
@[expose] def apHash (t : TLS13FullTranscript G R Aux Sig K) : D :=
  S.hash (S.wire.encodeFullTranscript t)

/-- Derive the full `TLS13KeySchedule` from the handshake DH shared element `dh`,
handshake transcript hash `thHs`, and application transcript hash `thAp`. -/
@[expose] def deriveKeySchedule (dh : G) (thHs thAp : D) : TLS13KeySchedule K :=
  let hs := S.extractDH S.derivedEarly dh
  let cHTS := S.expand hs .cHsTraffic thHs
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.deriveFinishedKey sHTS
  let dHS := S.expand hs .derived S.emptyHash
  let ms := S.extractZero dHS
  let cATS := S.expand ms .cApTraffic thAp
  let sATS := S.expand ms .sApTraffic thAp
  ⟨S.earlySecret, S.derivedEarly, hs, cHTS, sHTS, fk, dHS, ms, cATS, sATS⟩

/-- Honest client initial message `ClientHello = ⟨rC, x • g⟩`. -/
@[expose] def clientInit (rC : R) (x : ZMod q) : TLS13ClientHello G R :=
  ⟨rC, x • S.g⟩

/-- Honest server 1-RTT response producing `(flight, transcript, keySchedule)`. -/
@[expose] def serverRespond (sk : SK) (rS : R) (y : ZMod q) (ch : TLS13ClientHello G R) :
    ProbComp (TLS13ServerFlight G R Aux Sig K × TLS13FullTranscript G R Aux Sig K ×
      TLS13KeySchedule K) := do
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let dh := y • ch.ephemeralShare
  let thHs := S.hsHash ch sh
  let tCV : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV)
  let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, sig⟩
  let hs := S.extractDH S.derivedEarly dh
  let sHTS := S.expand hs .sHsTraffic thHs
  let fk := S.deriveFinishedKey sHTS
  let fin := S.mac fk (S.finHash tFin)
  let tFull : TLS13FullTranscript G R Aux Sig K := ⟨tFin, fin⟩
  let ks := S.deriveKeySchedule dh thHs (S.apHash tFull)
  return (⟨sh, S.serverEE, S.serverCert, sig, fin⟩, tFull, ks)

/-- Honest client verification and key derivation upon receiving `flight`. Returns `none` if
either `CertificateVerify` or `Finished` fails verification. -/
@[expose] def clientFinish [DecidableEq K] (pk : PK) (x : ZMod q)
    (ch : TLS13ClientHello G R) (flight : TLS13ServerFlight G R Aux Sig K) :
    Option (TLS13FullTranscript G R Aux Sig K × TLS13KeySchedule K) :=
  let tCV : TLS13CVTranscript G R Aux := ⟨ch, flight.sh, flight.ee, flight.cert⟩
  let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, flight.certVerify⟩
  let tFull : TLS13FullTranscript G R Aux Sig K := ⟨tFin, flight.finished⟩
  let dh := x • flight.sh.ephemeralShare
  let thHs := S.hsHash ch flight.sh
  let ks := S.deriveKeySchedule dh thHs (S.apHash tFull)
  if S.sigVerify pk (S.cvSignMsg tCV) flight.certVerify &&
      decide (flight.finished = S.mac ks.serverFinishedKey (S.finHash tFin)) then
    some (tFull, ks)
  else
    none

/-- Signature verification completeness for `S`. -/
@[expose] def SigCorrect : Prop :=
  ∀ keys ∈ (ProbComp.eval S.sigKeyGen).support, ∀ msg,
    ∀ sig ∈ (ProbComp.eval (S.sigSign keys.2 msg)).support, S.sigVerify keys.1 msg sig = true

/-- Honest 1-RTT TLS 1.3 execution outcome. -/
structure HonestRunOutcome (G R Aux Sig K : Type) where
  /-- Server transcript. -/
  serverTranscript : TLS13FullTranscript G R Aux Sig K
  /-- Server key schedule. -/
  serverKeys : TLS13KeySchedule K
  /-- Client acceptance output (`none` on verification failure). -/
  clientOutput : Option (TLS13FullTranscript G R Aux Sig K × TLS13KeySchedule K)

/-- Complete honest 1-RTT execution of `S`. -/
@[expose] noncomputable def honestRun [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K] :
    ProbComp (HonestRunOutcome G R Aux Sig K) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (flight, tS, ksS) ← S.serverRespond sk rS y ch
  return ⟨tS, ksS, S.clientFinish pk x ch flight⟩

/-- **Exact honest-run key and transcript agreement (`tls13_honest_agreement`)**: under signature
completeness, every supported honest execution of `S` causes the client to accept with the exact
same full transcript and full multi-stage `TLS13KeySchedule` as the server. -/
theorem tls13_honest_agreement [NeZero q] [Fintype R] [Nonempty R] [DecidableEq K]
    (hcor : S.SigCorrect) :
    ∀ out ∈ (ProbComp.eval S.honestRun).support,
      out.clientOutput = some (out.serverTranscript, out.serverKeys) := by
  intro out hout
  unfold honestRun at hout
  supp_cases hout with ⟨keys, hkeys, x, y, rC, rS, sr, hsr, rfl⟩
  unfold serverRespond at hsr
  supp_cases hsr with ⟨sig, hsig, rfl⟩
  dsimp only [clientFinish, clientInit]
  have hdh : x • (y • S.g) = y • (x • S.g) := by rw [smul_smul, smul_smul, mul_comm]
  have hver : S.sigVerify keys.1 (S.cvSignMsg ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE,
      S.serverCert⟩) sig = true := hcor keys hkeys _ sig hsig
  simp only [hdh, hver, deriveKeySchedule, Bool.true_and, decide_true, ↓reduceIte]

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- **Deterministic transcript-binding dichotomy**: if both client and server accept with the
same `serverHandshakeTrafficSecret` on distinct full transcripts `tC ≠ tS`, then either
`S.wire.encodeFinTranscript` produces a collision of `S.hash`, or `tC.finished` is a valid
`Finished` MAC tag on the distinct digest `S.finHash tC.fin` under the shared finished key. -/
theorem tls13_transcriptBinding_dichotomy
    {tC tS : TLS13FullTranscript G R Aux Sig K} {sHTS : K}
    (hfinC : tC.finished = S.mac (S.deriveFinishedKey sHTS) (S.finHash tC.fin))
    (hfinS : tS.finished = S.mac (S.deriveFinishedKey sHTS) (S.finHash tS.fin))
    (hne : tC ≠ tS) :
    (S.wire.encodeFinTranscript tC.fin ≠ S.wire.encodeFinTranscript tS.fin ∧
      S.hash (S.wire.encodeFinTranscript tC.fin) = S.hash (S.wire.encodeFinTranscript tS.fin)) ∨
    (S.finHash tC.fin ≠ S.finHash tS.fin ∧
      tC.finished = S.mac (S.deriveFinishedKey sHTS) (S.finHash tC.fin)) := by
  have hfinNe : tC.fin ≠ tS.fin := by
    intro hEq
    apply hne
    cases tC
    cases tS
    dsimp only at hEq hfinC hfinS
    subst hEq
    rw [hfinC, hfinS]
  by_cases hHash : S.finHash tC.fin = S.finHash tS.fin
  · left
    exact ⟨fun he => hfinNe (S.wire.encodeFinTranscript_injective he), hHash⟩
  · right
    exact ⟨hHash, hfinC⟩

end Core

/-! ### 3. Active adversaries, experiments, and explicit security reductions -/

/-- Two-phase active MITM adversary against a 1-RTT TLS 1.3 handshake. -/
structure TLS13Mitm (G R Aux Sig K PK St₁ St₂ : Type) where
  /-- Given server public key and honest `ClientHello`, deliver `CH'` to server and save `St₁`. -/
  phase1 : PK → TLS13ClientHello G R → ProbComp (TLS13ClientHello G R × St₁)
  /-- Given `St₁` and honest server flight, deliver candidate `flight*` to client and save `St₂`. -/
  phase2 : St₁ → TLS13ServerFlight G R Aux Sig K →
    ProbComp (TLS13ServerFlight G R Aux Sig K × St₂)

/-- Active forward-secrecy adversary: extends `TLS13Mitm` with a post-handshake distinguishing
phase that receives the compromised long-term server signing key `sk` and optional challenge
application traffic secrets `(cATS, sATS)`. -/
structure TLS13FSAdversary (G R Aux Sig K PK SK St₁ St₂ : Type)
    extends TLS13Mitm G R Aux Sig K PK St₁ St₂ where
  /-- Post-handshake distinguisher receiving compromised `sk` and challenge key pair. -/
  phase3 : St₂ → SK → Option (K × K) → ProbComp Bool

/-- Post-handshake continuation context handed to shared game-hop reductions once `CH' = CH`
and `T_cv_C = T_cv_S` hold. -/
structure TLS13MatchedInput (G R Aux Sig K SK St₂ : Type) where
  /-- Adversary state after `phase2`. -/
  state : St₂
  /-- Compromised server long-term signing key. -/
  sk : SK
  /-- Server full transcript. -/
  serverTranscript : TLS13FullTranscript G R Aux Sig K
  /-- Client full transcript. -/
  clientTranscript : TLS13FullTranscript G R Aux Sig K
  /-- Client's `CertificateVerify` verification result. -/
  sigValid : Bool
  /-- Handshake `serverFinishedKey` (`fk_S = fk_C`). -/
  finishedKey : K
  /-- Derived handshake secret `dHS` feeding `masterSecret`. -/
  derivedHandshake : K

section SecurityDefs

variable {G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  (S : TLS13Scheme G q R Aux K D PK SK Sig)

/-- Collision-finding experiment for `S.hash`: run `finder` and accept a distinct pair with
equal digest. -/
@[expose] def tls13CollisionExperiment (finder : ProbComp (List Byte × List Byte)) :
    Experiment := do
  let pair ← finder
  return decide (pair.1 ≠ pair.2 ∧ S.hash pair.1 = S.hash pair.2)

/-- Active 1-RTT Forward Secrecy experiment (`ideal = false`: real application traffic keys;
`ideal = true`: independent uniform keys). In both worlds `A.phase3` receives the compromised
long-term signing key `sk` after the handshake finishes. -/
@[expose] noncomputable def tls13FSExperiment
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) (ideal : Bool) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← A.phase1 pk ch
  let (flightS, _, _) ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← A.phase2 st₁ flightS
  match S.clientFinish pk x ch flightC with
  | none => A.phase3 st₂ sk none
  | some (_, ksC) =>
    if ideal then
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 st₂ sk (some (kc, ks))
    else
      A.phase3 st₂ sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

/-- Active transcript-binding break experiment: wins when the honest client accepts `flightC`
on a full transcript distinct from the honest server's full transcript. -/
@[expose] noncomputable def tls13TranscriptBindingExperiment
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← $ᵗ ZMod q
  let y ← $ᵗ ZMod q
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  match S.clientFinish pk x ch flightC with
  | none => return false
  | some (tC, _) => return decide (tC ≠ tS)

/-- Shared post-handshake continuation for Forward Secrecy (real application keys). -/
@[expose] def tls13FSCont (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (inp : TLS13MatchedInput G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    let ms := S.extractZero inp.derivedHandshake
    let thAp := S.apHash inp.clientTranscript
    A.phase3 inp.state inp.sk (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for Forward Secrecy (ideal uniform application keys). -/
@[expose] noncomputable def tls13FSIdealCont (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (inp : TLS13MatchedInput G R Aux Sig K SK St₂) : Experiment :=
  if inp.sigValid &&
      decide (inp.clientTranscript.finished =
        S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
    do
      let kc ← $ᵗ K
      let ks ← $ᵗ K
      A.phase3 inp.state inp.sk (some (kc, ks))
  else
    A.phase3 inp.state inp.sk none

/-- Shared post-handshake continuation for transcript-binding MAC forgery (distinct `thFin` with
valid `Finished` tag under `finishedKey`). -/
@[expose] def tls13BindCont (inp : TLS13MatchedInput G R Aux Sig K SK St₂) : Experiment :=
  pure (inp.sigValid &&
    decide (S.finHash inp.clientTranscript.fin ≠ S.finHash inp.serverTranscript.fin) &&
    decide (inp.clientTranscript.finished =
      S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)))

/-- **1-time EUF-CMA signature reduction**: runs `M` against one signing oracle query for
`CertificateVerify` using exponent sampler `sampleExp` and outputs the client's candidate
`(cvSignMsg tCV_C, flightC.certVerify)`. -/
@[expose] noncomputable def tls13ToSigForger (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (pk : PK) : ProbOracleComp (fun _ : List Byte => Sig) (List Byte × Sig) := do
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let ch := S.clientInit rC x
  let (ch', st₁) ← ProbOracleComp.sample (M.phase1 pk ch)
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let tCV_S : TLS13CVTranscript G R Aux := ⟨ch', sh, S.serverEE, S.serverCert⟩
  let sig ← ProbOracleComp.query (S.cvSignMsg tCV_S)
  let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
  let hs := S.extractDH S.derivedEarly (y • ch'.ephemeralShare)
  let sHTS := S.expand hs .sHsTraffic (S.hsHash ch' sh)
  let fk := S.deriveFinishedKey sHTS
  let fin := S.mac fk (S.finHash tFin_S)
  let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
  let (flightC, _) ← ProbOracleComp.sample (M.phase2 st₁ flightS)
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.cvSignMsg tCV_C, flightC.certVerify)

/-- **CRHF collision finder for `T_cv`**: runs `M` with exponent sampler `sampleExp` and outputs
`(encodeCV T_cv_C, encodeCV T_cv_S)`. -/
@[expose] noncomputable def tls13ToCVCRHF (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)

/-- **Unified CRHF collision finder for transcript binding**: runs `M` with exponent sampler
`sampleExp`, outputting `(encodeCV T_cv_C, encodeCV T_cv_S)` when `T_cv_C ≠ T_cv_S` and
`(encodeFin T_fin_C, encodeFin T_fin_S)` otherwise. -/
@[expose] noncomputable def tls13ToBindCRHF (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (List Byte × List Byte) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, _) ← M.phase2 st₁ flightS
  let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
  let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
  if tCV_C ≠ tS.fin.cv then
    return (S.wire.encodeCVTranscript tCV_C, S.wire.encodeCVTranscript tS.fin.cv)
  else
    return (S.wire.encodeFinTranscript tFin_C, S.wire.encodeFinTranscript tS.fin)

/-- Common matched-transcript prefix parameterized by `(X, Y, fk, dHS)`. Returns `none`
immediately whenever `ch' ≠ ch` or `tCV_C ≠ tCV_S`, and `some inp` otherwise. -/
@[expose] def tls13RunMatchedInput (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (pk : PK) (sk : SK) (rC rS : R) (X Y : G) (fk dHS : K) :
    ProbComp (Option (TLS13MatchedInput G R Aux Sig K SK St₂)) := do
  let ch : TLS13ClientHello G R := ⟨rC, X⟩
  let (ch', st₁) ← M.phase1 pk ch
  if ch' ≠ ch then
    return none
  else
    let sh : TLS13ServerHello G R := ⟨rS, Y⟩
    let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
    let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
    let fin := S.mac fk (S.finHash tFin_S)
    let tFull_S : TLS13FullTranscript G R Aux Sig K := ⟨tFin_S, fin⟩
    let flightS : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, sig, fin⟩
    let (flightC, st₂) ← M.phase2 st₁ flightS
    let tCV_C : TLS13CVTranscript G R Aux := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
    if tCV_C ≠ tCV_S then
      return none
    else
      let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
      let tFull_C : TLS13FullTranscript G R Aux Sig K := ⟨tFin_C, flightC.finished⟩
      let sigOk := S.sigVerify pk (S.cvSignMsg tCV_C) flightC.certVerify
      return some ⟨st₂, sk, tFull_S, tFull_C, sigOk, fk, dHS⟩

/-- Common matched-transcript runner parameterized by `(X, Y, fk, dHS)` and post-handshake
continuation `cont`. Returns `false` immediately whenever `ch' ≠ ch` or `tCV_C ≠ tCV_S`. -/
@[expose] def tls13RunMatchedStage (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (X Y : G) (fk dHS : K) : Experiment := do
  match ← tls13RunMatchedInput S M pk sk rC rS X Y fk dHS with
  | none => return false
  | some inp => cont inp

/-- **DDH reduction (`tls13ToDDH`)**: embeds `(X, Y, Z)` into `CH.share, SH.share, hsDH` and
aborts (`false`) whenever `CH' ≠ CH` or `T_cv_C ≠ T_cv_S`, requiring neither `x` nor `y`. -/
@[expose] noncomputable def tls13ToDDH (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) (X Y Z : G) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let hs := S.extractDH S.derivedEarly Z
  let thHs := S.hsHash ⟨rC, X⟩ ⟨rS, Y⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  tls13RunMatchedStage S M cont pk sk rC rS X Y (S.deriveFinishedKey sHTS)
    (S.expand hs .derived S.emptyHash)

/-- **HKDF-Extract (`handshakeSecret`) KDF reduction**: given candidate `hs : K`, simulates the
matched handshake using `hs` and exponent sampler `sampleExp`. -/
@[expose] noncomputable def tls13ToHsExtractKDF (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) (hs : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let thHs := S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩
  let sHTS := S.expand hs .sHsTraffic thHs
  tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g)
    (S.deriveFinishedKey sHTS) (S.expand hs .derived S.emptyHash)

/-- **HKDF-Expand (`handshakeSecret` stage) PRF reduction**: draws exponents via `sampleExp` and
queries the `expand` oracle on the two distinct labels `(.sHsTraffic, thHs)` and
`(.derived, emptyHash)`. -/
@[expose] noncomputable def tls13ToHsExpandPRF (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let thHs := S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩
  let sHTS ← ProbOracleComp.query (TLS13Label.sHsTraffic, thHs)
  let dHS ← ProbOracleComp.query (TLS13Label.derived, S.emptyHash)
  ProbOracleComp.sample (tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g)
    (S.deriveFinishedKey sHTS) dHS)

/-- **HKDF-Extract (`masterSecret` stage) KDF reduction** for Forward Secrecy. -/
@[expose] noncomputable def tls13FSToMsExtractKDF (sampleExp : ProbComp (ZMod q))
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) (ms : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  tls13RunMatchedStage S A.toTLS13Mitm
    (fun inp =>
      if inp.sigValid &&
          decide (inp.clientTranscript.finished =
            S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
        let thAp := S.apHash inp.clientTranscript
        A.phase3 inp.state inp.sk
          (some (S.expand ms .cApTraffic thAp, S.expand ms .sApTraffic thAp))
      else
        A.phase3 inp.state inp.sk none)
    pk sk rC rS (x • S.g) (y • S.g) (S.deriveFinishedKey sHTS) S.earlySecret

/-- **HKDF-Expand (`masterSecret` stage) PRF reduction** for Forward Secrecy: draws exponents via
`sampleExp` and queries `expand` on `(.cApTraffic, thAp)` and `(.sApTraffic, thAp)`. -/
@[expose] noncomputable def tls13FSToApExpandPRF (sampleExp : ProbComp (ZMod q))
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) :
    ProbOracleComp (fun _ : TLS13Label × D => K) Bool := do
  let (pk, sk) ← ProbOracleComp.sample S.sigKeyGen
  let x ← ProbOracleComp.sample sampleExp
  let y ← ProbOracleComp.sample sampleExp
  let rC ← ProbOracleComp.sample ($ᵗ R)
  let rS ← ProbOracleComp.sample ($ᵗ R)
  let sHTS ← ProbOracleComp.sample ($ᵗ K)
  let fk := S.deriveFinishedKey sHTS
  match ← ProbOracleComp.sample
    (tls13RunMatchedInput S A.toTLS13Mitm pk sk rC rS (x • S.g) (y • S.g) fk S.earlySecret) with
  | none => return false
  | some inp =>
    if inp.sigValid &&
        decide (inp.clientTranscript.finished =
          S.mac inp.finishedKey (S.finHash inp.clientTranscript.fin)) then
      let thAp := S.apHash inp.clientTranscript
      let kc ← ProbOracleComp.query (TLS13Label.cApTraffic, thAp)
      let ks ← ProbOracleComp.query (TLS13Label.sApTraffic, thAp)
      ProbOracleComp.sample (A.phase3 inp.state inp.sk (some (kc, ks)))
    else
      ProbOracleComp.sample (A.phase3 inp.state inp.sk none)

/-- **HKDF-Expand (`serverFinishedKey`) KDF reduction** for transcript binding: given candidate
`fk : K`, runs the matched handshake with `fk` and exponent sampler `sampleExp`. -/
@[expose] noncomputable def tls13BindToFkKDF (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (fk : K) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  tls13RunMatchedStage S M (tls13BindCont S) pk sk rC rS (x • S.g) (y • S.g) fk S.earlySecret

/-- Saved state between the `choose` and `guess` stages of `oneTimeForgeExperiment` for
`Finished` MAC unforgeability. -/
structure TLS13BindMACState (G R Sig St₁ : Type) where
  /-- Honest `ClientHello`. -/
  ch : TLS13ClientHello G R
  /-- Honest `ServerHello`. -/
  sh : TLS13ServerHello G R
  /-- Server `CertificateVerify` signature. -/
  sig : Sig
  /-- Adversary state from `phase1`. -/
  st₁ : St₁

/-- **One-time `Finished` MAC reduction (choose stage)**: draws exponents via `sampleExp`, runs up
to `tFin_S`, and outputs `S.finHash tFin_S` as the single queried message to tag under uniform
`fk`. -/
@[expose] noncomputable def tls13BindToMACChoose (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (D × TLS13BindMACState G R Sig St₁) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
  let (_, st₁) ← M.phase1 pk ch
  let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
  let tCV_S : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
  let sig ← S.sigSign sk (S.cvSignMsg tCV_S)
  let tFin_S : TLS13FinTranscript G R Aux Sig := ⟨tCV_S, sig⟩
  return (S.finHash tFin_S, ⟨ch, sh, sig, st₁⟩)

/-- **One-time `Finished` MAC reduction (guess stage)**: completes `flightS` with the oracle tag
`fin`, runs `M.phase2`, and outputs `(S.finHash tFin_C, flightC.finished)`. -/
@[expose] def tls13BindToMACGuess (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (st : TLS13BindMACState G R Sig St₁) (fin : K) : ProbComp (D × K) := do
  let flightS : TLS13ServerFlight G R Aux Sig K :=
    ⟨st.sh, S.serverEE, S.serverCert, st.sig, fin⟩
  let (flightC, _) ← M.phase2 st.st₁ flightS
  let tCV_C : TLS13CVTranscript G R Aux := ⟨st.ch, flightC.sh, flightC.ee, flightC.cert⟩
  let tFin_C : TLS13FinTranscript G R Aux Sig := ⟨tCV_C, flightC.certVerify⟩
  return (S.finHash tFin_C, flightC.finished)

end SecurityDefs

/-! ### 4. Proof helpers and headline security theorems -/

section SecurityProofs

open scoped ENNReal

/-- Output record of `tls13Prefix`. -/
private structure TLS13PrefixOut (G : Type) (q : ℕ) (R Aux Sig K PK SK St₂ : Type) where
  pk : PK
  sk : SK
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R
  ch : TLS13ClientHello G R
  tS : TLS13FullTranscript G R Aux Sig K
  flightC : TLS13ServerFlight G R Aux Sig K
  st₂ : St₂

/-- Client pre-`CertificateVerify` transcript extracted from a prefix run. -/
private def TLS13PrefixOut.tCV_C {G R Aux Sig K PK SK St₂ : Type} {q : ℕ}
    (o : TLS13PrefixOut G q R Aux Sig K PK SK St₂) : TLS13CVTranscript G R Aux :=
  ⟨o.ch, o.flightC.sh, o.flightC.ee, o.flightC.cert⟩

/-- Client pre-`Finished` transcript extracted from a prefix run. -/
private def TLS13PrefixOut.tFin_C {G R Aux Sig K PK SK St₂ : Type} {q : ℕ}
    (o : TLS13PrefixOut G q R Aux Sig K PK SK St₂) : TLS13FinTranscript G R Aux Sig :=
  ⟨o.tCV_C, o.flightC.certVerify⟩

/-- Signature-forgery indicator on a prefix run: `CertificateVerify` verifies on a fresh msg. -/
private def TLS13PrefixOut.sigForged {G R Aux K D PK SK Sig St₂ : Type} {q : ℕ}
    (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (o : TLS13PrefixOut G q R Aux Sig K PK SK St₂) : Bool :=
  S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
    decide (S.cvSignMsg o.tCV_C ≠ S.cvSignMsg o.tS.fin.cv)

/-- Transcript-binding hash-collision indicator on a prefix run (`T_cv` or `T_fin`). -/
private def TLS13PrefixOut.bindCollision {G R Aux K D PK SK Sig St₂ : Type} {q : ℕ}
    [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq D]
    (S : TLS13Scheme G q R Aux K D PK SK Sig)
    (o : TLS13PrefixOut G q R Aux Sig K PK SK St₂) : Bool :=
  if o.tCV_C ≠ o.tS.fin.cv then
    decide (S.wire.encodeCVTranscript o.tCV_C ≠ S.wire.encodeCVTranscript o.tS.fin.cv ∧
      S.cvHash o.tCV_C = S.cvHash o.tS.fin.cv)
  else
    decide (S.wire.encodeFinTranscript o.tFin_C ≠ S.wire.encodeFinTranscript o.tS.fin ∧
      S.finHash o.tFin_C = S.finHash o.tS.fin)

variable {G R Aux K D PK SK Sig St₁ St₂ : Type}
  {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig]
  (S : TLS13Scheme G q R Aux K D PK SK Sig)

/-- Prefix execution of an active MITM up through `phase2` using exponent sampler `sampleExp`. -/
private noncomputable def tls13Prefix (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp (TLS13PrefixOut G q R Aux Sig K PK SK St₂) := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let ch := S.clientInit rC x
  let (ch', st₁) ← M.phase1 pk ch
  let (flightS, tS, _) ← S.serverRespond sk rS y ch'
  let (flightC, st₂) ← M.phase2 st₁ flightS
  return ⟨pk, sk, x, y, rC, rS, ch, tS, flightC, st₂⟩

/-- Shared matched-transcript experiment with exponent sampler `sampleExp` and independent uniform
`(sHTS, dHS)`. -/
private noncomputable def tls13UniformHsStage (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) : Experiment := do
  let (pk, sk) ← S.sigKeyGen
  let x ← sampleExp
  let y ← sampleExp
  let rC ← $ᵗ R
  let rS ← $ᵗ R
  let sHTS ← $ᵗ K
  let dHS ← $ᵗ K
  tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g)
    (S.deriveFinishedKey sHTS) dHS

omit [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D]
  [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
/-- Replacing two exact `$ᵗ ZMod q` exponent draws by `sampleExp` moves `tls13Prefix` by at most
`2 * δ` in `CloseTo`. -/
private theorem closeTo_tls13Prefix [Fintype R] [Nonempty R]
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    CloseTo (ProbComp.eval (tls13Prefix S ($ᵗ ZMod q) M))
      (ProbComp.eval (tls13Prefix S sampleExp M)) ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  simp only [tls13Prefix, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine CloseTo.bind_right _ fun _ _ => ?_
  simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Fintype R] [Nonempty R]
  [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
/-- Congruence for binding on `tls13RunMatchedInput` when only `dHS` and the continuation differ. -/
private theorem bind_tls13RunMatchedInput_congr {α : Type}
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) (pk : PK) (sk : SK) (rC rS : R)
    (X Y : G) (fk d₁ d₂ : K) (f₁ f₂ : Option (TLS13MatchedInput G R Aux Sig K SK St₂) → PMF α)
    (hnone : f₁ none = f₂ none)
    (hsome : ∀ st₂ sk tS tC sigOk fk,
      f₁ (some ⟨st₂, sk, tS, tC, sigOk, fk, d₁⟩) = f₂ (some ⟨st₂, sk, tS, tC, sigOk, fk, d₂⟩)) :
    (ProbComp.eval (tls13RunMatchedInput S M pk sk rC rS X Y fk d₁)).bind f₁ =
      (ProbComp.eval (tls13RunMatchedInput S M pk sk rC rS X Y fk d₂)).bind f₂ := by
  simp only [tls13RunMatchedInput, ProbComp.eval_bind, pmf_norm]
  peel_binds p₁
  split_ifs
  · simpa only [ProbComp.eval_pure, PMF.pure_bind] using hnone
  · simp only [ProbComp.eval_bind, pmf_norm]
    peel_binds sig p₂
    split_ifs
    · simpa only [ProbComp.eval_pure, PMF.pure_bind] using hnone
    · simpa only [ProbComp.eval_pure, PMF.pure_bind] using hsome _ _ _ _ _ _

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Fintype R] [Nonempty R]
  [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
/-- Congruence for `tls13RunMatchedStage` when only `dHS` and the continuation differ. -/
private theorem eval_tls13RunMatchedStage_congr
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont₁ cont₂ : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (pk : PK) (sk : SK) (rC rS : R) (X Y : G) (fk d₁ d₂ : K)
    (hcont : ∀ st₂ sk tS tC sigOk fk,
      ProbComp.eval (cont₁ ⟨st₂, sk, tS, tC, sigOk, fk, d₁⟩) =
      ProbComp.eval (cont₂ ⟨st₂, sk, tS, tC, sigOk, fk, d₂⟩)) :
    ProbComp.eval (tls13RunMatchedStage S M cont₁ pk sk rC rS X Y fk d₁) =
      ProbComp.eval (tls13RunMatchedStage S M cont₂ pk sk rC rS X Y fk d₂) := by
  simp only [tls13RunMatchedStage, ProbComp.eval_bind]
  exact bind_tls13RunMatchedInput_congr S M pk sk rC rS X Y fk d₁ d₂ _ _ rfl hcont

omit [NeZero q] [Fintype G] [DecidableEq K] [Fintype D] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
/-- When `cont` ignores `derivedHandshakeSecret`, the uniform `dHS` draw in `tls13UniformHsStage`
drops out and `dHS` can be replaced by `S.earlySecret`. -/
private theorem eval_tls13UniformHsStage_drop_dHS (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (hign : ∀ st₂ sk tS tC sigOk fk d,
      ProbComp.eval (cont ⟨st₂, sk, tS, tC, sigOk, fk, d⟩) =
      ProbComp.eval (cont ⟨st₂, sk, tS, tC, sigOk, fk, S.earlySecret⟩)) :
    ProbComp.eval (tls13UniformHsStage S sampleExp M cont) =
      ProbComp.eval (do
        let (pk, sk) ← S.sigKeyGen
        let x ← sampleExp
        let y ← sampleExp
        let rC ← $ᵗ R
        let rS ← $ᵗ R
        let sHTS ← $ᵗ K
        tls13RunMatchedStage S M cont pk sk rC rS (x • S.g) (y • S.g)
          (S.deriveFinishedKey sHTS) S.earlySecret) := by
  simp only [tls13UniformHsStage, ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds keys x y rC rS sHTS
  exact (congrArg (PMF.bind (PMF.uniformOfFintype K)) (funext fun dHS =>
    eval_tls13RunMatchedStage_congr S M cont cont _ _ _ _ _ _ _ dHS S.earlySecret
      fun _ _ _ _ _ _ => hign _ _ _ _ _ _ dHS)).trans (PMF.bind_const _ _)

omit [NeZero q] [Fintype G] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq G]
  [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] in
/-- Evaluating `forgeExperiment` on `tls13ToSigForger` couples directly with `tls13Prefix`. -/
private theorem eval_forgeExperiment_tls13ToSigForger (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    ProbComp.eval (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
      (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S sampleExp M)) =
    (ProbComp.eval (tls13Prefix S sampleExp M)).bind fun o => PMF.pure (o.sigForged S) := by
  simp only [forgeExperiment, tls13ToSigForger, tls13Prefix, serverRespond,
    TLS13PrefixOut.sigForged, TLS13PrefixOut.tCV_C, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState, ProbOracleComp.logOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, Signer.oneTime_nil,
    Signer.ofSign_apply, freshMessage, List.nil_append, List.map_cons, List.map_nil,
    List.mem_singleton, pmf_norm]
  rfl

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Fintype R] [Nonempty R]
  [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
/-- Distinct `CertificateVerify` transcripts either collide under `cvHash` (hence on distinct
wire encodings) or produce distinct domain-separated signature inputs. -/
private theorem badCV_dichotomy {tCV_C tCV_S : TLS13CVTranscript G R Aux} (hne : tCV_C ≠ tCV_S) :
    (S.wire.encodeCVTranscript tCV_C ≠ S.wire.encodeCVTranscript tCV_S ∧
      S.cvHash tCV_C = S.cvHash tCV_S) ∨
    S.cvSignMsg tCV_C ≠ S.cvSignMsg tCV_S := by
  by_cases hh : S.cvHash tCV_C = S.cvHash tCV_S
  · exact Or.inl ⟨fun he => hne (S.wire.encodeCVTranscript_injective he), hh⟩
  · exact Or.inr fun hm => hh (S.digestBytes_injective (certVerifyInput_injective hm))

omit [Fintype G] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig] in
/-- Probability that `M` causes client `CertificateVerify` to succeed on `tCV_C ≠ tCV_S` under
exact uniform exponents is bounded by 1-time signature EUF-CMA forgery and `T_cv` hash collision
under `sampleExp`, plus `2 * δ`. -/
private theorem badCV_succProbability_le (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    Game.succProbability ((ProbComp.eval (tls13Prefix S ($ᵗ ZMod q) M)).bind fun o =>
      PMF.pure (S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
        decide (o.tCV_C ≠ o.tS.fin.cv))) ≤
    Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S sampleExp M)) +
    Experiment.succProbability (tls13CollisionExperiment S (tls13ToCVCRHF S sampleExp M)) +
    2 * δ := by
  have hcrhf : ProbComp.eval (tls13CollisionExperiment S (tls13ToCVCRHF S sampleExp M)) =
      (ProbComp.eval (tls13Prefix S sampleExp M)).bind fun o =>
        PMF.pure (decide (S.wire.encodeCVTranscript o.tCV_C ≠
          S.wire.encodeCVTranscript o.tS.fin.cv ∧ S.cvHash o.tCV_C = S.cvHash o.tS.fin.cv)) := by
    simp only [tls13CollisionExperiment, tls13ToCVCRHF, tls13Prefix, TLS13PrefixOut.tCV_C,
      TLS13Scheme.cvHash, pmf_norm]
    rfl
  refine (Game.succProbability_le_add_of_advantage_le
    (Game.advantage_bind_le_of_closeTo (closeTo_tls13Prefix S sampleExp hExp M) _)).trans
    (add_le_add ?_ le_rfl)
  rw [Experiment.succProbability, Experiment.succProbability,
    eval_forgeExperiment_tls13ToSigForger, hcrhf]
  refine Game.succProbability_bind_pure_le_add _ fun o _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases S.badCV_dichotomy h.2 with hcol | hmsg
  · exact Or.inr (decide_eq_true hcol)
  · exact Or.inl (by simp [TLS13PrefixOut.sigForged, h.1, hmsg])

omit [DecidableEq K] [DecidableEq Sig] [Inhabited Sig] in
/-- Shared 3-hop transition from matched real DH (`ddhRealExperiment`) to independent uniform
`(sHTS, dHS)` under `sampleExp` via DDH + HKDF-Extract + HKDF-Expand, incurring at most `2 * δ`. -/
private theorem matchedReal_to_uniformHs_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M cont)))
      (ProbComp.eval (tls13UniformHsStage S sampleExp M cont)) ≤
    ddhAdvantage q S.g (tls13ToDDH S M cont) +
    KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
      (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
      (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S sampleExp M cont k)) +
    PRF.advantage (fun k p => S.expand k p.1 p.2) (tls13ToHsExpandPRF S sampleExp M cont) +
    2 * δ := by
  have hHop1 : Game.advantage (ProbComp.eval (ddhRandomExperiment q S.g (tls13ToDDH S M cont)))
      (KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ()) (S.extractDH S.derivedEarly)
        (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S sampleExp M cont k))) ≤ 2 * δ := by
    have hL : ProbComp.eval (ddhRandomExperiment q S.g (tls13ToDDH S M cont)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun x => (PMF.uniformOfFintype (ZMod q)).bind fun y =>
          (PMF.uniformOfFintype G).bind fun z =>
            ProbComp.eval (tls13ToDDH S M cont (x • S.g) (y • S.g) z) := by
      simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
      peel_binds x y
      exact uniformOfFintype_bind_smul hg fun z =>
        ProbComp.eval (tls13ToDDH S M cont (x • S.g) (y • S.g) z)
    have hR : KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ())
          (S.extractDH S.derivedEarly)
          (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S sampleExp M cont k)) =
        (ProbComp.eval sampleExp).bind fun x => (ProbComp.eval sampleExp).bind fun y =>
          (PMF.uniformOfFintype G).bind fun z =>
            ProbComp.eval (tls13ToDDH S M cont (x • S.g) (y • S.g) z) := by
      simp only [KeyDerivation.realOutput, tls13ToHsExtractKDF, tls13ToDDH, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      pmf_swap
    rw [hL, hR]
    exact Game.closeTo_iff_advantage_le.mp <| by
      simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _
  have hHop2 : KeyDerivation.idealOutput (PMF.uniformOfFintype G) (fun _ => ())
        (PMF.uniformOfFintype K)
        (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S sampleExp M cont k)) =
      ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
        (tls13ToHsExpandPRF S sampleExp M cont)) := by
    simp only [KeyDerivation.idealOutput, PMF.bind_const, tls13ToHsExtractKDF,
      PRF.realExperiment, tls13ToHsExpandPRF, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, pmf_norm]
  have hHop3 : ProbComp.eval (PRF.idealExperiment (tls13ToHsExpandPRF S sampleExp M cont)) =
      ProbComp.eval (tls13UniformHsStage S sampleExp M cont) := by
    simp only [PRF.idealExperiment, tls13ToHsExpandPRF, tls13UniformHsStage, ProbComp.eval_bind,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
    pmf_swap with pk x y rC rS
    exact PRF.eval_ideal_two _ _ (by rintro ⟨⟩) fun sHTS dHS =>
      tls13RunMatchedStage S M cont pk.1 pk.2 rC rS (x • S.g) (y • S.g)
        (S.deriveFinishedKey sHTS) dHS
  rw [← hHop3]
  game_trans [ProbComp.eval (ddhRandomExperiment q S.g (tls13ToDDH S M cont)),
    KeyDerivation.realOutput (PMF.uniformOfFintype G) (fun _ => ()) (S.extractDH S.derivedEarly)
      (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S sampleExp M cont k)),
    ProbComp.eval (PRF.realExperiment (fun k p => S.expand k p.1 p.2)
      (tls13ToHsExpandPRF S sampleExp M cont))]
    using [le_rfl, hHop1, (by rw [← hHop2]), le_rfl]
  exact le_of_eq (by
    simp only [ddhAdvantage, Experiment.advantage, KeyDerivation.advantage, PRF.advantage]
    ac_rfl)

omit [Fintype G] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq Sig]
  [DecidableEq D] [Inhabited Sig] in
/-- Shared matched-transcript equivalence between `tls13Prefix` (under `$ᵗ ZMod q`) filtered by
`tCV_C = tCV_S` and `ddhRealExperiment` on `tls13ToDDH S M cont`. -/
private theorem matchedPrefix_eq_ddhReal
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂)
    (cont : TLS13MatchedInput G R Aux Sig K SK St₂ → Experiment)
    (body : TLS13PrefixOut G q R Aux Sig K PK SK St₂ → Game)
    (hmatch : ∀ pk sk (x y : ZMod q) (rC rS : R) (sig : Sig) (cvC : Sig) (finC : K) (st₂ : St₂),
      let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
      let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
      let hs := S.extractDH S.derivedEarly ((x * y) • S.g)
      let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
      let dHS := S.expand hs .derived S.emptyHash
      let fk := S.deriveFinishedKey sHTS
      let tCV : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
      let tFinS : TLS13FinTranscript G R Aux Sig := ⟨tCV, sig⟩
      let tS : TLS13FullTranscript G R Aux Sig K := ⟨tFinS, S.mac fk (S.finHash tFinS)⟩
      let tC : TLS13FullTranscript G R Aux Sig K := ⟨⟨tCV, cvC⟩, finC⟩
      let flightC : TLS13ServerFlight G R Aux Sig K := ⟨sh, S.serverEE, S.serverCert, cvC, finC⟩
      body ⟨pk, sk, x, y, rC, rS, ch, tS, flightC, st₂⟩ =
        ProbComp.eval (cont ⟨st₂, sk, tS, tC, S.sigVerify pk (S.cvSignMsg tCV) cvC, fk, dHS⟩)) :
    (ProbComp.eval (tls13Prefix S ($ᵗ ZMod q) M)).bind (fun o =>
      if decide (o.tCV_C = o.tS.fin.cv) then body o else PMF.pure false) =
    ProbComp.eval (ddhRealExperiment q S.g (tls13ToDDH S M cont)) := by
  simp only [tls13Prefix, serverRespond, ddhRealExperiment, tls13ToDDH, tls13RunMatchedStage,
    tls13RunMatchedInput, TLS13PrefixOut.tCV_C, clientInit, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  pmf_swap with x y keys rC rS
  peel_binds p₁
  rcases p₁ with ⟨ch', st₁⟩
  by_cases hch : ch' = ⟨rC, x • S.g⟩
  · subst hch
    have hdh : y • (x • S.g) = (x * y) • S.g := by rw [smul_smul, mul_comm]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdh, pmf_norm]
    peel_binds sig p₂
    rcases p₂ with ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩
    by_cases hcv : (⟨⟨rC, x • S.g⟩, shC, eeC, certC⟩ :
        TLS13CVTranscript G R Aux) = ⟨⟨rC, x • S.g⟩, ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩
    · simp only [TLS13CVTranscript.mk.injEq] at hcv
      obtain ⟨_, rfl, rfl, rfl⟩ := hcv
      simp only [decide_true, ↓reduceIte, not_true_eq_false, ProbComp.eval_pure, PMF.pure_bind]
      exact hmatch keys.1 keys.2 x y rC rS sig cvC finC st₂
    · simp [hcv, ProbComp.eval_pure, pmf_norm]
  · simp only [ne_eq, hch, not_false_eq_true, ↓reduceIte, ProbComp.eval_pure, pmf_norm]
    have hcvNe (p₂ : TLS13ServerFlight G R Aux Sig K × St₂) :
        (⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ : TLS13CVTranscript G R Aux) ≠
          ⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩ :=
      fun he => hch (congrArg TLS13CVTranscript.ch he).symm
    simp [hcvNe]

omit [NeZero q] [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D]
  [DecidableEq G] [DecidableEq R] [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D]
  [Inhabited Sig] in
/-- Normal form of `clientFinish` when a flight matches `(ch, sh, ee, cert)`. -/
private theorem clientFinish_on_matched (pk : PK) (x y : ZMod q) (rC rS : R) (cvC : Sig)
    (finC : K) :
    let ch : TLS13ClientHello G R := ⟨rC, x • S.g⟩
    let sh : TLS13ServerHello G R := ⟨rS, y • S.g⟩
    let hs := S.extractDH S.derivedEarly ((x * y) • S.g)
    let sHTS := S.expand hs .sHsTraffic (S.hsHash ch sh)
    let fk := S.deriveFinishedKey sHTS
    let tCV : TLS13CVTranscript G R Aux := ⟨ch, sh, S.serverEE, S.serverCert⟩
    let tFin : TLS13FinTranscript G R Aux Sig := ⟨tCV, cvC⟩
    let tFull : TLS13FullTranscript G R Aux Sig K := ⟨tFin, finC⟩
    S.clientFinish pk x ch ⟨sh, S.serverEE, S.serverCert, cvC, finC⟩ =
      if S.sigVerify pk (S.cvSignMsg tCV) cvC && decide (finC = S.mac fk (S.finHash tFin)) then
        some (tFull, S.deriveKeySchedule ((x * y) • S.g) (S.hsHash ch sh) (S.apHash tFull))
      else none := by
  have hdhC : x • (y • S.g) = (x * y) • S.g := by rw [smul_smul]
  simp only [clientFinish, deriveKeySchedule, hdhC]

omit [NeZero q] [Fintype G] [Fintype R] [Nonempty R] [Fintype D] [DecidableEq G] [DecidableEq R]
  [DecidableEq Aux] [DecidableEq Sig] [DecidableEq D] [Inhabited Sig] in
/-- Post-prefix forward-secrecy phase-3 game on `TLS13PrefixOut`. -/
private noncomputable def tls13FSFinish (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂)
    (ideal : Bool) (o : TLS13PrefixOut G q R Aux Sig K PK SK St₂) : Game :=
  ProbComp.eval <| match S.clientFinish o.pk o.x o.ch o.flightC with
    | none => A.phase3 o.st₂ o.sk none
    | some (_, ksC) => if ideal then $ᵗ K >>= fun kc => $ᵗ K >>= fun ks =>
        A.phase3 o.st₂ o.sk (some (kc, ks))
      else A.phase3 o.st₂ o.sk (some (ksC.clientAppTrafficSecret, ksC.serverAppTrafficSecret))

omit [DecidableEq Sig] in
/-- **Headline Theorem 1 (`tls13_forwardSecrecy_adv_le`) — Active Forward Secrecy of TLS 1.3
1-RTT**: even when the server's long-term signing key `sk` is revealed to `A` after the
handshake completes, `A`'s real-vs-random distinguishing advantage on the client application
traffic keys `(cATS, sATS)` is bounded in `ℝ≥0` by 1-time signature EUF-CMA, transcript-hash
collision resistance, DDH, HKDF-Extract KDF advantage, HKDF-Expand PRF advantage (with every
reduction drawing exponents via `sampleExp`), plus `6 * δ` statistical-distance transfer.
Setting `sampleExp = $ᵗ ZMod q` and `δ = 0` recovers the exact fixed-group bound; instantiating
`sampleExp` with `PrimeOrderGroupFamily.familySampleExp` yields a strict fair-coin PPT reduction on
any prime-order group. -/
theorem tls13_forwardSecrecy_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : TLS13FSAdversary G R Aux Sig K PK SK St₁ St₂) :
    Experiment.advantage (tls13FSExperiment S A false) (tls13FSExperiment S A true) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
          (tls13ToSigForger S sampleExp A.toTLS13Mitm)) +
      Experiment.succProbability
        (tls13CollisionExperiment S (tls13ToCVCRHF S sampleExp A.toTLS13Mitm)) +
      (ddhAdvantage q S.g (tls13ToDDH S A.toTLS13Mitm (tls13FSCont S A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval
           (tls13ToHsExtractKDF S sampleExp A.toTLS13Mitm (tls13FSCont S A) k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (tls13ToHsExpandPRF S sampleExp A.toTLS13Mitm (tls13FSCont S A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
         S.extractZero (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval (tls13FSToMsExtractKDF S sampleExp A k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2) (tls13FSToApExpandPRF S sampleExp A)) +
      (ddhAdvantage q S.g (tls13ToDDH S A.toTLS13Mitm (tls13FSIdealCont S A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
         (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
         (fun _ k => ProbComp.eval
           (tls13ToHsExtractKDF S sampleExp A.toTLS13Mitm (tls13FSIdealCont S A) k)) +
       PRF.advantage (fun k p => S.expand k p.1 p.2)
         (tls13ToHsExpandPRF S sampleExp A.toTLS13Mitm (tls13FSIdealCont S A))) +
      6 * δ := by
  have hMatched (ideal : Bool) := matchedPrefix_eq_ddhReal S A.toTLS13Mitm
    (if ideal then tls13FSIdealCont S A else tls13FSCont S A) (tls13FSFinish S A ideal)
    fun _ _ _ _ _ _ _ _ _ _ => by
      cases ideal <;> simp only [tls13FSFinish, tls13FSCont, tls13FSIdealCont, Bool.false_eq_true,
        ↓reduceIte, clientFinish_on_matched] <;> split_ifs <;> simp [deriveKeySchedule]
  have hEq (ideal : Bool) : ProbComp.eval (tls13FSExperiment S A ideal) =
      (ProbComp.eval (tls13Prefix S ($ᵗ ZMod q) A.toTLS13Mitm)).bind (tls13FSFinish S A ideal) := by
    simp only [tls13FSExperiment, tls13Prefix, tls13FSFinish, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
  rw [Experiment.advantage, hEq false, hEq true]
  refine (Game.advantage_bind_split_bad _
    (bad := fun o => S.sigVerify o.pk (S.cvSignMsg o.tCV_C) o.flightC.certVerify &&
      decide (o.tCV_C ≠ o.tS.fin.cv)) (good := fun o => decide (o.tCV_C = o.tS.fin.cv)) _ _
    fun o hbad hgood => by
      rw [decide_eq_true (of_decide_eq_false hgood), Bool.and_true, TLS13PrefixOut.tCV_C] at hbad
      simp [tls13FSFinish, clientFinish, hbad]).trans ?_
  simp only [hMatched, Bool.false_eq_true, ↓reduceIte]
  rw [show ∀ a b c d₁ d₂ e : ℝ≥0, a + b + c + (d₁ + d₂) + e + 6 * δ =
      (a + b + 2 * δ) + ((c + 2 * δ) + d₁ + d₂ + (e + 2 * δ)) from fun _ _ _ _ _ _ => by ring]
  refine add_le_add (badCV_succProbability_le S sampleExp hExp A.toTLS13Mitm) ?_
  game_trans [_,
    KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ()) (PMF.uniformOfFintype K)
      (fun _ ms => ProbComp.eval (tls13FSToMsExtractKDF S sampleExp A ms)),
    ProbComp.eval (PRF.idealExperiment (tls13FSToApExpandPRF S sampleExp A))]
    using [matchedReal_to_uniformHs_adv_le S hg sampleExp hExp A.toTLS13Mitm (tls13FSCont S A),
      _, _, _]
  · refine (congrArg (fun g => Game.advantage g _) ?_).trans_le
      (le_rfl : KeyDerivation.advantage _ (fun _ => ()) S.extractZero _ _ ≤ _)
    simp only [tls13UniformHsStage, KeyDerivation.realOutput, tls13FSToMsExtractKDF,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    pmf_hoist (occ := 2) (PMF.uniformOfFintype K)
    peel_binds dHS _ _ _ _ _ _
    exact eval_tls13RunMatchedStage_congr S _ _ _ _ _ _ _ _ _ _ dHS _ fun _ _ _ _ _ _ => rfl
  · refine (congrArg (fun g => Game.advantage g _) ?_).trans_le
      (le_rfl : PRF.advantage (fun k p => S.expand k p.1 p.2) _ ≤ _)
    simp only [KeyDerivation.idealOutput, PMF.bind_const, tls13FSToMsExtractKDF,
      tls13RunMatchedStage, PRF.realExperiment, tls13FSToApExpandPRF, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample, pmf_norm]
    pmf_swap with ms keys x y rC rS sHTS
    peel_binds mOpt
    cases mOpt <;> dsimp only
    · simp [ProbOracleComp.run_pure, pmf_norm]
    · split_ifs <;> simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_query, pmf_norm]
  · refine (congrArg (fun g => Game.advantage g _) ?_).trans_le
      (Game.advantage_comm _ _ ▸ matchedReal_to_uniformHs_adv_le S hg sampleExp hExp _ _)
    rw [eval_tls13UniformHsStage_drop_dHS S sampleExp _ _ fun _ _ _ _ _ _ _ => rfl]
    simp only [PRF.idealExperiment, tls13FSToApExpandPRF, tls13RunMatchedStage, tls13FSIdealCont,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm]
    pmf_swap with keys x y rC rS sHTS
    rw [PMF.bind_comm]
    peel_binds mOpt
    cases mOpt <;> dsimp only
    · simp [ProbOracleComp.run_pure, pmf_norm, PMF.bind_const]
    · split_ifs <;> simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
      · exact PRF.eval_ideal_two _ _ (by rintro ⟨⟩) fun c s => A.phase3 _ _ (some (c, s))
      · exact PMF.bind_const _ _
  · exact le_rfl

omit [NeZero q] [Fintype G] [Fintype D] [DecidableEq Sig] [Inhabited Sig] in
/-- Ideal-key finished-MAC stage reduction: once `fk` is uniform in `K`, the probability that
`tls13BindToFkKDF` succeeds is bounded by the 1-time `Finished`-MAC forgery experiment. -/
private theorem tls13Bind_fkIdeal_le_macForge (sampleExp : ProbComp (ZMod q))
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    Game.succProbability (KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (tls13BindToFkKDF S sampleExp M fk))) ≤
    Experiment.succProbability
      (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (tls13BindToMACChoose S sampleExp M) (tls13BindToMACGuess S M)) := by
  simp only [Experiment.succProbability, KeyDerivation.idealOutput, PMF.bind_const,
    tls13BindToFkKDF, tls13RunMatchedStage, tls13RunMatchedInput, tls13BindCont,
    oneTimeForgeExperiment, tls13BindToMACChoose, tls13BindToMACGuess, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
  split_ifs
  · simp [Game.succProbability, ProbComp.eval_pure]
  · simp only [ProbComp.eval_bind, pmf_norm]
    repeat refine Game.succProbability_bind_mono_on_support _ fun _ _ => ?_
    split_ifs
    · simp [Game.succProbability, ProbComp.eval_pure]
    · simp only [Game.succProbability, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_apply,
        freshPair, List.mem_singleton, Prod.mk.injEq, Bool.true_eq, Bool.and_eq_true,
        decide_eq_true_eq]
      split_ifs <;> simp_all

omit [Fintype G] [Fintype K] [Nonempty K] [Fintype D] in
/-- Pointwise 3-way split of `tls13TranscriptBindingExperiment` into 1-time signature forgery,
`T_cv`/`T_fin` hash collision (both under `sampleExp`, incurring `2 * δ`), and matched-`T_cv`
distinct-`thFin` `Finished`-MAC acceptance. -/
private theorem tls13Bind_pointSplit (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13TranscriptBindingExperiment S M) ≤
    (Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S sampleExp M)) +
     Experiment.succProbability (tls13CollisionExperiment S (tls13ToBindCRHF S sampleExp M)) +
     2 * δ) +
    Experiment.succProbability (ddhRealExperiment q S.g (tls13ToDDH S M (tls13BindCont S))) := by
  have hBindEq : ProbComp.eval (tls13TranscriptBindingExperiment S M) =
      (ProbComp.eval (tls13Prefix S ($ᵗ ZMod q) M)).bind fun o =>
        PMF.pure (match S.clientFinish o.pk o.x o.ch o.flightC with
          | none => false | some (tC, _) => decide (tC ≠ o.tS)) := by
    simp only [tls13TranscriptBindingExperiment, tls13Prefix, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
    peel_binds _ _ _ _ _ _ _ _
    cases S.clientFinish _ _ _ _ <;> simp [pmf_norm]
  have hCRHFEq : ProbComp.eval (tls13CollisionExperiment S (tls13ToBindCRHF S sampleExp M)) =
      (ProbComp.eval (tls13Prefix S sampleExp M)).bind fun o => PMF.pure (o.bindCollision S) := by
    simp only [tls13CollisionExperiment, tls13ToBindCRHF, tls13Prefix, clientInit,
      TLS13PrefixOut.bindCollision, TLS13PrefixOut.tCV_C, TLS13PrefixOut.tFin_C,
      TLS13Scheme.cvHash, TLS13Scheme.finHash, pmf_norm]
    peel_binds k x y rC rS p₁ sr p₂
    by_cases h : (⟨⟨rC, x • S.g⟩, p₂.1.sh, p₂.1.ee, p₂.1.cert⟩ : TLS13CVTranscript G R Aux) =
        sr.2.1.fin.cv <;>
      simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        pmf_norm]
    exact congrArg PMF.pure (by grind)
  have hMatchedBindEq := matchedPrefix_eq_ddhReal S M (tls13BindCont S)
    (fun o => PMF.pure (match S.clientFinish o.pk o.x o.ch o.flightC with
      | none => false | some _ => decide (S.finHash o.tFin_C ≠ S.finHash o.tS.fin)))
    fun pk sk x y rC rS sig cvC finC st₂ => by
      simp only [tls13BindCont, TLS13PrefixOut.tFin_C, TLS13PrefixOut.tCV_C,
        clientFinish_on_matched, ProbComp.eval_pure]
      cases S.sigVerify pk _ cvC <;> cases decide (finC = S.mac _ _) <;>
        simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte]
      exact congrArg PMF.pure (by grind)
  simp only [Experiment.succProbability, hBindEq, eval_forgeExperiment_tls13ToSigForger, hCRHFEq,
    ← hMatchedBindEq, ← apply_ite PMF.pure]
  let g12 (o : TLS13PrefixOut G q R Aux Sig K PK SK St₂) := o.sigForged S || o.bindCollision S
  refine (Game.succProbability_bind_pure_le_add _ (g₁ := g12) ?_).trans
    (add_le_add ((Game.succProbability_le_add_of_advantage_le
      (Game.advantage_bind_le_of_closeTo (closeTo_tls13Prefix S sampleExp hExp M)
        fun o => PMF.pure (g12 o))).trans
      (add_le_add (Game.succProbability_bind_pure_le_add _ (f := g12) fun _ _ h =>
        (Bool.or_eq_true _ _).mp h) le_rfl)) le_rfl)
  intro o ho htrue
  unfold tls13Prefix at ho
  supp_cases ho with ⟨keys, _, x, y, rC, rS, ⟨ch', st₁⟩, _, sr, hsr,
    ⟨⟨shC, eeC, certC, cvC, finC⟩, st₂⟩, _, rfl⟩
  unfold serverRespond at hsr
  supp_cases hsr with ⟨sig, _, rfl⟩
  dsimp only [TLS13PrefixOut.tCV_C, TLS13PrefixOut.tFin_C, clientFinish] at htrue ⊢
  split_ifs at htrue with hok
  obtain ⟨hsig, hfinC⟩ := Bool.and_eq_true _ _ |>.mp hok
  by_cases hcv : (⟨S.clientInit rC x, shC, eeC, certC⟩ : TLS13CVTranscript G R Aux) =
      ⟨ch', ⟨rS, y • S.g⟩, S.serverEE, S.serverCert⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := TLS13CVTranscript.mk.inj hcv
    rcases S.tls13_transcriptBinding_dichotomy
        (by simpa only [deriveKeySchedule, clientInit, smul_smul, mul_comm x y] using
          of_decide_eq_true hfinC)
        rfl (of_decide_eq_true htrue) with hcol | ⟨hh, _⟩
    · exact Or.inl (by simp [g12, TLS13PrefixOut.bindCollision, TLS13PrefixOut.tCV_C,
        TLS13PrefixOut.tFin_C, hcol.1, hcol.2, TLS13Scheme.finHash])
    · exact Or.inr (by simp [hok, hh])
  · rcases S.badCV_dichotomy hcv with hcol | hmsg
    · exact Or.inl (by simp [g12, TLS13PrefixOut.bindCollision, TLS13PrefixOut.tCV_C, hcv, hcol])
    · exact Or.inl (by simp [g12, TLS13PrefixOut.sigForged, TLS13PrefixOut.tCV_C, hsig, hmsg])

/-- **Headline Theorem 2 (`tls13_transcriptBinding_adv_le`) — Active Transcript Binding of
TLS 1.3 1-RTT**: any active MITM `M` causing the honest client to accept on a full transcript
distinct from the honest server's yields an explicit transcript-hash collision, 1-time
signature forgery, DDH/KDF/PRF distinguisher, or 1-time `Finished` MAC forgery (with every
reduction drawing exponents via `sampleExp`), plus `4 * δ` statistical-distance transfer. -/
theorem tls13_transcriptBinding_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (M : TLS13Mitm G R Aux Sig K PK St₁ St₂) :
    Experiment.succProbability (tls13TranscriptBindingExperiment S M) ≤
      Experiment.succProbability
        (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
          (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (tls13ToSigForger S sampleExp M)) +
      Experiment.succProbability (tls13CollisionExperiment S (tls13ToBindCRHF S sampleExp M)) +
      ddhAdvantage q S.g (tls13ToDDH S M (tls13BindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype G) (fun _ => ())
        (S.extractDH S.derivedEarly) (PMF.uniformOfFintype K)
        (fun _ k => ProbComp.eval (tls13ToHsExtractKDF S sampleExp M (tls13BindCont S) k)) +
      PRF.advantage (fun k p => S.expand k p.1 p.2)
        (tls13ToHsExpandPRF S sampleExp M (tls13BindCont S)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
        S.deriveFinishedKey (PMF.uniformOfFintype K)
        (fun _ fk => ProbComp.eval (tls13BindToFkKDF S sampleExp M fk)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
          (fun fk d tag => decide (tag = S.mac fk d))
          (tls13BindToMACChoose S sampleExp M) (tls13BindToMACGuess S M)) +
      4 * δ := by
  let gFkReal := KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ())
    S.deriveFinishedKey
    (fun _ fk => ProbComp.eval (tls13BindToFkKDF S sampleExp M fk))
  let gFkIdeal := KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
    (PMF.uniformOfFintype K) (fun _ fk => ProbComp.eval (tls13BindToFkKDF S sampleExp M fk))
  have hFkReal : ProbComp.eval (tls13UniformHsStage S sampleExp M (tls13BindCont S)) = gFkReal := by
    rw [eval_tls13UniformHsStage_drop_dHS S sampleExp M _ fun _ _ _ _ _ _ _ => rfl]
    simp only [gFkReal, KeyDerivation.realOutput, tls13BindToFkKDF, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    pmf_swap
  rw [show ∀ a b c d e f g : ℝ≥0, a + b + c + d + e + f + g + 4 * δ =
      (a + b + 2 * δ) + (g + ((c + d + e + 2 * δ) + f)) from fun _ _ _ _ _ _ _ => by ring]
  refine (tls13Bind_pointSplit S sampleExp hExp M).trans (add_le_add le_rfl ?_)
  refine (Game.succProbability_le_add_of_advantage_le (g₁ := gFkIdeal) ?_).trans
    (add_le_add (tls13Bind_fkIdeal_le_macForge S sampleExp M) le_rfl)
  game_trans [gFkReal]
    using [hFkReal ▸ matchedReal_to_uniformHs_adv_le S hg sampleExp hExp M (tls13BindCont S),
      le_rfl]
  exact le_of_eq (by simp only [gFkReal, gFkIdeal, KeyDerivation.advantage])

end SecurityProofs

end TLS13Scheme

/-! ### 5. Concrete finite non-vacuity witness (`G = ZMod 7`) -/

private def zmod7Byte (x : ZMod 7) : Byte := ⟨x.val, lt_trans x.val_lt (by decide)⟩

private theorem zmod7Byte_injective : Function.Injective zmod7Byte := fun _ _ h =>
  ZMod.val_injective 7 (Fin.mk.inj h)

private def tls13ZMod7Scheme :
    TLS13Scheme (ZMod 7) 7 (ZMod 7) Unit (ZMod 7) (ZMod 7) Unit Unit (ZMod 7) where
  g := 1
  earlySecret := 0
  emptyHash := 0
  extractDH _ z := z
  extractZero k := k
  deriveFinishedKey k := k + 4
  expand k l d := k + d + match l with
    | .derived => 1 | .cHsTraffic => 2 | .sHsTraffic => 3
    | .cApTraffic => 5 | .sApTraffic => 6
  hash bs := (bs.length : ZMod 7)
  digestBytes d := [zmod7Byte d]
  digestBytes_injective _ _ h := zmod7Byte_injective (List.cons.inj h).1
  mac fk d := fk + d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure (m.length : ZMod 7)
  sigVerify _ m σ := decide (σ = (m.length : ZMod 7))
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch => [zmod7Byte ch.clientRandom, zmod7Byte ch.ephemeralShare]
      encodeSH := fun sh => [zmod7Byte sh.serverRandom, zmod7Byte sh.ephemeralShare]
      encodeAux := fun _ => []
      encodeSig := fun s => [zmod7Byte s]
      encodeTag := fun k => [zmod7Byte k]
      encodeCH_injective := fun a b h => by
        cases a
        cases b
        simp only [List.cons.injEq, and_true] at h
        exact congrArg₂ TLS13ClientHello.mk (zmod7Byte_injective h.1) (zmod7Byte_injective h.2)
      encodeSH_injective := fun a b h => by
        cases a
        cases b
        simp only [List.cons.injEq, and_true] at h
        exact congrArg₂ TLS13ServerHello.mk (zmod7Byte_injective h.1) (zmod7Byte_injective h.2)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun _ _ h => zmod7Byte_injective (List.cons.inj h).1
      encodeTag_injective := fun _ _ h => zmod7Byte_injective (List.cons.inj h).1
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

/-- Concrete non-vacuity witness on prime-order `G = ZMod 7` (`g = 1`): verifies `SigCorrect`,
`tls13_honest_agreement`, distinct application traffic keys, and concrete instantiation of
`tls13_forwardSecrecy_adv_le` and `tls13_transcriptBinding_adv_le`. -/
private example :
    let S := tls13ZMod7Scheme
    let A : TLS13Scheme.TLS13FSAdversary (ZMod 7) (ZMod 7) Unit (ZMod 7) (ZMod 7)
        Unit Unit Unit Unit :=
      ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩, fun _ _ _ => pure false⟩
    S.SigCorrect ∧
      (∀ o ∈ (ProbComp.eval S.honestRun).support,
        o.clientOutput = some (o.serverTranscript, o.serverKeys) ∧
          o.serverKeys.clientAppTrafficSecret ≠ o.serverKeys.serverAppTrafficSecret) ∧
      (∃ bound : ℝ≥0,
        Experiment.advantage (S.tls13FSExperiment A false) (S.tls13FSExperiment A true) ≤ bound ∧
        Experiment.advantage (S.tls13FSExperiment A false) (S.tls13FSExperiment A true) = 0) ∧
      (∃ bound : ℝ≥0,
        Experiment.succProbability (S.tls13TranscriptBindingExperiment A.toTLS13Mitm) ≤ bound ∧
        Experiment.succProbability (S.tls13TranscriptBindingExperiment A.toTLS13Mitm) = 0) := by
  intro S A
  have hsig : S.SigCorrect := fun _ _ _ _ hσ => by
    simp only [S, tls13ZMod7Scheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
    subst hσ
    simp [S, tls13ZMod7Scheme]
  have hbi : Function.Bijective fun c : ZMod 7 => c • S.g :=
    ⟨fun _ _ h => by simpa [S, tls13ZMod7Scheme] using h,
     fun y => ⟨y, by simp [S, tls13ZMod7Scheme]⟩⟩
  have hUnif : CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval ($ᵗ ZMod 7)) (0 : ℝ≥0) := by
    simpa only [ProbComp.eval_uniform, ENNReal.coe_zero] using
      CloseTo.refl (PMF.uniformOfFintype (ZMod 7))
  refine ⟨hsig, fun o ho => ?_, ⟨_, S.tls13_forwardSecrecy_adv_le hbi ($ᵗ ZMod 7) hUnif A, ?_⟩,
    ⟨_, S.tls13_transcriptBinding_adv_le hbi ($ᵗ ZMod 7) hUnif A.toTLS13Mitm, ?_⟩⟩
  · refine ⟨S.tls13_honest_agreement hsig o ho, ?_⟩
    unfold TLS13Scheme.honestRun at ho
    supp_cases ho with ⟨_, _, _, _, _, _, sr, hsr, rfl⟩
    unfold TLS13Scheme.serverRespond at hsr
    supp_cases hsr with ⟨_, _, rfl⟩
    exact fun hEq => absurd (add_left_cancel hEq : (5 : ZMod 7) = 6) (by decide)
  · have hconst (b : Bool) : ProbComp.eval (S.tls13FSExperiment A b) = PMF.pure false := by
      simp only [TLS13Scheme.tls13FSExperiment, ProbComp.eval_bind]
      repeat refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      cases S.clientFinish _ _ _ _ <;> cases b <;>
        simp only [A, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_const]
    rw [Experiment.advantage, hconst false, hconst true, Game.advantage_self]
  · have h0 : ProbComp.eval (S.tls13TranscriptBindingExperiment A.toTLS13Mitm) =
        (ProbComp.eval S.honestRun).bind fun o =>
          match o.clientOutput with
          | none => PMF.pure false
          | some (tC, _) => PMF.pure (decide (tC ≠ o.serverTranscript)) := by
      simp only [TLS13Scheme.tls13TranscriptBindingExperiment, TLS13Scheme.honestRun, A,
        ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
      peel_binds _ _ _ _ _ _
      cases S.clientFinish _ _ _ _ <;> rfl
    rw [Experiment.succProbability, h0]
    refine le_antisymm ((Game.succProbability_bind_mono_on_support (g := fun _ => PMF.pure false) _
      fun o ho => ?_).trans_eq (by simp [Game.succProbability])) zero_le
    rw [S.tls13_honest_agreement hsig o ho]
    simp [Game.succProbability]

end Cslib.Crypto.Protocols.Handshake
