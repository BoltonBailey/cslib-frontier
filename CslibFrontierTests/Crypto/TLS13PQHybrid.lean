/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.PPT.Dependent
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Primitives.ByteString.Bits
import CslibFrontier.Crypto.Primitives.Curves.P256
import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Asymptotic
import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Efficiency
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# TLS 1.3 PQ/T Hybrid KEX (RFC 9954 / RFC 10024) & RFC 9846 Selfie-Attack Tests

Kernel-checked (`decide +kernel` / `rfl`, zero `native_decide`) L1 test vectors and concrete
non-vacuity witnesses exercising all six modules under
`CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid`:

1. **L1 RFC 10024 / RFC 9954 wire framing & ordering**: exact group codepoints (`0x11EC`, `0x11EB`,
   `0x11ED`), exact hybrid share lengths (`1216`/`1120`/`64`, `1249`/`1153`/`64`,
   `1665`/`1665`/`80`), `encodeClientKeyShare`/`decodeClientKeyShare` and
   `encodeServerKeyShare`/`decodeServerKeyShare` round-trips and wrong-length rejection, RFC 8446
   §4.2.8 `encodeKeyShareEntry` `1..65535` length bounds (rejecting empty and 65536-byte shares),
   and `combineSharedSecret` PQ-first (`X25519MLKEM768`) vs Trad-first (`SecP256r1MLKEM768`)
   ordering.
2. **L1 SHA-256 TLS 1.3 hybrid key-schedule vectors**: exact RFC 8448 empty-transcript hash,
   early secret, and derived early secret, RFC 8446 §7.1 `encodeHkdfLabel` /
   `tls13DeriveSecretSHA256` empty-label and 32-byte digest checks, `tls13ExpandLabelSHA256`
   boundary checks (`L = 0` and `L = 8160` vs over-limit `L = 8161` and `L = 8224`),
   `tls13HybridKeyScheduleSHA256` rejection on empty/off-length shared secrets, cross-component
   boundary shifts, cross-group length confusion, and non-32-byte transcript hashes, plus full
   10-secret `tls13HybridKeyScheduleSHA256` vectors for `X25519MLKEM768` and `SecP256r1MLKEM768`,
   positive `SecP384r1MLKEM1024` (48-byte traditional secret) and non-empty PSK acceptance, and
   1-bit tamper checks on `ssPQ`, `ssTrad`, `thHs`, and `thAp`.
3. **L1 `CertificateVerify` role separation and custom identity-bound contexts**: RFC 8446 §4.4.3
   `roleCertVerifyInput` server compatibility and client/server separation, plus library-defined
   custom `encodeRoleBoundContext` and `encodeExternalPskContext` anti-reflection checks.
4. **L2 Selfie counterexample & uniform anti-reflection non-vacuity**: concrete `ZMod 16` scheme
   witnessing `selfieAttack_succeeds_prob_one = 1`, `selfieAttack_keySeparation_adv_eq = 15 / 16`,
   `selfieAttack_keySeparation_adv_ge_half`, distinct-transcript `fkS ≠ fkC` separation,
   `roleBoundPSK_selfieReflection_prob_zero_of_injOn = 0`, and `roleBoundPSK_selfie_prob_le`, plus
   a growing-parameter keyed `SelfieEncCtx` instantiation of all 7 uniform Selfie certificates with
   zero `ComputableInPolyTime.of_finite`.
5. **L3 Active `ZMod 7` hybrid KEX, SHA-256 `TLS13HybridScheme` bridge, `δ_pq > 0` KEM witnesses,
   and word-level asymptotic witnesses**: kernel-checked SHA-256 `TLS13HybridScheme` key-schedule
   bridge matching `tls13HybridKeyScheduleSHA256` (including RFC 8446 §4.4.4 empty-context
   `finished_key`), zero-error and faulty (`δ_pq = 1 / 2`) KEM agreement/security bounds and active
   MITM decapsulation-failure attack, plus `Asymptotic.lean` witnesses on NIST P-256 and constant
   256-bit PQ KEMs (with boundary refutations of the old coupled length assumptions).
6. **L4 Growing-parameter `schnorrGroups` uniform TLS 1.3, Noise XX, and TLS 1.3 PQ/T Hybrid
   efficiency & boundary witnesses**: instantiates `TLS13EncCtx`, `NoiseXXEncCtx`, and
   `TLS13HybridEncCtx` (including all 16 hybrid certificates and all 5 oracle reductions with
   unary-polynomial reply caps) with zero `ComputableInPolyTime.of_finite`, plus constant-group
   `¬ schnorrGroups.DDH`, exponential-output `¬ IsPPTOn`, and exact `1 / 2` distinguishing attacks
   on degenerate TLS 1.3 and Noise XX schemes.
-/

-- Test module: checks exported API and exports no fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake
  Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ## 1. L1 RFC 10024 / RFC 9954 Group Parameters & Key-Share Framing (kernel-checked) -/

theorem rfc10024_codepoints :
    HybridNamedGroup.x25519MLKEM768.codepointBytes = [0x11, 0xEC] ∧
    HybridNamedGroup.secP256r1MLKEM768.codepointBytes = [0x11, 0xEB] ∧
    HybridNamedGroup.secP384r1MLKEM1024.codepointBytes = [0x11, 0xED] := by
  decide +kernel

theorem rfc10024_lengths :
    HybridNamedGroup.x25519MLKEM768.clientShareLen = 1216 ∧
    HybridNamedGroup.x25519MLKEM768.serverShareLen = 1120 ∧
    HybridNamedGroup.x25519MLKEM768.combinedSsLen = 64 ∧
    HybridNamedGroup.secP256r1MLKEM768.clientShareLen = 1249 ∧
    HybridNamedGroup.secP256r1MLKEM768.serverShareLen = 1153 ∧
    HybridNamedGroup.secP256r1MLKEM768.combinedSsLen = 64 ∧
    HybridNamedGroup.secP384r1MLKEM1024.clientShareLen = 1665 ∧
    HybridNamedGroup.secP384r1MLKEM1024.serverShareLen = 1665 ∧
    HybridNamedGroup.secP384r1MLKEM1024.combinedSsLen = 80 := by
  decide +kernel

private def vecSsPQ : List Byte := List.replicate 32 0x11
private def vecSsTrad : List Byte := List.replicate 32 0x22
private def vecThHs : List Byte :=
  (List.range 32).map fun i => ⟨(i + 1) % 256, Nat.mod_lt _ (by decide)⟩
private def vecThAp : List Byte :=
  (List.range 32).map fun i => ⟨(i + 33) % 256, Nat.mod_lt _ (by decide)⟩

/-- `X25519MLKEM768` concatenates `ss_PQ ‖ ss_T`, while `SecP256r1MLKEM768` concatenates
`ss_T ‖ ss_PQ`. -/
theorem rfc10024_sharedSecret_order_distinction :
    combineSharedSecret .x25519MLKEM768 vecSsPQ vecSsTrad = vecSsPQ ++ vecSsTrad ∧
    combineSharedSecret .secP256r1MLKEM768 vecSsPQ vecSsTrad = vecSsTrad ++ vecSsPQ ∧
    combineSharedSecret .x25519MLKEM768 vecSsPQ vecSsTrad ≠
      combineSharedSecret .secP256r1MLKEM768 vecSsPQ vecSsTrad := by
  decide +kernel

/-- Wrong-length hybrid key shares are rejected by `decodeClientKeyShare` and
`decodeServerKeyShare`. -/
theorem rfc10024_keyShare_reject_bad_len :
    decodeClientKeyShare .x25519MLKEM768 [0x01, 0x02] = none ∧
    decodeServerKeyShare .secP256r1MLKEM768 [0x01, 0x02] = none := by
  decide +kernel

/-- Concrete RFC 10024 §4.1-4.2 `encodeClientKeyShare`/`decodeClientKeyShare` and
`encodeServerKeyShare`/`decodeServerKeyShare` round-trip, concatenation-order (PQ-first for
`X25519MLKEM768` vs Trad-first for `SecP256r1MLKEM768` and `SecP384r1MLKEM1024`), and cross-group
rejection checks. -/
theorem rfc10024_keyShare_roundtrip_and_order :
    let cX : HybridClientKeyShare := ⟨List.replicate 1184 0x11, List.replicate 32 0x22⟩
    let sX : HybridServerKeyShare := ⟨List.replicate 1088 0x33, List.replicate 32 0x22⟩
    let cP256 : HybridClientKeyShare := ⟨List.replicate 1184 0x11, List.replicate 65 0x22⟩
    let sP256 : HybridServerKeyShare := ⟨List.replicate 1088 0x33, List.replicate 65 0x22⟩
    let cP384 : HybridClientKeyShare := ⟨List.replicate 1568 0x11, List.replicate 97 0x22⟩
    let sP384 : HybridServerKeyShare := ⟨List.replicate 1568 0x33, List.replicate 97 0x22⟩
    encodeClientKeyShare .x25519MLKEM768 cX = cX.pqPK ++ cX.tradShare ∧
    decodeClientKeyShare .x25519MLKEM768 (encodeClientKeyShare .x25519MLKEM768 cX) = some cX ∧
    encodeServerKeyShare .x25519MLKEM768 sX = sX.pqCT ++ sX.tradShare ∧
    decodeServerKeyShare .x25519MLKEM768 (encodeServerKeyShare .x25519MLKEM768 sX) = some sX ∧
    encodeClientKeyShare .secP256r1MLKEM768 cP256 = cP256.tradShare ++ cP256.pqPK ∧
    decodeClientKeyShare .secP256r1MLKEM768 (encodeClientKeyShare .secP256r1MLKEM768 cP256) =
      some cP256 ∧
    encodeServerKeyShare .secP256r1MLKEM768 sP256 = sP256.tradShare ++ sP256.pqCT ∧
    decodeServerKeyShare .secP256r1MLKEM768 (encodeServerKeyShare .secP256r1MLKEM768 sP256) =
      some sP256 ∧
    encodeClientKeyShare .secP384r1MLKEM1024 cP384 = cP384.tradShare ++ cP384.pqPK ∧
    decodeClientKeyShare .secP384r1MLKEM1024 (encodeClientKeyShare .secP384r1MLKEM1024 cP384) =
      some cP384 ∧
    encodeServerKeyShare .secP384r1MLKEM1024 sP384 = sP384.tradShare ++ sP384.pqCT ∧
    decodeServerKeyShare .secP384r1MLKEM1024 (encodeServerKeyShare .secP384r1MLKEM1024 sP384) =
      some sP384 ∧
    encodeClientKeyShare .x25519MLKEM768 cX ≠ cX.tradShare ++ cX.pqPK ∧
    encodeClientKeyShare .secP256r1MLKEM768 cP256 ≠ cP256.pqPK ++ cP256.tradShare ∧
    decodeClientKeyShare .secP256r1MLKEM768 (encodeClientKeyShare .x25519MLKEM768 cX) = none ∧
    decodeServerKeyShare .x25519MLKEM768 (encodeServerKeyShare .secP256r1MLKEM768 sP256) =
      none := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact decodeClientKeyShare_encodeClientKeyShare
      ⟨by simp only [List.length_replicate, HybridNamedGroup.pqPkLen],
       by simp only [List.length_replicate, HybridNamedGroup.tradShareLen]⟩
  · exact decodeServerKeyShare_encodeServerKeyShare
      ⟨by simp only [List.length_replicate, HybridNamedGroup.pqCtLen],
       by simp only [List.length_replicate, HybridNamedGroup.tradShareLen]⟩
  · exact decodeClientKeyShare_encodeClientKeyShare
      ⟨by simp only [List.length_replicate, HybridNamedGroup.pqPkLen],
       by simp only [List.length_replicate, HybridNamedGroup.tradShareLen]⟩
  · exact decodeServerKeyShare_encodeServerKeyShare
      ⟨by simp only [List.length_replicate, HybridNamedGroup.pqCtLen],
       by simp only [List.length_replicate, HybridNamedGroup.tradShareLen]⟩
  · exact decodeClientKeyShare_encodeClientKeyShare
      ⟨by simp only [List.length_replicate, HybridNamedGroup.pqPkLen],
       by simp only [List.length_replicate, HybridNamedGroup.tradShareLen]⟩
  · exact decodeServerKeyShare_encodeServerKeyShare
      ⟨by simp only [List.length_replicate, HybridNamedGroup.pqCtLen],
       by simp only [List.length_replicate, HybridNamedGroup.tradShareLen]⟩
  · intro h
    have h0 := congrArg List.head? h
    simp only [encodeClientKeyShare, HybridNamedGroup.pqFirst, ↓reduceIte,
      List.head?_append_of_ne_nil, ne_eq, List.replicate_eq_nil_iff, OfNat.ofNat_ne_zero,
      not_false_eq_true, List.head?_replicate] at h0
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrArg List.head? h
    simp only [encodeClientKeyShare, HybridNamedGroup.pqFirst, Bool.false_eq_true, ↓reduceIte,
      List.head?_append_of_ne_nil, ne_eq, List.replicate_eq_nil_iff, OfNat.ofNat_ne_zero,
      not_false_eq_true, List.head?_replicate] at h0
    exact absurd h0 (by decide)
  · simp only [decodeClientKeyShare, encodeClientKeyShare, HybridNamedGroup.clientShareLen,
      HybridNamedGroup.pqPkLen, HybridNamedGroup.tradShareLen, HybridNamedGroup.pqFirst,
      List.length_append, List.length_replicate, ↓reduceIte]
    decide
  · simp only [decodeServerKeyShare, encodeServerKeyShare, HybridNamedGroup.serverShareLen,
      HybridNamedGroup.pqCtLen, HybridNamedGroup.tradShareLen, HybridNamedGroup.pqFirst,
      List.length_append, List.length_replicate, Bool.false_eq_true, ↓reduceIte]
    decide

/-- Exact `encodeKeyShareEntry` header framing (`0x11EC ‖ uint16 4 ‖ payload`). -/
theorem rfc10024_keyShareEntry_framing :
    encodeKeyShareEntry .x25519MLKEM768 [0xDE, 0xAD, 0xBE, 0xEF] =
      some [0x11, 0xEC, 0x00, 0x04, 0xDE, 0xAD, 0xBE, 0xEF] := by
  decide +kernel

/-- RFC 8446 §4.2.8 `KeyShareEntry` length bounds (`opaque key_exchange<1..2^16-1>`): empty shares
are rejected for every hybrid group, 1-byte and 65535-byte shares succeed, and 65536-byte shares
are rejected. -/
theorem rfc8446_keyShareEntry_length_bounds :
    (∀ g : HybridNamedGroup, encodeKeyShareEntry g [] = none) ∧
    encodeKeyShareEntry .x25519MLKEM768 [0x01] = some [0x11, 0xEC, 0x00, 0x01, 0x01] ∧
    (encodeKeyShareEntry .x25519MLKEM768 (List.replicate 65535 0)).isSome = true ∧
    encodeKeyShareEntry .x25519MLKEM768 (List.replicate 65536 0) = none := by
  refine ⟨fun g => by cases g <;> decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact (encodeKeyShareEntry_isSome_iff .x25519MLKEM768 (List.replicate 65535 0)).mpr
      (by simp only [List.length_replicate]; decide)
  · exact Option.not_isSome_iff_eq_none.mp fun h => by
      have := (encodeKeyShareEntry_isSome_iff .x25519MLKEM768 (List.replicate 65536 0)).mp h
      simp only [List.length_replicate] at this
      omega

/-! ## 2. L1 RFC 8446 / RFC 9954 / RFC 10024 SHA-256 Hybrid Key-Schedule Vectors -/

theorem rfc8446_hkdfLabel_derived :
    encodeHkdfLabel 32 (asciiBytes "derived") [] =
      some [0x00, 0x20, 0x0d, 0x74, 0x6c, 0x73, 0x31, 0x33, 0x20,
        0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64, 0x00] := by
  decide +kernel

/-- RFC 8446 §7.1 `HkdfLabel` (`opaque label<7..255>`) and `Derive-Secret` (`HashLen = 32`)
bounds: empty labels and non-32-byte transcript hashes are rejected, while a 1-byte label encodes
with wire length `7`. -/
theorem rfc8446_hkdfLabel_and_deriveSecret_bounds :
    encodeHkdfLabel 32 [] [] = none ∧
    encodeHkdfLabel 32 [0x61] [] =
      some [0x00, 0x20, 0x07, 0x74, 0x6c, 0x73, 0x31, 0x33, 0x20, 0x61, 0x00] ∧
    tls13ExpandLabelSHA256 (List.replicate 32 0) [] (List.replicate 32 0) 32 = none ∧
    tls13DeriveSecretSHA256 (List.replicate 32 0) (asciiBytes "derived") [] = none ∧
    tls13DeriveSecretSHA256 (List.replicate 32 0) (asciiBytes "derived") (List.replicate 31 0) =
      none ∧
    tls13DeriveSecretSHA256 (List.replicate 32 0) (asciiBytes "derived") (List.replicate 33 0) =
      none := by
  decide +kernel

private def vecEmptyHash : List Byte :=
  [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
   0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
   0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
   0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55]

private def vecEarlySecret : List Byte :=
  [0x33, 0xad, 0x0a, 0x1c, 0x60, 0x7e, 0xc0, 0x3b,
   0x09, 0xe6, 0xcd, 0x98, 0x93, 0x68, 0x0c, 0xe2,
   0x10, 0xad, 0xf3, 0x00, 0xaa, 0x1f, 0x26, 0x60,
   0xe1, 0xb2, 0x2e, 0x10, 0xf1, 0x70, 0xf9, 0x2a]

private def vecDerivedEarly : List Byte :=
  [0x6f, 0x26, 0x15, 0xa1, 0x08, 0xc7, 0x02, 0xc5,
   0x67, 0x8f, 0x54, 0xfc, 0x9d, 0xba, 0xb6, 0x97,
   0x16, 0xc0, 0x76, 0x18, 0x9c, 0x48, 0x25, 0x0c,
   0xeb, 0xea, 0xc3, 0x57, 0x6c, 0x36, 0x11, 0xba]

private def vecX25519HS : List Byte :=
  [0x9c, 0x90, 0x73, 0x60, 0x74, 0xb1, 0xde, 0xa0,
   0x19, 0x36, 0x03, 0xd7, 0xf5, 0x86, 0x23, 0x33,
   0x50, 0x53, 0x31, 0x56, 0x4d, 0x14, 0xeb, 0xf2,
   0x44, 0x54, 0xb0, 0x90, 0x9a, 0x34, 0x52, 0xf9]

private def vecX25519CHTS : List Byte :=
  [0xe0, 0x53, 0xe9, 0xf2, 0xa1, 0xbe, 0x37, 0x5d,
   0xf0, 0x6f, 0x36, 0x94, 0xc9, 0xdc, 0xc0, 0xb4,
   0x47, 0xfe, 0xf4, 0x54, 0xda, 0x8d, 0x89, 0x37,
   0x9f, 0x9e, 0x04, 0xe3, 0x0a, 0x89, 0x1c, 0x28]

private def vecX25519SHTS : List Byte :=
  [0xe4, 0xe9, 0xea, 0xb1, 0xb5, 0x3d, 0xec, 0x77,
   0xd1, 0x55, 0x4e, 0xbf, 0x39, 0xb5, 0x6c, 0x15,
   0x03, 0xdf, 0x39, 0x13, 0x02, 0xc1, 0x3c, 0xcc,
   0xdd, 0xaf, 0x5b, 0x72, 0xdb, 0xcb, 0xa2, 0xda]

private def vecX25519SFK : List Byte :=
  [0x17, 0x04, 0x7e, 0x2e, 0xab, 0x1e, 0x5e, 0xc3,
   0x0d, 0xa0, 0xe2, 0x25, 0xbd, 0xae, 0x1b, 0xd3,
   0xb5, 0x5e, 0xde, 0x2c, 0x7b, 0xcb, 0xe8, 0x45,
   0xc2, 0x61, 0x75, 0xdb, 0x88, 0xe3, 0x98, 0x6f]

private def vecX25519DHS : List Byte :=
  [0x30, 0x18, 0x1b, 0x6a, 0xad, 0xc0, 0xe8, 0x66,
   0xb9, 0x40, 0x2e, 0xe4, 0x3e, 0x76, 0x48, 0xc9,
   0x9a, 0xa4, 0x43, 0xef, 0xa4, 0x64, 0x7b, 0x95,
   0x1e, 0x76, 0x96, 0x5b, 0xf3, 0x81, 0x63, 0x03]

private def vecX25519MS : List Byte :=
  [0x20, 0x98, 0x81, 0xa1, 0x72, 0x32, 0xfb, 0x95,
   0x78, 0x5c, 0xe3, 0x08, 0xbe, 0x0d, 0x3c, 0x4b,
   0xa1, 0x53, 0x00, 0x1b, 0xcb, 0x5c, 0xc0, 0x4a,
   0xda, 0x3d, 0x5f, 0xd8, 0x9f, 0x04, 0x47, 0x78]

private def vecX25519CATS : List Byte :=
  [0xbd, 0x00, 0xbf, 0xf5, 0x4a, 0x67, 0x4a, 0x42,
   0xa6, 0xe7, 0xd4, 0x07, 0x22, 0xfd, 0xa0, 0x92,
   0x28, 0x1c, 0x31, 0x0a, 0xb1, 0x1a, 0xbb, 0xcf,
   0xf9, 0xde, 0xb4, 0x24, 0x08, 0x5d, 0xdf, 0x28]

private def vecX25519SATS : List Byte :=
  [0xe9, 0xce, 0x86, 0x0e, 0x4d, 0x8b, 0xe2, 0x1a,
   0xb2, 0x82, 0xc4, 0xaf, 0x1b, 0x64, 0xc1, 0x7f,
   0x03, 0x28, 0x97, 0x9d, 0x90, 0xbf, 0x51, 0x1f,
   0x71, 0xf9, 0x40, 0x11, 0x54, 0x9f, 0x3d, 0xbd]

private def vecP256HS : List Byte :=
  [0xbf, 0x71, 0x08, 0xb5, 0xe5, 0xbf, 0xba, 0xc7,
   0x3a, 0xba, 0x38, 0x4c, 0x95, 0x9f, 0x2b, 0x25,
   0x0a, 0x45, 0xa8, 0x17, 0xcd, 0xd6, 0x26, 0x71,
   0x08, 0x2b, 0xa9, 0x5a, 0x1e, 0xab, 0x0c, 0x99]

private def vecP256CHTS : List Byte :=
  [0xf4, 0x59, 0x3a, 0x2b, 0xcf, 0xb3, 0xf8, 0x7a,
   0x37, 0xcc, 0x04, 0x5d, 0x24, 0x96, 0x6f, 0xd8,
   0xa8, 0x15, 0x9b, 0x84, 0xe5, 0x9d, 0x74, 0x21,
   0x78, 0x7d, 0x32, 0x10, 0x78, 0x9e, 0xed, 0xd3]

private def vecP256SHTS : List Byte :=
  [0xa0, 0xc2, 0xaa, 0xe0, 0xc4, 0x5b, 0x87, 0xcd,
   0x38, 0x03, 0x5c, 0x48, 0x02, 0x99, 0x99, 0x1a,
   0xaa, 0x47, 0x11, 0xd8, 0xd9, 0x4a, 0xc7, 0x33,
   0xd4, 0xb9, 0x27, 0x98, 0xf6, 0xa7, 0xcf, 0xc1]

private def vecP256SFK : List Byte :=
  [0x9a, 0x48, 0x90, 0x88, 0xda, 0x90, 0x93, 0xbf,
   0x3d, 0xea, 0x9c, 0x1d, 0x13, 0x51, 0x0a, 0x1e,
   0x8d, 0xb4, 0x88, 0x5c, 0xee, 0x81, 0x0e, 0x42,
   0x11, 0xbf, 0xf6, 0xb5, 0xc5, 0x30, 0xed, 0x34]

private def vecP256DHS : List Byte :=
  [0x2f, 0x0d, 0xe3, 0xe1, 0x06, 0x07, 0x64, 0x8d,
   0x66, 0x9c, 0x28, 0x7f, 0xd8, 0x4b, 0x98, 0xc1,
   0x6e, 0x75, 0x2b, 0xbf, 0x45, 0x83, 0xf1, 0xc2,
   0xf0, 0xe4, 0x84, 0x58, 0x55, 0x3c, 0x7b, 0x65]

private def vecP256MS : List Byte :=
  [0x4e, 0x5b, 0xbd, 0x5e, 0x61, 0xfc, 0x21, 0x4e,
   0x7e, 0x46, 0xb5, 0x83, 0xa1, 0x77, 0x58, 0x0d,
   0xec, 0x83, 0x05, 0xb0, 0x28, 0x8c, 0x72, 0x00,
   0x28, 0xe3, 0x26, 0xea, 0xc9, 0x76, 0x86, 0xfd]

private def vecP256CATS : List Byte :=
  [0x70, 0xe0, 0x21, 0x55, 0x4e, 0x1d, 0x27, 0x8c,
   0x66, 0xb1, 0xc1, 0x32, 0x2d, 0x26, 0x63, 0x03,
   0x78, 0x7d, 0x7b, 0xef, 0xa1, 0x6e, 0x84, 0x64,
   0x02, 0xe2, 0x70, 0xfd, 0x12, 0xda, 0x92, 0x01]

private def vecP256SATS : List Byte :=
  [0x03, 0xb3, 0xec, 0x65, 0x7e, 0xdb, 0x71, 0x56,
   0x7b, 0x93, 0x92, 0x5e, 0x4d, 0xd1, 0x4b, 0xbf,
   0xfa, 0x5b, 0x1f, 0xaa, 0x8e, 0x15, 0x08, 0x93,
   0x5b, 0x9e, 0x16, 0x74, 0xe6, 0x6c, 0xb9, 0xf7]

/-- RFC 8448 §3 empty-transcript SHA-256 hash verified in the Lean kernel. -/
theorem sha256EmptyHash_vector : sha256EmptyHash = vecEmptyHash := by
  decide +kernel

/-- RFC 5869 §2.3 / RFC 8446 §7.1 boundary check: `tls13ExpandLabelSHA256` accepts `L = 0`
(`some []`) and `L = 255 * 32 = 8160` (`some` of length 8160), rejects over-limit `L = 8161` and
`L = 8224` (`none`), and `tls13HybridKeyScheduleSHA256` rejects 256-byte transcript hashes. -/
theorem tls13ExpandLabelSHA256_boundary_vectors :
    tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash 0 = some [] ∧
    (tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash 8160).map
        List.length = some 8160 ∧
    tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash (255 * 32 + 1) =
      none ∧
    tls13ExpandLabelSHA256 (List.replicate 32 0) (asciiBytes "key") [] 8224 = none ∧
    tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad (List.replicate 256 0)
      vecThAp = none ∧
    tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash 0 ≠
      tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash (255 * 32 + 1) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  · simpa [Cslib.Crypto.HKDF.ValidHKDFExpandLen, vecEmptyHash, asciiBytes] using
      length_tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash 8160
  · exact Option.not_isSome_iff_eq_none.mp fun h => by
      have := (tls13HybridKeyScheduleSHA256_isSome_iff .x25519MLKEM768 [] vecSsPQ vecSsTrad
        (List.replicate 256 0) vecThAp).mp h
      simp only [List.length_replicate] at this
      omega

private theorem tls13KeySchedule_eq_of_fields {a b : Option (TLS13KeySchedule (List Byte))}
    (h : a.map (fun ks => [ks.earlySecret, ks.derivedEarly, ks.handshakeSecret,
          ks.clientHandshakeTrafficSecret, ks.serverHandshakeTrafficSecret,
          ks.serverFinishedKey, ks.derivedHandshake, ks.masterSecret,
          ks.clientAppTrafficSecret, ks.serverAppTrafficSecret]) =
        b.map (fun ks => [ks.earlySecret, ks.derivedEarly, ks.handshakeSecret,
          ks.clientHandshakeTrafficSecret, ks.serverHandshakeTrafficSecret,
          ks.serverFinishedKey, ks.derivedHandshake, ks.masterSecret,
          ks.clientAppTrafficSecret, ks.serverAppTrafficSecret])) :
    a = b := by
  cases a with
  | none => cases b <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at h ⊢
  | some ka =>
    cases b with
    | none => simp only [Option.map_none, Option.map_some, reduceCtorEq] at h
    | some kb =>
      cases ka; cases kb
      simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

/-- Exact full 10-secret RFC 8448 §3 / RFC 10024 `X25519MLKEM768` (`ss_PQ ‖ ss_T`) SHA-256
hybrid key-schedule vector verified in the Lean kernel. -/
theorem tls13HybridKeySchedule_x25519_vectors :
    tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad vecThHs vecThAp =
      some ⟨vecEarlySecret, vecDerivedEarly, vecX25519HS, vecX25519CHTS, vecX25519SHTS,
        vecX25519SFK, vecX25519DHS, vecX25519MS, vecX25519CATS, vecX25519SATS⟩ :=
  tls13KeySchedule_eq_of_fields (by decide +kernel)

/-- Exact full 10-secret RFC 10024 `SecP256r1MLKEM768` (`ss_T ‖ ss_PQ`) SHA-256 hybrid
key-schedule vector verified in the Lean kernel (distinct from PQ-first `X25519MLKEM768`). -/
theorem tls13HybridKeySchedule_p256_vectors :
    tls13HybridKeyScheduleSHA256 .secP256r1MLKEM768 [] vecSsPQ vecSsTrad vecThHs vecThAp =
      some ⟨vecEarlySecret, vecDerivedEarly, vecP256HS, vecP256CHTS, vecP256SHTS,
        vecP256SFK, vecP256DHS, vecP256MS, vecP256CATS, vecP256SATS⟩ ∧
    vecP256HS ≠ vecX25519HS :=
  ⟨tls13KeySchedule_eq_of_fields (by decide +kernel), by decide +kernel⟩

/-- Tamper sensitivity checks: flipping 1 bit in `ssPQ`, `ssTrad`, `thHs`, or `thAp` changes the
derived `X25519MLKEM768` secrets (including `clientHandshakeTrafficSecret`, verified in the Lean
kernel). -/
theorem tls13HybridKeySchedule_tamper_checks :
    let ssPQ' : List Byte := 0x10 :: List.replicate 31 0x11
    let ssTrad' : List Byte := 0x23 :: List.replicate 31 0x22
    let thHs' : List Byte := 0x00 :: vecThHs.drop 1
    let thAp' : List Byte := 0x20 :: vecThAp.drop 1
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] ssPQ' vecSsTrad vecThHs vecThAp).map
        (fun ks => ks.handshakeSecret != vecX25519HS) = some true ∧
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ ssTrad' vecThHs vecThAp).map
        (fun ks => ks.handshakeSecret != vecX25519HS) = some true ∧
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad thHs' vecThAp).map
        (fun ks => ks.clientHandshakeTrafficSecret != vecX25519CHTS &&
          ks.serverFinishedKey != vecX25519SFK) = some true ∧
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad vecThHs thAp').map
        (fun ks => ks.clientAppTrafficSecret != vecX25519CATS) = some true := by
  decide +kernel

/-- Regression tests for RFC 9954 §3.3 / RFC 10024 / RFC 8446 §7.1 length validation in
`tls13HybridKeyScheduleSHA256`: rejects empty inputs, cross-component boundary shifts, off-length
transcripts, and cross-group `SecP256r1MLKEM768` / `SecP384r1MLKEM1024` length confusion, while
accepting canonical `SecP384r1MLKEM1024` (`32B` PQ + `48B` traditional) and non-empty PSKs and
preserving fixed-group shared-secret injectivity on accepted inputs. -/
theorem tls13HybridKeySchedule_length_validation :
    (∀ g : HybridNamedGroup, tls13HybridKeyScheduleSHA256 g [] [] [] [] [] = none) ∧
    (∀ (g : HybridNamedGroup) (psk ssPQ ssTrad thHs thAp : List Byte),
      tls13HybridKeyScheduleSHA256 g psk (combineSharedSecret g ssPQ ssTrad) [] thHs thAp = none ∧
      tls13HybridKeyScheduleSHA256 g psk [] (combineSharedSecret g ssPQ ssTrad) thHs thAp =
        none) ∧
    (∀ (psk a b thHs thAp : List Byte),
      ¬ ((tls13HybridKeyScheduleSHA256 .secP256r1MLKEM768 psk a b thHs thAp).isSome ∧
        (tls13HybridKeyScheduleSHA256 .secP384r1MLKEM1024 psk a b thHs thAp).isSome)) ∧
    (∀ (g : HybridNamedGroup) (psk pq₁ trad₁ pq₂ trad₂ thHs thAp : List Byte)
      (ks₁ ks₂ : TLS13KeySchedule (List Byte)),
      tls13HybridKeyScheduleSHA256 g psk pq₁ trad₁ thHs thAp = some ks₁ →
      tls13HybridKeyScheduleSHA256 g psk pq₂ trad₂ thHs thAp = some ks₂ →
      combineSharedSecret g pq₁ trad₁ = combineSharedSecret g pq₂ trad₂ →
      pq₁ = pq₂ ∧ trad₁ = trad₂) ∧
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] [] (vecSsPQ ++ vecSsTrad) vecThHs vecThAp =
        none ∧
      tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] (vecSsPQ ++ vecSsTrad) [] vecThHs vecThAp =
        none ∧
      tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] (List.replicate 31 0x11)
        (List.replicate 33 0x22) vecThHs vecThAp = none ∧
      tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad
        (List.replicate 31 0xAA) vecThAp = none ∧
      tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad vecThHs
        (List.replicate 33 0xBB) = none ∧
      tls13HybridKeyScheduleSHA256 .secP384r1MLKEM1024 [] vecSsPQ vecSsTrad vecThHs vecThAp =
        none ∧
      tls13HybridKeyScheduleSHA256 .secP256r1MLKEM768 [] vecSsPQ (List.replicate 48 0x22)
        vecThHs vecThAp = none ∧
      tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ (List.replicate 48 0x22)
        vecThHs vecThAp = none) ∧
    ((tls13HybridKeyScheduleSHA256 .secP384r1MLKEM1024 [] vecSsPQ (List.replicate 48 0x22)
        vecThHs vecThAp).map (fun ks => ks.handshakeSecret.length) = some 32 ∧
      (tls13HybridKeyScheduleSHA256 .secP384r1MLKEM1024 [0x42] vecSsPQ (List.replicate 48 0x22)
        vecThHs vecThAp).isSome = true) := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, ?_⟩
  · intro g
    cases g <;> decide +kernel
  · intro g psk ssPQ ssTrad thHs thAp
    constructor <;> exact Option.not_isSome_iff_eq_none.mp fun h => by
      have h' := (tls13HybridKeyScheduleSHA256_isSome_iff ..).mp h
      cases g <;> simp [HybridNamedGroup.pqSsLen, HybridNamedGroup.tradSsLen] at h'
  · rintro psk a b thHs thAp ⟨h1, h2⟩
    have h1' := (tls13HybridKeyScheduleSHA256_isSome_iff ..).mp h1
    have h2' := (tls13HybridKeyScheduleSHA256_isSome_iff ..).mp h2
    simp only [HybridNamedGroup.tradSsLen] at h1' h2'
    omega
  · intro g psk pq₁ trad₁ pq₂ trad₂ thHs thAp ks₁ ks₂ h₁ h₂ hcomb
    have h₁' := (tls13HybridKeyScheduleSHA256_isSome_iff g psk pq₁ trad₁ thHs thAp).mp
      (Option.isSome_iff_exists.mpr ⟨ks₁, h₁⟩)
    have h₂' := (tls13HybridKeyScheduleSHA256_isSome_iff g psk pq₂ trad₂ thHs thAp).mp
      (Option.isSome_iff_exists.mpr ⟨ks₂, h₂⟩)
    exact combineSharedSecret_injective (h₁'.1.trans h₂'.1.symm) (h₁'.2.1.trans h₂'.2.1.symm) hcomb
  · refine ⟨?_, ?_⟩
    · simp [HybridNamedGroup.pqSsLen, HybridNamedGroup.tradSsLen, vecSsPQ, vecThHs, vecThAp]
    · exact (tls13HybridKeyScheduleSHA256_isSome_iff ..).mpr
        ⟨by simp [vecSsPQ, HybridNamedGroup.pqSsLen],
          by simp [HybridNamedGroup.tradSsLen],
          by simp [vecThHs], by simp [vecThAp]⟩

/-! ## 3. L1 `CertificateVerify` Role Separation and Custom Context Checks (kernel-checked) -/

theorem rfc9846_roleCertVerify_and_context_separation :
    roleCertVerifyInput .server vecEmptyHash = certVerifyInput vecEmptyHash ∧
    roleCertVerifyInput .client vecEmptyHash ≠ roleCertVerifyInput .server vecEmptyHash ∧
    encodeRoleBoundContext ⟨[0x01], [0x02], .client, .x25519MLKEM768, [0xAA]⟩ ≠
      encodeRoleBoundContext ⟨[0x01], [0x02], .server, .x25519MLKEM768, [0xAA]⟩ ∧
    encodeRoleBoundContext ⟨[0x01], [0x02], .server, .x25519MLKEM768, [0xAA]⟩ ≠
      encodeRoleBoundContext ⟨[0x02], [0x01], .server, .x25519MLKEM768, [0xAA]⟩ ∧
    encodeExternalPskContext [0x01] [0x02] [0x99] ≠
      encodeExternalPskContext [0x02] [0x01] [0x99] := by
  decide +kernel

/-! ## 4. L2 Selfie Counterexample & Anti-Reflection Non-Vacuity Witnesses -/

private def boolPSKWire : PSKWireFormat Bool Bool where
  encodeId b := [if b then 1 else 0]
  encodeRandom r := [if r then 1 else 0]
  encodeId_injective a b h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  encodeRandom_injective a b h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  encodeId_lt _ := by simp
  encodeRandom_lt _ := by simp

private def selfieInjHash (bs : List Byte) : ZMod 16 :=
  (if bs.getD 2 0 = 1 then 1 else 0) +
  (if bs.getD 5 0 = 1 then 2 else 0) +
  (if bs.getD 15 0 = 1 then 4 else 0) +
  (if bs.getD 20 0 = 1 then 8 else 0)

private def selfieZMod16Scheme : PSKHandshakeScheme Bool Bool (ZMod 16) (ZMod 16) where
  group := .x25519MLKEM768
  deriveFinKey k d := k + d
  deriveAppKey k d := k + d
  mac fk d := fk + 2 * d
  hash := selfieInjHash
  wire := boolPSKWire

private theorem selfieInjHash_injOn :
    Set.InjOn selfieZMod16Scheme.hash (boolPSKWire.boundTranscripts .x25519MLKEM768) := by
  rintro b₁ ⟨c₁, s₁, ⟨rC₁⟩, ⟨rS₁⟩, rfl⟩ b₂ ⟨c₂, s₂, ⟨rC₂⟩, ⟨rS₂⟩, rfl⟩ heq
  cases c₁ <;> cases s₁ <;> cases rC₁ <;> cases rS₁ <;>
    cases c₂ <;> cases s₂ <;> cases rC₂ <;> cases rS₂ <;>
    first | rfl | exact absurd heq (by decide)

private theorem selfieZMod16_tag_injective (psk : ZMod 16) :
    Function.Injective fun d =>
      selfieZMod16Scheme.mac (selfieZMod16Scheme.deriveFinKey psk d) d := by
  intro d₁ d₂ h
  have h3 : (3 : ZMod 16) * d₁ = (3 : ZMod 16) * d₂ := by
    dsimp [selfieZMod16Scheme] at h
    linear_combination h
  have h11 : (11 : ZMod 16) * 3 = 1 := by decide
  have := congrArg ((11 : ZMod 16) * ·) h3
  simpa [← mul_assoc, h11] using this

/-- Non-vacuity witness for BOTH the Selfie reflection attack (`= 1`, key-separation advantage
`= 15 / 16 ≥ 1 / 2`) AND the custom identity-bound transcript fix (`fkS ≠ fkC` on distinct
transcripts, acceptance probability `= 0`, and `roleBoundPSK_selfie_prob_le`) on one concrete
`ZMod 16` `PSKHandshakeScheme`. -/
theorem selfie_zmod16_nonvacuity :
    Experiment.succProbability
      (selfieZMod16Scheme.selfieActiveExperiment false false true
        (selfieReflectionMitm false)) = 1 ∧
    Experiment.advantage
      (selfieZMod16Scheme.selfieKeySepExperiment false false true
        (selfieReflectionMitm false) selfieKeyEqDistinguisher false)
      (selfieZMod16Scheme.selfieKeySepExperiment false false true
        (selfieReflectionMitm false) selfieKeyEqDistinguisher true) =
      1 - (Fintype.card (ZMod 16) : ℝ≥0)⁻¹ ∧
    (1 / 2 : ℝ≥0) ≤ Experiment.advantage
      (selfieZMod16Scheme.selfieKeySepExperiment false false true
        (selfieReflectionMitm false) selfieKeyEqDistinguisher false)
      (selfieZMod16Scheme.selfieKeySepExperiment false false true
        (selfieReflectionMitm false) selfieKeyEqDistinguisher true) ∧
    (let thS := selfieZMod16Scheme.transcriptHash true false false ⟨false⟩ ⟨false⟩
     let thC := selfieZMod16Scheme.transcriptHash true false true ⟨false⟩ ⟨false⟩
     thS ≠ thC ∧
       selfieZMod16Scheme.deriveFinKey 0 thS ≠ selfieZMod16Scheme.deriveFinKey 0 thC) ∧
    Experiment.succProbability
      (selfieZMod16Scheme.selfieActiveExperiment true false true
        (selfieReflectionMitm false)) = 0 ∧
    Experiment.succProbability
      (selfieZMod16Scheme.selfieActiveExperiment true false true
        (selfieReflectionMitm false)) ≤
      Experiment.succProbability
        (selfieZMod16Scheme.selfieCollisionExperiment
          (selfieZMod16Scheme.selfieToCRHF false true (selfieReflectionMitm false))) +
      PRF.advantage selfieZMod16Scheme.deriveFinKey
        (selfieZMod16Scheme.selfieToFkPRF false true (selfieReflectionMitm false)) +
      Experiment.succProbability
        (oneTimeForgeExperiment ($ᵗ (ZMod 16)) (fun fk d => pure (selfieZMod16Scheme.mac fk d))
          (fun fk d tag => decide (tag = selfieZMod16Scheme.mac fk d))
          (selfieZMod16Scheme.selfieToMACChoose false true (selfieReflectionMitm false))
          PSKHandshakeScheme.selfieToMACGuess) :=
  ⟨selfieZMod16Scheme.selfieAttack_succeeds_prob_one false true,
   selfieZMod16Scheme.selfieAttack_keySeparation_adv_eq false true,
   selfieZMod16Scheme.selfieAttack_keySeparation_adv_ge_half false true (by decide),
   by decide +kernel,
   selfieZMod16Scheme.roleBoundPSK_selfieReflection_prob_zero_of_injOn (by decide)
     selfieInjHash_injOn selfieZMod16_tag_injective,
   selfieZMod16Scheme.roleBoundPSK_selfie_prob_le (by decide) (selfieReflectionMitm false)⟩

private def selfieBoolScheme : PSKHandshakeScheme Bool Bool Bool Bool where
  group := .x25519MLKEM768
  deriveFinKey k d := xor k d
  deriveAppKey k d := xor k d
  mac fk d := xor fk d
  hash bs := bs.isEmpty
  wire := boolPSKWire

private theorem embeddingWordCodec_decodeQuery_eq_some_iff {Q : Type} (encQ : Q ↪ List Bool)
    (req : Unit × List Bool) (x : Q) :
    (letI := Classical.propDecidable (∃ y, encQ y = req.2)
     if h : ∃ y, encQ y = req.2 then some h.choose else none) = some x ↔
      ((), encQ x) = req := by
  rcases req with ⟨⟨⟩, w⟩
  constructor
  · intro h
    split_ifs at h with hex
    have hx := Option.some.inj h
    exact Prod.ext rfl (hx ▸ hex.choose_spec)
  · intro h
    have hw : encQ x = w := congrArg Prod.snd h
    have hex : ∃ y, encQ y = w := ⟨x, hw⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (encQ.injective (hex.choose_spec.trans hw.symm))

private noncomputable def embeddingWordCodec {Q Out : Type}
    (encQ : Q ↪ List Bool) (encOut : Out ↪ List Bool) : OracleCodec Unit Q fun _ => Out where
  encodeQuery q := ((), encQ q)
  decodeQuery req :=
    letI := Classical.propDecidable (∃ y, encQ y = req.2)
    if h : ∃ y, encQ y = req.2 then some h.choose else none
  decodeQuery_eq_some_iff := embeddingWordCodec_decodeQuery_eq_some_iff encQ
  encodeReply _ := encOut

/-! ## 5. L3 SHA-256 Hybrid Key-Schedule Bridge, `ZMod 7` & `δ_pq > 0` Hybrid KEX Witnesses -/

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private noncomputable def zmod7SampleExp (w : ℕ) : ProbComp (ZMod 7) :=
  Units.val <$> sampleUnitZMod 7 w

private theorem closeTo_zmod7SampleExp (w : ℕ) :
    CloseTo ((PMF.uniformOfFintype (ZMod 7)ˣ).map Units.val) (ProbComp.eval (zmod7SampleExp w))
      (((6 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) := by
  have h6 : (((7 - 1 : ℕ) : ℝ≥0) / 2 ^ w : ℝ≥0) = (6 : ℝ≥0) / 2 ^ w := by norm_num
  simpa only [zmod7SampleExp, ProbComp.eval_map, h6] using
    (closeTo_uniform_sampleUnitZMod 7 w).map Units.val

private def zmod7Byte (x : ZMod 7) : Byte := ⟨x.val, lt_trans x.val_lt (by decide)⟩

private theorem zmod7Byte_injective : Function.Injective zmod7Byte := fun _ _ h =>
  ZMod.val_injective 7 (Fin.mk.inj h)

private abbrev Bytes32 := { bs : List Byte // bs.length = 32 }

private def toBytes32 (bs : List Byte) : Bytes32 :=
  ⟨(bs ++ List.replicate 32 0).take 32, by simp⟩

private def tls13SHA256WitnessScheme :
    TLS13Scheme (ZMod 7) 7 Unit Unit Bytes32 Bytes32 Unit Unit Unit where
  g := 1
  earlySecret := toBytes32 (HKDF.hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0))
  emptyHash := toBytes32 sha256EmptyHash
  extractDH salt z := toBytes32 (HKDF.hkdfExtractSHA256 salt.val [zmod7Byte z])
  extractZero salt := toBytes32 (HKDF.hkdfExtractSHA256 salt.val (List.replicate 32 0))
  deriveFinishedKey baseKey :=
    toBytes32 ((tls13ExpandLabelSHA256 baseKey.val (asciiBytes "finished") [] 32).getD [])
  expand secret lbl digest :=
    let label := match lbl with
      | .derived => asciiBytes "derived"
      | .cHsTraffic => asciiBytes "c hs traffic"
      | .sHsTraffic => asciiBytes "s hs traffic"
      | .cApTraffic => asciiBytes "c ap traffic"
      | .sApTraffic => asciiBytes "s ap traffic"
    toBytes32 ((tls13ExpandLabelSHA256 secret.val label digest.val 32).getD [])
  hash bs := toBytes32 (SHA2.sha256Bytes bs)
  digestBytes d := d.val
  digestBytes_injective := Subtype.val_injective
  mac fk d := toBytes32 (HMAC.hmacSHA256Bytes fk.val d.val)
  sigKeyGen := pure ((), ())
  sigSign _ _ := pure ()
  sigVerify _ _ _ := true
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch => [zmod7Byte ch.ephemeralShare]
      encodeSH := fun sh => [zmod7Byte sh.ephemeralShare]
      encodeAux := fun _ => []
      encodeSig := fun _ => []
      encodeTag := fun k => k.val
      encodeCH_injective := fun ⟨_, g₁⟩ ⟨_, g₂⟩ h =>
        congrArg (TLS13ClientHello.mk ()) (zmod7Byte_injective (List.cons.inj h).1)
      encodeSH_injective := fun ⟨_, g₁⟩ ⟨_, g₂⟩ h =>
        congrArg (TLS13ServerHello.mk ()) (zmod7Byte_injective (List.cons.inj h).1)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun _ _ _ => rfl
      encodeTag_injective := Subtype.val_injective
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun k => by rw [k.property]; decide }

/-- Positive and negative RFC 8446 §4.4.4 `finished_key` instantiation witness for `TLS13Scheme`:
`deriveKeySchedule.serverFinishedKey` matches `HKDF-Expand-Label(sHTS, "finished", "", 32)` with
the 0-byte empty context `[]`, and strictly differs from passing `sha256EmptyHash` (`H("")`). -/
theorem tls13Core_rfc8446_finishedKey_vector :
    let thHs := toBytes32 (SHA2.sha256Bytes [0x01])
    let thAp := toBytes32 (SHA2.sha256Bytes [0x02])
    let ks := tls13SHA256WitnessScheme.deriveKeySchedule 1 thHs thAp
    let sHTS := ks.serverHandshakeTrafficSecret.val
    some ks.serverFinishedKey.val = tls13ExpandLabelSHA256 sHTS (asciiBytes "finished") [] 32 ∧
    some ks.serverFinishedKey.val ≠
      tls13ExpandLabelSHA256 sHTS (asciiBytes "finished") sha256EmptyHash 32 := by
  decide +kernel

private def tls13HybridSHA256WitnessScheme :
    TLS13HybridScheme Unit Unit Unit Bytes32 (ZMod 7) 7 Unit Unit Bytes32 Bytes32
      Unit Unit Unit where
  group := .x25519MLKEM768
  pqKEM :=
    { keyGen := pure ((), ())
      encaps := fun _ => pure ((), toBytes32 vecSsPQ)
      decaps := fun _ _ => some (toBytes32 vecSsPQ) }
  g := 1
  earlySecret := toBytes32 (HKDF.hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0))
  emptyHash := toBytes32 sha256EmptyHash
  extractHybrid salt ssPQ dh :=
    let ssTrad := if dh = 1 then vecSsTrad else List.replicate 32 0
    toBytes32 (HKDF.hkdfExtractSHA256 salt.val
      (combineSharedSecret .x25519MLKEM768 ssPQ.val ssTrad))
  extractZero salt := toBytes32 (HKDF.hkdfExtractSHA256 salt.val (List.replicate 32 0))
  deriveFinishedKey baseKey :=
    toBytes32 ((tls13ExpandLabelSHA256 baseKey.val (asciiBytes "finished") [] 32).getD [])
  expand secret lbl digest :=
    let label := match lbl with
      | .derived => asciiBytes "derived"
      | .cHsTraffic => asciiBytes "c hs traffic"
      | .sHsTraffic => asciiBytes "s hs traffic"
      | .cApTraffic => asciiBytes "c ap traffic"
      | .sApTraffic => asciiBytes "s ap traffic"
    toBytes32 ((tls13ExpandLabelSHA256 secret.val label digest.val 32).getD [])
  hash bs := toBytes32 (SHA2.sha256Bytes bs)
  digestBytes d := d.val
  digestBytes_injective := Subtype.val_injective
  mac fk d := toBytes32 (HMAC.hmacSHA256Bytes fk.val d.val)
  sigKeyGen := pure ((), ())
  sigSign _ _ := pure ()
  sigVerify _ _ _ := true
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch => [zmod7Byte ch.tradShare]
      encodeSH := fun sh => [zmod7Byte sh.tradShare]
      encodeAux := fun _ => []
      encodeSig := fun _ => []
      encodeTag := fun k => k.val
      encodeCH_injective := fun ⟨_, _, g₁⟩ ⟨_, _, g₂⟩ h =>
        congrArg (HybridClientHello.mk () ()) (zmod7Byte_injective (List.cons.inj h).1)
      encodeSH_injective := fun ⟨_, _, g₁⟩ ⟨_, _, g₂⟩ h =>
        congrArg (HybridServerHello.mk () ()) (zmod7Byte_injective (List.cons.inj h).1)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun _ _ _ => rfl
      encodeTag_injective := Subtype.val_injective
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun k => by rw [k.property]; decide }

/-- Positive and negative RFC 8446 §4.4.4 / `Spec.lean` key-schedule bridge for
`TLS13HybridScheme.deriveKeySchedule`: all 10 derived secrets (including `serverFinishedKey`
with 0-byte context `[]`) agree identically with `tls13HybridKeyScheduleSHA256`, while
`serverFinishedKey` strictly differs from passing `sha256EmptyHash` (`H("")`). -/
theorem tls13Hybrid_rfc8446_keySchedule_bridge_vector :
    let ks := tls13HybridSHA256WitnessScheme.deriveKeySchedule
      (toBytes32 vecSsPQ) 1 (toBytes32 vecThHs) (toBytes32 vecThAp)
    some [ks.earlySecret.val, ks.derivedEarly.val, ks.handshakeSecret.val,
        ks.clientHandshakeTrafficSecret.val, ks.serverHandshakeTrafficSecret.val,
        ks.serverFinishedKey.val, ks.derivedHandshake.val, ks.masterSecret.val,
        ks.clientAppTrafficSecret.val, ks.serverAppTrafficSecret.val] =
      (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad vecThHs vecThAp).map
        (fun r => [r.earlySecret, r.derivedEarly, r.handshakeSecret,
          r.clientHandshakeTrafficSecret, r.serverHandshakeTrafficSecret,
          r.serverFinishedKey, r.derivedHandshake, r.masterSecret,
          r.clientAppTrafficSecret, r.serverAppTrafficSecret]) ∧
    some ks.serverFinishedKey.val ≠
      tls13ExpandLabelSHA256 ks.serverHandshakeTrafficSecret.val
        (asciiBytes "finished") sha256EmptyHash 32 := by
  decide +kernel

private noncomputable def boolPQKEM : KEM Bool Bool Bool Bool where
  keyGen := do let b ← $ᵗ Bool; return (b, b)
  encaps pk := do let s ← $ᵗ Bool; return (xor pk s, s)
  decaps sk ct := some (xor sk ct)

private theorem boolPQKEM_correct : boolPQKEM.Correct := by
  rintro ⟨pk, sk⟩ hkg ⟨ct, ss⟩ henc
  simp only [boolPQKEM, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkg henc
  rcases hkg with ⟨b, _, h1⟩
  rcases henc with ⟨s, _, h2⟩
  cases h1
  cases h2
  simp [boolPQKEM]

private noncomputable def hybridZMod7Scheme :
    TLS13HybridScheme Bool Bool Bool Bool (ZMod 7) 7 Bool Unit Bool Bool Unit Unit Bool where
  group := .x25519MLKEM768
  pqKEM := boolPQKEM
  g := 1
  earlySecret := false
  emptyHash := false
  extractHybrid _ ssPQ z := xor ssPQ (decide (z = 1))
  extractZero k := k
  deriveFinishedKey k := k
  expand k _ d := xor k d
  hash bs := decide (bs.length % 2 = 1)
  digestBytes d := [if d then 1 else 0]
  digestBytes_injective a b h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  mac fk d := xor fk d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure m.isEmpty
  sigVerify _ m σ := decide (σ = m.isEmpty)
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch =>
        [if ch.clientRandom then 1 else 0, if ch.pqPK then 1 else 0, zmod7Byte ch.tradShare]
      encodeSH := fun sh =>
        [if sh.serverRandom then 1 else 0, if sh.pqCT then 1 else 0, zmod7Byte sh.tradShare]
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => [if k then 1 else 0]
      encodeCH_injective := fun a b h => by
        cases a; cases b
        rename_i r₁ p₁ g₁ r₂ p₂ g₂
        simp only [List.cons.injEq, and_true] at h
        have hr : r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
        have hp : p₁ = p₂ := by
          cases p₁ <;> cases p₂ <;> first | rfl | exact absurd h.2.1 (by simp)
        have hg : g₁ = g₂ := zmod7Byte_injective h.2.2
        subst hr; subst hp; subst hg; rfl
      encodeSH_injective := fun a b h => by
        cases a; cases b
        rename_i r₁ p₁ g₁ r₂ p₂ g₂
        simp only [List.cons.injEq, and_true] at h
        have hr : r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
        have hp : p₁ = p₂ := by
          cases p₁ <;> cases p₂ <;> first | rfl | exact absurd h.2.1 (by simp)
        have hg : g₁ = g₂ := zmod7Byte_injective h.2.2
        subst hr; subst hp; subst hg; rfl
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

private def trivialHybridFSAdv :
    TLS13HybridScheme.HybridFSAdversary Bool Bool (ZMod 7) Bool Unit Bool Bool Unit Unit Unit
      Unit where
  phase1 _ ch := pure (ch, ())
  phase2 _ flOpt := pure (flOpt.getD ⟨⟨false, false, 1⟩, (), (), false, false⟩, ())
  phase3 _ _ _ := pure false

private noncomputable abbrev hybridFSMinBound
    {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type} {q : ℕ}
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS]
    [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq D] [Inhabited Sig]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (sampleExp : ProbComp (ZMod q))
    (A : TLS13HybridScheme.HybridFSAdversary PQPK PQCT G R Aux Sig K PK SK St₁ St₂)
    (δ δ_pq : ℝ≥0) : ℝ≥0 :=
  min
    (Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
        (S.hybridToSigForger sampleExp A.toHybridMitm)) +
    Experiment.succProbability
      (S.hybridCollisionExperiment (S.hybridToCVCRHF sampleExp A.toHybridMitm)) +
    (Experiment.advantage
       (S.pqKEM.cpaExperiment ($ᵗ PQSS)
         (S.hybridToPQKEM sampleExp A.toHybridMitm (S.hybridFSCont A)) false)
       (S.pqKEM.cpaExperiment ($ᵗ PQSS)
         (S.hybridToPQKEM sampleExp A.toHybridMitm (S.hybridFSCont A)) true) +
     PRF.advantage (S.extractHybrid S.derivedEarly)
       (S.hybridToDualPRFLeft sampleExp A.toHybridMitm (S.hybridFSCont A)) +
     PRF.advantage (fun k p => S.expand k p.1 p.2)
       (S.hybridToHsExpandPRF sampleExp A.toHybridMitm (S.hybridFSCont A))) +
    (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
       (PMF.uniformOfFintype K)
       (fun _ k => ProbComp.eval (S.hybridFSToMsExtractKDF sampleExp A k)) +
     PRF.advantage (fun k p => S.expand k p.1 p.2) (S.hybridFSToApExpandPRF sampleExp A)) +
    (Experiment.advantage
       (S.pqKEM.cpaExperiment ($ᵗ PQSS)
         (S.hybridToPQKEM sampleExp A.toHybridMitm (S.hybridFSIdealCont A)) false)
       (S.pqKEM.cpaExperiment ($ᵗ PQSS)
         (S.hybridToPQKEM sampleExp A.toHybridMitm (S.hybridFSIdealCont A)) true) +
     PRF.advantage (S.extractHybrid S.derivedEarly)
       (S.hybridToDualPRFLeft sampleExp A.toHybridMitm (S.hybridFSIdealCont A)) +
     PRF.advantage (fun k p => S.expand k p.1 p.2)
       (S.hybridToHsExpandPRF sampleExp A.toHybridMitm (S.hybridFSIdealCont A))) +
    6 * δ + δ_pq)
    (Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage
        (S.hybridToSigForger sampleExp A.toHybridMitm)) +
    Experiment.succProbability
      (S.hybridCollisionExperiment (S.hybridToCVCRHF sampleExp A.toHybridMitm)) +
    (ddhAdvantage q S.g (S.hybridToDDH A.toHybridMitm (S.hybridFSCont A)) +
     KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
       (S.hybridToDualPRFRight sampleExp A.toHybridMitm (S.hybridFSCont A)) +
     PRF.advantage (fun k p => S.expand k p.1 p.2)
       (S.hybridToHsExpandPRF sampleExp A.toHybridMitm (S.hybridFSCont A))) +
    (KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.extractZero
       (PMF.uniformOfFintype K)
       (fun _ k => ProbComp.eval (S.hybridFSToMsExtractKDF sampleExp A k)) +
     PRF.advantage (fun k p => S.expand k p.1 p.2) (S.hybridFSToApExpandPRF sampleExp A)) +
    (ddhAdvantage q S.g (S.hybridToDDH A.toHybridMitm (S.hybridFSIdealCont A)) +
     KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
       (S.hybridToDualPRFRight sampleExp A.toHybridMitm (S.hybridFSIdealCont A)) +
     PRF.advantage (fun k p => S.expand k p.1 p.2)
       (S.hybridToHsExpandPRF sampleExp A.toHybridMitm (S.hybridFSIdealCont A))) +
    6 * δ + 8 / (q : ℝ≥0) + δ_pq)

private noncomputable abbrev hybridBindMinBound
    {PQPK PQSK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type} {q : ℕ}
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    [Fintype PQSS] [Nonempty PQSS] [DecidableEq PQSS]
    [Fintype G] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype D] [DecidableEq PQPK] [DecidableEq PQCT] [DecidableEq G] [DecidableEq R]
    [DecidableEq Aux] [DecidableEq D] [Inhabited Sig]
    (S : TLS13HybridScheme PQPK PQSK PQCT PQSS G q R Aux K D PK SK Sig)
    (sampleExp : ProbComp (ZMod q))
    (M : TLS13HybridScheme.HybridMitm PQPK PQCT G R Aux Sig K PK St₁ St₂)
    (δ δ_pq : ℝ≥0) : ℝ≥0 :=
  min
    (Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (S.hybridToSigForger sampleExp M)) +
    Experiment.succProbability (S.hybridCollisionExperiment (S.hybridToBindCRHF sampleExp M)) +
    Experiment.advantage
      (S.pqKEM.cpaExperiment ($ᵗ PQSS) (S.hybridToPQKEM sampleExp M S.hybridBindCont) false)
      (S.pqKEM.cpaExperiment ($ᵗ PQSS) (S.hybridToPQKEM sampleExp M S.hybridBindCont) true) +
    PRF.advantage (S.extractHybrid S.derivedEarly)
      (S.hybridToDualPRFLeft sampleExp M S.hybridBindCont) +
    PRF.advantage (fun k p => S.expand k p.1 p.2)
      (S.hybridToHsExpandPRF sampleExp M S.hybridBindCont) +
    KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
      S.deriveFinishedKey (PMF.uniformOfFintype K)
      (fun _ fk => ProbComp.eval (S.hybridBindToFkKDF sampleExp M fk)) +
    Experiment.succProbability
      (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (S.hybridBindToMACChoose sampleExp M) (S.hybridBindToMACGuess M)) +
    4 * δ + δ_pq)
    (Experiment.succProbability
      (forgeExperiment S.sigKeyGen (Signer.oneTime (Signer.ofSign S.sigSign))
        (fun pk _ m σ => S.sigVerify pk m σ) freshMessage (S.hybridToSigForger sampleExp M)) +
    Experiment.succProbability (S.hybridCollisionExperiment (S.hybridToBindCRHF sampleExp M)) +
    ddhAdvantage q S.g (S.hybridToDDH M S.hybridBindCont) +
    KDF.dualPRFSecondAdv (S.extractHybrid S.derivedEarly)
      (S.hybridToDualPRFRight sampleExp M S.hybridBindCont) +
    PRF.advantage (fun k p => S.expand k p.1 p.2)
      (S.hybridToHsExpandPRF sampleExp M S.hybridBindCont) +
    KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ())
      S.deriveFinishedKey (PMF.uniformOfFintype K)
      (fun _ fk => ProbComp.eval (S.hybridBindToFkKDF sampleExp M fk)) +
    Experiment.succProbability
      (oneTimeForgeExperiment ($ᵗ K) (fun fk d => pure (S.mac fk d))
        (fun fk d tag => decide (tag = S.mac fk d))
        (S.hybridBindToMACChoose sampleExp M) (S.hybridBindToMACGuess M)) +
    4 * δ + 4 / (q : ℝ≥0) + δ_pq)

/-- Non-vacuity witness on odd-prime `ZMod 7` for zero-error `boolPQKEM`: jointly satisfies
`pqKEM.Correct` (`DeltaCorrect 0`), generator bijectivity, `sampleUnitZMod` `CloseTo`, exact and
`δ_pq = 0` honest-run agreement with nonzero shares, and active FS / transcript-binding
best-of-both-worlds bounds. -/
theorem hybrid_zmod7_nonvacuity (w : ℕ) :
    hybridZMod7Scheme.pqKEM.Correct ∧
    (Function.Bijective fun c : ZMod 7 => c • hybridZMod7Scheme.g) ∧
    CloseTo ((PMF.uniformOfFintype (ZMod 7)ˣ).map Units.val) (ProbComp.eval (zmod7SampleExp w))
      (((6 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) ∧
    (∀ out ∈ (ProbComp.eval hybridZMod7Scheme.honestRun).support,
      ∃ tS ksS, out.serverOutput = some (tS, ksS) ∧ out.clientOutput = some (tS, ksS) ∧
        tS.fin.cv.ch.tradShare ≠ 0 ∧ tS.fin.cv.sh.tradShare ≠ 0) ∧
    Experiment.succProbability hybridZMod7Scheme.honestRunDisagreeExperiment ≤ 0 ∧
    Experiment.advantage
      (hybridZMod7Scheme.tls13HybridFSExperiment trivialHybridFSAdv false)
      (hybridZMod7Scheme.tls13HybridFSExperiment trivialHybridFSAdv true) ≤
      hybridFSMinBound hybridZMod7Scheme (zmod7SampleExp w) trivialHybridFSAdv
        ((6 : ℝ≥0) / 2 ^ w) 0 ∧
    Experiment.succProbability
      (hybridZMod7Scheme.tls13HybridTranscriptBindingExperiment trivialHybridFSAdv.toHybridMitm) ≤
      hybridBindMinBound hybridZMod7Scheme (zmod7SampleExp w) trivialHybridFSAdv.toHybridMitm
        ((6 : ℝ≥0) / 2 ^ w) 0 := by
  have hg : Function.Bijective fun c : ZMod 7 => c • hybridZMod7Scheme.g := by
    simp [hybridZMod7Scheme]
  have hg0 : hybridZMod7Scheme.g ≠ 0 := by decide
  have hSigCorr : hybridZMod7Scheme.SigCorrect := by
    rintro ⟨pk, sk⟩ _ m σ hσ
    simp only [hybridZMod7Scheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
    simp [hybridZMod7Scheme, hσ]
  exact ⟨boolPQKEM_correct, hg, closeTo_zmod7SampleExp w,
    hybridZMod7Scheme.tls13Hybrid_honest_agreement hg0 hSigCorr boolPQKEM_correct,
    hybridZMod7Scheme.tls13Hybrid_honest_delta_agreement hg0 hSigCorr
      boolPQKEM_correct.deltaCorrect_zero,
    hybridZMod7Scheme.tls13Hybrid_fs_adv_le_min boolPQKEM_correct.deltaCorrect_zero hg
      (zmod7SampleExp w) (closeTo_zmod7SampleExp w) trivialHybridFSAdv,
    hybridZMod7Scheme.tls13Hybrid_transcriptBinding_adv_le_min
      boolPQKEM_correct.deltaCorrect_zero hg (zmod7SampleExp w) (closeTo_zmod7SampleExp w)
      trivialHybridFSAdv.toHybridMitm⟩

private theorem succProb_uniform_bool_id :
    Game.succProbability ((PMF.uniformOfFintype Bool).bind fun b => PMF.pure b) =
      (1 / 2 : ℝ≥0) := by
  simp only [Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
    Fintype.card_bool]
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero, ENNReal.toNNReal_inv,
    Nat.cast_ofNat, ENNReal.toNNReal_ofNat, one_div]

private noncomputable def faultyBoolPQKEM : KEM Bool Bool (Bool × Bool) Bool where
  keyGen := do let b ← $ᵗ Bool; return (b, b)
  encaps pk := do let s ← $ᵗ Bool; let fail ← $ᵗ Bool; return ((xor pk s, fail), s)
  decaps sk ct := some (if ct.2 then !xor sk ct.1 else xor sk ct.1)

/-- Negative witness for `KEM.decapsFailExperiment` and `KEM.Correct`: `faultyBoolPQKEM` fails
decapsulation with exact probability `1 / 2` (`0 < 1 / 2 < 1`), refuting `KEM.Correct` while
satisfying `KEM.DeltaCorrect (1 / 2)`. -/
theorem faultyBoolPQKEM_delta_and_not_correct :
    Experiment.succProbability faultyBoolPQKEM.decapsFailExperiment = 1 / 2 ∧
    faultyBoolPQKEM.DeltaCorrect (1 / 2) ∧
    ¬ faultyBoolPQKEM.Correct := by
  have hEval : ProbComp.eval faultyBoolPQKEM.decapsFailExperiment =
      (PMF.uniformOfFintype Bool).bind fun fail => PMF.pure fail := by
    simp only [KEM.decapsFailExperiment, faultyBoolPQKEM, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    trans (PMF.uniformOfFintype Bool).bind fun _ => (PMF.uniformOfFintype Bool).bind fun _ =>
      (PMF.uniformOfFintype Bool).bind fun fail => PMF.pure fail
    · exact congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun s =>
        congrArg (PMF.bind _) (funext fun fail => by cases b <;> cases s <;> cases fail <;> rfl)))
    · simp only [PMF.bind_const]
  have hProb : Experiment.succProbability faultyBoolPQKEM.decapsFailExperiment = 1 / 2 := by
    rw [Experiment.succProbability, hEval]
    exact succProb_uniform_bool_id
  refine ⟨hProb, hProb.le, fun hCorr => ?_⟩
  have hkg : (false, false) ∈ (ProbComp.eval faultyBoolPQKEM.keyGen).support := by
    simp [faultyBoolPQKEM]
  have henc : ((false, true), false) ∈ (ProbComp.eval (faultyBoolPQKEM.encaps false)).support := by
    simp [faultyBoolPQKEM, ProbComp.eval_bind]
  have := hCorr (false, false) hkg ((false, true), false) henc
  simp [faultyBoolPQKEM] at this

private noncomputable def faultyExplicitPKE :
    Protocols.ExplicitCoinPKE Unit Unit Bool Bool (Bool × Bool) where
  keyGen := pure ((), ())
  sampleCoins := $ᵗ Bool
  encDet _ m r := (m, r)
  dec _ ct := some (if ct.2 then !ct.1 else ct.1)

private theorem faultyHybridScheme_encodeCH_injective :
    Function.Injective (fun ch : HybridClientHello Bool (ZMod 7) Bool =>
      [if ch.clientRandom then (1 : Byte) else 0, if ch.pqPK then 1 else 0,
        zmod7Byte ch.tradShare]) := fun ⟨r₁, p₁, g₁⟩ ⟨r₂, p₂, g₂⟩ h => by
  simp only [List.cons.injEq, and_true] at h
  have hr : r₁ = r₂ := by cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
  have hp : p₁ = p₂ := by cases p₁ <;> cases p₂ <;> first | rfl | exact absurd h.2.1 (by simp)
  rw [hr, hp, zmod7Byte_injective h.2.2]

private theorem faultyHybridScheme_encodeSH_injective :
    Function.Injective (fun sh : HybridServerHello (Bool × Bool) (ZMod 7) Bool =>
      [if sh.serverRandom then (1 : Byte) else 0, if sh.pqCT.1 then 1 else 0,
        if sh.pqCT.2 then 1 else 0, zmod7Byte sh.tradShare]) :=
  fun ⟨r₁, ⟨c₁, f₁⟩, g₁⟩ ⟨r₂, ⟨c₂, f₂⟩, g₂⟩ h => by
    simp only [List.cons.injEq, and_true] at h
    have hr : r₁ = r₂ := by cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
    have hc : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> first | rfl | exact absurd h.2.1 (by simp)
    have hf : f₁ = f₂ := by cases f₁ <;> cases f₂ <;> first | rfl | exact absurd h.2.2.1 (by simp)
    rw [hr, hc, hf, zmod7Byte_injective h.2.2.2]

private theorem boolByte_injective :
    Function.Injective (fun b : Bool => [if b then (1 : Byte) else 0]) := fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private noncomputable def faultyHybridScheme :
    TLS13HybridScheme Bool Bool (Bool × Bool) Bool (ZMod 7) 7 Bool Unit Bool Bool Unit Unit Bool
    where
  group := .x25519MLKEM768
  pqKEM := faultyBoolPQKEM
  g := 1
  earlySecret := false
  emptyHash := false
  extractHybrid _ ssPQ _ := ssPQ
  extractZero k := k
  deriveFinishedKey k := k
  expand k _ _ := k
  hash _ := false
  digestBytes d := [if d then 1 else 0]
  digestBytes_injective := boolByte_injective
  mac fk _ := fk
  sigKeyGen := pure ((), ())
  sigSign _ _ := pure false
  sigVerify _ _ σ := !σ
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch =>
        [if ch.clientRandom then 1 else 0, if ch.pqPK then 1 else 0, zmod7Byte ch.tradShare]
      encodeSH := fun sh =>
        [if sh.serverRandom then 1 else 0, if sh.pqCT.1 then 1 else 0,
          if sh.pqCT.2 then 1 else 0, zmod7Byte sh.tradShare]
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => [if k then 1 else 0]
      encodeCH_injective := faultyHybridScheme_encodeCH_injective
      encodeSH_injective := faultyHybridScheme_encodeSH_injective
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := boolByte_injective
      encodeTag_injective := boolByte_injective
      encodeCH_lt := fun _ => show 3 < 256 ^ 3 by decide
      encodeSH_lt := fun _ => show 4 < 256 ^ 3 by decide
      encodeAux_lt := fun _ => show 0 < 256 ^ 3 by decide
      encodeSig_lt := fun _ => show 1 < 256 ^ 3 by decide
      encodeTag_lt := fun _ => show 1 < 256 ^ 3 by decide }

private def flipFinishedOnFailAdv :
    TLS13HybridScheme.HybridFSAdversary Bool (Bool × Bool) (ZMod 7) Bool Unit Bool Bool
      Unit Unit Unit (Bool × Bool) where
  phase1 _ ch := pure (ch, ())
  phase2 _ flOpt :=
    match flOpt with
    | none => pure (⟨⟨false, (false, false), 1⟩, (), (), false, false⟩, (false, false))
    | some fl =>
      if fl.sh.pqCT.2 then
        pure ({ fl with finished := !fl.finished }, (true, !fl.finished))
      else
        pure (fl, (false, false))
  phase3 st₂ _ out :=
    pure (if st₂.1 then decide (out.map Prod.fst = some st₂.2) else false)

private theorem faultyHybrid_bind6_eq {α : Type} (g : Bool → PMF α)
    (f : Bool → (ZMod 7)ˣ → (ZMod 7)ˣ → Bool → Bool → Bool → Bool → PMF α)
    (hf : ∀ b x y rc rs s fail, f b x y rc rs s fail = g fail) :
    ((PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype (ZMod 7)ˣ).bind fun x =>
      (PMF.uniformOfFintype (ZMod 7)ˣ).bind fun y => (PMF.uniformOfFintype Bool).bind fun rc =>
        (PMF.uniformOfFintype Bool).bind fun rs => (PMF.uniformOfFintype Bool).bind fun s =>
          (PMF.uniformOfFintype Bool).bind fun fail => f b x y rc rs s fail) =
      (PMF.uniformOfFintype Bool).bind g := by
  trans (PMF.uniformOfFintype Bool).bind fun _ => (PMF.uniformOfFintype (ZMod 7)ˣ).bind fun _ =>
    (PMF.uniformOfFintype (ZMod 7)ˣ).bind fun _ => (PMF.uniformOfFintype Bool).bind fun _ =>
      (PMF.uniformOfFintype Bool).bind fun _ => (PMF.uniformOfFintype Bool).bind fun _ =>
        (PMF.uniformOfFintype Bool).bind g
  · exact congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun x =>
      congrArg (PMF.bind _) (funext fun y => congrArg (PMF.bind _) (funext fun rc =>
        congrArg (PMF.bind _) (funext fun rs => congrArg (PMF.bind _) (funext fun s =>
          congrArg (PMF.bind _) (funext fun fail => hf b x y rc rs s fail)))))))
  · simp only [PMF.bind_const]

/-- Positive `δ_pq > 0` instantiation plus negative honest-disagreement witness on
`faultyHybridScheme` (`δ_pq = 1 / 2`): instantiates `tls13Hybrid_honest_delta_agreement`,
`tls13Hybrid_fs_adv_le_min`, and `tls13Hybrid_transcriptBinding_adv_le_min` despite
`¬ pqKEM.Correct`, and proves exact `honestRunDisagreeExperiment = 1 / 2`. -/
theorem faultyHybrid_delta_and_disagree_witness (w : ℕ) :
    ¬ faultyHybridScheme.pqKEM.Correct ∧
    Experiment.succProbability faultyHybridScheme.honestRunDisagreeExperiment = 1 / 2 ∧
    Experiment.succProbability faultyHybridScheme.honestRunDisagreeExperiment ≤ 1 / 2 ∧
    Experiment.advantage
      (faultyHybridScheme.tls13HybridFSExperiment flipFinishedOnFailAdv false)
      (faultyHybridScheme.tls13HybridFSExperiment flipFinishedOnFailAdv true) ≤
      hybridFSMinBound faultyHybridScheme (zmod7SampleExp w) flipFinishedOnFailAdv
        ((6 : ℝ≥0) / 2 ^ w) (1 / 2) ∧
    Experiment.succProbability
      (faultyHybridScheme.tls13HybridTranscriptBindingExperiment
        flipFinishedOnFailAdv.toHybridMitm) ≤
      hybridBindMinBound faultyHybridScheme (zmod7SampleExp w) flipFinishedOnFailAdv.toHybridMitm
        ((6 : ℝ≥0) / 2 ^ w) (1 / 2) := by
  have hg : Function.Bijective fun c : ZMod 7 => c • faultyHybridScheme.g := by
    simp [faultyHybridScheme]
  have hg0 : faultyHybridScheme.g ≠ 0 := by decide
  have hδ := faultyBoolPQKEM_delta_and_not_correct.2.1
  have hSigCorr : faultyHybridScheme.SigCorrect := by
    rintro ⟨_, _⟩ _ m σ hσ
    simp only [faultyHybridScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
    simp [faultyHybridScheme, hσ]
  have hEval : ProbComp.eval faultyHybridScheme.honestRunDisagreeExperiment =
      (PMF.uniformOfFintype Bool).bind fun fail => PMF.pure fail := by
    simp only [TLS13HybridScheme.honestRunDisagreeExperiment, TLS13HybridScheme.honestRun,
      TLS13HybridScheme.serverRespond, TLS13HybridScheme.clientFinish,
      TLS13HybridScheme.clientInit, TLS13HybridScheme.deriveKeySchedule, faultyHybridScheme,
      faultyBoolPQKEM, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, smul_eq_mul, mul_one, Units.ne_zero, mul_eq_zero,
      or_self, ↓reduceIte, Bool.not_false, Bool.true_and]
    exact faultyHybrid_bind6_eq _ _ fun b _ _ _ _ s fail => by
      cases b <;> cases s <;> cases fail <;> simp
  have hDis :
      Experiment.succProbability faultyHybridScheme.honestRunDisagreeExperiment = 1 / 2 := by
    rw [Experiment.succProbability, hEval]
    exact succProb_uniform_bool_id
  exact ⟨faultyBoolPQKEM_delta_and_not_correct.2.2, hDis,
    faultyHybridScheme.tls13Hybrid_honest_delta_agreement hg0 hSigCorr hδ,
    faultyHybridScheme.tls13Hybrid_fs_adv_le_min hδ hg
      (zmod7SampleExp w) (closeTo_zmod7SampleExp w) flipFinishedOnFailAdv,
    faultyHybridScheme.tls13Hybrid_transcriptBinding_adv_le_min hδ hg
      (zmod7SampleExp w) (closeTo_zmod7SampleExp w) flipFinishedOnFailAdv.toHybridMitm⟩

private noncomputable def faultyMLKEMTransform :
    KEM Unit (Protocols.MLKEMTransform.DecapsKey Unit Unit Unit Bool) (Bool × Bool) Bool :=
  Protocols.KEM.HybridCombiner.mlkemTransformKEM faultyExplicitPKE ($ᵗ Bool) (pure false)
    (fun p => (p.1, p.1)) (fun _ => ()) (fun p => p.1)

private noncomputable def faultyMLKEMHybridScheme :
    TLS13HybridScheme Unit (Protocols.MLKEMTransform.DecapsKey Unit Unit Unit Bool) (Bool × Bool)
      Bool (ZMod 7) 7 Bool Unit Bool Bool Unit Unit Bool :=
  { faultyHybridScheme with
    pqKEM := faultyMLKEMTransform
    wire :=
      { faultyHybridScheme.wire with
        encodeCH := fun ch => [if ch.clientRandom then 1 else 0, zmod7Byte ch.tradShare]
        encodeCH_injective := fun ⟨r₁, ⟨⟩, g₁⟩ ⟨r₂, ⟨⟩, g₂⟩ h => by
          simp only [List.cons.injEq, and_true] at h
          have hr : r₁ = r₂ := by cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
          rw [hr, zmod7Byte_injective h.2]
        encodeCH_lt := fun _ => show 2 < 256 ^ 3 by decide } }

/-- Positive `δ_pq = 1 / 2 > 0` witness exercising `mlkemTransformKEM_deltaCorrect`,
`KEM.DeltaCorrect.mono`, and `TLS13HybridScheme.tls13Hybrid_mlkemTransform_honest_delta_agreement`
on `faultyMLKEMHybridScheme` (while refuting exact `KEM.Correct`). -/
theorem faultyMLKEMTransform_delta_agreement_witness :
    faultyMLKEMTransform.DeltaCorrect (1 / 2) ∧
    faultyMLKEMTransform.DeltaCorrect (3 / 4) ∧
    ¬ faultyMLKEMTransform.Correct ∧
    Experiment.succProbability faultyMLKEMHybridScheme.honestRunDisagreeExperiment ≤ 1 / 2 := by
  have hpke : Experiment.succProbability (do
      let (pk, sk) ← faultyExplicitPKE.keyGen
      let m ← $ᵗ Bool
      return decide (faultyExplicitPKE.dec sk
        (faultyExplicitPKE.encDet pk m ((fun p : Bool × Unit => (p.1, p.1))
          (m, (fun _ : Unit => ()) pk)).2) ≠ some m)) ≤ 1 / 2 := by
    have hEq : ProbComp.eval (do
        let (pk, sk) ← faultyExplicitPKE.keyGen
        let m ← $ᵗ Bool
        return decide (faultyExplicitPKE.dec sk
          (faultyExplicitPKE.encDet pk m ((fun p : Bool × Unit => (p.1, p.1))
            (m, (fun _ : Unit => ()) pk)).2) ≠ some m)) =
        (PMF.uniformOfFintype Bool).bind fun m => PMF.pure m := by
      simp only [faultyExplicitPKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun m => by cases m <;> rfl)
    rw [Experiment.succProbability, hEq, succProb_uniform_bool_id]
  have hδ : faultyMLKEMTransform.DeltaCorrect (1 / 2) :=
    Protocols.KEM.HybridCombiner.mlkemTransformKEM_deltaCorrect faultyExplicitPKE ($ᵗ Bool)
      (pure false) (fun p => (p.1, p.1)) (fun _ => ()) (fun p => p.1) hpke
  have hNotCorr : ¬ faultyMLKEMTransform.Correct := fun hCorr => by
    have hkg : ((), ⟨(), (), (), false⟩) ∈ (ProbComp.eval faultyMLKEMTransform.keyGen).support := by
      simp [faultyMLKEMTransform, Protocols.KEM.HybridCombiner.mlkemTransformKEM,
        Protocols.MLKEMTransform.keyGenWith, faultyExplicitPKE]
    have henc :
        ((true, true), true) ∈ (ProbComp.eval (faultyMLKEMTransform.encaps ())).support := by
      simp [faultyMLKEMTransform, Protocols.KEM.HybridCombiner.mlkemTransformKEM,
        Protocols.MLKEMTransform.encapsWith, faultyExplicitPKE]
    have := hCorr _ hkg _ henc
    have hdec := Protocols.MLKEMTransform.decapsWith_eq faultyExplicitPKE
      (fun p : Bool × Unit => (p.1, p.1)) (fun p : Bool × (Bool × Bool) => p.1)
      ⟨(), (), (), false⟩ (true, true) (m' := false) rfl
    simp only [faultyMLKEMTransform, Protocols.KEM.HybridCombiner.mlkemTransformKEM,
      Option.some.injEq] at this
    rw [hdec] at this
    simp [faultyExplicitPKE] at this
  have hSigCorr : faultyMLKEMHybridScheme.SigCorrect := by
    rintro ⟨_, _⟩ _ m σ hσ
    simp only [faultyMLKEMHybridScheme, faultyHybridScheme, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hσ
    simp [faultyMLKEMHybridScheme, faultyHybridScheme, hσ]
  exact ⟨hδ, hδ.mono (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)), hNotCorr,
    TLS13HybridScheme.tls13Hybrid_mlkemTransform_honest_delta_agreement
      faultyExplicitPKE ($ᵗ Bool) (pure false) (fun p => (p.1, p.1)) (fun _ => ()) (fun p => p.1)
      faultyMLKEMHybridScheme rfl (by decide) hSigCorr hpke⟩

/-- Negative witness showing `+ δ_pq` is necessary in `tls13Hybrid_fs_adv_le_*`: on
`faultyHybridScheme`, `flipFinishedOnFailAdv` forwards `tCV` and `certVerify` unchanged and flips
`finished` only on the decapsulation-failure event `ct.2 = true`, achieving exact FS advantage
`1 / 4 > 0`. -/
theorem faultyHybrid_decapsFailure_fs_adv_pos :
    Experiment.advantage
      (faultyHybridScheme.tls13HybridFSExperiment flipFinishedOnFailAdv false)
      (faultyHybridScheme.tls13HybridFSExperiment flipFinishedOnFailAdv true) = 1 / 4 := by
  have hReal : ProbComp.eval
      (faultyHybridScheme.tls13HybridFSExperiment flipFinishedOnFailAdv false) =
      (PMF.uniformOfFintype Bool).bind fun fail => PMF.pure fail := by
    simp only [TLS13HybridScheme.tls13HybridFSExperiment, TLS13HybridScheme.serverRespond,
      TLS13HybridScheme.clientFinish, TLS13HybridScheme.clientInit,
      TLS13HybridScheme.deriveKeySchedule, faultyHybridScheme, faultyBoolPQKEM,
      flipFinishedOnFailAdv, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, smul_eq_mul, mul_one, Units.ne_zero, mul_eq_zero,
      or_self, Option.map_some, Bool.false_eq_true, ↓reduceIte]
    exact faultyHybrid_bind6_eq _ _ fun b _ _ _ _ s fail => by
      cases b <;> cases s <;> cases fail <;> simp
  have hIdeal : ProbComp.eval
      (faultyHybridScheme.tls13HybridFSExperiment flipFinishedOnFailAdv true) =
      (PMF.uniformOfFintype Bool).bind fun fail =>
        (PMF.uniformOfFintype Bool).bind fun kc => PMF.pure (fail && kc) := by
    simp only [TLS13HybridScheme.tls13HybridFSExperiment, TLS13HybridScheme.serverRespond,
      TLS13HybridScheme.clientFinish, TLS13HybridScheme.clientInit,
      TLS13HybridScheme.deriveKeySchedule, faultyHybridScheme, faultyBoolPQKEM,
      flipFinishedOnFailAdv, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, smul_eq_mul, mul_one, Units.ne_zero, mul_eq_zero,
      or_self, Option.map_some, ↓reduceIte]
    refine faultyHybrid_bind6_eq _ _ fun b _ _ _ _ s fail => ?_
    cases b <;> cases s <;> cases fail <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.pure_bind, Units.ne_zero, or_self, Bool.true_and, Bool.false_and,
        Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, decide_true,
        Option.some.injEq, PMF.bind_const]
    all_goals
      ext out
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool]
      rw [tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
      cases out <;> simp [add_comm]
  have hI : Game.succProbability ((PMF.uniformOfFintype Bool).bind fun fail =>
      (PMF.uniformOfFintype Bool).bind fun kc => PMF.pure (fail && kc)) = 1 / 4 := by
    simp only [Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      Fintype.card_bool]
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [Bool.true_and, Bool.false_and, Bool.true_eq_false, ↓reduceIte, mul_zero, tsum_zero,
      add_zero]
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_inv, Nat.cast_ofNat, ENNReal.toNNReal_ofNat]
    norm_num
  rw [Experiment.advantage, hReal, hIdeal]
  ext
  rw [Game.coe_advantage, succProb_uniform_bool_id, hI]
  norm_num

/-! ## 6. Word-Level Asymptotic Non-Vacuity Witness (`Asymptotic.lean`) -/

private noncomputable def sampleLenKEMKG (_ : ℕ) : ProbComp (List Bool × List Bool) :=
  pure ([], [])

private noncomputable def sampleLenKEMEnc (n : ℕ) (_ : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  return (k, [])

private def zeroTranscriptHash (_ : ℕ) (_ : List Bool) : List Bool := [false]

private def leftProjWord (a _ : List Bool) : List Bool := a

private def inputReadDist : Distinguisher :=
  fun _ w => pure (decide (w.take 1 = [true]))

/-- Joint satisfiability witness for all structural, length, and uniform PPT hypotheses of
`Asymptotic.lean`, instantiating `advantage_tls13HybridWord_le_pq`,
`advantage_tls13HybridWord_le_trad`, and all 5 uniform reduction certificates on an input-reading
distinguisher `inputReadDist`. -/
theorem asymptotic_word_nonvacuity (n : ℕ) :
    (Game.advantage
        (ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG sampleLenKEMEnc
          sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord leftProjWord
          inputReadDist n))
        (ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG sampleLenKEMEnc
          sampleLenKEMKG sampleLenKEMEnc id inputReadDist n)) ≤
      Game.advantage
        (ProbComp.eval (Encryption.kemRealGame sampleLenKEMKG sampleLenKEMEnc
          (hybridWordToPQKEM sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord
            leftProjWord inputReadDist) n))
        (ProbComp.eval (Encryption.kemIdealGame id sampleLenKEMKG sampleLenKEMEnc
          (hybridWordToPQKEM sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord
            leftProjWord inputReadDist) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame id leftProjWord
          (hybridWordToDualPRFLeft sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash leftProjWord inputReadDist) n))
        (ProbComp.eval (prfIdealGame id id
          (hybridWordToDualPRFLeft sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash leftProjWord inputReadDist) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 2) leftProjWord
          (hybridWordToExpandPRF sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash id inputReadDist) n))
        (ProbComp.eval (prfIdealGame (fun _ => 2) id
          (hybridWordToExpandPRF sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash id inputReadDist) n))) ∧
    (Game.advantage
        (ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG sampleLenKEMEnc
          sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord leftProjWord
          inputReadDist n))
        (ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG sampleLenKEMEnc
          sampleLenKEMKG sampleLenKEMEnc id inputReadDist n)) ≤
      Game.advantage
        (ProbComp.eval (Encryption.kemRealGame sampleLenKEMKG sampleLenKEMEnc
          (hybridWordToTradKEM sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord
            leftProjWord inputReadDist) n))
        (ProbComp.eval (Encryption.kemIdealGame id sampleLenKEMKG sampleLenKEMEnc
          (hybridWordToTradKEM sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord
            leftProjWord inputReadDist) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame id (Function.swap leftProjWord)
          (hybridWordToDualPRFRight sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash leftProjWord inputReadDist) n))
        (ProbComp.eval (prfIdealGame id id
          (hybridWordToDualPRFRight sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash leftProjWord inputReadDist) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 2) leftProjWord
          (hybridWordToExpandPRF sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash id inputReadDist) n))
        (ProbComp.eval (prfIdealGame (fun _ => 2) id
          (hybridWordToExpandPRF sampleLenKEMKG sampleLenKEMEnc sampleLenKEMKG sampleLenKEMEnc
            zeroTranscriptHash id inputReadDist) n))) ∧
    IsPPT encBool (hybridWordToPQKEM sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash
      leftProjWord leftProjWord inputReadDist) ∧
    IsOraclePPT encBool (hybridWordToDualPRFLeft sampleLenKEMKG sampleLenKEMEnc
      sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord inputReadDist) ∧
    IsPPT encBool (hybridWordToTradKEM sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash
      leftProjWord leftProjWord inputReadDist) ∧
    IsOraclePPT encBool (hybridWordToDualPRFRight sampleLenKEMKG sampleLenKEMEnc
      sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord inputReadDist) ∧
    IsOraclePPT encBool (hybridWordToExpandPRF sampleLenKEMKG sampleLenKEMEnc
      sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash id inputReadDist) := by
  have hKEMLen : ∀ m, ∀ keys ∈ (ProbComp.eval (sampleLenKEMKG m)).support,
      ∀ enc ∈ (ProbComp.eval (sampleLenKEMEnc m keys.1)).support, enc.1.length = m := by
    intro m keys _ enc henc
    simp only [sampleLenKEMEnc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at henc
    rcases henc with ⟨k, hk, rfl⟩
    exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList m ▸ hk)
  have hThLen : ∀ m tr,
      (zeroTranscriptHash m (encHybridPublicTranscript tr)).length = (fun _ => 1) m :=
    fun _ _ => rfl
  have hExtLen : ∀ k q, q.length = k.length → (leftProjWord k q).length = k.length :=
    fun _ _ _ => rfl
  have hExtRLen : ∀ k q, q.length = k.length →
      (Function.swap leftProjWord k q).length = k.length :=
    fun _ _ h => h
  have hExpLen : ∀ k q, q.length = (fun _ => 1) k.length + 1 →
      (leftProjWord k q).length = id k.length :=
    fun _ _ _ => rfl
  have hKG : IsPPTOn encUnary (encProd encBits encBits) sampleLenKEMKG := by
    unfold sampleLenKEMKG; realize_ppt
  have hEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => sampleLenKEMEnc p.1 p.2) := by
    unfold sampleLenKEMEnc; realize_ppt
  have hTh : ComputableInPolyTime (fun p : ℕ × List Bool => zeroTranscriptHash p.1 p.2)
      (encProd encUnary encBits) encBits := by
    unfold zeroTranscriptHash; realize_ppt
  have hProj : ComputableInPolyTime (fun p : List Bool × List Bool => leftProjWord p.1 p.2)
      (encProd encBits encBits) encBits := by
    unfold leftProjWord; realize_ppt
  have hOut : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by realize_ppt
  have hA : IsPPT encBool inputReadDist := by
    unfold inputReadDist; realize_ppt
  exact ⟨advantage_tls13HybridWord_le_pq hKEMLen hThLen hExtLen hExpLen inputReadDist n,
    advantage_tls13HybridWord_le_trad hKEMLen hThLen hExtRLen hExpLen inputReadDist n,
    isPPT_hybridWordToPQKEM hKG hEnc hTh hProj hProj hA,
    isOraclePPT_hybridWordToDualPRFLeft hKG hEnc hKG hEnc hTh hProj hA,
    isPPT_hybridWordToTradKEM hKG hEnc hTh hProj hProj hA,
    isOraclePPT_hybridWordToDualPRFRight hKG hEnc hKG hEnc hTh hProj hA,
    isOraclePPT_hybridWordToExpandPRF hKG hEnc hKG hEnc hTh hOut hA⟩

private noncomputable def constLenKEMEnc (kLen : ℕ) (_ : ℕ) (_ : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList kLen
  return (k, [])

private theorem constLenKEMEnc_len (kLen : ℕ) :
    ∀ m, ∀ keys ∈ (ProbComp.eval (sampleLenKEMKG m)).support,
      ∀ enc ∈ (ProbComp.eval (constLenKEMEnc kLen m keys.1)).support, enc.1.length = kLen := by
  intro m keys _ enc henc
  simp only [constLenKEMEnc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at henc
  rcases henc with ⟨k, hk, rfl⟩
  rw [BitString.eval_sampleList] at hk
  exact BitString.length_of_mem_support_uniformList hk

/-- Positive and negative witnesses for `Asymptotic.lean` decoupled length schedules:
1. `tls13HybridWord_ecdhePQ_bestOfBothWorlds` instantiates on NIST P-256 (`Desc = Unit`,
   `tradLen = fun _ => 256`) on the PQ branch, whereas requiring `∀ n w, (H ((), w)).length = n`
   is provably `False`.
2. `tls13HybridWord_bestOfBothWorlds_indistinguishable` instantiates with a constant 256-bit PQ KEM
   (`pqLen = fun _ => 256`, matching FIPS 203 ML-KEM shared secrets) on the classical branch,
   whereas requiring `enc.1.length = n` is provably `False`. -/
theorem asymptotic_decoupled_length_witnesses
    {extract expand : List Bool → List Bool → List Bool}
    (hExp : PseudorandomFunctionOver (fun _ => 2) id expand) :
    ((Encryption.KEMINDCPA id sampleLenKEMKG sampleLenKEMEnc ∧
        PseudorandomFunctionOver (fun _ => 256) id extract) →
      Game.Indistinguishable
        (fun A n => ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG sampleLenKEMEnc
          (P256.p256GroupFamily.elGamalKeyGenProb fun _ => ())
          (P256.p256GroupFamily.hashedElGamalEncapsProb (fun _ => List.replicate 256 false)
            fun _ => ())
          zeroTranscriptHash extract expand A n))
        (fun A n => ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG sampleLenKEMEnc
          (P256.p256GroupFamily.elGamalKeyGenProb fun _ => ())
          (P256.p256GroupFamily.hashedElGamalEncapsProb (fun _ => List.replicate 256 false)
            fun _ => ())
          id A n))
        (IsPPT encBool)) ∧
    (¬ ∃ H : P256.p256GroupFamily.Desc × List Bool → List Bool,
      ∀ n w, (H ((), w)).length = n) ∧
    ((Encryption.KEMINDCPA id sampleLenKEMKG sampleLenKEMEnc ∧
        PseudorandomFunctionOver (fun _ => 256) id (Function.swap extract)) →
      Game.Indistinguishable
        (fun A n => ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG (constLenKEMEnc 256)
          sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash extract expand A n))
        (fun A n => ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG (constLenKEMEnc 256)
          sampleLenKEMKG sampleLenKEMEnc id A n))
        (IsPPT encBool)) ∧
    (¬ ∀ n, ∀ keys ∈ (ProbComp.eval (sampleLenKEMKG n)).support,
      ∀ enc ∈ (ProbComp.eval (constLenKEMEnc 256 n keys.1)).support, enc.1.length = n) := by
  have hKG : IsPPTOn encUnary (encProd encBits encBits) sampleLenKEMKG := by
    unfold sampleLenKEMKG; realize_ppt
  have hEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => sampleLenKEMEnc p.1 p.2) := by
    unfold sampleLenKEMEnc; realize_ppt
  have hEnc256 : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => constLenKEMEnc 256 p.1 p.2) := by
    unfold constLenKEMEnc; realize_ppt
  have hTh : ComputableInPolyTime (fun p : ℕ × List Bool => zeroTranscriptHash p.1 p.2)
      (encProd encUnary encBits) encBits := by
    unfold zeroTranscriptHash; realize_ppt
  have hOut : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by realize_ppt
  have hLenN : ∀ m, ∀ keys ∈ (ProbComp.eval (sampleLenKEMKG m)).support,
      ∀ enc ∈ (ProbComp.eval (sampleLenKEMEnc m keys.1)).support, enc.1.length = m := by
    intro m keys _ enc henc
    simp only [sampleLenKEMEnc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at henc
    rcases henc with ⟨k, hk, rfl⟩
    rw [BitString.eval_sampleList] at hk
    exact BitString.length_of_mem_support_uniformList hk
  refine ⟨fun hPQ => tls13HybridWord_ecdhePQ_bestOfBothWorlds (Or.inl hPQ) hExp hKG hEnc
      (.const (List.replicate 256 false)) (.const ()) (fun _ _ => List.length_replicate)
      hTh hOut hLenN (fun _ _ => rfl),
    fun ⟨H, hH⟩ => by have h0 := hH 0 []; have h1 := hH 1 []; omega,
    fun hTrad => tls13HybridWord_bestOfBothWorlds_indistinguishable (Or.inr hTrad) hExp
      hKG hEnc256 hKG hEnc hTh hOut (constLenKEMEnc_len 256) hLenN (fun _ _ => rfl),
    fun hBad => by
      have hkg : ([], []) ∈ (ProbComp.eval (sampleLenKEMKG 0)).support := by
        simp [sampleLenKEMKG, ProbComp.eval_pure]
      obtain ⟨enc, henc⟩ := (ProbComp.eval (constLenKEMEnc 256 0 [])).support_nonempty
      have h256 := constLenKEMEnc_len 256 0 ([], []) hkg enc henc
      have h0 := hBad 0 ([], []) hkg enc henc
      omega⟩

/-! ## 7. Checked Negative Witnesses for All Security Games -/

/-- Negative witness for `selfieCollisionExperiment`: colliding `selfieBoolScheme.hash` yields
exact collision probability `1`. -/
theorem selfieCollision_attack_prob_one :
    Experiment.succProbability
      (selfieBoolScheme.selfieCollisionExperiment (pure ([0], [1]))) = 1 := by
  have hEval : ProbComp.eval
      (selfieBoolScheme.selfieCollisionExperiment (pure ([0], [1]))) = PMF.pure true := by
    simp only [PSKHandshakeScheme.selfieCollisionExperiment, selfieBoolScheme,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    congr 1
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

/-- Negative witness for `hybridCollisionExperiment`: colliding `hybridZMod7Scheme.hash` yields
exact collision probability `1`. -/
theorem hybridCollision_attack_prob_one :
    Experiment.succProbability
      (hybridZMod7Scheme.hybridCollisionExperiment (pure ([0], [1]))) = 1 := by
  have hEval : ProbComp.eval
      (hybridZMod7Scheme.hybridCollisionExperiment (pure ([0], [1]))) = PMF.pure true := by
    simp only [TLS13HybridScheme.hybridCollisionExperiment, hybridZMod7Scheme,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    congr 1
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

private noncomputable def brokenAuthHybridScheme :
    TLS13HybridScheme Bool Bool Bool Bool (ZMod 7) 7 Bool Bool Bool Bool Unit Unit Bool where
  group := .x25519MLKEM768
  pqKEM := boolPQKEM
  g := 1
  earlySecret := false
  emptyHash := false
  extractHybrid _ _ _ := false
  extractZero _ := false
  deriveFinishedKey _ := false
  expand _ _ _ := false
  hash _ := false
  digestBytes d := [if d then 1 else 0]
  digestBytes_injective a b h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  mac _ _ := false
  sigKeyGen := pure ((), ())
  sigSign _ _ := pure false
  sigVerify _ _ _ := true
  serverEE := false
  serverCert := false
  wire :=
    { encodeCH := fun ch =>
        [if ch.clientRandom then 1 else 0, if ch.pqPK then 1 else 0, zmod7Byte ch.tradShare]
      encodeSH := fun sh =>
        [if sh.serverRandom then 1 else 0, if sh.pqCT then 1 else 0, zmod7Byte sh.tradShare]
      encodeAux := fun b => [if b then 1 else 0]
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => [if k then 1 else 0]
      encodeCH_injective := fun a b h => by
        cases a; cases b
        rename_i r₁ p₁ g₁ r₂ p₂ g₂
        simp only [List.cons.injEq, and_true] at h
        have hr : r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
        have hp : p₁ = p₂ := by
          cases p₁ <;> cases p₂ <;> first | rfl | exact absurd h.2.1 (by simp)
        have hg : g₁ = g₂ := zmod7Byte_injective h.2.2
        subst hr; subst hp; subst hg; rfl
      encodeSH_injective := fun a b h => by
        cases a; cases b
        rename_i r₁ p₁ g₁ r₂ p₂ g₂
        simp only [List.cons.injEq, and_true] at h
        have hr : r₁ = r₂ := by
          cases r₁ <;> cases r₂ <;> first | rfl | exact absurd h.1 (by simp)
        have hp : p₁ = p₂ := by
          cases p₁ <;> cases p₂ <;> first | rfl | exact absurd h.2.1 (by simp)
        have hg : g₁ = g₂ := zmod7Byte_injective h.2.2
        subst hr; subst hp; subst hg; rfl
      encodeAux_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

private def flipEEMitm :
    TLS13HybridScheme.HybridMitm Bool Bool (ZMod 7) Bool Bool Bool Bool Unit Unit Unit where
  phase1 _ ch := pure (ch, ())
  phase2 _ flOpt :=
    let fl := flOpt.getD ⟨⟨false, false, 1⟩, false, false, false, false⟩
    pure ({ fl with ee := !fl.ee }, ())

/-- Negative witness for `tls13HybridTranscriptBindingExperiment`: when signature and MAC
verification are trivial (`brokenAuthHybridScheme`), flipping `EncryptedExtensions` breaks
transcript binding with exact probability `1`. -/
theorem tls13HybridTranscriptBinding_attack_prob_one :
    Experiment.succProbability
      (brokenAuthHybridScheme.tls13HybridTranscriptBindingExperiment flipEEMitm) = 1 := by
  have hEval : ProbComp.eval
      (brokenAuthHybridScheme.tls13HybridTranscriptBindingExperiment flipEEMitm) =
      PMF.pure true := by
    simp only [TLS13HybridScheme.tls13HybridTranscriptBindingExperiment,
      TLS13HybridScheme.serverRespond, TLS13HybridScheme.clientFinish,
      TLS13HybridScheme.clientInit, TLS13HybridScheme.deriveKeySchedule,
      brokenAuthHybridScheme, boolPQKEM, flipEEMitm, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, smul_eq_mul, mul_one, Units.ne_zero, mul_eq_zero,
      or_self, Option.map_some, Option.getD_some, Bool.not_false, Bool.true_and, decide_true,
      ↓reduceIte]
    have hne : ∀ (rC rS : Bool) (b s : Bool) (x y : (ZMod 7)ˣ),
        decide (some (⟨⟨⟨⟨rC, b, (x : ZMod 7)⟩, ⟨rS, b ^^ s, (y : ZMod 7)⟩, false, false⟩,
            false⟩, false⟩ : HybridFullTranscript Bool Bool (ZMod 7) Bool Bool Bool Bool) ≠
          some ⟨⟨⟨⟨rC, b, (x : ZMod 7)⟩, ⟨rS, b ^^ s, (y : ZMod 7)⟩, true, false⟩,
            false⟩, false⟩) = true := by
      intro _ _ _ _ _ _
      rw [decide_eq_true_eq]
      intro h
      cases h
    simp_rw [hne, PMF.bind_const]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

private def checkFirstKeyFalseAdv :
    TLS13HybridScheme.HybridFSAdversary Bool Bool (ZMod 7) Bool Bool Bool Bool Unit Unit Unit
      Unit where
  phase1 _ ch := pure (ch, ())
  phase2 _ flOpt := pure (flOpt.getD ⟨⟨false, false, 1⟩, false, false, false, false⟩, ())
  phase3 _ _ out := pure (decide (out.map Prod.fst = some false))

/-- Negative witness for `tls13HybridFSExperiment`: when application traffic keys are constant
`false` (`brokenAuthHybridScheme`), `checkFirstKeyFalseAdv` achieves exact advantage `1 / 2`. -/
theorem tls13HybridFS_attack_adv_eq_half :
    Experiment.advantage
      (brokenAuthHybridScheme.tls13HybridFSExperiment checkFirstKeyFalseAdv false)
      (brokenAuthHybridScheme.tls13HybridFSExperiment checkFirstKeyFalseAdv true) = 1 / 2 := by
  have hReal : ProbComp.eval
      (brokenAuthHybridScheme.tls13HybridFSExperiment checkFirstKeyFalseAdv false) =
      PMF.pure true := by
    simp only [TLS13HybridScheme.tls13HybridFSExperiment, TLS13HybridScheme.serverRespond,
      TLS13HybridScheme.clientFinish, TLS13HybridScheme.clientInit,
      TLS13HybridScheme.deriveKeySchedule, brokenAuthHybridScheme, boolPQKEM,
      checkFirstKeyFalseAdv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      smul_eq_mul, mul_one, Units.ne_zero, mul_eq_zero, or_self, Option.map_some, Option.getD_some,
      Bool.true_and, decide_true, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  have hIdeal : ProbComp.eval
      (brokenAuthHybridScheme.tls13HybridFSExperiment checkFirstKeyFalseAdv true) =
      (PMF.uniformOfFintype Bool).bind fun kc => PMF.pure (decide (kc = false)) := by
    simp only [TLS13HybridScheme.tls13HybridFSExperiment, TLS13HybridScheme.serverRespond,
      TLS13HybridScheme.clientFinish, TLS13HybridScheme.clientInit,
      TLS13HybridScheme.deriveKeySchedule, brokenAuthHybridScheme, boolPQKEM,
      checkFirstKeyFalseAdv, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, smul_eq_mul, mul_one, Units.ne_zero, mul_eq_zero, or_self,
      Option.map_some, Option.getD_some, Bool.true_and, decide_true, ↓reduceIte,
      Option.some.injEq, PMF.bind_const]
  rw [Experiment.advantage, hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hSucc : Game.succProbability
      ((PMF.uniformOfFintype Bool).bind fun kc => PMF.pure (decide (kc = false))) = 1 / 2 := by
    simp only [Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      Fintype.card_bool]
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [decide_true, Bool.true_eq_false, decide_false, ↓reduceIte, mul_one, mul_zero,
      zero_add, ENNReal.toNNReal_inv, Nat.cast_ofNat, ENNReal.toNNReal_ofNat, one_div]
  rw [hSucc]
  exact tsub_eq_of_eq_add (by norm_num)

/-- Positive and negative RFC 8446 §4.2.8.2 / RFC 7748 §6.1 traditional DH share validation
witness on `ZMod 7` at nonzero `x = 3, y = 5`: honest nonzero shares succeed and agree with
nonzero `ch.tradShare = 3` and `sh.tradShare = 5`, while active substitution `ch.tradShare := 0`
aborts `serverRespond` (`pure none`) and `sh.tradShare := 0` aborts `clientFinish` (`none`) even
when signature and MAC verification are trivial (`brokenAuthHybridScheme`). -/
theorem tls13Hybrid_zmod7_dhValidation_positive_and_downgrade_blocked :
    let ch := hybridZMod7Scheme.clientInit false false (3 : ZMod 7)
    (∃ fl tS ks, (some (fl, tS, ks)) ∈
        (ProbComp.eval (hybridZMod7Scheme.serverRespond () false (5 : ZMod 7) ch)).support ∧
      tS.fin.cv.ch.tradShare ≠ 0 ∧ fl.sh.tradShare ≠ 0 ∧
      hybridZMod7Scheme.clientFinish () false (3 : ZMod 7) ch fl = some (tS, ks)) ∧
    hybridZMod7Scheme.serverRespond () false (5 : ZMod 7) { ch with tradShare := 0 } = pure none ∧
    brokenAuthHybridScheme.serverRespond () false (5 : ZMod 7)
      { (brokenAuthHybridScheme.clientInit false false (3 : ZMod 7)) with tradShare := 0 } =
      pure none ∧
    (∀ fl : HybridServerFlight Bool (ZMod 7) Bool Bool Bool Bool,
      brokenAuthHybridScheme.clientFinish () false (3 : ZMod 7)
        (brokenAuthHybridScheme.clientInit false false (3 : ZMod 7))
        { fl with sh := { fl.sh with tradShare := 0 } } = none) := by
  intro ch
  refine ⟨?_,
    hybridZMod7Scheme.serverRespond_eq_none_of_tradShare_zero () false (5 : ZMod 7)
      ch.clientRandom ch.pqPK,
    brokenAuthHybridScheme.serverRespond_eq_none_of_tradShare_zero () false (5 : ZMod 7)
      false false,
    fun fl => brokenAuthHybridScheme.clientFinish_eq_none_of_dh_zero () false (3 : ZMod 7)
      (brokenAuthHybridScheme.clientInit false false (3 : ZMod 7))
      { fl with sh := { fl.sh with tradShare := 0 } } (smul_zero _)⟩
  have hch : ch.tradShare = 3 := by
    simp only [ch, TLS13HybridScheme.clientInit, hybridZMod7Scheme, smul_eq_mul, mul_one]
  have hshEq : (5 : ZMod 7) • hybridZMod7Scheme.g = 5 := by
    simp only [hybridZMod7Scheme, smul_eq_mul, mul_one]
  have hdh : ¬ (ch.tradShare = 0 ∨ (5 : ZMod 7) • hybridZMod7Scheme.g = 0 ∨
      (5 : ZMod 7) • ch.tradShare = 0) := by simp only [hch, hshEq, smul_eq_mul]; decide
  have hdhS : (5 : ZMod 7) • ch.tradShare = 1 := by simp only [hch, smul_eq_mul]; decide
  let sh : HybridServerHello Bool (ZMod 7) Bool := ⟨false, false, 5⟩
  let tCV : HybridCVTranscript Bool Bool (ZMod 7) Bool Unit :=
    ⟨ch, sh, hybridZMod7Scheme.serverEE, hybridZMod7Scheme.serverCert⟩
  let sig : Bool := (hybridZMod7Scheme.cvSignMsg tCV).isEmpty
  let tFin : HybridFinTranscript Bool Bool (ZMod 7) Bool Unit Bool := ⟨tCV, sig⟩
  let fin := hybridZMod7Scheme.mac
    (hybridZMod7Scheme.deriveFinishedKey (hybridZMod7Scheme.expand
      (hybridZMod7Scheme.extractHybrid hybridZMod7Scheme.derivedEarly false (1 : ZMod 7))
      .sHsTraffic (hybridZMod7Scheme.hsHash ch sh))) (hybridZMod7Scheme.finHash tFin)
  let ks := hybridZMod7Scheme.deriveKeySchedule false (1 : ZMod 7)
    (hybridZMod7Scheme.hsHash ch sh) (hybridZMod7Scheme.apHash ⟨tFin, fin⟩)
  let fl : HybridServerFlight Bool (ZMod 7) Bool Unit Bool Bool :=
    ⟨sh, hybridZMod7Scheme.serverEE, hybridZMod7Scheme.serverCert, sig, fin⟩
  refine ⟨fl, ⟨tFin, fin⟩, ks, ?_, by rw [hch]; decide, by decide, ?_⟩
  · simp only [TLS13HybridScheme.serverRespond, hdh, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨(false, false), ?_, sig, ?_, by simp only [hshEq, hdhS]; rfl⟩
    · rw [show ch.pqPK = false from rfl,
        show hybridZMod7Scheme.pqKEM.encaps false =
          (do let s ← $ᵗ Bool; return (xor false s, s)) from rfl]
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨false, by simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply,
        Fintype.card_bool]; norm_num, rfl⟩
    · rw [show (⟨false, (false, false).1, (5 : ZMod 7) • hybridZMod7Scheme.g⟩ :
          HybridServerHello Bool (ZMod 7) Bool) = sh by simp only [sh, hshEq],
        show hybridZMod7Scheme.sigSign () (hybridZMod7Scheme.cvSignMsg tCV) = pure sig from rfl,
        ProbComp.eval_pure, PMF.mem_support_pure_iff]
  · have hguard : ¬ (sh.tradShare = 0 ∨ (3 : ZMod 7) • sh.tradShare = 0) := by
      simp only [sh, smul_eq_mul]; decide
    have hdhC : (3 : ZMod 7) • sh.tradShare = 1 := by simp only [sh, smul_eq_mul]; decide
    have hdec : hybridZMod7Scheme.pqKEM.decaps false sh.pqCT = some false := rfl
    have hsigOk : hybridZMod7Scheme.sigVerify () (hybridZMod7Scheme.cvSignMsg tCV) sig = true := by
      rw [show ∀ m σ, hybridZMod7Scheme.sigVerify () m σ = decide (σ = m.isEmpty) from
        fun _ _ => rfl]
      exact decide_eq_true rfl
    have hfinEq : fin = hybridZMod7Scheme.mac
        (hybridZMod7Scheme.deriveKeySchedule false (1 : ZMod 7) (hybridZMod7Scheme.hsHash ch sh)
          (hybridZMod7Scheme.apHash ⟨tFin, fin⟩)).serverFinishedKey
        (hybridZMod7Scheme.finHash tFin) := rfl
    simp only [TLS13HybridScheme.clientFinish, fl, hguard, ↓reduceIte, hdec]
    simp only [hdhC]
    rw [show hybridZMod7Scheme.sigVerify ()
          (hybridZMod7Scheme.cvSignMsg ⟨ch, sh, hybridZMod7Scheme.serverEE,
            hybridZMod7Scheme.serverCert⟩) sig = true from hsigOk,
      show hybridZMod7Scheme.mac
          (hybridZMod7Scheme.deriveKeySchedule false (1 : ZMod 7) (hybridZMod7Scheme.hsHash ch sh)
            (hybridZMod7Scheme.apHash ⟨⟨⟨ch, sh, hybridZMod7Scheme.serverEE,
              hybridZMod7Scheme.serverCert⟩, sig⟩, fin⟩)).serverFinishedKey
          (hybridZMod7Scheme.finHash ⟨⟨ch, sh, hybridZMod7Scheme.serverEE,
            hybridZMod7Scheme.serverCert⟩, sig⟩) = fin from hfinEq.symm]
    simp only [Bool.true_and, decide_true, ↓reduceIte]
    rfl

private def zmod6Byte (x : ZMod 6) : Byte := ⟨x.val, lt_trans x.val_lt (by decide)⟩

private theorem zmod6Byte_injective : Function.Injective zmod6Byte := fun _ _ h =>
  ZMod.val_injective 6 (Fin.mk.inj h)

private noncomputable def compositeZMod6HybridScheme :
    TLS13HybridScheme Unit Unit Unit Unit (ZMod 6) 6 Unit Unit Bool Bool Unit Unit Bool where
  group := .x25519MLKEM768
  pqKEM :=
    { keyGen := pure ((), ()), encaps := fun _ => pure ((), ()), decaps := fun _ _ => some () }
  g := 1
  earlySecret := false
  emptyHash := false
  extractHybrid _ _ _ := false
  extractZero _ := false
  deriveFinishedKey _ := false
  expand _ _ _ := false
  hash _ := false
  digestBytes d := [if d then 1 else 0]
  digestBytes_injective := boolByte_injective
  mac _ _ := false
  sigKeyGen := pure ((), ())
  sigSign _ _ := pure false
  sigVerify _ _ _ := true
  serverEE := ()
  serverCert := ()
  wire :=
    { encodeCH := fun ch => [zmod6Byte ch.tradShare]
      encodeSH := fun sh => [zmod6Byte sh.tradShare]
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => [if k then 1 else 0]
      encodeCH_injective := fun ⟨_, _, g₁⟩ ⟨_, _, g₂⟩ h =>
        congrArg (HybridClientHello.mk () ()) (zmod6Byte_injective (List.cons.inj h).1)
      encodeSH_injective := fun ⟨_, _, g₁⟩ ⟨_, _, g₂⟩ h =>
        congrArg (HybridServerHello.mk () ()) (zmod6Byte_injective (List.cons.inj h).1)
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := boolByte_injective
      encodeTag_injective := boolByte_injective
      encodeCH_lt := fun _ => by simp
      encodeSH_lt := fun _ => by simp
      encodeAux_lt := fun _ => by simp
      encodeSig_lt := fun _ => by simp
      encodeTag_lt := fun _ => by simp }

/-- Boundary witness for RFC 7748 §6.1 all-zero shared-secret rejection on a composite-order
group `ZMod 6`: even when the peer share (`3 ≠ 0`) and local ephemeral share (`2 • 1 = 2 ≠ 0`)
are both nonzero, the low-order shared secret `2 • 3 = 0` causes both `serverRespond` and
`clientFinish` to reject with `none`. -/
theorem tls13Hybrid_zmod6_lowOrder_dhZero_rejected :
    let ch : HybridClientHello Unit (ZMod 6) Unit := ⟨(), (), 3⟩
    let fl : HybridServerFlight Unit (ZMod 6) Unit Unit Bool Bool :=
      ⟨⟨(), (), 3⟩, (), (), false, false⟩
    ch.tradShare ≠ 0 ∧ (2 : ZMod 6) • compositeZMod6HybridScheme.g ≠ 0 ∧
    (2 : ZMod 6) • ch.tradShare = 0 ∧
    compositeZMod6HybridScheme.serverRespond () () (2 : ZMod 6) ch = pure none ∧
    compositeZMod6HybridScheme.clientFinish () () (2 : ZMod 6) ch fl = none :=
  ⟨by decide, by simp only [compositeZMod6HybridScheme, smul_eq_mul]; decide, by decide,
    compositeZMod6HybridScheme.serverRespond_eq_none_of_dh_zero () () (2 : ZMod 6) _ (by decide),
    compositeZMod6HybridScheme.clientFinish_eq_none_of_dh_zero () () (2 : ZMod 6) _ _ (by decide)⟩

/-- Boundary witness showing `S.g ≠ 0` is necessary for honest agreement: with generator `g = 0`,
`honestRunDisagreeExperiment` fails with exact probability `1`. -/
theorem tls13Hybrid_zeroGenerator_honestDisagree_prob_one :
    Experiment.succProbability
      ({ hybridZMod7Scheme with g := 0 } : TLS13HybridScheme Bool Bool Bool Bool (ZMod 7) 7 Bool
        Unit Bool Bool Unit Unit Bool).honestRunDisagreeExperiment = 1 :=
  TLS13HybridScheme.honestRunDisagreeExperiment_of_g_zero _ rfl

private def stripTradShareMitm :
    TLS13HybridScheme.HybridFSAdversary Bool Bool (ZMod 7) Bool Bool Bool Bool Unit Unit Unit
      Unit where
  phase1 _ ch := pure ({ ch with tradShare := 0 }, ())
  phase2 _ flOpt := pure (flOpt.getD ⟨⟨false, false, 0⟩, false, false, false, false⟩, ())
  phase3 _ _ out := pure (decide (out.map Prod.fst = some false))

/-- Active MITM downgrade-resistance witness on `brokenAuthHybridScheme`: `stripTradShareMitm`
strips `ch'.tradShare := 0`, forwards any server flight on `some fl` and injects a zero-share
flight only when `serverRespond` aborts (`none`), and checks `out.map Prod.fst = some false`
(matching `checkFirstKeyFalseAdv`). Both guards are active: `serverRespond` aborts (`none`) and
`clientFinish` rejects (`none`), yielding exact transcript-binding attack probability `0` and
exact forward-secrecy advantage `0` (whereas dropping either guard would raise transcript-binding
probability to `1` and forward-secrecy advantage to `1 / 2`). -/
theorem tls13Hybrid_activeZeroShareMitm_blocked :
    Experiment.succProbability
      (brokenAuthHybridScheme.tls13HybridTranscriptBindingExperiment
        stripTradShareMitm.toHybridMitm) = 0 ∧
    Experiment.advantage
      (brokenAuthHybridScheme.tls13HybridFSExperiment stripTradShareMitm false)
      (brokenAuthHybridScheme.tls13HybridFSExperiment stripTradShareMitm true) = 0 := by
  have hBind : ProbComp.eval
      (brokenAuthHybridScheme.tls13HybridTranscriptBindingExperiment
        stripTradShareMitm.toHybridMitm) = PMF.pure false := by
    simp only [TLS13HybridScheme.tls13HybridTranscriptBindingExperiment,
      TLS13HybridScheme.serverRespond, TLS13HybridScheme.clientFinish,
      TLS13HybridScheme.clientInit, brokenAuthHybridScheme, boolPQKEM, stripTradShareMitm,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, true_or, ↓reduceIte,
      Option.map_none, Option.getD_none, PMF.bind_const]
  have hFS (ideal : Bool) : ProbComp.eval
      (brokenAuthHybridScheme.tls13HybridFSExperiment stripTradShareMitm ideal) =
      PMF.pure false := by
    simp only [TLS13HybridScheme.tls13HybridFSExperiment, TLS13HybridScheme.serverRespond,
      TLS13HybridScheme.clientFinish, TLS13HybridScheme.clientInit, brokenAuthHybridScheme,
      boolPQKEM, stripTradShareMitm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      true_or, ↓reduceIte, Option.map_none, Option.getD_none, reduceCtorEq, decide_false,
      PMF.bind_const]
  exact ⟨by simp [Experiment.succProbability, hBind, Game.succProbability],
    by rw [Experiment.advantage, hFS false, hFS true, Game.advantage_self]⟩

private def brokenConstExpand (_ _ : List Bool) : List Bool := [false]

private def targetBrokenChallenge : List Bool :=
  encHybridWordChallenge ⟨⟨[], [], [], []⟩, [false], [false]⟩

private def brokenWordDist : Distinguisher :=
  fun _ w => pure (decide (w = targetBrokenChallenge))

/-- Negative witness for `tls13HybridWordRealGame` and `tls13HybridWordIdealGame`: a constant-zero
`expand` is distinguished from uniform 1-bit traffic secrets with exact advantage `3 / 4`. -/
theorem tls13HybridWord_brokenExpand_adv_pos (n : ℕ) :
    Game.advantage
      (ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG sampleLenKEMEnc
        sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord brokenConstExpand
        brokenWordDist n))
      (ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG sampleLenKEMEnc
        sampleLenKEMKG sampleLenKEMEnc (fun _ => 1) brokenWordDist n)) = 3 / 4 := by
  have hReal : ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG sampleLenKEMEnc
        sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord brokenConstExpand
        brokenWordDist n) = PMF.pure true := by
    simp only [tls13HybridWordRealGame, sampleLenKEMKG, sampleLenKEMEnc, brokenConstExpand,
      brokenWordDist, targetBrokenChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, decide_true, PMF.bind_const]
  have hIdeal : ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG sampleLenKEMEnc
        sampleLenKEMKG sampleLenKEMEnc (fun _ => 1) brokenWordDist n) =
      (PMF.uniformOfFintype (BitString 1)).bind fun b₁ =>
        (PMF.uniformOfFintype (BitString 1)).bind fun b₂ =>
          PMF.pure (decide (List.ofFn b₁ = [false] ∧ List.ofFn b₂ = [false])) := by
    simp only [tls13HybridWordIdealGame, sampleLenKEMKG, sampleLenKEMEnc, brokenWordDist,
      targetBrokenChallenge, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, Function.comp_apply,
      PMF.bind_const, EmbeddingLike.apply_eq_iff_eq, HybridWordChallenge.mk.injEq, true_and]
    rfl
  rw [hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hcard : Fintype.card (BitString 1) = 2 := by simp [BitString]
  have huniv : (Finset.univ : Finset (BitString 1)) = {fun _ => false, fun _ => true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0
    · left; funext i; fin_cases i; exact hf
    · right; funext i; fin_cases i; exact hf
  have hSucc : Game.succProbability
      ((PMF.uniformOfFintype (BitString 1)).bind fun b₁ =>
        (PMF.uniformOfFintype (BitString 1)).bind fun b₂ =>
          PMF.pure (decide (List.ofFn b₁ = [false] ∧ List.ofFn b₂ = [false]))) = 1 / 4 := by
    have hsum : ∀ b₁ : BitString 1,
        (∑' b₂ : BitString 1, (Fintype.card (BitString 1) : ℝ≥0∞)⁻¹ *
          (PMF.pure (decide (List.ofFn b₁ = [false] ∧ List.ofFn b₂ = [false]))) true) =
        if b₁ 0 = false then (2 : ℝ≥0∞)⁻¹ else 0 := by
      intro b₁
      rw [tsum_fintype, hcard, huniv,
        Finset.sum_pair (by intro h; exact absurd (congrFun h 0) (by decide))]
      cases hb : b₁ 0 <;> simp [List.ofFn_succ, hb]
    simp only [Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply, hsum]
    rw [tsum_fintype, hcard, huniv,
      Finset.sum_pair (by intro h; exact absurd (congrFun h 0) (by decide))]
    simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
    simp only [Nat.cast_ofNat, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, one_div]
    have h2 : (2 : ℝ≥0∞).toNNReal = 2 := rfl
    rw [h2]
    norm_num
  rw [hSucc]
  exact tsub_eq_of_eq_add (by norm_num)

/-! ## 8. Growing-Parameter `schnorrGroups` TLS 1.3 & Noise XX Efficiency and Boundary Witnesses -/

section SchnorrHandshakeWitness

open Turing.MultiTapeTM.ComputableInPolyTime (encProd_mk encProd_fst encProd_snd
  encSilentOption_some decide_eq_of_enc)

private theorem encBitString_ofList {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (Cslib.BitString.ofList (n a) (w a)))
      enc encBits :=
  (ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hw ((ComputableInPolyTime.bitsReplicate false).comp hn))
    hn).of_enc_eq fun a => by
      simp only [encBits_apply, encBitString_apply, Function.comp_apply,
        Cslib.BitString.ofFn_ofList_eq_take]

private theorem encBitString_add {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u v : ∀ a, Cslib.BitString (n a)}
    (hu : ComputableInPolyTime (fun a => encBitString (n a) (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encBitString (n a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (u a + v a)) enc encBits :=
  (ComputableInPolyTime.bitsZipWithInput Bool.xor hu hv).of_enc_eq fun a => by
    simp only [encBits_apply, encBitString_apply, Cslib.BitString.ofFn_add]

private theorem encBitString_not {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : ∀ a, Cslib.BitString (n a)}
    (hu : ComputableInPolyTime (fun a => encBitString (n a) (u a)) enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (u a)ᶜ) enc encBits := by
  refine (ComputableInPolyTime.bitsMapWithInput (f := fun _ b => !b) hu
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd enc encBool))).of_enc_eq
      fun a => ?_
  simp only [encBits_apply, encBitString_apply]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn]
  · intro i hi _
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_map, List.getElem_ofFn, Pi.compl_apply]
    rfl

private theorem encBitString_zero {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => encBitString (n a) (0 : Cslib.BitString (n a))) enc encBits :=
  ((ComputableInPolyTime.bitsReplicate false).comp hn).of_enc_eq fun a => by
    change List.ofFn (fun _ : Fin (n a) => false) = List.replicate (n a) false
    exact List.ofFn_const _ _

private abbrev SchnorrParam := HandshakeParam schnorrGroups

private theorem computable_schnorrParam_sec :
    ComputableInPolyTime (HandshakeParam.secParam (F := schnorrGroups))
      (encHandshakeParam schnorrGroups) encUnary :=
  encHandshakeParam_secParam_polyTime schnorrGroups .id'

private theorem of_schnorrParamInput {V : SchnorrParam → Type} {γ : Type}
    {encV : ∀ p, V p ↪ List Bool} {encC : γ ↪ List Bool}
    {f : ParamInput schnorrGroups V → γ}
    (h : ComputableInPolyTime (ParamInput.param (F := schnorrGroups) (V := V))
        (encParamInput schnorrGroups V encV) (encHandshakeParam schnorrGroups) →
      ComputableInPolyTime (fun x : ParamInput schnorrGroups V => encV x.param x.val)
        (encParamInput schnorrGroups V encV) encBits →
      ComputableInPolyTime f (encParamInput schnorrGroups V encV) encC) :
    ComputableInPolyTime f (encParamInput schnorrGroups V encV) encC :=
  h (encParamInput_param_polyTime schnorrGroups V encV .id')
    (encParamInput_val_polyTime schnorrGroups V encV .id')

private theorem length_bitsToBytesISO (bs : List Bool) :
    (bitsToBytesISO bs).length = bs.length / 8 + 1 := by
  rw [bitsToBytesISO, FixedBytes.length_toList]
  simp only [List.length_append, List.length_singleton, List.length_replicate]
  omega

private theorem encByteList_bitsToBytesISO (bs : List Bool) :
    encByteList (bitsToBytesISO bs) =
      bs ++ [true] ++ List.replicate (7 - bs.length % 8) false := by
  have hlen : (bs ++ [true] ++ List.replicate (7 - bs.length % 8) false).length =
      8 * ((bs ++ [true] ++ List.replicate (7 - bs.length % 8) false).length / 8) := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega
  rw [bitsToBytesISO, encByteList_toList, encFixedBytes_apply,
    bytesToBitsBE_bitsToFixedBytesBE _ _ hlen]

private theorem computable_bitsToBytesISO {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => bitsToBytesISO (f a)) enc encByteList := by
  have hlen : ComputableInPolyTime (fun a => (f a).length) enc encUnary :=
    ComputableInPolyTime.length_bits.comp hf
  have hpad : ComputableInPolyTime (fun a => 7 - (f a).length % 8) enc encUnary :=
    ComputableInPolyTime.unary_sub' (.const 7) (ComputableInPolyTime.unary_mod' hlen (.const 8))
  have hrep : ComputableInPolyTime
      (fun a => List.replicate (7 - (f a).length % 8) false) enc encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hpad
  exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hf (.const [true]))
    hrep).of_enc_eq fun a => encByteList_bitsToBytesISO (f a)

private def schnorrWireLen (p : SchnorrParam) : ℕ :=
  p.secParam + p.groupParameters.modulus.bits.length + 3

private theorem length_bitsToBytesISO_hello_lt (p : SchnorrParam)
    (r : BitString p.secParam) (x : schnorrGroups.Carrier p.groupParameters) :
    (bitsToBytesISO (encProd (encBitString p.secParam)
      (schnorrGroups.encodeEmbedding p.groupParameters) (r, x))).length <
      256 ^ schnorrWireLen p := by
  rw [length_bitsToBytesISO, length_encProd]
  have hr : (encBitString p.secParam r).length = p.secParam := List.length_ofFn
  have hx : (schnorrGroups.encodeEmbedding p.groupParameters x).length ≤
      p.groupParameters.modulus.bits.length := by
    let d : SchnorrGroup.Desc := p.groupParameters
    let y : SchnorrGroup.Carrier d := x
    have hlen : (SchnorrGroup.encode d y).length ≤ d.modulus.bits.length := by
      rw [SchnorrGroup.encode, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size (ZMod.val_lt _).le
    exact hlen
  have h1 : (2 * (encBitString p.secParam r).length + 1 +
      (schnorrGroups.encodeEmbedding p.groupParameters x).length) / 8 + 1 < schnorrWireLen p := by
    unfold schnorrWireLen
    omega
  exact h1.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))

private theorem computable_frameWith {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} {body : α → List Byte} (ty : TLS13HandshakeType)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hbody : ComputableInPolyTime body enc encByteList)
    (hlt : ∀ a, (body a).length < 256 ^ len a) :
    ComputableInPolyTime (fun a => frameHandshakeMessageBytesWith (len a) ty (body a))
      enc encByteList := by
  have hlen8 : ComputableInPolyTime (fun a => 8 * len a) enc encUnary :=
    ComputableInPolyTime.unary_mul' (.const 8) hlen
  have hblen : ComputableInPolyTime (fun a => (body a).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.byteList_length' hbody)
  have hbw : ComputableInPolyTime (fun a => BitString.binaryWord (8 * len a) (body a).length)
      enc encBits := Cslib.Complexity.binaryWord_polyTime hlen8 hblen
  have hbits : ComputableInPolyTime (fun a =>
      encByte ty.toByte ++ BitString.binaryWord (8 * len a) (body a).length ++ encByteList (body a))
      enc encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (.const (encByte ty.toByte)) hbw)
      hbody.encoding_comp
  refine hbits.of_enc_eq fun a => ?_
  have hi2 := i2osp_eq_natToFixedBytesBE (hlt a)
  rw [frameHandshakeMessageBytesWith, frameHandshakeMessageWith, hi2, Option.map_some,
    Option.getD_some, encByteList_cons, encByteList_append, encByteList_toList,
    encFixedBytes_apply, bytesToBitsBE_natToFixedBytesBE, encBits_apply,
    show 2 ^ (8 * len a) = 256 ^ len a by rw [Nat.pow_mul],
    Nat.mod_eq_of_lt (hlt a), ← List.append_assoc]

private noncomputable def tls13SchnorrScheme (p : SchnorrParam) :
    TLS13Scheme (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
      (BitString p.secParam) Unit (BitString p.secParam) (BitString p.secParam) Unit Unit Bool where
  g := schnorrGroups.generator p.groupParameters
  earlySecret := 0
  emptyHash := 0
  extractDH salt z := salt + BitString.ofList p.secParam
    (schnorrGroups.encode p.groupParameters z)
  extractZero k := k
  deriveFinishedKey k := kᶜ
  expand k _ d := k + d
  hash bs := BitString.ofList p.secParam (encByteList bs)
  digestBytes d := bitsToBytesISO (encBitString p.secParam d)
  digestBytes_injective := bitsToBytesISO_injective.comp (encBitString p.secParam).injective
  mac fk d := fk + d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure m.isEmpty
  sigVerify _ m σ := decide (σ = m.isEmpty)
  serverEE := ()
  serverCert := ()
  wire :=
    { lenBytes := schnorrWireLen p
      encodeCH := fun ch => bitsToBytesISO (encTLS13ClientHello
        (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam) ch)
      encodeSH := fun sh => bitsToBytesISO (encTLS13ServerHello
        (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam) sh)
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => bitsToBytesISO (encBitString p.secParam k)
      encodeCH_injective := bitsToBytesISO_injective.comp (encTLS13ClientHello _ _).injective
      encodeSH_injective := bitsToBytesISO_injective.comp (encTLS13ServerHello _ _).injective
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := bitsToBytesISO_injective.comp (encBitString p.secParam).injective
      encodeCH_lt := fun ch => length_bitsToBytesISO_hello_lt p ch.clientRandom ch.ephemeralShare
      encodeSH_lt := fun sh => length_bitsToBytesISO_hello_lt p sh.serverRandom sh.ephemeralShare
      encodeAux_lt := fun _ => Nat.pow_pos (by decide : 0 < 256)
      encodeSig_lt := fun _ => by
        have h : 1 < 256 ^ 1 := by decide
        exact h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 256)
          (by unfold schnorrWireLen; omega))
      encodeTag_lt := fun k => by
        rw [length_bitsToBytesISO, encBitString_apply, List.length_ofFn]
        have h : p.secParam / 8 + 1 < schnorrWireLen p := by unfold schnorrWireLen; omega
        exact h.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)) }

private theorem computable_schnorrWireLen :
    ComputableInPolyTime schnorrWireLen (encHandshakeParam schnorrGroups) encUnary := by
  have hmod : ComputableInPolyTime (fun p : SchnorrParam => p.groupParameters.modulus)
      (encHandshakeParam schnorrGroups) encNat :=
    SchnorrGroup.computableInPolyTime_modulus.comp
      (encHandshakeParam_groupParameters_polyTime schnorrGroups .id')
  have hbits : ComputableInPolyTime (fun p : SchnorrParam => p.groupParameters.modulus.bits.length)
      (encHandshakeParam schnorrGroups) encUnary :=
    ComputableInPolyTime.length_bits.comp (hmod.of_enc_eq fun _ => rfl)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' computable_schnorrParam_sec hbits) (.const 3)

private theorem computable_paramInput_sec {V : SchnorrParam → Type}
    {encV : ∀ p, V p ↪ List Bool}
    (hp : ComputableInPolyTime (ParamInput.param (F := schnorrGroups) (V := V))
      (encParamInput schnorrGroups V encV) (encHandshakeParam schnorrGroups)) :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups V => x.param.secParam)
      (encParamInput schnorrGroups V encV) encUnary :=
  (computable_schnorrParam_sec.comp hp).of_enc_eq fun _ => rfl

private theorem computable_tls13SchnorrEncodeCV :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13CVTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit) =>
        (tls13SchnorrScheme x.param).wire.encodeCVTranscript x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13CVTranscript (schnorrGroups.encodeEmbedding p.groupParameters)
          (encBitString p.secParam) encUnit))
      encByteList :=
  of_schnorrParamInput fun hp hv => by
    have hch := encProd_fst (hv.of_enc_eq fun _ => rfl)
    have hsh := encProd_fst (encProd_snd (hv.of_enc_eq fun _ => rfl))
    have hlen := computable_schnorrWireLen.comp hp
    have f1 := computable_frameWith .clientHello hlen (computable_bitsToBytesISO hch)
      (fun x => (tls13SchnorrScheme x.param).wire.encodeCH_lt x.val.ch)
    have f2 := computable_frameWith .serverHello hlen (computable_bitsToBytesISO hsh)
      (fun x => (tls13SchnorrScheme x.param).wire.encodeSH_lt x.val.sh)
    have f3 := computable_frameWith .encryptedExtensions hlen (.const ([] : List Byte))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeAux_lt ())
    have f4 := computable_frameWith .certificate hlen (.const ([] : List Byte))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeAux_lt ())
    exact ComputableInPolyTime.byteList_append'
      (ComputableInPolyTime.byteList_append' (ComputableInPolyTime.byteList_append' f1 f2) f3) f4

private theorem computable_tls13SchnorrEncodeFin :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13FinTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit Bool) =>
        (tls13SchnorrScheme x.param).wire.encodeFinTranscript x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13FinTranscript (schnorrGroups.encodeEmbedding p.groupParameters)
          (encBitString p.secParam) encUnit encBool))
      encByteList :=
  of_schnorrParamInput fun hp hv => by
    have hcv := computable_tls13SchnorrEncodeCV.comp
      (encParamInput_mk_polyTime schnorrGroups _ _ hp (encProd_fst (hv.of_enc_eq fun _ => rfl)))
    have hsigBool := (encProd_snd (hv.of_enc_eq fun _ => rfl)).of_enc_eq
      (encD := encBool) (g := fun x => x.val.certVerify) fun _ => rfl
    have hsigEnc : ComputableInPolyTime (fun b : Bool => [if b then (1 : Byte) else 0])
        encBool encByteList := by realize_ppt
    have f5 := computable_frameWith .certificateVerify (computable_schnorrWireLen.comp hp)
      (hsigEnc.comp hsigBool)
      (fun x => (tls13SchnorrScheme x.param).wire.encodeSig_lt x.val.certVerify)
    exact ComputableInPolyTime.byteList_append' hcv f5

private theorem computable_byteList_isEmpty :
    ComputableInPolyTime (List.isEmpty (α := Byte)) encByteList encBool :=
  ComputableInDegree.computableInPolyTime
    (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))

private theorem computable_tls13SchnorrExtractDH :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => schnorrGroups.Carrier p.groupParameters) =>
        encBitString x.param.secParam
          ((tls13SchnorrScheme x.param).extractDH (tls13SchnorrScheme x.param).derivedEarly x.val))
      (encParamInput schnorrGroups _ (fun p => schnorrGroups.encodeEmbedding p.groupParameters))
      encBits :=
  of_schnorrParamInput fun hp hv => by
    have hn := computable_paramInput_sec hp
    have h0 := (encBitString_zero hn).of_enc_eq (encD := encBits)
      (g := fun x => encBitString x.param.secParam (tls13SchnorrScheme x.param).derivedEarly)
      fun _ => by
        change List.ofFn (fun _ : Fin _ => false + false) = List.ofFn (fun _ : Fin _ => false)
        rfl
    exact encBitString_add h0 (encBitString_ofList hn hv)

private theorem computable_tls13SchnorrHsHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13ClientHello (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) ×
          TLS13ServerHello (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam)) =>
        encBitString x.param.secParam ((tls13SchnorrScheme x.param).hsHash x.val.1 x.val.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd (encTLS13ClientHello (schnorrGroups.encodeEmbedding p.groupParameters)
            (encBitString p.secParam))
          (encTLS13ServerHello (schnorrGroups.encodeEmbedding p.groupParameters)
            (encBitString p.secParam))))
      encBits :=
  of_schnorrParamInput fun hp hv => by
    have hlen := computable_schnorrWireLen.comp hp
    have f1 := computable_frameWith .clientHello hlen
      (computable_bitsToBytesISO (encProd_fst hv))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeCH_lt x.val.1)
    have f2 := computable_frameWith .serverHello hlen
      (computable_bitsToBytesISO (encProd_snd hv))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeSH_lt x.val.2)
    exact (encBitString_ofList (computable_paramInput_sec hp)
      (ComputableInPolyTime.byteList_append' f1 f2).encoding_comp).of_enc_eq
      fun _ => by
        simp only [TLS13Scheme.hsHash, TLS13WireFormat.encodeHsTranscript, tls13SchnorrScheme,
          Function.comp_apply]

private theorem computable_tls13SchnorrCVSignMsg :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13CVTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit) =>
        (tls13SchnorrScheme x.param).cvSignMsg x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13CVTranscript (schnorrGroups.encodeEmbedding p.groupParameters)
          (encBitString p.secParam) encUnit))
      encByteList :=
  of_schnorrParamInput fun hp _ => by
    have hhash := encBitString_ofList (computable_paramInput_sec hp)
      computable_tls13SchnorrEncodeCV.encoding_comp
    have hdig := computable_bitsToBytesISO hhash
    exact (ComputableInPolyTime.byteList_append' (.const (certVerifyInput [])) hdig).of_enc_eq
      fun _ => by
        simp only [TLS13Scheme.cvSignMsg, TLS13Scheme.cvHash, tls13SchnorrScheme, certVerifyInput,
          List.append_assoc, List.append_nil]

private theorem computable_tls13SchnorrFinHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13FinTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit Bool) =>
        encBitString x.param.secParam ((tls13SchnorrScheme x.param).finHash x.val))
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13FinTranscript (schnorrGroups.encodeEmbedding p.groupParameters)
          (encBitString p.secParam) encUnit encBool))
      encBits :=
  of_schnorrParamInput fun hp _ =>
    (encBitString_ofList (computable_paramInput_sec hp)
      computable_tls13SchnorrEncodeFin.encoding_comp).of_enc_eq
      fun _ => by simp only [TLS13Scheme.finHash, tls13SchnorrScheme]

private theorem computable_tls13SchnorrApHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13FullTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit Bool (BitString p.secParam)) =>
        encBitString x.param.secParam ((tls13SchnorrScheme x.param).apHash x.val))
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13FullTranscript (schnorrGroups.encodeEmbedding p.groupParameters)
          (encBitString p.secParam) encUnit encBool (encBitString p.secParam)))
      encBits :=
  of_schnorrParamInput fun hp hv => by
    have hfin := computable_tls13SchnorrEncodeFin.comp
      (encParamInput_mk_polyTime schnorrGroups _ _ hp (encProd_fst (hv.of_enc_eq fun _ => rfl)))
    have htag := computable_frameWith .finished (computable_schnorrWireLen.comp hp)
      (computable_bitsToBytesISO (encProd_snd (hv.of_enc_eq fun _ => rfl)))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeTag_lt x.val.finished)
    exact (encBitString_ofList (computable_paramInput_sec hp)
      (ComputableInPolyTime.byteList_append' hfin htag).encoding_comp).of_enc_eq
      fun _ => by
        simp only [TLS13Scheme.apHash, TLS13WireFormat.encodeFullTranscript, tls13SchnorrScheme,
          Function.comp_apply]
        rfl

private theorem isPPTOn_tls13SchnorrSigSign :
    IsPPTOn
      (encParamInput schnorrGroups (fun _ => Unit × List Byte)
        (fun _ => encProd encUnit encByteList))
      encBits
      (fun x => encBool <$> (tls13SchnorrScheme x.param).sigSign x.val.1 x.val.2) := by
  refine (of_schnorrParamInput fun _ hv => ?_).isPPTOn
  have hm := (encProd_snd hv).of_enc_eq (encD := encByteList)
    (g := fun x => x.val.2) fun _ => rfl
  exact (computable_byteList_isEmpty.comp hm).of_enc_eq (encD := encBits) fun _ => rfl

private theorem computable_tls13SchnorrSigVerify :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Unit × List Byte × Bool) =>
        (tls13SchnorrScheme x.param).sigVerify x.val.1 x.val.2.1 x.val.2.2)
      (encParamInput schnorrGroups _ (fun _ => encProd encUnit (encProd encByteList encBool)))
      encBool :=
  of_schnorrParamInput fun _ hv => by
    have hrest := encProd_snd hv
    have hm := (encProd_fst hrest).of_enc_eq (encD := encByteList)
      (g := fun x => x.val.2.1) fun _ => rfl
    exact decide_eq_of_enc (encA := fun _ => encBool)
      (encProd_snd hrest)
      ((computable_byteList_isEmpty.comp hm).of_enc_eq (encD := encBits) fun _ => rfl)

private noncomputable def tls13SchnorrCtx :
    TLS13EncCtx schnorrGroups tls13SchnorrScheme (fun _ => Unit) (fun _ => Unit) where
  hGen _ := rfl
  encR p := encBitString p.secParam
  encAux _ := encUnit
  encK p := encBitString p.secParam
  encD p := encBitString p.secParam
  encPK _ := encUnit
  encSK _ := encUnit
  encSig _ := encBool
  encSt₁ _ := encUnit
  encSt₂ _ := encUnit
  hUnifR := ComputableInPolyTime.uniformBitString computable_schnorrParam_sec
  hUnifK := ComputableInPolyTime.uniformBitString computable_schnorrParam_sec
  hEarlySecret := encBitString_zero computable_schnorrParam_sec
  hEmptyHash := encBitString_zero computable_schnorrParam_sec
  hServerEE := .const (encUnit ())
  hServerCert := .const (encUnit ())
  hExtractDH := computable_tls13SchnorrExtractDH
  hExtractZero := of_schnorrParamInput fun _ hv => hv
  hDeriveFinishedKey := of_schnorrParamInput fun _ hv => encBitString_not hv
  hExpand := of_schnorrParamInput fun _ hv =>
    encBitString_add (encProd_fst hv) (encProd_snd (encProd_snd hv))
  hHsHash := computable_tls13SchnorrHsHash
  hCVSignMsg := computable_tls13SchnorrCVSignMsg
  hFinHash := computable_tls13SchnorrFinHash
  hApHash := computable_tls13SchnorrApHash
  hEncodeCV := computable_tls13SchnorrEncodeCV
  hEncodeFin := computable_tls13SchnorrEncodeFin
  hMac := of_schnorrParamInput fun _ hv => encBitString_add (encProd_fst hv) (encProd_snd hv)
  hSigKeyGen := (ComputableInPolyTime.const (encProd encUnit encUnit ((), ()))).isPPTOn
  hSigSign := isPPTOn_tls13SchnorrSigSign
  hSigVerify := computable_tls13SchnorrSigVerify

private noncomputable def noiseSchnorrScheme (p : SchnorrParam) :
    NoiseXXScheme (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
      (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) where
  g := schnorrGroups.generator p.groupParameters
  initChainingKey := 0
  initHash := 0
  mixHashOp h bs := h + BitString.ofList p.secParam (encByteList bs)
  hkdf2 ck dh :=
    (ck + BitString.ofList p.secParam (schnorrGroups.encode p.groupParameters dh), ck)
  splitOp ck := (ck, ckᶜ)
  aeadStatic :=
    { encrypt := fun _ pt _ _ => pt
      decrypt := fun _ ct _ _ => some ct }
  aeadEmpty :=
    { encrypt := fun k _ ad _ => k + ad
      decrypt := fun k ct ad _ => if ct = k + ad then some () else none }
  encodeGroup := fun x => bitsToBytesISO (schnorrGroups.encodeEmbedding p.groupParameters x)
  encodeCTStatic := fun x => bitsToBytesISO (schnorrGroups.encodeEmbedding p.groupParameters x)
  encodeCTEmpty := fun x => bitsToBytesISO (encBitString p.secParam x)

private theorem computable_noiseSchnorrHkdf2 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          BitString p.secParam × schnorrGroups.Carrier p.groupParameters) =>
        encProd (encBitString x.param.secParam) (encBitString x.param.secParam)
          ((noiseSchnorrScheme x.param).hkdf2 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd (encBitString p.secParam) (schnorrGroups.encodeEmbedding p.groupParameters)))
      encBits :=
  of_schnorrParamInput fun hp hv =>
    let hck := encProd_fst hv
    encProd_mk
      (encBitString_add hck
        (encBitString_ofList (computable_paramInput_sec hp) (encProd_snd hv)))
      hck

private theorem computable_noiseSchnorrDecEmpty :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          BitString p.secParam × BitString p.secParam × BitString p.secParam × ℕ) =>
        ((noiseSchnorrScheme x.param).aeadEmpty.decrypt
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2).isSome)
      (encParamInput schnorrGroups _ (fun p =>
        encAEADNonceIn (encBitString p.secParam) (encBitString p.secParam)
          (encBitString p.secParam)))
      encBool :=
  of_schnorrParamInput fun _ hv => by
    have hr1 := encProd_snd hv
    have hxor := encBitString_add (encProd_fst hv) (encProd_fst (encProd_snd hr1))
    exact (decide_eq_of_enc (encProd_fst hr1) hxor).of_enc_eq fun x => by
      by_cases h : x.val.2.1 = x.val.1 + x.val.2.2.1 <;>
        simp only [noiseSchnorrScheme, h, ↓reduceIte, decide_true, decide_false] <;> rfl

private noncomputable def noiseSchnorrCtx :
    NoiseXXEncCtx schnorrGroups noiseSchnorrScheme (fun _ => Unit) where
  hGen _ := rfl
  encK p := encBitString p.secParam
  encD p := encBitString p.secParam
  encS p := schnorrGroups.encodeEmbedding p.groupParameters
  encE p := encBitString p.secParam
  encSt₁ _ := encUnit
  hUnifK := ComputableInPolyTime.uniformBitString computable_schnorrParam_sec
  hInitChainingKey := encBitString_zero computable_schnorrParam_sec
  hInitHash := encBitString_zero computable_schnorrParam_sec
  hHkdf2 := computable_noiseSchnorrHkdf2
  hSplitOp := of_schnorrParamInput fun _ hv => encProd_mk hv (encBitString_not hv)
  hMixHashG := of_schnorrParamInput fun hp hv =>
    encBitString_add (encProd_fst hv)
      (encBitString_ofList (computable_paramInput_sec hp)
        (computable_bitsToBytesISO (encProd_snd hv)).encoding_comp)
  hMixHashS := of_schnorrParamInput fun hp hv =>
    encBitString_add (encProd_fst hv)
      (encBitString_ofList (computable_paramInput_sec hp)
        (computable_bitsToBytesISO (encProd_snd hv)).encoding_comp)
  hMixHashE := of_schnorrParamInput fun hp hv =>
    encBitString_add (encProd_fst hv)
      (encBitString_ofList (computable_paramInput_sec hp)
        (computable_bitsToBytesISO (encProd_snd hv)).encoding_comp)
  hEncStatic := of_schnorrParamInput fun _ hv => encProd_fst (encProd_snd hv)
  hDecStatic := of_schnorrParamInput fun _ hv =>
    encSilentOption_some (encProd_fst (encProd_snd hv))
  hEncEmpty := of_schnorrParamInput fun _ hv =>
    encBitString_add (encProd_fst hv) (encProd_fst (encProd_snd hv))
  hDecEmpty := computable_noiseSchnorrDecEmpty

private theorem schnorrPairCodec_decode_iff (p : SchnorrParam) (req : Unit × List Bool)
    (x : schnorrGroups.Carrier p.groupParameters) :
    (@dite _ (∃ y, schnorrGroups.encode p.groupParameters y = req.2) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)) = some x ↔
      ((), schnorrGroups.encode p.groupParameters x) = req := by
  rcases req with ⟨⟨⟩, w⟩
  constructor
  · intro h
    split_ifs at h with hex
    · obtain rfl := Option.some.inj h
      exact Prod.ext rfl hex.choose_spec
  · intro h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    have hex : ∃ y, schnorrGroups.encode p.groupParameters y =
        schnorrGroups.encode p.groupParameters x := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact schnorrGroups.encode_injective p.groupParameters hex.choose_spec

private theorem schnorrPairCodec_reply_inj (p : SchnorrParam) :
    Function.Injective (fun kp : BitString p.secParam × BitString p.secParam =>
      List.ofFn kp.1 ++ List.ofFn kp.2) := by
  intro a b h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp only [List.length_ofFn])
  exact Prod.ext (List.ofFn_injective h1) (List.ofFn_injective h2)

private noncomputable def schnorrPairCodec (p : SchnorrParam) :
    OracleCodec Unit (schnorrGroups.Carrier p.groupParameters)
      fun _ => BitString p.secParam × BitString p.secParam where
  encodeQuery x := ((), schnorrGroups.encode p.groupParameters x)
  decodeQuery req :=
    @dite _ (∃ x, schnorrGroups.encode p.groupParameters x = req.2) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)
  decodeQuery_eq_some_iff := schnorrPairCodec_decode_iff p
  encodeReply _ := ⟨fun kp => List.ofFn kp.1 ++ List.ofFn kp.2, schnorrPairCodec_reply_inj p⟩

private def decBitStringPair (p : SchnorrParam) (w : List Bool) :
    BitString p.secParam × BitString p.secParam :=
  (BitString.ofList p.secParam (w.take p.secParam), BitString.ofList p.secParam (w.drop p.secParam))

private def schnorrD23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

private theorem computable_noiseFS_key1 {F : PrimeOrderGroupFamily}
    {K D CTStatic CTEmpty St₁ : HandshakeParam F → Type}
    [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    {S : ∀ p, NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (K p) (D p) (CTStatic p) (CTEmpty p)}
    (ctx : NoiseXXEncCtx F S St₁) :
    ComputableInPolyTime (fun x => ctx.encK x.param x.val.challengeKeys.1)
      ctx.encFSIn encBits := by
  have hv : ComputableInPolyTime (fun x => ctx.encFS x.param x.val) ctx.encFSIn encBits :=
    encParamInput_val_polyTime F _ ctx.encFS ComputableInPolyTime.id'
  have hv' := hv.of_enc_eq (g := fun x => encProd (ctx.encExp x.param)
    (encProd (ctx.encExp x.param) (encProd (encNoiseXXTranscript
      (ctx.encG x.param) (ctx.encS x.param) (ctx.encE x.param)) (encProd (ctx.encD x.param)
        (encProd (ctx.encK x.param) (ctx.encK x.param)))))
    (x.val.initStaticPriv, x.val.respStaticPriv, x.val.transcript,
      x.val.handshakeHash, x.val.challengeKeys))
    fun x => congrArg encBits (encNoiseXXFSView_apply _ _ _ _ _ _ x.val).symm
  have r1 := encProd_snd hv'
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  have r4 := encProd_snd r3
  exact encProd_fst r4

private theorem isPPTOn_schnorrTLSPhase3 :
    IsPPTOn tls13SchnorrCtx.encFSPhase3In encBool
      (fun x => pure (match x.val.2.2 with | some (kc, _) => decide (kc = 0) | none => false)) :=
  (of_schnorrParamInput fun hp hv => by
    have hout := (encProd_snd (encProd_snd hv)).of_enc_eq
      (encD := encSilentOption (encProd encBits encBits))
      (g := fun x => x.val.2.2.map fun k =>
        (encBitString x.param.secParam k.1, encBitString x.param.secParam k.2))
      fun x => by cases x.val.2.2 <;> rfl
    have hbody := ((ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd _ _)).decide_eq'
      ((ComputableInPolyTime.bitsReplicate false).comp
        ((computable_paramInput_sec hp).comp (ComputableInPolyTime.fst _ _)))
    exact (ComputableInPolyTime.optionElimWithInput
        (body := fun x k => decide (k.1 = List.replicate x.param.secParam false))
        hout (.const false) (hbody.of_enc_eq fun _ => rfl)).of_enc_eq fun x => by
      cases ho : x.val.2.2 with
      | none => rfl
      | some k =>
        have h0 : List.ofFn (0 : BitString x.param.secParam) =
            List.replicate x.param.secParam false := List.ofFn_const _ _
        simp only [Option.map_some, Option.elim_some, encBitString_apply, encBool_apply,
          ← h0, List.ofFn_injective.eq_iff]).isPPTOn

private theorem isPPTOn_schnorrNoiseFSAdv :
    IsPPTOn noiseSchnorrCtx.encFSIn encBool
      (fun x => pure (decide (x.val.challengeKeys.1 = 0))) :=
  (of_schnorrParamInput fun hp _ =>
    decide_eq_of_enc
      (computable_noiseFS_key1 noiseSchnorrCtx)
      (encBitString_zero (computable_paramInput_sec hp))).isPPTOn

/-- Growing-parameter positive witness over `schnorrGroups` (zero `ComputableInPolyTime.of_finite`):
unconditionally instantiates `TLS13EncCtx`, `NoiseXXEncCtx`, `isPPTOn_tls13FSCont`,
`isPPT_tls13ToDDH`, `isPPTOn_tls13ToHsExtractKDF`, `isPPT_noiseXXFSToDDH`, and
`isOraclePPTOn_noiseXXFSToEsPRF` (with unary-linear reply cap `2 * n` and
`OracleCodec.run_functionOracle_toWord`) using input-reading adversaries, and scopes
`schnorrGroups.DDH` strictly to the two asymptotic `Negligible` consequences. -/
theorem schnorrGroups_handshake_efficiency_nonvacuity (p : SchnorrParam) :
    let tlsAdv : ∀ q : SchnorrParam, TLS13Scheme.TLS13FSAdversary
        (schnorrGroups.Carrier q.groupParameters) (BitString q.secParam) Unit Bool
        (BitString q.secParam) Unit Unit Unit Unit :=
      fun _ => ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩,
        fun _ _ out => pure (match out with | some (kc, _) => decide (kc = 0) | none => false)⟩
    let noiseAdv : ∀ q : SchnorrParam, NoiseXXScheme.NoiseXXFSAdversary
        (schnorrGroups.Carrier q.groupParameters) (schnorrGroups.order q.groupParameters)
        (BitString q.secParam) (BitString q.secParam)
        (schnorrGroups.Carrier q.groupParameters) (BitString q.secParam) :=
      fun _ v => pure (decide (v.challengeKeys.1 = 0))
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := schnorrGroups)
      (fun n d X Y Z => (tls13SchnorrScheme ⟨n, d⟩).tls13ToDDH
        (tlsAdv ⟨n, d⟩).toTLS13Mitm
        ((tls13SchnorrScheme ⟨n, d⟩).tls13FSCont (tlsAdv ⟨n, d⟩)) X Y Z) ∧
    (∀ (setup : ℕ → PMF schnorrGroups.Desc), schnorrGroups.DDH setup →
      Negligible (fun n => Game.advantage
        (schnorrGroups.ddhRealGame setup (fun n d X Y Z => (tls13SchnorrScheme ⟨n, d⟩).tls13ToDDH
          (tlsAdv ⟨n, d⟩).toTLS13Mitm
          ((tls13SchnorrScheme ⟨n, d⟩).tls13FSCont (tlsAdv ⟨n, d⟩)) X Y Z) n)
        (schnorrGroups.ddhRandomGame setup (fun n d X Y Z => (tls13SchnorrScheme ⟨n, d⟩).tls13ToDDH
          (tlsAdv ⟨n, d⟩).toTLS13Mitm
          ((tls13SchnorrScheme ⟨n, d⟩).tls13FSCont (tlsAdv ⟨n, d⟩)) X Y Z) n))) ∧
    IsPPTOn tls13SchnorrCtx.encKeyIn encBool
      (fun x => (tls13SchnorrScheme x.param).tls13ToHsExtractKDF
        (schnorrGroups.familySampleExp x.param.secParam x.param.groupParameters)
        (tlsAdv x.param).toTLS13Mitm
        ((tls13SchnorrScheme x.param).tls13FSCont (tlsAdv x.param)) x.val) ∧
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := schnorrGroups)
      (fun n d X Y Z => (noiseSchnorrScheme ⟨n, d⟩).noiseXXFSToDDH
        (schnorrGroups.familySampleExp n d) (noiseAdv ⟨n, d⟩) false X Y Z) ∧
    (∀ (setup : ℕ → PMF schnorrGroups.Desc), schnorrGroups.DDH setup →
      Negligible (fun n => Game.advantage
        (schnorrGroups.ddhRealGame setup (fun n d X Y Z =>
          (noiseSchnorrScheme ⟨n, d⟩).noiseXXFSToDDH
            (schnorrGroups.familySampleExp n d) (noiseAdv ⟨n, d⟩) false X Y Z) n)
        (schnorrGroups.ddhRandomGame setup (fun n d X Y Z =>
          (noiseSchnorrScheme ⟨n, d⟩).noiseXXFSToDDH
            (schnorrGroups.familySampleExp n d) (noiseAdv ⟨n, d⟩) false X Y Z) n))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (schnorrPairCodec q).toWord (fun _ => 2 * q.secParam) (fun _ => decBitStringPair q)
        ((noiseSchnorrScheme q).noiseXXFSToEsPRF
          (schnorrGroups.familySampleExp q.secParam q.groupParameters) (noiseAdv q) false)) ∧
    (∀ oracle : schnorrGroups.Carrier p.groupParameters →
        ProbComp (BitString p.secParam × BitString p.secParam),
      ProbComp.eval (((schnorrPairCodec p).toWord (fun _ => 2 * p.secParam)
        (fun _ => decBitStringPair p)
        ((noiseSchnorrScheme p).noiseXXFSToEsPRF
          (schnorrGroups.familySampleExp p.secParam p.groupParameters) (noiseAdv p) false)).run
        ((schnorrPairCodec p).functionOracle oracle)) =
      ProbComp.eval (((noiseSchnorrScheme p).noiseXXFSToEsPRF
        (schnorrGroups.familySampleExp p.secParam p.groupParameters) (noiseAdv p) false).run
        oracle)) := by
  intro tlsAdv noiseAdv
  have hP1 : IsPPTOn tls13SchnorrCtx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val;
        tls13SchnorrCtx.encPhase1Out x.param <$> (tlsAdv x.param).phase1 pk ch) :=
    ((of_schnorrParamInput fun _ hv =>
      encProd_mk (encProd_snd hv) (.const (encUnit ()))).isPPTOn).congr
      fun ⟨_, _, _⟩ => by simp only [tlsAdv, map_pure]; rfl
  have hP2 : IsPPTOn tls13SchnorrCtx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val;
        tls13SchnorrCtx.encPhase2Out x.param <$> (tlsAdv x.param).phase2 st₁ fl) :=
    ((of_schnorrParamInput fun _ hv =>
      encProd_mk (encProd_snd hv) (.const (encUnit ()))).isPPTOn).congr
      fun ⟨_, _, _⟩ => by simp only [tlsAdv, map_pure]; rfl
  have hFSCont := isPPTOn_tls13FSCont tls13SchnorrCtx tlsAdv
    (isPPTOn_schnorrTLSPhase3.congr fun ⟨_, _, _, o⟩ => by
      dsimp only [tlsAdv]
      cases o <;> simp only)
  have hNoiseAdv : IsPPTOn noiseSchnorrCtx.encFSIn encBool
      (fun x => noiseAdv x.param x.val) := isPPTOn_schnorrNoiseFSAdv
  have hEncQ : ComputableInPolyTime (fun x => (schnorrPairCodec x.param).encodeQuery x.val)
      noiseSchnorrCtx.encGroupQueryIn (encProd encUnit encBits) :=
    of_schnorrParamInput fun _ hv => (ComputableInPolyTime.const ()).prod hv
  have hDecKK : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool =>
        noiseSchnorrCtx.encKeyPair x.1 (decBitStringPair x.1 x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    let hn := computable_schnorrParam_sec.comp
      (ComputableInPolyTime.fst (encHandshakeParam schnorrGroups) encBits)
    let hw := ComputableInPolyTime.snd (encHandshakeParam schnorrGroups) encBits
    encProd_mk
      (encBitString_ofList hn (ComputableInPolyTime.bitsTakeWithInput hw hn))
      (encBitString_ofList hn (ComputableInPolyTime.bitsDropWithInput hw hn))
  have hCap : ComputableInPolyTime (fun q : SchnorrParam => 2 * q.secParam)
      (encHandshakeParam schnorrGroups) encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) computable_schnorrParam_sec
  have hTlsDDH := isPPT_tls13ToDDH tls13SchnorrCtx (fun q => (tlsAdv q).toTLS13Mitm) hP1 hP2
    (fun q => (tls13SchnorrScheme q).tls13FSCont (tlsAdv q)) hFSCont
  have hNoiseDDH := isPPT_noiseXXFSToDDH noiseSchnorrCtx noiseAdv hNoiseAdv false
  refine ⟨hTlsDDH, fun _ hddh => hddh _ hTlsDDH,
    isPPTOn_tls13ToHsExtractKDF tls13SchnorrCtx (fun q => (tlsAdv q).toTLS13Mitm) hP1 hP2
      (fun q => (tls13SchnorrScheme q).tls13FSCont (tlsAdv q)) hFSCont,
    hNoiseDDH, fun _ hddh => hddh _ hNoiseDDH,
    isOraclePPTOn_noiseXXFSToEsPRF noiseSchnorrCtx noiseAdv hNoiseAdv false
      encUnit schnorrPairCodec hEncQ decBitStringPair hDecKK (fun q => 2 * q.secParam) hCap,
    fun oracle => (schnorrPairCodec p).run_functionOracle_toWord oracle
      (fun _ ⟨k₁, k₂⟩ _ => by
        change (List.ofFn k₁ ++ List.ofFn k₂).length ≤ 2 * p.secParam
        rw [List.length_append, List.length_ofFn, List.length_ofFn]
        omega)
      (fun _ ⟨k₁, k₂⟩ => by
        change (BitString.ofList p.secParam ((List.ofFn k₁ ++ List.ofFn k₂).take p.secParam),
          BitString.ofList p.secParam ((List.ofFn k₁ ++ List.ofFn k₂).drop p.secParam)) = (k₁, k₂)
        rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
          BitString.ofList_ofFn, BitString.ofList_ofFn]) _⟩

/-- Growing-parameter concrete forward-secrecy bound witness: connects `familySampleExp` with
explicit sampling-loss term `δ = 1 / 2 ^ p.secParam` (`6 * δ < 1` for `p.secParam ≥ 3`,
`8 * δ < 1` for `p.secParam ≥ 4`) to both `tls13_forwardSecrecy_adv_le` and
`noiseXX_forwardSecrecy_adv_le` on any `p : SchnorrParam`. -/
theorem schnorrGroups_forwardSecrecy_bounds (p : SchnorrParam)
    (A : TLS13Scheme.TLS13FSAdversary (schnorrGroups.Carrier p.groupParameters)
      (BitString p.secParam) Unit Bool (BitString p.secParam) Unit Unit Unit Unit)
    (B : NoiseXXScheme.NoiseXXFSAdversary (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam)) :
    letI : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
    let S₁ := tls13SchnorrScheme p
    let S₂ := noiseSchnorrScheme p
    let samp := schnorrGroups.familySampleExp p.secParam p.groupParameters
    let δ : ℝ≥0 := 1 / 2 ^ p.secParam
    (Experiment.advantage (S₁.tls13FSExperiment A false) (S₁.tls13FSExperiment A true) ≤
      Experiment.succProbability
        (forgeExperiment S₁.sigKeyGen (Signer.oneTime (Signer.ofSign S₁.sigSign))
          (fun pk _ m σ => S₁.sigVerify pk m σ) freshMessage
          (S₁.tls13ToSigForger samp A.toTLS13Mitm)) +
      Experiment.succProbability
        (S₁.tls13CollisionExperiment (S₁.tls13ToCVCRHF samp A.toTLS13Mitm)) +
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₁.g
         (S₁.tls13ToDDH A.toTLS13Mitm (S₁.tls13FSCont A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₁.extractDH S₁.derivedEarly) (PMF.uniformOfFintype _)
         (fun _ k => ProbComp.eval
           (S₁.tls13ToHsExtractKDF samp A.toTLS13Mitm (S₁.tls13FSCont A) k)) +
       PRF.advantage (fun k q => S₁.expand k q.1 q.2)
         (S₁.tls13ToHsExpandPRF samp A.toTLS13Mitm (S₁.tls13FSCont A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         S₁.extractZero (PMF.uniformOfFintype _)
         (fun _ k => ProbComp.eval (S₁.tls13FSToMsExtractKDF samp A k)) +
       PRF.advantage (fun k q => S₁.expand k q.1 q.2) (S₁.tls13FSToApExpandPRF samp A)) +
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₁.g
         (S₁.tls13ToDDH A.toTLS13Mitm (S₁.tls13FSIdealCont A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₁.extractDH S₁.derivedEarly) (PMF.uniformOfFintype _)
         (fun _ k => ProbComp.eval
           (S₁.tls13ToHsExtractKDF samp A.toTLS13Mitm (S₁.tls13FSIdealCont A) k)) +
       PRF.advantage (fun k q => S₁.expand k q.1 q.2)
         (S₁.tls13ToHsExpandPRF samp A.toTLS13Mitm (S₁.tls13FSIdealCont A))) +
      6 * δ) ∧
    (Experiment.advantage (S₂.noiseXXFSExperiment B false) (S₂.noiseXXFSExperiment B true) ≤
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₂.g (S₂.noiseXXFSToDDH samp B false) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₂.hkdf2 S₂.initChainingKey) (PMF.uniformOfFintype _)
         (fun _ out => ProbComp.eval (S₂.noiseXXFSToEeKDF samp B false out)) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToEsPRF samp B false) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToSePRF samp B false)) +
      KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
        S₂.splitOp (PMF.uniformOfFintype _)
        (fun _ keys => ProbComp.eval (S₂.noiseXXFSToSplitKDF samp B keys)) +
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₂.g (S₂.noiseXXFSToDDH samp B true) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₂.hkdf2 S₂.initChainingKey) (PMF.uniformOfFintype _)
         (fun _ out => ProbComp.eval (S₂.noiseXXFSToEeKDF samp B true out)) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToEsPRF samp B true) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToSePRF samp B true)) +
      8 * δ) := by
  let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
  exact ⟨(tls13SchnorrScheme p).tls13_forwardSecrecy_adv_le
      (schnorrGroups.smul_generator_bijective p.groupParameters)
      (schnorrGroups.familySampleExp p.secParam p.groupParameters)
      (schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters) A,
    (noiseSchnorrScheme p).noiseXX_forwardSecrecy_adv_le
      (schnorrGroups.smul_generator_bijective p.groupParameters)
      (schnorrGroups.familySampleExp p.secParam p.groupParameters)
      (schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters) B⟩

private theorem eval_uniform_bitString1_pair_pred (P : BitString 1 → BitString 1 → Bool)
    (hsum : (∑ x : BitString 1 × BitString 1, if true = P x.1 x.2 then (1 : ℕ) else 0) = 2) :
    (ProbComp.eval (do let k ← $ᵗ (BitString 1 × BitString 1); pure (P k.1 k.2))) true =
      (1 / 2 : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
    PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [tsum_fintype]
  have hcard : Fintype.card (BitString 1 × BitString 1) = 4 := by decide
  have hsum' : (∑ x : BitString 1 × BitString 1,
      @ite ℝ≥0∞ (true = P x.1 x.2) (Classical.propDecidable _) 1 0) = 2 := by
    have hcast := congrArg (Nat.cast (R := ℝ≥0∞)) hsum
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at hcast
    convert hcast using 2
    split_ifs <;> rfl
  rw [hcard, Nat.cast_ofNat, ← Finset.mul_sum, hsum', mul_comm, ← div_eq_mul_inv,
    ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Negative asymptotic boundary witness: fixing a constant finite Schnorr group (`p = 23, q = 11,
g = 2`) violates `PrimeOrderGroupFamily.DDH`, confirming that fixed-group instances cannot satisfy
asymptotic DDH. -/
theorem not_schnorrGroups_ddh_const_d23 :
    ¬ schnorrGroups.DDH (fun _ => PMF.pure (schnorrD23 : schnorrGroups.Desc)) :=
  PrimeOrderGroupFixture.not_ddh_const schnorrGroups schnorrD23

private theorem tls13FS_adv_half {G : Type} [AddCommGroup G] {q : ℕ} [NeZero q] [Module (ZMod q) G]
    (S : TLS13Scheme G q (BitString 1) Unit (BitString 1) (BitString 1) Unit Unit Bool)
    (hkg : S.sigKeyGen = pure ((), ())) (hss : ∀ sk m, S.sigSign sk m = pure m.isEmpty)
    (hsv : ∀ pk m σ, S.sigVerify pk m σ = decide (σ = m.isEmpty))
    (hExp : ∀ k l₁ l₂ d, S.expand k l₁ d = S.expand k l₂ d) :
    let A : TLS13Scheme.TLS13FSAdversary G (BitString 1) Unit Bool (BitString 1)
        Unit Unit Unit Unit :=
      ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩,
        fun _ _ out => pure (match out with | some (kc, ks) => decide (kc = ks) | none => false)⟩
    Experiment.advantage (S.tls13FSExperiment A false) (S.tls13FSExperiment A true) =
      (1 / 2 : ℝ≥0) := by
  intro A
  let mkFl (x y : ZMod q) (rC rS : BitString 1) :
      TLS13ServerFlight G (BitString 1) Unit Bool (BitString 1) :=
    let ch : TLS13ClientHello _ _ := ⟨rC, x • S.g⟩
    let sh : TLS13ServerHello _ _ := ⟨rS, y • S.g⟩
    let sig := (S.cvSignMsg ⟨ch, sh, S.serverEE, S.serverCert⟩).isEmpty
    let sHTS := S.expand (S.extractDH S.derivedEarly (y • (x • S.g))) .sHsTraffic (S.hsHash ch sh)
    let tag := S.mac (S.deriveFinishedKey sHTS)
      (S.finHash ⟨⟨ch, sh, S.serverEE, S.serverCert⟩, sig⟩)
    ⟨sh, S.serverEE, S.serverCert, sig, tag⟩
  have hcf : ∀ (x y : ZMod q) (rC rS : BitString 1),
      ∃ tFull ksC, S.clientFinish () x ⟨rC, x • S.g⟩ (mkFl x y rC rS) = some (tFull, ksC) ∧
        ksC.clientAppTrafficSecret = ksC.serverAppTrafficSecret := by
    intro x y rC rS
    have hdh : x • (y • S.g) = y • (x • S.g) := by rw [smul_smul, smul_smul, mul_comm]
    refine ⟨⟨⟨⟨⟨rC, x • S.g⟩, (mkFl x y rC rS).sh, S.serverEE, S.serverCert⟩,
        (mkFl x y rC rS).certVerify⟩, (mkFl x y rC rS).finished⟩,
      S.deriveKeySchedule (x • (y • S.g)) (S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩)
        (S.apHash ⟨⟨⟨⟨rC, x • S.g⟩, (mkFl x y rC rS).sh, S.serverEE, S.serverCert⟩,
          (mkFl x y rC rS).certVerify⟩, (mkFl x y rC rS).finished⟩), ?_,
      hExp _ .cApTraffic .sApTraffic _⟩
    simp only [TLS13Scheme.clientFinish, TLS13Scheme.deriveKeySchedule, mkFl, hsv, hdh,
      decide_true, Bool.true_and, ↓reduceIte]
  have hreal : ProbComp.eval (S.tls13FSExperiment A false) true = 1 := by
    have hpmf : ProbComp.eval (S.tls13FSExperiment A false) = PMF.pure true := by
      simp only [TLS13Scheme.tls13FSExperiment, TLS13Scheme.clientInit, TLS13Scheme.serverRespond,
        A, hkg, hss, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      refine (congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.bind _) (funext fun rC => congrArg (PMF.bind _) (funext fun rS => by
          obtain ⟨_, _, h1, h2⟩ := hcf x y rC rS
          dsimp only [mkFl] at h1
          rw [h1]
          dsimp only
          rw [h2, decide_eq_true rfl, ProbComp.eval_pure]))))).trans ?_
      simp only [PMF.bind_const]
    rw [hpmf]
    simp only [PMF.pure_apply, ↓reduceIte]
  have hideal : ProbComp.eval (S.tls13FSExperiment A true) true = (1 / 2 : ℝ≥0∞) := by
    have hpmf : ProbComp.eval (S.tls13FSExperiment A true) =
        ProbComp.eval (ProbComp.uniform (BitString 1 × BitString 1) >>= fun k =>
          pure (decide (k.1 = k.2))) := by
      simp only [TLS13Scheme.tls13FSExperiment, TLS13Scheme.clientInit, TLS13Scheme.serverRespond,
        A, hkg, hss, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      refine (congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.bind _) (funext fun rC => congrArg (PMF.bind _) (funext fun rS =>
          show _ = ProbComp.eval (ProbComp.uniform (BitString 1) >>= fun kc =>
            ProbComp.uniform (BitString 1) >>= fun ks => pure (decide (kc = ks))) by
            obtain ⟨_, _, h1, _⟩ := hcf x y rC rS
            dsimp only [mkFl] at h1
            rw [h1]))))).trans ?_
      simp only [PMF.bind_const, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        ← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hpmf]
    exact eval_uniform_bitString1_pair_pred (fun a b => decide (a = b)) (by decide)
  ext
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal, hideal]
  norm_num

/-- Negative non-triviality witness for `tls13FSExperiment`: on `tls13SchnorrScheme ⟨1, schnorrD23⟩`
(whose `expand` ignores the RFC 8446 label, so `cApTraffic = sApTraffic`), a passive adversary
checking `kc = ks` achieves exact forward-secrecy distinguishing advantage `1 / 2 > 0`. -/
theorem tls13FS_degenerate_adv_half :
    let p : SchnorrParam := ⟨1, schnorrD23⟩
    let A : TLS13Scheme.TLS13FSAdversary (schnorrGroups.Carrier p.groupParameters)
        (BitString 1) Unit Bool (BitString 1) Unit Unit Unit Unit :=
      ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩,
        fun _ _ out => pure (match out with | some (kc, ks) => decide (kc = ks) | none => false)⟩
    Experiment.advantage
      ((tls13SchnorrScheme p).tls13FSExperiment A false)
      ((tls13SchnorrScheme p).tls13FSExperiment A true) = (1 / 2 : ℝ≥0) :=
  tls13FS_adv_half (tls13SchnorrScheme ⟨1, schnorrD23⟩) rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- Negative non-triviality witness for `noiseXXFSExperiment`: on
`noiseSchnorrScheme ⟨1, schnorrD23⟩` (whose `splitOp` outputs `(ck, ckᶜ)`), checking
`keys.2 = keys.1ᶜ` achieves exact forward-secrecy distinguishing advantage `1 / 2 > 0`. -/
theorem noiseXXFS_degenerate_adv_half :
    let p : SchnorrParam := ⟨1, schnorrD23⟩
    let A : NoiseXXScheme.NoiseXXFSAdversary
        (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
        (BitString 1) (BitString 1) (schnorrGroups.Carrier p.groupParameters) (BitString 1) :=
      fun v => pure (decide (v.challengeKeys.2 = v.challengeKeys.1ᶜ))
    Experiment.advantage
      ((noiseSchnorrScheme p).noiseXXFSExperiment A false)
      ((noiseSchnorrScheme p).noiseXXFSExperiment A true) = (1 / 2 : ℝ≥0) := by
  intro p A
  have hreal_pmf : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A false) =
      PMF.pure true := by
    simp only [NoiseXXScheme.noiseXXFSExperiment, NoiseXXScheme.buildFromEE, NoiseXXScheme.split,
      noiseSchnorrScheme, A, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      decide_true]
    simp only [PMF.bind_const]
  have hreal : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A false) true = 1 := by
    rw [hreal_pmf]
    simp only [PMF.pure_apply, ↓reduceIte]
  have hideal : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A true) true =
      (1 / 2 : ℝ≥0∞) := by
    have hideal_pmf : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A true) =
        ProbComp.eval (ProbComp.uniform (BitString 1 × BitString 1) >>= fun k =>
          pure (decide (k.2 = k.1ᶜ))) := by
      let body := ProbComp.eval (ProbComp.uniform (BitString 1 × BitString 1) >>= fun k =>
        pure (decide (k.2 = k.1ᶜ)))
      trans (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ =>
        (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ =>
          (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ =>
            (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ => body
      · simp only [NoiseXXScheme.noiseXXFSExperiment, A, ↓reduceIte, ProbComp.eval_bind,
          ProbComp.eval_pure, body]
        rfl
      · simp only [PMF.bind_const]
        rfl
    rw [hideal_pmf]
    exact eval_uniform_bitString1_pair_pred (fun a b => decide (b = aᶜ)) (by decide)
  ext
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal, hideal]
  norm_num

/-! ### Growing-Parameter `SelfieEncCtx` and `TLS13HybridEncCtx` Witnesses (Zero `of_finite`) -/

private abbrev SelfieKeyedParam := SelfieParam (List Bool)

private def selfieGrowingScheme (p : SelfieKeyedParam) :
    PSKHandshakeScheme Bool Bool (BitString p.secParam) (BitString p.secParam) where
  group := .x25519MLKEM768
  deriveFinKey k d := k + d
  deriveAppKey k d := k + d
  mac fk d := fk + d
  hash bs := BitString.ofList p.secParam (p.publicParam ++ encByteList bs)
  wire := boolPSKWire

private theorem computable_boolByte :
    ComputableInPolyTime (fun b : Bool => [if b then (1 : Byte) else 0]) encBool encByteList := by
  realize_ppt

private theorem encodeBound_boolPSK (c s rC rS : Bool) :
    boolPSKWire.encodeBoundTranscript .x25519MLKEM768 c s ⟨rC⟩ ⟨rS⟩ =
      [0, 1] ++ [if c then (1 : Byte) else 0] ++ [0, 1] ++ [if s then (1 : Byte) else 0] ++
        [0x02, 0x11, 0xEC, 0x00, 0x0A, 0x01, 0x00, 0x00, 0x01] ++ [if rC then (1 : Byte) else 0] ++
        [0x02, 0x00, 0x00, 0x01] ++ [if rS then (1 : Byte) else 0] := by
  cases c <;> cases s <;> cases rC <;> cases rS <;> decide

private theorem computable_selfieGrowingEncodeBound :
    ComputableInPolyTime
      (fun x : SelfieParamInput (List Bool)
          (fun _ => Bool × Bool × PSKClientHello Bool × PSKServerHello Bool) =>
        (selfieGrowingScheme x.param).encodeTranscript true
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)
      (encSelfieParamInput (List Bool) encBits _ (fun _ =>
        encProd encBool (encProd encBool
          (encProd (encPSKClientHello encBool) (encPSKServerHello encBool)))))
      encByteList := by
  let T := SelfieParamInput (List Bool)
    (fun _ => Bool × Bool × PSKClientHello Bool × PSKServerHello Bool)
  have hv := encSelfieParamInput_val_polyTime (List Bool) encBits
    (fun _ => Bool × Bool × PSKClientHello Bool × PSKServerHello Bool)
    (fun _ => encProd encBool (encProd encBool
      (encProd (encPSKClientHello encBool) (encPSKServerHello encBool)))) .id'
  have hc : ComputableInPolyTime (fun x : T => x.val.1) _ encBool :=
    (encProd_fst hv).of_enc_eq fun _ => rfl
  have hs : ComputableInPolyTime (fun x : T => x.val.2.1) _ encBool :=
    (encProd_fst (encProd_snd hv)).of_enc_eq fun _ => rfl
  have hrC : ComputableInPolyTime (fun x : T => x.val.2.2.1.clientRandom) _ encBool :=
    (encProd_fst (encProd_snd (encProd_snd hv))).of_enc_eq fun _ => rfl
  have hrS : ComputableInPolyTime (fun x : T => x.val.2.2.2.serverRandom) _ encBool :=
    (encProd_snd (encProd_snd (encProd_snd hv))).of_enc_eq fun _ => rfl
  have hcat := ComputableInPolyTime.byteList_append'
    (ComputableInPolyTime.byteList_append'
      (ComputableInPolyTime.byteList_append'
        (ComputableInPolyTime.byteList_append'
          (ComputableInPolyTime.byteList_append'
            (ComputableInPolyTime.byteList_append'
              (ComputableInPolyTime.byteList_append' (.const ([0, 1] : List Byte))
                (computable_boolByte.comp hc))
              (.const ([0, 1] : List Byte)))
            (computable_boolByte.comp hs))
          (.const ([0x02, 0x11, 0xEC, 0x00, 0x0A, 0x01, 0x00, 0x00, 0x01] : List Byte)))
        (computable_boolByte.comp hrC))
      (.const ([0x02, 0x00, 0x00, 0x01] : List Byte)))
    (computable_boolByte.comp hrS)
  exact hcat.of_enc_eq fun ⟨_, c, s, ⟨rC⟩, ⟨rS⟩⟩ =>
    congrArg encByteList (encodeBound_boolPSK c s rC rS)

private noncomputable def selfieGrowingCtx :
    SelfieEncCtx encBits selfieGrowingScheme (fun _ => Unit) where
  encId _ := encBool
  encR _ := encBool
  encK p := encBitString p.secParam
  encD p := encBitString p.secParam
  encSt₁ _ := encUnit
  hUnifR := (isPPTOn_uniform_bool (encSelfieParam (List Bool) encBits)).map
    (ComputableInPolyTime.id'.encoding_comp)
  hUnifK := ComputableInPolyTime.uniformBitString
    (encSelfieParam_secParam_polyTime (List Bool) encBits .id')
  hDeriveFinKey :=
    let hv := encSelfieParamInput_val_polyTime (List Bool) encBits _
      (fun p => encProd (encBitString p.secParam) (encBitString p.secParam)) .id'
    encBitString_add (encProd_fst hv) (encProd_snd hv)
  hMac :=
    let hv := encSelfieParamInput_val_polyTime (List Bool) encBits _
      (fun p => encProd (encBitString p.secParam) (encBitString p.secParam)) .id'
    encBitString_add (encProd_fst hv) (encProd_snd hv)
  hHash :=
    let hp := encSelfieParamInput_param_polyTime (List Bool) encBits
      (fun _ => List Byte) (fun _ => encByteList) .id'
    let hv := encSelfieParamInput_val_polyTime (List Bool) encBits
      (fun _ => List Byte) (fun _ => encByteList) .id'
    encBitString_ofList
      ((encSelfieParam_secParam_polyTime (List Bool) encBits .id').comp hp)
      (ComputableInPolyTime.bitsAppend
        ((encSelfieParam_publicParam_polyTime (List Bool) encBits .id').comp hp) hv)
  hEncodeBound := computable_selfieGrowingEncodeBound

/-- Growing-parameter keyed `SelfieEncCtx` positive witness (zero `ComputableInPolyTime.of_finite`):
instantiates all 7 uniform `(1^n, param)` Selfie PPT and oracle-PPT certificates (with unary-linear
reply cap `p.secParam` and exact `OracleCodec.run_functionOracle_toWord` round-trip). -/
theorem selfie_growing_efficiency_nonvacuity (p : SelfieKeyedParam) :
    let codec (q : SelfieKeyedParam) :=
      embeddingWordCodec (encBitString q.secParam) (encBitString q.secParam)
    IsPPTOn selfieGrowingCtx.encCHIn encBits (fun x =>
      encSelfiePhase1Out (selfieGrowingCtx.encId x.param)
        (selfieGrowingCtx.encR x.param) encUnit <$>
        (selfieReflectionMitm (R := Bool) (K := BitString x.param.secParam) false).phase1 x.val) ∧
    IsPPTOn selfieGrowingCtx.encReflPhase2In encBits (fun x =>
      let (st, fl) := x.val
      selfieGrowingCtx.encFl x.param <$>
        (selfieReflectionMitm (R := Bool) (K := BitString x.param.secParam) false).phase2 st fl) ∧
    IsPPTOn selfieGrowingCtx.encKeyPairIn encBool
      (fun x => selfieKeyEqDistinguisher x.val.1 x.val.2) ∧
    IsPPTOn (encSelfieParam (List Bool) encBits) (encProd encByteList encByteList)
      (fun q => (selfieGrowingScheme q).selfieToCRHF false true (selfieReflectionMitm false)) ∧
    IsOraclePPTOn (encSelfieParam (List Bool) encBits) encBool (fun q =>
      (codec q).toWord (fun _ => q.secParam) (fun _ w => BitString.ofList q.secParam w)
        ((selfieGrowingScheme q).selfieToFkPRF false true (selfieReflectionMitm false))) ∧
    (∀ oracle : BitString p.secParam → ProbComp (BitString p.secParam),
      ProbComp.eval (((codec p).toWord (fun _ => p.secParam)
        (fun _ w => BitString.ofList p.secParam w)
        ((selfieGrowingScheme p).selfieToFkPRF false true (selfieReflectionMitm false))).run
        ((codec p).functionOracle oracle)) =
      ProbComp.eval (((selfieGrowingScheme p).selfieToFkPRF false true
        (selfieReflectionMitm false)).run oracle)) ∧
    IsPPTOn (encSelfieParam (List Bool) encBits) encBits (fun q =>
      encProd (selfieGrowingCtx.encD q) (selfieGrowingCtx.encMS q) <$>
        (selfieGrowingScheme q).selfieToMACChoose false true (selfieReflectionMitm false)) ∧
    IsPPTOn selfieGrowingCtx.encMACGuessIn encBits (fun x =>
      encProd (selfieGrowingCtx.encD x.param) (selfieGrowingCtx.encK x.param) <$>
        PSKHandshakeScheme.selfieToMACGuess x.val.1 x.val.2) := by
  intro codec
  have hP1 := isPPTOn_selfieReflectionMitm_phase1 selfieGrowingCtx (fun _ => false)
    (.const (encBool false))
  have hP2 := isPPTOn_selfieReflectionMitm_phase2 selfieGrowingCtx (fun _ => false)
  have hEncQ : ComputableInPolyTime (fun x => (codec x.param).encodeQuery x.val)
      selfieGrowingCtx.encDigestIn (encProd encUnit encBits) :=
    (ComputableInPolyTime.const ()).prod
      (encSelfieParamInput_val_polyTime (List Bool) encBits _ (fun q => encBitString q.secParam)
        .id')
  have hDecK : ComputableInPolyTime
      (fun x : SelfieKeyedParam × List Bool =>
        selfieGrowingCtx.encK x.1 (BitString.ofList x.1.secParam x.2))
      (encProd (encSelfieParam (List Bool) encBits) encBits) encBits :=
    encBitString_ofList
      ((encSelfieParam_secParam_polyTime (List Bool) encBits .id').comp
        (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hCap := encSelfieParam_secParam_polyTime (List Bool) encBits .id'
  exact ⟨hP1, hP2, isPPTOn_selfieKeyEqDistinguisher selfieGrowingCtx,
    isPPTOn_selfieToCRHF selfieGrowingCtx (fun _ => false) (fun _ => true)
      (.const (encBool false)) (.const (encBool true))
      (fun _ => selfieReflectionMitm false) hP1 hP2,
    isOraclePPTOn_selfieToFkPRF selfieGrowingCtx (fun _ => false) (fun _ => true)
      (.const (encBool false)) (.const (encBool true)) (fun _ => selfieReflectionMitm false)
      hP1 hP2 encUnit codec hEncQ (fun q w => BitString.ofList q.secParam w) hDecK
      (fun q => q.secParam) hCap,
    fun oracle => (codec p).run_functionOracle_toWord oracle
      (fun _ k _ => by
        simp only [codec, embeddingWordCodec, encBitString_apply, List.length_ofFn, le_refl])
      (fun _ k => by
        simp only [codec, embeddingWordCodec, encBitString_apply, BitString.ofList_ofFn]) _,
    isPPTOn_selfieToMACChoose selfieGrowingCtx (fun _ => false) (fun _ => true)
      (.const (encBool false)) (.const (encBool true))
      (fun _ => selfieReflectionMitm false) hP1 hP2,
    isPPTOn_selfieToMACGuess selfieGrowingCtx⟩

private theorem length_bitsToBytesISO_hybridHello_lt (p : SchnorrParam)
    (r q : BitString p.secParam) (x : schnorrGroups.Carrier p.groupParameters) :
    (bitsToBytesISO (encProd (encBitString p.secParam)
      (encProd (encBitString p.secParam) (schnorrGroups.encodeEmbedding p.groupParameters))
      (r, q, x))).length < 256 ^ schnorrWireLen p := by
  rw [length_bitsToBytesISO, length_encProd, length_encProd]
  have hr : (encBitString p.secParam r).length = p.secParam := List.length_ofFn
  have hq : (encBitString p.secParam q).length = p.secParam := List.length_ofFn
  have hx : (schnorrGroups.encodeEmbedding p.groupParameters x).length ≤
      p.groupParameters.modulus.bits.length := by
    let d : SchnorrGroup.Desc := p.groupParameters
    let y : SchnorrGroup.Carrier d := x
    rw [show (schnorrGroups.encodeEmbedding d y).length = (SchnorrGroup.encode d y).length from rfl,
      SchnorrGroup.encode, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size (ZMod.val_lt _).le
  have h1 : (2 * (encBitString p.secParam r).length + 1 +
      (2 * (encBitString p.secParam q).length + 1 +
        (schnorrGroups.encodeEmbedding p.groupParameters x).length)) / 8 + 1 <
      schnorrWireLen p := by
    unfold schnorrWireLen; omega
  exact h1.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))

private noncomputable def hybridSchnorrScheme (p : SchnorrParam) :
    TLS13HybridScheme (BitString p.secParam) (BitString p.secParam)
      (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
      (BitString p.secParam) Unit (BitString p.secParam) (BitString p.secParam)
      Unit Unit Bool where
  group := .x25519MLKEM768
  pqKEM :=
    { keyGen := do let b ← $ᵗ BitString p.secParam; return (b, b)
      encaps := fun pk => do let s ← $ᵗ BitString p.secParam; return (pk + s, s)
      decaps := fun sk ct => some (sk + ct) }
  g := schnorrGroups.generator p.groupParameters
  earlySecret := 0
  emptyHash := 0
  extractHybrid salt ssPQ z :=
    salt + ssPQ + BitString.ofList p.secParam (schnorrGroups.encode p.groupParameters z)
  extractZero k := k
  deriveFinishedKey k := kᶜ
  expand k _ d := k + d
  hash bs := BitString.ofList p.secParam (encByteList bs)
  digestBytes d := bitsToBytesISO (encBitString p.secParam d)
  digestBytes_injective := bitsToBytesISO_injective.comp (encBitString p.secParam).injective
  mac fk d := fk + d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure m.isEmpty
  sigVerify _ m σ := decide (σ = m.isEmpty)
  serverEE := ()
  serverCert := ()
  wire :=
    { lenBytes := schnorrWireLen p
      encodeCH := fun ch => bitsToBytesISO (encHybridClientHello (encBitString p.secParam)
        (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam) ch)
      encodeSH := fun sh => bitsToBytesISO (encHybridServerHello (encBitString p.secParam)
        (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam) sh)
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := fun k => bitsToBytesISO (encBitString p.secParam k)
      encodeCH_injective := bitsToBytesISO_injective.comp (encHybridClientHello _ _ _).injective
      encodeSH_injective := bitsToBytesISO_injective.comp (encHybridServerHello _ _ _).injective
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := bitsToBytesISO_injective.comp (encBitString p.secParam).injective
      encodeCH_lt := fun ch =>
        length_bitsToBytesISO_hybridHello_lt p ch.clientRandom ch.pqPK ch.tradShare
      encodeSH_lt := fun sh =>
        length_bitsToBytesISO_hybridHello_lt p sh.serverRandom sh.pqCT sh.tradShare
      encodeAux_lt := fun _ => Nat.pow_pos (by decide : 0 < 256)
      encodeSig_lt := fun _ =>
        (by decide : 1 < 256 ^ 1).trans_le (Nat.pow_le_pow_right (by decide : 0 < 256)
          (by unfold schnorrWireLen; omega))
      encodeTag_lt := fun k => by
        rw [length_bitsToBytesISO, encBitString_apply, List.length_ofFn]
        have h : p.secParam / 8 + 1 < schnorrWireLen p := by unfold schnorrWireLen; omega
        exact h.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)) }

private theorem computable_hybridSchnorrEncodeCV :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          HybridCVTranscript (BitString p.secParam) (BitString p.secParam)
            (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) Unit) =>
        (hybridSchnorrScheme x.param).wire.encodeCVTranscript x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encHybridCVTranscript (encBitString p.secParam) (encBitString p.secParam)
          (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam) encUnit))
      encByteList :=
  of_schnorrParamInput fun hp hv =>
    let hch := encProd_fst (hv.of_enc_eq fun _ => rfl)
    let hsh := encProd_fst (encProd_snd (hv.of_enc_eq fun _ => rfl))
    let hlen := computable_schnorrWireLen.comp hp
    ComputableInPolyTime.byteList_append'
      (ComputableInPolyTime.byteList_append'
        (ComputableInPolyTime.byteList_append'
          (computable_frameWith .clientHello hlen (computable_bitsToBytesISO hch)
            fun x => (hybridSchnorrScheme x.param).wire.encodeCH_lt x.val.ch)
          (computable_frameWith .serverHello hlen (computable_bitsToBytesISO hsh)
            fun x => (hybridSchnorrScheme x.param).wire.encodeSH_lt x.val.sh))
        (computable_frameWith .encryptedExtensions hlen (.const ([] : List Byte))
          fun x => (hybridSchnorrScheme x.param).wire.encodeAux_lt ()))
      (computable_frameWith .certificate hlen (.const ([] : List Byte))
        fun x => (hybridSchnorrScheme x.param).wire.encodeAux_lt ())

private theorem encHybridFin_cv {α : Type} {enc : α ↪ List Bool}
    {PQPK PQCT G R Aux Sig : α → Type}
    {e1 : ∀ a, PQPK a ↪ List Bool} {e2 : ∀ a, PQCT a ↪ List Bool} {e3 : ∀ a, G a ↪ List Bool}
    {e4 : ∀ a, R a ↪ List Bool} {e5 : ∀ a, Aux a ↪ List Bool} {e6 : ∀ a, Sig a ↪ List Bool}
    {t : ∀ a, HybridFinTranscript (PQPK a) (PQCT a) (G a) (R a) (Aux a) (Sig a)}
    (h : ComputableInPolyTime
      (fun a => encHybridFinTranscript (e1 a) (e2 a) (e3 a) (e4 a) (e5 a) (e6 a) (t a))
      enc encBits) :
    ComputableInPolyTime
      (fun a => encHybridCVTranscript (e1 a) (e2 a) (e3 a) (e4 a) (e5 a) (t a).cv) enc encBits ∧
    ComputableInPolyTime (fun a => e6 a (t a).certVerify) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a =>
    encProd (encHybridCVTranscript (e1 a) (e2 a) (e3 a) (e4 a) (e5 a)) (e6 a)
      ((t a).cv, (t a).certVerify)) fun _ => rfl
  exact ⟨encProd_fst h1, encProd_snd h1⟩

private theorem computable_hybridSchnorrEncodeFin :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          HybridFinTranscript (BitString p.secParam) (BitString p.secParam)
            (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) Unit Bool) =>
        (hybridSchnorrScheme x.param).wire.encodeFinTranscript x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encHybridFinTranscript (encBitString p.secParam) (encBitString p.secParam)
          (schnorrGroups.encodeEmbedding p.groupParameters)
          (encBitString p.secParam) encUnit encBool))
      encByteList :=
  of_schnorrParamInput fun hp hv => by
    obtain ⟨hcvBits, hsigBits⟩ := encHybridFin_cv hv
    have hcv := computable_hybridSchnorrEncodeCV.comp
      (encParamInput_mk_polyTime schnorrGroups _ _ hp hcvBits)
    have hsig := hsigBits.of_enc_eq (encD := encBool)
      (g := fun x => x.val.certVerify) fun _ => rfl
    exact ComputableInPolyTime.byteList_append' hcv
      (computable_frameWith .certificateVerify (computable_schnorrWireLen.comp hp)
        (computable_boolByte.comp hsig)
        fun x => (hybridSchnorrScheme x.param).wire.encodeSig_lt x.val.certVerify)

private theorem computable_hybridSchnorrExtract :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          BitString p.secParam × schnorrGroups.Carrier p.groupParameters) =>
        encBitString x.param.secParam
          ((hybridSchnorrScheme x.param).extractHybrid
            (hybridSchnorrScheme x.param).derivedEarly x.val.1 x.val.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd (encBitString p.secParam) (schnorrGroups.encodeEmbedding p.groupParameters)))
      encBits :=
  of_schnorrParamInput fun hp hv => by
    have hn := computable_paramInput_sec hp
    have h0 := (encBitString_zero hn).of_enc_eq (encD := encBits)
      (g := fun x => encBitString x.param.secParam (hybridSchnorrScheme x.param).derivedEarly)
      fun _ => rfl
    exact encBitString_add (encBitString_add h0 (encProd_fst hv))
      (encBitString_ofList hn (encProd_snd hv))

private theorem isPPTOn_hybridSchnorrPQKeyGen :
    IsPPTOn (encHandshakeParam schnorrGroups) encBits (fun p =>
      encProd (encBitString p.secParam) (encBitString p.secParam) <$>
        (hybridSchnorrScheme p).pqKEM.keyGen) := by
  have hprog : IsPPTOn (encHandshakeParam schnorrGroups) encBits (fun p => do
      let b ← $ᵗ BitString p.secParam
      pure (encProd (encBitString p.secParam) (encBitString p.secParam) (b, b))) :=
    IsPPTOn.dbind (ComputableInPolyTime.uniformBitString computable_schnorrParam_sec)
      fun _ hb => (encProd_mk hb hb).isPPTOn
  refine hprog.congr fun _ => ?_
  simp only [hybridSchnorrScheme, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

private theorem isPPTOn_hybridSchnorrPQEncaps :
    IsPPTOn (encParamInput schnorrGroups (fun p => BitString p.secParam)
        (fun p => encBitString p.secParam)) encBits (fun x =>
      encProd (encBitString x.param.secParam) (encBitString x.param.secParam) <$>
        (hybridSchnorrScheme x.param).pqKEM.encaps x.val) := by
  have hprog : IsPPTOn (encParamInput schnorrGroups (fun p => BitString p.secParam)
        (fun p => encBitString p.secParam)) encBits (fun x => do
      let s ← $ᵗ BitString x.param.secParam
      pure (encProd (encBitString x.param.secParam) (encBitString x.param.secParam)
        (x.val + s, s))) := by
    have hu := ComputableInPolyTime.uniformBitString
      (computable_paramInput_sec (encParamInput_param_polyTime schnorrGroups
        (fun p => BitString p.secParam) (fun p => encBitString p.secParam) .id'))
    have hpk := encParamInput_val_polyTime schnorrGroups
      (fun p => BitString p.secParam) (fun p => encBitString p.secParam) .id'
    exact IsPPTOn.dbind hu fun s1 hs =>
      (encProd_mk (encBitString_add (hpk.comp s1) hs) hs).isPPTOn
  refine hprog.congr fun _ => ?_
  simp only [hybridSchnorrScheme, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

private theorem computable_hybridSchnorrHsHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          HybridClientHello (BitString p.secParam) (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) ×
          HybridServerHello (BitString p.secParam) (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam)) =>
        encBitString x.param.secParam ((hybridSchnorrScheme x.param).hsHash x.val.1 x.val.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd
          (encHybridClientHello (encBitString p.secParam)
            (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam))
          (encHybridServerHello (encBitString p.secParam)
            (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam))))
      encBits :=
  of_schnorrParamInput fun hp hv => by
    have hlen := computable_schnorrWireLen.comp hp
    exact (encBitString_ofList (computable_paramInput_sec hp)
      (ComputableInPolyTime.byteList_append'
        (computable_frameWith .clientHello hlen (computable_bitsToBytesISO (encProd_fst hv))
          fun x => (hybridSchnorrScheme x.param).wire.encodeCH_lt x.val.1)
        (computable_frameWith .serverHello hlen (computable_bitsToBytesISO (encProd_snd hv))
          fun x => (hybridSchnorrScheme x.param).wire.encodeSH_lt x.val.2)).encoding_comp).of_enc_eq
      fun _ => by
        simp only [TLS13HybridScheme.hsHash, HybridWireFormat.encodeHsTranscript,
          hybridSchnorrScheme, Function.comp_apply]

private theorem computable_hybridSchnorrCVSignMsg :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          HybridCVTranscript (BitString p.secParam) (BitString p.secParam)
            (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) Unit) =>
        (hybridSchnorrScheme x.param).cvSignMsg x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encHybridCVTranscript (encBitString p.secParam) (encBitString p.secParam)
          (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam) encUnit))
      encByteList :=
  of_schnorrParamInput fun hp _ =>
    (ComputableInPolyTime.byteList_append' (.const (certVerifyInput []))
      (computable_bitsToBytesISO (encBitString_ofList (computable_paramInput_sec hp)
        computable_hybridSchnorrEncodeCV.encoding_comp))).of_enc_eq fun _ => by
      simp only [TLS13HybridScheme.cvSignMsg, TLS13HybridScheme.cvHash, hybridSchnorrScheme,
        roleCertVerifyInput_server, certVerifyInput, List.append_assoc, List.append_nil]

private theorem computable_hybridSchnorrFinHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          HybridFinTranscript (BitString p.secParam) (BitString p.secParam)
            (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) Unit Bool) =>
        encBitString x.param.secParam ((hybridSchnorrScheme x.param).finHash x.val))
      (encParamInput schnorrGroups _ (fun p =>
        encHybridFinTranscript (encBitString p.secParam) (encBitString p.secParam)
          (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam)
          encUnit encBool))
      encBits :=
  of_schnorrParamInput fun hp _ =>
    (encBitString_ofList (computable_paramInput_sec hp)
      computable_hybridSchnorrEncodeFin.encoding_comp).of_enc_eq fun _ => by
      simp only [TLS13HybridScheme.finHash, hybridSchnorrScheme]

private theorem computable_hybridSchnorrApHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          HybridFullTranscript (BitString p.secParam) (BitString p.secParam)
            (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) Unit Bool
            (BitString p.secParam)) =>
        encBitString x.param.secParam ((hybridSchnorrScheme x.param).apHash x.val))
      (encParamInput schnorrGroups _ (fun p =>
        encHybridFullTranscript (encBitString p.secParam) (encBitString p.secParam)
          (schnorrGroups.encodeEmbedding p.groupParameters) (encBitString p.secParam)
          encUnit encBool (encBitString p.secParam)))
      encBits :=
  of_schnorrParamInput fun hp hv =>
    let hfin := computable_hybridSchnorrEncodeFin.comp (encParamInput_mk_polyTime schnorrGroups _ _
      hp (encProd_fst (hv.of_enc_eq fun _ => rfl)))
    let htag := computable_frameWith .finished (computable_schnorrWireLen.comp hp)
      (computable_bitsToBytesISO (encProd_snd (hv.of_enc_eq fun _ => rfl)))
      fun x => (hybridSchnorrScheme x.param).wire.encodeTag_lt x.val.finished
    (encBitString_ofList (computable_paramInput_sec hp)
      (ComputableInPolyTime.byteList_append' hfin htag).encoding_comp).of_enc_eq fun _ => by
      simp only [TLS13HybridScheme.apHash, HybridWireFormat.encodeFullTranscript,
        hybridSchnorrScheme, Function.comp_apply]
      rfl

private noncomputable def hybridSchnorrCtx :
    TLS13HybridEncCtx schnorrGroups hybridSchnorrScheme (fun _ => Unit) (fun _ => Unit) where
  hGen _ := rfl
  encPQPK p := encBitString p.secParam
  encPQSK p := encBitString p.secParam
  encPQCT p := encBitString p.secParam
  encPQSS p := encBitString p.secParam
  encR p := encBitString p.secParam
  encAux _ := encUnit
  encK p := encBitString p.secParam
  encD p := encBitString p.secParam
  encPK _ := encUnit
  encSK _ := encUnit
  encSig _ := encBool
  encSt₁ _ := encUnit
  encSt₂ _ := encUnit
  hUnifR := ComputableInPolyTime.uniformBitString computable_schnorrParam_sec
  hUnifK := ComputableInPolyTime.uniformBitString computable_schnorrParam_sec
  hPQKeyGen := isPPTOn_hybridSchnorrPQKeyGen
  hPQEncaps := isPPTOn_hybridSchnorrPQEncaps
  hEarlySecret := encBitString_zero computable_schnorrParam_sec
  hEmptyHash := encBitString_zero computable_schnorrParam_sec
  hServerEE := .const (encUnit ())
  hServerCert := .const (encUnit ())
  hExtractHybrid := computable_hybridSchnorrExtract
  hExtractZero := of_schnorrParamInput fun _ hv => hv
  hDeriveFinishedKey := of_schnorrParamInput fun _ hv => encBitString_not hv
  hExpand := of_schnorrParamInput fun _ hv =>
    encBitString_add (encProd_fst hv) (encProd_snd (encProd_snd hv))
  hHsHash := computable_hybridSchnorrHsHash
  hCVSignMsg := computable_hybridSchnorrCVSignMsg
  hFinHash := computable_hybridSchnorrFinHash
  hApHash := computable_hybridSchnorrApHash
  hEncodeCV := computable_hybridSchnorrEncodeCV
  hEncodeFin := computable_hybridSchnorrEncodeFin
  hMac := of_schnorrParamInput fun _ hv => encBitString_add (encProd_fst hv) (encProd_snd hv)
  hSigKeyGen := (ComputableInPolyTime.const (encProd encUnit encUnit ((), ()))).isPPTOn
  hSigSign := isPPTOn_tls13SchnorrSigSign
  hSigVerify := computable_tls13SchnorrSigVerify

private def hybridSchnorrAdv (p : SchnorrParam) :
    TLS13HybridScheme.HybridFSAdversary (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) Unit Bool
      (BitString p.secParam) Unit Unit Unit Unit where
  phase1 _ ch := pure (ch, ())
  phase2 _ flOpt :=
    pure (flOpt.getD ⟨⟨0, 0, schnorrGroups.generator p.groupParameters⟩, (), (), false, 0⟩, ())
  phase3 _ _ out := pure (match out with | some (kc, _) => decide (kc = 0) | none => false)

private theorem hybridSchnorrAdv_isPPT :
    IsPPTOn hybridSchnorrCtx.encPhase1In encBits
      (fun x => hybridSchnorrCtx.encPhase1Out x.param <$>
        (hybridSchnorrAdv x.param).phase1 x.val.1 x.val.2) ∧
    IsPPTOn hybridSchnorrCtx.encPhase2In encBits
      (fun x => hybridSchnorrCtx.encPhase2Out x.param <$>
        (hybridSchnorrAdv x.param).phase2 x.val.1 x.val.2) ∧
    IsPPTOn hybridSchnorrCtx.encFSPhase3In encBool
      (fun x => (hybridSchnorrAdv x.param).phase3 x.val.1 x.val.2.1 x.val.2.2) := by
  have hP2 : IsPPTOn hybridSchnorrCtx.encPhase2In encBits
      (fun x => hybridSchnorrCtx.encPhase2Out x.param <$>
        (hybridSchnorrAdv x.param).phase2 x.val.1 x.val.2) := by
    have hp := encParamInput_param_polyTime schnorrGroups _
      (fun p => encProd encUnit (encOption (hybridSchnorrCtx.encFl p))) .id'
    have hopt := encProd_snd (encParamInput_val_polyTime schnorrGroups _
      (fun p => encProd encUnit (encOption (hybridSchnorrCtx.encFl p))) .id')
    have hz := encBitString_zero (computable_schnorrParam_sec.comp hp)
    have hg := schnorrGroups.computableInPolyTime_encode_generator
      ((encHandshakeParam_groupParameters_polyTime schnorrGroups .id').comp hp)
    have hsh : ComputableInPolyTime (fun x => hybridSchnorrCtx.encSH x.param
        ⟨0, 0, schnorrGroups.generator x.param.groupParameters⟩)
        hybridSchnorrCtx.encPhase2In encBits :=
      (encProd_mk hz (encProd_mk hz hg)).of_enc_eq fun _ => rfl
    have hdef : ComputableInPolyTime (fun x => hybridSchnorrCtx.encFl x.param
        ⟨⟨0, 0, schnorrGroups.generator x.param.groupParameters⟩, (), (), false, 0⟩)
        hybridSchnorrCtx.encPhase2In encBits :=
      (encProd_mk hsh (encProd_mk (.const (encUnit ()))
        (encProd_mk (.const (encUnit ()))
          (encProd_mk (.const (encBool false)) hz)))).of_enc_eq fun _ => rfl
    have hEmpty :=
      (ListEncoding.isEmpty (enc₁ := encBool) (enc := encBits)).computableInPolyTime.comp hopt
    have hTail : ComputableInPolyTime
        (fun x => (encOption (hybridSchnorrCtx.encFl x.param) x.val.2).tail)
        hybridSchnorrCtx.encPhase2In encBits :=
      (ListEncoding.tail (enc₁ := encBool) (enc := encBits)).computableInPolyTime.comp hopt
    have hNone := (hdef.prod
      (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))).encoding_comp.isPPTOn
    have hSome := (hTail.prod
      (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))).encoding_comp.isPPTOn
    exact (IsPPTOn.cond hEmpty hNone hSome).congr fun ⟨p, ⟨_, o⟩⟩ => by
      cases o with
      | none =>
        simp only [Function.comp_apply, Turing.MultiTapeTM.encOption_none, List.isEmpty_nil,
          ↓reduceIte, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_map, hybridSchnorrAdv,
          Option.getD_none]
        rfl
      | some fl =>
        simp only [Function.comp_apply, Turing.MultiTapeTM.encOption_some, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, ProbComp.eval_pure, ProbComp.eval_map,
          PMF.pure_map, hybridSchnorrAdv, Option.getD_some]
        rfl
  refine ⟨((of_schnorrParamInput fun _ hv =>
      encProd_mk (encProd_snd hv) (.const (encUnit ()))).isPPTOn).congr
      fun ⟨_, _, _⟩ => by simp only [hybridSchnorrAdv, map_pure]; rfl,
    hP2,
    isPPTOn_schnorrTLSPhase3.congr fun ⟨_, _, _, o⟩ => by
      dsimp only [hybridSchnorrAdv]; cases o <;> simp only⟩

/-- Growing-parameter `TLS13HybridEncCtx` witness over `schnorrGroups` (zero `of_finite`):
instantiates all 11 non-oracle hybrid PPT certificates including `isPPT_hybridToDDH` (discharging
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`) and `schnorrGroups.DDH → Negligible`. -/
theorem schnorrGroups_hybrid_ppt_nonvacuity :
    IsPPTOn hybridSchnorrCtx.encMatchedIn encBool
      (fun x => (hybridSchnorrScheme x.param).hybridFSCont (hybridSchnorrAdv x.param) x.val) ∧
    IsPPTOn hybridSchnorrCtx.encMatchedIn encBool
      (fun x => (hybridSchnorrScheme x.param).hybridFSIdealCont (hybridSchnorrAdv x.param) x.val) ∧
    IsPPTOn hybridSchnorrCtx.encMatchedIn encBool
      (fun x => (hybridSchnorrScheme x.param).hybridBindCont x.val) ∧
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := schnorrGroups)
      (fun n d X Y Z => (hybridSchnorrScheme ⟨n, d⟩).hybridToDDH
        (hybridSchnorrAdv ⟨n, d⟩).toHybridMitm
        ((hybridSchnorrScheme ⟨n, d⟩).hybridFSCont (hybridSchnorrAdv ⟨n, d⟩)) X Y Z) ∧
    (∀ (setup : ℕ → PMF schnorrGroups.Desc), schnorrGroups.DDH setup →
      Negligible (fun n => Game.advantage
        (schnorrGroups.ddhRealGame setup (fun n d X Y Z =>
          (hybridSchnorrScheme ⟨n, d⟩).hybridToDDH (hybridSchnorrAdv ⟨n, d⟩).toHybridMitm
            ((hybridSchnorrScheme ⟨n, d⟩).hybridFSCont (hybridSchnorrAdv ⟨n, d⟩)) X Y Z) n)
        (schnorrGroups.ddhRandomGame setup (fun n d X Y Z =>
          (hybridSchnorrScheme ⟨n, d⟩).hybridToDDH (hybridSchnorrAdv ⟨n, d⟩).toHybridMitm
            ((hybridSchnorrScheme ⟨n, d⟩).hybridFSCont (hybridSchnorrAdv ⟨n, d⟩)) X Y Z) n))) ∧
    IsPPTOn hybridSchnorrCtx.encPQChalIn encBool
      (fun x => (hybridSchnorrScheme x.param).hybridToPQKEM
        (schnorrGroups.familySampleNonzeroExp x.param.secParam x.param.groupParameters)
        (hybridSchnorrAdv x.param).toHybridMitm
        ((hybridSchnorrScheme x.param).hybridFSIdealCont (hybridSchnorrAdv x.param)) x.val) ∧
    IsPPTOn hybridSchnorrCtx.encKeyIn encBool
      (fun x => (hybridSchnorrScheme x.param).hybridFSToMsExtractKDF
        (schnorrGroups.familySampleNonzeroExp x.param.secParam x.param.groupParameters)
        (hybridSchnorrAdv x.param) x.val) ∧
    IsPPTOn (encHandshakeParam schnorrGroups) (encProd encByteList encByteList)
      (fun q => (hybridSchnorrScheme q).hybridToCVCRHF
        (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
        (hybridSchnorrAdv q).toHybridMitm) ∧
    IsPPTOn (encHandshakeParam schnorrGroups) (encProd encByteList encByteList)
      (fun q => (hybridSchnorrScheme q).hybridToBindCRHF
        (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
        (hybridSchnorrAdv q).toHybridMitm) ∧
    IsPPTOn hybridSchnorrCtx.encKeyIn encBool
      (fun x => (hybridSchnorrScheme x.param).hybridBindToFkKDF
        (schnorrGroups.familySampleNonzeroExp x.param.secParam x.param.groupParameters)
        (hybridSchnorrAdv x.param).toHybridMitm x.val) ∧
    IsPPTOn (encHandshakeParam schnorrGroups) encBits
      (fun q => encProd (hybridSchnorrCtx.encD q) (hybridSchnorrCtx.encMS q) <$>
        (hybridSchnorrScheme q).hybridBindToMACChoose
          (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
          (hybridSchnorrAdv q).toHybridMitm) ∧
    IsPPTOn hybridSchnorrCtx.encMACGuessIn encBits
      (fun x => encProd (hybridSchnorrCtx.encD x.param) (hybridSchnorrCtx.encK x.param) <$>
        (hybridSchnorrScheme x.param).hybridBindToMACGuess
          (hybridSchnorrAdv x.param).toHybridMitm x.val.1 x.val.2) := by
  obtain ⟨hP1, hP2, hP3⟩ := hybridSchnorrAdv_isPPT
  have hFS := isPPTOn_hybridFSCont hybridSchnorrCtx hybridSchnorrAdv hP3
  have hIdeal := isPPTOn_hybridFSIdealCont hybridSchnorrCtx hybridSchnorrAdv hP3
  have hDDH := isPPT_hybridToDDH hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm)
    hP1 hP2 (fun q => (hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)) hFS
  exact ⟨hFS, hIdeal, isPPTOn_hybridBindCont hybridSchnorrCtx, hDDH, fun _ hddh => hddh _ hDDH,
    isPPTOn_hybridToPQKEM hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2
      (fun q => (hybridSchnorrScheme q).hybridFSIdealCont (hybridSchnorrAdv q)) hIdeal,
    isPPTOn_hybridFSToMsExtractKDF hybridSchnorrCtx hybridSchnorrAdv hP1 hP2 hP3,
    isPPTOn_hybridToCVCRHF hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2,
    isPPTOn_hybridToBindCRHF hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2,
    isPPTOn_hybridBindToFkKDF hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2,
    isPPTOn_hybridBindToMACChoose hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1,
    isPPTOn_hybridBindToMACGuess hybridSchnorrCtx (fun q => (hybridSchnorrAdv q).toHybridMitm) hP2⟩

/-- Growing-parameter witness exercising all 5 uniform hybrid oracle-PPT reductions in
`Efficiency.lean` (`hybridToDualPRFLeft`, `hybridToDualPRFRight`, `hybridToHsExpandPRF`,
`hybridFSToApExpandPRF`, and `hybridToSigForger`) with unary-polynomial reply caps and exact
`OracleCodec.run_functionOracle_toWord` round-trip. -/
theorem schnorrGroups_hybrid_oracle_nonvacuity (p : SchnorrParam) :
    let cG (q : SchnorrParam) := embeddingWordCodec
      (schnorrGroups.encodeEmbedding q.groupParameters) (encBitString q.secParam)
    let cK (q : SchnorrParam) := embeddingWordCodec (encBitString q.secParam)
      (encBitString q.secParam)
    let cE (q : SchnorrParam) := embeddingWordCodec
      (encProd encTLS13Label (encBitString q.secParam)) (encBitString q.secParam)
    let cS (_ : SchnorrParam) := embeddingWordCodec encByteList encBool
    let decK (q : SchnorrParam) (w : List Bool) := BitString.ofList q.secParam w
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (cG q).toWord (fun _ => q.secParam) (fun _ => decK q)
        ((hybridSchnorrScheme q).hybridToDualPRFLeft
          (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
          (hybridSchnorrAdv q).toHybridMitm
          ((hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (cK q).toWord (fun _ => q.secParam) (fun _ => decK q)
        ((hybridSchnorrScheme q).hybridToDualPRFRight
          (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
          (hybridSchnorrAdv q).toHybridMitm
          ((hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (cE q).toWord (fun _ => q.secParam) (fun _ => decK q)
        ((hybridSchnorrScheme q).hybridToHsExpandPRF
          (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
          (hybridSchnorrAdv q).toHybridMitm
          ((hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (cE q).toWord (fun _ => q.secParam) (fun _ => decK q)
        ((hybridSchnorrScheme q).hybridFSToApExpandPRF
          (schnorrGroups.familySampleNonzeroExp q.secParam q.groupParameters)
          (hybridSchnorrAdv q))) ∧
    IsOraclePPTOn hybridSchnorrCtx.encPKIn encBits (fun x =>
      encProd encByteList (hybridSchnorrCtx.encSig x.param) <$>
        (cS x.param).toWord (fun _ => 1) (fun _ w => w.headD false)
          ((hybridSchnorrScheme x.param).hybridToSigForger
            (schnorrGroups.familySampleNonzeroExp x.param.secParam x.param.groupParameters)
            (hybridSchnorrAdv x.param).toHybridMitm x.val)) ∧
    (∀ oracle : schnorrGroups.Carrier p.groupParameters → ProbComp (BitString p.secParam),
      ProbComp.eval (((cG p).toWord (fun _ => p.secParam) (fun _ => decK p)
        ((hybridSchnorrScheme p).hybridToDualPRFLeft
          (schnorrGroups.familySampleNonzeroExp p.secParam p.groupParameters)
          (hybridSchnorrAdv p).toHybridMitm
          ((hybridSchnorrScheme p).hybridFSCont (hybridSchnorrAdv p)))).run
        ((cG p).functionOracle oracle)) =
      ProbComp.eval (((hybridSchnorrScheme p).hybridToDualPRFLeft
        (schnorrGroups.familySampleNonzeroExp p.secParam p.groupParameters)
        (hybridSchnorrAdv p).toHybridMitm
        ((hybridSchnorrScheme p).hybridFSCont (hybridSchnorrAdv p))).run oracle)) := by
  intro cG cK cE cS decK
  obtain ⟨hP1, hP2, hP3⟩ := hybridSchnorrAdv_isPPT
  have hFS := isPPTOn_hybridFSCont hybridSchnorrCtx hybridSchnorrAdv hP3
  have hDecK : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => hybridSchnorrCtx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    encBitString_ofList
      (computable_schnorrParam_sec.comp
        (ComputableInPolyTime.fst (encHandshakeParam schnorrGroups) encBits))
      (ComputableInPolyTime.snd (encHandshakeParam schnorrGroups) encBits)
  have hDecSig : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => hybridSchnorrCtx.encSig x.1 (x.2.headD false))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    ((ComputableInDegree.computableInPolyTime
      (ListEncoding.headD (enc₁ := encBool) (enc := encBits) false)).comp
      (ComputableInPolyTime.snd (encHandshakeParam schnorrGroups) encBits)).encoding_comp
  exact ⟨isOraclePPTOn_hybridToDualPRFLeft hybridSchnorrCtx
      (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2
      (fun q => (hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)) hFS
      encUnit cG (of_schnorrParamInput fun _ hv => (ComputableInPolyTime.const ()).prod hv)
      decK hDecK (fun q => q.secParam) computable_schnorrParam_sec,
    isOraclePPTOn_hybridToDualPRFRight hybridSchnorrCtx
      (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2
      (fun q => (hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)) hFS
      encUnit cK (of_schnorrParamInput fun _ hv => (ComputableInPolyTime.const ()).prod hv)
      decK hDecK (fun q => q.secParam) computable_schnorrParam_sec,
    isOraclePPTOn_hybridToHsExpandPRF hybridSchnorrCtx
      (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2
      (fun q => (hybridSchnorrScheme q).hybridFSCont (hybridSchnorrAdv q)) hFS
      encUnit cE (of_schnorrParamInput fun _ hv => (ComputableInPolyTime.const ()).prod hv)
      decK hDecK (fun q => q.secParam) computable_schnorrParam_sec,
    isOraclePPTOn_hybridFSToApExpandPRF hybridSchnorrCtx hybridSchnorrAdv hP1 hP2 hP3
      encUnit cE (of_schnorrParamInput fun _ hv => (ComputableInPolyTime.const ()).prod hv)
      decK hDecK (fun q => q.secParam) computable_schnorrParam_sec,
    isOraclePPTOn_hybridToSigForger hybridSchnorrCtx
      (fun q => (hybridSchnorrAdv q).toHybridMitm) hP1 hP2
      encUnit cS (of_schnorrParamInput fun _ hv => (ComputableInPolyTime.const ()).prod hv)
      (fun _ w => w.headD false) hDecSig (fun _ => 1) (.const 1),
    fun oracle => (cG p).run_functionOracle_toWord oracle
      (fun _ k _ => by
        simp only [cG, embeddingWordCodec, encBitString_apply, List.length_ofFn, le_refl])
      (fun _ k => by
        simp only [cG, decK, embeddingWordCodec, encBitString_apply, BitString.ofList_ofFn]) _⟩

/-- Negative uniform strict-PPT boundary witness: emitting `2 ^ n` bits on unary input `1^n` is
refuted by `IsPPTOn.length_le`, confirming `IsPPTOn` enforces a genuine polynomial runtime/output
bound on growing security parameters. -/
theorem not_isPPTOn_expLength :
    ¬ IsPPTOn encUnary encBits (fun n => pure (List.replicate (2 ^ n) false)) := by
  intro h
  obtain ⟨c, d, hle⟩ := h.length_le
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n ≤ (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := fun n => by
    have hnat : 2 ^ n ≤ c * (n + 1) ^ d := by
      simpa only [encBits_apply, encUnary_apply, List.length_replicate] using
        hle n (List.replicate (2 ^ n) false) (by simp [ProbComp.eval_pure])
    exact_mod_cast hnat
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have htend' : Filter.Tendsto (fun n : ℕ => (2 * (c : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ d /
      (2 : ℝ) ^ (n + 1))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((htend.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 * (c : ℝ)))
  obtain ⟨n, hn⟩ := (htend'.eventually (gt_mem_nhds zero_lt_one)).exists
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (1 : ℝ) ≤ (2 * (c : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (n + 1)) := by
    rw [pow_succ', show (2 * (c : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ d / (2 * (2 : ℝ) ^ n)) =
      (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ n by ring, one_le_div hpos]
    exact hbound n
  linarith

end SchnorrHandshakeWitness

end CslibFrontierTests.Crypto.TLS13PQHybrid
