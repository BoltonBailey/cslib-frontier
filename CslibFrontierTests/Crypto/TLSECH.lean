/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.Handshake.ECH.Downgrade
import CslibFrontier.Crypto.Protocols.Handshake.ECH.SNIPrivacy
import CslibFrontier.Crypto.Protocols.Handshake.ECH.Spec
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# TLS 1.3 ECH (RFC 9849) Kernel-Checked Vectors and Security Non-Vacuity Witnesses

This test module verifies the RFC 9849 Encrypted Client Hello formalization across its
specification and reduction layers:

1. **L1 Kernel-checked RFC 9849 wire & cryptographic vectors (`decide +kernel`):**
   * `ECHConfig` / `ECHConfigContents` exact wire encoding, parsing round trip, trailing-bytes
     rejection inside `ECHConfigContents` and enclosing `ECHConfig` envelopes, mandatory extension
     bit (`0x8000`) detection, and `"tls ech\0" || ECHConfig` HPKE `info` binding (plus the
     `bitsToBytesISO` `0x80` sentinel boundary for `HPKESuiteParams.toWordKeySchedule`, `#18314`).
   * RFC 9849 §6.1.3 recommended padding vectors showing distinct SNI lengths (`"a.example"` vs
     `"long-backend.example"`) pad to the identical 32-byte-aligned length, and absent SNI adds
     `M + 9` before rounding.
   * RFC 9849 §5.1 and Appendix A `ech_outer_extensions` (`0xfd00`) compression and reconstruction
     plus negative rejection vectors (missing extension, duplicate references including on duplicate
     outer types, out-of-order, forbidden `0xfe0d` self-reference, duplicate expanded inner
     extensions, missing/malformed/nested-outer `0xfe0d` marker, `0xfd00` or duplicate extensions in
     outer, and non-zero trailing padding byte), plus RFC 9849 §4 / RFC 8446 §§4.1.2, 4.2, 7.1
     wire-boundary rejections (unknown `ECHConfig` version, odd-length `cipher_suites`, `< 8`-byte
     `extensions`, duplicate extension types, and empty `hkdfLabel` label).
   * End-to-end byte-level `echSealClientHello` / `echOpenClientHello` round trip over a concrete
     `ZMod 7` `DHKEMParams` / `HPKESuiteParams` instantiation, negative rejection vectors (wrong
     version, wrong `kem_id`, unadvertised or export-only `0xffff` cipher suite, mismatched
     `config_id` or outer cipher suite, mandatory extension `0x8001`, missing inner `0xfe0d` marker,
     duplicate expanded inner SNI, and `0xfd00` in outer), and wire-length parity between an actual
     `echSealClientHello` outer extension and `greaseECHExtension`.
   * Real SHA-256 / HKDF-SHA-256 `accept_confirmation` and `hrr_accept_confirmation` vectors
     (`computeAcceptConfirmationSHA256`, `computeHrrAcceptConfirmationSHA256`,
     `overwriteServerRandomTail`, `verifyAcceptConfirmation`) cross-checked in the Lean kernel, plus
     1-bit tamper rejection on `ClientHelloInner`, `ServerHello`, and `accept_confirmation`.
2. **L3 Concrete non-vacuity and negative/boundary witnesses:**
   * `ech_sniPrivacy_adv_le` in the non-trivial regime `2 * q₁ * γ = 1/3 < 1` with `pk`-dependent
     `testEchInfoOf` matching `echHpkeInfo` on every `ZMod 7` key, plus a negative separation
     witness (`witness_echInfoOf_pkBound_separation`) separating `pk`-bound `echInfoOf := id`
     (advantage `1`) from every constant `echInfo` (advantage `≤ 1/2`, and `0` at `[]`).
   * `ech_grease_dhkem_adv_le` with `pk`-dependent `testEchInfoOf`, `echByteAlignedValid`, and the
     fair-coin approximate scalar sampler `sampleUnitZMod 7 6` (`4 * δ = 3/8 < 1`), discharging
     `isPPTOn_echGreaseEncRed`, `isOraclePPTOn_echGreaseKdfRed_fixedInstance`, and
     `isPPTOn_echGreaseAeadRed_choose_fixedInstance`, alongside `witness_dhkem_zmod7_nonDyadic`
     (proving exact uniform `(ZMod 7)ˣ` has non-dyadic mass `1/6`) and the negative/boundary
     witness separating unguarded `valid := fun _ _ => true` (exact advantage `1` on
     `outerAAD = [true]`) from `echByteAlignedValid` (exact advantage `0`) in both
     `echGreaseExperiment` and `aeadIndDollarExperiment`.
   * `ech_downgrade_confirmPRF_adv_le_fixedBytes8` (`2⁻⁶⁴ < 1`),
     `ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled` alongside the negative witness proving
     `toyAcceptConfScheme` violates `hDecoupled`, `ech_fullDowngrade_hpke_adv_le`, and uniform
     growing-parameter positive/negative witnesses for `echWordConfirmDowngradeGame` and
     `echWordKeyedDowngradeGame` (in the non-degenerate growing-tag regime).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.TLSECH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.HPKE Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.Handshake.ECH Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ## 1. L1 Kernel-Checked RFC 9849 Wire, Padding, Compression, and Confirmation Vectors -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

private def sampleCipherSuite : HpkeSymmetricCipherSuite :=
  ⟨0x0001, 0x0001⟩

private def sampleKeyConfig : HpkeKeyConfig :=
  { configId := 0x42
    kemId := 0x0020
    publicKey := [0xaa, 0xbb, 0xcc, 0xdd]
    cipherSuites := [sampleCipherSuite] }

private def sampleECHConfig : ECHConfig :=
  { version := echVersion
    contents :=
      { keyConfig := sampleKeyConfig
        maximumNameLength := 32
        publicName := asciiBytes "public.example"
        extensions := [⟨0x0001, [0x09]⟩] } }

private def expectedECHConfigBytes : List Byte :=
  [0xfe, 0x0d, 0x00, 0x26,
    0x42, 0x00, 0x20, 0x00, 0x04, 0xaa, 0xbb, 0xcc, 0xdd,
    0x00, 0x04, 0x00, 0x01, 0x00, 0x01,
    0x20,
    0x0e, 0x70, 0x75, 0x62, 0x6c, 0x69, 0x63, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65,
    0x00, 0x05, 0x00, 0x01, 0x00, 0x01, 0x09]

/-- Exact RFC 9849 §4 `ECHConfig` wire encoding verified in the Lean kernel. -/
theorem echConfig_encode_vector :
    encodeECHConfig sampleECHConfig = some expectedECHConfigBytes := by
  decide +kernel

/-- Exact RFC 9849 §4 `ECHConfig` parse round trip verified from the kernel encoding vector. -/
theorem echConfig_parse_vector :
    parseECHConfig expectedECHConfigBytes = some (sampleECHConfig, []) := by
  simpa only [List.append_nil] using parseECHConfig_encodeECHConfig echConfig_encode_vector []

/-- RFC 9849 §4 negative trailing-bytes vectors verified in the Lean kernel:
`parseECHConfigContents` and `parseECHConfig` accept canonical `ECHConfigContents` bytes and
reject payloads carrying trailing garbage bytes after `extensions` (including inside a
length-adjusted `ECHConfig` envelope). -/
theorem echConfig_trailing_bytes_reject_vectors :
    let contentsBytes := expectedECHConfigBytes.drop 4
    (parseECHConfigContents contentsBytes = some sampleECHConfig.contents) ∧
      (parseECHConfigContents (contentsBytes ++ [0x00]) = none) ∧
      (parseECHConfigContents (contentsBytes ++ [0xde, 0xad]) = none) ∧
      (parseECHConfig ([0xfe, 0x0d, 0x00, 0x27] ++ contentsBytes ++ [0x00]) = none) ∧
      (parseECHConfig ([0xfe, 0x0d, 0x00, 0x28] ++ contentsBytes ++ [0xde, 0xad]) = none) :=
  ⟨parseECHConfigContents_encode (by decide +kernel), by decide +kernel⟩

/-- RFC 9849 §4.2 mandatory extension bit (`0x8000 ≤ extType < 0x10000`) classification verified in
the kernel. -/
theorem echConfig_mandatory_ext_vector :
    (⟨0x8001, []⟩ : ECHConfigExtension).isMandatory = true ∧
      (⟨0x0001, [0x09]⟩ : ECHConfigExtension).isMandatory = false ∧
      (⟨0x10000, []⟩ : ECHConfigExtension).isMandatory = false := by
  decide +kernel

/-- Exact RFC 9849 §§6.1, 7.1 HPKE `info = "tls ech\0" || ECHConfig` vector. -/
theorem echHpkeInfo_vector :
    echHpkeInfo sampleECHConfig =
      some ([0x74, 0x6c, 0x73, 0x20, 0x65, 0x63, 0x68, 0x00] ++ expectedECHConfigBytes) := by
  decide +kernel

/-- Boundary witness (`#18314`): `bitsToBytesISO` (applied to `infoBits` by
`HPKESuiteParams.toWordKeySchedule`) appends a `0x80` sentinel byte to byte-aligned `echHpkeInfo`.
-/
theorem ech_toWordKeySchedule_iso_sentinel_boundary :
    ∃ info : List Byte,
      echHpkeInfo sampleECHConfig = some info ∧
        bitsToBytesISO (bytesToBitsBE info) = info ++ [0x80] ∧
        bitsToBytesISO (bytesToBitsBE info) ≠ info := by
  let info := [0x74, 0x6c, 0x73, 0x20, 0x65, 0x63, 0x68, 0x00] ++ expectedECHConfigBytes
  have hEq : bitsToBytesISO (bytesToBitsBE info) = info ++ [0x80] := by
    apply bytesToBitsBE_injective
    unfold bitsToBytesISO
    have hlen : (bytesToBitsBE info).length % 8 = 0 := by simp [length_bytesToBitsBE]
    have hpad : (bytesToBitsBE info ++ [true] ++
          List.replicate (7 - (bytesToBitsBE info).length % 8) false).length =
        8 * ((bytesToBitsBE info ++ [true] ++
          List.replicate (7 - (bytesToBitsBE info).length % 8) false).length / 8) := by
      simp only [List.length_append, List.length_singleton, List.length_replicate, hlen]
      omega
    rw [bytesToBitsBE_bitsToFixedBytesBE _ _ hpad, hlen]
    simp only [Nat.sub_zero, bytesToBitsBE_append, List.append_assoc]
    rfl
  refine ⟨info, echHpkeInfo_vector, hEq, fun h => ?_⟩
  have hlen := congrArg List.length (hEq.symm.trans h)
  simp only [List.length_append, List.length_singleton] at hlen
  omega

/-- RFC 9849 §6.1.3 padding hides SNI length: `"a.example"` (9 bytes) and `"long-backend.example"`
(20 bytes) under `maximum_name_length = 32` pad to the exact same 32-byte-aligned total length, and
absent SNI adds `M + 9` before 32-byte rounding. -/
theorem echPadding_vectors :
    let base := 60
    let shortLen := base + (asciiBytes "a.example").length
    let longLen := base + (asciiBytes "long-backend.example").length
    (shortLen + echTotalPaddingLen 32 (some (asciiBytes "a.example").length) shortLen = 96) ∧
      (longLen + echTotalPaddingLen 32 (some (asciiBytes "long-backend.example").length) longLen =
        96) ∧
      (echNamePaddingLen 32 none = 41) ∧
      ((base + echTotalPaddingLen 32 none base) % 32 = 0) := by
  decide +kernel

private def extSupportedVersions : TLSExtension := ⟨0x002b, [0x02, 0x03, 0x04]⟩
private def extKeyShare : TLSExtension := ⟨0x0033, [0x00, 0x02, 0xde, 0xad]⟩
private def extOuterSNI : TLSExtension := ⟨0x0000, asciiBytes "public.example"⟩
private def extInnerSNI : TLSExtension := ⟨0x0000, asciiBytes "secret.example"⟩

private def sampleOuterCH : TLSClientHelloBody :=
  { legacyVersion := [0x03, 0x03]
    random := byteRange 0x40 32
    legacySessionId := [0x11, 0x22, 0x33, 0x44]
    cipherSuites := [0x13, 0x01]
    legacyCompressionMethods := [0x00]
    extensions := [extOuterSNI, extSupportedVersions, extKeyShare] }

private def sampleInnerCompressed : TLSClientHelloBody :=
  { legacyVersion := [0x03, 0x03]
    random := byteRange 0x10 32
    legacySessionId := [0x11, 0x22, 0x33, 0x44]
    cipherSuites := [0x13, 0x01]
    legacyCompressionMethods := [0x00]
    extensions :=
      [extInnerSNI, ⟨echOuterExtensionsType, [0x04, 0x00, 0x2b, 0x00, 0x33]⟩,
        ⟨echVersion, [0x01]⟩] }

private def sampleInnerExpected : TLSClientHelloBody :=
  { legacyVersion := [0x03, 0x03]
    random := byteRange 0x10 32
    legacySessionId := [0x11, 0x22, 0x33, 0x44]
    cipherSuites := [0x13, 0x01]
    legacyCompressionMethods := [0x00]
    extensions := [extInnerSNI, extSupportedVersions, extKeyShare, ⟨echVersion, [0x01]⟩] }

/-- RFC 9849 §5.1 & Appendix A positive vector: encoding a padded compressed
`EncodedClientHelloInner` and reconstructing against `ClientHelloOuter` restores
`legacy_session_id` and expands `ech_outer_extensions` (`0xfd00`) cleanly. -/
theorem echOuterExtensions_reconstruct_vector :
    (do
      let encoded ← encodeEncodedClientHelloInner sampleInnerCompressed 12
      reconstructClientHelloInner sampleOuterCH encoded) = some sampleInnerExpected := by
  have hsome :
      (encodeClientHelloBody { sampleInnerCompressed with legacySessionId := [] }).isSome =
        true := by
    decide +kernel
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsome
  have hOuterNodup :
      decide (sampleOuterCH.extensions.map TLSExtension.extType).Nodup = true := by
    decide
  have hOuterNoFd00 :
      sampleOuterCH.extensions.any (fun e => decide (e.extType = echOuterExtensionsType)) =
        false := by
    decide
  have hexp :
      expandInnerExtensions sampleOuterCH.extensions sampleInnerCompressed.extensions =
        some sampleInnerExpected.extensions := by
    rfl
  have hpad : (List.replicate 12 (0x00 : Byte)).all (· == 0x00) = true := rfl
  simp only [encodeEncodedClientHelloInner, hbs, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, reconstructClientHelloInner, hOuterNodup, hOuterNoFd00, hpad, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, parseClientHelloBodyPrefix_append hbs,
    List.isEmpty_nil, hexp, Option.pure_def]
  rfl

/-- RFC 9849 §4 / RFC 8446 §§4.1.2, 4.2, 7.1 wire-format boundary vectors verified in the Lean
kernel: unknown `ECHConfig` version (`0x0000`), odd-length `cipher_suites` (with a valid 8-byte
duplicate-free extensions tail and its even-length positive companion), empty and non-empty 7-byte
`< 8`-byte `extensions`, duplicate `ClientHello` extension types, and empty `hkdfLabel` label are
rejected (`none`), while the even-length `cipher_suites` companion parses (`isSome = true`). -/
theorem ech_wire_boundary_reject_vectors :
    let validExts : List Byte :=
      [0x00, 0x08, 0x00, 0x2b, 0x00, 0x00, 0x00, 0x33, 0x00, 0x00]
    let short7Exts : List Byte :=
      [0x00, 0x07, 0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]
    (encodeECHConfig { sampleECHConfig with version := 0x0000 } = none) ∧
      (parseECHConfig ([0x00, 0x00] ++ expectedECHConfigBytes.drop 2) = none) ∧
      (encodeClientHelloBody { sampleOuterCH with cipherSuites := [0x13] } = none) ∧
      (encodeClientHelloBody { sampleOuterCH with extensions := [] } = none) ∧
      (encodeClientHelloBody { sampleOuterCH with extensions := [extSupportedVersions] } =
        none) ∧
      (encodeClientHelloBody
        { sampleOuterCH with extensions := [extSupportedVersions, extSupportedVersions] } =
          none) ∧
      (parseClientHelloBodyPrefix
        ([0x03, 0x03] ++ List.replicate 32 0x00 ++
          [0x00, 0x00, 0x01, 0x13, 0x01, 0x00] ++ validExts) = none) ∧
      ((parseClientHelloBodyPrefix
        ([0x03, 0x03] ++ List.replicate 32 0x00 ++
          [0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00] ++ validExts)).isSome = true) ∧
      (parseClientHelloBodyPrefix
        ([0x03, 0x03] ++ List.replicate 32 0x00 ++
          [0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00, 0x00, 0x00]) = none) ∧
      (parseClientHelloBodyPrefix
        ([0x03, 0x03] ++ List.replicate 32 0x00 ++
          [0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00] ++ short7Exts) = none) ∧
      (hkdfLabel [] [] 8 = none) := by
  decide +kernel

private def dupSNIInnerCompressed : TLSClientHelloBody :=
  { sampleInnerCompressed with
    extensions :=
      [extInnerSNI, ⟨echOuterExtensionsType, [0x02, 0x00, 0x00]⟩, ⟨echVersion, [0x01]⟩] }

/-- RFC 9849 §§5.1, 7.1 & Appendix A negative rejection vectors: missing outer extension, duplicate
reference (including on duplicate outer types), out-of-order reference, forbidden `0xfe0d`
reference, duplicate expanded inner extensions (`expandInnerExtensions` and
`reconstructClientHelloInner`), missing/malformed/nested-outer `0xfe0d` in `ClientHelloInner`,
`0xfd00` or duplicate extensions in `ClientHelloOuter`, and non-zero trailing padding byte are all
rejected (`none`). -/
theorem echOuterExtensions_reject_vectors :
    let exts := [extOuterSNI, extSupportedVersions, extKeyShare, ⟨echVersion, [0x00]⟩]
    let dupOuter := [⟨0x002b, [0x01]⟩, ⟨0x002b, [0x02]⟩]
    let nestedOuterEch :=
      [0x00, 0x00, 0x01, 0x00, 0x01, 0x42, 0x00, 0x00, 0x00, 0x01, 0xaa]
    let noEchInner := { sampleInnerExpected with extensions := [extInnerSNI, extSupportedVersions] }
    let badEchInner :=
      { sampleInnerExpected with extensions := [extInnerSNI, ⟨echVersion, [0xff]⟩] }
    let outerEchInner :=
      { sampleInnerExpected with extensions := [extInnerSNI, ⟨echVersion, nestedOuterEch⟩] }
    let outerWithFd00 :=
      { sampleOuterCH with
        extensions := sampleOuterCH.extensions ++ [⟨echOuterExtensionsType, []⟩] }
    let outerWithDup :=
      { sampleOuterCH with
        extensions := sampleOuterCH.extensions ++ [⟨0x0099, [0x01]⟩, ⟨0x0099, [0x02]⟩] }
    (decompressOuterExtensions exts [0x0099] = none) ∧
      (decompressOuterExtensions exts [0x002b, 0x002b] = none) ∧
      (decompressOuterExtensions dupOuter [0x002b, 0x002b] = none) ∧
      (decompressOuterExtensions exts [0x0033, 0x002b] = none) ∧
      (decompressOuterExtensions exts [echVersion] = none) ∧
      (expandInnerExtensions [⟨0x002b, [0x02]⟩]
        [⟨0x002b, [0x01]⟩, ⟨echOuterExtensionsType, [0x02, 0x00, 0x2b]⟩] = none) ∧
      ((encodeEncodedClientHelloInner dupSNIInnerCompressed 8).isSome = true) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner dupSNIInnerCompressed 8
        reconstructClientHelloInner sampleOuterCH encoded) = none) ∧
      ((encodeEncodedClientHelloInner noEchInner 4).isSome = true) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner noEchInner 4
        reconstructClientHelloInner sampleOuterCH encoded) = none) ∧
      ((encodeEncodedClientHelloInner badEchInner 4).isSome = true) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner badEchInner 4
        reconstructClientHelloInner sampleOuterCH encoded) = none) ∧
      ((encodeEncodedClientHelloInner outerEchInner 4).isSome = true) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner outerEchInner 4
        reconstructClientHelloInner sampleOuterCH encoded) = none) ∧
      ((expandInnerExtensions outerWithFd00.extensions sampleInnerCompressed.extensions).isSome =
        true) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner sampleInnerCompressed 4
        reconstructClientHelloInner outerWithFd00 encoded) = none) ∧
      ((expandInnerExtensions outerWithDup.extensions sampleInnerCompressed.extensions).isSome =
        true) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner sampleInnerCompressed 4
        reconstructClientHelloInner outerWithDup encoded) = none) ∧
      ((do
        let encoded ← encodeEncodedClientHelloInner sampleInnerCompressed 4
        reconstructClientHelloInner sampleOuterCH (encoded ++ [0x01])) = none) := by
  decide +kernel

/-! ### Real SHA-256 / HKDF-SHA-256 `accept_confirmation` & `hrr_accept_confirmation` vectors -/

private def vecInnerRandom : List Byte := byteRange 0x10 32

private def vecInnerBody : List Byte :=
  [0x03, 0x03] ++ vecInnerRandom ++ [0x00, 0x00, 0x02, 0x13, 0x01, 0x01, 0x00, 0x00, 0x00]

private def vecServerRandomPrefix : List Byte := byteRange 0xa0 24

private def vecServerRandomZero : List Byte := vecServerRandomPrefix ++ List.replicate 8 0x00

private def vecWithServerRandom (rnd : List Byte) : List Byte :=
  [0x03, 0x03] ++ rnd ++ [0x00, 0x13, 0x01, 0x00, 0x00, 0x00]

private def vecTranscript : List Byte :=
  [0x7d, 0xb7, 0x11, 0x4a, 0xc1, 0xde, 0x86, 0x6c,
    0x92, 0x33, 0x81, 0xd9, 0x21, 0xeb, 0xd1, 0x66,
    0xbd, 0x0f, 0x7a, 0xaf, 0x75, 0x33, 0x55, 0x2d,
    0x79, 0x5e, 0x81, 0x5b, 0xbf, 0xfe, 0xeb, 0x18]

private def expectedAcceptConf : List Byte :=
  [0x58, 0x8d, 0xf7, 0x10, 0x66, 0xaa, 0xfd, 0x79]

private def expectedHrrAcceptConf : List Byte :=
  [0x79, 0x54, 0x52, 0x17, 0xba, 0x00, 0x6f, 0xa6]

/-- Exact RFC 9849 §7.2 `accept_confirmation` SHA-256 / HKDF-SHA-256 vector verified in the Lean
kernel against an independent reference computation. -/
theorem ech_acceptConfirmation_sha256_vector :
    computeAcceptConfirmationSHA256 vecInnerRandom vecInnerBody
        (vecWithServerRandom vecServerRandomZero) =
      some expectedAcceptConf := by
  decide +kernel

/-- Exact RFC 9849 §7.2.1 `hrr_accept_confirmation` SHA-256 / HKDF-SHA-256 vector verified in the
Lean kernel. -/
theorem ech_hrrAcceptConfirmation_sha256_vector :
    computeHrrAcceptConfirmationSHA256 vecInnerRandom vecTranscript =
      some expectedHrrAcceptConf := by
  decide +kernel

/-- Honest `accept_confirmation` verification succeeds and 1-bit tampering of `ClientHelloInner`,
`ServerHello` cipher suite, or the confirmation tail all fail verification in the Lean kernel. -/
theorem ech_acceptConfirmation_verify_and_tamper_vectors :
    let finalRand := vecServerRandomPrefix ++ expectedAcceptConf
    let tamperedRand := vecServerRandomPrefix ++ [0x59, 0x8d, 0xf7, 0x10, 0x66, 0xaa, 0xfd, 0x79]
    let tamperedInner :=
      [0x03, 0x03] ++ vecInnerRandom ++ [0x00, 0x00, 0x02, 0x13, 0x02, 0x01, 0x00, 0x00, 0x00]
    let tamperedWithSH (rnd : List Byte) : List Byte :=
      [0x03, 0x03] ++ rnd ++ [0x00, 0x13, 0x02, 0x00, 0x00, 0x00]
    (verifyAcceptConfirmation SHA2.sha256Bytes HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
        vecInnerRandom vecInnerBody vecWithServerRandom finalRand = true) ∧
      (verifyAcceptConfirmation SHA2.sha256Bytes HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
        vecInnerRandom vecInnerBody vecWithServerRandom tamperedRand = false) ∧
      (verifyAcceptConfirmation SHA2.sha256Bytes HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
        vecInnerRandom tamperedInner vecWithServerRandom finalRand = false) ∧
      (verifyAcceptConfirmation SHA2.sha256Bytes HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
        vecInnerRandom vecInnerBody tamperedWithSH finalRand = false) := by
  decide +kernel

/-! ## 2. Concrete `ZMod 7` HPKE + Byte-Level `echSeal` / `echOpen` Round-Trip Vector -/

private def testKDF : KDF.ByteKDF where
  digestLen := 2
  extract salt ikm :=
    let s := salt.foldl (fun a b => (a + b.val) % 256) 0
    let k := ikm.foldl (fun a b => (a + 3 * b.val) % 256) 1
    [⟨s % 256, Nat.mod_lt _ (by decide)⟩, ⟨k % 256, Nat.mod_lt _ (by decide)⟩]
  extract_length _ _ := rfl
  expand prk info L :=
    if L ≤ 255 * 2 then
      some ((List.range L).map fun i =>
        ⟨(prk.length + info.length + i) % 256, Nat.mod_lt _ (by decide)⟩)
    else none
  expand_length _ _ L := by split_ifs <;> simp

private def testDHKEM : DHKEMParams 7 (ZMod 7) where
  kemId := 1
  kemId_lt := by decide
  kdf := testKDF
  nSecret := 2
  nSecret_lt := by decide
  nSecret_le := by decide
  g := 1
  encode x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    have hx : x.val < 7 := ZMod.val_lt x
    simp [hx]
  encodeShared x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]

private def testAEAD :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt k pt aad n :=
    let mask : Byte := ⟨((k.headD 0).val + (n.headD 0).val + aad.length) % 256,
      Nat.mod_lt _ (by decide)⟩
    pt.map fun b => ⟨b.val ^^^ mask.val, Nat.xor_lt_two_pow (n := 8) b.isLt mask.isLt⟩
  decrypt k ct aad n :=
    let mask : Byte := ⟨((k.headD 0).val + (n.headD 0).val + aad.length) % 256,
      Nat.mod_lt _ (by decide)⟩
    some (ct.map fun b => ⟨b.val ^^^ mask.val, Nat.xor_lt_two_pow (n := 8) b.isLt mask.isLt⟩)

private def testSuite : HPKESuiteParams where
  kemId := 1
  kemId_lt := by decide
  kdfId := 1
  kdfId_lt := by decide
  aeadId := 1
  aeadId_lt := by decide
  kdf := testKDF
  nH_lt := by decide
  nH_le := by decide
  nK := 2
  nK_lt := by decide
  nK_le := by decide
  nN := 2
  nN_lt := by decide
  nN_le := by decide
  aead := testAEAD

private def skRUnit : (ZMod 7)ˣ := Units.mkOfMulEqOne (3 : ZMod 7) (5 : ZMod 7) (by decide)
private def skEUnit : (ZMod 7)ˣ := Units.mkOfMulEqOne (2 : ZMod 7) (4 : ZMod 7) (by decide)

private def testSealConfig : ECHConfig :=
  { version := echVersion
    contents :=
      { keyConfig :=
          { configId := 0x07
            kemId := 1
            publicKey := testDHKEM.pkOfSk skRUnit
            cipherSuites := [⟨1, 1⟩] }
        maximumNameLength := 32
        publicName := asciiBytes "public.example"
        extensions := [] } }

private def testPlainInner : TLSClientHelloBody :=
  { legacyVersion := [0x03, 0x03]
    random := byteRange 0x10 32
    legacySessionId := [0x11, 0x22, 0x33, 0x44]
    cipherSuites := [0x13, 0x01]
    legacyCompressionMethods := [0x00]
    extensions := [extInnerSNI, ⟨echVersion, [0x01]⟩] }

private theorem testAEAD_correct : testAEAD.Correct := by
  intro k pt aad n
  simp only [testAEAD, List.map_map, Option.some.injEq]
  refine List.map_id'' (fun b => ?_) pt
  ext
  simp [Nat.xor_assoc]

/-- End-to-end byte-level `echSealClientHello` / `echOpenClientHello` round trip: the kernel
verifies that `echSealClientHello` succeeds on the concrete `ZMod 7` HPKE suite and
`echOpenClientHello` recovers the exact `ClientHelloInner`. -/
theorem ech_seal_open_roundtrip_vector :
    (do
      let outer ← echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit
      echOpenClientHello testDHKEM testSuite testSealConfig skRUnit outer) =
      some testPlainInner := by
  have hsome :
      (echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit).isSome = true := by
    decide +kernel
  obtain ⟨outer, houter⟩ := Option.isSome_iff_exists.mp hsome
  have hnoComp : ∀ e ∈ testPlainInner.extensions, e.extType ≠ echOuterExtensionsType := by
    intro e he
    simp only [testPlainInner, extInnerSNI, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  simp only [Option.bind_eq_bind, houter, Option.bind_some]
  exact echOpen_echSeal_correct testDHKEM testSuite (by decide) testAEAD_correct (by decide)
    skRUnit skEUnit testSealConfig ⟨1, 1⟩ sampleOuterCH testPlainInner 8 0 rfl rfl
    hnoComp houter

/-- RFC 9849 §6.2.1 GREASE ECH wire-length parity: compares an actual `echSealClientHello`-produced
outer `encrypted_client_hello` extension against a distinct `greaseECHExtension` of matching
`enc` and `payload` lengths. -/
theorem ech_grease_length_parity_vector :
    (do
      let outer ← echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit
      let realExt ← outer.extensions.find? (fun e => decide (e.extType = echVersion))
      match parseECHClientHello realExt.data with
      | some (.outer _ _ enc pay) =>
        let greaseExt ← greaseECHExtension ⟨1, 1⟩ 0x99
          (byteRange 0x50 enc.length) (byteRange 0x70 pay.length)
        let b1 ← encodeTLSExtension realExt
        let b2 ← encodeTLSExtension greaseExt
        return decide (b1.length = b2.length ∧ b1 ≠ b2)
      | _ => none) = some true := by
  decide +kernel

private def forgeOuterWithHeader (suite : HPKESuiteParams) (cfg : ECHConfig)
    (cs : HpkeSymmetricCipherSuite) (cid : Byte) : Option TLSClientHelloBody := do
  let info ← echHpkeInfo cfg
  let encodedInner ← encodeEncodedClientHelloInner testPlainInner 8
  let (enc, ctx) ← setupBaseS testDHKEM suite cfg.contents.keyConfig.publicKey info skEUnit
  let zeroPayload := List.replicate encodedInner.length (0x00 : Byte)
  let echPl ← encodeECHClientHello (.outer cs cid enc zeroPayload)
  let outerWithZero : TLSClientHelloBody :=
    { sampleOuterCH with extensions := sampleOuterCH.extensions ++ [⟨echVersion, echPl⟩] }
  let aad ← clientHelloOuterAAD outerWithZero
  let (ct, _) ← ctx.seal suite aad encodedInner
  let finalExts ← replaceOuterECHPayload outerWithZero.extensions ct
  return { outerWithZero with extensions := finalExts }

private def forgeOuterWithInner (outerTpl inner : TLSClientHelloBody) :
    Option TLSClientHelloBody := do
  let info ← echHpkeInfo testSealConfig
  let encodedInner ← encodeEncodedClientHelloInner inner 8
  let (enc, ctx) ←
    setupBaseS testDHKEM testSuite testSealConfig.contents.keyConfig.publicKey info skEUnit
  let zeroPayload := List.replicate encodedInner.length (0x00 : Byte)
  let echPl ←
    encodeECHClientHello (.outer ⟨1, 1⟩ testSealConfig.contents.keyConfig.configId enc zeroPayload)
  let outerWithZero : TLSClientHelloBody :=
    { outerTpl with extensions := outerTpl.extensions ++ [⟨echVersion, echPl⟩] }
  let aad ← clientHelloOuterAAD outerWithZero
  let (ct, _) ← ctx.seal testSuite aad encodedInner
  let finalExts ← replaceOuterECHPayload outerWithZero.extensions ct
  return { outerWithZero with extensions := finalExts }

/-- RFC 9849 §§4, 4.2, 5.1, 6.1, 7.1 negative rejection witnesses for `echSealClientHello` and
`echOpenClientHello`: wrong version, wrong config/suite `kem_id`, unadvertised, suite-mismatched,
or export-only (`0xffff`) cipher suite, mandatory extension (`0x8001`), missing inner `0xfe0d`
marker, duplicate expanded inner SNI, `0xfd00` in outer extensions, and mismatched outer
`config_id` or `cipher_suite` on validly constructed HPKE-sealed outer `ClientHello`s (asserted
`.isSome = true`) all return `none`. -/
theorem ech_seal_open_reject_vectors :
    let badVerCfg := { testSealConfig with version := 0x0000 }
    let badKemCfg := { testSealConfig with
      contents := { testSealConfig.contents with
        keyConfig := { testSealConfig.contents.keyConfig with kemId := 0x9999 } } }
    let badSuite := { testSuite with kemId := 2, kemId_lt := by decide }
    let exportSuite := { testSuite with aeadId := echExportOnlyAeadId, aeadId_lt := by decide }
    let exportCfg := { testSealConfig with
      contents := { testSealConfig.contents with
        keyConfig := { testSealConfig.contents.keyConfig with
          cipherSuites := [⟨1, echExportOnlyAeadId⟩] } } }
    let multiSuiteCfg := { testSealConfig with
      contents := { testSealConfig.contents with
        keyConfig := { testSealConfig.contents.keyConfig with
          cipherSuites := [⟨1, 1⟩, ⟨2, 2⟩] } } }
    let mandExtCfg := { testSealConfig with
      contents := { testSealConfig.contents with extensions := [⟨0x8001, []⟩] } }
    let noEchInner := { testPlainInner with extensions := [extInnerSNI, extSupportedVersions] }
    let outerWithFd00 :=
      { sampleOuterCH with
        extensions := sampleOuterCH.extensions ++ [⟨echOuterExtensionsType, []⟩] }
    (echSealClientHello testDHKEM testSuite badVerCfg ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite badKemCfg ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM badSuite testSealConfig ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite testSealConfig ⟨0xdead, 0xbeef⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite multiSuiteCfg ⟨2, 2⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM exportSuite exportCfg ⟨1, echExportOnlyAeadId⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite mandExtCfg ⟨1, 1⟩
        sampleOuterCH testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
        sampleOuterCH noEchInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
        outerWithFd00 testPlainInner 8 0 skEUnit = none) ∧
      (echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
        sampleOuterCH dupSNIInnerCompressed 8 0 skEUnit = none) ∧
      ((echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
          sampleOuterCH testPlainInner 8 0 skEUnit).bind
        (echOpenClientHello testDHKEM testSuite badVerCfg skRUnit) = none) ∧
      ((echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
          sampleOuterCH testPlainInner 8 0 skEUnit).bind
        (echOpenClientHello testDHKEM testSuite badKemCfg skRUnit) = none) ∧
      ((echSealClientHello testDHKEM testSuite testSealConfig ⟨1, 1⟩
          sampleOuterCH testPlainInner 8 0 skEUnit).bind
        (echOpenClientHello testDHKEM badSuite testSealConfig skRUnit) = none) ∧
      ((forgeOuterWithHeader testSuite testSealConfig ⟨1, 1⟩ 0xff).isSome = true) ∧
      ((forgeOuterWithHeader testSuite testSealConfig ⟨1, 1⟩ 0xff).bind
        (echOpenClientHello testDHKEM testSuite testSealConfig skRUnit) = none) ∧
      ((forgeOuterWithHeader testSuite testSealConfig ⟨0xdead, 0xbeef⟩ 0x07).isSome = true) ∧
      ((forgeOuterWithHeader testSuite testSealConfig ⟨0xdead, 0xbeef⟩ 0x07).bind
        (echOpenClientHello testDHKEM testSuite testSealConfig skRUnit) = none) ∧
      ((forgeOuterWithHeader testSuite multiSuiteCfg ⟨2, 2⟩ 0x07).isSome = true) ∧
      ((forgeOuterWithHeader testSuite multiSuiteCfg ⟨2, 2⟩ 0x07).bind
        (echOpenClientHello testDHKEM testSuite multiSuiteCfg skRUnit) = none) ∧
      ((forgeOuterWithHeader exportSuite exportCfg ⟨1, echExportOnlyAeadId⟩ 0x07).isSome = true) ∧
      ((forgeOuterWithHeader exportSuite exportCfg ⟨1, echExportOnlyAeadId⟩ 0x07).bind
        (echOpenClientHello testDHKEM exportSuite exportCfg skRUnit) = none) ∧
      ((forgeOuterWithInner sampleOuterCH dupSNIInnerCompressed).isSome = true) ∧
      ((forgeOuterWithInner sampleOuterCH dupSNIInnerCompressed).bind
        (echOpenClientHello testDHKEM testSuite testSealConfig skRUnit) = none) ∧
      ((forgeOuterWithInner sampleOuterCH noEchInner).isSome = true) ∧
      ((forgeOuterWithInner sampleOuterCH noEchInner).bind
        (echOpenClientHello testDHKEM testSuite testSealConfig skRUnit) = none) ∧
      ((forgeOuterWithInner outerWithFd00 testPlainInner).isSome = true) ∧
      ((forgeOuterWithInner outerWithFd00 testPlainInner).bind
        (echOpenClientHello testDHKEM testSuite testSealConfig skRUnit) = none) := by
  decide +kernel

/-! ## 3. L3 Concrete Non-Vacuity Witnesses Discharging All Reduction Hypotheses -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem testSuite_toWordAEAD_ptLen (k ct aad n m : List Bool)
    (hm : testSuite.toWordAEAD.decrypt k ct aad n = some m) :
    m.length ≤ ct.length + 0 := by
  simp only [HPKESuiteParams.toWordAEAD, testSuite, testAEAD, Option.bind_eq_some_iff] at hm
  obtain ⟨_, _, ctb, hctb, _, _, _, _, hmap⟩ := hm
  simp only [Option.map_some, Option.some.injEq] at hmap
  subst hmap
  have hlen := congrArg List.length (bytesToBitsBE_of_bitsToBytesBE?_eq_some hctb)
  simp only [length_bytesToBitsBE, List.length_map] at hlen ⊢
  omega

section ConcreteNonVacuity

private def testEchInfoPrefixBits : List Bool :=
  bytesToBitsBE [0x74, 0x6c, 0x73, 0x20, 0x65, 0x63, 0x68, 0x00,
    0xfe, 0x0d, 0x00, 0x1e, 0x07, 0x00, 0x01, 0x00, 0x01]

private def testEchInfoSuffixBits : List Bool :=
  bytesToBitsBE ([0x00, 0x04, 0x00, 0x01, 0x00, 0x01, 0x20, 0x0e] ++
    asciiBytes "public.example" ++ [0x00, 0x00])

private def testEchInfoOf (pkBits : List Bool) : List Bool :=
  testEchInfoPrefixBits ++ pkBits ++ testEchInfoSuffixBits

private theorem computableInPolyTime_testEchInfoOf :
    ComputableInPolyTime testEchInfoOf encBits encBits := by
  unfold testEchInfoOf
  realize_ppt

/-- Positive RFC 9849 §§6.1, 7.1 `pk`-binding witness: for every `ZMod 7` recipient secret key
`sk`, `testEchInfoOf (bytesToBitsBE (testDHKEM.pkOfSk sk))` matches the exact serialized
`echHpkeInfo` (`"tls ech\0" || ECHConfig(pk)`). -/
theorem testEchInfoOf_eq_echHpkeInfo :
    ∀ sk : (ZMod 7)ˣ,
      (echHpkeInfo { testSealConfig with
        contents := { testSealConfig.contents with
          keyConfig := { testSealConfig.contents.keyConfig with
            publicKey := testDHKEM.pkOfSk sk } } }).map bytesToBitsBE =
      some (testEchInfoOf (bytesToBitsBE (testDHKEM.pkOfSk sk))) := by
  decide +kernel

/-- Non-vacuity witness for `ech_sniPrivacy_adv_le`: discharges all hypotheses over `ZMod 7` with
`pk`-dependent `testEchInfoOf` and two distinct equal-length byte-aligned inner `ClientHello`
payloads in the non-trivial regime `2 * q₁ * γ = 1/3 < 1`. -/
theorem witness_ech_sniPrivacy_nonvacuous :
    let E := testDHKEM.toWordKEM
    let ks := testSuite.toWordKeySchedule .modeBase
    let aead := testSuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let m₀ := List.replicate 8 false
    let m₁ := true :: List.replicate 7 false
    let A : ECHSniAdv :=
      { choose := fun pk => do
          let _ ← ProbOracleComp.query ((), encECHSniQuery ⟨pk, [], []⟩)
          return ⟨m₀, m₁, [], []⟩
        guess := fun _ _ _ => pure false }
    let B := echSniToHpkeAdv testEchInfoOf 0 A
    (2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) < 1) ∧
      Experiment.advantage
          (echSniPrivacyExperiment E ks aead testEchInfoOf echEqualLengthValid A false)
          (echSniPrivacyExperiment E ks aead testEchInfoOf echEqualLengthValid A true) ≤
        2 * Experiment.advantage
            (kemIndCcaExperiment E sampleSS
              (hpkeBaseKemRed ks aead echEqualLengthValid 16 B) false)
            (kemIndCcaExperiment E sampleSS
              (hpkeBaseKemRed ks aead echEqualLengthValid 16 B) true) +
        2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) +
        2 * Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead echEqualLengthValid 49 B) false)
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead echEqualLengthValid 49 B) true) +
        Experiment.advantage
            (aeadIndCcaExperiment aead sampleKN echEqualLengthValid
              (hpkeBaseAeadRed E ks sampleKN aead 0 B) false)
            (aeadIndCcaExperiment aead sampleKN echEqualLengthValid
              (hpkeBaseAeadRed E ks sampleKN aead 0 B) true) := by
  refine ⟨by norm_num, ?_⟩
  have hEnc : ∀ keys ∈ (ProbComp.eval testDHKEM.toWordKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> testDHKEM.toWordKEM.encaps keys.1] ≤
        (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
    intro keys hkeys c
    have h := dhkemToWordKEM_encGuess_le testDHKEM (by decide) keys hkeys c
    simpa [show ((7 : ℝ) - 1)⁻¹ = (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) by norm_num] using h
  simpa only [Nat.cast_one] using
    ech_sniPrivacy_adv_le testDHKEM.toWordKEM (dhkemToWordKEM_correct testDHKEM (by decide))
      (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
      (testSuite.toWordKeySchedule .modeBase) testSuite.toWordAEAD
      testEchInfoOf echEqualLengthValid
      (ssLen := 16) (knCap := 49) (pad := 0) (q₁ := 1) (γ := (6 : ℝ≥0)⁻¹)
      (fun sk c ss h => by
        simpa [testDHKEM] using (dhkemToWordKEM_decaps_length testDHKEM sk c ss h).le)
      (fun ss info => by
        simpa [testSuite] using toWordKeySchedule_length_le testSuite .modeBase ss info)
      (fun kn hkn => by supp_cases hkn; decide)
      testSuite_toWordAEAD_ptLen
      hEnc
      { choose := fun pk => do
          let _ ← ProbOracleComp.query ((), encECHSniQuery ⟨pk, [], []⟩)
          return ⟨List.replicate 8 false, true :: List.replicate 7 false, [], []⟩
        guess := fun _ _ _ => pure false }
      (fun pk => (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0)

private noncomputable def pkSepKEM : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let b ← ProbComp.uniform Bool
    return ([b], [b])
  encaps pk := do
    let r ← BitString.sampleList 8
    return (r, pk ++ r)
  decaps sk c := some (sk ++ c)

private def pkSepKS (w info : List Bool) : List Bool × List Bool :=
  if info == w.take 1 then (List.replicate 8 false, []) else (w.drop 1, [])

private def pkSepAdv : ECHSniAdv where
  choose _ := pure ⟨List.replicate 8 false, true :: List.replicate 7 false, [], []⟩
  guess _ _ ctStar := pure (ctStar.headD false)

private theorem eval_sampleList8_headD (b : Bool) :
    (ProbComp.eval (BitString.sampleList 8)).bind
        (fun r => PMF.pure ((List.zipWith xor r (b :: List.replicate 7 false)).headD false)) =
      PMF.uniformOfFintype Bool := by
  have hhead : ∀ r ∈ (ProbComp.eval (BitString.sampleList 8)).support,
      (List.zipWith xor r (b :: List.replicate 7 false)).headD false = xor (r.headD false) b := by
    intro r hr
    have hlen := BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList 8 ▸ hr)
    cases r with
    | nil => simp at hlen
    | cons hd tl => rfl
  rw [Probability.PMF.bind_congr_on_support _ _ _ fun r hr => congrArg PMF.pure (hhead r hr)]
  have hcons :
      ProbComp.eval (BitString.sampleList 8) =
        (PMF.uniformOfFintype Bool).bind fun hd =>
          (ProbComp.eval (BitString.sampleList 7)).map (hd :: ·) := by
    simp only [BitString.sampleList, ProbComp.eval_bind, ProbComp.eval_uniform]
    rfl
  rw [hcons, PMF.bind_bind]
  have hinner (hd : Bool) :
      ((ProbComp.eval (BitString.sampleList 7)).map (hd :: ·)).bind
          (fun r => PMF.pure (xor (r.headD false) b)) =
        PMF.pure (xor hd b) := by
    simp only [PMF.bind_map, Function.comp_def, List.headD_cons, PMF.bind_const]
  simp only [hinner]
  let e : Bool ≃ Bool :=
    { toFun := (xor · b)
      invFun := (xor · b)
      left_inv := fun x => by cases x <;> cases b <;> rfl
      right_inv := fun x => by cases x <;> cases b <;> rfl }
  rw [show (fun a => PMF.pure (xor a b)) = PMF.pure ∘ e from rfl,
    PMF.bind_pure_comp, PMF.uniformOfFintype_map_equiv]

/-- Negative/separation witness for `pk`-dependent `echInfoOf` in `echSniPrivacyExperiment`:
on a correct KEM `pkSepKEM` whose key schedule weakens whenever `info = pk`, the `pk`-bound game
(`echInfoOf := id`) has exact advantage `1`, whereas every constant-`info` game
(`echInfoOf := fun _ => constInfo`) has advantage at most `1/2` (and `0` at `constInfo = []`). -/
theorem witness_echInfoOf_pkBound_separation :
    let xorAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨fun k pt _ _ => List.zipWith xor k pt, fun k ct _ _ => some (List.zipWith xor k ct)⟩
    pkSepKEM.Correct ∧
      Experiment.advantage
          (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD id echEqualLengthValid
            pkSepAdv false)
          (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD id echEqualLengthValid
            pkSepAdv true) = 1 ∧
      Experiment.advantage
          (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD (fun _ => []) echEqualLengthValid
            pkSepAdv false)
          (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD (fun _ => []) echEqualLengthValid
            pkSepAdv true) = 0 ∧
      ∀ constInfo : List Bool,
        Experiment.advantage
            (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD (fun _ => constInfo)
              echEqualLengthValid pkSepAdv false)
            (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD (fun _ => constInfo)
              echEqualLengthValid pkSepAdv true) ≤ (2 : ℝ≥0)⁻¹ := by
  let xorAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨fun k pt _ _ => List.zipWith xor k pt, fun k ct _ _ => some (List.zipWith xor k ct)⟩
  have hCorr : pkSepKEM.Correct := by
    intro keys hkeys out hout
    dsimp only [pkSepKEM] at hkeys hout ⊢
    supp_cases hkeys with ⟨b, rfl⟩
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hout
    obtain ⟨r, _, rfl⟩ := hout
    rfl
  have hStep (echInfoOf : List Bool → List Bool) (bit : Bool) :
      ProbComp.eval (echSniPrivacyExperiment pkSepKEM pkSepKS xorAEAD echInfoOf
        echEqualLengthValid pkSepAdv bit) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          if echInfoOf [b] == [b] then PMF.pure bit else PMF.uniformOfFintype Bool := by
    simp only [echSniPrivacyExperiment, pkSepKEM, pkSepAdv, echEqualLengthValid,
      List.length_replicate, List.length_cons, decide_true, ↓reduceIte, ProbOracleComp.run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    have htake (r : List Bool) : ([b] ++ r).take 1 = [b] := rfl
    have hdrop (r : List Bool) : ([b] ++ r).drop 1 = r := rfl
    cases hEq : (echInfoOf [b] == [b]) <;>
      simp only [pkSepKS, xorAEAD, htake, hdrop, hEq, Bool.false_eq_true, ↓reduceIte]
    · cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa only [List.replicate_succ] using eval_sampleList8_headD false
      · simp only [↓reduceIte]
        exact eval_sampleList8_headD true
    · cases bit <;> simp [PMF.bind_const]
  refine ⟨hCorr, ?_, ?_, ?_⟩
  · have h0 := hStep id false
    have h1 := hStep id true
    simp only [id_eq, beq_self_eq_true, ↓reduceIte, PMF.bind_const] at h0 h1
    rw [Experiment.advantage, h0, h1, Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability]
  · have h0 := hStep (fun _ => []) false
    have h1 := hStep (fun _ => []) true
    have hne (b : Bool) : (([] : List Bool) == [b]) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [Experiment.advantage, h0, h1, Game.advantage_self]
  · intro constInfo
    rw [Experiment.advantage, hStep (fun _ => constInfo) false, hStep (fun _ => constInfo) true]
    let bad : Finset Bool := Finset.univ.filter fun b => constInfo == [b]
    have hle := Game.advantage_bind_uniformOfFintype_of_notMem_le bad
      (fun b => if (constInfo == [b]) = true then PMF.pure false else PMF.uniformOfFintype Bool)
      (fun b => if (constInfo == [b]) = true then PMF.pure true else PMF.uniformOfFintype Bool)
      fun b hb => by
        have hbf : (constInfo == [b]) = false := by
          simpa [bad] using hb
        simp [hbf]
    have hcard : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha hb
      exact List.cons.inj (ha.symm.trans hb) |>.1
    refine hle.trans ?_
    calc (bad.card : ℝ≥0) / (Fintype.card Bool : ℝ≥0)
        ≤ 1 / 2 := by
          simpa only [Fintype.card_bool, Nat.cast_ofNat] using
            div_le_div_of_nonneg_right (show (bad.card : ℝ≥0) ≤ 1 by exact_mod_cast hcard)
              (by norm_num)
      _ = (2 : ℝ≥0)⁻¹ := one_div 2

private def pkToOptFin7 (pkBits : List Bool) : Option (Fin 7) :=
  if pkBits == bytesToBitsBE [0] then some 0
  else if pkBits == bytesToBitsBE [1] then some 1
  else if pkBits == bytesToBitsBE [2] then some 2
  else if pkBits == bytesToBitsBE [3] then some 3
  else if pkBits == bytesToBitsBE [4] then some 4
  else if pkBits == bytesToBitsBE [5] then some 5
  else if pkBits == bytesToBitsBE [6] then some 6
  else none

private noncomputable def testDHKEMKeyOfZMod6 (a : ZMod 6) : List Bool × List Bool :=
  let sk : (ZMod 7)ˣ := zmodPredEquivUnits 7 a
  (bytesToBitsBE (testDHKEM.pkOfSk sk), encScalarZMod 7 sk)

private def testDHKEMEncapTable (p : Option (Fin 7) × ZMod 6) : List Bool × List Bool :=
  match p.1 with
  | none => ([], [])
  | some b =>
      match testDHKEM.encap [⟨b.val, lt_trans b.isLt (by decide)⟩] (zmodPredEquivUnits 7 p.2) with
      | some out => (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
      | none => ([], [])

private theorem pkToOptFin7_eq_none_of_ne {pkBits : List Bool}
    (hne : ∀ k : Byte, k.val < 7 → pkBits ≠ bytesToBitsBE [k]) :
    pkToOptFin7 pkBits = none := by
  have h0 := beq_eq_false_iff_ne.mpr (hne 0 (by decide))
  have h1 := beq_eq_false_iff_ne.mpr (hne 1 (by decide))
  have h2 := beq_eq_false_iff_ne.mpr (hne 2 (by decide))
  have h3 := beq_eq_false_iff_ne.mpr (hne 3 (by decide))
  have h4 := beq_eq_false_iff_ne.mpr (hne 4 (by decide))
  have h5 := beq_eq_false_iff_ne.mpr (hne 5 (by decide))
  have h6 := beq_eq_false_iff_ne.mpr (hne 6 (by decide))
  simp only [pkToOptFin7, h0, h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]

private theorem testDHKEM_encap_eq_table (pkBits : List Bool) (r : ℕ) :
    (match bitsToBytesBE? pkBits with
      | none => ([], [])
      | some pkBytes =>
        match testDHKEM.encap pkBytes (zmodPredEquivUnits 7 (r : ZMod 6)) with
        | some out => (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
        | none => ([], [])) =
      testDHKEMEncapTable (pkToOptFin7 pkBits, (r : ZMod 6)) := by
  have hopt : pkToOptFin7 pkBits =
      match bitsToBytesBE? pkBits with
      | some [b] => if h : b.val < 7 then some ⟨b.val, h⟩ else none
      | _ => none := by
    cases hdec : bitsToBytesBE? pkBits with
    | none =>
      exact pkToOptFin7_eq_none_of_ne fun k _ heq => by
        rw [heq, bitsToBytesBE?_bytesToBitsBE] at hdec; cases hdec
    | some bs =>
      have hpk := (bytesToBitsBE_of_bitsToBytesBE?_eq_some hdec).symm
      subst hpk
      cases bs with
      | nil => decide +kernel
      | cons b tl =>
        cases tl with
        | cons _ _ =>
          exact pkToOptFin7_eq_none_of_ne fun k _ heq => by cases bytesToBitsBE_injective heq
        | nil =>
          by_cases hlt : b.val < 7
          · rcases b with ⟨v, hv⟩
            dsimp only at hlt
            interval_cases v <;> simp [pkToOptFin7, beq_iff_eq, bytesToBitsBE_injective.eq_iff]
          · simp only [hlt, ↓reduceDIte]
            exact pkToOptFin7_eq_none_of_ne fun k hk heq => by
              have hb := List.cons.inj (bytesToBitsBE_injective heq) |>.1
              have : b.val = k.val := congrArg Fin.val hb
              omega
  rw [hopt]
  cases hdec : bitsToBytesBE? pkBits with
  | none => rfl
  | some bs =>
    cases bs with
    | nil => rfl
    | cons b tl =>
      cases tl with
      | cons _ _ => rfl
      | nil =>
        by_cases hlt : b.val < 7
        · simp [testDHKEMEncapTable, hlt]
        · simp [testDHKEMEncapTable, DHKEMParams.encap, DHKEMParams.dh, testDHKEM, hlt]

private theorem isPPTOn_testDHKEMApprox_keyGen :
    IsPPTOn encUnit (encProd encBits encBits)
      (fun _ => (dhkemApproxKEM testDHKEM (sampleUnitZMod 7 6)).keyGen) := by
  have hMod : IsPPTOn encUnit encNat (fun _ : Unit => ProbComp.sampleModNat 6 6) :=
    isPPTOn_sampleModNat (.const 6) (.const 6)
  have hPost : ComputableInPolyTime (fun r : ℕ => testDHKEMKeyOfZMod6 (r : ZMod 6))
      encNat (encProd encBits encBits) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (ZMod 6))
      (encOut := encProd encBits encBits) testDHKEMKeyOfZMod6).comp
      (computableInPolyTime_natCast_zmod (encFinite (ZMod 6)) ComputableInPolyTime.id')
  refine (hMod.map hPost).congr fun _ => ?_
  simp only [dhkemApproxKEM, sampleUnitZMod, testDHKEMKeyOfZMod6, pmf_norm]
  rfl

private theorem isPPTOn_testDHKEMApprox_encaps :
    IsPPTOn encBits (encProd encBits encBits)
      (dhkemApproxKEM testDHKEM (sampleUnitZMod 7 6)).encaps := by
  have hPk : ComputableInPolyTime pkToOptFin7 encBits (encOption (encFinite (Fin 7))) := by
    unfold pkToOptFin7
    realize_ppt
  have hModPk : IsPPTOn encBits encNat (fun _ : List Bool => ProbComp.sampleModNat 6 6) :=
    isPPTOn_sampleModNat (.const 6) (.const 6)
  have hPost : ComputableInPolyTime
      (fun p : List Bool × ℕ => testDHKEMEncapTable (pkToOptFin7 p.1, (p.2 : ZMod 6)))
      (encProd encBits encNat) (encProd encBits encBits) :=
    (ComputableInPolyTime.of_finite
      (encIn := encProd (encOption (encFinite (Fin 7))) (encFinite (ZMod 6)))
      (encOut := encProd encBits encBits) testDHKEMEncapTable).comp
      ((hPk.comp (.fst encBits encNat)).prod
        (computableInPolyTime_natCast_zmod (encFinite (ZMod 6)) (.snd encBits encNat)))
  refine (hModPk.map_with
      (f := fun pk (r : ℕ) => testDHKEMEncapTable (pkToOptFin7 pk, (r : ZMod 6)))
      hPost).congr fun pk => ?_
  simp only [dhkemApproxKEM, sampleUnitZMod, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.bind_bind, Nat.reduceSub, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  simp only [Function.comp_apply, PMF.pure_bind]
  have hEq := (testDHKEM_encap_eq_table pk r).symm
  cases hdec : bitsToBytesBE? pk with
  | none => simpa only [hdec, ProbComp.eval_pure] using congrArg PMF.pure hEq
  | some pkBytes =>
    simp only [hdec] at hEq ⊢
    cases henc : testDHKEM.encap pkBytes _ <;>
      simpa only [henc, ProbComp.eval_pure] using congrArg PMF.pure hEq

/-- Positive non-vacuity witness for `ech_grease_dhkem_adv_le` over `ZMod 7`: uses `pk`-dependent
`testEchInfoOf` and the fair-coin approximate scalar sampler `sampleUnitZMod 7 6` with explicit
statistical-distance error `4 * δ = 3/8 < 1` (instantiating the advantage inequality on
`testSuite.toWordAEAD`), and discharges `isPPTOn_echGreaseEncRed`,
`isOraclePPTOn_echGreaseKdfRed_fixedInstance` (with a local `xorAEAD` for the `IsOraclePPTOn`
conjunct), and `isPPTOn_echGreaseAeadRed_choose_fixedInstance` on
`dhkemApproxKEM testDHKEM (sampleUnitZMod 7 6)`. -/
theorem witness_ech_grease_dhkem_nonvacuous :
    let E := testDHKEM.toWordKEM
    let EApprox := dhkemApproxKEM testDHKEM (sampleUnitZMod 7 6)
    let ks := testSuite.toWordKeySchedule .modeBase
    let aead := testSuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let sampleGreaseEnc := Prod.fst <$> E.keyGen
    let A : ECHGreaseAdv :=
      { choose := fun _ => pure ⟨List.replicate 8 false, List.replicate 8 false, []⟩
        guess := fun _ _ ct => pure (ct.headD false) }
    let xorAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨fun k pt _ _ => List.zipWith xor k pt, fun k ct _ _ => some (List.zipWith xor k ct)⟩
    let δ : ℝ≥0 := (6 : ℝ≥0) / 2 ^ 6
    (4 * δ < 1) ∧
      IsPPTOn (encProd encBits encBits) encBool
        (fun p => echGreaseEncRed id echByteAlignedValid A p.1 p.2) ∧
      IsOraclePPTOn encUnit encBool
        (fun _ => echGreaseKdfRed EApprox xorAEAD testEchInfoOf echByteAlignedValid 49 A) ∧
      IsPPTOn encUnit encECHGreaseChoice (fun _ => (echGreaseAeadRed EApprox A).choose) ∧
      Experiment.advantage
          (echGreaseExperiment E ks aead testEchInfoOf sampleGreaseEnc id echByteAlignedValid
            A false)
          (echGreaseExperiment E ks aead testEchInfoOf sampleGreaseEnc id echByteAlignedValid
            A true) ≤
        Experiment.advantage
            (kemIndCcaExperiment E sampleSS
              (echGreaseKemRed ks aead testEchInfoOf echByteAlignedValid A) false)
            (kemIndCcaExperiment E sampleSS
              (echGreaseKemRed ks aead testEchInfoOf echByteAlignedValid A) true) +
        Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN
              (echGreaseKdfRed EApprox aead testEchInfoOf echByteAlignedValid 49 A) false)
            (kdfPrfExperiment ks sampleSS sampleKN
              (echGreaseKdfRed EApprox aead testEchInfoOf echByteAlignedValid 49 A) true) +
        Experiment.advantage
            (aeadIndDollarExperiment aead sampleKN id echByteAlignedValid
              (echGreaseAeadRed EApprox A) false)
            (aeadIndDollarExperiment aead sampleKN id echByteAlignedValid
              (echGreaseAeadRed EApprox A) true) +
        4 * δ := by
  let A : ECHGreaseAdv :=
    { choose := fun _ => pure ⟨List.replicate 8 false, List.replicate 8 false, []⟩
      guess := fun _ _ ct => pure (ct.headD false) }
  let EApprox := dhkemApproxKEM testDHKEM (sampleUnitZMod 7 6)
  let xorAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨fun k pt _ _ => List.zipWith xor k pt, fun k ct _ _ => some (List.zipWith xor k ct)⟩
  have hChoose : IsPPTOn encBits encECHGreaseChoice A.choose := by unfold A; realize_ppt
  have hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2) := by
    unfold A; realize_ppt
  have hWordEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        xorAEAD.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2) encAEADInputBits encBits := by
    unfold xorAEAD; realize_ppt
  exact ⟨by norm_num,
    isPPTOn_echGreaseEncRed id echByteAlignedValid A ComputableInPolyTime.id'
      computableInPolyTime_echByteAlignedValid hChoose hGuess,
    isOraclePPTOn_echGreaseKdfRed_fixedInstance EApprox xorAEAD testEchInfoOf
      echByteAlignedValid 49 A computableInPolyTime_testEchInfoOf
      isPPTOn_testDHKEMApprox_keyGen isPPTOn_testDHKEMApprox_encaps hWordEnc
      computableInPolyTime_echByteAlignedValid hChoose hGuess,
    isPPTOn_echGreaseAeadRed_choose_fixedInstance EApprox A
      isPPTOn_testDHKEMApprox_keyGen isPPTOn_testDHKEMApprox_encaps hChoose,
    ech_grease_dhkem_adv_le testDHKEM (by decide) (sampleUnitZMod 7 6)
      (by simpa only [Nat.reduceSub, Nat.cast_ofNat] using closeTo_uniform_sampleUnitZMod 7 6)
      (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
      (testSuite.toWordKeySchedule .modeBase) testSuite.toWordAEAD
      testEchInfoOf id echByteAlignedValid (knCap := 49)
      (fun ss pk => by
        simpa [testSuite] using toWordKeySchedule_length_le testSuite .modeBase ss
          (testEchInfoOf pk))
      (fun kn hkn => by supp_cases hkn; decide) A⟩

/-- Negative/boundary witness for non-dyadic exact `DHKEMParams.toWordKEM` on `ZMod 7`:
exact `testDHKEM.toWordKEM.keyGen` assigns mass `1/6` to every generated key pair, and `1/6` is
not a dyadic rational `k / 2 ^ m`, explaining why exact uniform `(ZMod 7)ˣ` has no fair-coin
realization and requires `CloseTo` approximate-sampler transfer (`sampleUnitZMod`). -/
theorem witness_dhkem_zmod7_nonDyadic :
    (∀ sk : (ZMod 7)ˣ,
      ProbComp.eval testDHKEM.toWordKEM.keyGen
        (bytesToBitsBE (testDHKEM.pkOfSk sk), encScalarZMod 7 sk) = (6 : ℝ≥0∞)⁻¹) ∧
      ∀ k m : ℕ, ((6 : ℝ)⁻¹) ≠ (k : ℝ) / 2 ^ m := by
  refine ⟨?_, ?_⟩
  · intro sk
    have hinj : Function.Injective
        (fun sk : (ZMod 7)ˣ => (bytesToBitsBE (testDHKEM.pkOfSk sk), encScalarZMod 7 sk)) := by
      intro a b h
      have h2 := congrArg (decScalarZMod 7 ∘ Prod.snd) h
      simp only [Function.comp_apply, decScalarZMod_encScalarZMod, Option.some.injEq] at h2
      exact h2
    have hcard : Fintype.card (ZMod 7)ˣ = 6 := by decide
    simp only [DHKEMParams.toWordKEM, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [show (fun a => PMF.pure (bytesToBitsBE (testDHKEM.pkOfSk a), encScalarZMod 7 a)) =
        PMF.pure ∘ (fun a => (bytesToBitsBE (testDHKEM.pkOfSk a), encScalarZMod 7 a)) from rfl,
      PMF.bind_pure_comp, PMF.map_apply]
    rw [tsum_eq_single sk]
    · simp [PMF.uniformOfFintype_apply, hcard]
    · intro b hb
      split_ifs with heq
      · exact absurd (hinj heq.symm) hb
      · rfl
  · intro k m h
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have heqR : (2 : ℝ) ^ m = 6 * (k : ℝ) := by
      have h1 := congrArg (fun x => x * (6 * (2 : ℝ) ^ m)) h
      field_simp at h1
      linarith
    have heqN : 2 ^ m = 6 * k := by exact_mod_cast heqR
    have h3 : 3 ∣ 2 ^ m := ⟨2 * k, by omega⟩
    have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
    omega

/-- Negative/boundary witness for `echGreaseExperiment` and `aeadIndDollarExperiment`:
on `testSuite.toWordAEAD` with non-byte-aligned `outerAAD = [true]` and `ctLen = id`, the unguarded
predicate `fun _ _ => true` admits a zero-query distinguisher with exact advantage `1` in both
games, whereas `echByteAlignedValid` rejects the malformed choice and yields exact advantage `0`.
-/
theorem witness_ech_grease_byteAligned_boundary :
    let E := testDHKEM.toWordKEM
    let ks := testSuite.toWordKeySchedule .modeBase
    let aead := testSuite.toWordAEAD
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let sampleGreaseEnc := Prod.fst <$> E.keyGen
    let A : ECHGreaseAdv :=
      { choose := fun _ => pure ⟨List.replicate 8 false, [true], []⟩
        guess := fun _ _ ct => pure ct.isEmpty }
    let AAead : AEADIndDollarAdv :=
      { choose := pure ⟨List.replicate 8 false, [true], []⟩
        guess := fun _ ct => pure ct.isEmpty }
    Experiment.advantage
        (echGreaseExperiment E ks aead testEchInfoOf sampleGreaseEnc id (fun _ _ => true)
          A false)
        (echGreaseExperiment E ks aead testEchInfoOf sampleGreaseEnc id (fun _ _ => true)
          A true) = 1 ∧
      Experiment.advantage
        (echGreaseExperiment E ks aead testEchInfoOf sampleGreaseEnc id echByteAlignedValid
          A false)
        (echGreaseExperiment E ks aead testEchInfoOf sampleGreaseEnc id echByteAlignedValid
          A true) = 0 ∧
      Experiment.advantage
        (aeadIndDollarExperiment aead sampleKN id (fun _ _ => true) AAead false)
        (aeadIndDollarExperiment aead sampleKN id (fun _ _ => true) AAead true) = 1 ∧
      Experiment.advantage
        (aeadIndDollarExperiment aead sampleKN id echByteAlignedValid AAead false)
        (aeadIndDollarExperiment aead sampleKN id echByteAlignedValid AAead true) = 0 := by
  have hEncNil (k n : List Bool) :
      testSuite.toWordAEAD.encrypt k (List.replicate 8 false) [true] n = [] := by
    have hnone : bitsToBytesBE? [true] = none := by decide
    simp [HPKESuiteParams.toWordAEAD, hnone]
  have hSampleEmpty :
      (ProbComp.eval (BitString.sampleList 8)).bind (fun ct => PMF.pure ct.isEmpty) =
        PMF.pure false := by
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
        fun ct hct => ?_).trans
      (PMF.bind_const _ _)
    have hlen : ct.length = 8 :=
      BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList 8 ▸ hct)
    cases ct with
    | nil => simp at hlen
    | cons _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : ProbComp.eval (echGreaseExperiment testDHKEM.toWordKEM
        (testSuite.toWordKeySchedule .modeBase) testSuite.toWordAEAD
        testEchInfoOf (Prod.fst <$> testDHKEM.toWordKEM.keyGen) id
        (fun _ _ => true)
        ⟨fun _ => pure ⟨List.replicate 8 false, [true], []⟩, fun _ _ ct => pure ct.isEmpty⟩
        false) = PMF.pure true := by
      simp only [echGreaseExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, hEncNil, List.isEmpty_nil, PMF.bind_const]
    have h1 : ProbComp.eval (echGreaseExperiment testDHKEM.toWordKEM
        (testSuite.toWordKeySchedule .modeBase) testSuite.toWordAEAD
        testEchInfoOf (Prod.fst <$> testDHKEM.toWordKEM.keyGen) id
        (fun _ _ => true)
        ⟨fun _ => pure ⟨List.replicate 8 false, [true], []⟩, fun _ _ ct => pure ct.isEmpty⟩
        true) = PMF.pure false := by
      simp only [echGreaseExperiment, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, List.length_replicate, id_eq, hSampleEmpty, PMF.bind_const]
    rw [Experiment.advantage, h0, h1, Game.advantage_pure_false]
    simp [Game.succProbability]
  · simp [Experiment.advantage, echGreaseExperiment, echByteAlignedValid]
  · have h0 : ProbComp.eval (aeadIndDollarExperiment testSuite.toWordAEAD
        (pure (List.replicate 16 false, List.replicate 16 false)) id (fun _ _ => true)
        ⟨pure ⟨List.replicate 8 false, [true], []⟩, fun _ ct => pure ct.isEmpty⟩ false) =
        PMF.pure true := by
      simp only [aeadIndDollarExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, hEncNil, List.isEmpty_nil]
    have h1 : ProbComp.eval (aeadIndDollarExperiment testSuite.toWordAEAD
        (pure (List.replicate 16 false, List.replicate 16 false)) id (fun _ _ => true)
        ⟨pure ⟨List.replicate 8 false, [true], []⟩, fun _ ct => pure ct.isEmpty⟩ true) =
        PMF.pure false := by
      simp only [aeadIndDollarExperiment, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, List.length_replicate, id_eq, hSampleEmpty]
    rw [Experiment.advantage, h0, h1, Game.advantage_pure_false]
    simp [Game.succProbability]
  · simp [Experiment.advantage, aeadIndDollarExperiment, echByteAlignedValid]

/-- Concrete `r`-embedded `ECHAcceptConfScheme` over `ZMod 7` with 8-byte `FixedBytes 8` tags. -/
private def toyAcceptConfScheme :
    ECHAcceptConfScheme (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (FixedBytes 8) where
  hash bs := ((bs.foldl (fun a b => (a + b.val) % 7) 0) : ZMod 7)
  extract r := r
  expandConf k d := fun i => ⟨((k + d).val + i.val) % 256, Nat.mod_lt _ (by decide)⟩
  encodeInner r inner :=
    [⟨r.val, lt_trans (ZMod.val_lt r) (by decide)⟩,
      ⟨inner.val, lt_trans (ZMod.val_lt inner) (by decide)⟩]
  encodeZeroedSH sh := [⟨sh.val, lt_trans (ZMod.val_lt sh) (by decide)⟩]
  encodeInner_lt _ _ := by simp
  encodeZeroedSH_lt _ := by simp
  encodeZeroedSH_injective := by
    intro a b h
    have hval : a.val = b.val := by
      have h0 := congrArg (fun l => (l.headD 0).val) h
      simpa using h0
    exact ZMod.val_injective 7 hval

/-- Concrete decoupled `ECHAcceptConfScheme` (for
`ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled`). -/
private def toyDecoupledScheme :
    ECHAcceptConfScheme (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (FixedBytes 8) where
  hash := toyAcceptConfScheme.hash
  extract := toyAcceptConfScheme.extract
  expandConf := toyAcceptConfScheme.expandConf
  encodeInner _ inner := [⟨inner.val, lt_trans (ZMod.val_lt inner) (by decide)⟩]
  encodeZeroedSH := toyAcceptConfScheme.encodeZeroedSH
  encodeInner_lt _ _ := by simp
  encodeZeroedSH_lt := toyAcceptConfScheme.encodeZeroedSH_lt
  encodeZeroedSH_injective := toyAcceptConfScheme.encodeZeroedSH_injective

private def toyDowngradeMitm : ECHDowngradeMitm (ZMod 7) (ZMod 7) (FixedBytes 8) Unit where
  phase1 := pure (0, 0, ())
  phase2 _ shS := pure ⟨1, shS.tailTag⟩

/-- Non-vacuity witness for `ech_downgrade_confirmPRF_adv_le_fixedBytes8`: exact `r`-embedded
`ClientHelloInner` scheme with `FixedBytes 8` tags in the non-trivial regime `2⁻⁶⁴ < 1`. -/
theorem witness_ech_downgrade_confirmPRF_nonvacuous :
    (((2 : ℝ≥0) ^ 64)⁻¹ < 1) ∧
      Experiment.succProbability (echDowngradeExperiment toyAcceptConfScheme toyDowngradeMitm) ≤
        PRF.advantage toyAcceptConfScheme.confirmPRF
          (echDowngradeToConfirmPRF toyDowngradeMitm) +
        ((2 : ℝ≥0) ^ 64)⁻¹ :=
  ⟨by norm_num, ech_downgrade_confirmPRF_adv_le_fixedBytes8 toyAcceptConfScheme toyDowngradeMitm⟩

/-- Positive non-vacuity witness for `ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled`:
discharges all hypotheses including `hDecoupled` on `toyDecoupledScheme` in the non-trivial regime
`2⁻⁶⁴ < 1`. -/
theorem witness_ech_downgrade_modular_nonvacuous :
    (((2 : ℝ≥0) ^ 64)⁻¹ < 1) ∧
      Experiment.succProbability (echDowngradeExperiment toyDecoupledScheme toyDowngradeMitm) ≤
        Experiment.succProbability
          (echTranscriptCollisionExperiment toyDecoupledScheme
            (echDowngradeToCRHF toyDecoupledScheme toyDowngradeMitm)) +
        KeyDerivation.advantage (PMF.uniformOfFintype (ZMod 7)) (fun _ => ())
          toyDecoupledScheme.extract (PMF.uniformOfFintype (ZMod 7))
          (fun _ prk => ProbComp.eval
            (echDowngradeToExtractKDF toyDecoupledScheme 0 toyDowngradeMitm prk)) +
        PRF.advantage toyDecoupledScheme.expandConf
          (echDowngradeToExpandPRF toyDecoupledScheme 0 toyDowngradeMitm) +
        ((2 : ℝ≥0) ^ 64)⁻¹ :=
  ⟨by norm_num,
    ech_downgrade_modular_adv_le_fixedBytes8_of_decoupled toyDecoupledScheme 0 (fun _ _ _ => rfl)
      toyDowngradeMitm⟩

/-- Negative witness (`hDecoupled` falsity): any `r`-embedded `ClientHelloInner` scheme such as
`toyAcceptConfScheme` violates the decoupled-transcript hypothesis `hDecoupled`. -/
theorem not_decoupled_toyAcceptConfScheme :
    ¬ (∀ r₁ r₂ inner,
      toyAcceptConfScheme.encodeInner r₁ inner = toyAcceptConfScheme.encodeInner r₂ inner) := by
  intro h
  exact absurd (h 0 1 0) (by decide)

/-- Concrete `Byte`-indexed `r`-embedded `ECHAcceptConfScheme` with `FixedBytes 8` tags and
`Decoder.byte` for scoped HPKE composition. -/
private def toyByteAcceptConfScheme :
    ECHAcceptConfScheme Byte Byte Byte Byte Byte (FixedBytes 8) where
  hash bs := bs.foldl (fun a b => ⟨(a.val + b.val) % 256, Nat.mod_lt _ (by decide)⟩) 0
  extract r := r
  expandConf k d := fun i => ⟨(k.val + d.val + i.val) % 256, Nat.mod_lt _ (by decide)⟩
  encodeInner r inner := [r, inner]
  encodeZeroedSH sh := [sh]
  encodeInner_lt _ _ := by simp
  encodeZeroedSH_lt _ := by simp
  encodeZeroedSH_injective := by
    intro a b h
    exact List.head_eq_of_cons_eq h

private def toyFullDowngradeMitm : ECHFullDowngradeMitm Byte Byte (FixedBytes 8) Unit where
  phase1 _ := pure (0, [], [])
  phase2 _ _ _ := pure (0, ())
  phase3 _ shS := pure ⟨1, shS.tailTag⟩

/-- Non-vacuity witness for the scoped HPKE + `accept_confirmation` composition
`ech_fullDowngrade_hpke_adv_le` over `ZMod 7` `DHKEM` and `FixedBytes 8` confirmation tags
(`2⁻⁶⁴ < 1`). -/
theorem witness_ech_fullDowngrade_hpke_nonvacuous :
    let E := testDHKEM.toWordKEM
    let ks := testSuite.toWordKeySchedule .modeBase
    let aead := testSuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let encInnerBits (r inner : Byte) : List Bool := bytesToBitsBE [r, inner]
    let B := echFullDowngradeToHpkeAdv testEchInfoOf toyByteAcceptConfScheme encInnerBits
      Decoder.byte Decoder.byte toyFullDowngradeMitm
    let M' := echFullDowngradeToMitm E ks aead testEchInfoOf encInnerBits toyFullDowngradeMitm
    (((2 : ℝ≥0) ^ 64)⁻¹ < 1) ∧
      Experiment.succProbability
          (echFullDowngradeExperiment E ks aead testEchInfoOf toyByteAcceptConfScheme
            encInnerBits toyFullDowngradeMitm) ≤
        2 * Experiment.advantage
            (kemIndCcaExperiment E sampleSS
              (hpkeBaseKemRed ks aead echEqualLengthValid 16 B) false)
            (kemIndCcaExperiment E sampleSS
              (hpkeBaseKemRed ks aead echEqualLengthValid 16 B) true) +
        2 * Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead echEqualLengthValid 49 B) false)
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead echEqualLengthValid 49 B) true) +
        Experiment.advantage
            (aeadIndCcaExperiment aead sampleKN echEqualLengthValid
              (hpkeBaseAeadRed E ks sampleKN aead 0 B) false)
            (aeadIndCcaExperiment aead sampleKN echEqualLengthValid
              (hpkeBaseAeadRed E ks sampleKN aead 0 B) true) +
        PRF.advantage toyByteAcceptConfScheme.confirmPRF
          (echDowngradeToConfirmPRF M') +
        ((2 : ℝ≥0) ^ 64)⁻¹ := by
  refine ⟨by norm_num, ?_⟩
  simpa only [card_fixedBytes8_inv] using
    ech_fullDowngrade_hpke_adv_le testDHKEM.toWordKEM (dhkemToWordKEM_correct testDHKEM (by decide))
      (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
      (testSuite.toWordKeySchedule .modeBase) testSuite.toWordAEAD
      testEchInfoOf toyByteAcceptConfScheme
      (fun r inner => bytesToBitsBE [r, inner])
      (fun _ _ _ => by simp [length_bytesToBitsBE])
      (ssLen := 16) (knCap := 49) (pad := 0)
      (fun sk c ss h => by
        simpa [testDHKEM] using (dhkemToWordKEM_decaps_length testDHKEM sk c ss h).le)
      (fun ss info => by
        simpa [testSuite] using toWordKeySchedule_length_le testSuite .modeBase ss info)
      (fun kn hkn => by supp_cases hkn; decide)
      testSuite_toWordAEAD_ptLen
      Decoder.byte Decoder.byte toyFullDowngradeMitm

/-! ## 4. Uniform Growing-Parameter Positive & Negative Witnesses -/

private def growingWordMitm : ECHWordDowngradeMitm where
  phase1 n pub := pure (List.replicate n false, List.replicate n false, pub)
  phase2 n _ shS := pure ⟨true :: List.replicate (n - 1) false, shS.tailTag⟩

/-- Positive growing-parameter witness: `growingWordMitm` reads `(1^n, pub)` and `shS.tailTag`
uniformly across all `n`, satisfies `ECHWordDowngradeMitm.IsPPT`, and yields uniform `encUnary`
PPT / oracle-PPT reductions with explicit `IsQueryBounded 2` budgets under a length-`hk.length`
hash function matching `digestLen = id`. -/
theorem witness_echWordDowngrade_uniform_ppt :
    let H : List Bool → List Bool → List Bool := fun hk m => List.take hk.length (m ++ hk)
    (∀ hk m, (H hk m).length = hk.length) ∧
      growingWordMitm.IsPPT ∧
      IsOraclePPT encBool (echWordConfirmDowngradeToPRF H growingWordMitm) ∧
      (∀ n aux, (echWordConfirmDowngradeToPRF H growingWordMitm n aux).IsQueryBounded 2) ∧
      IsPPT (encProd encBits encBits)
        (echWordKeyedToCRHF H (fun _ q => q) growingWordMitm) ∧
      KeyDerivation.Distinguisher.IsPPT encUnit encBits
        (echWordKeyedToExtractKDF H (fun _ q => q) growingWordMitm) ∧
      IsOraclePPT encBool
        (echWordKeyedToExpandPRF H id growingWordMitm) ∧
      (∀ n aux,
        (echWordKeyedToExpandPRF H id growingWordMitm n aux).IsQueryBounded 2) := by
  have hM : growingWordMitm.IsPPT := by
    refine ⟨?_, ?_⟩
    · unfold growingWordMitm
      realize_ppt
    · unfold growingWordMitm
      realize_ppt
  have hH : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.take p.1.length (p.2 ++ p.1))
      (encProd encBits encBits) encBits := by
    realize_ppt
  exact ⟨fun hk m => by simp, hM,
    isOraclePPT_echWordConfirmDowngradeToPRF hH hM,
    isQueryBounded_echWordConfirmDowngradeToPRF (fun hk m => List.take hk.length (m ++ hk))
      growingWordMitm,
    isPPT_echWordKeyedToCRHF hH (by realize_ppt) hM,
    isPPT_echWordKeyedToExtractKDF hH (by realize_ppt) hM,
    isOraclePPT_echWordKeyedToExpandPRF hH ComputableInPolyTime.id' hM,
    isQueryBounded_echWordKeyedToExpandPRF (fun hk m => List.take hk.length (m ++ hk)) id
      growingWordMitm⟩

/-- Negative witness for `echWordConfirmDowngradeGame`: in the non-degenerate growing-tag regime
(`tagLen = id`, matching `hTagNeg`), a query-independent constant-tag `confirmPRF` lets the
uniform strict-PPT adversary `growingWordMitm` (replaying `shS.tailTag`) win at every positive
security parameter `n + 1` with exact probability `1`, isolating `hPRF`. -/
theorem echWordConfirmDowngradeGame_constTag_succProbability_eq_one (n : ℕ) :
    Experiment.succProbability
      (echWordConfirmDowngradeGame id id (fun k _ => List.replicate k.length false)
        growingWordMitm (n + 1)) = 1 := by
  have hne : true :: List.replicate n false ≠ List.replicate (n + 1) false := by
    simp [List.replicate_succ]
  simp [Experiment.succProbability, echWordConfirmDowngradeGame, growingWordMitm, hne,
    Game.succProbability]

/-- Negative witness for `echWordKeyedDowngradeGame`: in the growing-digest/growing-tag regime
(`digestLen = id`), a constant-output keyed hash `H hk _ = 0^|hk|` lets the uniform strict-PPT
adversary `growingWordMitm` (replaying `shS.tailTag`) win for arbitrary `extract` and `expandConf`
at every positive security parameter `n + 1` with exact probability `1`, isolating `hCR`. -/
theorem echWordKeyedDowngradeGame_constHash_succProbability_eq_one
    (extract : List Bool → List Bool)
    (expandConf : List Bool → List Bool → List Bool) (n : ℕ) :
    Experiment.succProbability
      (echWordKeyedDowngradeGame (fun hk _ => List.replicate hk.length false)
        extract expandConf growingWordMitm (n + 1)) = 1 := by
  have hne : true :: List.replicate n false ≠ List.replicate (n + 1) false := by
    simp [List.replicate_succ]
  simp [Experiment.succProbability, echWordKeyedDowngradeGame, growingWordMitm, hne,
    PMF.bind_const, Game.succProbability]

end ConcreteNonVacuity

end CslibFrontierTests.Crypto.TLSECH
