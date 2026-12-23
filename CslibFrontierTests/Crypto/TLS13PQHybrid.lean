/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Primitives.ByteString.Bits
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
   `encodeServerKeyShare`/`decodeServerKeyShare` round-trips and wrong-length rejection, and
   `combineSharedSecret` PQ-first (`X25519MLKEM768`) vs Trad-first (`SecP256r1MLKEM768`) ordering.
2. **L1 SHA-256 TLS 1.3 hybrid key-schedule vectors**: exact RFC 8448 empty-transcript hash,
   early secret, and derived early secret, `tls13ExpandLabelSHA256` boundary checks (`L = 0` and
   `L = 8160` vs over-limit `L = 8161` and `L = 8224`), `tls13HybridKeyScheduleSHA256` rejection
   on 256-byte transcript hashes, plus full 10-secret `tls13HybridKeyScheduleSHA256` vectors for
   both `X25519MLKEM768` and `SecP256r1MLKEM768`, together with 1-bit tamper checks on `ssPQ`,
   `ssTrad`, `thHs`, and `thAp`.
3. **L1 `CertificateVerify` role separation and custom identity-bound contexts**: RFC 8446 §4.4.3
   `roleCertVerifyInput` server compatibility and client/server separation, plus library-defined
   custom `encodeRoleBoundContext` and `encodeExternalPskContext` anti-reflection checks.
4. **L2 Selfie counterexample & anti-reflection non-vacuity**: concrete `ZMod 16` scheme
   witnessing `selfieAttack_succeeds_prob_one = 1`, `selfieAttack_keySeparation_adv_eq = 15 / 16`,
   `selfieAttack_keySeparation_adv_ge_half`, distinct-transcript `fkS ≠ fkC` separation,
   `roleBoundPSK_selfieReflection_prob_zero_of_injOn = 0`, and `roleBoundPSK_selfie_prob_le`, plus
   a `SelfieEncCtx` strict-PPT / strict oracle-PPT certificate instantiation.
5. **L3 Active `ZMod 7` hybrid KEX & uniform word-level non-vacuity**: odd-prime `ZMod 7`
   `TLS13HybridScheme` + `TLS13HybridEncCtx` (with `ProbComp.sampleModNat`, `isPPTOn_sampleModNat`,
   and `closeTo_uniform_sampleModNat`) instantiating `tls13Hybrid_honest_agreement`,
   `tls13Hybrid_fs_adv_le_min`, `tls13Hybrid_transcriptBinding_adv_le_min`, and strict-PPT
   certificates, plus a word-level non-vacuity check for `Asymptotic.lean`.
6. **L4 Growing-parameter `schnorrGroups` uniform TLS 1.3 and Noise XX efficiency & boundary
   witnesses**: instantiates `TLS13EncCtx`, `NoiseXXEncCtx`,
   `PrimeOrderGroupFamily.familySampleExp`, `isPPT_tls13ToDDH`, `isPPTOn_tls13ToHsExtractKDF`,
   `isPPT_noiseXXFSToDDH`, and `isOraclePPTOn_noiseXXFSToEsPRF` with zero
   `ComputableInPolyTime.of_finite`, plus constant-group `¬ schnorrGroups.DDH` refutation and exact
   `1 / 2` distinguishing attacks on degenerate TLS 1.3 and Noise XX schemes.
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

/-- Exact `encodeKeyShareEntry` header framing (`0x11EC ‖ uint16 4 ‖ payload`). -/
theorem rfc10024_keyShareEntry_framing :
    encodeKeyShareEntry .x25519MLKEM768 [0xDE, 0xAD, 0xBE, 0xEF] =
      some [0x11, 0xEC, 0x00, 0x04, 0xDE, 0xAD, 0xBE, 0xEF] := by
  decide +kernel

/-! ## 2. L1 RFC 8446 / RFC 9954 / RFC 10024 SHA-256 Hybrid Key-Schedule Vectors -/

theorem rfc8446_hkdfLabel_derived :
    encodeHkdfLabel 32 (asciiBytes "derived") [] =
      some [0x00, 0x20, 0x0d, 0x74, 0x6c, 0x73, 0x31, 0x33, 0x20,
        0x64, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64, 0x00] := by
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

private def vecX25519SFK : List Byte :=
  [0x17, 0x04, 0x7e, 0x2e, 0xab, 0x1e, 0x5e, 0xc3,
   0x0d, 0xa0, 0xe2, 0x25, 0xbd, 0xae, 0x1b, 0xd3,
   0xb5, 0x5e, 0xde, 0x2c, 0x7b, 0xcb, 0xe8, 0x45,
   0xc2, 0x61, 0x75, 0xdb, 0x88, 0xe3, 0x98, 0x6f]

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

/-- Exact RFC 8448 §3 early and derived-early secrets plus `X25519MLKEM768` (`ss_PQ ‖ ss_T`)
handshake secret, server finished key, and application traffic secrets verified in the kernel. -/
theorem tls13HybridKeySchedule_x25519_vectors :
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad vecThHs vecThAp).map
        (fun ks => [ks.earlySecret, ks.derivedEarly, ks.handshakeSecret,
          ks.serverFinishedKey, ks.clientAppTrafficSecret, ks.serverAppTrafficSecret]) =
      some [vecEarlySecret, vecDerivedEarly, vecX25519HS, vecX25519SFK, vecX25519CATS,
        vecX25519SATS] := by
  decide +kernel

/-- Exact `SecP256r1MLKEM768` (`ss_T ‖ ss_PQ`) handshake secret and application traffic secrets
verified in the Lean kernel (distinct from PQ-first `X25519MLKEM768`). -/
theorem tls13HybridKeySchedule_p256_vectors :
    (tls13HybridKeyScheduleSHA256 .secP256r1MLKEM768 [] vecSsPQ vecSsTrad vecThHs vecThAp).map
        (fun ks => (ks.handshakeSecret, ks.clientAppTrafficSecret,
          ks.serverAppTrafficSecret)) =
      some (vecP256HS, vecP256CATS, vecP256SATS) ∧
    vecP256HS ≠ vecX25519HS := by
  decide +kernel

/-- Tamper sensitivity checks: flipping 1 bit in `ssPQ`, `ssTrad`, `thHs`, or `thAp` changes the
derived `X25519MLKEM768` secrets (verified in the Lean kernel). -/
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
        (fun ks => ks.serverFinishedKey != vecX25519SFK) = some true ∧
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] vecSsPQ vecSsTrad vecThHs thAp').map
        (fun ks => ks.clientAppTrafficSecret != vecX25519CATS) = some true := by
  decide +kernel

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
transcripts, acceptance probability `= 0`) on one concrete `ZMod 16` `PSKHandshakeScheme`. -/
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
        (selfieReflectionMitm false)) = 0 :=
  ⟨selfieZMod16Scheme.selfieAttack_succeeds_prob_one false true,
   selfieZMod16Scheme.selfieAttack_keySeparation_adv_eq false true,
   selfieZMod16Scheme.selfieAttack_keySeparation_adv_ge_half false true (by decide),
   by decide +kernel,
   selfieZMod16Scheme.roleBoundPSK_selfieReflection_prob_zero_of_injOn (by decide)
     selfieInjHash_injOn selfieZMod16_tag_injective⟩

private def selfieBoolScheme : PSKHandshakeScheme Bool Bool Bool Bool where
  group := .x25519MLKEM768
  deriveFinKey k d := xor k d
  deriveAppKey k d := xor k d
  mac fk d := xor fk d
  hash bs := bs.isEmpty
  wire := boolPSKWire

private def selfieBoolOracleCodec : OracleCodec Unit Bool fun _ => Bool where
  encodeQuery b := ((), [b])
  decodeQuery req := match req.2 with | [b] => some b | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ b
    cases w with
    | nil => simp
    | cons h t => cases t <;> simp [eq_comm]
  encodeReply _ := ⟨fun b => [b], fun _ _ h => (List.cons.inj h).1⟩

private instance : Finite (PSKClientHello Bool) :=
  Finite.of_injective PSKClientHello.clientRandom fun a b h => by cases a; cases b; simpa using h

private instance : Finite (PSKServerHello Bool) :=
  Finite.of_injective PSKServerHello.serverRandom fun a b h => by cases a; cases b; simpa using h

private def selfieBoolCtx : SelfieEncCtx selfieBoolScheme Unit where
  encId := encBool
  encR := encBool
  encK := encBool
  encD := encBool
  encSt₁ := encUnit
  hUnifR := isPPTOn_uniform_bool encUnit
  hUnifK := isPPTOn_uniform_bool encUnit
  hDeriveFinKey := ComputableInPolyTime.of_finite _
  hMac := ComputableInPolyTime.of_finite _
  hHash :=
    ComputableInDegree.computableInPolyTime
      (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))
  hEncodeBound := ComputableInPolyTime.of_finite _

/-- Non-vacuity witness for `SelfieEncCtx` and all 4 Selfie anti-reflection PPT / oracle-PPT
certificates, including the left-inverse oracle reply round-trip for `selfieBoolOracleCodec`. -/
theorem selfie_efficiency_nonvacuity :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => selfieBoolScheme.selfieToCRHF false true (selfieReflectionMitm false)) ∧
    (∀ q r, (selfieBoolOracleCodec.encodeReply q r).headD false = r) ∧
    selfieBoolOracleCodec.adapt
      (selfieBoolOracleCodec.toWord (fun _ => 1) (fun _ w => w.headD false)
        (selfieBoolScheme.selfieToFkPRF false true (selfieReflectionMitm false))) =
      selfieBoolScheme.selfieToFkPRF false true (selfieReflectionMitm false) ∧
    IsOraclePPTOn encUnit encBool
      (fun _ => selfieBoolOracleCodec.toWord (fun _ => 1) (fun _ w => w.headD false)
        (selfieBoolScheme.selfieToFkPRF false true (selfieReflectionMitm false))) ∧
    IsPPTOn encUnit (encProd encBool selfieBoolCtx.encMS)
      (fun _ => selfieBoolScheme.selfieToMACChoose false true (selfieReflectionMitm false)) ∧
    IsPPTOn (encProd selfieBoolCtx.encMS encBool) (encProd encBool encBool)
      (fun (st, fin) => PSKHandshakeScheme.selfieToMACGuess st fin) := by
  have hP1 := isPPTOn_selfieReflectionMitm_phase1 selfieBoolCtx false
  have hP2 := isPPTOn_selfieReflectionMitm_phase2 selfieBoolCtx false
  have _hBound := selfieBoolScheme.roleBoundPSK_selfie_prob_le (by decide : true ≠ false)
    (selfieReflectionMitm false)
  have hEncQ : ComputableInPolyTime selfieBoolOracleCodec.encodeQuery encBool
      (encProd encUnit encBits) := ComputableInPolyTime.of_finite _
  have hDecK : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    ComputableInDegree.computableInPolyTime
      (ListEncoding.headD (enc₁ := encBool) (enc := encBits) false)
  exact ⟨isPPTOn_selfieToCRHF selfieBoolCtx false true _ hP1 hP2,
    fun _ _ => rfl,
    selfieBoolOracleCodec.adapt_toWord (fun _ _ => le_rfl) (fun _ _ => rfl) _,
    isOraclePPTOn_selfieToFkPRF selfieBoolCtx false true _ hP1 hP2 encUnit
      selfieBoolOracleCodec hEncQ _ hDecK 1,
    isPPTOn_selfieToMACChoose selfieBoolCtx false true _ hP1 hP2,
    isPPTOn_selfieToMACGuess selfieBoolCtx⟩

/-! ## 5. L3 Odd-Prime `ZMod 7` Hybrid KEX & Efficiency Non-Vacuity Witness -/

private abbrev encZMod7 : ZMod 7 ↪ List Bool :=
  encFinEnum (Fin 7)

private noncomputable def zmod7SampleExp (w : ℕ) : ProbComp (ZMod 7) :=
  (Nat.cast : ℕ → ZMod 7) <$> ProbComp.sampleModNat w 7

private theorem computable_natCast_zmod7 :
    ComputableInPolyTime (Nat.cast : ℕ → ZMod 7) encNat encZMod7 := by
  have hmod : ComputableInPolyTime (fun x : ℕ => x % 7) encNat encNat := by realize_ppt
  have hunary : ComputableInPolyTime (fun x : ℕ => x % 7) encNat encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hmod (.const 6) (fun x => by omega)
  exact ((ComputableInPolyTime.unary_finMod (by decide : 0 < 7) encZMod7).comp
    hunary).of_enc_eq fun x => congrArg encZMod7 <| Fin.ext <| by
      change ZMod.val (x : ZMod 7) = (x % 7) % 7
      rw [ZMod.val_natCast, Nat.mod_mod]

private theorem isPPTOn_zmod7SampleExp (w : ℕ) :
    IsPPTOn encUnit encZMod7 (fun _ => zmod7SampleExp w) :=
  (isPPTOn_sampleModNat (input := encUnit) (width := fun _ => w) (modulus := fun _ => 7)
    (.const w) (.const 7)).map computable_natCast_zmod7

private theorem closeTo_zmod7SampleExp (w : ℕ) :
    CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval (zmod7SampleExp w))
      (((7 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) := by
  simpa only [zmod7SampleExp, ProbComp.eval_map,
    ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    Nat.cast_ofNat] using closeTo_uniform_sampleModNat w 7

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

private instance : Finite (HybridClientHello Bool (ZMod 7) Bool) :=
  Finite.of_injective (fun c => (c.clientRandom, c.pqPK, c.tradShare)) fun a b h => by
    cases a; cases b; simpa using h

private instance : Finite (HybridServerHello Bool (ZMod 7) Bool) :=
  Finite.of_injective (fun s => (s.serverRandom, s.pqCT, s.tradShare)) fun a b h => by
    cases a; cases b; simpa using h

private instance : Finite (HybridCVTranscript Bool Bool (ZMod 7) Bool Unit) :=
  Finite.of_injective (fun t => (t.ch, t.sh)) fun a b h => by
    cases a; cases b; simpa using h

private instance : Finite (HybridFinTranscript Bool Bool (ZMod 7) Bool Unit Bool) :=
  Finite.of_injective (fun t => (t.cv, t.certVerify)) fun a b h => by
    cases a; cases b; simpa using h

private instance : Finite (HybridFullTranscript Bool Bool (ZMod 7) Bool Unit Bool Bool) :=
  Finite.of_injective (fun t => (t.fin, t.finished)) fun a b h => by
    cases a; cases b; simpa using h

private def hybridZMod7Ctx (w : ℕ) :
    TLS13HybridEncCtx hybridZMod7Scheme (zmod7SampleExp w) Unit Unit where
  encPQPK := encBool
  encPQSK := encBool
  encPQCT := encBool
  encPQSS := encBool
  encG := encZMod7
  encExp := encZMod7
  encR := encBool
  encAux := encUnit
  encK := encBool
  encD := encBool
  encPK := encUnit
  encSK := encUnit
  encSig := encBool
  encSt₁ := encUnit
  encSt₂ := encUnit
  hSampleExp := isPPTOn_zmod7SampleExp w
  hUnifR := isPPTOn_uniform_bool encUnit
  hUnifK := isPPTOn_uniform_bool encUnit
  hPQKeyGen := by
    change IsPPTOn encUnit (encProd encBool encBool)
      (fun _ => do let b ← $ᵗ Bool; return (b, b))
    have := isPPTOn_uniform_bool encUnit
    realize_ppt
  hPQEncaps := by
    change IsPPTOn encBool (encProd encBool encBool)
      (fun pk => do let s ← $ᵗ Bool; return (xor pk s, s))
    have := isPPTOn_uniform_bool encBool
    realize_ppt
  hMulExp := ComputableInPolyTime.of_finite _
  hSmul2 := ComputableInPolyTime.of_finite _
  hExtractHybrid := ComputableInPolyTime.of_finite _
  hExtractZero := ComputableInPolyTime.of_finite _
  hDeriveFinishedKey := ComputableInPolyTime.of_finite _
  hExpand := ComputableInPolyTime.of_finite _
  hHsHash := ComputableInPolyTime.of_finite _
  hCVSignMsg := ComputableInPolyTime.of_finite _
  hFinHash := ComputableInPolyTime.of_finite _
  hApHash := ComputableInPolyTime.of_finite _
  hEncodeCV := ComputableInPolyTime.of_finite _
  hEncodeFin := ComputableInPolyTime.of_finite _
  hMac := ComputableInPolyTime.of_finite _
  hSigKeyGen := by
    change IsPPTOn encUnit (encProd encUnit encUnit) (fun _ => pure ((), ()))
    realize_ppt
  hSigSign := by
    have _ : ComputableInPolyTime (List.isEmpty (α := Byte)) encByteList encBool :=
      ComputableInDegree.computableInPolyTime
        (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))
    realize_ppt [hybridZMod7Scheme]
  hSigVerify := by
    have _ : ComputableInPolyTime (List.isEmpty (α := Byte)) encByteList encBool :=
      ComputableInDegree.computableInPolyTime
        (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))
    realize_ppt [hybridZMod7Scheme]

private def trivialHybridFSAdv :
    TLS13HybridScheme.HybridFSAdversary Bool Bool (ZMod 7) Bool Unit Bool Bool Unit Unit Unit
      Unit where
  phase1 _ ch := pure (ch, ())
  phase2 _ fl := pure (fl, ())
  phase3 _ _ _ := pure false

/-- Non-vacuity witness on odd-prime `ZMod 7`: jointly satisfies `pqKEM.Correct`, generator
bijectivity, fair-coin `sampleModNat` `CloseTo`, active forward-secrecy and transcript-binding
best-of-both-worlds bounds, and strict-PPT efficiency certificates. -/
theorem hybrid_zmod7_nonvacuity (w : ℕ) :
    (∀ out ∈ (ProbComp.eval hybridZMod7Scheme.honestRun).support,
      out.clientOutput = some (out.serverTranscript, out.serverKeys)) ∧
    IsPPTOn (hybridZMod7Ctx w).encPQChal encBool
      (hybridZMod7Scheme.hybridToPQKEM (zmod7SampleExp w) trivialHybridFSAdv.toHybridMitm
        (hybridZMod7Scheme.hybridFSCont trivialHybridFSAdv)) ∧
    IsPPTOn (encDDHTriple (hybridZMod7Ctx w).encG) encBool
      (fun (X, Y, Z) => hybridZMod7Scheme.hybridToDDH trivialHybridFSAdv.toHybridMitm
        (hybridZMod7Scheme.hybridFSCont trivialHybridFSAdv) X Y Z) := by
  have hg : Function.Bijective fun c : ZMod 7 => c • hybridZMod7Scheme.g := by
    simp [hybridZMod7Scheme]
  have _hFS := hybridZMod7Scheme.tls13Hybrid_fs_adv_le_min boolPQKEM_correct hg
    (zmod7SampleExp w) (closeTo_zmod7SampleExp w) trivialHybridFSAdv
  have _hBind := hybridZMod7Scheme.tls13Hybrid_transcriptBinding_adv_le_min boolPQKEM_correct hg
    (zmod7SampleExp w) (closeTo_zmod7SampleExp w) trivialHybridFSAdv.toHybridMitm
  have hP1 : IsPPTOn (encProd (hybridZMod7Ctx w).encPK (hybridZMod7Ctx w).encCH)
      (encProd (hybridZMod7Ctx w).encCH (hybridZMod7Ctx w).encSt₁)
      (fun (pk, ch) => trivialHybridFSAdv.phase1 pk ch) := by
    unfold trivialHybridFSAdv; realize_ppt
  have hP2 : IsPPTOn (encProd (hybridZMod7Ctx w).encSt₁ (hybridZMod7Ctx w).encFl)
      (encProd (hybridZMod7Ctx w).encFl (hybridZMod7Ctx w).encSt₂)
      (fun (st₁, fl) => trivialHybridFSAdv.phase2 st₁ fl) := by
    unfold trivialHybridFSAdv; realize_ppt
  have hP3 : IsPPTOn (hybridZMod7Ctx w).encFSPhase3In encBool
      (fun (st₂, sk, out) => trivialHybridFSAdv.phase3 st₂ sk out) := by
    unfold trivialHybridFSAdv; realize_ppt
  have hCont := isPPTOn_hybridFSCont (hybridZMod7Ctx w) trivialHybridFSAdv hP3
  have hSigCorr : hybridZMod7Scheme.SigCorrect := by
    rintro ⟨pk, sk⟩ _ m σ hσ
    simp only [hybridZMod7Scheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
    simp [hybridZMod7Scheme, hσ]
  exact ⟨hybridZMod7Scheme.tls13Hybrid_honest_agreement hSigCorr boolPQKEM_correct,
    isPPTOn_hybridToPQKEM (hybridZMod7Ctx w) trivialHybridFSAdv.toHybridMitm hP1 hP2 _ hCont,
    isPPTOn_hybridToDDH (hybridZMod7Ctx w) trivialHybridFSAdv.toHybridMitm hP1 hP2 _ hCont⟩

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
  phase2 _ fl := pure ({ fl with ee := !fl.ee }, ())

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
      PMF.bind_bind, PMF.pure_bind, Bool.not_false, Bool.true_and, decide_true, ↓reduceIte]
    have hne : ∀ (rC rS : Bool) (b s : Bool) (x y : ZMod 7),
        decide ((⟨⟨⟨⟨rC, b, x • (1 : ZMod 7)⟩, ⟨rS, b ^^ s, y • (1 : ZMod 7)⟩, true, false⟩,
            false⟩, false⟩ : HybridFullTranscript Bool Bool (ZMod 7) Bool Bool Bool Bool) ≠
          ⟨⟨⟨⟨rC, b, x • (1 : ZMod 7)⟩, ⟨rS, b ^^ s, y • (1 : ZMod 7)⟩, false, false⟩,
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
  phase2 _ fl := pure (fl, ())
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
      Bool.true_and, decide_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      PMF.bind_const]
  have hIdeal : ProbComp.eval
      (brokenAuthHybridScheme.tls13HybridFSExperiment checkFirstKeyFalseAdv true) =
      (PMF.uniformOfFintype Bool).bind fun kc => PMF.pure (decide (kc = false)) := by
    simp only [TLS13HybridScheme.tls13HybridFSExperiment, TLS13HybridScheme.serverRespond,
      TLS13HybridScheme.clientFinish, TLS13HybridScheme.clientInit,
      TLS13HybridScheme.deriveKeySchedule, brokenAuthHybridScheme, boolPQKEM,
      checkFirstKeyFalseAdv, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, Bool.true_and, decide_true, ↓reduceIte, Option.map_some,
      Option.some.injEq, PMF.bind_const]
  rw [Experiment.advantage, hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hSucc : Game.succProbability
      ((PMF.uniformOfFintype Bool).bind fun kc => PMF.pure (decide (kc = false))) = 1 / 2 := by
    simp [Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      Fintype.card_bool]
    rfl
  rw [hSucc]
  exact tsub_eq_of_eq_add (by norm_num)

private def brokenConstExpand (_ _ : List Bool) : List Bool := [false]

private def targetBrokenChallenge : List Bool :=
  encHybridWordChallenge ⟨⟨[], [], [], []⟩, [false], [false]⟩

private def brokenWordDist : Distinguisher :=
  fun _ w => pure (decide (w = targetBrokenChallenge))

/-- Negative witness for `tls13HybridWordRealGame` and `tls13HybridWordIdealGame`: a constant-zero
`expand` is distinguished from uniform 1-bit traffic secrets with exact advantage `3 / 4 > 0`. -/
theorem tls13HybridWord_brokenExpand_adv_pos (n : ℕ) :
    (0 : ℝ≥0) < Game.advantage
      (ProbComp.eval (tls13HybridWordRealGame sampleLenKEMKG sampleLenKEMEnc
        sampleLenKEMKG sampleLenKEMEnc zeroTranscriptHash leftProjWord brokenConstExpand
        brokenWordDist n))
      (ProbComp.eval (tls13HybridWordIdealGame sampleLenKEMKG sampleLenKEMEnc
        sampleLenKEMKG sampleLenKEMEnc (fun _ => 1) brokenWordDist n)) := by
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
  rw [hSucc, show (1 : ℝ≥0) - 1 / 4 = 3 / 4 from tsub_eq_of_eq_add (by norm_num)]
  norm_num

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

end SchnorrHandshakeWitness

end CslibFrontierTests.Crypto.TLS13PQHybrid
