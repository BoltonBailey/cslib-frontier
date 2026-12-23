/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Asymptotic
import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Efficiency
import CslibFrontier.Tactic.RealizePPT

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
   early secret, and derived early secret, `tls13ExpandLabelSHA256` boundary checks (`L = 0` vs
   `L = 255 * 32 + 1 = 8161`), plus full 10-secret `tls13HybridKeyScheduleSHA256` vectors for both
   `X25519MLKEM768` and `SecP256r1MLKEM768`, together with 1-bit tamper checks on `ssPQ`, `ssTrad`,
   `thHs`, and `thAp`.
3. **L1 RFC 9846 role & identity-bound contexts**: `roleCertVerifyInput` server compatibility and
   client/server separation, plus `encodeRoleBoundContext` and `encodeExternalPskContext`
   anti-reflection checks.
4. **L2 Selfie counterexample & anti-reflection non-vacuity**: concrete `ZMod 16` scheme
   witnessing `selfieAttack_succeeds_prob_one = 1`, `selfieAttack_keySeparation_adv_eq = 15 / 16`,
   `selfieAttack_keySeparation_adv_ge_half`, `roleBoundPSK_selfieReflection_prob_zero_of_injOn = 0`,
   and `roleBoundPSK_selfie_prob_le`, plus a `SelfieEncCtx` strict-PPT certificate instantiation.
5. **L3 Active `ZMod 7` hybrid KEX & uniform word-level non-vacuity**: odd-prime `ZMod 7`
   `TLS13HybridScheme` + `TLS13HybridEncCtx` (with `ProbComp.sampleModNat`, `isPPTOn_sampleModNat`,
   and `closeTo_uniform_sampleModNat`) instantiating `tls13Hybrid_honest_agreement`,
   `tls13Hybrid_fs_adv_le_min`, `tls13Hybrid_transcriptBinding_adv_le_min`, and strict-PPT
   certificates, plus a word-level non-vacuity check for `Asymptotic.lean`.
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

/-- RFC 5869 §2.3 / RFC 8446 §7.1 boundary check: `tls13ExpandLabelSHA256` distinguishes
zero-length expansion (`L = 0`, returning `some []`) from over-limit expansion
(`L = 255 * 32 + 1 = 8161`, returning `none`). -/
theorem tls13ExpandLabelSHA256_boundary_vectors :
    tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash 0 = some [] ∧
    tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash (255 * 32 + 1) =
      none ∧
    tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash 0 ≠
      tls13ExpandLabelSHA256 vecEarlySecret (asciiBytes "derived") vecEmptyHash (255 * 32 + 1) := by
  decide +kernel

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

/-! ## 3. L1 RFC 9846 Role and Identity-Bound Context Checks (kernel-checked) -/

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
  deriveFinKey k := k
  deriveAppKey k d := k + d
  mac fk d := fk + d
  hash := selfieInjHash
  wire := boolPSKWire

private theorem selfieInjHash_injOn :
    Set.InjOn selfieZMod16Scheme.hash (boolPSKWire.boundTranscripts .x25519MLKEM768) := by
  rintro b₁ ⟨c₁, s₁, ⟨rC₁⟩, ⟨rS₁⟩, rfl⟩ b₂ ⟨c₂, s₂, ⟨rC₂⟩, ⟨rS₂⟩, rfl⟩ heq
  cases c₁ <;> cases s₁ <;> cases rC₁ <;> cases rS₁ <;>
    cases c₂ <;> cases s₂ <;> cases rC₂ <;> cases rS₂ <;>
    first | rfl | exact absurd heq (by decide)

/-- Non-vacuity witness for BOTH the Selfie reflection attack (`= 1`, key-separation advantage
`= 15 / 16 ≥ 1 / 2`) AND the RFC 9846 identity-bound fix (`= 0`, plus active reduction bound) on
one concrete `ZMod 16` `PSKHandshakeScheme`. -/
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
    Experiment.succProbability
      (selfieZMod16Scheme.selfieActiveExperiment true false true
        (selfieReflectionMitm false)) = 0 :=
  ⟨selfieZMod16Scheme.selfieAttack_succeeds_prob_one false true,
   selfieZMod16Scheme.selfieAttack_keySeparation_adv_eq false true,
   selfieZMod16Scheme.selfieAttack_keySeparation_adv_ge_half false true (by decide),
   selfieZMod16Scheme.roleBoundPSK_selfieReflection_prob_zero_of_injOn (by decide)
     selfieInjHash_injOn (fun fk => add_right_injective fk)⟩

private def selfieBoolScheme : PSKHandshakeScheme Bool Bool Bool Bool where
  group := .x25519MLKEM768
  deriveFinKey k := k
  deriveAppKey k d := xor k d
  mac fk d := xor fk d
  hash bs := bs.isEmpty
  wire := boolPSKWire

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

/-- Non-vacuity witness for `SelfieEncCtx` and all 4 Selfie anti-reflection PPT certificates. -/
theorem selfie_efficiency_nonvacuity :
    IsPPTOn encUnit (encProd encByteList encByteList)
      (fun _ => selfieBoolScheme.selfieToCRHF false true (selfieReflectionMitm false)) ∧
    IsPPTOn encBool encBool
      (selfieBoolScheme.selfieToFkKDF false true (selfieReflectionMitm false)) ∧
    IsPPTOn encUnit (encProd encBool selfieBoolCtx.encMS)
      (fun _ => selfieBoolScheme.selfieToMACChoose false (selfieReflectionMitm false)) ∧
    IsPPTOn (encProd selfieBoolCtx.encMS encBool) (encProd encBool encBool)
      (fun (st, fin) => selfieBoolScheme.selfieToMACGuess false true
        (selfieReflectionMitm false) st fin) := by
  have hP1 := isPPTOn_selfieReflectionMitm_phase1 selfieBoolCtx false
  have hP2 := isPPTOn_selfieReflectionMitm_phase2 selfieBoolCtx false
  have _hBound := selfieBoolScheme.roleBoundPSK_selfie_prob_le (by decide : true ≠ false)
    (selfieReflectionMitm false)
  exact ⟨isPPTOn_selfieToCRHF selfieBoolCtx false true _ hP1 hP2,
    isPPTOn_selfieToFkKDF selfieBoolCtx false true _ hP1 hP2,
    isPPTOn_selfieToMACChoose selfieBoolCtx false _ hP1,
    isPPTOn_selfieToMACGuess selfieBoolCtx false true _ hP2⟩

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

end CslibFrontierTests.Crypto.TLS13PQHybrid
