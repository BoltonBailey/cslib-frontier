/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PAKE.CPace.Framing
import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Spec

/-!
# Adversarial edge-case vectors: CPace framing, RFC 9497 OPRF wire format, and PQ-PAKE

Kernel-checked adversarial edge-case theorems for `CPace` framing, RFC 9497 OPRF/VOPRF/POPRF wire
transcripts, and CFRG PQ-PAKE (`PublicContext`, `RegistrationMsg`, `xorBytes`, `oquakeFinish`),
covering non-duplicated cases beyond `CPace/{Framing,Spec}.lean`, `RFC9497/WireFormat.lean`,
`PQPAKE/{Encoding,Spec}.lean`, and `Vectors/ProtocolsAndWire.lean`:

* CPace 3-to-4-byte LEB128 rollover (`2 ^ 21 - 1` vs. `2 ^ 21`) and truncated 3-byte continuation,
  `lvCat` concatenation-collision and arity separation, `transcriptIR` role-swap asymmetry vs.
  `transcriptOC` symmetry, and `generatorString` `zpadLen = 0` saturation and 1-bit tamper checks.
* RFC 9497 `compositeInput` 16-bit index boundary (`65535` vs. `65536`), `frameFields` /
  `finalizeInput` concatenation-collision and arity separation, cross-mode / cross-tag /
  cross-ciphersuite DST disjointness, cross-transcript disjointness, and `deriveKeyPairInput`
  counter/info tamper checks.
* PQ-PAKE `decodePublicContext` / `decodeRegistration` truncation and trailing-byte rejections,
  `encodePublicContext` concatenation-collision separation, `xorBytes` mismatched-length zip
  truncation, and `oquakeFinish` silent `fallbackKey` fallback on `decaps = none`.
-/

-- This test module exercises exported protocol-framing APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming

open Cslib.Crypto
open Cslib.Crypto.Protocols.PAKE.CPace
open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire
open Cslib.Crypto.Protocols.PAKE.PQPAKE

/-! ### CPace LEB128 3-to-4-byte rollover, `lvCat`, transcripts, and `generatorString` -/

/-- Exact 3-to-4-byte LEB128 rollover (`2 ^ 21 - 1` vs. `2 ^ 21`) and truncated 3-byte
continuation rejection (`[0xff, 0xff, 0x80]`). -/
theorem cpace_leb128_threeToFourByte_rollover_and_truncated :
    leb128Encode (2 ^ 21 - 1) = [0xff, 0xff, 0x7f] ∧
      leb128Encode (2 ^ 21) = [0x80, 0x80, 0x80, 0x01] ∧
      leb128Decode [0xff, 0xff, 0x80] = none := by
  decide

/-- `lvCat` defeats boundary-shift concatenation collisions (`("ab", "c")` vs. `("a", "bc")`),
empty-field reordering, and arity confusion (`[[], []]` vs. `[[]]`). -/
theorem cpace_lvCat_concat_collision_and_arity_defeated :
    lvCat [[0x61, 0x62], [0x63]] ≠ lvCat [[0x61], [0x62, 0x63]] ∧
      lvCat [[], [0x00]] ≠ lvCat [[0x00], []] ∧
      lvCat [[], []] ≠ lvCat [[]] := by
  decide

/-- CPace transcript role separation: symmetric `transcriptOC` is invariant under party swap,
whereas `transcriptIR` distinguishes swapped initiator/responder pairs and differs from
`transcriptOC`. -/
theorem cpace_transcript_roleSwap_vs_symmetry :
    let ya : List Byte := [0x01]
    let ada : List Byte := [0xaa]
    let yb : List Byte := [0x02]
    let adb : List Byte := [0xbb]
    transcriptOC ya ada yb adb = transcriptOC yb adb ya ada ∧
      transcriptIR ya ada yb adb ≠ transcriptIR yb adb ya ada ∧
      transcriptIR ya ada yb adb ≠ transcriptOC ya ada yb adb := by
  decide

/-- CPace `generatorString` saturates `zpadLen` to `0` when `DSI` and `PRS` exceed `sInBytes`,
fills exact first blocks when short, and separates 1-bit tampers in `PRS`, `CI`, or `sid`. -/
theorem cpace_generatorString_padding_saturation_and_tamper :
    let dsi : List Byte := [0x43, 0x50]
    let prs : List Byte := [0x70, 0x77]
    let ci : List Byte := [0x01]
    let sid : List Byte := [0x02]
    zpadLen dsi prs 2 = 0 ∧
      (lvCat [dsi, prs, zeroBytes (zpadLen dsi prs 16)]).length = 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi [0x70, 0x76] ci sid 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi prs [0x00] sid 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi prs ci [0x03] 16 := by
  decide

/-! ### RFC 9497 OPRF / VOPRF / POPRF wire boundaries and domain separation -/

/-- RFC 9497 `compositeInput` 16-bit index boundary: accepts `65535` and rejects `65536` with
`none`. -/
theorem oprf_compositeInput_u16_boundary :
    (compositeInput [0x01] 65535 [0x02] [0x03]).isSome = true ∧
      compositeInput [0x01] 65536 [0x02] [0x03] = none := by
  decide

/-- RFC 9497 2-byte length framing defeats boundary-shift concatenation collisions and arity
confusion in both `frameFields` and `finalizeInput`. -/
theorem oprf_frameFields_concat_collision_and_arity_defeated :
    frameFields [[0x61, 0x62], [0x63]] ≠ frameFields [[0x61], [0x62, 0x63]] ∧
      finalizeInput [0x61, 0x62] [0x63] ≠ finalizeInput [0x61] [0x62, 0x63] ∧
      frameFields [[], []] ≠ frameFields [[]] := by
  decide

/-- RFC 9497 domain-separation tags separate modes (`OPRF`, `VOPRF`, `POPRF`), tag kinds
(`HashToGroup`, `HashToScalar`, `DeriveKeyPair`, `Seed`), and ciphersuites (`P256-SHA256`,
`ristretto255-SHA512`, `decaf448-SHAKE256`). -/
theorem oprf_dst_crossMode_crossTag_crossSuite_disjoint :
    let p256 := Ciphersuite.p256Sha256.params.suiteIDBytes
    let r255 := Ciphersuite.ristretto255Sha512.params.suiteIDBytes
    let d448 := Ciphersuite.decaf448Shake256.params.suiteIDBytes
    dst .hashToGroup modeOPRF p256 ≠ dst .hashToGroup modeVOPRF p256 ∧
      dst .hashToGroup modeVOPRF p256 ≠ dst .hashToGroup modePOPRF p256 ∧
      dst .hashToGroup modeOPRF p256 ≠ dst .hashToScalar modeOPRF p256 ∧
      dst .deriveKeyPair modeOPRF p256 ≠ dst .seed modeOPRF p256 ∧
      dst .hashToGroup modeOPRF p256 ≠ dst .hashToGroup modeOPRF r255 ∧
      dst .hashToGroup modeOPRF r255 ≠ dst .hashToGroup modeOPRF d448 := by
  decide

/-- RFC 9497 cross-transcript disjointness: `finalizeInput` vs. `poprfFinalizeInput`,
`compositeInput` vs. `challengeInput`, and `framedInfo` vs. `compositeInput` never collide on
matching payloads. -/
theorem oprf_crossTranscript_disjointness :
    finalizeInput [0x01] [0x02] ≠ poprfFinalizeInput [0x01] [] [0x02] ∧
      compositeInput [0x01] 0 [0x02] [0x03] ≠ challengeInput [0x01] [0x00] [0x02] [0x03] [] ∧
      framedInfo [0x01] ≠ compositeInput [0x01] 0 [0x02] [0x03] := by
  decide

/-- Flipping the counter (`0x00` vs. `0x01` vs. `0xff`) or `info` byte changes RFC 9497
`deriveKeyPairInput`. -/
theorem oprf_deriveKeyPairInput_tamper :
    deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x01] 0x01 ∧
      deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x01] 0xff ∧
      deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x02] 0x00 := by
  decide

/-! ### PQ-PAKE wire rejections, `xorBytes` truncation, and `decaps = none` fallback -/

/-- `decodePublicContext` rejects 3-field truncation, 5-field extra data, and trailing garbage
bytes, while `encodePublicContext` defeats boundary-shift concatenation collisions across fields. -/
theorem pqpake_publicContext_truncation_trailing_and_collision_defeated :
    let c1 : PublicContext := { sid := [0x61, 0x62], clientID := [0x63] }
    let c2 : PublicContext := { sid := [0x61], clientID := [0x62, 0x63] }
    decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      encodePublicContext c1 ≠ encodePublicContext c2 := by
  decide +kernel

/-- `decodeRegistration` rejects truncated fixed prefixes, truncated `lv`-framed identifiers, and
trailing bytes. -/
theorem pqpake_registration_truncation_and_trailing_rejected :
    let salt := List.replicate 32 (0x11 : Byte)
    let kb := List.replicate 32 (0x44 : Byte)
    let wire := salt ++ [0x22, 0x33] ++ kb ++ [0x00, 0x01, 0x75, 0x00, 0x00]
    decodeRegistration 1 1 (wire.take 65) = none ∧
      decodeRegistration 1 1 (wire.take 70) = none ∧
      decodeRegistration 1 1 (wire ++ [0x00]) = none := by
  decide +kernel

/-- `xorBytes` handles all-zero identity, all-`0xff` inversion, and self-cancellation, while
silently truncating mismatched lengths via `List.zipWith` (explaining why untrusted wire inputs
must pass `decode*` length validation first). -/
theorem pqpake_xorBytes_edges_and_zipTruncation :
    xorBytes [0x12, 0xab] [0x00, 0x00] = [0x12, 0xab] ∧
      xorBytes [0x12, 0xab] [0xff, 0xff] = [0xed, 0x54] ∧
      xorBytes [0x12, 0xab] [0x12, 0xab] = [0x00, 0x00] ∧
      (xorBytes [0x12, 0xab] [0xff]).length = 1 := by
  decide

/-- Minimal concrete `KDFSpec` returning deterministic length-exact byte lists for executable
`OQUAKE` `decaps = none` fallback checks. -/
private def toyKDF : KDFSpec where
  nx := 4
  extract salt ikm :=
    let acc : ℕ := (salt ++ ikm).foldl (fun a b => (a * 31 + b.val + 1) % 256) 7
    [⟨acc % 256, Nat.mod_lt _ (by decide)⟩, ⟨(acc + 17) % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨(acc + 53) % 256, Nat.mod_lt _ (by decide)⟩, ⟨(acc + 97) % 256, Nat.mod_lt _ (by decide)⟩]
  expand prk info len :=
    let seed : ℕ := (prk ++ info).foldl (fun a b => (a * 17 + b.val + 3) % 256) 11
    (List.range len).map fun i => ⟨(seed + 13 * i) % 256, Nat.mod_lt _ (by decide)⟩
  extract_length _ _ := rfl
  expand_length _ _ len := by simp

/-- Minimal concrete `BUASkemSpec` (`Npk = 4`, `Nt = 2`, `Nrho = 2`, `Nct = 2`) returning `none`
from `decaps` whenever the ciphertext's first byte does not match `sk[0] ^^^ 0x5a`. -/
private def toyBUASkem : BUASkemSpec where
  KeyGenRand := Byte
  EncRand := Byte
  nPk := 4
  nUt := 2
  nRho := 2
  nCt := 2
  nUt_add_nRho := rfl
  keyGen r := ([r], [r, r + 1, r + 2, r + 3])
  split pk := (pk.take 2, pk.drop 2)
  combine ut rho := ut ++ rho
  encaps pk r :=
    let k0 := pk.getD 0 0
    ([k0 + r, k0 + r + 1], [⟨k0.val ^^^ 0x5a, Nat.xor_lt_two_pow k0.isLt (by decide)⟩, r])
  decaps ct sk :=
    match ct, sk with
    | [c0, r], [s0] =>
      if c0.val = s0.val ^^^ 0x5a then some [s0 + r, s0 + r + 1] else none
    | _, _ => none
  keyGen_pk_length _ := rfl
  split_ut_length pk h := by simp [h]
  split_rho_length pk h := by simp [h]
  combine_length ut rho hu hr := by simp [hu, hr]
  combine_split pk _ := List.take_append_drop 2 pk
  split_combine ut rho hu _ := by simp [hu]
  encaps_ct_length _ _ _ := rfl

/-- Minimal executable `OquakeConfig` over `toyBUASkem` and `toyKDF`. -/
private def toyOquakeCfg : OquakeConfig where
  bua := toyBUASkem
  kdf := toyKDF
  dst := [0x4f, 0x51]
  nR := 2
  nKc := 2
  nKey := 2

/-- `OQUAKE` implicit-rejection check on decapsulation failure: tampering the ciphertext so that
`BUASkemSpec.decaps` returns `none` causes `oquakeFinish` to silently return `fallbackKey` rather
than failing or returning the honest session key. -/
theorem pqpake_oquakeFinish_decapsNone_fallback :
    let prs : List Byte := [0x70, 0x77]
    let pubCtx : List Byte := [0x00, 0x00]
    let r : List Byte := [0x11, 0x22]
    let fallback : List Byte := [0xde, 0xad]
    let run := (oquakeInit toyOquakeCfg prs pubCtx none (0x05 : Byte) r).bind fun (st, initMsg) =>
      (oquakeRespond toyOquakeCfg prs pubCtx none initMsg (0x09 : Byte)).map fun resp =>
        (st, resp)
    run.isSome = true ∧
      (run.map fun (st, resp) =>
        toyBUASkem.decaps (xorBytes resp.msg.ct [0x01, 0x00]) st.sk) = some none ∧
      (run.bind fun (st, resp) =>
        let badCt : OquakeRespMsg :=
          { resp.msg with ct := xorBytes resp.msg.ct [0x01, 0x00] }
        (oquakeFinish toyOquakeCfg st badCt fallback).map (·.key)) =
        some fallback ∧
      run.map (·.2.key) ≠ some fallback := by
  decide +kernel

end CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming
