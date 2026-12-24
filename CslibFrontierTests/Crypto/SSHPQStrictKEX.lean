/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryBitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Computational.MAC.PRF
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.SSH.HybridKEX
import CslibFrontier.Crypto.Protocols.SSH.StrictKEX
import CslibFrontier.Crypto.Protocols.SSH.HybridKEXSecurity
import CslibFrontier.Crypto.Protocols.SSH.LengthHidingSecurity
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# SSH PQ Hybrid KEX, Strict KEX (Terrapin), and Length-Hiding ChaCha20-Poly1305 Tests

Kernel-checked test vectors (via `decide` / `rfl`, zero `native_decide`) and joint-satisfiability /
non-vacuity witnesses for:

1. RFC 4251 / RFC 4253 binary packet framing (both encrypted-length `valid 8 true` and
   length-separated AEAD `valid 8 false` modes, 16-byte minimum encrypted packet size, checked
   `encodeBody`/`encode`/`encodeValid`/`decode`/`decodeValid` padding-bound enforcement,
   truncation rejection) and Strict KEX sequence-number state machine (including rekey
   `SSH_MSG_NEWKEYS` resets).
2. RFC 10042 (`mlkem768x25519-sha256`) and RFC 9941 (`sntrup761x25519-sha512`) hybrid KEX framing,
   all-zero X25519 rejection, combined shared secret `K = HASH(K_PQ ‖ K_CL)`, 8-field exchange hash
   `H`, and 64-byte key derivation.
3. OpenSSH `chacha20-poly1305@openssh.com` sealing, length decryption, exact plaintext recovery on a
   `valid 8 false = true` packet, tamper rejection, and concrete Terrapin (CVE-2023-48795) legacy
   prefix-truncation acceptance (`terrapin_legacy_sshChaCha_counterexample`) contrasted with Strict
   KEX sequence-0 rejection.
4. Non-vacuity / joint-satisfiability witnesses and regression guards across `StrictKEX`
   (`not_sshPrefixTruncSecure_legacy`, `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity` on
   both a concrete `n`-bit-expanding PRF-tagged `NonceCipher` and a parametric `fun l => l + n`
   family with 96-bit big-endian sequence nonces, plus a zero-expansion `Correct + id` refutation),
   `HybridKEXSecurity` (`advantage_sshHybridKex_le_pq`, `advantage_sshHybridKex_le_cl`,
   `sshHybridKexSecure_of_pq`, `sshHybridKexSecure_of_cl`, `sshHybridKexSecure_bestOfBothWorlds`,
   `sshHybridKexSecure_of_pq_or_ddh`, `not_sshHybridKexSecure_constKdf`,
   `not_sshHybridKexSecure_clOnlyCombiner`, plus negative combiner regression guards
   `not_dualPRF_unrestricted` and `witness_expandingCombiner_not_prfOn_id`), `LengthHidingIntegrity`
   (`not_ciphertextIntegrity_unauthenticatedLength`, `sshLengthHiding_ciphertextIntegrity` on a
   concrete PRF-tagged `NonceCipher`, `sshLengthHiding_intCtxt`,
   `sshLengthHidingCipher_decrypt_encrypt`), and `LengthHidingSecurity` (`sshLengthHiding_indcpaAD`,
   `sshLengthHiding_aead`).
-/

set_option linter.privateModule false

namespace Cslib.Tests.Crypto.SSH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SSH Cslib.Crypto.SHA2
open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Crypto.NonceCipher

/-! ### 1. Kernel-checked RFC 4251 / RFC 4253 & Strict KEX state-machine vectors -/

private def sampleSshEd25519 : List Byte :=
  [0x73, 0x73, 0x68, 0x2d, 0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39]

theorem test_encodeSSHString_roundtrip :
    encodeSSHString sampleSshEd25519 =
      some ([0, 0, 0, 11] ++ sampleSshEd25519) ∧
    decodeSSHString (encodeSSHStringBytes sampleSshEd25519 ++ [0xaa]) =
      some (sampleSshEd25519, [0xaa]) := by
  decide

private def sampleBlockExtInfoPacket : BinaryPacket :=
  { payload := [msgExtInfo, 0, 0, 0, 0], padding := [1, 2, 3, 4, 5, 6] }

private def sampleExtInfoPacket : BinaryPacket :=
  { payload := [msgExtInfo, 0, 0, 0, 0], padding := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] }

private def sampleNewKeysPacket : BinaryPacket :=
  { payload := [msgNewKeys], padding := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60] }

theorem test_binaryPacket_valid_and_roundtrip :
    sampleBlockExtInfoPacket.packetLength = 12 ∧
    sampleBlockExtInfoPacket.valid 8 true = true ∧
    sampleBlockExtInfoPacket.valid 8 false = false ∧
    (sampleBlockExtInfoPacket.encodeValid 8 true).bind
      (fun enc => BinaryPacket.decodeValid 8 true (enc ++ [0xff])) =
        some (sampleBlockExtInfoPacket, [0xff]) ∧
    sampleBlockExtInfoPacket.encodeValid 8 false = none ∧
    sampleExtInfoPacket.packetLength = 16 ∧
    sampleExtInfoPacket.valid 8 true = false ∧
    sampleExtInfoPacket.valid 8 false = true ∧
    (sampleExtInfoPacket.encodeValid 8 false).bind
      (fun enc => BinaryPacket.decodeValid 8 false (enc ++ [0xff])) =
        some (sampleExtInfoPacket, [0xff]) ∧
    sampleExtInfoPacket.encodeValid 8 true = none ∧
    sampleNewKeysPacket.packetLength = 8 ∧
    sampleNewKeysPacket.valid 8 false = true ∧
    (sampleNewKeysPacket.encodeValid 8 false).bind (BinaryPacket.decodeValid 8 false) =
      some (sampleNewKeysPacket, []) := by
  decide

/-- Regression test: RFC 4253 Section 6 minimum 4-byte padding and minimum 16-byte encrypted-length
packet size in `BinaryPacket.valid` reject short padding (0..3 bytes) and sub-16-byte aligned
packets (e.g., `blockSize = 9`, `total = 9`), while accepting the 4-byte padding, 16-byte
encrypted-length, 18-byte `blockSize = 9`, and 8-byte OpenSSH length-separated boundaries. -/
theorem test_binaryPacket_valid_rejects_short_padding :
    ({ payload := [msgIgnore, 0, 0], padding := [] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [msgIgnore, 0], padding := [1] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [msgIgnore], padding := [1, 2] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [], padding := [1, 2, 3] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [msgIgnore, 0, 0, 0, 0, 0, 0], padding := [] } : BinaryPacket).valid 8 false =
      false ∧
    ({ payload := [msgIgnore, 0, 0, 0], padding := [1, 2, 3] } : BinaryPacket).valid 8 false =
      false ∧
    ({ payload := [], padding := [0, 0, 0, 0] } : BinaryPacket).valid 9 true = false ∧
    ({ payload := [], padding := [0, 0, 0, 0] } : BinaryPacket).encodeValid 9 true = none ∧
    ({ payload := List.replicate 9 0x41, padding := [0, 0, 0, 0] } : BinaryPacket).valid 9 true =
      true ∧
    ({ payload := [msgIgnore, 0, 0, 0, 0, 0, 0], padding := [1, 2, 3, 4] } :
      BinaryPacket).valid 8 true = true ∧
    ({ payload := [msgIgnore, 0, 0], padding := [1, 2, 3, 4] } :
      BinaryPacket).valid 8 false = true := by
  decide

/-- Regression test: `BinaryPacket.decode` enforces RFC 4253 Section 6's mandatory `4 ≤ padLen`
bound, rejecting malformed packets with 0, 1, 2, or 3 padding bytes (including 8-byte-aligned
frames), while `BinaryPacket.decodeValid` additionally rejects valid-framing packets that fail
block alignment or the encrypted-length 16-byte minimum. -/
theorem test_binaryPacket_decode_rejects_short_padding_and_misaligned :
    BinaryPacket.decode [0x00, 0x00, 0x00, 0x01, 0x00] = none ∧
    BinaryPacket.decode [0x00, 0x00, 0x00, 0x03, 0x01, 0x15, 0xaa] = none ∧
    BinaryPacket.decode [0x00, 0x00, 0x00, 0x04, 0x02, 0x15, 0xaa, 0xbb] = none ∧
    BinaryPacket.decode
      [0x00, 0x00, 0x00, 0x0c, 0x03, 0x14, 0x22, 0x22, 0x22, 0x22, 0x22, 0x22, 0x22, 0xff, 0xff,
        0xff] = none ∧
    BinaryPacket.decodeValid 9 true [0x00, 0x00, 0x00, 0x05, 0x04, 0x00, 0x00, 0x00, 0x00] =
      none ∧
    (sampleExtInfoPacket.encode).bind (BinaryPacket.decodeValid 8 true) = none ∧
    (sampleBlockExtInfoPacket.encode).bind (BinaryPacket.decodeValid 8 false) = none ∧
    BinaryPacket.decode [0x00, 0x00, 0x00, 0x05, 0x04, 0x00, 0x00, 0x00, 0x00] =
      some ({ payload := [], padding := [0, 0, 0, 0] }, []) := by
  decide

/-- Regression test: checked `BinaryPacket.encodeBody`, `BinaryPacket.encode`, and
`BinaryPacket.encodeValid` reject padding outside `[4, 255]` (ruling out modulo-256 truncation on
256-, 260-, and 516-byte padding) and `packetLength ≥ 2 ^ 32`, while accepting the 255-byte
boundary with exact length and `decodeValid` round-trip. -/
theorem test_binaryPacket_encode_rejects_bad_padding_and_overflow :
    let pad3 : BinaryPacket := { payload := [], padding := [1, 2, 3] }
    let pad256 : BinaryPacket := { payload := [], padding := List.replicate 256 0xaa }
    let pad260 : BinaryPacket :=
      { payload := List.replicate 7 0x41, padding := List.replicate 260 0xaa }
    let pad516 : BinaryPacket :=
      { payload := List.replicate 7 0x41, padding := List.replicate 516 0xaa }
    let pad255 : BinaryPacket :=
      { payload := [msgIgnore, 1, 2, 3], padding := List.replicate 255 0xaa }
    let huge : BinaryPacket := { payload := List.replicate (2 ^ 32 - 5) 0, padding := [0, 0, 0, 0] }
    pad3.encodeBody = none ∧ pad3.encode = none ∧
    pad256.encodeBody = none ∧ pad256.encode = none ∧ pad256.encodeValid 8 true = none ∧
    pad260.encodeBody = none ∧ pad260.encode = none ∧
    pad516.encodeBody = none ∧ pad516.encode = none ∧
    huge.encode = none ∧
    (∃ enc, pad255.encodeValid 8 true = some enc ∧
      enc.length = 264 ∧
      BinaryPacket.decodeValid 8 true (enc ++ [0xee]) = some (pad255, [0xee])) := by
  dsimp only
  have hBadPad : ∀ pkt : BinaryPacket, (pkt.padding.length < 4 ∨ 255 < pkt.padding.length) →
      pkt.encodeBody = none ∧ pkt.encode = none := fun pkt hbad => by
    have hbody : pkt.encodeBody = none := by
      cases hb : pkt.encodeBody with
      | none => rfl
      | some _ =>
        have h := (BinaryPacket.encodeBody_isSome_iff pkt).mp (by simp [hb])
        omega
    have henc : pkt.encode = none := by
      cases he : pkt.encode with
      | none => rfl
      | some _ =>
        have h := (BinaryPacket.encode_isSome_iff pkt).mp (by simp [he])
        omega
    exact ⟨hbody, henc⟩
  have h3 := hBadPad { payload := [], padding := [1, 2, 3] } (by decide)
  have h256 := hBadPad { payload := [], padding := List.replicate 256 0xaa }
    (by dsimp only; rw [List.length_replicate]; omega)
  have h256Val : ({ payload := [], padding := List.replicate 256 0xaa } :
      BinaryPacket).encodeValid 8 true = none := by
    simp only [BinaryPacket.encodeValid, h256.2, ite_self]
  have h260 := hBadPad { payload := List.replicate 7 0x41, padding := List.replicate 260 0xaa }
    (by dsimp only; rw [List.length_replicate]; omega)
  have h516 := hBadPad { payload := List.replicate 7 0x41, padding := List.replicate 516 0xaa }
    (by dsimp only; rw [List.length_replicate]; omega)
  let hugePkt : BinaryPacket :=
    { payload := List.replicate (2 ^ 32 - 5) 0, padding := [0, 0, 0, 0] }
  have hHuge : hugePkt.encode = none := by
    cases he : hugePkt.encode with
    | none => rfl
    | some _ =>
      have hlt := ((BinaryPacket.encode_isSome_iff hugePkt).mp (by simp [he])).2.2
      simp only [hugePkt, BinaryPacket.packetLength, List.length_replicate, List.length_cons,
        List.length_nil] at hlt
      omega
  let pad255Pkt : BinaryPacket :=
    { payload := [msgIgnore, 1, 2, 3], padding := List.replicate 255 0xaa }
  have h255Val : pad255Pkt.valid 8 true = true := by
    rw [BinaryPacket.valid_eq_true_iff]
    dsimp only [pad255Pkt, BinaryPacket.packetLength]
    rw [List.length_replicate]
    decide
  have h255Some := (BinaryPacket.encodeValid_isSome_iff pad255Pkt 8 true).mpr h255Val
  obtain ⟨enc, henc⟩ := Option.isSome_iff_exists.mp h255Some
  have hencRaw : pad255Pkt.encode = some enc := by
    simpa only [BinaryPacket.encodeValid, h255Val, ↓reduceIte] using henc
  have hencLen : enc.length = 264 := by
    rw [BinaryPacket.encode_length hencRaw]
    dsimp only [pad255Pkt, BinaryPacket.packetLength]
    rw [List.length_replicate]
    decide
  exact ⟨h3.1, h3.2, h256.1, h256.2, h256Val, h260.1, h260.2, h516.1, h516.2, hHuge,
    enc, henc, hencLen, BinaryPacket.decodeValid_encodeValid_append henc [0xee]⟩

/-- Converse soundness of `BinaryPacket.decode`: any accepted byte buffer decomposes exactly as
`enc ++ trailing` for `pkt.encode = some enc`, ruling out silent acceptance of truncated
`packet_length` prefixes and enforcing `4 ≤ pkt.padding.length ≤ 255` and
`pkt.packetLength < 2 ^ 32`. -/
theorem test_binaryPacket_decode_sound {raw : List Byte} {pkt : BinaryPacket}
    {trailing : List Byte} (h : BinaryPacket.decode raw = some (pkt, trailing)) :
    (∃ enc, pkt.encode = some enc ∧ enc ++ trailing = raw) ∧
      4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 ∧ pkt.packetLength < 2 ^ 32 := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [BinaryPacket.decode, decodeUint32] at h
  · simp [BinaryPacket.decode, decodeUint32] at h
  · simp [BinaryPacket.decode, decodeUint32] at h
  · simp [BinaryPacket.decode, decodeUint32] at h
  · unfold BinaryPacket.decode at h
    simp only [decodeUint32] at h
    set pktLen := os2ip [b0, b1, b2, b3] with hpktLen
    split at h
    · rename_i hbounds
      cases htake : rest.take pktLen with
      | nil => simp [htake] at h
      | cons padLenByte bodyRest =>
        simp only [htake] at h
        split at h
        · rename_i hpadBounds
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hpkt, rfl⟩
          have htakeLen : (rest.take pktLen).length = pktLen :=
            List.length_take_of_le hbounds.2
          have hbodyLen : 1 + bodyRest.length = pktLen := by
            rw [htake, List.length_cons] at htakeLen
            omega
          have hpadLen : pkt.padding.length = padLenByte.val := by
            rw [← hpkt, List.length_drop]
            omega
          have hpadMin : 4 ≤ pkt.padding.length := hpadLen ▸ hpadBounds.1
          have hpadMax : pkt.padding.length ≤ 255 := by
            have := padLenByte.isLt
            omega
          have hplen : pkt.packetLength = pktLen := by
            simp only [← hpkt, BinaryPacket.packetLength, List.length_take, List.length_drop]
            omega
          have hlt4 : pktLen < 256 ^ 4 := by
            simpa only [hpktLen, List.length_cons, List.length_nil] using
              os2ip_lt_pow [b0, b1, b2, b3]
          have hplenLt : pkt.packetLength < 2 ^ 32 := by
            rw [hplen]
            have hpow : (256 : ℕ) ^ 4 = 2 ^ 32 := by decide
            omega
          have hhdr : encodeUint32 pkt.packetLength = some [b0, b1, b2, b3] := by
            simpa only [encodeUint32, hplen, hpktLen, List.length_cons, List.length_nil] using
              i2osp_os2ip [b0, b1, b2, b3]
          have hbody : pkt.encodeBody = some (padLenByte :: bodyRest) := by
            simp only [BinaryPacket.encodeBody, hpadMin, hpadMax, and_self, ↓reduceDIte,
              Option.some.injEq, List.cons.injEq]
            refine ⟨Fin.ext hpadLen, ?_⟩
            rw [← hpkt, List.take_append_drop]
          have henc : pkt.encode = some ([b0, b1, b2, b3] ++ (padLenByte :: bodyRest)) := by
            simp only [BinaryPacket.encode, hhdr, hbody]
          refine ⟨⟨[b0, b1, b2, b3] ++ (padLenByte :: bodyRest), henc, ?_⟩,
            hpadMin, hpadMax, hplenLt⟩
          rw [List.append_assoc, ← htake, List.take_append_drop]
          rfl
        · simp at h
    · simp at h

/-- Regression test: `BinaryPacket.decode` rejects truncated SSH binary packets whose declared
`packet_length` exceeds the remaining buffer length, even when `padding_length` fits inside
the truncated body. -/
theorem test_binaryPacket_decode_rejects_truncated :
    (sampleBlockExtInfoPacket.encode).bind (fun enc => BinaryPacket.decode (enc.take 15)) = none ∧
    (sampleExtInfoPacket.encode).bind (fun enc => BinaryPacket.decode (enc.take 19)) = none ∧
    (sampleNewKeysPacket.encode).bind (fun enc => BinaryPacket.decode (enc.take 11)) = none ∧
    BinaryPacket.decode [0, 0, 0, 12, 4, msgExtInfo, 1, 2, 3, 4] = none ∧
    BinaryPacket.decode [0, 0, 0, 2, 0] = none ∧
    BinaryPacket.decode [0, 0, 0, 0] = none := by
  decide

theorem test_strictKexNegotiated_vectors :
    strictKexNegotiated
      ["mlkem768x25519-sha256", strictKexClientExt]
      ["mlkem768x25519-sha256", strictKexServerExt] = true ∧
    strictKexNegotiated
      ["mlkem768x25519-sha256", strictKexClientExt]
      ["mlkem768x25519-sha256"] = false ∧
    strictKexNegotiated
      ["mlkem768x25519-sha256"]
      ["mlkem768x25519-sha256", strictKexServerExt] = false := by
  decide

theorem test_strictKex_stateMachine_vectors :
    runDirection (DirectionState.init .strictKex)
      [msgKexInit, msgKexHybridInit, msgNewKeys] =
        some { mode := .strictKex, phase := .postNewKeys, seq := 0 } ∧
    stepDirection (DirectionState.init .strictKex) msgIgnore = none ∧
    stepDirection (DirectionState.init .strictKex) msgDebug = none ∧
    stepDirection (DirectionState.init .strictKex) msgUnimplemented = none ∧
    runDirection (DirectionState.init .strictKex)
      [msgKexInit, msgKexHybridInit, msgIgnore, msgNewKeys] = none ∧
    runDirection (DirectionState.init .strictKex)
      [msgKexInit, msgDebug, msgKexHybridInit, msgNewKeys] = none ∧
    runDirection (DirectionState.init .legacy)
      [msgKexInit, msgKexHybridInit, msgNewKeys] =
        some { mode := .legacy, phase := .postNewKeys, seq := 3 } ∧
    runDirection (DirectionState.init .legacy)
      [msgKexInit, msgKexHybridInit, msgIgnore, msgNewKeys] =
        some { mode := .legacy, phase := .postNewKeys, seq := 4 } ∧
    stepDirection { mode := .strictKex, phase := .postNewKeys, seq := 5 } msgNewKeys =
      some { mode := .strictKex, phase := .postNewKeys, seq := 0 } ∧
    runDirection { mode := .strictKex, phase := .postNewKeys, seq := 5 }
      [msgKexInit, msgKexHybridInit, msgNewKeys] =
        some { mode := .strictKex, phase := .postNewKeys, seq := 0 } ∧
    runDirection { mode := .strictKex, phase := .postNewKeys, seq := 5 }
      [msgServiceRequest, msgExtInfo] =
        some { mode := .strictKex, phase := .postNewKeys, seq := 7 } ∧
    stepDirection { mode := .legacy, phase := .postNewKeys, seq := 5 } msgNewKeys =
      some { mode := .legacy, phase := .postNewKeys, seq := 6 } ∧
    runDirection { mode := .legacy, phase := .postNewKeys, seq := 5 }
      [msgKexInit, msgKexHybridInit, msgNewKeys] =
        some { mode := .legacy, phase := .postNewKeys, seq := 8 } := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    strictKex_postNewKeys_newKeys_resets_seq 5, by decide, ?_, by decide, by decide⟩
  simpa using runDirection_postNewKeys .strictKex (seq := 5) (by decide)
    [msgServiceRequest, msgExtInfo] (fun _ => by decide)

/-! ### 2. Kernel-checked RFC 10042 & RFC 9941 hybrid KEX vectors -/

theorem test_rfc10042_rfc9941_method_params :
    mlkem768x25519Sha256.name = "mlkem768x25519-sha256" ∧
    mlkem768x25519Sha256.pqEkLen = 1184 ∧
    mlkem768x25519Sha256.pqCtLen = 1088 ∧
    mlkem768x25519Sha256.clPkLen = 32 ∧
    mlkem768x25519Sha256.hashLen = 32 ∧
    sntrup761x25519Sha512.name = "sntrup761x25519-sha512" ∧
    sntrup761x25519Sha512.pqEkLen = 1158 ∧
    sntrup761x25519Sha512.pqCtLen = 1039 ∧
    sntrup761x25519Sha512.clPkLen = 32 ∧
    sntrup761x25519Sha512.hashLen = 64 := by
  decide

theorem test_hybridKex_cInit_sReply_roundtrip :
    let cM : HybridClientInit :=
      { pqEk := List.replicate 1184 0x11, clPk := List.replicate 32 0x22 }
    let sM : HybridServerReply :=
      { pqCt := List.replicate 1088 0x33, clPk := List.replicate 32 0x44 }
    let cS : HybridClientInit :=
      { pqEk := List.replicate 1158 0x55, clPk := List.replicate 32 0x66 }
    let sS : HybridServerReply :=
      { pqCt := List.replicate 1039 0x77, clPk := List.replicate 32 0x88 }
    decodeCInit mlkem768x25519Sha256 (encodeCInit cM) = some cM ∧
    decodeSReply mlkem768x25519Sha256 (encodeSReply sM) = some sM ∧
    decodeCInit sntrup761x25519Sha512 (encodeCInit cS) = some cS ∧
    decodeSReply sntrup761x25519Sha512 (encodeSReply sS) = some sS ∧
    decodeCInit mlkem768x25519Sha256 (List.replicate 64 0x11) = none := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · exact decodeCInit_encodeCInit mlkem768x25519Sha256 _
      (by simp only [List.length_replicate]; rfl) (by simp only [List.length_replicate]; rfl)
  · exact decodeSReply_encodeSReply mlkem768x25519Sha256 _
      (by simp only [List.length_replicate]; rfl) (by simp only [List.length_replicate]; rfl)
  · exact decodeCInit_encodeCInit sntrup761x25519Sha512 _
      (by simp only [List.length_replicate]; rfl) (by simp only [List.length_replicate]; rfl)
  · exact decodeSReply_encodeSReply sntrup761x25519Sha512 _
      (by simp only [List.length_replicate]; rfl) (by simp only [List.length_replicate]; rfl)

private def sampleSsPQ : List Byte := List.replicate 32 0x42
private def sampleSsCL : List Byte := List.replicate 32 0x24
private def sampleAllZero32 : List Byte := List.replicate 32 0x00

theorem test_combineSharedSecret_allZero_rejected :
    combineSharedSecret mlkem768x25519Sha256 sampleSsPQ sampleAllZero32 = none ∧
    combineSharedSecret sntrup761x25519Sha512 sampleSsPQ sampleAllZero32 = none ∧
    combineSharedSecret mlkem768x25519Sha256 [1, 2, 3] sampleSsCL = none := by
  decide

private def sampleCombinedKExpected : List Byte :=
  [0x58, 0x86, 0x56, 0xd1, 0x37, 0x51, 0x6c, 0xe3,
   0x40, 0x9c, 0x54, 0xe0, 0xc9, 0x83, 0xae, 0x44,
   0xc7, 0x2f, 0x8e, 0x2e, 0xe7, 0xbe, 0x02, 0x4b,
   0x03, 0x3c, 0x3f, 0x86, 0xd0, 0x52, 0xa6, 0x7b]

private def sampleExchangeHExpected : List Byte :=
  [0x50, 0xf5, 0xf1, 0x1b, 0xdb, 0xec, 0x56, 0x89,
   0x1d, 0xf0, 0xd2, 0xee, 0xed, 0xa5, 0x03, 0xfb,
   0x95, 0xb6, 0x6c, 0x76, 0x6e, 0xf8, 0xb0, 0xe8,
   0x19, 0x77, 0xd2, 0xa5, 0x15, 0xf6, 0x3c, 0x5d]

private def sampleEncC2SKey64Expected : List Byte :=
  [0x52, 0xaf, 0x5b, 0x5b, 0x2b, 0xb8, 0xbb, 0xec,
   0x86, 0xca, 0xef, 0x36, 0x77, 0x62, 0xc9, 0x76,
   0x5b, 0xf3, 0xbe, 0x2c, 0xec, 0x4b, 0xf2, 0xd2,
   0xb0, 0x8a, 0xee, 0xf6, 0xb4, 0x8d, 0x58, 0x50,
   0x2c, 0xc5, 0xbd, 0x02, 0xef, 0x62, 0x3c, 0x59,
   0x22, 0xa0, 0x19, 0x7c, 0x90, 0xfc, 0x00, 0x48,
   0xb0, 0x15, 0xc2, 0xa7, 0x3e, 0x97, 0x57, 0x14,
   0xb9, 0x5b, 0x80, 0x85, 0x60, 0x01, 0x72, 0x64]

theorem test_combineSharedSecret_sha256_vector :
    combineSharedSecret mlkem768x25519Sha256 sampleSsPQ sampleSsCL =
      some sampleCombinedKExpected := by
  decide +kernel

private def sampleExchangeHashInput : ExchangeHashInput :=
  { vC := [0x53, 0x53, 0x48, 0x2d, 0x32, 0x2e, 0x30]
    vS := [0x53, 0x53, 0x48, 0x2d, 0x32, 0x2e, 0x30]
    iC := [msgKexInit]
    iS := [msgKexInit]
    kS := sampleSshEd25519
    cInit := [0x01, 0x02]
    sReply := [0x03, 0x04]
    sharedK := sampleCombinedKExpected }

theorem test_computeExchangeHash_vector :
    computeExchangeHash mlkem768x25519Sha256 sampleExchangeHashInput =
      some sampleExchangeHExpected := by
  decide +kernel

theorem test_deriveKey64_encC2S_vector :
    deriveKey64 mlkem768x25519Sha256 sampleCombinedKExpected sampleExchangeHExpected
      sampleExchangeHExpected .encC2S = some sampleEncC2SKey64Expected := by
  decide +kernel

/-! ### 3. Kernel-checked OpenSSH `chacha20-poly1305@openssh.com` & Terrapin vectors -/

private def sampleKey64 : FixedBytes 64 :=
  fun i => ⟨(i.val * 3 + 7) % 256, Nat.mod_lt _ (by decide)⟩
private def sampleOpenSSHKey : OpenSSHChaChaKey := splitOpenSSHKey sampleKey64

private def samplePtExtInfo : OpenSSHPacketPlaintext :=
  (OpenSSHPacketPlaintext.ofBinaryPacket sampleExtInfoPacket).get (by decide)

private def samplePtNewKeys : OpenSSHPacketPlaintext :=
  (OpenSSHPacketPlaintext.ofBinaryPacket sampleNewKeysPacket).get (by decide)

private def sampleEncLenExpected : List Byte := [0x2e, 0x2d, 0x2a, 0xa6]

private def sampleEncPayExpected : List Byte :=
  [0xa2, 0x5c, 0x5f, 0x66, 0x4f, 0x10, 0xfe, 0x78,
   0x6a, 0xa0, 0x3e, 0x41, 0x01, 0x99, 0xba, 0x58]

private def sampleTagExpected : List Byte :=
  [0x0e, 0x82, 0xb6, 0x9c, 0x84, 0xa8, 0x9a, 0x36,
   0x2b, 0x18, 0xc7, 0x34, 0x99, 0xbb, 0x37, 0x1a]

private def ofBytes {n : ℕ} (bs : List Byte) : FixedBytes n :=
  fun i => bs.getD i.val 0

private def sampleCtExtInfo : OpenSSHPacketCiphertext :=
  { encLength := ofBytes sampleEncLenExpected
    encPayload := sampleEncPayExpected
    tag := ofBytes sampleTagExpected }

private def sampleEncLenNK4Expected : List Byte := [0x2c, 0x75, 0x2c, 0x9f]

private def sampleEncPayNK4Expected : List Byte :=
  [0xc2, 0xa2, 0xc6, 0x73, 0xc5, 0x7a, 0x29, 0xb3]

private def sampleTagNK4Expected : List Byte :=
  [0xdd, 0x85, 0x67, 0xa5, 0x4e, 0x94, 0x00, 0xa3,
   0x3c, 0xc5, 0x2f, 0x61, 0xe9, 0xfc, 0x95, 0x41]

private def sampleCtNewKeysSeq4 : OpenSSHPacketCiphertext :=
  { encLength := ofBytes sampleEncLenNK4Expected
    encPayload := sampleEncPayNK4Expected
    tag := ofBytes sampleTagNK4Expected }

private def flipFirstFixedByte {n : ℕ} (bs : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = 0 then ⟨(bs i).val ^^^ 1, by
    have hlt := (bs i).isLt
    have hx : (bs i).val ^^^ 1 < 2 ^ 8 := Nat.xor_lt_two_pow hlt (by decide)
    exact hx⟩ else bs i

private def flipFirstListByte : List Byte → List Byte
  | [] => []
  | b :: bs =>
    ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩ :: bs

theorem test_sshChaCha_keySplit_and_nonce :
    joinOpenSSHKey sampleOpenSSHKey = sampleKey64 ∧
    (seqnoToNonce12 3).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] ∧
    (seqnoToNonce12 4).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] ∧
    OpenSSHPacketPlaintext.ofBinaryPacket sampleExtInfoPacket = some samplePtExtInfo ∧
    OpenSSHPacketPlaintext.ofBinaryPacket sampleBlockExtInfoPacket = none ∧
    OpenSSHPacketPlaintext.ofBinaryPacket
      { payload := [msgIgnore, 0, 0, 0], padding := [1, 2, 3] } = none ∧
    OpenSSHPacketPlaintext.ofBinaryPacket
      { payload := List.replicate 7 0x41, padding := List.replicate 260 0xaa } = none := by
  refine ⟨joinOpenSSHKey_split sampleKey64, by decide, by decide, rfl, by decide, by decide, ?_⟩
  let pkt260 : BinaryPacket :=
    { payload := List.replicate 7 0x41, padding := List.replicate 260 0xaa }
  cases h : OpenSSHPacketPlaintext.ofBinaryPacket pkt260 with
  | none => rfl
  | some _ =>
    have hpad := ((BinaryPacket.valid_eq_true_iff pkt260 8 false).mp
      ((OpenSSHPacketPlaintext.ofBinaryPacket_isSome_iff pkt260).mp (by simp [h]))).2.1
    dsimp only [pkt260] at hpad
    rw [List.length_replicate] at hpad
    omega

private def sampleOtk3Expected : List Byte :=
  [0x75, 0xb7, 0xf2, 0xce, 0x44, 0x63, 0x78, 0x8d,
   0xa1, 0x1e, 0xf5, 0x6b, 0xda, 0xb5, 0xa1, 0x0b,
   0xa7, 0xd6, 0x62, 0x35, 0x3c, 0xa8, 0xf2, 0x4e,
   0x3d, 0x72, 0x1d, 0x97, 0x1f, 0x79, 0x54, 0x20]

private def sampleOtk0Expected : List Byte :=
  [0x1d, 0x2e, 0xb2, 0x2c, 0x49, 0x55, 0x47, 0xdb,
   0x3b, 0xd4, 0x3b, 0x4d, 0x68, 0x7c, 0xd5, 0x0b,
   0xca, 0xfe, 0xe6, 0x5e, 0xdd, 0xac, 0xfb, 0x83,
   0x7d, 0x71, 0x04, 0x0b, 0x78, 0x8a, 0xeb, 0x14]

private def sampleOtk4Expected : List Byte :=
  [0x23, 0xa5, 0xd1, 0xfb, 0x8e, 0x24, 0xc0, 0x46,
   0x35, 0x8e, 0x3e, 0xc8, 0x17, 0x4a, 0x4a, 0x85,
   0x5e, 0x35, 0x2b, 0xda, 0x57, 0xf4, 0x91, 0x18,
   0x7a, 0x0b, 0x13, 0xc4, 0x51, 0x9e, 0xf1, 0x71]

private def sampleOtk3 : FixedBytes 32 := ofBytes sampleOtk3Expected
private def sampleOtk0 : FixedBytes 32 := ofBytes sampleOtk0Expected
private def sampleOtk4 : FixedBytes 32 := ofBytes sampleOtk4Expected

private theorem sshChaChaSeal_eq_of_vectors {seqno : ℕ} {pt : OpenSSHPacketPlaintext}
    {encLen encPay tag : List Byte}
    (hlen : (sshChaChaSeal sampleOpenSSHKey seqno pt).encLength.toList = encLen)
    (hpay : (sshChaChaSeal sampleOpenSSHKey seqno pt).encPayload = encPay)
    (htag : (sshChaChaSeal sampleOpenSSHKey seqno pt).tag.toList = tag) :
    sshChaChaSeal sampleOpenSSHKey seqno pt =
      { encLength := ofBytes encLen, encPayload := encPay, tag := ofBytes tag } := by
  refine OpenSSHPacketCiphertext.ext (funext fun i => ?_) hpay (funext fun i => ?_)
  · simpa only [FixedBytes.toList, ofBytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
      ↓reduceDIte, Option.getD_some] using congrArg (fun xs => xs.getD i.val 0) hlen
  · simpa only [FixedBytes.toList, ofBytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
      ↓reduceDIte, Option.getD_some] using congrArg (fun xs => xs.getD i.val 0) htag

private theorem samplePolyKey_eq_of_block {seqno : ℕ} {expected : List Byte}
    (hblock : (ChaCha20.chacha20Block sampleOpenSSHKey.kMain 0 (seqnoToNonce12 seqno)).take 32 =
      expected) :
    sshChaChaPolyKey sampleOpenSSHKey seqno = ofBytes expected := by
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) hblock
  simpa only [sshChaChaPolyKey, ChaCha20Poly1305.poly1305KeyGen, ofBytes,
    List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, ↓reduceIte] using hi

theorem test_sshChaCha_polyKey_seq3_vector :
    sshChaChaPolyKey sampleOpenSSHKey 3 = sampleOtk3 :=
  samplePolyKey_eq_of_block (by decide +kernel)

theorem test_sshChaCha_polyKey_seq0_vector :
    sshChaChaPolyKey sampleOpenSSHKey 0 = sampleOtk0 :=
  samplePolyKey_eq_of_block (by decide +kernel)

theorem test_sshChaCha_polyKey_seq4_vector :
    sshChaChaPolyKey sampleOpenSSHKey 4 = sampleOtk4 :=
  samplePolyKey_eq_of_block (by decide +kernel)

theorem test_sshChaCha_seal_encLength_vector :
    (sshChaChaSeal sampleOpenSSHKey 3 samplePtExtInfo).encLength.toList =
      sampleEncLenExpected := by
  rw [sshChaChaSeal, toList_sshChaChaEncryptLength]
  decide +kernel

theorem test_sshChaCha_seal_encPayload_vector :
    (sshChaChaSeal sampleOpenSSHKey 3 samplePtExtInfo).encPayload =
      sampleEncPayExpected := by
  decide +kernel

theorem test_sshChaCha_seal_tag_vector :
    (sshChaChaSeal sampleOpenSSHKey 3 samplePtExtInfo).tag.toList =
      sampleTagExpected := by
  have hlen : (sshChaChaEncryptLength sampleOpenSSHKey 3 samplePtExtInfo.lengthField).toList =
      sampleEncLenExpected := test_sshChaCha_seal_encLength_vector
  have hpay : ChaCha20.chacha20Encrypt sampleOpenSSHKey.kMain 1 (seqnoToNonce12 3)
      samplePtExtInfo.payload = sampleEncPayExpected := test_sshChaCha_seal_encPayload_vector
  simp only [sshChaChaSeal, hlen, hpay, test_sshChaCha_polyKey_seq3_vector]
  decide +kernel

theorem test_sshChaCha_decryptLength_vector :
    (sshChaChaEncryptLength sampleOpenSSHKey 3 sampleCtExtInfo.encLength).toList =
      samplePtExtInfo.lengthField.toList := by
  rw [toList_sshChaChaEncryptLength]
  decide +kernel

theorem test_sshChaCha_open_accept_vector :
    sshChaChaOpen sampleOpenSSHKey 3 sampleCtExtInfo = some samplePtExtInfo := by
  have hseal : sshChaChaSeal sampleOpenSSHKey 3 samplePtExtInfo = sampleCtExtInfo :=
    sshChaChaSeal_eq_of_vectors test_sshChaCha_seal_encLength_vector
      test_sshChaCha_seal_encPayload_vector test_sshChaCha_seal_tag_vector
  rw [← hseal, sshChaChaOpen_seal]

theorem test_sshChaCha_open_reject_wrongSeq :
    (sshChaChaOpen sampleOpenSSHKey 0 sampleCtExtInfo).isNone = true := by
  simp only [sshChaChaOpen, test_sshChaCha_polyKey_seq0_vector]
  have hv : Poly1305.poly1305Verify sampleOtk0
      (sampleCtExtInfo.encLength.toList ++ sampleCtExtInfo.encPayload) sampleCtExtInfo.tag =
      false := by decide +kernel
  simp [hv]

theorem test_sshChaCha_open_reject_tamperedLen :
    (sshChaChaOpen sampleOpenSSHKey 3
      { sampleCtExtInfo with encLength := flipFirstFixedByte sampleCtExtInfo.encLength }).isNone =
      true := by
  simp only [sshChaChaOpen, test_sshChaCha_polyKey_seq3_vector]
  have hv : Poly1305.poly1305Verify sampleOtk3
      ((flipFirstFixedByte sampleCtExtInfo.encLength).toList ++ sampleCtExtInfo.encPayload)
      sampleCtExtInfo.tag = false := by decide +kernel
  simp [hv]

theorem test_sshChaCha_open_reject_tamperedPayload :
    (sshChaChaOpen sampleOpenSSHKey 3
      { sampleCtExtInfo with encPayload := flipFirstListByte sampleCtExtInfo.encPayload }).isNone =
      true := by
  simp only [sshChaChaOpen, test_sshChaCha_polyKey_seq3_vector]
  have hv : Poly1305.poly1305Verify sampleOtk3
      (sampleCtExtInfo.encLength.toList ++ flipFirstListByte sampleCtExtInfo.encPayload)
      sampleCtExtInfo.tag = false := by decide +kernel
  simp [hv]

theorem test_sshChaCha_open_reject_tamperedTag :
    (sshChaChaOpen sampleOpenSSHKey 3
      { sampleCtExtInfo with tag := flipFirstFixedByte sampleCtExtInfo.tag }).isNone = true := by
  simp only [sshChaChaOpen, test_sshChaCha_polyKey_seq3_vector]
  have hv : Poly1305.poly1305Verify sampleOtk3
      (sampleCtExtInfo.encLength.toList ++ sampleCtExtInfo.encPayload)
      (flipFirstFixedByte sampleCtExtInfo.tag) = false := by decide +kernel
  simp [hv]

/-- Concrete Terrapin (CVE-2023-48795) legacy prefix-truncation vector on OpenSSH
`chacha20-poly1305@openssh.com`: dropping `samplePtExtInfo` (seq 3) from
`[samplePtExtInfo, samplePtNewKeys]` yields the exact seq-4 ciphertext `[sampleCtNewKeysSeq4]`,
which legacy mode accepts at shifted seq 4 (`some [samplePtNewKeys]`, via
`terrapin_legacy_sshChaCha_counterexample`), while Strict KEX's seq-0 reset rejects it (`none`). -/
theorem test_terrapin_legacy_sshChaCha_and_strictKex_reject :
    (encryptPostNewKeys sshChaChaNonceCipher sampleOpenSSHKey 3
        [samplePtExtInfo, samplePtNewKeys]).drop 1 = [sampleCtNewKeysSeq4] ∧
    decryptPostNewKeys sshChaChaNonceCipher sampleOpenSSHKey 4
        ((encryptPostNewKeys sshChaChaNonceCipher sampleOpenSSHKey 3
          [samplePtExtInfo, samplePtNewKeys]).drop 1) =
      some [samplePtNewKeys] ∧
    decryptPostNewKeys sshChaChaNonceCipher sampleOpenSSHKey 0
        ((encryptPostNewKeys sshChaChaNonceCipher sampleOpenSSHKey 3
          [samplePtExtInfo, samplePtNewKeys]).drop 1) =
      none := by
  have hlen4 : (sshChaChaEncryptLength sampleOpenSSHKey 4 samplePtNewKeys.lengthField).toList =
      sampleEncLenNK4Expected := by
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  have hpay4 : ChaCha20.chacha20Encrypt sampleOpenSSHKey.kMain 1 (seqnoToNonce12 4)
      samplePtNewKeys.payload = sampleEncPayNK4Expected := by
    decide +kernel
  have htag4 : (sshChaChaSeal sampleOpenSSHKey 4 samplePtNewKeys).tag.toList =
      sampleTagNK4Expected := by
    simp only [sshChaChaSeal, hlen4, hpay4, test_sshChaCha_polyKey_seq4_vector]
    decide +kernel
  have hseal4 : sshChaChaSeal sampleOpenSSHKey 4 samplePtNewKeys = sampleCtNewKeysSeq4 :=
    sshChaChaSeal_eq_of_vectors hlen4 hpay4 htag4
  have hdrop : (encryptPostNewKeys sshChaChaNonceCipher sampleOpenSSHKey 3
      [samplePtExtInfo, samplePtNewKeys]).drop 1 = [sampleCtNewKeysSeq4] := by
    simp only [encryptPostNewKeys, List.mapIdx_cons, List.mapIdx_nil, List.drop_succ_cons,
      List.drop_zero, sshChaChaNonceCipher, postNewKeysSeq, show (3 + 1) % 2 ^ 32 = 4 by decide,
      hseal4]
  have hv0 : Poly1305.poly1305Verify sampleOtk0
      (sampleCtNewKeysSeq4.encLength.toList ++ sampleCtNewKeysSeq4.encPayload)
      sampleCtNewKeysSeq4.tag = false := by
    decide +kernel
  refine ⟨hdrop,
    terrapin_legacy_sshChaCha_counterexample sampleOpenSSHKey samplePtExtInfo [samplePtNewKeys], ?_⟩
  rw [hdrop]
  simp only [decryptPostNewKeys, decryptPostNewKeysAux, sshChaChaNonceCipher, postNewKeysSeq,
    Nat.add_zero, Nat.zero_mod, sshChaChaOpen, test_sshChaCha_polyKey_seq0_vector, hv0,
    Bool.false_eq_true, ↓reduceIte, Option.bind_none]

/-- Regression test: `strictKex_run_ending_newKeys_seq_zero` and
`strictKex_prefixTruncation_yields_fresh_forgery` apply directly to post-rekey traces containing
prior `SSH_MSG_NEWKEYS` messages (no `msgNewKeys ∉ pre` restriction). -/
theorem test_strictKex_rekey_seq_zero_and_forgery_extraction :
    let E : NonceCipher Unit Bool Unit Bool (Fin (2 ^ 32)) :=
      { encrypt := fun _ m _ _ => m, decrypt := fun _ c _ _ => some c }
    (∀ (mid : List Byte) (st : DirectionState),
      runDirection (DirectionState.init .strictKex)
        (([msgKexInit, msgNewKeys] ++ mid) ++ [msgNewKeys]) = some st →
        st = { mode := .strictKex, phase := .postNewKeys, seq := 0 }) ∧
    (∃ c' j,
      findFirstCiphertextMismatch (encryptPostNewKeys E () 0 [false, true]) [true] =
        some (c', j) ∧
      NonceCipher.Forgery.mk c' () (postNewKeysSeq 0 j) ∉
        honestPostNewKeysRecords E () 0 [false, true] ∧
      (E.decrypt () c' () (postNewKeysSeq 0 j)).isSome = true) := by
  refine ⟨fun _ _ => strictKex_run_ending_newKeys_seq_zero, ?_⟩
  exact strictKex_prefixTruncation_yields_fresh_forgery (fun _ _ _ _ => rfl) ()
    (preTx := [msgKexInit, msgKexHybridInit, msgNewKeys, msgServiceRequest, msgKexInit,
      msgKexHybridInit])
    (preRx := [msgKexInit, msgKexHybridInit, msgNewKeys, msgExtInfo, msgKexInit,
      msgKexHybridInit])
    (stTx := { mode := .strictKex, phase := .postNewKeys, seq := 0 })
    (stRx := { mode := .strictKex, phase := .postNewKeys, seq := 0 })
    (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-! ### 4. Joint-satisfiability & non-vacuity witnesses for all reductions and counterexamples -/

/-- Trivial length-preserving `NonceCipher` used strictly as a concrete witness that the
non-cryptographic hypotheses of our defensive counterexamples are jointly satisfiable. -/
private def witnessIdCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt _ msg _ _ := msg
  decrypt _ ct _ _ := some ct

private theorem witnessIdCipher_correct : witnessIdCipher.Correct :=
  fun _ _ _ _ => rfl

/-- Zero-expansion regression guard: no `NonceCipher.Correct` cipher family with zero ciphertext
expansion (`CiphertextLengthLE ... id`) can satisfy `NonceCipher.CiphertextIntegrity` on
`validMsg = validNonce = fun _ _ => true`. On every supported key `k`, `encrypt k [] [] [] = []`
forces `decrypt k [] [] [] = some []`, so the 0-query forger outputting `some ⟨[], [], []⟩` wins
`ciGame` with exact probability `1`. -/
theorem not_ciphertextIntegrity_of_correct_zeroExpansion
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    (hCorr : ∀ n, (E n).Correct)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (fun _ => true) (fun _ => true) id) :
    ¬ NonceCipher.CiphertextIntegrity E sampleKey (fun _ _ => true) (fun _ _ => true) := by
  let emptyForger : ℕ → List Bool →
      FunctionOracleComp Unit (Option (NonceCipher.Forgery (List Bool) (List Bool) (List Bool))) :=
    fun _ _ => pure (some ⟨[], [], []⟩)
  have hA : IsOraclePPT (encSilentOption (NonceCipher.encForgery encBits encBits encBits))
      emptyForger := by
    realize_ppt [emptyForger]
  intro hCI
  have hneg := hCI.negligible emptyForger hA
  have hsucc : ∀ n, Game.succProbability (ProbComp.eval ((E n).ciGame (sampleKey n)
      (fun _ => true) (fun _ => true) (emptyForger n []))) = 1 := by
    intro n
    have heval : ProbComp.eval ((E n).ciGame (sampleKey n)
        (fun _ => true) (fun _ => true) (emptyForger n [])) = PMF.pure true := by
      simp only [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment, emptyForger,
        NonceCipher.encQueryCodec.runWith_adapt, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine (PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans (PMF.bind_const _ _)
      have hlen : ((E n).encrypt k [] [] []).length ≤ 0 := hct n k hk [] [] [] rfl rfl
      have henc : (E n).encrypt k [] [] [] = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      have hdec : (E n).decrypt k [] [] [] = some [] := by
        simpa only [henc] using hCorr n k [] [] []
      simp [NonceCipher.intCtxtWins_some, hdec]
    rw [heval]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hneg.congr hsucc)

/-- Concrete `n`-bit-expanding PRF-tagged `NonceCipher`: prepends `F k (delimit m ++ delimit ad ++
nonce)` as a `k.length`-bit authentication tag to plaintext `m` and verifies it on decryption. -/
private def prfTaggedCipher (F : List Bool → List Bool → List Bool) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m ad nonce := F k (delimit m ++ delimit ad ++ nonce) ++ m
  decrypt k ct ad nonce :=
    if ct.length < k.length then none
    else
      let tag := ct.take k.length
      let msg := ct.drop k.length
      if tag == F k (delimit msg ++ delimit ad ++ nonce) then some msg else none

private theorem prfTaggedCipher_correct {F : List Bool → List Bool → List Bool}
    (hLen : ∀ k q, (F k q).length = k.length) :
    (prfTaggedCipher F).Correct := by
  intro k m ad nonce
  have htl : (F k (delimit m ++ delimit ad ++ nonce)).length = k.length := hLen k _
  have hge : ¬ ((F k (delimit m ++ delimit ad ++ nonce) ++ m).length < k.length) := by
    simp only [List.length_append, htl]
    omega
  simp only [prfTaggedCipher, hge, ↓reduceIte, List.take_left' htl, List.drop_left' htl,
    beq_self_eq_true]

private theorem prfTaggedCipher_ctLen {F : List Bool → List Bool → List Bool}
    (hLen : ∀ k q, (F k q).length = k.length) (n : ℕ) :
    (prfTaggedCipher F).CiphertextLengthLE (BitString.sampleList n) (fun _ => true) (fun _ => true)
      (fun l => l + n) := by
  intro k hk m ad nonce _ _
  have hkLen : k.length = n :=
    BitString.length_of_mem_support_uniformList (by rwa [BitString.eval_sampleList] at hk)
  simp only [prfTaggedCipher, List.length_append, hLen, hkLen]
  omega

/-- Concrete non-cryptographic witness showing that key sampling (`IsPPTOn`), polynomial-time
encryption, `NonceCipher.Correct`, and `CiphertextLengthLE ... (fun l => l + n)` are jointly
satisfied by the `n`-bit-expanding `prfTaggedCipher (fun k _ => k)`. -/
theorem witness_expandingCipher_nonCrypto :
    IsPPTOn encUnary encBits BitString.sampleList ∧
    ComputableInPolyTime
      (fun ((_, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (prfTaggedCipher (fun key _ => key)).encrypt k m ad nonce)
      (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits ∧
    (∀ _ : ℕ, (prfTaggedCipher (fun key _ => key)).Correct) ∧
    (∀ n, (prfTaggedCipher (fun key _ => key)).CiphertextLengthLE (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (fun l => l + n)) :=
  ⟨isPPTOn_sampleList, by realize_ppt [prfTaggedCipher],
    fun _ => prfTaggedCipher_correct (fun _ _ => rfl),
    prfTaggedCipher_ctLen (fun _ _ => rfl)⟩

/-- Stateless oracle handler translating `ciGame` encryption queries on `prfTaggedCipher F` into
direct `macEufCmaGameOn` tagging queries. -/
private noncomputable def ciToMacHandler (n : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match NonceCipher.decodeEncQuery req.2 with
  | none => pure []
  | some q =>
    (fun tag => encSilentOption encBits (some (tag ++ q.msg))) <$>
      (List.take n <$> ProbOracleComp.query ((), req.2))

/-- Explicit uniform strict oracle-PPT reduction from `ciGame` of `prfTaggedCipher F` to
`macEufCmaGameOn (fun _ _ => true) F`. -/
private noncomputable def ciToMacForger
    (A : ℕ → List Bool →
      FunctionOracleComp Unit (Option (NonceCipher.Forgery (List Bool) (List Bool) (List Bool)))) :
    Forger :=
  fun n _ => do
    let out ← ProbOracleComp.simulate (ciToMacHandler n) (A n [])
    match out with
    | some f => return (delimit (f.ct.drop n) ++ delimit f.ad ++ f.nonce, f.ct.take n)
    | none => return ([], [])

private theorem isOraclePPT_ciToMacForger
    {A : ℕ → List Bool →
      FunctionOracleComp Unit (Option (NonceCipher.Forgery (List Bool) (List Bool) (List Bool)))}
    (hA : IsOraclePPT (encSilentOption (NonceCipher.encForgery encBits encBits encBits)) A) :
    IsOraclePPT (encProd encBits encBits) (ciToMacForger A) := by
  have hhandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd encUnary encBits) (encFinEnum Unit)) encBits
      (fun ((n, _), req) => ciToMacHandler n req) := by
    have hEq : (fun p : (ℕ × List Bool) × Unit × List Bool => ciToMacHandler p.1.1 p.2) =
        fun p =>
          let msg := undelimit p.2.2
          let rest := dropDelimited p.2.2
          let ad := undelimit rest
          let nonce := dropDelimited rest
          if delimit msg ++ delimit ad ++ nonce == p.2.2 then
            (fun tag => encSilentOption encBits (some (tag ++ msg))) <$>
              (List.take p.1.1 <$> ProbOracleComp.query ((), p.2.2))
          else pure [] := by
      funext ⟨⟨n, _⟩, ⟨⟨⟩, w⟩⟩
      simp only [ciToMacHandler, NonceCipher.decodeEncQuery_eq_ite]
      split_ifs <;> rfl
    rw [hEq]
    realize_ppt [encStatelessHandlerCall]
  have _ := hA.isOraclePPTOn_simulate
    (input := encProd encUnary encBits)
    (operationEncoding := encFinEnum Unit)
    (handler := fun (n, _) => ciToMacHandler n)
    (prepare := fun (n, _) => (n, ([] : List Bool)))
    (by realize_ppt) hhandler
  realize_ppt [ciToMacForger]

private theorem ciToMac_coupled_win_le {F : List Bool → List Bool → List Bool}
    (hLen : ∀ k q, (F k q).length = k.length) {n : ℕ} {k : List Bool} (hkLen : k.length = n)
    (prog : FunctionOracleComp Unit
      (Option (NonceCipher.Forgery (List Bool) (List Bool) (List Bool))))
    (st : NonceCipher.IntCtxtState (List Bool) (List Bool) (List Bool)) (queried : List (List Bool))
    (hc : st.ok = true → ∀ w ∈ queried,
      ∃ q : NonceCipher.EncQuery (List Bool) (List Bool) (List Bool),
        w = NonceCipher.encEncQuery encBits encBits encBits q ∧
        ⟨F k w ++ q.msg, q.ad, q.nonce⟩ ∈ st.log) :
    ((ProbOracleComp.runWith
      (NonceCipher.encQueryCodec.functionOracle
        (m := StateT (NonceCipher.IntCtxtState (List Bool) (List Bool) (List Bool)) PMF)
        fun q s =>
          ProbComp.eval ((prfTaggedCipher F).intCtxtOracle (fun _ => true) (fun _ => true) k q s))
      prog st).map fun x => (prfTaggedCipher F).intCtxtWins (fun _ => true) k x.1 x.2) true ≤
    ((ProbOracleComp.runWith
      (fun req => ProbOracleComp.runWith
        (fun r s => ProbComp.eval (macSigningOracleOn (fun _ _ => true) F n k r s))
        (ciToMacHandler n req))
      prog queried).map fun x =>
        match x.1 with
        | some f => !x.2.contains (delimit (f.ct.drop n) ++ delimit f.ad ++ f.nonce) &&
            (F k (delimit (f.ct.drop n) ++ delimit f.ad ++ f.nonce) == f.ct.take n)
        | none => !x.2.contains [] && (F k [] == [])) true := by
  set ciO : Unit × List Bool →
      StateT (NonceCipher.IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    NonceCipher.encQueryCodec.functionOracle fun q s =>
      ProbComp.eval ((prfTaggedCipher F).intCtxtOracle (fun _ => true) (fun _ => true) k q s)
  set macO : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
    fun req => ProbOracleComp.runWith
      (fun r s => ProbComp.eval (macSigningOracleOn (fun _ _ => true) F n k r s))
      (ciToMacHandler n req)
  have hdead (p : FunctionOracleComp Unit _) (s : NonceCipher.IntCtxtState _ _ _)
      (hs : s.ok = false) :
      ((ProbOracleComp.runWith ciO p s).map
        fun x => (prfTaggedCipher F).intCtxtWins (fun _ => true) k x.1 x.2) true = 0 := by
    have hp : (ProbOracleComp.runWith ciO p s).map
        (fun x => (prfTaggedCipher F).intCtxtWins (fun _ => true) k x.1 x.2) = PMF.pure false :=
      Probability.PMF.map_eq_pure_iff.mpr fun ⟨out, t⟩ hm => by
        have hok : t.ok = false := ProbOracleComp.runWith_invariant ciO (·.ok = false)
          (fun req u hu _ u' h => by
            dsimp only [ciO] at h
            cases hd : NonceCipher.encQueryCodec.decodeQuery req with
            | none =>
              rw [NonceCipher.encQueryCodec.functionOracle_stateT_of_none _ hd] at h
              simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
              exact h.2 ▸ hu
            | some q =>
              rw [NonceCipher.encQueryCodec.functionOracle_stateT_of_some _ hd] at h
              simp only [NonceCipher.intCtxtOracle, hu, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte, pmf_norm, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
              exact h.2 ▸ rfl) p s hs out t hm
        cases out <;> simp [NonceCipher.intCtxtWins, hok]
    simp [hp]
  induction prog using ProbOracleComp.induction generalizing st queried with
  | pure out =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    cases out with
    | none => simp [NonceCipher.intCtxtWins_none]
    | some f =>
      by_cases hw : (prfTaggedCipher F).intCtxtWins (fun _ => true) k (some f) st = true
      · obtain ⟨⟨⟨hok, -⟩, hnotIn⟩, hdec⟩ :
            ((st.ok = true ∧ True) ∧ f ∉ st.log) ∧
              ((prfTaggedCipher F).decrypt k f.ct f.ad f.nonce).isSome = true := by
          simpa only [NonceCipher.intCtxtWins_some, Bool.and_eq_true, decide_eq_true_eq] using hw
        simp only [prfTaggedCipher, hkLen] at hdec
        split_ifs at hdec with hlt htag
        · simp at hdec
        · have htagEq := beq_iff_eq.mp htag
          have hfresh : delimit (f.ct.drop n) ++ delimit f.ad ++ f.nonce ∉ queried :=
            fun hmem => by
              obtain ⟨q, hqEq, hlog⟩ := hc hok _ hmem
              have hq := ((NonceCipher.encEncQuery encBits encBits encBits).injective (by
                rw [← hqEq]
                simp only [NonceCipher.encEncQuery_apply, NonceCipher.encEncQueryFields,
                  encProd_apply, encBits_apply, List.append_assoc] :
                NonceCipher.encEncQuery encBits encBits encBits ⟨f.ct.drop n, f.ad, f.nonce⟩ =
                  NonceCipher.encEncQuery encBits encBits encBits q)).symm
              subst hq
              exact hnotIn (by simpa only [← hqEq, ← htagEq, List.take_append_drop] using hlog)
          have hcont :
              queried.contains (delimit (f.ct.drop n) ++ delimit f.ad ++ f.nonce) = false :=
            Bool.eq_false_iff.mpr fun hm => hfresh (List.contains_iff_mem.mp hm)
          simp only [hw, hcont, Bool.not_false, htagEq, beq_self_eq_true, Bool.and_self, le_rfl]
        · simp at hdec
      · simp [Bool.eq_false_iff.mpr hw]
  | sample_bind m next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact PMF.bind_apply_mono_on_support _ true fun i _ => ih i st queried hc
  | query_bind req next ih =>
    by_cases hok : st.ok = true
    · rcases req with ⟨⟨⟩, word⟩
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      cases hdec : NonceCipher.decodeEncQuery word with
      | none =>
        rw [show ciO ((), word) st = PMF.pure ([], st) from
              NonceCipher.encQueryCodec.functionOracle_stateT_of_none _
                (by simp [NonceCipher.encQueryCodec, hdec]) st,
            show macO ((), word) queried = PMF.pure ([], queried) by
              simp [macO, ciToMacHandler, hdec, ProbOracleComp.runWith_pure],
            PMF.map_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_bind]
        exact ih [] st queried hc
      | some q =>
        have hdec' : NonceCipher.encQueryCodec.decodeQuery ((), word) = some q := by
          simp [NonceCipher.encQueryCodec, hdec]
        have hword : word = delimit q.msg ++ delimit q.ad ++ q.nonce := by
          simpa only [NonceCipher.encEncQuery_apply, NonceCipher.encEncQueryFields,
            encProd_apply, encBits_apply, List.append_assoc] using
            ((NonceCipher.decodeEncQuery_eq_some_iff word q).mp hdec).symm
        by_cases hfresh : q.nonce ∉ st.seen
        · have htl : (F k word).length = n := by rw [hLen, hkLen]
          have hL : ciO ((), word) st = PMF.pure
              (encSilentOption encBits (some (F k word ++ q.msg)),
                ⟨true, q.nonce :: st.seen,
                  ⟨F k word ++ q.msg, q.ad, q.nonce⟩ :: st.log⟩) := by
            dsimp only [ciO]
            rw [NonceCipher.encQueryCodec.functionOracle_stateT_of_some _ hdec']
            simp only [NonceCipher.intCtxtOracle, hok, hfresh, not_false_eq_true, decide_true,
              Bool.and_self, ↓reduceIte, prfTaggedCipher, hword, pmf_norm,
              NonceCipher.encQueryCodec]
          have hR : macO ((), word) queried = PMF.pure
              (encSilentOption encBits (some (F k word ++ q.msg)), word :: queried) := by
            simp only [macO, ciToMacHandler, hdec, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, macSigningOracleOn, macChannelSigningOracleOn,
              ↓reduceIte, pmf_norm, Prod.map_apply, id_eq, List.take_of_length_le htl.le]
          rw [hL, hR, PMF.map_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_bind]
          refine ih _ _ _ fun _ w hw => ?_
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact ⟨q, ((NonceCipher.decodeEncQuery_eq_some_iff w q).mp hdec).symm,
              List.mem_cons_self⟩
          · obtain ⟨q', hq', hlog'⟩ := hc hok w hmem
            exact ⟨q', hq', List.mem_cons_of_mem _ hlog'⟩
        · rw [show ciO ((), word) st = PMF.pure ([], ⟨false, st.seen, st.log⟩) by
                dsimp only [ciO]
                rw [NonceCipher.encQueryCodec.functionOracle_stateT_of_some _ hdec']
                simp only [NonceCipher.intCtxtOracle, hok, hfresh, decide_false, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, pmf_norm, NonceCipher.encQueryCodec,
                  encSilentOption_none],
              PMF.map_bind, PMF.pure_bind, hdead _ _ rfl]
          exact bot_le
    · rw [hdead _ _ (Bool.eq_false_iff.mpr hok)]
      exact bot_le

/-- Conditional `CiphertextIntegrity` of the concrete `n`-bit-expanding `prfTaggedCipher F` under
`PseudorandomFunctionOn (fun _ _ => true) id F` (reusing `succProbability_macEufCmaGameOn_le` from
`MAC/PRF.lean`). -/
theorem prfTaggedCipher_ciphertextIntegrity {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) :
    NonceCipher.CiphertextIntegrity (fun _ => prfTaggedCipher F) BitString.sampleList
      (fun _ _ => true) (fun _ _ => true) := by
  refine NonceCipher.CiphertextIntegrity.of_negligible fun A hA => ?_
  have hMacA : IsOraclePPT (encProd encBits encBits) (ciToMacForger A) :=
    isOraclePPT_ciToMacForger hA
  have hPrfA := isOraclePPT_macToPrfOnDistinguisher (valid := fun _ _ => true) (outLen := id)
    (by realize_ppt) ComputableInPolyTime.id' hMacA
  have hAdvNeg := hF.secure _ hPrfA
  have hBound : ∀ n, Game.succProbability (ProbComp.eval ((prfTaggedCipher F).ciGame
      (BitString.sampleList n) (fun _ => true) (fun _ => true) (A n []))) ≤
      Game.succProbability (ProbComp.eval (macEufCmaGameOn (fun _ _ => true) F
        (ciToMacForger A) n)) := by
    intro n
    apply Game.succProbability_mono
    simp only [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment, macEufCmaGameOn,
      ciToMacForger, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      NonceCipher.encQueryCodec.runWith_adapt, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate, Bool.true_and]
    refine PMF.bind_apply_mono_on_support _ true fun k hk => ?_
    have hkLen := BitString.length_of_mem_support_uniformList hk
    have hstep := ciToMac_coupled_win_le (fun key q => hF.length_eq key q rfl) hkLen
      (A n []) ⟨true, [], []⟩ [] (by simp)
    refine hstep.trans_eq ?_
    simp only [PMF.map, PMF.bind_bind]
    refine congrArg (fun μ : PMF Bool => μ true)
      (PMF.bind_congr_on_support _ _ _ fun ⟨out, qs⟩ _ => ?_)
    cases out <;> simp [ProbOracleComp.runWith_pure, PMF.pure_bind]
  negligible using fun n =>
    (hBound n).trans (succProbability_macEufCmaGameOn_le
      (valid := fun _ _ => true) (outLen := id) (fun k q _ => hF.length_eq k q rfl)
      (ciToMacForger A) n)

private theorem polyTime_seqnoToNonce12_bits :
    ComputableInPolyTime (fun p : ℕ × ℕ => encFixedBytes 12 (seqnoToNonce12 p.2))
      (encProd encUnary encUnary) encBits := by
  have hnat : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % 2 ^ 64)
      (encProd encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_mod_two_pow
      (ComputableInDegree.unaryToNat.computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encUnary))
      (ComputableInPolyTime.const 64)
  exact ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.natToFixedBytesBE 12).comp hnat)

/-- Non-vacuity witness for `not_sshPrefixTruncSecure_legacy`: all hypotheses are jointly
satisfied on `witnessIdCipher`. -/
theorem witness_not_sshPrefixTruncSecure_legacy :
    ¬ SSHPrefixTruncSecure .legacy
      (fun _ => witnessIdCipher)
      (fun _ => pure [])
      (fun _ _ => true)
      (fun _ j => encFixedBytes 12 (seqnoToNonce12 j)) := by
  refine not_sshPrefixTruncSecure_legacy
    (extInfoMsg := fun _ => [false]) (nextMsg := fun _ => [true]) (ctBound := fun _ l => l)
    (fun _ => witnessIdCipher_correct)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by decide) ?_
  intro n k _
  simp [witnessIdCipher]

/-- Parametric non-vacuity witness for `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`:
discharges all non-cryptographic premises (`hvalidP`, `hseqP`, `hctP`, `hseqValid`, `hseqInj`) for
OpenSSH's fixed-width 96-bit big-endian sequence nonce `encFixedBytes 12 (seqnoToNonce12 j)` and
`n`-bit-expanding ciphertext length bound `fun n l => l + n`. Here `hCorr`, `hct`, and `hCI` are
assumed cipher-family premises (leaving room for an `n`-bit tag; see
`witness_strictKex_prfTaggedCipher` for a concrete PRF-backed instantiation). -/
theorem witness_strictKex_hypotheses_jointly_satisfiable
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    (hCorr : ∀ n, (E n).Correct)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (fun _ => true) (fun _ => true)
      (fun l => l + n))
    (hCI : NonceCipher.CiphertextIntegrity E sampleKey (fun _ _ => true) (fun _ _ => true)) :
    SSHPrefixTruncSecure .strictKex E sampleKey (fun _ _ => true)
      (fun _ j => encFixedBytes 12 (seqnoToNonce12 j)) :=
  sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity
    (validNonce := fun _ _ => true) (ctBound := fun n l => l + n)
    hCorr (by realize_ppt) polyTime_seqnoToNonce12_bits (by realize_ppt)
    (fun _ _ _ => rfl)
    (fun _ _ _ hi hj heq =>
      seqnoToNonce12_injective_lt (lt_trans hi (by decide)) (lt_trans hj (by decide))
        ((encFixedBytes 12).injective heq))
    hct hCI

/-- Concrete PRF-backed non-vacuity witness for
`sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`: exhibits the concrete `n`-bit-expanding
`prfTaggedCipher F` with 96-bit big-endian sequence nonces `seqnoToNonce12`, discharging
correctness, `CiphertextLengthLE ... (fun l => l + n)`, and `CiphertextIntegrity` conditionally on
a single `PseudorandomFunctionOn (fun _ _ => true) id F` assumption. -/
theorem witness_strictKex_prfTaggedCipher
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) :
    SSHPrefixTruncSecure .strictKex (fun _ => prfTaggedCipher F) BitString.sampleList
      (fun _ _ => true) (fun _ j => encFixedBytes 12 (seqnoToNonce12 j)) :=
  witness_strictKex_hypotheses_jointly_satisfiable
    (fun _ => prfTaggedCipher_correct (fun k q => hF.length_eq k q rfl))
    (prfTaggedCipher_ctLen (fun k q => hF.length_eq k q rfl))
    (prfTaggedCipher_ciphertextIntegrity hF)

private theorem sampleListPair_fst_length {n : ℕ} {enc : List Bool × List Bool}
    (henc : enc ∈ (ProbComp.eval (do let s ← BitString.sampleList n; return (s, s))).support) :
    enc.1.length = n := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at henc
  obtain ⟨s, hs, rfl⟩ := henc
  exact BitString.length_of_mem_support_uniformList hs

/-- Concrete `HybridKexScheme` with a growing session-key length schedule (`skLen n = n + 1`) and
all-zero session KDF (`0^(k.length + 1)`) witnessing both `Efficient` and
`not_sshHybridKexSecure_constKdf`. -/
private noncomputable def witnessConstKdfScheme : HybridKexScheme where
  pqKeyGen n := do
    let s ← BitString.sampleList n
    return (s, s)
  pqEncaps n _ := do
    let s ← BitString.sampleList n
    return (s, s)
  clKeyGen n := do
    let s ← BitString.sampleList n
    return (s, s)
  clEncaps n _ := do
    let s ← BitString.sampleList n
    return (s, s)
  combine ssPQ _ := ssPQ
  sessionKDF k _ := List.replicate (k.length + 1) false
  context _ := []
  skLen n := n + 1

theorem witness_constKdfScheme_efficient : witnessConstKdfScheme.Efficient where
  pqKeyGen := by realize_ppt [witnessConstKdfScheme]
  pqEncaps := by realize_ppt [witnessConstKdfScheme]
  clKeyGen := by realize_ppt [witnessConstKdfScheme]
  clEncaps := by realize_ppt [witnessConstKdfScheme]
  combine := by realize_ppt [witnessConstKdfScheme]
  sessionKDF := by realize_ppt [witnessConstKdfScheme]
  context := by realize_ppt [witnessConstKdfScheme]
  skLen := by realize_ppt [witnessConstKdfScheme]

theorem witness_not_sshHybridKexSecure_constKdf :
    ¬ SSHHybridKexSecure witnessConstKdfScheme :=
  not_sshHybridKexSecure_constKdf
    witness_constKdfScheme_efficient.skLen
    (fun _ => by dsimp [witnessConstKdfScheme]; omega)
    (fun _ _ _ _ _ _ hpqE _ _ => sampleListPair_fst_length hpqE)
    (fun _ _ _ hk => by simp [witnessConstKdfScheme, hk])

/-- Concrete `HybridKexScheme` dropping `ssPQ` with a leaking classical leg witnessing
`not_sshHybridKexSecure_clOnlyCombiner`. -/
private noncomputable def witnessClOnlyBrokenScheme : HybridKexScheme where
  pqKeyGen n := do
    let s ← BitString.sampleList n
    return (s, s)
  pqEncaps n _ := do
    let s ← BitString.sampleList n
    return (s, s)
  clKeyGen n := do
    let s ← BitString.sampleList n
    return (s, s)
  clEncaps n _ := do
    let s ← BitString.sampleList n
    return (s, s)
  combine _ ssCL := ssCL
  sessionKDF k _ := padOrTruncBits 8 k
  context _ := []
  skLen _ := 8

theorem witness_not_sshHybridKexSecure_clOnlyCombiner :
    ¬ SSHHybridKexSecure witnessClOnlyBrokenScheme := by
  refine not_sshHybridKexSecure_clOnlyCombiner
    (by realize_ppt [witnessClOnlyBrokenScheme, padOrTruncBits])
    (fun _ => by dsimp [witnessClOnlyBrokenScheme]; omega)
    (fun _ _ => rfl) ?_
  intro n pk enc henc
  simp only [witnessClOnlyBrokenScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at henc
  obtain ⟨s, _, rfl⟩ := henc
  rfl

/-- Concrete single `HybridKexScheme` using symmetric bitwise XOR (`List.zipWith Bool.xor`) as its
combiner, jointly witnessing `Efficient`, both `n`-bit shared-secret length invariants, and both
left and right restricted dual-PRF length laws (`q.length = k.length → (combine k q).length =
k.length` and `q.length = k.length → (combine q k).length = k.length`) simultaneously on one
scheme, as well as both `advantage_sshHybridKex_le_pq` and `advantage_sshHybridKex_le_cl`. -/
private noncomputable def witnessXorDualScheme : HybridKexScheme where
  pqKeyGen n := do let s ← BitString.sampleList n; return (s, s)
  pqEncaps n _ := do let s ← BitString.sampleList n; return (s, s)
  clKeyGen n := do let s ← BitString.sampleList n; return (s, s)
  clEncaps n _ := do let s ← BitString.sampleList n; return (s, s)
  combine a b := List.zipWith Bool.xor a b
  sessionKDF k _ := k
  context _ := []
  skLen := id

/-- Concrete joint non-vacuity witness for `witnessXorDualScheme`: simultaneously satisfies
`Efficient`, both `n`-bit shared-secret length invariants, and both left and right fixed-width
combiner PRF length laws on a single fixed scheme. -/
theorem witness_xorDualScheme_joint_dualPRF_laws :
    witnessXorDualScheme.Efficient ∧
    (∀ n, ∀ keys ∈ (ProbComp.eval (witnessXorDualScheme.pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (witnessXorDualScheme.pqEncaps n keys.1)).support,
      enc.1.length = n) ∧
    (∀ n, ∀ keys ∈ (ProbComp.eval (witnessXorDualScheme.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (witnessXorDualScheme.clEncaps n keys.1)).support,
      enc.1.length = n) ∧
    (∀ k q, (q.length == k.length) = true →
      (witnessXorDualScheme.combine k q).length = id k.length) ∧
    (∀ k q, (q.length == k.length) = true →
      (witnessXorDualScheme.combine q k).length = id k.length) := by
  refine ⟨?_, fun _ _ _ _ henc => sampleListPair_fst_length henc,
    fun _ _ _ _ henc => sampleListPair_fst_length henc, ?_, ?_⟩
  · exact
      { pqKeyGen := by realize_ppt [witnessXorDualScheme]
        pqEncaps := by realize_ppt [witnessXorDualScheme]
        clKeyGen := by realize_ppt [witnessXorDualScheme]
        clEncaps := by realize_ppt [witnessXorDualScheme]
        combine := ComputableInPolyTime.bitsZipWith Bool.xor
        sessionKDF := by realize_ppt [witnessXorDualScheme]
        context := by realize_ppt [witnessXorDualScheme]
        skLen := by realize_ppt [witnessXorDualScheme] }
  · intro k q hq
    have heq := beq_iff_eq.mp hq
    simp [witnessXorDualScheme, heq]
  · intro k q hq
    have heq := beq_iff_eq.mp hq
    simp [witnessXorDualScheme, heq]

/-- Negative combiner boundary witness: a length-doubling concatenation combiner `fun a b => a ++ b`
violates the `id` output-length law of `PseudorandomFunctionOn (fun n q => q.length == n) id`. -/
theorem witness_expandingCombiner_not_prfOn_id :
    ¬ PseudorandomFunctionOn (fun n q => q.length == n) id
        (fun a b : List Bool => a ++ b) := by
  intro hPRF
  have hlen := hPRF.length_eq [false] [true] rfl
  simp at hlen

/-- Negative regression guard: no combiner `combine : List Bool → List Bool → List Bool` can
satisfy both left and right unrestricted `PseudorandomFunctionOn (fun _ _ => true) id`
simultaneously, because `(combine [] [false]).length` cannot equal both `0` and `1`. Restricting
the combiner PRF domain to `n`-bit queries (`fun n q => q.length == n`) resolves this
obstruction. -/
theorem not_dualPRF_unrestricted (combine : List Bool → List Bool → List Bool) :
    ¬ (PseudorandomFunctionOn (fun _ _ => true) id combine ∧
      PseudorandomFunctionOn (fun _ _ => true) id (fun k q => combine q k)) := by
  rintro ⟨hL, hR⟩
  have h0 := hL.length_eq [] [false] rfl
  have h1 := hR.length_eq [false] [] rfl
  simp only [List.length_nil, List.length_cons, id_eq] at h0 h1
  omega

/-- Unconditional concrete non-vacuity witness for both 3-hop concrete bounds
`advantage_sshHybridKex_le_pq` and `advantage_sshHybridKex_le_cl` on the single fixed dual-PRF
scheme `witnessXorDualScheme`. -/
theorem witness_advantage_sshHybridKex_le (D : Distinguisher) (n : ℕ) :
    (Game.advantage (ProbComp.eval (sshHybridKexRealGame witnessXorDualScheme D n))
        (ProbComp.eval (sshHybridKexIdealGame witnessXorDualScheme D n)) ≤
      Game.advantage
        (ProbComp.eval (Encryption.kemRealGame witnessXorDualScheme.pqKeyGen
          witnessXorDualScheme.pqEncaps (sshKexToPQKEM witnessXorDualScheme D) n))
        (ProbComp.eval (Encryption.kemIdealGame id witnessXorDualScheme.pqKeyGen
          witnessXorDualScheme.pqEncaps (sshKexToPQKEM witnessXorDualScheme D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun m q => q.length == m) witnessXorDualScheme.combine
          (sshKexToLeftCombPRF witnessXorDualScheme D) n))
        (ProbComp.eval (prfIdealGameOn (fun m q => q.length == m) id
          (sshKexToLeftCombPRF witnessXorDualScheme D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun _ _ => true) witnessXorDualScheme.sessionKDF
          (sshKexToSessionKDF witnessXorDualScheme D) n))
        (ProbComp.eval (prfIdealGameOn (fun _ _ => true) witnessXorDualScheme.skLen
          (sshKexToSessionKDF witnessXorDualScheme D) n))) ∧
    (Game.advantage (ProbComp.eval (sshHybridKexRealGame witnessXorDualScheme D n))
        (ProbComp.eval (sshHybridKexIdealGame witnessXorDualScheme D n)) ≤
      Game.advantage
        (ProbComp.eval (Encryption.kemRealGame witnessXorDualScheme.clKeyGen
          witnessXorDualScheme.clEncaps (sshKexToCLKEM witnessXorDualScheme D) n))
        (ProbComp.eval (Encryption.kemIdealGame id witnessXorDualScheme.clKeyGen
          witnessXorDualScheme.clEncaps (sshKexToCLKEM witnessXorDualScheme D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun m q => q.length == m)
          (fun k q => witnessXorDualScheme.combine q k)
          (sshKexToRightCombPRF witnessXorDualScheme D) n))
        (ProbComp.eval (prfIdealGameOn (fun m q => q.length == m) id
          (sshKexToRightCombPRF witnessXorDualScheme D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun _ _ => true) witnessXorDualScheme.sessionKDF
          (sshKexToSessionKDF witnessXorDualScheme D) n))
        (ProbComp.eval (prfIdealGameOn (fun _ _ => true) witnessXorDualScheme.skLen
          (sshKexToSessionKDF witnessXorDualScheme D) n))) :=
  ⟨advantage_sshHybridKex_le_pq witnessXorDualScheme D n
      (fun _ _ _ henc => sampleListPair_fst_length henc)
      (fun k q hq => by simp [witnessXorDualScheme, hq]) (fun _ _ => rfl),
   advantage_sshHybridKex_le_cl witnessXorDualScheme D n
      (fun _ _ _ henc => sampleListPair_fst_length henc)
      (fun k q hq => by simp [witnessXorDualScheme, hq]) (fun _ _ => rfl)⟩

/-- Conditional joint-satisfiability witness for `sshHybridKexSecure_of_pq`: discharges
`HybridKexScheme.Efficient` and classical `n`-bit shared-secret length for concrete `clKeyGen`,
`clEncaps`, `context := fun _ => []`, and `skLen := id`. -/
theorem witness_sshHybridKexSecure_of_pq
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {combine sessionKDF : List Bool → List Bool → List Bool}
    (hpqKeyGen : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hpqEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hPQ : Encryption.KEMINDCPA id pqKeyGen pqEncaps)
    (hComb : PseudorandomFunctionOn (fun n q => q.length == n) id combine)
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) id sessionKDF) :
    SSHHybridKexSecure
      { pqKeyGen := pqKeyGen
        pqEncaps := pqEncaps
        clKeyGen := fun n => do let s ← BitString.sampleList n; return (s, s)
        clEncaps := fun n _ => do let s ← BitString.sampleList n; return (s, s)
        combine := combine
        sessionKDF := sessionKDF
        context := fun _ => []
        skLen := id } :=
  sshHybridKexSecure_of_pq
    { pqKeyGen := hpqKeyGen
      pqEncaps := hpqEncaps
      clKeyGen := by realize_ppt
      clEncaps := by realize_ppt
      combine := hComb.polyTime
      sessionKDF := hKdf.polyTime
      context := by realize_ppt
      skLen := by realize_ppt }
    (fun _ _ _ _ henc => sampleListPair_fst_length henc)
    hPQ hComb hKdf

/-- Conditional joint-satisfiability witness for `sshHybridKexSecure_of_cl`: discharges
`HybridKexScheme.Efficient` and PQ `n`-bit shared-secret length for concrete `pqKeyGen`,
`pqEncaps`, `context := fun _ => []`, and `skLen := id`. -/
theorem witness_sshHybridKexSecure_of_cl
    {clKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {clEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {combine sessionKDF : List Bool → List Bool → List Bool}
    (hclKeyGen : IsPPTOn encUnary (encProd encBits encBits) clKeyGen)
    (hclEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => clEncaps p.1 p.2))
    (hCL : Encryption.KEMINDCPA id clKeyGen clEncaps)
    (hComb : PseudorandomFunctionOn (fun n q => q.length == n) id (fun k q => combine q k))
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) id sessionKDF) :
    SSHHybridKexSecure
      { pqKeyGen := fun n => do let s ← BitString.sampleList n; return (s, s)
        pqEncaps := fun n _ => do let s ← BitString.sampleList n; return (s, s)
        clKeyGen := clKeyGen
        clEncaps := clEncaps
        combine := combine
        sessionKDF := sessionKDF
        context := fun _ => []
        skLen := id } :=
  sshHybridKexSecure_of_cl
    { pqKeyGen := by realize_ppt
      pqEncaps := by realize_ppt
      clKeyGen := hclKeyGen
      clEncaps := hclEncaps
      combine := hComb.polyTime.comp
        ((ComputableInPolyTime.snd encBits encBits).prod (ComputableInPolyTime.fst encBits encBits))
      sessionKDF := hKdf.polyTime
      context := by realize_ppt
      skLen := by realize_ppt }
    (fun _ _ _ _ henc => sampleListPair_fst_length henc)
    hCL hComb hKdf

/-- Conditional joint-satisfiability witness for `sshHybridKexSecure_bestOfBothWorlds` under a
**conjunctive** dual-PRF hypothesis `hCombL ∧ hCombR` on a single fixed combiner `combine` over the
fixed-width domain `fun n q => q.length == n` (see `witness_xorDualScheme_joint_dualPRF_laws` for
concrete joint satisfiability of the non-crypto efficiency and dual-length laws). -/
theorem witness_sshHybridKexSecure_of_dualPRF
    {pqKeyGen clKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps clEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {combine sessionKDF : List Bool → List Bool → List Bool}
    (hpqKeyGen : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hpqEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hclKeyGen : IsPPTOn encUnary (encProd encBits encBits) clKeyGen)
    (hclEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => clEncaps p.1 p.2))
    (hpqLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = n)
    (hclLen : ∀ n, ∀ keys ∈ (ProbComp.eval (clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (clEncaps n keys.1)).support, enc.1.length = n)
    (hCombL : PseudorandomFunctionOn (fun n q => q.length == n) id combine)
    (hCombR : PseudorandomFunctionOn (fun n q => q.length == n) id (fun k q => combine q k))
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) id sessionKDF)
    (hKEM : Encryption.KEMINDCPA id pqKeyGen pqEncaps ∨
      Encryption.KEMINDCPA id clKeyGen clEncaps) :
    SSHHybridKexSecure
      { pqKeyGen := pqKeyGen
        pqEncaps := pqEncaps
        clKeyGen := clKeyGen
        clEncaps := clEncaps
        combine := combine
        sessionKDF := sessionKDF
        context := fun _ => []
        skLen := id } :=
  sshHybridKexSecure_bestOfBothWorlds
    { pqKeyGen := hpqKeyGen
      pqEncaps := hpqEncaps
      clKeyGen := hclKeyGen
      clEncaps := hclEncaps
      combine := hCombL.polyTime
      sessionKDF := hKdf.polyTime
      context := by realize_ppt
      skLen := by realize_ppt }
    hpqLen hclLen hKdf
    (hKEM.imp (fun hPQ => ⟨hPQ, hCombL⟩) (fun hCL => ⟨hCL, hCombR⟩))

/-- Conditional joint-satisfiability witness for `sshHybridKexSecure_of_pq_or_ddh` under a
**conjunctive** dual-PRF hypothesis `hCombL ∧ hCombR` on a single fixed combiner `combine` over
the fixed-width domain `fun n q => q.length == n`, deriving `SSHHybridKexSecure` from the pure
hardness disjunction `KEMINDCPA id pqKeyGen pqEncaps ∨ (F.DDH ∧ F.SecureKDF)` (see
`witness_xorDualScheme_joint_dualPRF_laws` for concrete joint satisfiability of the non-crypto
efficiency and dual-length laws). -/
theorem witness_sshHybridKexSecure_of_pq_or_ddh
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {combine sessionKDF : List Bool → List Bool → List Bool}
    (hpqKeyGen : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hpqEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hpqLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = n)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hHLen : ∀ n (g : F.Carrier (d n)), (H (d n, F.encode (d n) g)).length = n)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hCombL : PseudorandomFunctionOn (fun n q => q.length == n) id combine)
    (hCombR : PseudorandomFunctionOn (fun n q => q.length == n) id (fun k q => combine q k))
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) id sessionKDF)
    (hEither :
      Encryption.KEMINDCPA id pqKeyGen pqEncaps ∨
      (F.DDH (fun n => PMF.pure (d n)) ∧ F.SecureKDF (fun n => PMF.pure (d n)) H id)) :
    SSHHybridKexSecure
      { pqKeyGen := pqKeyGen
        pqEncaps := pqEncaps
        clKeyGen := F.elGamalKeyGenProb d
        clEncaps := F.hashedElGamalEncapsProb H d
        combine := combine
        sessionKDF := sessionKDF
        context := fun _ => []
        skLen := id } :=
  sshHybridKexSecure_of_pq_or_ddh hpqKeyGen hpqEncaps hpqLen hH hHLen hd
    (by realize_ppt) hKdf
    (hEither.imp (fun hPQ => ⟨hPQ, hCombL⟩) (fun ⟨hDDH, hGroupKDF⟩ => ⟨hDDH, hGroupKDF, hCombR⟩))

/-- Non-vacuity witness for `not_ciphertextIntegrity_unauthenticatedLength`: all hypotheses are
jointly satisfied on `witnessIdCipher` at `lenBits := 32`. -/
theorem witness_not_ciphertextIntegrity_unauthenticatedLength :
    ¬ NonceCipher.CiphertextIntegrity
      (fun _ => sshUnauthLengthCipher 32 (fun _ nonce => nonce) witnessIdCipher)
      (sampleDualKey (fun _ => pure []))
      (fun _ => sshLHValidMsg 32 (fun _ => true))
      (fun _ _ => true) := by
  refine not_ciphertextIntegrity_unauthenticatedLength
    (msg := fun _ => List.replicate 32 false) (nonce := fun _ => List.replicate 32 true)
    (ctBound := fun _ l => l)
    (fun _ => witnessIdCipher_correct) (fun _ => by decide)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ => by simp) (fun _ => rfl) (fun _ => rfl) ?_
  intro n k _
  simp [sshUnauthLengthCipher, witnessIdCipher]

/-- Concrete PRF-backed non-vacuity witness for `sshLengthHiding_ciphertextIntegrity` and
`sshLengthHidingCipher_decrypt_encrypt`: contrasts directly with
`witness_not_ciphertextIntegrity_unauthenticatedLength` using the same dummy header map
`hdrPRF := fun _ nonce => nonce` and the concrete `n`-bit-expanding `prfTaggedCipher F` as
`mainAEAD`, requiring only `PseudorandomFunctionOn (fun _ _ => true) id F`. -/
theorem witness_sshLengthHiding_ciphertextIntegrity_prfTagged
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) :
    (∀ key msg ad nonce, 32 ≤ msg.length →
      (sshLengthHidingCipher 32 (fun _ nonce => nonce) (prfTaggedCipher F)).decrypt key
        ((sshLengthHidingCipher 32 (fun _ nonce => nonce) (prfTaggedCipher F)).encrypt
          key msg ad nonce) ad nonce = some msg) ∧
    NonceCipher.CiphertextIntegrity
      (fun _ => sshLengthHidingCipher 32 (fun _ nonce => nonce) (prfTaggedCipher F))
      (sampleDualKey BitString.sampleList)
      (fun _ => sshLHValidMsg 32 (fun _ => true))
      (fun _ _ => true) :=
  ⟨fun key msg ad nonce hlen =>
      sshLengthHidingCipher_decrypt_encrypt
        (prfTaggedCipher_correct (fun k q => hF.length_eq k q rfl)) key msg ad nonce hlen,
   sshLengthHiding_ciphertextIntegrity (lenBits := fun _ => 32) (mainCtBound := fun n l => l + n)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (prfTaggedCipher_ctLen (fun k q => hF.length_eq k q rfl))
      (prfTaggedCipher_ciphertextIntegrity hF)⟩

/-- Concrete witness that `sshLHValidPair` admits distinct synthetic 32-bit headers (`0x00000000`
vs `0xffffffff`, unlinked to the 2-bit payload lengths) on equal-length messages, while collapsing
to equal-length messages and rejecting unequal-length packets under an equal-length
`mainValidPair`. -/
theorem witness_sshLHValidPair_distinct_headers :
    sshLHValidPair 32 (fun m₀ m₁ => decide (m₀.length = m₁.length))
      (List.replicate 32 false ++ [true, false])
      (List.replicate 32 true ++ [false, true]) = true ∧
    (List.replicate 32 false ++ [true, false]).take 32 ≠
      (List.replicate 32 true ++ [false, true]).take 32 ∧
    sshLHValidPair 32 (fun m₀ m₁ => decide (m₀.length = m₁.length))
      (List.replicate 32 false ++ [true, false])
      (List.replicate 32 false ++ [true, false, true, false]) = false := by
  decide

/-- Parametric non-vacuity witness for `sshLengthHidingCipher_decrypt_encrypt`,
`sshLengthHiding_indcpaAD`, `sshLengthHiding_aead`, and `sshLengthHiding_intCtxt`: discharges all
non-cryptographic scheduling premises for `lenBits := 32` and the `n`-bit-expanding ciphertext
length bound `mainCtBound := fun n l => l + n` alongside `(hCorr : ∀ n, (mainAEAD n).Correct)`
(ruling out zero-expansion and non-decrypting degenerate ciphers; see
`witness_expandingCipher_nonCrypto` and `not_ciphertextIntegrity_of_correct_zeroExpansion`). -/
theorem witness_sshLengthHiding_aead_and_intCtxt
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    (hCorr : ∀ n, (mainAEAD n).Correct)
    (hsampleKey : IsPPTOn encUnary encBits sampleMainKey)
    (hmainEnc : ComputableInPolyTime
      (fun ((n, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (mainAEAD n).encrypt k m ad nonce)
      (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits)
    (hct : ∀ n, (mainAEAD n).CiphertextLengthLE (sampleMainKey n) (fun _ => true) (fun _ => true)
      (fun l => l + n))
    (hPRF : PseudorandomFunctionOn (fun _ _ => true) (fun _ => 32) hdrPRF)
    (hAEAD : NonceCipher.AEAD mainAEAD sampleMainKey
      (fun _ m₀ m₁ => decide (m₀.length = m₁.length)) (fun _ _ => true) (fun _ _ => true))
    (hInt : NonceCipher.INTCTXT mainAEAD sampleMainKey (fun _ _ => true) (fun _ _ => true)) :
    (∀ n key msg ad nonce, 32 ≤ msg.length →
      (sshLengthHidingCipher 32 hdrPRF (mainAEAD n)).decrypt key
        ((sshLengthHidingCipher 32 hdrPRF (mainAEAD n)).encrypt key msg ad nonce) ad nonce =
        some msg) ∧
    NonceCipher.INDCPAAD
      (fun n => sshLengthHidingCipher 32 hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun _ => sshLHValidPair 32 (fun m₀ m₁ => decide (m₀.length = m₁.length)))
      (fun _ _ => true) ∧
    NonceCipher.AEAD
      (fun n => sshLengthHidingCipher 32 hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun _ => sshLHValidPair 32 (fun m₀ m₁ => decide (m₀.length = m₁.length)))
      (fun _ => sshLHValidMsg 32 (fun _ => true))
      (fun _ _ => true) ∧
    NonceCipher.INTCTXT
      (fun n => sshLengthHidingCipher 32 hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun _ => sshLHValidMsg 32 (fun _ => true))
      (fun _ _ => true) := by
  refine ⟨fun n key msg ad nonce hlen =>
      sshLengthHidingCipher_decrypt_encrypt (hCorr n) key msg ad nonce hlen, ?_, ?_, ?_⟩
  · exact sshLengthHiding_indcpaAD (lenBits := fun _ => 32) (mainCtBound := fun n l => l + n)
      (by realize_ppt) hsampleKey hmainEnc (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun n k hk pay₀ pay₁ ad nonce _ _ b => by
        cases b with
        | false => exact (hct n k hk pay₀ ad nonce rfl rfl).trans (Nat.le_add_right _ _)
        | true => exact (hct n k hk pay₁ ad nonce rfl rfl).trans (Nat.le_add_left _ _))
      hPRF hAEAD.1
  · exact sshLengthHiding_aead (lenBits := fun _ => 32) (mainCtBound := fun n l => l + n)
      (by realize_ppt) hsampleKey hmainEnc (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun _ _ _ _ => ⟨rfl, rfl⟩) hct hPRF hAEAD
  · exact sshLengthHiding_intCtxt (lenBits := fun _ => 32) (mainCtBound := fun n l => l + n)
      (by realize_ppt) hPRF.polyTime (by realize_ppt) hct hInt

end Cslib.Tests.Crypto.SSH
