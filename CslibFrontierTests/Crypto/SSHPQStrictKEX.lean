/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SSH.HybridKEX
import CslibFrontier.Crypto.Protocols.SSH.StrictKEX
import CslibFrontier.Crypto.Protocols.SSH.HybridKEXSecurity
import CslibFrontier.Crypto.Protocols.SSH.LengthHidingSecurity
import CslibFrontier.Tactic.RealizePPT

/-!
# SSH PQ Hybrid KEX, Strict KEX (Terrapin), and Length-Hiding ChaCha20-Poly1305 Tests

Kernel-checked test vectors (via `decide` / `rfl`, zero `native_decide`) and joint-satisfiability /
non-vacuity witnesses for:

1. RFC 4251 / RFC 4253 binary packet framing and Strict KEX sequence-number state machine.
2. RFC 10042 (`mlkem768x25519-sha256`) and RFC 9941 (`sntrup761x25519-sha512`) hybrid KEX framing,
   all-zero X25519 rejection, combined shared secret `K = HASH(K_PQ ‖ K_CL)`, 8-field exchange hash
   `H`, and 64-byte key derivation.
3. OpenSSH `chacha20-poly1305@openssh.com` sealing, length decryption, tamper rejection, and
   concrete Terrapin (CVE-2023-48795) legacy prefix-truncation verification.
4. Non-vacuity / joint-satisfiability witnesses for every positive reduction and defensive
   counterexample theorem across `StrictKEX`, `HybridKEXSecurity`, `LengthHidingIntegrity`, and
   `LengthHidingSecurity`.
-/

set_option linter.privateModule false

namespace Cslib.Tests.Crypto.SSH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SSH Cslib.Crypto.SHA2
open Probability Turing.MultiTapeTM

/-! ### 1. Kernel-checked RFC 4251 / RFC 4253 & Strict KEX state-machine vectors -/

private def sampleSshEd25519 : List Byte :=
  [0x73, 0x73, 0x68, 0x2d, 0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39]

theorem test_encodeSSHString_roundtrip :
    encodeSSHString sampleSshEd25519 =
      some ([0, 0, 0, 11] ++ sampleSshEd25519) ∧
    decodeSSHString (encodeSSHStringBytes sampleSshEd25519 ++ [0xaa]) =
      some (sampleSshEd25519, [0xaa]) := by
  decide

private def sampleExtInfoPacket : BinaryPacket :=
  { payload := [msgExtInfo, 0, 0, 0, 0], padding := [1, 2, 3, 4, 5, 6] }

private def sampleNewKeysPacket : BinaryPacket :=
  { payload := [msgNewKeys], padding := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60] }

theorem test_binaryPacket_valid_and_roundtrip :
    sampleExtInfoPacket.packetLength = 12 ∧
    sampleExtInfoPacket.valid 8 true = true ∧
    sampleExtInfoPacket.valid 8 false = false ∧
    BinaryPacket.decode (sampleExtInfoPacket.encode ++ [0xff]) =
      some (sampleExtInfoPacket, [0xff]) ∧
    sampleNewKeysPacket.packetLength = 8 ∧
    sampleNewKeysPacket.valid 8 false = true ∧
    BinaryPacket.decode sampleNewKeysPacket.encode = some (sampleNewKeysPacket, []) := by
  decide

/-- Specification of `BinaryPacket.valid`: acceptance holds iff RFC 4253 Section 6 padding
bounds (`4 ≤ padding.length ≤ 255`), `packetLength < 2 ^ 32`, and block alignment all hold. -/
theorem test_binaryPacket_valid_eq_true_iff (pkt : BinaryPacket) (blockSize : ℕ)
    (lengthEncryptedInBlock : Bool) :
    pkt.valid blockSize lengthEncryptedInBlock = true ↔
      4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 ∧
      pkt.packetLength < 2 ^ 32 ∧
      (if lengthEncryptedInBlock then 4 + pkt.packetLength else pkt.packetLength) %
        max 8 blockSize = 0 := by
  simp only [BinaryPacket.valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Regression test: RFC 4253 Section 6 minimum 4-byte padding check in `BinaryPacket.valid`
rejects block-aligned packets with 0, 1, 2, or 3 padding bytes in both encrypted-length and
length-separated AEAD modes, while accepting the 4-byte boundary. -/
theorem test_binaryPacket_valid_rejects_short_padding :
    ({ payload := [msgIgnore, 0, 0], padding := [] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [msgIgnore, 0], padding := [1] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [msgIgnore], padding := [1, 2] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [], padding := [1, 2, 3] } : BinaryPacket).valid 8 true = false ∧
    ({ payload := [msgIgnore, 0, 0, 0, 0, 0, 0], padding := [] } : BinaryPacket).valid 8 false =
      false ∧
    ({ payload := [msgIgnore, 0, 0, 0], padding := [1, 2, 3] } : BinaryPacket).valid 8 false =
      false ∧
    ({ payload := [msgIgnore, 0, 0, 0, 0, 0, 0], padding := [1, 2, 3, 4] } :
      BinaryPacket).valid 8 true = true ∧
    ({ payload := [msgIgnore, 0, 0], padding := [1, 2, 3, 4] } :
      BinaryPacket).valid 8 false = true := by
  decide

/-- Converse soundness of `BinaryPacket.decode`: any accepted byte buffer decomposes exactly as
`pkt.encode ++ trailing`, ruling out silent acceptance of truncated `packet_length` prefixes,
with `pkt.padding.length < 256` and `pkt.packetLength < 2 ^ 32`. -/
theorem test_binaryPacket_decode_sound {raw : List Byte} {pkt : BinaryPacket}
    {trailing : List Byte} (h : BinaryPacket.decode raw = some (pkt, trailing)) :
    pkt.encode ++ trailing = raw ∧ pkt.padding.length < 256 ∧ pkt.packetLength < 2 ^ 32 := by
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
        · rename_i hpadLe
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
          have hplen : pkt.packetLength = pktLen := by
            simp only [← hpkt, BinaryPacket.packetLength, List.length_take, List.length_drop]
            omega
          have hlt4 : pktLen < 256 ^ 4 := by
            simpa only [hpktLen, List.length_cons, List.length_nil] using
              os2ip_lt_pow [b0, b1, b2, b3]
          have hhdr : (encodeUint32BE pktLen).toList = [b0, b1, b2, b3] :=
            Option.some.inj ((i2osp_eq_natToFixedBytesBE hlt4).symm.trans
              (by simpa only [hpktLen, List.length_cons, List.length_nil] using
                i2osp_os2ip [b0, b1, b2, b3]))
          refine ⟨?_, ?_, ?_⟩
          · simp only [BinaryPacket.encode, BinaryPacket.encodeHeader, BinaryPacket.encodeBody,
              hplen, hhdr, hpadLen, Nat.mod_eq_of_lt padLenByte.isLt, Fin.eta]
            rw [← hpkt, List.take_append_drop, List.append_assoc, ← htake, List.take_append_drop]
            rfl
          · simpa only [hpadLen] using padLenByte.isLt
          · rw [hplen]
            have hpow : (256 : ℕ) ^ 4 = 2 ^ 32 := by decide
            omega
        · simp at h
    · simp at h

/-- Regression test: `BinaryPacket.decode` rejects truncated SSH binary packets whose declared
`packet_length` exceeds the remaining buffer length, even when `padding_length` fits inside
the truncated body. -/
theorem test_binaryPacket_decode_rejects_truncated :
    BinaryPacket.decode (sampleExtInfoPacket.encode.take 15) = none ∧
    BinaryPacket.decode (sampleNewKeysPacket.encode.take 11) = none ∧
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
        some { mode := .legacy, phase := .postNewKeys, seq := 4 } := by
  decide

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

private def sampleEncLenExpected : List Byte := [0x2e, 0x2d, 0x2a, 0xba]

private def sampleEncPayExpected : List Byte :=
  [0xae, 0x5c, 0x5f, 0x66, 0x4f, 0x10, 0xfe, 0x78, 0x6a, 0xa0, 0x3e, 0x41]

private def sampleTagExpected : List Byte :=
  [0xe1, 0x9f, 0x00, 0xf6, 0xb0, 0x18, 0x57, 0x4b,
   0x4c, 0x06, 0x89, 0xf9, 0x65, 0xd4, 0x7c, 0xf8]

private def ofBytes {n : ℕ} (bs : List Byte) : FixedBytes n :=
  fun i => bs.getD i.val 0

private def sampleCtExtInfo : OpenSSHPacketCiphertext :=
  { encLength := ofBytes sampleEncLenExpected
    encPayload := sampleEncPayExpected
    tag := ofBytes sampleTagExpected }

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
    (seqnoToNonce12 4).toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] := by
  refine ⟨joinOpenSSHKey_split sampleKey64, by decide, by decide⟩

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

private def sampleOtk3 : FixedBytes 32 := ofBytes sampleOtk3Expected
private def sampleOtk0 : FixedBytes 32 := ofBytes sampleOtk0Expected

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
    (sshChaChaOpen sampleOpenSSHKey 3 sampleCtExtInfo).isSome = true := by
  simp only [sshChaChaOpen, test_sshChaCha_polyKey_seq3_vector]
  have hv : Poly1305.poly1305Verify sampleOtk3
      (sampleCtExtInfo.encLength.toList ++ sampleCtExtInfo.encPayload) sampleCtExtInfo.tag =
      true := by decide +kernel
  have hlen :
      os2ip (sshChaChaEncryptLength sampleOpenSSHKey 3 sampleCtExtInfo.encLength).toList =
        sampleCtExtInfo.encPayload.length := by
    rw [test_sshChaCha_decryptLength_vector]
    decide
  simp only [hv, ↓reduceIte, hlen, ↓reduceDIte, Option.isSome_some]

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

/-! ### 4. Joint-satisfiability & non-vacuity witnesses for all reductions and counterexamples -/

/-- Trivial length-preserving `NonceCipher` used strictly as a concrete witness that the
non-cryptographic hypotheses of our defensive counterexamples are jointly satisfiable. -/
private def witnessIdCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt _ msg _ _ := msg
  decrypt _ ct _ _ := some ct

private theorem witnessIdCipher_correct : witnessIdCipher.Correct :=
  fun _ _ _ _ => rfl

/-- Non-vacuity witness for `not_sshPrefixTruncSecure_legacy`: all hypotheses are jointly
satisfied on `witnessIdCipher`. -/
theorem witness_not_sshPrefixTruncSecure_legacy :
    ¬ SSHPrefixTruncSecure .legacy
      (fun _ => witnessIdCipher)
      (fun _ => pure [])
      (fun _ _ => true)
      (fun _ j => encUnary j) := by
  refine not_sshPrefixTruncSecure_legacy
    (extInfoMsg := fun _ => [false]) (nextMsg := fun _ => [true]) (ctBound := fun _ l => l)
    (fun _ => witnessIdCipher_correct)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by decide) ?_
  intro n k _
  simp [witnessIdCipher]

/-- Non-vacuity witness for `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`: all
non-cryptographic hypotheses are jointly satisfied for any `NonceCipher` family with a linear
ciphertext length bound and `CiphertextIntegrity`. -/
theorem witness_strictKex_hypotheses_jointly_satisfiable
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    (hCorr : ∀ n, (E n).Correct)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (fun _ => true) (fun _ => true) id)
    (hCI : NonceCipher.CiphertextIntegrity E sampleKey (fun _ _ => true) (fun _ _ => true)) :
    SSHPrefixTruncSecure .strictKex E sampleKey (fun _ _ => true) (fun _ j => encUnary j) :=
  sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity
    (validNonce := fun _ _ => true) (ctBound := fun _ l => l)
    hCorr (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ heq => encUnary.injective heq)
    hct hCI

/-- Concrete `HybridKexScheme` with a constant-zero session KDF witnessing both `Efficient` and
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
  sessionKDF _ _ := List.replicate 8 false
  context _ := []
  skLen _ := 8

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
    (fun _ _ _ => rfl)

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

/-- Non-vacuity witness for `sshLengthHiding_aead` and `sshLengthHiding_intCtxt`: confirms that
distinct 32-bit length headers (`0x00000000` vs `0xffffffff`) with equal-length payloads satisfy
`sshLHValidPair` and that all non-cryptographic hypotheses of `sshLengthHiding_aead` and
`sshLengthHiding_intCtxt` are jointly satisfiable. -/
theorem witness_sshLHValidPair_distinct_headers :
    sshLHValidPair 32 (fun m₀ m₁ => decide (m₀.length = m₁.length))
      (List.replicate 32 false ++ [true, false])
      (List.replicate 32 true ++ [false, true]) = true ∧
    (List.replicate 32 false ++ [true, false]).take 32 ≠
      (List.replicate 32 true ++ [false, true]).take 32 := by
  decide

theorem witness_sshLengthHiding_aead_and_intCtxt
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    (hsampleKey : IsPPTOn encUnary encBits sampleMainKey)
    (hmainEnc : ComputableInPolyTime
      (fun ((n, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (mainAEAD n).encrypt k m ad nonce)
      (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))) encBits)
    (hct : ∀ n, (mainAEAD n).CiphertextLengthLE (sampleMainKey n) (fun _ => true) (fun _ => true)
      id)
    (hPRF : PseudorandomFunctionOn (fun _ _ => true) (fun _ => 32) hdrPRF)
    (hAEAD : NonceCipher.AEAD mainAEAD sampleMainKey
      (fun _ m₀ m₁ => decide (m₀.length = m₁.length)) (fun _ _ => true) (fun _ _ => true))
    (hInt : NonceCipher.INTCTXT mainAEAD sampleMainKey (fun _ _ => true) (fun _ _ => true)) :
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
  refine ⟨?_, ?_⟩
  · exact sshLengthHiding_aead (lenBits := fun _ => 32) (mainCtBound := fun _ l => l)
      (by realize_ppt) hsampleKey hmainEnc (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun _ _ _ _ => ⟨rfl, rfl⟩) hct hPRF hAEAD
  · exact sshLengthHiding_intCtxt (lenBits := fun _ => 32) (mainCtBound := fun _ l => l)
      (by realize_ppt) hPRF.polyTime (by realize_ppt) hct hInt

end Cslib.Tests.Crypto.SSH
