/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.IoT
import CslibFrontier.Tactic.RealizePPT

/-!
# RFC 9528 EDHOC / `AuthKEM-EDHOC` and RFC 10021 Group OSCORE Test Vectors and Non-Vacuity Suite

This test module verifies:
1. **Official RFC 8613 Appendix C.1 OSCORE HKDF-SHA-256 vectors (`decide +kernel`):**
   exact CBOR `info` arrays (`oscoreInfo`) and exact HKDF-SHA-256 `Sender Key`, `Recipient Key`,
   and `Common IV`.
2. **RFC 10021 Group OSCORE (`Gid`-bound) vectors (`decide +kernel`):**
   `Common IV`, `Sender Key`, `Sender IV`, `Pairwise Key`, `groupOSCORENonce` (`Common IV ⊕ (S ∥
   pad ∥ SID ∥ pad₅(PIV))`), cross-mode key distinctness, `Gid` sensitivity, and `Sender ID`
   length-prefix separation (`[]` vs `[0x00]`).
3. **RFC 9528 EDHOC SIGMA-I and `AuthKEM-EDHOC` SHA-256 / HKDF-SHA-256 key-schedule &
   `EDHOC_Exporter` → Group OSCORE vectors (`decide +kernel`):**
   full intermediate transcripts (`TH_2`, `TH_3`, `TH_4`), PRK chain (`PRK_2e`, `PRK_3e2m`,
   `PRK_4e3m`, `PRK_out`, `PRK_exporter`), `KEYSTREAM_2`, `MAC_2`, `K_3`, `IV_3`, `MAC_3`,
   exported OSCORE Master Secret & Salt, exported Group OSCORE `Common IV` & `Sender Key`, plus
   negative tamper checks on `ID_CRED_R` and `EAD_2`.
4. **Defensive Missing-Check Counterexamples:**
   concrete checks of all seven counterexample theorems in
   `CslibFrontier.Crypto.Protocols.IoT.Counterexamples`.
5. **Concrete Prime-Order (`G = ZMod 7`, `q = 7`, `K = Bool`) Non-Vacuity & PPT Witnesses:**
   joint satisfiability of honest agreement, all 14 headline security reductions across EDHOC
   SIGMA-I, `AuthKEM-EDHOC`, Group OSCORE (Multi-Sender, Group Mode, Cross-Mode, Pairwise Mode),
   and end-to-end EDHOC / `AuthKEM-EDHOC` → Group OSCORE exporter composition, together with
   concrete instantiations of `EDHOCSigmaEncCtx`, `AuthKEMEncCtx`, `GroupOSCOREEncCtx`, and
   strict-PPT reduction certificates.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.EDHOCGroupOSCORE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Crypto.Protocols.IoT
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ## 1. Official RFC 8613 Appendix C.1 Vectors (Kernel-Checked) -/

private def rfc8613MasterSecret : List Byte :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10]

private def rfc8613MasterSalt : List Byte :=
  [0x9e, 0x7c, 0xa9, 0x22, 0x23, 0x78, 0x63, 0x40]

/-- RFC 8613 Appendix C.1: exact CBOR `info` for Client Sender Key (`id = h''`, `gid = null`). -/
theorem rfc8613_c1_info_senderKey :
    oscoreInfo [] none 10 oscoreKeyTypeKey 16 =
      some [0x85, 0x40, 0xf6, 0x0a, 0x63, 0x4b, 0x65, 0x79, 0x10] := by
  decide +kernel

/-- RFC 8613 Appendix C.1: exact CBOR `info` for Recipient Key (`id = h'01'`, `gid = null`). -/
theorem rfc8613_c1_info_recipientKey :
    oscoreInfo [0x01] none 10 oscoreKeyTypeKey 16 =
      some [0x85, 0x41, 0x01, 0xf6, 0x0a, 0x63, 0x4b, 0x65, 0x79, 0x10] := by
  decide +kernel

/-- RFC 8613 Appendix C.1: exact CBOR `info` for Common IV (`id = h''`, `gid = null`). -/
theorem rfc8613_c1_info_commonIV :
    oscoreInfo [] none 10 oscoreKeyTypeIV 13 =
      some [0x85, 0x40, 0xf6, 0x0a, 0x62, 0x49, 0x56, 0x0d] := by
  decide +kernel

/-- RFC 8613 Appendix C.1: exact HKDF-SHA-256 Sender Key verified in the Lean kernel. -/
theorem rfc8613_c1_senderKey :
    groupOSCOREDeriveSenderKey edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt [] none 10
        16 =
      some [0xf0, 0x91, 0x0e, 0xd7, 0x29, 0x5e, 0x6a, 0xd4,
            0xb5, 0x4f, 0xc7, 0x93, 0x15, 0x43, 0x02, 0xff] := by
  decide +kernel

/-- RFC 8613 Appendix C.1: exact HKDF-SHA-256 Recipient Key verified in the Lean kernel. -/
theorem rfc8613_c1_recipientKey :
    groupOSCOREDeriveSenderKey edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt [0x01] none
        10 16 =
      some [0xff, 0xb1, 0x4e, 0x09, 0x3c, 0x94, 0xc9, 0xca,
            0xc9, 0x47, 0x16, 0x48, 0xb4, 0xf9, 0x87, 0x10] := by
  decide +kernel

/-- RFC 8613 Appendix C.1: exact HKDF-SHA-256 Common IV verified in the Lean kernel. -/
theorem rfc8613_c1_commonIV :
    groupOSCOREDeriveCommonIV edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt none 10 13 =
      some [0x46, 0x22, 0xd4, 0xdd, 0x6d, 0x94, 0x41, 0x68,
            0xee, 0xfb, 0x54, 0x98, 0x7c] := by
  decide +kernel

/-! ## 2. RFC 10021 Group OSCORE (`Gid`, Pairwise Mode, Nonce) Vectors (Kernel-Checked) -/

private def groupGid : List Byte := [0x14]
private def groupSid : List Byte := [0x25]

private def groupCommonIVExpected : List Byte :=
  [0xbd, 0xfd, 0xec, 0xea, 0x56, 0xc1, 0x63, 0x1d, 0x38, 0x67, 0x77, 0x4e, 0x48]

private def groupSenderKeyExpected : List Byte :=
  [0xab, 0xb5, 0x23, 0x9c, 0x1f, 0xd2, 0x3b, 0xaa,
   0xc8, 0xf0, 0xea, 0xe5, 0xe2, 0x9e, 0x76, 0xc3]

private def groupPairwiseKeyExpected : List Byte :=
  [0x8a, 0xc2, 0x8c, 0x63, 0x64, 0x79, 0x5f, 0x22,
   0x6a, 0x68, 0x4a, 0xbd, 0x3a, 0xc5, 0x15, 0x81]

/-- RFC 10021 Group OSCORE `Gid`-bound `Common IV` verified in the kernel. -/
theorem rfc10021_group_commonIV :
    groupOSCOREDeriveCommonIV edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt
        (some groupGid) 10 13 =
      some groupCommonIVExpected := by
  decide +kernel

/-- RFC 10021 Group OSCORE `Gid`-bound Group Mode `Sender Key` verified in the kernel. -/
theorem rfc10021_group_senderKey :
    groupOSCOREDeriveSenderKey edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt groupSid
        (some groupGid) 10 16 =
      some groupSenderKeyExpected := by
  decide +kernel

/-- RFC 10021 Group OSCORE per-sender `Sender IV` and length invariant verified in the kernel. -/
theorem rfc10021_group_senderIV :
    groupOSCOREDeriveSenderIV edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt groupSid
        (some groupGid) 10 13 =
      some [0x70, 0xb6, 0xb0, 0xf1, 0xe5, 0xe2, 0xa5, 0xd1, 0x30, 0xb7, 0x01, 0xef, 0x00] ∧
    (groupOSCOREDeriveSenderIV edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt groupSid
        (some groupGid) 10 13).map List.length = some 13 :=
  ⟨by decide +kernel,
   by rw [length_groupOSCOREDeriveSenderIV]; decide⟩

/-- RFC 10021 Group OSCORE Pairwise Mode key (`"Pairwise Key"`) verified in the kernel. -/
theorem rfc10021_group_pairwiseKey :
    groupOSCOREDerivePairwiseKey edhocSuiteSHA256 groupSenderKeyExpected [0xa1] [0xb2]
        [0xde, 0xad, 0xbe, 0xef] groupSid (some groupGid) 10 16 =
      some groupPairwiseKeyExpected := by
  decide +kernel

/-- RFC 10021 AEAD nonce `Common IV ⊕ (S ∥ pad ∥ Sender ID ∥ pad₅(PIV))` verified in the kernel. -/
theorem rfc10021_group_nonce :
    groupOSCORENonce groupCommonIVExpected groupSid 0x14 =
      some [0xbc, 0xfd, 0xec, 0xea, 0x56, 0xc1, 0x63, 0x38, 0x38, 0x67, 0x77, 0x4e, 0x5c] := by
  decide +kernel

/-- Negative separation checks: Group Mode key ≠ Pairwise Mode key, distinct `Gid` changes the
derived `Sender Key`, and `[]` vs `[0x00]` Sender IDs yield distinct RFC 10021 nonces. -/
theorem rfc10021_negative_separation :
    groupSenderKeyExpected ≠ groupPairwiseKeyExpected ∧
    groupOSCOREDeriveSenderKey edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt groupSid
        (some [0x15]) 10 16 ≠
      some groupSenderKeyExpected ∧
    groupOSCORENonce groupCommonIVExpected [] 7 ≠
      groupOSCORENonce groupCommonIVExpected [0x00] 7 ∧
    groupOSCOREDeriveSenderKey edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt groupSid
      (some groupGid) 10 (255 * 32 + 1) = none := by
  decide +kernel

/-! ## 3. RFC 9528 EDHOC SIGMA-I & `AuthKEM-EDHOC` Key Schedule Vectors (Kernel-Checked) -/

private def edhocBaseInputs (ikm3 ikm4 : Option (List Byte)) : EDHOCByteInputs where
  msg1 := [0x03, 0x02, 0x44, 0x01, 0x02, 0x03, 0x04]
  gY := [0x11, 0x22, 0x33, 0x44]
  gXY := [0xaa, 0xbb, 0xcc, 0xdd]
  cR := [0x05]
  idCredR := [0x06]
  credR := [0x07, 0x08]
  ead2 := some [0x09]
  ikm3e2m := ikm3
  plaintext2 := [0x10, 0x11, 0x12, 0x13]
  idCredI := [0x21]
  credI := [0x22, 0x23]
  ead3 := some [0x24]
  ikm4e3m := ikm4
  plaintext3 := [0x30, 0x31, 0x32, 0x33]

private def edhocSigmaSchedule? : Option EDHOCByteSchedule :=
  deriveEDHOCByteSchedule edhocSuiteSHA256 (edhocBaseInputs none none)

private theorem edhocSigmaSchedule?_isSome : edhocSigmaSchedule?.isSome = true := by
  decide +kernel

private def edhocSigmaSchedule : EDHOCByteSchedule :=
  edhocSigmaSchedule?.get edhocSigmaSchedule?_isSome

private def edhocAuthKEMSchedule? : Option EDHOCByteSchedule :=
  deriveEDHOCByteSchedule edhocSuiteSHA256
    (edhocBaseInputs (some [0x55, 0x66, 0x77, 0x88]) (some [0x99, 0xaa, 0xbb, 0xcc]))

private theorem edhocAuthKEMSchedule?_isSome : edhocAuthKEMSchedule?.isSome = true := by
  decide +kernel

private def edhocAuthKEMSchedule : EDHOCByteSchedule :=
  edhocAuthKEMSchedule?.get edhocAuthKEMSchedule?_isSome

/-- RFC 9528 EDHOC SIGMA-I: `TH_2`, `PRK_2e`, `KEYSTREAM_2`, `MAC_2`, and `CIPHERTEXT_2` verified
in the Lean kernel. -/
theorem rfc9528_sigma_msg2_vector :
    edhocSigmaSchedule.th2 =
      [0xdd, 0xe7, 0x52, 0xbc, 0xcb, 0xbc, 0x38, 0xcc, 0x11, 0xb7, 0xc4, 0xa9, 0x2b, 0xcf, 0xd2,
       0x22, 0xdd, 0xe7, 0x96, 0x0c, 0x02, 0xb2, 0x3d, 0x5a, 0x8c, 0x0f, 0xe2, 0xa4, 0xb1, 0xbc,
       0x02, 0x81] ∧
    edhocSigmaSchedule.prk2e =
      [0x6e, 0xd0, 0x02, 0x08, 0x59, 0x21, 0x3c, 0xb5, 0x07, 0x33, 0x8c, 0x11, 0xef, 0x0c, 0x51,
       0xd9, 0xd7, 0xd6, 0x61, 0xe1, 0x13, 0x8c, 0x2f, 0x01, 0x18, 0x01, 0x86, 0x9e, 0x37, 0xdf,
       0x93, 0x0d] ∧
    edhocSigmaSchedule.keystream2 = [0x7f, 0x27, 0x50, 0x82] ∧
    edhocSigmaSchedule.mac2 = [0x11, 0x6c, 0x1b, 0xbc, 0x1d, 0x78, 0xa9, 0x94] ∧
    edhocSigmaSchedule.ciphertext2 = [0x6f, 0x36, 0x42, 0x91] := by
  decide +kernel

/-- RFC 9528 EDHOC SIGMA-I: `K_3`, `IV_3`, `MAC_3`, `PRK_out`, `PRK_exporter`, and exported OSCORE
Master Secret / Master Salt + Group OSCORE `Common IV` / `Sender Key` verified in the kernel. -/
theorem rfc9528_sigma_exporter_vector :
    edhocSigmaSchedule.k3 =
      [0x3d, 0x9e, 0x41, 0xa6, 0xea, 0xc4, 0x2e, 0x95,
       0xce, 0x29, 0x3d, 0x63, 0x33, 0xba, 0x8d, 0x10] ∧
    edhocSigmaSchedule.iv3 =
      [0x09, 0x38, 0xfc, 0x97, 0x4e, 0xee, 0x45, 0xf4, 0x2e, 0x9f, 0xa9, 0x3c, 0xf9] ∧
    edhocSigmaSchedule.mac3 = [0x70, 0x93, 0xcc, 0x30, 0x37, 0xe3, 0x66, 0xd8] ∧
    edhocSigmaSchedule.oscoreMasterSecret =
      [0x2d, 0xa5, 0xd6, 0x41, 0x10, 0x8a, 0x58, 0x31,
       0x1b, 0x29, 0x49, 0x28, 0x49, 0xa4, 0x7c, 0x13] ∧
    edhocSigmaSchedule.oscoreMasterSalt =
      [0xd3, 0x9f, 0x10, 0x93, 0xe5, 0xe8, 0x09, 0x22] ∧
    (edhocByteScheduleToGroupOSCORE edhocSuiteSHA256 edhocSigmaSchedule groupGid
        groupSid).map (·.commonIV) =
      some [0x6c, 0x8c, 0x28, 0x32, 0x18, 0xc5, 0xc8, 0xa4, 0x5d, 0xd8, 0x61, 0xf1, 0xab] ∧
    (edhocByteScheduleToGroupOSCORE edhocSuiteSHA256 edhocSigmaSchedule groupGid
        groupSid).map (·.senderKey) =
      some [0xce, 0xfc, 0xd1, 0x3e, 0x24, 0x61, 0xc0, 0x49,
            0x15, 0x58, 0x87, 0xbe, 0xb7, 0xdf, 0x4b, 0x74] ∧
    edhocExporter edhocSuiteSHA256 edhocSigmaSchedule.prkExporter 0 [] (255 * 32 + 1) = none := by
  decide +kernel

/-- `AuthKEM-EDHOC` byte schedule (`ikm3e2m = some _`, `ikm4e3m = some _`): `PRK_3e2m`, `PRK_4e3m`,
`MAC_3`, exported OSCORE Master Secret & Salt, and Group OSCORE `Sender Key` verified in the
kernel. -/
theorem authkem_edhoc_exporter_vector :
    edhocAuthKEMSchedule.prk3e2m =
      [0x05, 0x3c, 0x7f, 0x9b, 0xe9, 0xf5, 0x0a, 0xae, 0x98, 0x54, 0x4b, 0xd5, 0x63, 0x5d, 0xc7,
       0x89, 0x6e, 0x7e, 0xe0, 0x21, 0x0a, 0x3b, 0xb4, 0x16, 0x42, 0x36, 0x64, 0xd0, 0x1a, 0x6c,
       0xf3, 0x94] ∧
    edhocAuthKEMSchedule.prk4e3m =
      [0xad, 0x4c, 0x9f, 0x7c, 0xb9, 0x32, 0x77, 0x97, 0xf4, 0x75, 0x4c, 0x88, 0x78, 0xd7, 0x8b,
       0xd2, 0xff, 0x06, 0x33, 0xe7, 0xdb, 0xe6, 0x39, 0xf4, 0xdb, 0xe7, 0x4d, 0xb3, 0x1e, 0xad,
       0x0a, 0x5d] ∧
    edhocAuthKEMSchedule.mac3 = [0x4c, 0x82, 0x20, 0xaf, 0xb8, 0x3b, 0x2e, 0x92] ∧
    edhocAuthKEMSchedule.oscoreMasterSecret =
      [0xa6, 0xaf, 0x44, 0x01, 0x74, 0x52, 0xde, 0x09,
       0x5e, 0x42, 0xee, 0xfa, 0xef, 0x0f, 0x5e, 0xc3] ∧
    edhocAuthKEMSchedule.oscoreMasterSalt =
      [0x32, 0x3b, 0x92, 0x4e, 0x25, 0x4a, 0x83, 0x85] ∧
    (edhocByteScheduleToGroupOSCORE edhocSuiteSHA256 edhocAuthKEMSchedule groupGid
        groupSid).map (·.senderKey) =
      some [0xa0, 0x05, 0xea, 0xac, 0x61, 0xd1, 0xed, 0xf4,
            0xf5, 0x7f, 0x62, 0x70, 0xd9, 0xb8, 0x46, 0x22] := by
  decide +kernel

/-- Negative tamper checks: modifying `EAD_2` or `ID_CRED_R` changes `MAC_2`, and XOR-unmasking
`CIPHERTEXT_2` recovers `PLAINTEXT_2`. -/
theorem rfc9528_tamper_and_unmask :
    (deriveEDHOCByteSchedule edhocSuiteSHA256
      { edhocBaseInputs none none with ead2 := some [0x0a] }).map (·.mac2) ≠
      some edhocSigmaSchedule.mac2 ∧
    (deriveEDHOCByteSchedule edhocSuiteSHA256
      { edhocBaseInputs none none with idCredR := [0x07] }).map (·.mac2) ≠
      some edhocSigmaSchedule.mac2 ∧
    xorBytes edhocSigmaSchedule.ciphertext2 edhocSigmaSchedule.keystream2 =
      (edhocBaseInputs none none).plaintext2 := by
  refine ⟨by decide +kernel, by decide +kernel,
    edhocByteSchedule_unmask_ciphertext2 (Option.some_get edhocSigmaSchedule?_isSome).symm⟩

/-! ## 4. Defensive Missing-Check Counterexample Witnesses -/

private def toySigScheme (M : Type) : Signature.Scheme Unit Unit M Bool where
  keyGen := pure ((), ())
  sign _ _ := pure true
  verify _ _ σ := σ

private theorem toySigScheme_correct (M : Type) : (toySigScheme M).Correct := by
  intro keys _ m σ hσ
  simp only [toySigScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  rfl

private def toyEDHOCAEAD3 :
    NonceCipher Bool (EDHOCPlaintext3 Bool Bool Bool) Bool
      (EDHOCPlaintext3 Bool Bool Bool) Bool where
  encrypt _ pt _ _ := pt
  decrypt _ ct _ _ := some ct

private def brokenNoIdCredToy :
    BrokenEDHOCNoIdCredScheme (ZMod 7) 7 Bool Bool Bool Bool Bool Unit Unit Bool
      (EDHOCPlaintext3 Bool Bool Bool) where
  g := 1
  sigScheme := toySigScheme (EDHOCSignMsg Bool Bool)
  hashTH2 gY msg1 := decide (gY = msg1.gX)
  hashCtx2NoId cR th2 ead2 := xor cR (xor th2 ead2)
  hashTH3NoId th2 cR sig2 ead2 := xor th2 (xor cR (xor sig2 ead2))
  hashCtx3 idI th3 ead3 := xor idI (xor th3 ead3)
  hashTH4 th3 pt3 := xor th3 pt3.idCredI
  extractDH th2 z := xor th2 (decide (z = 1))
  expand k lbl d := xor k (xor d (decide (lbl.toNat % 2 = 1)))
  aead3 := toyEDHOCAEAD3

private def brokenNoEADToy :
    BrokenEDHOCNoEADScheme (ZMod 7) 7 Bool Bool Bool Bool Bool Unit Unit Bool
      (EDHOCPlaintext3 Bool Bool Bool) where
  g := 1
  sigScheme := toySigScheme (EDHOCSignMsg Bool Bool)
  hashTH2 gY msg1 := decide (gY = msg1.gX)
  hashCtx2NoEAD cR idR th2 := xor cR (xor idR th2)
  hashTH3NoEAD th2 cR idR sig2 := xor th2 (xor cR (xor idR sig2))
  hashCtx3 idI th3 ead3 := xor idI (xor th3 ead3)
  hashTH4 th3 pt3 := xor th3 pt3.idCredI
  extractDH th2 z := xor th2 (decide (z = 1))
  expand k lbl d := xor k (xor d (decide (lbl.toNat % 2 = 1)))
  aead3 := toyEDHOCAEAD3

/-- All five Group OSCORE / nonce-collision defensive counterexamples instantiate cleanly. -/
example :
    (∃ sid₁ sid₂, sid₁ ≠ sid₂ ∧
      brokenOSCORENonceNoLengthByte (List.replicate 13 (0 : Byte)) sid₁ 1 =
        brokenOSCORENonceNoLengthByte (List.replicate 13 (0 : Byte)) sid₂ 1) ∧
    (∃ sid₁ sid₂, sid₁ ≠ sid₂ ∧
      brokenOSCORENonceNoSenderID (List.replicate 13 (0 : Byte)) sid₁ 1 =
        brokenOSCORENonceNoSenderID (List.replicate 13 (0 : Byte)) sid₂ 1) ∧
    (∀ k n m₁ m₂ ad₁ ad₂ : List Byte,
      m₁.length ≤ n.length →
      xorBytes ((streamXORCipher (fun (_ : List Byte) (n : List Byte) => n)).encrypt k m₁ ad₁ n)
        ((streamXORCipher (fun (_ : List Byte) (n : List Byte) => n)).encrypt k m₂ ad₂ n) =
        xorBytes m₁ m₂) ∧
    (let ks : List Byte → List Byte → List Byte := fun k _ => k
     ∃ commonIV key nonce,
       groupOSCOREDeriveCommonIV edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt
         (some groupGid) 10 13 = some commonIV ∧
       groupOSCOREDeriveSenderKey edhocSuiteSHA256 rfc8613MasterSecret rfc8613MasterSalt groupSid
         (some groupGid) 10 16 = some key ∧
       groupOSCORENonce commonIV groupSid 0x14 = some nonce ∧
       xorBytes ((streamXORCipher ks).encrypt key [0x01, 0x02] [] nonce)
         ((streamXORCipher ks).encrypt key [0x03, 0x04] [] nonce) =
         xorBytes [0x01, 0x02] [0x03, 0x04]) ∧
    (Experiment.advantage
      (brokenCrossModeExperiment ($ᵗ Bool) (fun b _ => [if b then 1 else 0]) ()
        [0xaa] [0x00] [0x01] [] [] (crossModeCollisionDistinguisher [0xaa] [0x01]) false)
      (brokenCrossModeExperiment ($ᵗ Bool) (fun b _ => [if b then 1 else 0]) ()
        [0xaa] [0x00] [0x01] [] [] (crossModeCollisionDistinguisher [0xaa] [0x01]) true) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw1, hw2⟩ :=
      brokenOSCORENonceNoLengthByte_collision (List.replicate 13 (0 : Byte)) 1
        (by decide) (by decide)
    exact ⟨[], [0], by decide, hw1.trans hw2.symm⟩
  · obtain ⟨w, hw1, hw2⟩ :=
      brokenOSCORENonceNoSenderID_collision (List.replicate 13 (0 : Byte)) [0x01] [0x02] 1
        (by decide) (by decide)
    exact ⟨[0x01], [0x02], by decide, hw1.trans hw2.symm⟩
  · intro k n m₁ m₂ ad₁ ad₂ hle
    exact streamXORCipher_nonceReuse_plaintext_xor_leak _ k n m₁ m₂ ad₁ ad₂ hle
  · exact brokenGroupOSCORE_noModeSeparation_collision edhocSuiteSHA256 (fun k _ => k)
      rfc8613MasterSecret rfc8613MasterSalt groupGid groupSid 10 16 13 0x14
      [0x01, 0x02] [0x03, 0x04] [] [] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun _ _ _ _ hKey _ => by
        have hlen := KDF.ByteKDF.length_of_expand_eq_some hKey
        simp [hlen])
  · exact brokenGroupOSCORE_crossMode_cpa_advantage_eq_one ($ᵗ Bool)
      (fun b _ => [if b then 1 else 0]) () [0xaa] [0x00] [0x01] [] [] rfl rfl (by decide)
      (fun _ _ => by simp)

/-- Both EDHOC transcript-omission counterexamples (`brokenEDHOC_noIdCred_uks_attack` and
`brokenEDHOC_noEAD_desync_attack`) achieve exact attack probability `1` on concrete parameters. -/
example :
    (brokenEDHOCNoIdCredUKSExperiment brokenNoIdCredToy 0 2 3 5 false false false false true
      false false false).succProbability = 1 ∧
    (brokenEDHOCNoEADDesyncExperiment brokenNoEADToy 0 2 3 5 false false false false false
      false true false).succProbability = 1 :=
  ⟨brokenEDHOC_noIdCred_uks_attack brokenNoIdCredToy (toySigScheme_correct _)
      (fun _ _ _ _ => rfl) 0 2 3 5 false false false false true false false false (by decide),
   brokenEDHOC_noEAD_desync_attack brokenNoEADToy (toySigScheme_correct _)
      (fun _ _ _ _ => rfl) 0 2 3 5 false false false false false false true false (by decide)⟩

/-! ## 5. Prime-Order (`G = ZMod 7`, `q = 7`, `K = Bool`) Non-Vacuity & PPT Witnesses -/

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
    IsPPTOn encUnit encZMod7 fun _ => zmod7SampleExp w :=
  (isPPTOn_sampleModNat (input := encUnit) (width := fun _ => w) (modulus := fun _ => 7)
    (.const w) (.const 7)).map computable_natCast_zmod7

private theorem closeTo_zmod7SampleExp (w : ℕ) :
    CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval (zmod7SampleExp w))
      (((7 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) := by
  simpa only [zmod7SampleExp, ProbComp.eval_map,
    ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    Nat.cast_ofNat] using closeTo_uniform_sampleModNat w 7

private def toyBoolAEAD : NonceCipher Bool Bool Bool Bool Bool where
  encrypt k pt ad n := xor k (xor pt (xor ad n))
  decrypt k ct ad n := some (xor k (xor ct (xor ad n)))

private theorem toyBoolAEAD_correct : toyBoolAEAD.Correct := by
  intro k pt ad n
  cases k <;> cases pt <;> cases ad <;> cases n <;> rfl

private def toyAuthKEMAEAD3 :
    NonceCipher Bool (AuthKEMPlaintext3 Bool Bool Bool) Bool
      (AuthKEMPlaintext3 Bool Bool Bool) Bool where
  encrypt _ pt _ _ := pt
  decrypt _ ct _ _ := some ct

private def toyBoolKEM : KEM Bool Bool Bool Bool where
  keyGen := pure (false, false)
  encaps pk := pure (pk, pk)
  decaps _ ct := some ct

private theorem toyBoolKEM_correct : toyBoolKEM.Correct := by
  intro keys _ ck hck
  simp only [toyBoolKEM, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hck
  subst hck
  rfl

private def edhocZMod7Scheme :
    EDHOCSigmaScheme (ZMod 7) 7 Bool Bool Bool Bool Bool Unit Unit Bool
      (EDHOCPlaintext3 Bool Bool Bool) where
  g := 1
  sigScheme := toySigScheme (EDHOCSignMsg Bool Bool)
  hashTH2 gY msg1 := decide (gY = msg1.gX)
  hashCtx2 cR idR th2 ead2 := xor cR (xor idR (xor th2 ead2))
  hashTH3 th2 pt2 := xor th2 pt2.cR
  hashCtx3 idI th3 ead3 := xor idI (xor th3 ead3)
  hashTH4 th3 pt3 := xor th3 pt3.idCredI
  extractDH th2 z := xor th2 (decide (z = 1))
  expand k lbl d := xor k (xor d (decide (lbl.toNat % 2 = 1)))
  exportKey k b := xor k b
  emptyDigest := false
  mask2 k pt2 := ⟨xor k pt2.cR, pt2.idCredR, pt2.sig2, pt2.ead2⟩
  aead3 := toyEDHOCAEAD3

private def authKEMToyScheme :
    AuthKEMEDHOCScheme Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
      (AuthKEMPlaintext3 Bool Bool Bool) where
  kemE := toyBoolKEM
  kemR := toyBoolKEM
  kemI := toyBoolKEM
  hashTH2 ctE m1 := xor ctE m1.pkE
  hashTH3 th2 pt2 ctR := xor th2 (xor pt2.cR ctR)
  hashCtx3 idI th3 ead3 := xor idI (xor th3 ead3)
  hashTH4 th3 pt3 := xor th3 pt3.idCredI
  extract2e th2 ssE := xor th2 ssE
  extractNext salt ss := xor salt ss
  expand k lbl d := xor k (xor d (decide (lbl.toNat % 2 = 1)))
  exportKey k b := xor k b
  emptyDigest := false
  mask2 k pt2 := ⟨xor k pt2.cR, pt2.idCredR, pt2.ctI, pt2.ead2⟩
  aead3 := toyAuthKEMAEAD3

private def groupOSCOREZMod7Scheme :
    GroupOSCOREScheme (ZMod 7) 7 Bool Bool Bool Bool Bool Bool Bool Bool Bool Unit Unit Bool where
  g := 1
  aead := toyBoolAEAD
  counterSig := toySigScheme (Bool × Bool × Bool)
  deriveCommonIV mk gid := xor mk gid
  deriveSenderKey mk gid sid := xor mk (xor gid sid)
  derivePairwiseKey baseKey credS credR dhShared gid sid :=
    xor baseKey (xor credS (xor credR (xor (decide (dhShared = 1)) (xor gid sid))))
  mkNonce civ sid piv := xor civ (xor sid (decide (piv % 2 = 1)))

/-- Honest agreement and correctness witnesses across all three typed protocol schemes. -/
example :
    (let msg1 := edhocZMod7Scheme.init1 0 2 3 false false
     let (msg2, stR) := edhocZMod7Scheme.resp1WithSig 5 false false false msg1 true
     ∃ msg3 sessI sessR,
       edhocZMod7Scheme.init2WithSig () 3 false false msg1 msg2 true = some (msg3, sessI) ∧
       edhocZMod7Scheme.resp2 () stR msg3 = some sessR ∧
       sessI.oscoreMasterSecret = sessR.oscoreMasterSecret) ∧
    (let msg1 : AuthKEMMsg1 Bool Bool Bool := ⟨0, 2, false, false, false⟩
     let (msg2, stR) := authKEMToyScheme.resp1Det false false false msg1 (false, false)
       (false, false)
     ∃ msg3 sessI sessR,
       authKEMToyScheme.init2Det false false false false msg1 msg2 (false, false) =
         some (msg3, sessI) ∧
       authKEMToyScheme.resp2 false stR msg3 = some sessR ∧
       sessI.oscoreMasterSecret = sessR.oscoreMasterSecret) ∧
    (∀ pkt ∈ (ProbComp.eval
        (groupOSCOREZMod7Scheme.groupProtect false false false () 1 true false)).support,
      groupOSCOREZMod7Scheme.groupDecrypt false false false () 1 false pkt = some true) ∧
    (groupOSCOREZMod7Scheme.pairwiseDecrypt false false false false false
      ((3 : ZMod 7) • groupOSCOREZMod7Scheme.g) 5 1
      (groupOSCOREZMod7Scheme.pairwiseEncrypt false false false false false 3
        ((5 : ZMod 7) • groupOSCOREZMod7Scheme.g) 1 true false) false = some true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨m3, sI, sR, hI, hR, _, _, _, _, _, _, _, _, _, hMS, _⟩ :=
      edhocZMod7Scheme.edhocSigma_honest_agreement
        (fun k pt => by cases k <;> cases pt <;> simp [edhocZMod7Scheme])
        (fun _ _ _ _ => rfl) () () 0 2 3 5 false false false false false false false true true
        rfl rfl
    exact ⟨m3, sI, sR, hI, hR, hMS⟩
  · obtain ⟨m3, sI, sR, hI, hR, _, _, _, _, _, _, _, _, _, hMS, _⟩ :=
      authKEMToyScheme.authKEMEDHOC_honest_agreement
        toyBoolKEM_correct toyBoolKEM_correct toyBoolKEM_correct
        (fun k pt => by cases k <;> cases pt <;> simp [authKEMToyScheme])
        (fun _ _ _ _ => rfl)
        (keysE := (false, false)) (keysR := (false, false)) (keysI := (false, false))
        (encE := (false, false)) (encR := (false, false)) (encI := (false, false))
        (by simp [authKEMToyScheme, toyBoolKEM, ProbComp.eval_pure])
        (by simp [authKEMToyScheme, toyBoolKEM, ProbComp.eval_pure])
        (by simp [authKEMToyScheme, toyBoolKEM, ProbComp.eval_pure])
        (by simp [authKEMToyScheme, toyBoolKEM, ProbComp.eval_pure])
        (by simp [authKEMToyScheme, toyBoolKEM, ProbComp.eval_pure])
        (by simp [authKEMToyScheme, toyBoolKEM, ProbComp.eval_pure])
        0 2 false false false false false false false
    exact ⟨m3, sI, sR, hI, hR, hMS⟩
  · intro pkt hpkt
    exact groupOSCOREZMod7Scheme.groupOSCORE_groupMode_correct toyBoolAEAD_correct
      (toySigScheme_correct _) false false false 1 true false (keys := ((), ()))
      (by simp [groupOSCOREZMod7Scheme, toySigScheme, ProbComp.eval_pure]) hpkt
  · exact groupOSCOREZMod7Scheme.groupOSCORE_pairwiseMode_correct toyBoolAEAD_correct
      false false false false false 3 5 1 true false

private def toyEDHOCParams : EDHOCSessionParams Bool Bool Bool :=
  ⟨0, 2, false, false, false, false, false, false, false⟩

private def toyEDHOCMitm :
    EDHOCSigmaMitm (ZMod 7) Bool Bool Bool Unit Bool (EDHOCPlaintext3 Bool Bool Bool)
      Unit Unit Unit where
  phase1 _ _ m1 := pure (m1, ())
  phase2 _ m2 := pure (m2, ())
  phase3 _ om3 := pure (om3, ())

private def toyEDHOCFSAdv :
    EDHOCSigmaFSAdversary (ZMod 7) Bool Bool Bool Unit Unit Bool (EDHOCPlaintext3 Bool Bool Bool)
      Bool Unit Unit Unit where
  toEDHOCSigmaMitm := toyEDHOCMitm
  guess _ _ _ _ := pure false

private def toyAuthKEMInitAdv :
    AuthKEMInitAuthAdversary Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
      (AuthKEMPlaintext3 Bool Bool Bool) Unit where
  phase1 _ _ _ := pure (⟨0, 2, false, false, false⟩, ())
  phase2 _ _ _ := pure ⟨false, ⟨false, false, false⟩⟩

/-- Non-vacuity check for EDHOC SIGMA-I active transcript consistency and forward-secret
session-key / exporter indistinguishability on `G = ZMod 7`, `q = 7`, `K = Bool`, asserting the
exact explicit concrete RHS bounds (with exponent-sampling error `7 / 2 ^ w`). -/
example (w : ℕ) :
    ((edhocZMod7Scheme.edhocSigmaConsistencyExperiment toyEDHOCParams
        toyEDHOCMitm).succProbability ≤
      (edhocZMod7Scheme.sigScheme.oneTimeEufCmaExperiment
        (edhocZMod7Scheme.edhocSigmaToRespSigForger (zmod7SampleExp w) toyEDHOCParams
          toyEDHOCMitm)).succProbability +
      crhfCollisionProb edhocZMod7Scheme.msg2BindingHash
        (edhocZMod7Scheme.edhocSigmaToMsg2CRHF (zmod7SampleExp w) toyEDHOCParams toyEDHOCMitm) +
      (edhocZMod7Scheme.sigScheme.oneTimeEufCmaExperiment
        (edhocZMod7Scheme.edhocSigmaToInitSigForger (zmod7SampleExp w) toyEDHOCParams
          toyEDHOCMitm)).succProbability +
      crhfCollisionProb edhocZMod7Scheme.msg3BindingHash
        (edhocZMod7Scheme.edhocSigmaToMsg3CRHF (zmod7SampleExp w) toyEDHOCParams toyEDHOCMitm) +
      2 * ((7 : ℝ≥0) / 2 ^ w)) ∧
    (Experiment.advantage
        (edhocZMod7Scheme.edhocSigmaKeyIndExperiment toyEDHOCParams toyEDHOCFSAdv false)
        (edhocZMod7Scheme.edhocSigmaKeyIndExperiment toyEDHOCParams toyEDHOCFSAdv true) ≤
      (edhocZMod7Scheme.sigScheme.oneTimeEufCmaExperiment
        (edhocZMod7Scheme.edhocSigmaToRespSigForger (zmod7SampleExp w) toyEDHOCParams
          toyEDHOCFSAdv.toEDHOCSigmaMitm)).succProbability +
      crhfCollisionProb edhocZMod7Scheme.msg2BindingHash
        (edhocZMod7Scheme.edhocSigmaToMsg2CRHF (zmod7SampleExp w) toyEDHOCParams
          toyEDHOCFSAdv.toEDHOCSigmaMitm) +
      ddhAdvantage 7 edhocZMod7Scheme.g
        (edhocZMod7Scheme.edhocSigmaToDDH toyEDHOCParams toyEDHOCFSAdv) +
      KeyDerivation.advantage
        ((PMF.uniformOfFintype (ZMod 7)).bind fun x =>
          (PMF.uniformOfFintype (ZMod 7)).bind fun y =>
            (PMF.uniformOfFintype (ZMod 7)).map fun z =>
              (x • edhocZMod7Scheme.g, y • edhocZMod7Scheme.g, z • edhocZMod7Scheme.g))
        (fun (gX, gY, _) => (gX, gY))
        (fun (gX, gY, gZ) => edhocZMod7Scheme.extractDH
          (edhocZMod7Scheme.hashTH2 gY ⟨0, 2, gX, false, false⟩) gZ)
        (PMF.uniformOfFintype Bool)
        (fun xy k => ProbComp.eval
          (edhocZMod7Scheme.edhocSigmaToPRK2eKDF toyEDHOCParams toyEDHOCFSAdv xy k)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => edhocZMod7Scheme.expand k q.1 q.2)
        (edhocZMod7Scheme.edhocSigmaToPRK2ePRF (zmod7SampleExp w) toyEDHOCParams toyEDHOCFSAdv) +
      KeyDerivation.advantage (PMF.uniformOfFintype Bool) id
        (fun prkOut => edhocZMod7Scheme.expand prkOut .prkExporter edhocZMod7Scheme.emptyDigest)
        (PMF.uniformOfFintype Bool)
        (fun prkOut prkExp => ProbComp.eval (edhocExporterKDFDist edhocZMod7Scheme.exportKey
          (edhocZMod7Scheme.edhocSigmaPostView (zmod7SampleExp w) toyEDHOCParams toyEDHOCFSAdv)
          (EDHOCSigmaScheme.edhocSigmaPostCont toyEDHOCFSAdv) prkOut prkExp)) +
      PRF.advantage edhocZMod7Scheme.exportKey
        (edhocExporterToPRF
          (edhocZMod7Scheme.edhocSigmaPostView (zmod7SampleExp w) toyEDHOCParams toyEDHOCFSAdv)
          (EDHOCSigmaScheme.edhocSigmaPostCont toyEDHOCFSAdv)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => edhocZMod7Scheme.expand k q.1 q.2)
        (edhocZMod7Scheme.edhocSigmaToPRK2ePRFIdeal (zmod7SampleExp w) toyEDHOCParams
          toyEDHOCFSAdv) +
      KeyDerivation.advantage
        ((PMF.uniformOfFintype (ZMod 7)).bind fun x =>
          (PMF.uniformOfFintype (ZMod 7)).bind fun y =>
            (PMF.uniformOfFintype (ZMod 7)).map fun z =>
              (x • edhocZMod7Scheme.g, y • edhocZMod7Scheme.g, z • edhocZMod7Scheme.g))
        (fun (gX, gY, _) => (gX, gY))
        (fun (gX, gY, gZ) => edhocZMod7Scheme.extractDH
          (edhocZMod7Scheme.hashTH2 gY ⟨0, 2, gX, false, false⟩) gZ)
        (PMF.uniformOfFintype Bool)
        (fun xy k => ProbComp.eval
          (edhocZMod7Scheme.edhocSigmaToPRK2eKDFIdeal toyEDHOCParams toyEDHOCFSAdv xy k)) +
      ddhAdvantage 7 edhocZMod7Scheme.g
        (edhocZMod7Scheme.edhocSigmaToDDHIdeal toyEDHOCParams toyEDHOCFSAdv) +
      6 * ((7 : ℝ≥0) / 2 ^ w)) :=
  ⟨edhocZMod7Scheme.edhocSigma_transcriptConsistency_adv_le (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) toyEDHOCParams toyEDHOCMitm,
   edhocZMod7Scheme.edhocSigma_keyInd_adv_le (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) toyEDHOCParams toyEDHOCFSAdv⟩

/-- Non-vacuity check for `AuthKEM-EDHOC` active KCI initiator explicit authentication (asserting
the exact explicit RHS including guessing term `(Fintype.card Bool : ℝ≥0)⁻¹ = 1 / 2`) plus
forward-secrecy and responder-implicit-authentication theorem instantiations. -/
example :
    let src4 :=
      (ProbComp.eval (authKEMToyScheme.authKEMInitAuthExtract toyEDHOCParams
          toyAuthKEMInitAdv)).bind fun info =>
        (ProbComp.eval ($ᵗ Bool)).map fun ssI' => (info, ssI')
    let drv4 := fun t : Option (Bool × Bool × Bool) × Bool =>
      match t.1 with
      | none => authKEMToyScheme.extractNext (Classical.arbitrary Bool) t.2
      | some (salt4, _, _) => authKEMToyScheme.extractNext salt4 t.2
    ((authKEMToyScheme.authKEMInitAuthExperiment toyEDHOCParams
        toyAuthKEMInitAdv).succProbability ≤
      Experiment.advantage
        (authKEMToyScheme.kemI.cpaExperiment ($ᵗ Bool)
          (authKEMToyScheme.authKEMInitAuthToKemI toyEDHOCParams toyAuthKEMInitAdv) false)
        (authKEMToyScheme.kemI.cpaExperiment ($ᵗ Bool)
          (authKEMToyScheme.authKEMInitAuthToKemI toyEDHOCParams toyAuthKEMInitAdv) true) +
      KeyDerivation.advantage src4 Prod.fst drv4 (PMF.uniformOfFintype Bool)
        (fun info prk4 => ProbComp.eval (authKEMToyScheme.authKEMInitAuthToPRK4e3mKDF info prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => authKEMToyScheme.expand k q.1 q.2)
        (authKEMToyScheme.authKEMInitAuthToPRK4e3mPRF toyEDHOCParams toyAuthKEMInitAdv) +
      (Fintype.card Bool : ℝ≥0)⁻¹) := by
  intro src4 drv4
  have h := authKEMToyScheme.authKEM_initExplicitAuth_adv_le ($ᵗ Bool) toyEDHOCParams
    toyAuthKEMInitAdv
  dsimp only at h
  refine h.trans (le_of_eq ?_)
  apply congrArg (· + _)
  apply congrArg (· + _)
  apply congrArg (HAdd.hAdd _)
  refine congrArg (fun f => KeyDerivation.advantage src4 Prod.fst f (PMF.uniformOfFintype Bool)
    (fun info prk4 => ProbComp.eval (authKEMToyScheme.authKEMInitAuthToPRK4e3mKDF info prk4))) ?_
  funext ⟨o, s⟩
  cases o <;> rfl

/-- Direct concrete non-vacuity check of `authKEM_keyInd_adv_le` on `authKEMToyScheme` and
`toyEDHOCParams` asserting the exact explicit RHS bound. -/
example :
    let S := authKEMToyScheme
    let p := toyEDHOCParams
    let A : AuthKEMEDHOCScheme.AuthKEMFSView Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
        (AuthKEMPlaintext3 Bool Bool Bool) → Bool × Bool × Bool → ProbComp Bool :=
      fun _ _ => pure false
    let src2e := (ProbComp.eval S.kemE.keyGen).bind fun keysE =>
      (ProbComp.eval (S.kemE.encaps keysE.1)).bind fun encE =>
        (ProbComp.eval ($ᵗ Bool)).map fun ssE' => (keysE.1, encE.1, ssE')
    let src3 := (ProbComp.eval (S.authKEMFSPrefixWithSSR p)).bind fun ps =>
      (PMF.uniformOfFintype Bool).map fun salt3 => (ps, salt3)
    let src4 := (ProbComp.eval (S.authKEMFSPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype Bool).map fun salt4 => (pref, salt4)
    Experiment.advantage (S.authKEMKeyIndExperiment p A false)
      (S.authKEMKeyIndExperiment p A true) ≤
      (Experiment.advantage
        (S.kemE.cpaExperiment ($ᵗ Bool) (S.authKEMFSToKemE false p A) false)
        (S.kemE.cpaExperiment ($ᵗ Bool) (S.authKEMFSToKemE false p A) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype Bool)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF false p A pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF false p A) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype Bool)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m false (AuthKEMEDHOCScheme.authKEMFSCont A) pref k))) +
      (PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false (S.authKEMFSPrefix p) (AuthKEMEDHOCScheme.authKEMFSCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype Bool)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF false (AuthKEMEDHOCScheme.authKEMFSCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false (S.authKEMFSPrefix p) (AuthKEMEDHOCScheme.authKEMFSCont A)) +
      KeyDerivation.advantage (PMF.uniformOfFintype Bool) id
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype Bool)
        (fun prkOut prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey
          (S.authKEMTailPostView (S.authKEMFSPrefix p))
          (AuthKEMEDHOCScheme.authKEMTailPostCont (AuthKEMEDHOCScheme.authKEMFSCont A))
          prkOut prkExp)) +
      PRF.advantage S.exportKey
        (edhocExporterToPRF (S.authKEMTailPostView (S.authKEMFSPrefix p))
          (AuthKEMEDHOCScheme.authKEMTailPostCont (AuthKEMEDHOCScheme.authKEMFSCont A))) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true (S.authKEMFSPrefix p) (AuthKEMEDHOCScheme.authKEMFSCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype Bool)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF true (AuthKEMEDHOCScheme.authKEMFSCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true (S.authKEMFSPrefix p) (AuthKEMEDHOCScheme.authKEMFSCont A))) +
      (Experiment.advantage
        (S.kemE.cpaExperiment ($ᵗ Bool) (S.authKEMFSToKemE true p A) false)
        (S.kemE.cpaExperiment ($ᵗ Bool) (S.authKEMFSToKemE true p A) true) +
      KeyDerivation.advantage src2e (fun (pkE, ctE, _) => (pkE, ctE))
        (fun (pkE, ctE, ssE) =>
          S.extract2e (S.hashTH2 ctE ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩) ssE)
        (PMF.uniformOfFintype Bool)
        (fun pkct k => ProbComp.eval (S.authKEMFSToPRK2eKDF true p A pkct k)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMFSToPRK2ePRF true p A) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, ssR), salt3) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype Bool)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m true (AuthKEMEDHOCScheme.authKEMFSCont A) pref k))) :=
  authKEMToyScheme.authKEM_keyInd_adv_le ($ᵗ Bool) toyEDHOCParams (fun _ _ => pure false)

/-- Direct concrete non-vacuity check of `authKEM_respImplicitAuth_adv_le` on `authKEMToyScheme`
and `toyEDHOCParams` asserting the exact explicit RHS bound. -/
example :
    let S := authKEMToyScheme
    let p := toyEDHOCParams
    let A : AuthKEMEDHOCScheme.AuthKEMRespAuthView Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
        Bool (AuthKEMPlaintext3 Bool Bool Bool) → Bool × Bool × Bool → ProbComp Bool :=
      fun _ _ => pure false
    let src3 := (ProbComp.eval (S.authKEMRespAuthPrefixWithSalt p)).bind fun ps =>
      (ProbComp.eval ($ᵗ Bool)).map fun ssR' => (ps, ssR')
    let src4 := (ProbComp.eval (S.authKEMRespAuthPrefix p)).bind fun pref =>
      (PMF.uniformOfFintype Bool).map fun salt4 => (pref, salt4)
    Experiment.advantage (S.authKEMRespAuthExperiment p A false)
      (S.authKEMRespAuthExperiment p A true) ≤
      (Experiment.advantage
        (S.kemR.cpaExperiment ($ᵗ Bool) (S.authKEMRespAuthToKemR false p A) false)
        (S.kemR.cpaExperiment ($ᵗ Bool) (S.authKEMRespAuthToKemR false p A) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype Bool)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m false (AuthKEMEDHOCScheme.authKEMRespAuthCont A) pref k))) +
      (PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF false (S.authKEMRespAuthPrefix p)
          (AuthKEMEDHOCScheme.authKEMRespAuthCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype Bool)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF false (AuthKEMEDHOCScheme.authKEMRespAuthCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF false (S.authKEMRespAuthPrefix p)
          (AuthKEMEDHOCScheme.authKEMRespAuthCont A)) +
      KeyDerivation.advantage (PMF.uniformOfFintype Bool) id
        (fun prkOut => S.expand prkOut .prkExporter S.emptyDigest) (PMF.uniformOfFintype Bool)
        (fun prkOut prkExp => ProbComp.eval (edhocExporterKDFDist S.exportKey
          (S.authKEMTailPostView (S.authKEMRespAuthPrefix p))
          (AuthKEMEDHOCScheme.authKEMTailPostCont (AuthKEMEDHOCScheme.authKEMRespAuthCont A))
          prkOut prkExp)) +
      PRF.advantage S.exportKey
        (edhocExporterToPRF (S.authKEMTailPostView (S.authKEMRespAuthPrefix p))
          (AuthKEMEDHOCScheme.authKEMTailPostCont (AuthKEMEDHOCScheme.authKEMRespAuthCont A))) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK4e3mToPRF true (S.authKEMRespAuthPrefix p)
          (AuthKEMEDHOCScheme.authKEMRespAuthCont A)) +
      KeyDerivation.advantage src4 Prod.fst
        (fun ((_, _, ssI, _, _), salt4) => S.extractNext salt4 ssI)
        (PMF.uniformOfFintype Bool)
        (fun pref prk4 => ProbComp.eval
          (S.authKEMPRK4e3mToKDF true (AuthKEMEDHOCScheme.authKEMRespAuthCont A) pref prk4)) +
      PRF.advantage (fun k (q : EDHOCLabel × Bool) => S.expand k q.1 q.2)
        (S.authKEMPRK3e2mToPRF true (S.authKEMRespAuthPrefix p)
          (AuthKEMEDHOCScheme.authKEMRespAuthCont A))) +
      (Experiment.advantage
        (S.kemR.cpaExperiment ($ᵗ Bool) (S.authKEMRespAuthToKemR true p A) false)
        (S.kemR.cpaExperiment ($ᵗ Bool) (S.authKEMRespAuthToKemR true p A) true) +
      KeyDerivation.advantage src3 (fun ((pref, _), _) => pref)
        (fun ((_, salt3), ssR) => S.extractNext salt3 ssR)
        (PMF.uniformOfFintype Bool)
        (fun pref k => ProbComp.eval
          (S.authKEMRunFromPRK3e2m true (AuthKEMEDHOCScheme.authKEMRespAuthCont A) pref k))) :=
  authKEMToyScheme.authKEM_respImplicitAuth_adv_le ($ᵗ Bool) toyEDHOCParams (fun _ _ => pure false)

/-- Non-vacuity check for all six Group OSCORE security reductions (Cross-Mode, Multi-Sender CPA &
INT-CTXT, Group Mode Source Auth, Pairwise Mode Insider CPA & INT-CTXT) asserting exact explicit
RHS bounds. -/
example (w : ℕ) :
    let deriveMode : Bool → GroupOSCOREMode → Bool := fun mk m =>
      match m with | .groupMode => mk | .pairwiseMode => !mk
    let src := (PMF.uniformOfFintype (ZMod 7)).bind fun a =>
      (PMF.uniformOfFintype (ZMod 7)).bind fun b =>
        (PMF.uniformOfFintype (ZMod 7)).map fun c =>
          (a • groupOSCOREZMod7Scheme.g, b • groupOSCOREZMod7Scheme.g,
            c • groupOSCOREZMod7Scheme.g)
    let baseKey := groupOSCOREZMod7Scheme.deriveSenderKey false false false
    let Acpa : ProbOracleComp (fun _ : MessagePair Bool × Bool × (Bool × Bool) => Option Bool)
        Bool := pure false
    let Aic : ProbOracleComp (fun _ : NonceCipher.EncQuery Bool Bool (Bool × Bool) => Option Bool)
        (Option (NonceCipher.Forgery Bool Bool (Bool × Bool))) := pure none
    (Experiment.advantage
        (groupOSCORECrossModeExperiment deriveMode (fun _ => pure false) false)
        (groupOSCORECrossModeExperiment deriveMode (fun _ => pure false) true) ≤
      PRF.advantage deriveMode (groupOSCORECrossModeToPRF fun _ => pure false)) ∧
    ((groupOSCOREZMod7Scheme.groupOSCOREExtendedCipher false).cpaAdvantage ($ᵗ Bool)
        (fun _ _ => true) (validNoncePair (fun _ => true) (fun _ => true)) Acpa ≤
      PRF.advantage (fun mk sid => groupOSCOREZMod7Scheme.deriveSenderKey mk false sid)
        (kdfCPAReduction groupOSCOREZMod7Scheme.aead (fun _ _ => true) (fun _ => true)
          (fun _ => true) false Acpa) +
      PRF.advantage (fun mk sid => groupOSCOREZMod7Scheme.deriveSenderKey mk false sid)
        (kdfCPAReduction groupOSCOREZMod7Scheme.aead (fun _ _ => true) (fun _ => true)
          (fun _ => true) true Acpa) +
      ∑ j ∈ Finset.range 0,
        groupOSCOREZMod7Scheme.aead.cpaAdvantage ($ᵗ Bool) (fun _ _ => true) (fun _ => true)
          (hybridCPAReduction groupOSCOREZMod7Scheme.aead (fun _ _ => true) (fun _ => true)
            (fun _ => true) ($ᵗ Bool) j Acpa)) ∧
    ((groupOSCOREZMod7Scheme.groupOSCOREExtendedCipher false).intCtxtAdvantage ($ᵗ Bool)
        (fun _ => true) (validNoncePair (fun _ => true) (fun _ => true)) Aic ≤
      PRF.advantage (fun mk sid => groupOSCOREZMod7Scheme.deriveSenderKey mk false sid)
        (kdfIntCtxtReduction groupOSCOREZMod7Scheme.aead (fun _ => true) (fun _ => true)
          (fun _ => true) Aic) +
      ∑ j ∈ Finset.range 0,
        groupOSCOREZMod7Scheme.aead.intCtxtAdvantage ($ᵗ Bool) (fun _ => true) (fun _ => true)
          (slotIntCtxtReduction groupOSCOREZMod7Scheme.aead (fun _ => true)
            (fun _ => true) (fun _ => true) ($ᵗ Bool) j Aic)) ∧
    ((groupOSCOREZMod7Scheme.groupOSCOREGroupAuthExperiment false false false
        (fun _ => pure (0, false, ⟨false, false⟩))).succProbability ≤
      (groupOSCOREZMod7Scheme.counterSig.eufCmaExperiment
        (groupOSCOREZMod7Scheme.groupOSCOREToCounterSigForger false false false
          (fun _ => pure (0, false, ⟨false, false⟩)))).succProbability) ∧
    ((groupOSCOREZMod7Scheme.groupOSCOREPairwiseInsiderIntCtxtExperiment false false false false
        false (fun _ => true) (fun _ => true) (fun _ _ => pure none)).succProbability ≤
      ddhAdvantage 7 groupOSCOREZMod7Scheme.g
        (groupOSCOREZMod7Scheme.groupOSCOREPairwiseIntCtxtToDDH false false false false false
          (fun _ => true) (fun _ => true) (fun _ _ => pure none)) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) =>
          groupOSCOREZMod7Scheme.derivePairwiseKey baseKey false false dh false false)
        (PMF.uniformOfFintype Bool)
        (fun pks k => ProbComp.eval
          (groupOSCOREZMod7Scheme.groupOSCOREPairwiseIntCtxtToKDF (fun _ => true) (fun _ => true)
            (fun _ _ => pure none) pks k)) +
      2 * ((7 : ℝ≥0) / 2 ^ w) +
      groupOSCOREZMod7Scheme.aead.intCtxtAdvantage ($ᵗ Bool) (fun _ => true) (fun _ => true)
        (groupOSCOREZMod7Scheme.groupOSCOREPairwiseIntCtxtToAEAD (zmod7SampleExp w)
          (fun _ _ => pure none))) := by
  have hUnif : ProbComp.eval ($ᵗ Bool) = PMF.uniformOfFintype Bool := ProbComp.eval_uniform Bool
  have hPB_cpa : PrefixBudgeted (Q := MessagePair Bool × Bool × (Bool × Bool))
      (spec := fun _ => Option Bool) cpaQueryPrefix (fun _ => none) [] 0 (pure false) :=
    PrefixBudgeted.pureSeen (by simp)
  have hPB_ic : PrefixBudgeted (Q := NonceCipher.EncQuery Bool Bool (Bool × Bool))
      (α := Option (NonceCipher.Forgery Bool Bool (Bool × Bool)))
      (spec := fun _ => Option Bool) encQueryPrefix forgeryPrefix [] 0 (pure none) :=
    PrefixBudgeted.pureSeen (by simp)
  exact ⟨groupOSCORE_crossMode_keyIndep_adv_le _ _,
    groupOSCOREZMod7Scheme.groupOSCORE_multiSender_cpa_adv_le false _ _ _ hUnif hPB_cpa,
    groupOSCOREZMod7Scheme.groupOSCORE_multiSender_intCtxt_adv_le false _ _ _ hUnif hPB_ic,
    groupOSCOREZMod7Scheme.groupOSCORE_groupMode_sourceAuth_adv_le false false false _,
    groupOSCOREZMod7Scheme.groupOSCORE_pairwiseMode_insider_intCtxt_adv_le (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) false false false false false _ _ _⟩

/-- Concrete non-vacuity checks of `groupOSCORE_pairwiseMode_insider_cpa_adv_le` and all three
stateful exporter-composition theorems (`edhocSigmaToGroupOSCORE_cpa_adv_le`,
`edhocSigmaToGroupOSCORE_intCtxt_adv_le`, `authKEMToGroupOSCORE_cpa_adv_le`) asserting exact
explicit RHS bounds. -/
example (w : ℕ) :
    let SO := groupOSCOREZMod7Scheme
    let SE := edhocZMod7Scheme
    let SA := authKEMToyScheme
    let src := (PMF.uniformOfFintype (ZMod 7)).bind fun a =>
      (PMF.uniformOfFintype (ZMod 7)).bind fun b =>
        (PMF.uniformOfFintype (ZMod 7)).map fun c => (a • SO.g, b • SO.g, c • SO.g)
    let baseKey := SO.deriveSenderKey false false false
    let Bcpa := edhocSigmaOSCOREToMultiSenderCPA SE (zmod7SampleExp w) toyEDHOCParams toyEDHOCMitm
      (fun _ _ _ => pure false)
    let Bic := edhocSigmaOSCOREToMultiSenderIntCtxt SE (zmod7SampleExp w) toyEDHOCParams
      toyEDHOCMitm (fun _ _ _ => pure none)
    let Bkem := authKEMOSCOREToMultiSenderCPA SA toyEDHOCParams (fun _ => pure false)
    (Experiment.advantage
        (SO.groupOSCOREPairwiseInsiderCPAExperiment false false false false false
          (fun _ _ => true) (fun _ => true) (fun _ _ => pure false) false)
        (SO.groupOSCOREPairwiseInsiderCPAExperiment false false false false false
          (fun _ _ => true) (fun _ => true) (fun _ _ => pure false) true) ≤
      (ddhAdvantage 7 SO.g
        (SO.groupOSCOREPairwiseCPAToDDH false false false false false
          (fun _ _ => true) (fun _ => true) (fun _ _ => pure false) false) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => SO.derivePairwiseKey baseKey false false dh false false)
        (PMF.uniformOfFintype Bool)
        (fun pks k => ProbComp.eval (SO.groupOSCOREPairwiseCPAToKDF
          (fun _ _ => true) (fun _ => true) (fun _ _ => pure false) false pks k)) +
      2 * ((7 : ℝ≥0) / 2 ^ w)) +
      SO.aead.cpaAdvantage ($ᵗ Bool) (fun _ _ => true) (fun _ => true)
        (SO.groupOSCOREPairwiseCPAToAEAD (zmod7SampleExp w) (fun _ _ => pure false)) +
      (ddhAdvantage 7 SO.g
        (SO.groupOSCOREPairwiseCPAToDDH false false false false false
          (fun _ _ => true) (fun _ => true) (fun _ _ => pure false) true) +
      KeyDerivation.advantage src (fun (pkS, pkR, _) => (pkS, pkR))
        (fun (_, _, dh) => SO.derivePairwiseKey baseKey false false dh false false)
        (PMF.uniformOfFintype Bool)
        (fun pks k => ProbComp.eval (SO.groupOSCOREPairwiseCPAToKDF
          (fun _ _ => true) (fun _ => true) (fun _ _ => pure false) true pks k)) +
      2 * ((7 : ℝ≥0) / 2 ^ w))) ∧
    (Experiment.advantage
        (edhocSigmaGroupOSCORECPAExperiment SE SO toyEDHOCParams false
          (fun _ _ => true) (fun _ => true) (fun _ => true) toyEDHOCMitm
          (fun _ _ _ => pure false) false)
        (edhocSigmaGroupOSCORECPAExperiment SE SO toyEDHOCParams false
          (fun _ _ => true) (fun _ => true) (fun _ => true) toyEDHOCMitm
          (fun _ _ _ => pure false) true) ≤
      Experiment.advantage
        (SE.edhocSigmaKeyIndExperiment toyEDHOCParams
          (edhocSigmaOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            toyEDHOCMitm (fun _ _ _ => pure false) false) false)
        (SE.edhocSigmaKeyIndExperiment toyEDHOCParams
          (edhocSigmaOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            toyEDHOCMitm (fun _ _ _ => pure false) false) true) +
      (PRF.advantage (fun mk sid => SO.deriveSenderKey mk false sid)
        (kdfCPAReduction SO.aead (fun _ _ => true) (fun _ => true) (fun _ => true) false Bcpa) +
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk false sid)
        (kdfCPAReduction SO.aead (fun _ _ => true) (fun _ => true) (fun _ => true) true Bcpa) +
      ∑ j ∈ Finset.range 0,
        SO.aead.cpaAdvantage ($ᵗ Bool) (fun _ _ => true) (fun _ => true)
          (hybridCPAReduction SO.aead (fun _ _ => true) (fun _ => true) (fun _ => true)
            ($ᵗ Bool) j Bcpa)) +
      Experiment.advantage
        (SE.edhocSigmaKeyIndExperiment toyEDHOCParams
          (edhocSigmaOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            toyEDHOCMitm (fun _ _ _ => pure false) true) false)
        (SE.edhocSigmaKeyIndExperiment toyEDHOCParams
          (edhocSigmaOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            toyEDHOCMitm (fun _ _ _ => pure false) true) true) +
      4 * ((7 : ℝ≥0) / 2 ^ w)) ∧
    ((edhocSigmaGroupOSCOREIntCtxtExperiment SE SO toyEDHOCParams false
        (fun _ => true) (fun _ => true) (fun _ => true) toyEDHOCMitm
        (fun _ _ _ => pure none)).succProbability ≤
      Experiment.advantage
        (SE.edhocSigmaKeyIndExperiment toyEDHOCParams
          (edhocSigmaOSCOREToFSIntCtxt SO false (fun _ => true) (fun _ => true) (fun _ => true)
            toyEDHOCMitm (fun _ _ _ => pure none)) false)
        (SE.edhocSigmaKeyIndExperiment toyEDHOCParams
          (edhocSigmaOSCOREToFSIntCtxt SO false (fun _ => true) (fun _ => true) (fun _ => true)
            toyEDHOCMitm (fun _ _ _ => pure none)) true) +
      (PRF.advantage (fun mk sid => SO.deriveSenderKey mk false sid)
        (kdfIntCtxtReduction SO.aead (fun _ => true) (fun _ => true) (fun _ => true) Bic) +
      ∑ j ∈ Finset.range 0,
        SO.aead.intCtxtAdvantage ($ᵗ Bool) (fun _ => true) (fun _ => true)
          (slotIntCtxtReduction (N₁ := Bool) SO.aead (fun _ => true) (fun _ => true) (fun _ => true)
            ($ᵗ Bool) j Bic)) +
      2 * ((7 : ℝ≥0) / 2 ^ w)) ∧
    (Experiment.advantage
        (authKEMGroupOSCORECPAExperiment SA SO toyEDHOCParams false
          (fun _ _ => true) (fun _ => true) (fun _ => true) (fun _ => pure false) false)
        (authKEMGroupOSCORECPAExperiment SA SO toyEDHOCParams false
          (fun _ _ => true) (fun _ => true) (fun _ => true) (fun _ => pure false) true) ≤
      Experiment.advantage
        (SA.authKEMKeyIndExperiment toyEDHOCParams
          (authKEMOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            (fun _ => pure false) false) false)
        (SA.authKEMKeyIndExperiment toyEDHOCParams
          (authKEMOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            (fun _ => pure false) false) true) +
      (PRF.advantage (fun mk sid => SO.deriveSenderKey mk false sid)
        (kdfCPAReduction SO.aead (fun _ _ => true) (fun _ => true) (fun _ => true) false Bkem) +
      PRF.advantage (fun mk sid => SO.deriveSenderKey mk false sid)
        (kdfCPAReduction SO.aead (fun _ _ => true) (fun _ => true) (fun _ => true) true Bkem) +
      ∑ j ∈ Finset.range 0,
        SO.aead.cpaAdvantage ($ᵗ Bool) (fun _ _ => true) (fun _ => true)
          (hybridCPAReduction SO.aead (fun _ _ => true) (fun _ => true) (fun _ => true)
            ($ᵗ Bool) j Bkem)) +
      Experiment.advantage
        (SA.authKEMKeyIndExperiment toyEDHOCParams
          (authKEMOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            (fun _ => pure false) true) false)
        (SA.authKEMKeyIndExperiment toyEDHOCParams
          (authKEMOSCOREToFSCPA SO false (fun _ _ => true) (fun _ => true) (fun _ => true)
            (fun _ => pure false) true) true)) :=
  ⟨groupOSCOREZMod7Scheme.groupOSCORE_pairwiseMode_insider_cpa_adv_le (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) false false false false false (fun _ _ => true) (fun _ => true)
      (fun _ _ => pure false),
   edhocSigmaToGroupOSCORE_cpa_adv_le edhocZMod7Scheme groupOSCOREZMod7Scheme (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) toyEDHOCParams false (fun _ _ => true) (fun _ => true)
      (fun _ => true) toyEDHOCMitm (ProbComp.eval_uniform Bool) (q₁ := 0)
      (A := fun _ _ _ => pure false) (fun _ _ _ => PrefixBudgeted.pureSeen (by simp)),
   edhocSigmaToGroupOSCORE_intCtxt_adv_le edhocZMod7Scheme groupOSCOREZMod7Scheme (zmod7SampleExp w)
      (closeTo_zmod7SampleExp w) toyEDHOCParams false (fun _ => true) (fun _ => true)
      (fun _ => true) toyEDHOCMitm (ProbComp.eval_uniform Bool) (q₁ := 0)
      (A := fun _ _ _ => pure none) (fun _ _ _ => PrefixBudgeted.pureSeen (by simp)),
   authKEMToGroupOSCORE_cpa_adv_le authKEMToyScheme groupOSCOREZMod7Scheme toyEDHOCParams false
      (fun _ _ => true) (fun _ => true) (fun _ => true) (ProbComp.eval_uniform Bool) (q₁ := 0)
      (A := fun _ => pure false) (fun _ => PrefixBudgeted.pureSeen (by simp))⟩

/-! ## 6. Concrete `EDHOCEfficiency.lean` & `Efficiency.lean` Context & PPT Witnesses -/

private def edhocZMod7Ctx (w : ℕ) :
    EDHOCSigmaEncCtx edhocZMod7Scheme (zmod7SampleExp w) Unit Unit Unit where
  encG := encZMod7
  encExp := encZMod7
  encK := encBool
  encD := encBool
  encCID := encBool
  encCred := encBool
  encEAD := encBool
  encPK := encUnit
  encSK := encUnit
  encSig := encBool
  encCT3 := encEDHOCPlaintext3 encBool encBool encBool
  encSt₁ := encUnit
  encSt₂ := encUnit
  encSt₃ := encUnit
  hSampleExp := isPPTOn_zmod7SampleExp w
  hUnifK := isPPTOn_uniform_bool encUnit
  hSmul := ComputableInPolyTime.of_finite _
  hSigKeyGen := by realize_ppt [edhocZMod7Scheme, toySigScheme]
  hSigSign := by realize_ppt [edhocZMod7Scheme, toySigScheme]
  hSigVerify := by realize_ppt [edhocZMod7Scheme, toySigScheme]
  hHashTH2 := by
    have hEq : ComputableInPolyTime (fun p : ZMod 7 × ZMod 7 => decide (p.1 = p.2))
        (encProd encZMod7 encZMod7) encBool := ComputableInPolyTime.of_finite _
    have hProj : ComputableInPolyTime
        (fun (gY, m1) => (gY, m1.gX))
        (encProd encZMod7 (encEDHOCMsg1 encZMod7 encBool encBool))
        (encProd encZMod7 encZMod7) := by
      realize_ppt
    exact (hEq.comp hProj).of_enc_eq fun ⟨_, _⟩ => rfl
  hHashCtx2 := by realize_ppt [edhocZMod7Scheme]
  hHashTH3 := by realize_ppt [edhocZMod7Scheme]
  hHashCtx3 := by realize_ppt [edhocZMod7Scheme]
  hHashTH4 := by realize_ppt [edhocZMod7Scheme]
  hExtractDH := ComputableInPolyTime.of_finite _
  hExpand := ComputableInPolyTime.of_finite _
  hExportKey := by realize_ppt [edhocZMod7Scheme]
  hMask2 := by realize_ppt [edhocZMod7Scheme]
  hAead3Enc := by realize_ppt [edhocZMod7Scheme, toyEDHOCAEAD3]
  hAead3Dec := by realize_ppt [edhocZMod7Scheme, toyEDHOCAEAD3]

private def authKEMToyCtx : AuthKEMEncCtx authKEMToyScheme where
  encPKE := encBool
  encSKE := encBool
  encCTE := encBool
  encPKR := encBool
  encSKR := encBool
  encCTR := encBool
  encPKI := encBool
  encSKI := encBool
  encCTI := encBool
  encSS := encBool
  encK := encBool
  encD := encBool
  encCID := encBool
  encCred := encBool
  encEAD := encBool
  encCT3 := encAuthKEMPlaintext3 encBool encBool encBool
  hUnifK := isPPTOn_uniform_bool encUnit
  hKemEKeyGen := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hKemEEncaps := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hKemRKeyGen := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hKemREncaps := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hKemRDecaps := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hKemIKeyGen := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hKemIEncaps := by realize_ppt [authKEMToyScheme, toyBoolKEM]
  hHashTH2 := by realize_ppt [authKEMToyScheme]
  hHashTH3 := by realize_ppt [authKEMToyScheme]
  hHashCtx3 := by realize_ppt [authKEMToyScheme]
  hHashTH4 := by realize_ppt [authKEMToyScheme]
  hExtract2e := by realize_ppt [authKEMToyScheme]
  hExtractNext := by realize_ppt [authKEMToyScheme]
  hExpand := ComputableInPolyTime.of_finite _
  hExportKey := by realize_ppt [authKEMToyScheme]
  hMask2 := by realize_ppt [authKEMToyScheme]
  hAead3Enc := by realize_ppt [authKEMToyScheme, toyAuthKEMAEAD3]
  hAead3Dec := by realize_ppt [authKEMToyScheme, toyAuthKEMAEAD3]

private def groupOSCOREZMod7Ctx (w : ℕ) :
    GroupOSCOREEncCtx groupOSCOREZMod7Scheme (zmod7SampleExp w) where
  encG := encZMod7
  encExp := encZMod7
  encMK := encBool
  encK := encBool
  encM := encBool
  encD := encBool
  encCT := encBool
  encN := encBool
  encSID := encBool
  encGID := encBool
  encCred := encBool
  encPK := encUnit
  encSig := encBool
  hSampleExp := isPPTOn_zmod7SampleExp w
  hSmul := ComputableInPolyTime.of_finite _
  hDeriveCommonIV := ComputableInPolyTime.of_finite _
  hDeriveSenderKey := ComputableInPolyTime.of_finite _
  hDerivePairwiseKey := ComputableInPolyTime.of_finite _
  hMkNonce := by
    let f : Bool × Bool × Bool → Bool := fun (c, s, b) => xor c (xor s b)
    have hf : ComputableInPolyTime f (encProd encBool (encProd encBool encBool)) encBool :=
      ComputableInPolyTime.of_finite f
    have hproj : ComputableInPolyTime (fun (c, s, piv) => (c, s, decide (piv % 2 = 1)))
        (encProd encBool (encProd encBool encNat))
        (encProd encBool (encProd encBool encBool)) := by
      realize_ppt
    exact (hf.comp hproj).of_enc_eq fun ⟨c, s, piv⟩ => rfl
  hAeadEnc := ComputableInPolyTime.of_finite _
  hAeadDec := ComputableInPolyTime.of_finite _

private def cpaQueryToBitVec (q : MessagePair Bool × Bool × Bool) : BitVec 4 :=
  BitVec.ofBoolListLE [q.1.msg₀, q.1.msg₁, q.2.1, q.2.2]

private def bitVecToCPAQuery (v : BitVec 4) : MessagePair Bool × Bool × Bool :=
  (⟨v.getLsbD 0, v.getLsbD 1⟩, v.getLsbD 2, v.getLsbD 3)

private def optBoolToBitVec : Option Bool → BitVec 2
  | none => 0#2
  | some false => 1#2
  | some true => 2#2

private def bitVecToOptBool : BitVec 2 → Option Bool
  | 1#2 => some false
  | 2#2 => some true
  | _ => none

/-- Concrete 4-bit `OracleCodec` for single-user `Bool` CPA queries `(⟨m₀, m₁⟩, ad, n)` and
2-bit `Option Bool` replies. -/
private def toyCPACodec :
    OracleCodec Unit (MessagePair Bool × Bool × Bool) fun _ => Option Bool where
  encodeQuery q := ((), encBitVec 4 (cpaQueryToBitVec q))
  decodeQuery req := (decBitVec 4 req.2).map bitVecToCPAQuery
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ ⟨⟨m₀, m₁⟩, ad, n⟩
    simp only [Option.map_eq_some_iff, decBitVec_eq_some_iff, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨v, rfl, hv⟩
      have hInv : ∀ u : BitVec 4, cpaQueryToBitVec (bitVecToCPAQuery u) = u := by decide
      rw [← hv, hInv v]
    · intro h
      refine ⟨cpaQueryToBitVec (⟨m₀, m₁⟩, ad, n), h.symm, ?_⟩
      cases m₀ <;> cases m₁ <;> cases ad <;> cases n <;> rfl
  encodeReply _ :=
    ⟨fun r => encBitVec 2 (optBoolToBitVec r),
     fun a b h => by
      have hInj := (encBitVec 2).injective h
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [optBoolToBitVec]⟩

/-- Concrete `PolyCodec` witness for single-user `Bool` CPA queries (no uninstantiated codec
parameters). -/
private def toyCPAPolyCodec (w : ℕ) :
    PolyCodec (MessagePair Bool × Bool × Bool) (Option Bool)
      (groupOSCOREZMod7Ctx w).encCPAQuery (encSilentOption encBool) where
  codec := toyCPACodec
  hDecodeQuery := by
    have hDec : ComputableInPolyTime (fun req : Unit × List Bool => decBitVec 4 req.2)
        (encProd encUnit encBits) (encOption (encBitVec 4)) :=
      (ComputableInPolyTime.decBitVec 4).comp (ComputableInPolyTime.snd _ _)
    have hQuad : ComputableInPolyTime
        (fun ov : Option (BitVec 4) =>
          ov.map fun v => (v.getLsbD 0, v.getLsbD 1, v.getLsbD 2, v.getLsbD 3))
        (encOption (encBitVec 4))
        (encOption (encProd encBool (encProd encBool (encProd encBool encBool)))) :=
      ComputableInPolyTime.of_finite _
    have hWrap : ComputableInPolyTime
        (fun ot : Option (Bool × Bool × Bool × Bool) =>
          ot.map fun (m₀, m₁, ad, n) => (⟨m₀, m₁⟩, ad, n))
        (encOption (encProd encBool (encProd encBool (encProd encBool encBool))))
        (encOption (groupOSCOREZMod7Ctx w).encCPAQuery) := by
      realize_ppt
    exact (hWrap.comp (hQuad.comp hDec)).of_enc_eq fun ⟨⟨⟩, bits⟩ => by
      simp only [toyCPACodec, Function.comp_apply, Option.map_map]
      rfl
  hEncodeQuery := by
    have hUnpack : ComputableInPolyTime
        (fun q : MessagePair Bool × Bool × Bool => (q.1.msg₀, q.1.msg₁, q.2.1, q.2.2))
        (groupOSCOREZMod7Ctx w).encCPAQuery
        (encProd encBool (encProd encBool (encProd encBool encBool))) := by
      realize_ppt
    have hToBits : ComputableInPolyTime
        (fun t : Bool × Bool × Bool × Bool =>
          encBitVec 4 (BitVec.ofBoolListLE [t.1, t.2.1, t.2.2.1, t.2.2.2]))
        (encProd encBool (encProd encBool (encProd encBool encBool))) encBits :=
      ComputableInPolyTime.of_finite _
    exact ((ComputableInPolyTime.const ()).prod (hToBits.comp hUnpack)).of_enc_eq fun _ => rfl
  hEncodeReply := by
    have hRep : ComputableInPolyTime (fun r : Option Bool => encBitVec 2 (optBoolToBitVec r))
        (encSilentOption encBool) encBits := ComputableInPolyTime.of_finite _
    exact (hRep.comp (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  replyCap _ := 2
  decodeReply _ bits := bitVecToOptBool ((Decoder.bitVec 2).decode bits)
  hReplyCap := ComputableInPolyTime.const 2
  hDecodeReply := by
    have hToOpt : ComputableInPolyTime bitVecToOptBool (encBitVec 2) (encSilentOption encBool) :=
      ComputableInPolyTime.of_finite _
    exact hToOpt.comp ((Decoder.bitVec 2).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
  defaultQuery := (⟨false, false⟩, false, false)

/-- Concrete non-vacuity witness instantiating `EDHOCSigmaEncCtx`, `AuthKEMEncCtx`,
`GroupOSCOREEncCtx`, and `toyCPAPolyCodec`, certifying strict-PPT reductions from BOTH
`EDHOCEfficiency.lean` and `Efficiency.lean`. -/
example (w : ℕ) :
    IsPPTOn (encIoTDDHTriple encZMod7) encBool
      (fun (x, y, z) => edhocZMod7Scheme.edhocSigmaToDDH toyEDHOCParams toyEDHOCFSAdv x y z) ∧
    IsPPTOn encUnit (edhocZMod7Ctx w).encM2BindPair
      (fun _ => edhocZMod7Scheme.edhocSigmaToMsg2CRHF (zmod7SampleExp w) toyEDHOCParams
        toyEDHOCMitm) ∧
    IsPPTOn (ROBitString.encKemChallenge encBool encBool encBool) encBool
      (authKEMToyScheme.authKEMFSToKemE false toyEDHOCParams fun _ _ => pure false) ∧
    IsPPTOn (ROBitString.encKemChallenge encBool encBool encBool) encBool
      (authKEMToyScheme.authKEMRespAuthToKemR false toyEDHOCParams fun _ _ => pure false) ∧
    IsPPTOn (ROBitString.encKemChallenge encBool encBool encBool) encBool
      (authKEMToyScheme.authKEMInitAuthToKemI toyEDHOCParams toyAuthKEMInitAdv) ∧
    IsPPTOn (encProd encBool encBool) encBool
      (fun (k₁, k₂) => edhocExporterKDFDist authKEMToyScheme.exportKey (pure ())
        (fun _ _ _ _ => pure false) k₁ k₂) ∧
    IsPPTOn (encIoTDDHTriple encZMod7) encBool
      (fun (pkS, pkR, dhShared) =>
        groupOSCOREZMod7Scheme.groupOSCOREPairwiseCPAToDDH true false true false true
          (fun _ _ => true) (fun _ => true)
          (fun _ _ => (toyCPAPolyCodec w).codec.adapt (pure false)) false pkS pkR dhShared) :=
  ⟨isPPTOn_edhocSigmaToDDH (edhocZMod7Ctx w) toyEDHOCParams toyEDHOCFSAdv
      (by dsimp only [toyEDHOCFSAdv, toyEDHOCMitm]; realize_ppt)
      (by dsimp only [toyEDHOCFSAdv, toyEDHOCMitm]; realize_ppt)
      (by dsimp only [toyEDHOCFSAdv, toyEDHOCMitm]; realize_ppt)
      (by dsimp only [toyEDHOCFSAdv]; realize_ppt),
   isPPTOn_edhocSigmaToMsg2CRHF (edhocZMod7Ctx w) toyEDHOCParams toyEDHOCMitm
      (by dsimp only [toyEDHOCMitm]; realize_ppt)
      (by dsimp only [toyEDHOCMitm]; realize_ppt),
   isPPTOn_authKEMFSToKemE authKEMToyCtx false toyEDHOCParams (fun _ _ => pure false)
      (by realize_ppt),
   isPPTOn_authKEMRespAuthToKemR authKEMToyCtx false toyEDHOCParams (fun _ _ => pure false)
      (by realize_ppt),
   isPPTOn_authKEMInitAuthToKemI authKEMToyCtx encUnit toyEDHOCParams toyAuthKEMInitAdv
      (by dsimp only [toyAuthKEMInitAdv]; realize_ppt)
      (by dsimp only [toyAuthKEMInitAdv]; realize_ppt),
   isPPTOn_edhocExporterKDFDist (encV := encUnit) authKEMToyScheme.exportKey
      (by realize_ppt [authKEMToyScheme]) (pure ()) (by realize_ppt)
      (fun _ _ _ _ => pure false) (by realize_ppt),
   isPPTOn_groupOSCOREPairwiseCPAToDDH (groupOSCOREZMod7Ctx w) true false true false true
      (fun _ _ => true) (fun _ => true) false (by realize_ppt) (by realize_ppt)
      (toyCPAPolyCodec w) (fun _ _ => pure false) (by realize_ppt)⟩

end CslibFrontierTests.Crypto.EDHOCGroupOSCORE
