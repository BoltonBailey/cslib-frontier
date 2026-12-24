/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Protocols.PAKE.CPace.Framing
import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Spec

/-!
# Parameter/wire vectors and synthetic-stub transcripts for `draft-vos-cfrg-pqpake`

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, default
`maxHeartbeats`) parameter, wire-framing, HKDF helper, and synthetic-stub transcript checks
exercising the canonical definitions in `CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.{Encoding,Spec}`
directly alongside RFC 5869 HKDF-SHA-256 [RFC5869] and FIPS 180-4 SHA-256 [NISTFIPS1804].

This module complements (and does not duplicate) the 23 inline `private example`s in
`CslibFrontier/Crypto/Protocols/PAKE/PQPAKE/Encoding.lean`, the 9 toy-KDF inline `private example`s
in `CslibFrontier/Crypto/Protocols/PAKE/PQPAKE/Spec.lean`, and the 4 edge-case checks in
`CslibFrontierTests/Crypto/AdversarialVectors/PAKEAndFraming.lean`:

* **Standardized draft parameters (`draft-vos-cfrg-pqpake`, commit `b07674277361`, locators not
  verified):** exact `MLBUASkemParams` field values (`mlBuaSkem768`, `mlBuaSkem1024`), exact
  `CPaceOquakePlusSizes` suite parameters (`nY`, `kemNSeed`, `kemNCt`, `kemNPk`, defaults
  `nR`/`nKc`/`nV`/`nKey`), total 5-message handshake byte budgets, registration-message base widths,
  and direct wire-codec output-length agreement with `msg2Size`, `msg3Size`, and `msg4Size`.
* **Spec-derived multi-byte wire codecs & malformed-input boundaries:** 2-byte big-endian `lv`
  carry across `255` / `256` / `300` bytes (`0x00ff` → `0x0100` → `0x012c`), empty/1-byte/255-of-256
  truncated and 257-of-256 trailing `lvDecodeExact` rejections; fully populated and 260-byte
  `PublicContext` round-trips plus truncated-field/empty rejections; and realistic-width round-trips
  plus exhaustive encoder/decoder length-mismatch, truncation, and trailing-byte rejections for
  `OquakeInitMsg`, `OquakeRespMsg`, `PCChallengeMsg`, `OquakePlusRespMsg`, `CPaceOquakeRespMsg`,
  and `RegistrationMsg`.
* **Real HKDF-SHA-256 helper vectors & synthetic-stub protocol transcripts (not interoperable
  `draft-vos-cfrg-pqpake` wire vectors):**
  canonical `KDFSpec` wired to `HKDF.hkdfExtractSHA256` / `HKDF.hkdfExpandSHA256` (for
  `transcriptHash`, `oquakeEffectivePRS`, `oquakeTPad`, and 64-byte 2-block `oquakeSPad`), plus
  protocol state-machine transcripts instantiated with **non-standard, non-cryptographic synthetic
  test stubs** (`sha256KDF`, `sha256KSF`, `sha256Stage1`, `detKEM`, and `detBUA`, disjoint from
  `toyKEM`/`toyBUA` in `PQPAKE/Spec.lean`), pinning intermediate messages and final `(key, th)`
  outputs and verifying framing separation, wrong-password, corrupted-tag, corrupted-ciphertext
  (`decaps = none`), mismatched-`PublicContext`, and randomness/blinding/XOR-field length-mismatch
  rejections across all four protocols.
-/

-- This test module verifies the exported PQ-PAKE API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.PQPAKEVectors

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire
open Cslib.Crypto.Protocols.PAKE
open Cslib.Crypto.Protocols.PAKE.PQPAKE

/-! ### 1. Multi-byte `lv` framing and `PublicContext` boundaries -/

private def pubCtxFields (c : PublicContext) : List (List Byte) :=
  [c.sid, c.clientID, c.serverID, c.extra]

private def wirePubCtxRecord : PublicContext :=
  { sid := asciiBytes "sess-01", clientID := asciiBytes "alice@example",
    serverID := asciiBytes "auth.example", extra := asciiBytes "tls-exporter" }

private def wirePubCtxExpected : List Byte :=
  [0x00, 0x07, 0x73, 0x65, 0x73, 0x73, 0x2d, 0x30, 0x31, 0x00, 0x0d, 0x61, 0x6c, 0x69, 0x63,
   0x65, 0x40, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x00, 0x0c, 0x61, 0x75, 0x74, 0x68,
   0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x00, 0x0c, 0x74, 0x6c, 0x73, 0x2d, 0x65,
   0x78, 0x70, 0x6f, 0x72, 0x74, 0x65, 0x72]

/-- Spec-derived `lvEncodeOpt` / `lvDecodeExact` 2-byte big-endian length rollover across `0`,
`255` (`0x00ff`), `256` (`0x0100`), and `300` (`0x012c`) bytes, plus empty, 1-byte-header,
255-of-256 truncated, and 257-of-256 trailing rejections. -/
theorem pqpake_lv_multibyte_boundaries_and_rejections :
    let b255 := List.replicate 255 (0x5a : Byte)
    let b256 := List.replicate 256 (0xa5 : Byte)
    let b300 := List.replicate 300 (0x3c : Byte)
    lvEncodeOpt (some []) = some [0x00, 0x00] ∧
    lvDecodeExact [0x00, 0x00] = some [] ∧
    lvEncodeOpt (some b255) = some ([0x00, 0xff] ++ b255) ∧
    lvDecodeExact ([0x00, 0xff] ++ b255) = some b255 ∧
    lvEncodeOpt (some b256) = some ([0x01, 0x00] ++ b256) ∧
    lvDecodeExact ([0x01, 0x00] ++ b256) = some b256 ∧
    lvEncodeOpt (some b300) = some ([0x01, 0x2c] ++ b300) ∧
    lvDecodeExact ([0x01, 0x2c] ++ b300) = some b300 ∧
    lvDecodeExact [] = none ∧
    lvDecodeExact [0x00] = none ∧
    lvDecodeExact ([0x01, 0x00] ++ List.replicate 255 (0xa5 : Byte)) = none ∧
    lvDecodeExact ([0x01, 0x00] ++ List.replicate 257 (0xa5 : Byte)) = none := by
  decide +kernel

/-- Spec-derived `encodePublicContext` / `decodePublicContext` vectors: exact 52-byte wire encoding
with all four ASCII fields populated, 260-byte multi-byte-length `extra` field round-trip, and
empty, 7-byte-header, truncated-field, and trailing-byte rejections. -/
theorem pqpake_publicContext_multibyte_and_rejections :
    let bigCtx : PublicContext :=
      { sid := [0x01, 0x02], clientID := [0x03], serverID := [],
        extra := List.replicate 260 (0x7e : Byte) }
    encodePublicContext wirePubCtxRecord = some wirePubCtxExpected ∧
    (decodePublicContext wirePubCtxExpected).map pubCtxFields =
      some (pubCtxFields wirePubCtxRecord) ∧
    (do
      let bs ← encodePublicContext bigCtx
      let dec ← decodePublicContext bs
      some (bs.length == 271 &&
        bs.take 13 == [0x00, 0x02, 0x01, 0x02, 0x00, 0x01, 0x03, 0x00, 0x00,
                       0x01, 0x04, 0x7e, 0x7e] &&
        pubCtxFields dec == pubCtxFields bigCtx)) = some true ∧
    (decodePublicContext []).isNone = true ∧
    (decodePublicContext (List.replicate 7 (0x00 : Byte))).isNone = true ∧
    (decodePublicContext [0x00, 0x01, 0x41, 0x00, 0x02, 0x42]).isNone = true ∧
    (decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x41]).isNone = true ∧
    (decodePublicContext (wirePubCtxExpected ++ [0xff])).isNone = true := by
  decide +kernel

/-! ### 2. Protocol and registration wire codecs (Appendix C.2–C.6, locators not verified) -/

private def seqBytes (start step count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i * step) % 256, Nat.mod_lt _ (by decide)⟩

private def oqInitFields (m : OquakeInitMsg) : List (List Byte) := [m.s, m.t, m.rho]
private def oqRespFields (m : OquakeRespMsg) : List (List Byte) := [m.ct, m.confirm]
private def pcChalFields (m : PCChallengeMsg) : List (List Byte) := [m.encCt, m.clientConfirm]
private def oqPlusRespFields (m : OquakePlusRespMsg) : List (List Byte) :=
  oqRespFields m.oquakeResp ++ pcChalFields m.challenge
private def cpRespFields (m : CPaceOquakeRespMsg) : List (List Byte) :=
  m.yb :: oqInitFields m.oquakeInit
private def regFields (m : RegistrationMsg) : List (List Byte) :=
  [m.salt, m.v, m.pk, m.kemBlind, m.clientID, m.serverID]
private def oqStateFields (st : OquakeState) : List (List Byte) :=
  [st.effectivePRS, st.sk, st.pk, st.rho, st.s, st.t, st.publicContext]
private def sessFields (o : SessionOutput) : List (List Byte) := [o.key, o.th]
private def pcStateFields (st : PCState) : List (List Byte) :=
  [st.serverConfirm, st.serverKey, st.thOut]
private def pcRespFields (o : PCRespondOutput) : List (List Byte) :=
  [o.clientKey, o.serverConfirm, o.th]

/-- Spec-derived `OquakeInitMsg` (`nR = 64, nT = 48, nRho = 32`, 144 bytes) and `OquakeRespMsg`
(`nCt = 48, nKc = 32`, 80 bytes) wire round-trips, field-length encoder rejections, and empty /
short / trailing decoder rejections. -/
theorem pqpake_oquake_wire_codecs_and_rejections :
    let initMsg : OquakeInitMsg :=
      { s := seqBytes 0x01 3 64, t := seqBytes 0x40 5 48, rho := seqBytes 0x80 7 32 }
    let initWire := initMsg.s ++ initMsg.t ++ initMsg.rho
    let respMsg : OquakeRespMsg :=
      { ct := seqBytes 0x11 3 48, confirm := seqBytes 0x91 5 32 }
    let respWire := respMsg.ct ++ respMsg.confirm
    encodeOquakeInit 64 48 32 initMsg = some initWire ∧
    (decodeOquakeInit 64 48 32 initWire).map oqInitFields = some (oqInitFields initMsg) ∧
    encodeOquakeInit 64 48 32 { initMsg with s := initMsg.s.take 63 } = none ∧
    encodeOquakeInit 64 48 32 { initMsg with t := initMsg.t ++ [0x00] } = none ∧
    encodeOquakeInit 64 48 32 { initMsg with rho := initMsg.rho.take 31 } = none ∧
    (decodeOquakeInit 64 48 32 []).isNone = true ∧
    (decodeOquakeInit 64 48 32 (initWire.take 143)).isNone = true ∧
    (decodeOquakeInit 64 48 32 (initWire ++ [0x00])).isNone = true ∧
    encodeOquakeResp 48 32 respMsg = some respWire ∧
    (decodeOquakeResp 48 32 respWire).map oqRespFields = some (oqRespFields respMsg) ∧
    encodeOquakeResp 48 32 { respMsg with ct := respMsg.ct.take 47 } = none ∧
    encodeOquakeResp 48 32 { respMsg with confirm := respMsg.confirm ++ [0x01] } = none ∧
    (decodeOquakeResp 48 32 []).isNone = true ∧
    (decodeOquakeResp 48 32 (respWire.take 79)).isNone = true ∧
    (decodeOquakeResp 48 32 (respWire ++ [0x01])).isNone = true := by
  decide +kernel

/-- Spec-derived `PCChallengeMsg` (`nCt = 48, nKc = 32`, enforcing the `+ 32` `kem_blind` width
so `encCt` is 80 bytes and total wire length is 112 bytes) and `OquakePlusRespMsg` (`192` bytes)
round-trips plus encoder and decoder boundary rejections. -/
theorem pqpake_pc_and_oquakePlus_wire_codecs_and_rejections :
    let chal : PCChallengeMsg :=
      { encCt := seqBytes 0x20 3 80, clientConfirm := seqBytes 0xa0 7 32 }
    let chalWire := chal.encCt ++ chal.clientConfirm
    let resp : OquakeRespMsg :=
      { ct := seqBytes 0x11 3 48, confirm := seqBytes 0x91 5 32 }
    let plusMsg : OquakePlusRespMsg := { oquakeResp := resp, challenge := chal }
    let plusWire := resp.ct ++ resp.confirm ++ chalWire
    encodePCChallenge 48 32 chal = some chalWire ∧
    (decodePCChallenge 48 32 chalWire).map pcChalFields = some (pcChalFields chal) ∧
    encodePCChallenge 48 32 { chal with encCt := chal.encCt.take 48 } = none ∧
    encodePCChallenge 48 32 { chal with encCt := chal.encCt.take 79 } = none ∧
    encodePCChallenge 48 32 { chal with clientConfirm := chal.clientConfirm.take 31 } = none ∧
    (decodePCChallenge 48 32 (chalWire.take 111)).isNone = true ∧
    (decodePCChallenge 48 32 (chalWire ++ [0x00])).isNone = true ∧
    encodeOquakePlusResp 48 48 32 plusMsg = some plusWire ∧
    (decodeOquakePlusResp 48 48 32 plusWire).map oqPlusRespFields =
      some (oqPlusRespFields plusMsg) ∧
    encodeOquakePlusResp 48 48 32
      { plusMsg with oquakeResp := { resp with ct := resp.ct.take 47 } } = none ∧
    encodeOquakePlusResp 48 48 32
      { plusMsg with challenge := { chal with encCt := chal.encCt.take 79 } } = none ∧
    (decodeOquakePlusResp 48 48 32 (plusWire.take 191)).isNone = true ∧
    (decodeOquakePlusResp 48 48 32 (plusWire ++ [0x00])).isNone = true := by
  decide +kernel

/-- Spec-derived `CPaceOquakeRespMsg` (`nY = 32, nR = 64, nT = 48, nRho = 32`, 176 bytes) and
`RegistrationMsg` (`nV = 32, kemNPk = 32` with both non-empty and absent `serverID`) round-trips
plus encoder length-mismatch and decoder truncation/trailing rejections. -/
theorem pqpake_cpaceResp_and_registration_wire_codecs_and_rejections :
    let initMsg : OquakeInitMsg :=
      { s := seqBytes 0x01 3 64, t := seqBytes 0x40 5 48, rho := seqBytes 0x80 7 32 }
    let cpResp : CPaceOquakeRespMsg := { yb := seqBytes 0x30 1 32, oquakeInit := initMsg }
    let cpWire := cpResp.yb ++ initMsg.s ++ initMsg.t ++ initMsg.rho
    let regFull : RegistrationMsg :=
      { salt := seqBytes 0x10 1 32, v := seqBytes 0x30 3 32, pk := seqBytes 0x50 5 32,
        kemBlind := seqBytes 0x70 7 32,
        clientID := asciiBytes "alice@example", serverID := asciiBytes "auth.example" }
    let regNoSrv : RegistrationMsg := { regFull with serverID := [] }
    encodeCPaceOquakeResp 32 64 48 32 cpResp = some cpWire ∧
    (decodeCPaceOquakeResp 32 64 48 32 cpWire).map cpRespFields = some (cpRespFields cpResp) ∧
    encodeCPaceOquakeResp 32 64 48 32 { cpResp with yb := cpResp.yb.take 31 } = none ∧
    encodeCPaceOquakeResp 32 64 48 32
      { cpResp with oquakeInit := { initMsg with rho := initMsg.rho.take 31 } } = none ∧
    (decodeCPaceOquakeResp 32 64 48 32 (cpWire.take 175)).isNone = true ∧
    (decodeCPaceOquakeResp 32 64 48 32 (cpWire ++ [0xaa])).isNone = true ∧
    (do
      let bs ← encodeRegistration 32 32 regFull
      let dec ← decodeRegistration 32 32 bs
      let bsNo ← encodeRegistration 32 32 regNoSrv
      let decNo ← decodeRegistration 32 32 bsNo
      some (bs.length == 157 && regFields dec == regFields regFull &&
        (decodeRegistration 32 32 (bs.take 127)).isNone &&
        (decodeRegistration 32 32 (bs ++ [0x00])).isNone &&
        bsNo.length == 145 && regFields decNo == regFields regNoSrv)) = some true ∧
    encodeRegistration 32 32 { regFull with salt := regFull.salt.take 31 } = none ∧
    encodeRegistration 32 32 { regFull with v := regFull.v.take 31 } = none ∧
    encodeRegistration 32 32 { regFull with pk := regFull.pk.take 31 } = none ∧
    encodeRegistration 32 32 { regFull with kemBlind := regFull.kemBlind.take 31 } = none ∧
    (decodeRegistration 32 32 []).isNone = true := by
  decide +kernel

/-! ### 3. Standardized `ML-BUA-sKEM` and `CPaceOQUAKE+` parameter tables -/

/-- Standardized `draft-vos-cfrg-pqpake` (commit `b07674277361`, §4.2.1, §9.1, §9.5, Appendix D.1,
locators not verified): exact `mlBuaSkem768` / `mlBuaSkem1024` parameter fields, exact suite
component sizes and recommended defaults (`nR = 64, nKc = nV = nKey = 32`), total 5-message
handshake byte totals (`4540`, `5215`, `3669`), and registration base overhead (`68 + nV + kemNPk`).
(Complements the 15 per-message `msg1Size..msg5Size` inline checks in `PQPAKE/Encoding.lean`.) -/
theorem pqpake_standardized_parameter_tables_and_totals :
    let s1 := cpaceOquakePlusX25519MLKEM1024XWing
    let s2 := cpaceOquakePlusP384MLKEM1024MLKEM1024P384
    let s3 := cpaceOquakePlusX25519MLKEM768XWing
    mlBuaSkem768.kemeleonT = 132 ∧ mlBuaSkem768.nPk = 1205 ∧ mlBuaSkem768.nT = 1173 ∧
    mlBuaSkem768.nRho = 32 ∧ mlBuaSkem768.nCt = 1088 ∧
    mlBuaSkem1024.kemeleonT = 132 ∧ mlBuaSkem1024.nPk = 1596 ∧ mlBuaSkem1024.nT = 1564 ∧
    mlBuaSkem1024.nRho = 32 ∧ mlBuaSkem1024.nCt = 1568 ∧
    s1.nY = 32 ∧ s1.kemNSeed = 32 ∧ s1.kemNCt = 1120 ∧ s1.kemNPk = 1216 ∧
    s1.nR = 64 ∧ s1.nKc = 32 ∧ s1.nV = 32 ∧ s1.nKey = 32 ∧
    s2.nY = 97 ∧ s2.kemNSeed = 32 ∧ s2.kemNCt = 1665 ∧ s2.kemNPk = 1665 ∧
    s3.nY = 32 ∧ s3.kemNSeed = 32 ∧ s3.kemNCt = 1120 ∧ s3.kemNPk = 1216 ∧
    s1.msg1Size + s1.msg2Size + s1.msg3Size + s1.msg4Size + s1.msg5Size = 4540 ∧
    s2.msg1Size + s2.msg2Size + s2.msg3Size + s2.msg4Size + s2.msg5Size = 5215 ∧
    s3.msg1Size + s3.msg2Size + s3.msg3Size + s3.msg4Size + s3.msg5Size = 3669 ∧
    68 + s1.nV + s1.kemNPk = 1316 ∧
    68 + s2.nV + s2.kemNPk = 1765 ∧
    68 + s3.nV + s3.kemNPk = 1316 := by
  decide

/-- Cross-check connecting `cpaceOquakePlusX25519MLKEM768XWing` Appendix D.1 (locator not verified)
sizes directly to full-width `encodeCPaceOquakeResp`, `encodeOquakeResp`, and `encodePCChallenge`
wire outputs. -/
theorem pqpake_suite_wire_codec_size_consistency :
    let p := cpaceOquakePlusX25519MLKEM768XWing
    let m2 : CPaceOquakeRespMsg :=
      { yb := List.replicate p.nY 0x11
        oquakeInit :=
          { s := List.replicate p.nR 0x22
            t := List.replicate p.bua.nT 0x33
            rho := List.replicate p.bua.nRho 0x44 } }
    let m3 : OquakeRespMsg :=
      { ct := List.replicate p.bua.nCt 0x55, confirm := List.replicate p.nKc 0x66 }
    let m4 : PCChallengeMsg :=
      { encCt := List.replicate (p.kemNCt + 32) 0x77, clientConfirm := List.replicate p.nKc 0x88 }
    ((encodeCPaceOquakeResp p.nY p.nR p.bua.nT p.bua.nRho m2).map List.length) = some p.msg2Size ∧
    ((encodeOquakeResp p.bua.nCt p.nKc m3).map List.length) = some p.msg3Size ∧
    ((encodePCChallenge p.kemNCt p.nKc m4).map List.length) = some p.msg4Size := by
  decide +kernel

/-! ### 4. Real HKDF-SHA-256 helper vectors and synthetic-stub protocol transcripts -/

/-- Canonical RFC 5869 HKDF-SHA-256 [RFC5869] wired into `PQPAKE.KDFSpec` (`Nx = 32`).
All PQ-PAKE calls in this test module request `L ≤ 64 ≤ 255 * 32`. -/
private def hkdfSha256KDF : KDFSpec where
  nx := 32
  extract := HKDF.hkdfExtractSHA256
  expand prk info L := (HKDF.hkdfExpandSHA256 prk info L).getD (List.replicate L 0)
  extract_length := HKDF.length_hkdfExtractSHA256
  expand_length prk info L := by
    cases h : HKDF.hkdfExpandSHA256 prk info L with
    | none => simp
    | some out => exact HKDF.length_of_hkdfExpandSHA256_eq_some h

private def frameOptField : Option (List Byte) → List Byte
  | none => [0x00]
  | some bs => 0x01 :: CPace.prependLen bs

private def sha256ExpandBlock (prk info : List Byte) (counter : ℕ) : List Byte :=
  SHA2.sha256Bytes ([0x45] ++ CPace.prependLen prk ++ CPace.prependLen info ++
    CPace.leb128Encode counter)

private def sha256ExpandBlocks (prk info : List Byte) : ℕ → List Byte
  | 0 => []
  | n + 1 => sha256ExpandBlocks prk info n ++ sha256ExpandBlock prk info (n + 1)

private theorem length_sha256ExpandBlocks (prk info : List Byte) :
    ∀ n, (sha256ExpandBlocks prk info n).length = n * 32
  | 0 => rfl
  | n + 1 => by
    simp only [sha256ExpandBlocks, sha256ExpandBlock, List.length_append,
      length_sha256ExpandBlocks prk info n, SHA2.length_sha256Bytes, Nat.add_mul, Nat.one_mul]

/-- Non-standard synthetic SHA-256 `KDFSpec` test stub (`Nx = 32`; FIPS 180-4 defines SHA-256 only,
not a KDF) with `CPace.prependLen`-framed inputs and an unbounded `CPace.leb128Encode` block counter
for fast kernel evaluation of multi-round `OQUAKE+`, `CPaceOQUAKE`, and `CPaceOQUAKE+` state-machine
transcripts. -/
private def sha256KDF : KDFSpec where
  nx := 32
  extract salt ikm := SHA2.sha256Bytes ([0x58] ++ CPace.prependLen salt ++ CPace.prependLen ikm)
  expand prk info L := (sha256ExpandBlocks prk info ((L + 31) / 32)).take L
  extract_length _ _ := SHA2.length_sha256Bytes _
  expand_length prk info L := by
    rw [List.length_take, length_sha256ExpandBlocks]
    exact Nat.min_eq_left (by omega)

/-- Non-standard synthetic SHA-256 `KSFSpec` test stub delegating to `sha256KDF.expand` with
`CPace.prependLen`-framed `salt`. -/
private def sha256KSF : KSFSpec where
  stretch msg salt L := sha256KDF.expand msg (asciiBytes "KSF" ++ CPace.prependLen salt) L
  stretch_length _ _ _ := sha256KDF.expand_length _ _ _

private def mixAcc (inp : List Byte) (idx acc : ℕ) : ℕ :=
  match inp with
  | [] => acc
  | b :: rest => mixAcc rest (idx + 1) ((acc * 29 + b.val + idx * 7 + 13) % 256)

private def mixGen (tag : ℕ) (inp : List Byte) (i cur : ℕ) : ℕ → List Byte
  | 0 => []
  | k + 1 =>
    let bIn := if inp.isEmpty then 0 else (inp.getD (i % inp.length) 0).val
    let nxt := (cur * 41 + bIn * 3 + i * 17 + tag) % 256
    ⟨nxt, Nat.mod_lt _ (by decide)⟩ :: mixGen tag inp (i + 1) nxt k

private theorem length_mixGen (tag : ℕ) (inp : List Byte) (i cur : ℕ) :
    ∀ k, (mixGen tag inp i cur k).length = k
  | 0 => rfl
  | k + 1 => by simp only [mixGen, List.length_cons, length_mixGen tag inp (i + 1) _ k]

/-- Non-cryptographic deterministic 8-bit-state mod-256 byte mixer stub (disjoint from
`toySum`/`toyFill` in `PQPAKE/Spec.lean`). -/
private def mixBytes (tag : ℕ) (inp : List Byte) (outLen : ℕ) : List Byte :=
  mixGen tag inp 0 (mixAcc inp 0 ((tag * 37 + 19) % 256)) outLen

private theorem length_mixBytes (tag : ℕ) (inp : List Byte) (outLen : ℕ) :
    (mixBytes tag inp outLen).length = outLen :=
  length_mixGen tag inp 0 _ outLen

/-- Insecure, non-cryptographic synthetic `KEMSpec` test stub (`Nseed = 8, Npk = 8, Nct = 8`):
8-bit-state mod-256 mixer + XOR with a 4-byte public-key-derived check tag solely to exercise
`decaps = none` error branches (provides no confidentiality or authenticity). -/
private def detKEM : KEMSpec where
  EncRand := List Byte
  nSeed := 8
  nCt := 8
  nPk := 8
  deriveKeyPair seed := (seed, mixBytes 0x31 seed 8)
  encaps pk r :=
    if pk.length = 8 ∧ r.length = 4 then
      let body := xorBytes r (mixBytes 0x41 pk 4)
      some (mixBytes 0x61 (pk ++ r) 8, body ++ mixBytes 0x51 (pk ++ body) 4)
    else none
  decaps ct sk :=
    if ct.length = 8 ∧ sk.length = 8 then
      let pk := mixBytes 0x31 sk 8
      let body := ct.take 4
      if ct.drop 4 == mixBytes 0x51 (pk ++ body) 4 then
        some (mixBytes 0x61 (pk ++ xorBytes body (mixBytes 0x41 pk 4)) 8)
      else none
    else none
  deriveKeyPair_pk_length _ _ := length_mixBytes _ _ _
  encaps_ct_length pk r k ct h := by
    split at h
    · next hlen =>
      cases h
      simp only [List.length_append, xorBytes_length, hlen.2, length_mixBytes, Nat.min_self]
    · cases h

/-- Insecure, non-cryptographic synthetic `BUASkemSpec` test stub (`Npk = 8, Nt = 4, Nrho = 4,
Nct = 8`): 8-bit-state mod-256 mixer + XOR with a 4-byte public-key-derived check tag solely to
exercise `decaps = none` error branches (provides no confidentiality or authenticity). -/
private def detBUA : BUASkemSpec where
  KeyGenRand := List Byte
  EncRand := List Byte
  nPk := 8
  nUt := 4
  nRho := 4
  nCt := 8
  nUt_add_nRho := rfl
  keyGen kgRand :=
    let sk := mixBytes 0x71 kgRand 8
    (sk, mixBytes 0x72 sk 4 ++ mixBytes 0x73 sk 4)
  split pk := (pk.take 4, pk.drop 4)
  combine ut rho := ut ++ rho
  encaps pk r :=
    let nonce := mixBytes 0x74 r 4
    let body := xorBytes nonce (mixBytes 0x75 pk 4)
    (mixBytes 0x77 (pk ++ nonce) 6, body ++ mixBytes 0x76 (pk ++ body) 4)
  decaps ct sk :=
    if ct.length = 8 ∧ sk.length = 8 then
      let pk := mixBytes 0x72 sk 4 ++ mixBytes 0x73 sk 4
      let body := ct.take 4
      if ct.drop 4 == mixBytes 0x76 (pk ++ body) 4 then
        some (mixBytes 0x77 (pk ++ xorBytes body (mixBytes 0x75 pk 4)) 6)
      else none
    else none
  keyGen_pk_length _ := by simp only [List.length_append, length_mixBytes]
  split_ut_length pk hpk := (List.length_take (i := 4)).trans (hpk ▸ rfl)
  split_rho_length pk hpk := (List.length_drop (i := 4)).trans (hpk ▸ rfl)
  combine_length ut rho hut hrho := by rw [List.length_append, hut, hrho]
  combine_split pk _ := List.take_append_drop 4 pk
  split_combine ut rho hut _ :=
    Prod.ext (by rw [← hut, List.take_left]) (by rw [← hut, List.drop_left])
  encaps_ct_length pk r _ := by
    simp only [List.length_append, xorBytes_length, length_mixBytes, Nat.min_self]

private structure DetStage1State where
  prs : List Byte
  secCtx : Option (List Byte)
  ya : List Byte

/-- Non-cryptographic synthetic Stage-1 `SymmetricPAKEInterface` test stub (`nKey = 8, nTh = 8`,
no CPace/DH group operations): derives 4-byte synthetic shares via `mixBytes` and length-prefixes
`(prs, publicContext, secretContext, Ya, Yb)` (with explicit `none` vs `some` tagging) in
`respond` and `finish`. -/
private def sha256Stage1 : SymmetricPAKEInterface where
  InitState := DetStage1State
  InitRand := List Byte
  RespRand := List Byte
  nTh := 8
  nKey := 8
  init prs _ secCtx rInit :=
    let ya := mixBytes 0x81 rInit 4
    ({ prs, secCtx, ya }, ya)
  respond prs pubCtx secCtx ya rResp :=
    if ya.length = 4 then
      let yb := mixBytes 0x82 rResp 4
      let key := (sha256KDF.extract (asciiBytes "S1k" ++ CPace.prependLen prs ++
        frameOptField secCtx)
        (CPace.prependLen pubCtx ++ CPace.prependLen ya ++ CPace.prependLen yb)).take 8
      let th := (sha256KDF.extract (asciiBytes "S1t" ++ CPace.prependLen pubCtx)
        (CPace.prependLen ya ++ CPace.prependLen yb)).take 8
      some { key, msg := yb, th }
    else none
  finish st pubCtx yb :=
    if yb.length = 4 then
      let key := (sha256KDF.extract
        (asciiBytes "S1k" ++ CPace.prependLen st.prs ++ frameOptField st.secCtx)
        (CPace.prependLen pubCtx ++ CPace.prependLen st.ya ++ CPace.prependLen yb)).take 8
      let th := (sha256KDF.extract (asciiBytes "S1t" ++ CPace.prependLen pubCtx)
        (CPace.prependLen st.ya ++ CPace.prependLen yb)).take 8
      some { key, th }
    else none
  respond_lengths _ _ _ _ _ _ h := by
    split at h
    · cases h
      exact ⟨by rw [List.length_take, sha256KDF.extract_length]; decide,
             by rw [List.length_take, sha256KDF.extract_length]; decide⟩
    · cases h
  honestCorrectness _ _ _ _ _ _ h := by
    split at h
    · cases h; simp only [length_mixBytes, ↓reduceIte]
    · cases h

private def testDst : List Byte := asciiBytes "PQ"

private def hkdfOquakeCfg : OquakeConfig :=
  { bua := detBUA, kdf := hkdfSha256KDF, dst := testDst, nR := 8, nKc := 8, nKey := 8 }
private def hkdfOquakeCfg64 : OquakeConfig :=
  { bua := detBUA, kdf := hkdfSha256KDF, dst := testDst, nR := 64, nKc := 32, nKey := 32 }
private def shaOquakeCfg : OquakeConfig :=
  { bua := detBUA, kdf := sha256KDF, dst := testDst, nR := 8, nKc := 8, nKey := 8 }
private def shaPCCfg : PCConfig :=
  { kem := detKEM, kdf := sha256KDF, ksf := sha256KSF, dst := testDst,
    nV := 8, nKc := 8, nKey := 8 }
private def shaOquakePlusCfg : OquakePlusConfig :=
  { oquake := shaOquakeCfg, pc := shaPCCfg, dst_eq := rfl, nKc_eq := rfl, nKey_eq := rfl }
private def shaCPaceOquakeCfg : CPaceOquakeConfig :=
  { stage1 := sha256Stage1, oquake := shaOquakeCfg }
private def shaCPaceOquakePlusCfg : CPaceOquakePlusConfig :=
  { cpaceOquake := shaCPaceOquakeCfg, pc := shaPCCfg, dst_eq := rfl, nKc_eq := rfl, nKey_eq := rfl }

private def testPrs : List Byte := asciiBytes "pw01"
private def wrongPrs : List Byte := asciiBytes "pw0X"
private def testSalt : List Byte := seqBytes 0x10 1 8
private def testClientID : List Byte := asciiBytes "al"
private def testServerID : List Byte := asciiBytes "sv"
private def testPubCtx : List Byte :=
  (encodePublicContext
    { sid := asciiBytes "s1", clientID := testClientID,
      serverID := testServerID, extra := asciiBytes "x" }).getD []
private def altPubCtx : List Byte :=
  (encodePublicContext
    { sid := asciiBytes "s2", clientID := testClientID,
      serverID := testServerID, extra := asciiBytes "x" }).getD []
private def testSecCtx : List Byte := asciiBytes "cb"
private def testKgRand : List Byte := asciiBytes "kg1"
private def testFeistelR : List Byte := seqBytes 3 7 8
private def testBuaEncRand : List Byte := asciiBytes "be1"
private def testKemEncRand : List Byte := seqBytes 5 11 4
private def testKemBlind : List Byte := seqBytes 9 13 32
private def testFallback : List Byte := [0xde, 0xad, 0xbe, 0xef, 0xde, 0xad, 0xbe, 0xef]
private def testS1InitRand : List Byte := asciiBytes "i1"
private def testS1RespRand : List Byte := asciiBytes "r1"

private def flipFirst (bs : List Byte) : List Byte :=
  match bs with
  | [] => []
  | b :: rest => ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩ :: rest

private def thExpected : List Byte :=
  [0x2f, 0x4c, 0x5f, 0xbb, 0x96, 0x73, 0x31, 0xe6, 0x54, 0x9d, 0x6d, 0x5e, 0xb6, 0x12, 0x02, 0x82,
   0xcf, 0x59, 0x49, 0x93, 0x25, 0xc1, 0xce, 0xae, 0xf1, 0xf2, 0x50, 0xd3, 0x46, 0xcb, 0xe3, 0xdc]
private def eprsNoneExpected : List Byte := [0x1a, 0x1e, 0xa0, 0x80, 0xf7, 0x38, 0x01, 0x5e]
private def eprsSecExpected : List Byte := [0x81, 0xfc, 0xc4, 0xfe, 0x72, 0x48, 0x79, 0xaa]
private def tPadExpected : List Byte := [0xfb, 0x14, 0x42, 0xe5]
private def sPad64Expected : List Byte :=
  [0xdc, 0x85, 0xed, 0x19, 0x73, 0xf6, 0x62, 0x09, 0x54, 0xee, 0xa6, 0x7f, 0x0d, 0x37, 0x31, 0xf0,
   0x09, 0xd6, 0x7c, 0x67, 0x06, 0xe3, 0xe8, 0x64, 0x0b, 0x86, 0x7a, 0x06, 0x4a, 0x8e, 0xed, 0x19,
   0xbc, 0xb4, 0xbf, 0x86, 0x2c, 0x06, 0x6b, 0x98, 0x7e, 0xa4, 0x16, 0xf9, 0xb4, 0x31, 0xc0, 0x61,
   0xab, 0x27, 0x19, 0x61, 0x72, 0xb9, 0x62, 0x0f, 0x21, 0x91, 0x2c, 0x4d, 0x4d, 0xca, 0xde, 0x1c]

/-- Spec-derived real HKDF-SHA-256 vectors for `transcriptHash` (exact 32-byte digest and label
domain separation), `oquakeEffectivePRS` (`none` vs. `some []` equivalence per draft §3.1, locator
not verified, `secretContext` separation, and `PublicContext` binding), `oquakeTPad`, and 64-byte
`oquakeSPad`. -/
theorem pqpake_hkdfSha256_transcriptHash_effectivePRS_and_feistelPads :
    let rho0 := seqBytes 0 1 4
    transcriptHash hkdfSha256KDF testDst "OQUAKE"
        [testPubCtx, asciiBytes "m1", asciiBytes "m2"] = some thExpected ∧
    transcriptHash hkdfSha256KDF testDst "PC"
        [testPubCtx, asciiBytes "m1", asciiBytes "m2"] ≠ some thExpected ∧
    oquakeEffectivePRS hkdfOquakeCfg testPrs testPubCtx none = some eprsNoneExpected ∧
    oquakeEffectivePRS hkdfOquakeCfg testPrs testPubCtx (some []) = some eprsNoneExpected ∧
    oquakeEffectivePRS hkdfOquakeCfg testPrs testPubCtx (some testSecCtx) = some eprsSecExpected ∧
    oquakeEffectivePRS hkdfOquakeCfg testPrs altPubCtx none ≠ some eprsNoneExpected ∧
    oquakeTPad hkdfOquakeCfg eprsNoneExpected rho0 testFeistelR = tPadExpected ∧
    oquakeSPad hkdfOquakeCfg64 eprsNoneExpected rho0 tPadExpected = sPad64Expected ∧
    (sPad64Expected.take 4 ≠ tPadExpected) := by
  decide +kernel

-- Shared deterministic BUA-sKEM bytes pinned once to prevent kernel thunk duplication.
private def buaSkPinned : List Byte := [0x65, 0xe4, 0xaa, 0x1f, 0xe1, 0x62, 0xca, 0x77]
private def buaPkPinned : List Byte := [0x50, 0xff, 0x69, 0xd3, 0x5e, 0x3e, 0x81, 0xac]
private def buaRhoPinned : List Byte := [0x5e, 0x3e, 0x81, 0xac]
private def buaCtPinned : List Byte := [0x94, 0x4d, 0x6c, 0xf0, 0x9a, 0x2e, 0x31, 0xfb]

private def oqMsg1Pinned : OquakeInitMsg :=
  { s := [0x13, 0x34, 0x9c, 0xfc, 0x3d, 0xc7, 0xcb, 0xc0],
    t := [0xbf, 0x6f, 0x23, 0xe0], rho := buaRhoPinned }
private def oqStPinned : OquakeState :=
  { effectivePRS := eprsNoneExpected, sk := buaSkPinned, pk := buaPkPinned, rho := buaRhoPinned,
    s := oqMsg1Pinned.s, t := oqMsg1Pinned.t, publicContext := testPubCtx }
private def oqRespMsgPinned : OquakeRespMsg :=
  { ct := buaCtPinned, confirm := [0x5a, 0xab, 0x13, 0x89, 0x06, 0x8c, 0x25, 0x9f] }
private def oqKeyExpected : List Byte := [0xe5, 0xa0, 0x1e, 0xcf, 0x63, 0xb0, 0x10, 0xe9]
private def oqThExpected : List Byte :=
  [0x4f, 0x17, 0xd2, 0x8d, 0xa5, 0xe4, 0x2a, 0xbe, 0x91, 0x50, 0x9b, 0x10, 0x36, 0xad, 0xc7, 0x46,
   0x46, 0xea, 0xce, 0xc6, 0x83, 0x28, 0x4a, 0xce, 0xc9, 0xe1, 0x73, 0xa0, 0x2b, 0x7f, 0xa8, 0x6e]
private def oqWRespMsg : OquakeRespMsg :=
  { ct := [0x46, 0x14, 0xf5, 0xf0, 0x5a, 0xc5, 0x18, 0x99],
    confirm := [0xf9, 0x1f, 0x7f, 0x92, 0x83, 0x0b, 0x06, 0x76] }

/-- Synthetic-stub end-to-end `OQUAKE` transcript (real RFC 5869 HKDF-SHA-256 `KDFSpec` paired
with synthetic `detBUA` test stub; not an interoperable `draft-vos-cfrg-pqpake` wire vector): pins
every message (`oquakeInit`, `oquakeRespond`, `oquakeFinish`), checks wire encode/decode
round-trips, and verifies silent `fallbackKey` divergence on tampered confirmation tag, tampered
ciphertext (`decaps = none`), and wrong responder password. -/
theorem pqpake_oquake_hkdfSha256_honest_and_rejections :
    (oquakeInit hkdfOquakeCfg testPrs testPubCtx none testKgRand testFeistelR).map
      (fun (st, m) => oqStateFields st ++ oqInitFields m) =
      some (oqStateFields oqStPinned ++ oqInitFields oqMsg1Pinned) ∧
    ((encodeOquakeInit 8 4 4 oqMsg1Pinned).bind (decodeOquakeInit 8 4 4)).map oqInitFields =
      some (oqInitFields oqMsg1Pinned) ∧
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none oqMsg1Pinned testBuaEncRand).map
      (fun r => oqRespFields r.msg ++ [r.key, r.th]) =
      some (oqRespFields oqRespMsgPinned ++ [oqKeyExpected, oqThExpected]) ∧
    ((encodeOquakeResp 8 8 oqRespMsgPinned).bind (decodeOquakeResp 8 8)).map oqRespFields =
      some (oqRespFields oqRespMsgPinned) ∧
    (oquakeFinish hkdfOquakeCfg oqStPinned oqRespMsgPinned testFallback).map sessFields =
      some [oqKeyExpected, oqThExpected] ∧
    (oquakeFinish hkdfOquakeCfg oqStPinned
      { oqRespMsgPinned with confirm := flipFirst oqRespMsgPinned.confirm }
      testFallback).map (·.key) = some testFallback ∧
    (oquakeFinish hkdfOquakeCfg oqStPinned
      { oqRespMsgPinned with ct := flipFirst oqRespMsgPinned.ct }
      testFallback).map (·.key) = some testFallback ∧
    (oquakeRespond hkdfOquakeCfg wrongPrs testPubCtx none oqMsg1Pinned testBuaEncRand).map
      (fun r => (oqRespFields r.msg, r.key != testFallback)) =
      some (oqRespFields oqWRespMsg, true) ∧
    (oquakeFinish hkdfOquakeCfg oqStPinned oqWRespMsg testFallback).map (·.key) =
      some testFallback := by
  decide +kernel

private def verVPinned : List Byte := [0x22, 0x2e, 0x62, 0xda, 0x62, 0x27, 0xd2, 0x8a]
private def verSeedPinned : List Byte := [0xae, 0x1a, 0x28, 0x17, 0xcb, 0xe4, 0x93, 0xab]
private def verPkPinned : List Byte := [0x50, 0xaa, 0xe5, 0xc0, 0x5a, 0x74, 0x28, 0x04]
private def oqpMsg1Pinned : OquakeInitMsg :=
  { s := [0x67, 0xdf, 0xee, 0x45, 0x97, 0xd3, 0xe0, 0x87],
    t := [0x97, 0x14, 0xfc, 0x7d], rho := buaRhoPinned }
private def oqpInitStPinned : OquakePlusInitState :=
  { oquakeState :=
      { effectivePRS := [0x71, 0x89, 0x8b, 0x0d, 0x8d, 0x4d, 0x13, 0x53],
        sk := buaSkPinned, pk := buaPkPinned, rho := buaRhoPinned,
        s := oqpMsg1Pinned.s, t := oqpMsg1Pinned.t, publicContext := testPubCtx },
    seed := verSeedPinned }
private def oqpMsg2Pinned : OquakePlusRespMsg :=
  { oquakeResp :=
      { ct := buaCtPinned, confirm := [0xf1, 0xbb, 0xe0, 0x1f, 0x86, 0x39, 0x2d, 0x02] },
    challenge :=
      { encCt :=
          [0x89, 0xd0, 0x5a, 0x38, 0x7f, 0x6b, 0x96, 0xec, 0xac, 0x4a, 0x16, 0x39, 0xd2, 0xf1,
           0x33, 0x1a, 0xce, 0x97, 0xe7, 0xec, 0xd2, 0xe5, 0x2b, 0x24, 0xcb, 0xa4, 0x66, 0xff,
           0xa1, 0x84, 0xf9, 0x60, 0x8c, 0x4a, 0xc9, 0xe6, 0x70, 0x3f, 0x0a, 0xba],
        clientConfirm := [0x38, 0x85, 0x55, 0x0e, 0x7b, 0x69, 0xeb, 0x7c] } }
private def oqpServerConfirmPinned : List Byte := [0xb9, 0x36, 0xd8, 0xfe, 0x83, 0x36, 0x95, 0x74]
private def oqpKeyExpected : List Byte := [0xa0, 0xd9, 0x8a, 0xf8, 0xda, 0x2d, 0xed, 0xa1]
private def oqpThExpected : List Byte :=
  [0x0c, 0x9c, 0x53, 0xa9, 0x69, 0x89, 0xc9, 0xc6, 0xb1, 0x69, 0x1e, 0x0f, 0xd6, 0xc1, 0x49, 0xf7,
   0x7d, 0x95, 0x43, 0x31, 0x7c, 0x87, 0xbc, 0x15, 0x9c, 0xb9, 0x92, 0x36, 0xba, 0x29, 0x1a, 0x85]
private def oqpRespStPinned : PCState :=
  { serverConfirm := oqpServerConfirmPinned, serverKey := oqpKeyExpected, thOut := oqpThExpected }
private def wrongSeedPinned : List Byte := [0x68, 0x48, 0x8d, 0xc2, 0x08, 0x81, 0x4c, 0x52]

/-- Synthetic-stub `genVerifierMaterial`, `genVerifier`, and 3-message `OQUAKE+` transcript under
non-standard `sha256KDF`/`sha256KSF` and synthetic `detBUA`/`detKEM` test stubs (not an
interoperable `draft-vos-cfrg-pqpake` wire vector): pins `(v, seed, pk)`, every protocol message,
and `(key, th)`, checks `OquakePlusRespMsg` wire round-trip, and verifies explicit `none` rejection
on tampered `clientConfirm`, tampered `encCt` (`decaps = none`), and tampered `serverConfirm`. -/
theorem pqpake_oquakePlus_sha256_honest_and_rejections :
    (genVerifier shaPCCfg testPrs testSalt testClientID testServerID testKemBlind).map
      (fun v => [v.v, v.pk, v.kemBlind]) = some [verVPinned, verPkPinned, testKemBlind] ∧
    (oquakePlusInit shaOquakePlusCfg testPrs testSalt testClientID testServerID testPubCtx none
      testKgRand testFeistelR).map
      (fun (st, m) => oqStateFields st.oquakeState ++ [st.seed] ++ oqInitFields m) =
      some (oqStateFields oqpInitStPinned.oquakeState ++ [verSeedPinned] ++
            oqInitFields oqpMsg1Pinned) ∧
    (oquakePlusRespond shaOquakePlusCfg verVPinned testPubCtx none oqpMsg1Pinned verPkPinned
      testKemBlind testBuaEncRand testKemEncRand).map
      (fun (st, m) => pcStateFields st ++ oqPlusRespFields m) =
      some (pcStateFields oqpRespStPinned ++ oqPlusRespFields oqpMsg2Pinned) ∧
    ((encodeOquakePlusResp 8 8 8 oqpMsg2Pinned).bind
      (decodeOquakePlusResp 8 8 8)).map oqPlusRespFields =
      some (oqPlusRespFields oqpMsg2Pinned) ∧
    (oquakePlusFinish shaOquakePlusCfg oqpInitStPinned oqpMsg2Pinned testFallback).map
      pcRespFields = some [oqpKeyExpected, oqpServerConfirmPinned, oqpThExpected] ∧
    (oquakePlusVerify oqpRespStPinned oqpServerConfirmPinned).map sessFields =
      some [oqpKeyExpected, oqpThExpected] ∧
    (oquakePlusFinish shaOquakePlusCfg oqpInitStPinned
      { oqpMsg2Pinned with
        challenge := { oqpMsg2Pinned.challenge with
          clientConfirm := flipFirst oqpMsg2Pinned.challenge.clientConfirm } }
      testFallback).isNone = true ∧
    (oquakePlusFinish shaOquakePlusCfg oqpInitStPinned
      { oqpMsg2Pinned with
        challenge := { oqpMsg2Pinned.challenge with
          encCt := flipFirst oqpMsg2Pinned.challenge.encCt } }
      testFallback).isNone = true ∧
    (oquakePlusVerify oqpRespStPinned (flipFirst oqpServerConfirmPinned)).isNone = true := by
  decide +kernel

private def s1YaPinned : List Byte := [0x0f, 0x8c, 0x4a, 0x21]
private def s1YbPinned : List Byte := [0x8d, 0xbb, 0xed, 0x3d]
private def coqPubCtx2Pinned : List Byte :=
  [0x00, 0x08, 0x1c, 0x37, 0x30, 0x27, 0xa9, 0x31, 0x42, 0xee, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
private def coqMsg2Pinned : CPaceOquakeRespMsg :=
  { yb := s1YbPinned,
    oquakeInit :=
      { s := [0xcc, 0x40, 0xb5, 0x40, 0x6e, 0x57, 0x07, 0x6b],
        t := [0x82, 0x72, 0xfc, 0xde], rho := buaRhoPinned } }
private def coqRespStPinned : CPaceOquakeResponderState :=
  { oquakeState :=
      { effectivePRS := [0x51, 0x78, 0x80, 0xf5, 0x03, 0x3b, 0x04, 0xe2],
        sk := buaSkPinned, pk := buaPkPinned, rho := buaRhoPinned,
        s := coqMsg2Pinned.oquakeInit.s, t := coqMsg2Pinned.oquakeInit.t,
        publicContext := coqPubCtx2Pinned },
    key1 := [0x70, 0x29, 0x78, 0xd1, 0x42, 0xfb, 0x27, 0xc5] }
private def coqMsg3Pinned : OquakeRespMsg :=
  { ct := buaCtPinned, confirm := [0x85, 0x81, 0xcc, 0xfa, 0x10, 0x26, 0x0f, 0x11] }
private def coqKeyExpected : List Byte := [0xcb, 0xae, 0x2f, 0x04, 0x4e, 0x91, 0x0a, 0x51]
private def coqThExpected : List Byte :=
  [0x2e, 0x44, 0xc7, 0x9f, 0x24, 0xb1, 0x4c, 0xd8, 0x47, 0x48, 0x49, 0x46, 0xd7, 0x9a, 0x9f, 0x7b,
   0x11, 0x05, 0xd3, 0xc2, 0xf5, 0xc6, 0x5f, 0xd8, 0x0e, 0xad, 0x9e, 0x18, 0x43, 0xda, 0xd0, 0x6b]
private def coqAMsg3 : OquakeRespMsg :=
  { ct := [0xf0, 0xa5, 0x86, 0x28, 0x7c, 0x44, 0xb5, 0x21],
    confirm := [0xec, 0x85, 0x98, 0x48, 0x3d, 0x3b, 0x9a, 0x49] }
private def coqAKey : List Byte := [0xf6, 0x62, 0x4b, 0x5e, 0x39, 0x9a, 0x75, 0xd6]

/-- Synthetic-stub 3-message `CPaceOQUAKE` combiner transcript under non-standard `sha256Stage1`,
`sha256KDF`, and `detBUA` test stubs (not an interoperable `draft-vos-cfrg-pqpake` wire vector):
pins every message, checks `CPaceOquakeRespMsg` wire round-trip, verifies exact agreed `(key, th)`,
and verifies key divergence on corrupted `msg3.confirm` and mismatched `PublicContext`. -/
theorem pqpake_cpaceOquake_sha256_honest_and_rejections :
    let iSt : DetStage1State := { prs := testPrs, secCtx := none, ya := s1YaPinned }
    (cpaceOquakeInit shaCPaceOquakeCfg testPrs testPubCtx none testS1InitRand).2 = s1YaPinned ∧
    (cpaceOquakeRespond shaCPaceOquakeCfg testPrs testPubCtx none s1YaPinned testS1RespRand
      testKgRand testFeistelR).map
      (fun (st, m) => oqStateFields st.oquakeState ++ [st.key1] ++ cpRespFields m) =
      some (oqStateFields coqRespStPinned.oquakeState ++ [coqRespStPinned.key1] ++
            cpRespFields coqMsg2Pinned) ∧
    ((encodeCPaceOquakeResp 4 8 4 4 coqMsg2Pinned).bind
      (decodeCPaceOquakeResp 4 8 4 4)).map cpRespFields = some (cpRespFields coqMsg2Pinned) ∧
    (cpaceOquakeInitiatorFinish shaCPaceOquakeCfg testPrs testPubCtx iSt coqMsg2Pinned
      testBuaEncRand).map (fun o => [o.key, o.th] ++ oqRespFields o.msg) =
      some ([coqKeyExpected, coqThExpected] ++ oqRespFields coqMsg3Pinned) ∧
    (cpaceOquakeResponderFinish shaCPaceOquakeCfg coqRespStPinned coqMsg3Pinned testFallback).map
      sessFields = some [coqKeyExpected, coqThExpected] ∧
    (cpaceOquakeResponderFinish shaCPaceOquakeCfg coqRespStPinned
      { coqMsg3Pinned with confirm := flipFirst coqMsg3Pinned.confirm }
      testFallback).map (·.key) ≠ some coqKeyExpected ∧
    (cpaceOquakeInitiatorFinish shaCPaceOquakeCfg testPrs altPubCtx iSt coqMsg2Pinned
      testBuaEncRand).map (fun o => o.key :: oqRespFields o.msg) =
      some (coqAKey :: oqRespFields coqAMsg3) ∧
    (cpaceOquakeResponderFinish shaCPaceOquakeCfg coqRespStPinned coqAMsg3 testFallback).map
      (·.key) ≠ some coqAKey := by
  decide +kernel

private def coqpInitSt1Pinned : CPaceOquakePlusInitState shaCPaceOquakePlusCfg :=
  { stage1State := { prs := verVPinned, secCtx := none, ya := s1YaPinned },
    v := verVPinned, seed := verSeedPinned, publicContext := testPubCtx }
private def coqpMsg2Pinned : CPaceOquakeRespMsg :=
  { yb := s1YbPinned,
    oquakeInit :=
      { s := [0xfe, 0x2b, 0xcd, 0x1a, 0x4b, 0x1b, 0xd7, 0x46],
        t := [0x1c, 0xd9, 0x40, 0xdc], rho := buaRhoPinned } }
private def coqpRespSt1Pinned : CPaceOquakeResponderState :=
  { oquakeState :=
      { effectivePRS := [0x2b, 0xdc, 0x0a, 0xf2, 0x6c, 0xac, 0xca, 0x88],
        sk := buaSkPinned, pk := buaPkPinned, rho := buaRhoPinned,
        s := coqpMsg2Pinned.oquakeInit.s, t := coqpMsg2Pinned.oquakeInit.t,
        publicContext := coqPubCtx2Pinned },
    key1 := [0xde, 0x26, 0x96, 0xf3, 0x86, 0x01, 0x06, 0x84] }
private def coqpContStPinned : CPaceOquakePlusContinueState :=
  { sk := [0xd1, 0x99, 0xbd, 0xa8, 0x88, 0x08, 0x2b, 0xdd],
    th :=
      [0xe7, 0x60, 0x46, 0x23, 0xb9, 0x4a, 0x6a, 0x55, 0x11, 0xfd, 0xa9, 0xbf, 0xcf, 0x0b, 0x25,
       0x45, 0x9f, 0x02, 0xb8, 0x22, 0xaa, 0xbf, 0x0f, 0x03, 0x74, 0x7e, 0x41, 0x00, 0x0d, 0x04,
       0x5e, 0x6b],
    seed := verSeedPinned }
private def coqpMsg3Pinned : OquakeRespMsg :=
  { ct := buaCtPinned, confirm := [0xac, 0x5f, 0xe3, 0x99, 0x39, 0xa3, 0xbf, 0xf2] }
private def coqpMsg4Pinned : PCChallengeMsg :=
  { encCt :=
      [0x11, 0xec, 0x25, 0xa4, 0x71, 0x0f, 0x53, 0x56, 0xaa, 0xad, 0x33, 0xbc, 0xd6, 0x33, 0x2b,
       0xfa, 0x24, 0x87, 0x88, 0x3f, 0x4b, 0x47, 0x67, 0x97, 0xfa, 0x6d, 0xd8, 0xd8, 0x6c, 0xbf,
       0x3e, 0x12, 0xc2, 0xed, 0xb2, 0x36, 0x7e, 0x68, 0x2a, 0x4c],
    clientConfirm := [0x90, 0x22, 0x76, 0xbd, 0x4a, 0x2c, 0x47, 0x7a] }
private def coqpMsg5Pinned : List Byte := [0xcb, 0xd1, 0x61, 0x6b, 0xc2, 0x77, 0x24, 0x43]
private def coqpKeyExpected : List Byte := [0x22, 0xd9, 0xe9, 0x34, 0xe5, 0xe6, 0x03, 0x3d]
private def coqpThExpected : List Byte :=
  [0x98, 0xa7, 0xe1, 0x63, 0x7a, 0x81, 0x2a, 0x7c, 0xea, 0xfb, 0x9c, 0x10, 0x58, 0x08, 0xa3, 0xc8,
   0xaf, 0x18, 0x07, 0xf1, 0xe8, 0xe6, 0x27, 0x07, 0xbc, 0x8c, 0x0c, 0x98, 0xdf, 0x0a, 0x0a, 0xec]
private def coqpRespSt2Pinned : PCState :=
  { serverConfirm := coqpMsg5Pinned, serverKey := coqpKeyExpected, thOut := coqpThExpected }
private def wrongVPinned : List Byte := [0xb0, 0xb7, 0xe2, 0x1b, 0x39, 0xdb, 0xc9, 0xd0]

/-- Synthetic-stub 5-message `CPaceOQUAKE+` combiner transcript under non-standard `sha256Stage1`,
`sha256KDF`, `sha256KSF`, `detBUA`, and `detKEM` test stubs (not an interoperable
`draft-vos-cfrg-pqpake` wire vector): pins every state and message across `Init` → `Respond` →
`InitiatorContinue` → `ResponderContinue` → `InitiatorFinish` → `ResponderFinish`, and verifies
explicit `none` rejections on tampered `msg4.clientConfirm`, tampered `msg5`, wrong-password
verifier divergence, and wrong-seed `InitiatorFinish`. -/
theorem pqpake_cpaceOquakePlus_sha256_honest_and_rejections :
    (cpaceOquakePlusInit shaCPaceOquakePlusCfg testPrs testSalt testClientID testServerID testPubCtx
      none testS1InitRand).map (fun (st, m1) => [st.v, st.seed, st.publicContext, m1]) =
      some [verVPinned, verSeedPinned, testPubCtx, s1YaPinned] ∧
    (cpaceOquakePlusRespond shaCPaceOquakePlusCfg verVPinned testPubCtx none s1YaPinned
      testS1RespRand testKgRand testFeistelR).map
      (fun (st, m2) => oqStateFields st.oquakeState ++ [st.key1] ++ cpRespFields m2) =
      some (oqStateFields coqpRespSt1Pinned.oquakeState ++ [coqpRespSt1Pinned.key1] ++
            cpRespFields coqpMsg2Pinned) ∧
    (cpaceOquakePlusInitiatorContinue shaCPaceOquakePlusCfg coqpInitSt1Pinned coqpMsg2Pinned
      testBuaEncRand).map (fun (st, m3) => [st.sk, st.th, st.seed] ++ oqRespFields m3) =
      some ([coqpContStPinned.sk, coqpContStPinned.th, verSeedPinned] ++
            oqRespFields coqpMsg3Pinned) ∧
    (cpaceOquakePlusResponderContinue shaCPaceOquakePlusCfg coqpRespSt1Pinned coqpMsg3Pinned
      verPkPinned testKemBlind testFallback testKemEncRand).map
      (fun (st, m4) => pcStateFields st ++ pcChalFields m4) =
      some (pcStateFields coqpRespSt2Pinned ++ pcChalFields coqpMsg4Pinned) ∧
    (cpaceOquakePlusInitiatorFinish shaCPaceOquakePlusCfg coqpContStPinned coqpMsg4Pinned).map
      pcRespFields = some [coqpKeyExpected, coqpMsg5Pinned, coqpThExpected] ∧
    (cpaceOquakePlusResponderFinish coqpRespSt2Pinned coqpMsg5Pinned).map sessFields =
      some [coqpKeyExpected, coqpThExpected] ∧
    (cpaceOquakePlusInitiatorFinish shaCPaceOquakePlusCfg coqpContStPinned
      { coqpMsg4Pinned with clientConfirm := flipFirst coqpMsg4Pinned.clientConfirm }).isNone =
      true ∧
    (cpaceOquakePlusResponderFinish coqpRespSt2Pinned (flipFirst coqpMsg5Pinned)).isNone = true ∧
    (cpaceOquakePlusInit shaCPaceOquakePlusCfg wrongPrs testSalt testClientID testServerID
      testPubCtx none testS1InitRand).map
      (fun (st, m1) => [st.v, st.seed, st.publicContext, m1]) =
      some [wrongVPinned, wrongSeedPinned, testPubCtx, s1YaPinned] ∧
    wrongVPinned ≠ verVPinned ∧ wrongSeedPinned ≠ verSeedPinned ∧
    (cpaceOquakePlusInitiatorFinish shaCPaceOquakePlusCfg
      { coqpContStPinned with seed := wrongSeedPinned } coqpMsg4Pinned).isNone = true := by
  decide +kernel

/-- Framing and unbounded-counter separation checks for the synthetic `sha256KDF` and
`sha256Stage1` test stubs:
* `sha256KDF.extract` and `sha256KDF.expand` separate boundary-shifted `(salt, ikm)` and
  `(prk, info)` pairs.
* Block counter `257` (`CPace.leb128Encode 257 = [0x81, 0x02]`) does not alias block `1` (`[0x01]`).
* `sha256Stage1.respond` separates `(prs = [0x61], secCtx = some [0x62])` from
  `(prs = [0x61, 0x62], secCtx = none)` and separates `secCtx = none` from `secCtx = some []`. -/
theorem pqpake_synthetic_stub_framing_and_counter_separation :
    let respTuple (o : Option Stage1RespOutput) := o.map fun r => [r.key, r.msg, r.th]
    sha256KDF.extract [0x01] [0x02, 0x03] ≠ sha256KDF.extract [0x01, 0x02] [0x03] ∧
    sha256KDF.expand [0xaa] [0x01, 0x02] 32 ≠ sha256KDF.expand [0xaa, 0x01] [0x02] 32 ∧
    CPace.leb128Encode 257 = [0x81, 0x02] ∧
    sha256ExpandBlock [0xaa] [0xbb] 257 ≠ sha256ExpandBlock [0xaa] [0xbb] 1 ∧
    respTuple (sha256Stage1.respond [0x61] [0x63] (some [0x62]) s1YaPinned testS1RespRand) ≠
      respTuple (sha256Stage1.respond [0x61, 0x62] [0x63] none s1YaPinned testS1RespRand) ∧
    respTuple (sha256Stage1.respond [0x61, 0x62] [0x63] none s1YaPinned testS1RespRand) ≠
      respTuple (sha256Stage1.respond [0x61, 0x62] [0x63] (some []) s1YaPinned testS1RespRand) := by
  have h257 : CPace.leb128Encode 257 = [0x81, 0x02] := by
    rw [CPace.leb128Encode_of_ge (by decide), CPace.leb128Encode_of_lt (by decide)]
    decide
  refine ⟨by decide +kernel, by decide +kernel, h257, ?_, by decide +kernel, by decide +kernel⟩
  unfold sha256ExpandBlock
  rw [h257]
  decide +kernel

/-- Universal randomness, blinding, and XOR-field length-validation regression checks:
* `oquakeInit` rejects any `r.length ≠ cfg.nR` (both short and overlong) with `none`, and every
  accepted `oquakeInit` message passes `encodeOquakeInit`.
* `oquakeRespond` rejects any `initMsg` violating `(Nr, Nt, Nrho)` field lengths with `none`.
* `genVerifier` and `pcChallenge` reject any `kemBlind.length ≠ 32` (both short and overlong) with
  `none`, and every accepted `pcChallenge` message passes `encodePCChallenge`.
* `pcRespond` rejects any `challenge.encCt.length ≠ cfg.kem.nCt + 32` with `none`. -/
theorem pqpake_randomness_and_blind_length_validation :
    (∀ (cfg : OquakeConfig) prs pubCtx secCtx kgRand r,
      r.length ≠ cfg.nR → oquakeInit cfg prs pubCtx secCtx kgRand r = none) ∧
    (∀ (cfg : OquakeConfig) prs pubCtx secCtx kgRand r st msg,
      oquakeInit cfg prs pubCtx secCtx kgRand r = some (st, msg) →
      (encodeOquakeInit cfg.nR cfg.bua.nUt cfg.bua.nRho msg).isSome = true) ∧
    (∀ (cfg : OquakeConfig) prs pubCtx secCtx initMsg encRand,
      initMsg.s.length ≠ cfg.nR ∨ initMsg.t.length ≠ cfg.bua.nUt ∨
        initMsg.rho.length ≠ cfg.bua.nRho →
      oquakeRespond cfg prs pubCtx secCtx initMsg encRand = none) ∧
    (∀ (cfg : PCConfig) prs salt clientID serverID sk th pk kemBlind encRand,
      kemBlind.length ≠ 32 →
      genVerifier cfg prs salt clientID serverID kemBlind = none ∧
      pcChallenge cfg sk th pk kemBlind encRand = none) ∧
    (∀ (cfg : PCConfig) sk th pk kemBlind encRand st chal,
      pcChallenge cfg sk th pk kemBlind encRand = some (st, chal) →
      (encodePCChallenge cfg.kem.nCt cfg.nKc chal).isSome = true) ∧
    (∀ (cfg : PCConfig) sk th seed challenge,
      challenge.encCt.length ≠ cfg.kem.nCt + 32 →
      pcRespond cfg sk th seed challenge = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg prs pubCtx secCtx kgRand r hne
    simp only [oquakeInit, hne, ↓reduceIte]
  · intro cfg prs pubCtx secCtx kgRand r st msg hInit
    simp only [oquakeInit] at hInit
    split at hInit
    · next hr =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hInit
      obtain ⟨_, _, rfl, rfl⟩ := hInit
      have hpk := cfg.bua.keyGen_pk_length kgRand
      simp only [encodeOquakeInit, xorBytes_length, hr, oquakeSPad_length, oquakeTPad_length,
        cfg.bua.split_ut_length _ hpk, cfg.bua.split_rho_length _ hpk, min_self, and_self,
        ↓reduceIte, Option.isSome_some]
    · cases hInit
  · intro cfg prs pubCtx secCtx initMsg encRand hbad
    have hnot : ¬ (initMsg.s.length = cfg.nR ∧ initMsg.t.length = cfg.bua.nUt ∧
        initMsg.rho.length = cfg.bua.nRho) := by
      rcases hbad with hs | ht | hrho <;> intro ⟨hs', ht', hrho'⟩
      · exact hs hs'
      · exact ht ht'
      · exact hrho hrho'
    simp only [oquakeRespond, hnot, ↓reduceIte]
  · intro cfg prs salt clientID serverID sk th pk kemBlind encRand hne
    exact ⟨by simp only [genVerifier, hne, ↓reduceIte],
      by simp only [pcChallenge, hne, ↓reduceIte]⟩
  · intro cfg sk th pk kemBlind encRand st chal hChal
    simp only [pcChallenge] at hChal
    split at hChal
    · next hBlind =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hChal
      obtain ⟨⟨k, c⟩, henc, _, _, rfl, rfl⟩ := hChal
      simp only [encodePCChallenge, xorBytes_length, List.length_append,
        cfg.kem.encaps_ct_length _ _ _ _ henc, hBlind, KDFSpec.expand_length, min_self, and_self,
        ↓reduceIte, Option.isSome_some]
    · cases hChal
  · intro cfg sk th seed challenge hne
    simp only [pcRespond, hne, ↓reduceIte]

/-- Concrete positive and negative regression checks for short (`< cfg.nR`, `< 32`, `< nCt + 32`)
and overlong (`> cfg.nR`, `> 32`, `> nCt + 32`) randomness, blinding, and XOR-masked wire fields
across `OQUAKE`, `CPaceOQUAKE`, `GenVerifier`, `PC`, `OQUAKE+`, and `CPaceOQUAKE+`. -/
theorem pqpake_length_mismatch_regression_vectors :
    let shortR := testFeistelR.take 7
    let longR := testFeistelR ++ [0x00]
    let shortBlind := testKemBlind.take 31
    let longBlind := testKemBlind ++ [0x00]
    -- Positive: exact-length `r` and `kemBlind` succeed and produce wire-encodable messages
    -- (full message round-trips and session agreement are pinned in the protocol vector theorems
    -- above).
    ((oquakeInit hkdfOquakeCfg testPrs testPubCtx none testKgRand testFeistelR).bind
      fun (_, m) => encodeOquakeInit 8 4 4 m).isSome = true ∧
    (genVerifier shaPCCfg testPrs testSalt testClientID testServerID testKemBlind).isSome =
      true ∧
    ((pcChallenge shaPCCfg oqKeyExpected oqThExpected verPkPinned testKemBlind testKemEncRand).bind
      fun (_, c) => encodePCChallenge 8 8 c).isSome = true ∧
    -- Negative: short and overlong `r` return `none` across `OQUAKE`, `CPaceOQUAKE`, `OQUAKE+`,
    -- and `CPaceOQUAKE+`.
    (oquakeInit hkdfOquakeCfg testPrs testPubCtx none testKgRand []).isNone = true ∧
    (oquakeInit hkdfOquakeCfg testPrs testPubCtx none testKgRand shortR).isNone = true ∧
    (oquakeInit hkdfOquakeCfg testPrs testPubCtx none testKgRand longR).isNone = true ∧
    (cpaceOquakeRespond shaCPaceOquakeCfg testPrs testPubCtx none s1YaPinned testS1RespRand
      testKgRand shortR).isNone = true ∧
    (cpaceOquakeRespond shaCPaceOquakeCfg testPrs testPubCtx none s1YaPinned testS1RespRand
      testKgRand longR).isNone = true ∧
    (oquakePlusInit shaOquakePlusCfg testPrs testSalt testClientID testServerID testPubCtx none
      testKgRand shortR).isNone = true ∧
    (oquakePlusInit shaOquakePlusCfg testPrs testSalt testClientID testServerID testPubCtx none
      testKgRand longR).isNone = true ∧
    (cpaceOquakePlusRespond shaCPaceOquakePlusCfg verVPinned testPubCtx none s1YaPinned
      testS1RespRand testKgRand shortR).isNone = true ∧
    (cpaceOquakePlusRespond shaCPaceOquakePlusCfg verVPinned testPubCtx none s1YaPinned
      testS1RespRand testKgRand longR).isNone = true ∧
    -- Negative: short and overlong `s`/`t`/`rho` return `none` in `oquakeRespond`.
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none
      { oqMsg1Pinned with s := oqMsg1Pinned.s.take 7 } testBuaEncRand).isNone = true ∧
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none
      { oqMsg1Pinned with s := oqMsg1Pinned.s ++ [0x00] } testBuaEncRand).isNone = true ∧
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none
      { oqMsg1Pinned with t := oqMsg1Pinned.t.take 3 } testBuaEncRand).isNone = true ∧
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none
      { oqMsg1Pinned with t := oqMsg1Pinned.t ++ [0x00] } testBuaEncRand).isNone = true ∧
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none
      { oqMsg1Pinned with rho := oqMsg1Pinned.rho.take 3 } testBuaEncRand).isNone = true ∧
    (oquakeRespond hkdfOquakeCfg testPrs testPubCtx none
      { oqMsg1Pinned with rho := oqMsg1Pinned.rho ++ [0x00] } testBuaEncRand).isNone = true ∧
    -- Negative: short and overlong `kemBlind` return `none` in `genVerifier`, `pcChallenge`,
    -- `oquakePlusRespond`, and `cpaceOquakePlusResponderContinue`.
    (genVerifier shaPCCfg testPrs testSalt testClientID testServerID []).isNone = true ∧
    (genVerifier shaPCCfg testPrs testSalt testClientID testServerID shortBlind).isNone = true ∧
    (genVerifier shaPCCfg testPrs testSalt testClientID testServerID longBlind).isNone = true ∧
    (pcChallenge shaPCCfg oqKeyExpected oqThExpected verPkPinned [] testKemEncRand).isNone =
      true ∧
    (pcChallenge shaPCCfg oqKeyExpected oqThExpected verPkPinned shortBlind testKemEncRand).isNone =
      true ∧
    (pcChallenge shaPCCfg oqKeyExpected oqThExpected verPkPinned longBlind testKemEncRand).isNone =
      true ∧
    (oquakePlusRespond shaOquakePlusCfg verVPinned testPubCtx none oqpMsg1Pinned verPkPinned
      shortBlind testBuaEncRand testKemEncRand).isNone = true ∧
    (oquakePlusRespond shaOquakePlusCfg verVPinned testPubCtx none oqpMsg1Pinned verPkPinned
      longBlind testBuaEncRand testKemEncRand).isNone = true ∧
    (cpaceOquakePlusResponderContinue shaCPaceOquakePlusCfg coqpRespSt1Pinned coqpMsg3Pinned
      verPkPinned shortBlind testFallback testKemEncRand).isNone = true ∧
    (cpaceOquakePlusResponderContinue shaCPaceOquakePlusCfg coqpRespSt1Pinned coqpMsg3Pinned
      verPkPinned longBlind testFallback testKemEncRand).isNone = true ∧
    -- Negative: short and overlong `encCt` return `none` in `pcRespond`.
    (pcRespond shaPCCfg oqKeyExpected oqThExpected verSeedPinned
      { oqpMsg2Pinned.challenge with encCt := oqpMsg2Pinned.challenge.encCt.take 39 }).isNone =
      true ∧
    (pcRespond shaPCCfg oqKeyExpected oqThExpected verSeedPinned
      { oqpMsg2Pinned.challenge with encCt := oqpMsg2Pinned.challenge.encCt ++ [0x00] }).isNone =
      true := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.PQPAKEVectors
