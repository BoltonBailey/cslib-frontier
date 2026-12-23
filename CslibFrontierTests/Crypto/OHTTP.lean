/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Protocols.OHTTP
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Oblivious HTTP (RFC 9458) & Chunked OHTTP Test Vectors and Non-Vacuity Witnesses

Kernel-checked executable vectors (`decide` / `rfl`, zero `native_decide`) and concrete
non-vacuity witnesses for `CslibFrontier.Crypto.Protocols.OHTTP`:

1. **RFC 9458 framing & HKDF-SHA256 vectors:** 7-byte header encoding (`OHTTPHeader.toBytes`,
   `encodeHeader`) and overflow rejection, domain-separated standard vs chunked request `info`
   and response labels, and an `HKDF-SHA256` `deriveResponseKeys` exact-length witness
   (`Nk = 16`, `Nn = 12`).
2. **Chunked OHTTP streaming vectors & truncation contrast:** counter-XOR nonces
   `chunkNonceTotal 12 baseNonce i` across byte-carry boundaries (`i = 0, 1, 2, 255, 256`),
   `"final"` AAD vs empty AAD, bit-level `chunkNonceWord` agreement with `bytesToBitsBE`,
   byte-level `ZMod 7` DHKEM + authenticating-tag AEAD round-trips for both standard RFC 9458 and
   3-chunk Chunked OHTTP, and direct demonstration that truncating a 2-chunk stream fails
   `AEAD.chunkDecrypt` under `chunkedOHTTPConfig` (`"final"` AAD) but succeeds under
   `chunkedOHTTPConfigNoFinalAAD`.
3. **Concrete non-vacuity witnesses for all security reductions & counterexamples:** instantiates
   every hypothesis of `ohttpRelayIndepResp_adv_le`, `ohttpRelay_adv_le` (in the non-trivial
   guessing regime `2 * q₁ * γ = 1/2 < 1`), `ohttpTargetAnon_advantage_eq_zero`,
   `ohttpTargetAnonSwap_advantage_eq_zero`, `ohttpTargetAnon_broken_of_leaked_clientId`,
   `ohttpSelectiveSharedExpBinding_succProb_le`, `ohttpBindingNoEncInSalt_broken_of_kemCollision`,
   `succProbability_chunkCIExperiment_noFinalAAD_eq_one`,
   `ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
   `not_ohttpChunkedNoFinalAAD_truncation_negligible`, and the uniform `n`-indexed strict
   oracle-PPT certificates across `RelaySecurity`, `RelayCoupled`, `BindingCore`, `ChunkedCPA`,
   and `ChunkedSecurity` (including direct `NonceCipher.INDCPAAD` and `CiphertextIntegrity`
   discharges, wrong-length/binding-KEM/coupled-`ctReq` boundaries, `encUnit` collapse separation,
   and `ohttpChunked_singleStream_cpa_ci_of_aead` specialization plus non-final/IND$ boundaries).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE
  Cslib.Crypto.Protocols.AEAD Cslib.Crypto.Protocols.OHTTP Cslib.Probability
  Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Kernel-checked RFC 9458 header, label, and counter-XOR nonce vectors -/

/-- RFC 9458 7-byte header `(key_id = 0x01, kem_id = 0x0020, kdf_id = 0x0001, aead_id = 0x0001)`
serializes to `[0x01, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01]`. -/
private example :
    let hdr : OHTTPHeader :=
      ⟨1, by decide, 0x0020, by decide, 0x0001, by decide, 0x0001, by decide⟩
    hdr.toBytes = [0x01, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01] := by
  decide

/-- Out-of-range header identifiers are rejected with `none`. -/
private example :
    encodeHeader 256 0x0020 0x0001 0x0001 = none ∧
    encodeHeader 1 65536 0x0001 0x0001 = none ∧
    encodeHeader 1 0x0020 65536 0x0001 = none ∧
    encodeHeader 1 0x0020 0x0001 65536 = none := by
  decide

/-- RFC 9458 request `info` (`"message/bhttp request\0" || hdr`) and Chunked OHTTP request `info`
(`"message/bhttp chunked request\0" || hdr`) have exact byte lengths `29` and `37` on a 7-byte
header, match the exact Appendix A hex vector of RFC 9458, and are distinct. -/
private example :
    let hdrBytes : List Byte := [0x01, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01]
    ohttpRequestInfo hdrBytes =
      [0x6d, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65, 0x2f, 0x62, 0x68, 0x74, 0x74, 0x70, 0x20,
       0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x00, 0x01, 0x00, 0x20, 0x00, 0x01, 0x00,
       0x01] ∧
    (ohttpRequestInfo hdrBytes).length = 29 ∧
    (chunkedRequestInfo hdrBytes).length = 37 ∧
    ohttpRequestInfo hdrBytes ≠ chunkedRequestInfo hdrBytes ∧
    ohttpResponseLabel ≠ chunkedResponseLabel ∧
    responseKeyLabel ≠ responseNonceLabel := by
  decide

/-- Chunked OHTTP counter-XOR nonce schedule `aead_nonce ⊕ I2OSP(i, 12)` across single-byte and
multi-byte carry boundaries (`i = 0, 1, 2, 255, 256`) and finality AAD (`""` vs `"final"`). -/
private example :
    let base : List Byte :=
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b]
    chunkNonceTotal 12 base 0 = base ∧
    chunkNonceTotal 12 base 1 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1a] ∧
    chunkNonceTotal 12 base 2 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x19] ∧
    chunkNonceTotal 12 base 255 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0xe4] ∧
    chunkNonceTotal 12 base 256 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1b, 0x1b] ∧
    chunkAAD false = [] ∧
    chunkAAD true = [0x66, 0x69, 0x6e, 0x61, 0x6c] := by
  decide

/-- Word-level `chunkNonceWord` agrees bit-for-bit with `bytesToBitsBE (chunkNonceTotal ...)` on
a 2-byte nonce across byte carry `i = 0, 1, 256`. -/
private example :
    let base : List Byte := [0x5a, 0xc3]
    chunkNonceWord 16 (bytesToBitsBE base) 0 = bytesToBitsBE (chunkNonceTotal 2 base 0) ∧
    chunkNonceWord 16 (bytesToBitsBE base) 1 = bytesToBitsBE (chunkNonceTotal 2 base 1) ∧
    chunkNonceWord 16 (bytesToBitsBE base) 256 = bytesToBitsBE (chunkNonceTotal 2 base 256) ∧
    chunkAADWord false = [] ∧
    (chunkAADWord true).length = 40 := by
  decide

/-! ### 2. Byte-level end-to-end OHTTP & Chunked OHTTP round-trips and truncation contrast -/

private local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Lightweight byte-level KDF for fast kernel round-trip tests (distinct from
`HKDF.byteKDFSHA256`, which is verified separately below). -/
private def toyByteKdf : KDF.ByteKDF where
  digestLen := 4
  extract salt ikm :=
    let acc : Byte := (salt ++ ikm).foldl xorByte 0x5a
    [acc, xorByte acc 0x01, xorByte acc 0x02, xorByte acc 0x03]
  expand prk info L :=
    if L ≤ 255 * 4 then
      let seed : Byte := (prk ++ info).foldl xorByte 0xa5
      some ((List.range L).map fun i => xorByte seed ⟨i % 256, Nat.mod_lt _ (by decide)⟩)
    else none
  extract_length _ _ := rfl
  expand_length _ _ L := by split_ifs <;> simp

/-- Toy byte-level authenticating AEAD that prepends an exact `(key, ad, nonce)` tag check so
mismatched `"final"` AAD is rejected with `none` while matching `(k, ad, nonce)` decrypts. -/
private def taggedByteAead : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte)
    (List Byte) where
  encrypt k m ad n :=
    let tag : Byte := (k ++ ad ++ n ++ m).foldl xorByte 0x3c
    let pad := (List.range m.length).map fun i =>
      xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
    tag :: xorBytes m pad
  decrypt k c ad n :=
    match c with
    | [] => none
    | tag :: body =>
      let pad := (List.range body.length).map fun i =>
        xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
      let m := xorBytes body pad
      let expected : Byte := (k ++ ad ++ n ++ m).foldl xorByte 0x3c
      if tag == expected then some m else none

private theorem taggedByteAead_correct : taggedByteAead.Correct := by
  intro k m ad n
  simp only [taggedByteAead]
  let pad := (List.range m.length).map fun i =>
    xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
  have hpadLen : pad.length = m.length := by simp [pad]
  have hlen : (xorBytes m pad).length = m.length := by simp [hpadLen]
  have hcancel : xorBytes (xorBytes m pad) pad = m :=
    xorBytes_cancel_right hpadLen.ge
  change (let pad' := (List.range (xorBytes m pad).length).map fun i =>
      xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
    let m' := xorBytes (xorBytes m pad) pad'
    if ((k ++ ad ++ n ++ m).foldl xorByte 0x3c == (k ++ ad ++ n ++ m').foldl xorByte 0x3c) then
      some m'
    else none) = some m
  have hpadEq : ((List.range (xorBytes m pad).length).map fun i =>
      xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)) = pad := by
    rw [hlen]
  dsimp only
  rw [hpadEq, hcancel]
  simp

private def testSuite : HPKESuiteParams where
  kemId := 0x0020
  kemId_lt := by decide
  kdfId := 0x0001
  kdfId_lt := by decide
  aeadId := 0x0001
  aeadId_lt := by decide
  kdf := toyByteKdf
  nH_lt := by decide
  nH_le := by decide
  aead := taggedByteAead
  nK := 4
  nK_lt := by decide
  nK_le := by decide
  nN := 4
  nN_lt := by decide
  nN_le := by decide

private def testDHKEM : DHKEMParams 7 (ZMod 7) where
  kemId := 0x0020
  kemId_lt := by decide
  g := 1
  encode x := [⟨x.val, by have := x.val_lt; omega⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    have hx : x.val < 7 := x.val_lt
    simp [hx]
  encodeShared x := [⟨x.val, by have := x.val_lt; omega⟩]
  kdf := toyByteKdf
  nSecret := 4
  nSecret_lt := by decide
  nSecret_le := by decide

private def testHdr : OHTTPHeader :=
  OHTTPHeader.ofSuite 1 (by decide) testSuite

private def skR7 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

private def skE7 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩

/-- Kernel-checked RFC 9458 response encapsulation and decapsulation round-trip executing
`hpkeContextExport`, `responseSalt`, `deriveResponseKeys`, and `taggedByteAead` directly. -/
private example :
    let ctx : HPKEContext :=
      { key := [0x11, 0x22, 0x33, 0x44],
        baseNonce := [0x55, 0x66, 0x77, 0x88],
        seq := 0,
        exporterSecret := [0x99, 0xaa, 0xbb, 0xcc] }
    let enc : List Byte := [0x01, 0x02, 0x03, 0x04]
    let respNonce : List Byte := [0xde, 0xad, 0xbe, 0xef]
    let respMsg : List Byte := asciiBytes "200 OK"
    let respChunks : List (List Byte) :=
      [asciiBytes "200", asciiBytes "DATA", asciiBytes "FIN"]
    (do
      let encResp ← encapsulateResponse testSuite ctx enc respNonce respMsg
      let decResp ← decapsulateResponse testSuite ctx enc encResp
      return (decResp == respMsg)) = some true ∧
    (do
      let encChunked ← encapsulateChunkedResponse testSuite ctx enc respNonce respChunks
      let decChunked ← decapsulateChunkedResponse testSuite ctx enc encChunked
      return (decChunked == respChunks)) = some true := by
  decide

/-- Concrete `ZMod 7` DHKEM + `taggedByteAead` instantiation of both `ohttp_roundTrip` (RFC 9458
single-shot) and `chunkedOHTTP_roundTrip` (3-chunk Chunked OHTTP). -/
private theorem concrete_dhkem_ohttp_and_chunked_roundTrips :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let respMsg : List Byte := asciiBytes "200 OK"
    let reqChunks : List (List Byte) :=
      [asciiBytes "HDR", asciiBytes "BODY1", asciiBytes "END"]
    let respChunks : List (List Byte) :=
      [asciiBytes "200", asciiBytes "DATA", asciiBytes "FIN"]
    let respNonce : List Byte := [0x01, 0x23, 0x45, 0x67]
    (∃ encReq ctx encResp,
      encapsulateRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 =
        some (encReq, ctx) ∧
      decapsulateRequest testDHKEM testSuite testHdr skR7 encReq = some (reqMsg, ctx) ∧
      encapsulateResponse testSuite ctx encReq.enc respNonce respMsg = some encResp ∧
      decapsulateResponse testSuite ctx encReq.enc encResp = some respMsg) ∧
    (∃ encReq ctx encResp,
      encapsulateChunkedRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqChunks skE7 =
        some (encReq, ctx) ∧
      decapsulateChunkedRequest testDHKEM testSuite testHdr skR7 encReq = some (reqChunks, ctx) ∧
      encapsulateChunkedResponse testSuite ctx encReq.enc respNonce respChunks = some encResp ∧
      decapsulateChunkedResponse testSuite ctx encReq.enc encResp = some respChunks) := by
  refine ⟨?_, ?_⟩
  · exact ohttp_roundTrip testDHKEM testSuite (by decide) taggedByteAead_correct (by decide)
      testHdr rfl (OHTTPHeader.matchesSuite_ofSuite _ _ _) skR7 skE7 (asciiBytes "GET /ohttp")
      [0x01, 0x23, 0x45, 0x67] (asciiBytes "200 OK") (by decide)
  · exact chunkedOHTTP_roundTrip testDHKEM testSuite (by decide) taggedByteAead_correct testHdr
      skR7 skE7 [asciiBytes "HDR", asciiBytes "BODY1", asciiBytes "END"]
      [0x01, 0x23, 0x45, 0x67] [asciiBytes "200", asciiBytes "DATA", asciiBytes "FIN"]
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Positive round-trip witness executing `encapsulateRequest`, `decapsulateRequest`,
`encapsulateResponse`, and `decapsulateResponse` on a suite-consistent header (`testHdr`), plus
symbolic extraction via `encapsulateRequest_consistent_of_eq_some`. -/
private example :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let respMsg : List Byte := asciiBytes "200 OK"
    let respNonce : List Byte := [0x01, 0x23, 0x45, 0x67]
    (do
      let (encReq, sctx) ←
        encapsulateRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqMsg skE7
      let (decReq, rctx) ← decapsulateRequest testDHKEM testSuite testHdr skR7 encReq
      let encResp ← encapsulateResponse testSuite rctx encReq.enc respNonce respMsg
      let decResp ← decapsulateResponse testSuite sctx encReq.enc encResp
      return (decReq == reqMsg && rctx == sctx && decResp == respMsg)) = some true ∧
    (∀ encReq ctx,
      encapsulateRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 =
        some (encReq, ctx) →
      testDHKEM.kemId = testSuite.kemId ∧ testHdr.matchesSuite testSuite = true ∧
        encReq.header = testHdr.toBytes) := by
  refine ⟨?_, fun encReq ctx h => encapsulateRequest_consistent_of_eq_some h⟩
  obtain ⟨encReq, ctx, encResp, hEncReq, hDecReq, hEncResp, hDecResp⟩ :=
    ohttp_roundTrip testDHKEM testSuite (by decide) taggedByteAead_correct (by decide)
      testHdr rfl (OHTTPHeader.matchesSuite_ofSuite _ _ _) skR7 skE7
      (asciiBytes "GET /ohttp") [0x01, 0x23, 0x45, 0x67] (asciiBytes "200 OK") (by decide)
  simp [hEncReq, hDecReq, hEncResp, hDecResp]

/-- Negative mismatch rejection witnesses (RFC 9458, Section 4.3): `encapsulateRequest` and
`decapsulateRequest` reject any mismatch in `hdr.aeadId`, `hdr.kdfId`, `hdr.kemId`, or
`dhkem.kemId` relative to `suite`. -/
private example :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let badAeadHdr : OHTTPHeader := { testHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let badKdfHdr : OHTTPHeader := { testHdr with kdfId := 0x0002, kdfId_lt := by decide }
    let badKemHdr : OHTTPHeader := { testHdr with kemId := 0x0010, kemId_lt := by decide }
    let badDHKEM : DHKEMParams 7 (ZMod 7) :=
      { testDHKEM with kemId := 0x0010, kemId_lt := by decide }
    let dummyReq : EncapsulatedRequest := ⟨testHdr.toBytes, [0x01], [0x02]⟩
    encapsulateRequest testDHKEM testSuite badAeadHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKdfHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKemHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest badDHKEM testSuite testHdr (badDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    decapsulateRequest testDHKEM testSuite badAeadHdr skR7 dummyReq = none ∧
    decapsulateRequest testDHKEM testSuite badKdfHdr skR7 dummyReq = none ∧
    decapsulateRequest testDHKEM testSuite badKemHdr skR7 dummyReq = none ∧
    decapsulateRequest badDHKEM testSuite testHdr skR7 dummyReq = none := by
  intro reqMsg badAeadHdr badKdfHdr badKemHdr badDHKEM dummyReq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact encapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badAeadHdr _ reqMsg skE7
      (Or.inr <| Or.inr <| Or.inr <| by decide)
  · exact encapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKdfHdr _ reqMsg skE7
      (Or.inr <| Or.inr <| Or.inl <| by decide)
  · exact encapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKemHdr _ reqMsg skE7
      (Or.inr <| Or.inl <| by decide)
  · exact encapsulateRequest_eq_none_of_mismatch badDHKEM testSuite testHdr _ reqMsg skE7
      (Or.inl <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badAeadHdr skR7 dummyReq
      (Or.inr <| Or.inr <| Or.inr <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKdfHdr skR7 dummyReq
      (Or.inr <| Or.inr <| Or.inl <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKemHdr skR7 dummyReq
      (Or.inr <| Or.inl <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch badDHKEM testSuite testHdr skR7 dummyReq
      (Or.inl <| by decide)

/-- Kernel-checked `decide` mismatch witness confirming `encapsulateRequest` evaluates directly to
`none` on mismatched `aeadId`, `kdfId`, `kemId`, and `dhkem.kemId`. -/
private example :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let badAeadHdr : OHTTPHeader := { testHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let badKdfHdr : OHTTPHeader := { testHdr with kdfId := 0x0002, kdfId_lt := by decide }
    let badKemHdr : OHTTPHeader := { testHdr with kemId := 0x0010, kemId_lt := by decide }
    let badDHKEM : DHKEMParams 7 (ZMod 7) :=
      { testDHKEM with kemId := 0x0010, kemId_lt := by decide }
    testHdr.matchesSuite testSuite = true ∧
    badAeadHdr.matchesSuite testSuite = false ∧
    encapsulateRequest testDHKEM testSuite badAeadHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKdfHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKemHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest badDHKEM testSuite testHdr (badDHKEM.pkOfSk skR7) reqMsg skE7 = none := by
  decide

/-- Kernel-checked truncation contrast: truncating a 2-chunk Chunked OHTTP stream `[ct₀, ct₁]` to
its 1-chunk prefix `[ct₀]` is **rejected** (`none`) under `chunkedOHTTPConfig` (which binds
`"final"` AAD), whereas omitting `"final"` AAD (`chunkedOHTTPConfigNoFinalAAD`) causes the exact
same truncated prefix `[ct₀]` to **decrypt and return `some [chunk₀]`**! -/
private example :
    let key : List Byte := [0x01, 0x02, 0x03, 0x04]
    let baseNonce : List Byte := [0xa0, 0xb0, 0xc0, 0xd0]
    let c₀ : List Byte := asciiBytes "chunk-0"
    let c₁ : List Byte := asciiBytes "chunk-1"
    let ctsSecure :=
      chunkEncrypt taggedByteAead (chunkedOHTTPConfig 4 baseNonce) key [c₀, c₁]
    let ctsBroken :=
      chunkEncrypt taggedByteAead (chunkedOHTTPConfigNoFinalAAD 4 baseNonce) key [c₀, c₁]
    chunkDecrypt taggedByteAead (chunkedOHTTPConfig 4 baseNonce) key (ctsSecure.take 1) = none ∧
    chunkDecrypt taggedByteAead (chunkedOHTTPConfigNoFinalAAD 4 baseNonce) key
      (ctsBroken.take 1) = some [c₀] := by
  decide

/-- Symbolic RFC 5869 `HKDF-SHA256` `deriveResponseKeys` length verification confirming
exact output lengths `(Nk = 16, Nn = 12)` via `deriveResponseKeys_isSome_iff` and
`deriveResponseKeys_lengths`. -/
private theorem hkdfSHA256_deriveResponseKeys_lengths :
    let suite256 : HPKESuiteParams :=
      { kemId := 0x0020, kemId_lt := by decide,
        kdfId := 0x0001, kdfId_lt := by decide,
        aeadId := 0x0001, aeadId_lt := by decide,
        kdf := Cslib.Crypto.HKDF.byteKDFSHA256, nH_lt := by decide, nH_le := by decide,
        aead := taggedByteAead,
        nK := 16, nK_lt := by decide, nK_le := by decide,
        nN := 12, nN_lt := by decide, nN_le := by decide }
    let ctx : HPKEContext :=
      { key := List.replicate 16 0x11,
        baseNonce := List.replicate 12 0x22,
        seq := 0,
        exporterSecret := List.replicate 32 0x33 }
    let enc : List Byte := List.replicate 32 0x44
    let rn : List Byte := List.replicate 16 0x55
    ∃ rk, deriveResponseKeys suite256 ctx enc rn ohttpResponseLabel = some rk ∧
      rk.aeadKey.length = 16 ∧ rk.aeadNonce.length = 12 := by
  intro suite256 ctx enc rn
  have his : (deriveResponseKeys suite256 ctx enc rn ohttpResponseLabel).isSome := by
    rw [deriveResponseKeys_isSome_iff]
    decide
  obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.mp his
  exact ⟨rk, hrk, deriveResponseKeys_lengths hrk⟩

/-! ### 3. Concrete Non-Vacuity Witnesses for Security Reductions & Counterexamples -/

/-- Uniform 2-bit word KEM (`γ = 1/4`) with exact correctness (`decaps sk c = some c` on 2-bit
ciphertexts) and exact shared-secret length cap `2`. -/
private noncomputable def toyWordKEM : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := pure ([false], [false])
  encaps _ := do
    let c ← BitString.sampleList 2
    return (c, c)
  decaps _ c := if c.length == 2 then some c else none

private theorem toyWordKEM_correct : toyWordKEM.Correct := by
  intro keys _ encOut henc
  simp only [toyWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at henc
  obtain ⟨c, hc, rfl⟩ := henc
  have hlen : c.length = 2 :=
    BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
  simp [toyWordKEM, hlen]

private theorem toyWordKEM_encGuess :
    ∀ keys ∈ (ProbComp.eval toyWordKEM.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> toyWordKEM.encaps keys.1] ≤ ((1 / 4 : ℝ≥0) : ℝ) := by
  intro keys _ c
  simp only [toyWordKEM, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, BitString.eval_sampleList]
  have hle : ((BitString.uniformList 2).bind fun x => PMF.pure (decide (x = c))) true ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    have hsum : (∑' a, BitString.uniformList 2 a * (PMF.pure (decide (a = c))) true) ≤
        BitString.uniformList 2 c := by
      refine (tsum_le_tsum (g := fun a => if a = c then BitString.uniformList 2 c else 0)
        fun a => ?_).trans ?_
      · by_cases hac : a = c
        · subst hac; simp
        · simp [hac, PMF.pure_apply]
      · rw [tsum_ite_eq]
    refine hsum.trans ?_
    have hpow : BitString.uniformList 2 c ≤ (1 / 2 ^ 2 : ℝ≥0∞) := BitString.uniformList_apply_le 2 c
    refine hpow.trans ?_
    norm_num
  have htop : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono htop hle

/-- Toy word-level XOR `NonceCipher` with exact correctness and 0-overhead length preservation. -/
private def toyWordAead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) where
  encrypt k m _ _ := List.zipWith Bool.xor m (k ++ List.replicate m.length false)
  decrypt k c _ _ := some (List.zipWith Bool.xor c (k ++ List.replicate c.length false))

private theorem toyWordAead_correct : toyWordAead.Correct := by
  intro k m d n
  simp only [toyWordAead]
  congr 1
  have hlen : (List.zipWith Bool.xor m (k ++ List.replicate m.length false)).length = m.length := by
    simp
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.getElem_zipWith]
  have hget : (k ++ List.replicate (List.zipWith Bool.xor m
      (k ++ List.replicate m.length false)).length false)[i]'(by simp [hlen]; omega) =
      (k ++ List.replicate m.length false)[i]'(by simp; omega) := by
    simp [hlen]
  have hi2 : i < (k ++ List.replicate m.length false).length := by simp; omega
  rw [hget]
  cases m[i] <;> cases (k ++ List.replicate m.length false)[i]'hi2 <;> rfl

private theorem toyWordAead_length (k m d n : List Bool) :
    (toyWordAead.encrypt k m d n).length = m.length := by
  simp [toyWordAead]

private noncomputable def trivialRelayAdv : OHTTPRelayAdv where
  choose _ := pure ⟨[false], [true], [false], [true], [], [], []⟩
  guess _ := pure false

/-- Non-vacuity witness for modular Relay-Obliviousness (`ohttpRelayIndepResp_adv_le`) on the
genuinely `Correct` cipher `toyWordAead` (`toyWordAead.Correct`) and its non-trivial guessing
regime `2 * q₁ * γ = 1 / 2 < 1` (`q₁ = 1`, `γ = 1 / 4`). -/
private theorem nonvacuity_relay_indep_resp :
    let reqKs : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([false], [false])
    let sampleRN : ProbComp (List Bool) := pure [false]
    let sample1 : ProbComp (List Bool) := pure [false]
    let valid1 : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == 1 && m₁.length == 1
    let validN : List Bool → Bool := fun _ => true
    toyWordAead.Correct ∧
    ((2 * (1 : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) < 1) ∧
    Experiment.advantage
        (ohttpRelayIndepRespExperiment toyWordKEM reqKs toyWordAead sampleRN sample1 sample1
          valid1 valid1 trivialRelayAdv false)
        (ohttpRelayIndepRespExperiment toyWordKEM reqKs toyWordAead sampleRN sample1 sample1
          valid1 valid1 trivialRelayAdv true) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment toyWordKEM reqKs toyWordAead valid1
            (ohttpRelayToHpkeBaseRed toyWordAead sampleRN sample1 sample1 valid1 trivialRelayAdv)
            false)
          (hpkeBaseIndCca2Experiment toyWordKEM reqKs toyWordAead valid1
            (ohttpRelayToHpkeBaseRed toyWordAead sampleRN sample1 sample1 valid1 trivialRelayAdv)
            true) +
        Experiment.advantage
          (toyWordAead.cpaExperiment sample1 valid1 validN
            (adCPACodec.adapt (ohttpRelayToRespCpaRed toyWordKEM reqKs toyWordAead sampleRN sample1
              valid1 valid1 0 trivialRelayAdv)) false)
          (toyWordAead.cpaExperiment sample1 valid1 validN
            (adCPACodec.adapt (ohttpRelayToRespCpaRed toyWordKEM reqKs toyWordAead sampleRN sample1
              valid1 valid1 0 trivialRelayAdv)) true) := by
  intro reqKs sampleRN sample1 valid1 validN
  refine ⟨toyWordAead_correct, by norm_num, ?_⟩
  exact ohttpRelayIndepResp_adv_le toyWordKEM reqKs toyWordAead sampleRN sample1 sample1
    valid1 valid1 validN (ctPad := 0) (fun _ _ => rfl)
    (fun _ _ m n => by simp [toyWordAead_length])
    trivialRelayAdv

private def testReqKs : List Bool → List Bool → List Bool × List Bool :=
  fun _ _ => ([false], [false])

private def testExpKs : List Bool → List Bool → List Bool :=
  fun _ _ => [false]

private def testRespKdf : List Bool → List Bool → List Bool × List Bool :=
  fun _ _ => ([false], [false])

private noncomputable def testSample1 : ProbComp (List Bool) :=
  pure [false]

private noncomputable def testSamplePair : ProbComp (List Bool × List Bool) :=
  pure ([false], [false])

private def testValidAll : List Bool → List Bool → Bool :=
  fun _ _ => true

private def testValidNonceAll : List Bool → Bool :=
  fun _ => true

/-- Non-vacuity witness for coupled 6-hop RFC 9458 Relay-Obliviousness (`ohttpRelay_adv_le`) on
the genuinely `Correct` cipher `toyWordAead` (`toyWordAead.Correct`) in the non-trivial guessing
regime `2 * q₁ * γ = 1 / 2 < 1` (`q₁ = 1`, `γ = 1 / 4`). -/
private theorem nonvacuity_coupled_relay :
    toyWordAead.Correct ∧
    Experiment.advantage
        (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf toyWordAead testSample1
          testValidAll testValidAll trivialRelayAdv false)
        (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf toyWordAead testSample1
          testValidAll testValidAll trivialRelayAdv true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment toyWordKEM (BitString.sampleList 2)
            (ohttpRelayKemRed testReqKs testExpKs testRespKdf toyWordAead testSample1
              testValidAll testValidAll 2 trivialRelayAdv) false)
          (kemIndCcaExperiment toyWordKEM (BitString.sampleList 2)
            (ohttpRelayKemRed testReqKs testExpKs testRespKdf toyWordAead testSample1
              testValidAll testValidAll 2 trivialRelayAdv) true) +
        2 * ((1 : ℕ) : ℝ≥0) * (1 / 4 : ℝ≥0) +
        2 * Experiment.advantage
          (kdfPrfExperiment (ohttpCombinedKs testReqKs testExpKs) (BitString.sampleList 2)
            (ohttpSampleReqAndExp testSamplePair testSample1)
            (ohttpRelayHpkeKdfRed toyWordKEM testReqKs testRespKdf toyWordAead testSample1
              testValidAll testValidAll 32 trivialRelayAdv) false)
          (kdfPrfExperiment (ohttpCombinedKs testReqKs testExpKs) (BitString.sampleList 2)
            (ohttpSampleReqAndExp testSamplePair testSample1)
            (ohttpRelayHpkeKdfRed toyWordKEM testReqKs testRespKdf toyWordAead testSample1
              testValidAll testValidAll 32 trivialRelayAdv) true) +
        2 * Experiment.advantage
          (kdfPrfExperiment testRespKdf testSample1 (ohttpSampleRespKN testSample1 testSample1)
            (ohttpRelayRespKdfRed toyWordKEM testReqKs testSamplePair toyWordAead testSample1
              testValidAll testValidAll 32 trivialRelayAdv) false)
          (kdfPrfExperiment testRespKdf testSample1 (ohttpSampleRespKN testSample1 testSample1)
            (ohttpRelayRespKdfRed toyWordKEM testReqKs testSamplePair toyWordAead testSample1
              testValidAll testValidAll 32 trivialRelayAdv) true) +
        Experiment.advantage
          (aeadIndCcaExperiment toyWordAead testSamplePair testValidAll
            (ohttpRelayReqAeadRed toyWordKEM testReqKs testSamplePair toyWordAead testSample1
              testSample1 testSample1 testValidAll 0 trivialRelayAdv) false)
          (aeadIndCcaExperiment toyWordAead testSamplePair testValidAll
            (ohttpRelayReqAeadRed toyWordKEM testReqKs testSamplePair toyWordAead testSample1
              testSample1 testSample1 testValidAll 0 trivialRelayAdv) true) +
        Experiment.advantage
          (toyWordAead.cpaExperiment testSample1 testValidAll testValidNonceAll
            (adCPACodec.adapt (ohttpRelayRespCpaRed toyWordKEM testReqKs testSamplePair
              toyWordAead testSample1 testSample1 testValidAll testValidAll 0 trivialRelayAdv))
            false)
          (toyWordAead.cpaExperiment testSample1 testValidAll testValidNonceAll
            (adCPACodec.adapt (ohttpRelayRespCpaRed toyWordKEM testReqKs testSamplePair
              toyWordAead testSample1 testSample1 testValidAll testValidAll 0 trivialRelayAdv))
            true) := by
  refine ⟨toyWordAead_correct, ?_⟩
  have h := ohttpRelay_adv_le toyWordKEM toyWordKEM_correct (BitString.sampleList 2)
    testReqKs testExpKs testSamplePair testSample1 testRespKdf toyWordAead testSample1
    testSample1 testSample1 testValidAll testValidAll testValidNonceAll trivialRelayAdv
    (q₁ := 1) (ssLen := 2) (combCap := 32) (respKnCap := 32) (pad := 0) (ctPad := 0) (γ := 1 / 4)
    (fun _ => OracleComp.IsCostBounded.pure _ _) toyWordKEM_encGuess
    (fun _ _ _ hdec => by
      simp only [toyWordKEM, Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at hdec
      rcases hdec with ⟨hlen, rfl⟩
      omega)
    (fun _ _ => by simp only [ohttpCombinedKs, testReqKs, testExpKs]; decide)
    (fun rkn hrkn es hes => by
      simp only [testSamplePair, testSample1, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hrkn hes
      subst hrkn; subst hes; decide)
    (fun _ _ => by simp only [testRespKdf]; decide)
    (fun k hk n hn => by
      simp only [testSample1, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hk hn
      subst hk; subst hn; decide)
    (fun _ ct _ _ m hm => by
      simp only [toyWordAead, Option.some.injEq] at hm
      subst hm
      simp)
    (fun _ _ => rfl)
    (fun _ _ m n => by simp [toyWordAead_length])
  exact h

/-- Non-vacuity witness for information-theoretic Target Anonymity
(`ohttpTargetAnon_advantage_eq_zero`, `ohttpTargetAnonSwap_advantage_eq_zero`) and the defensive
leaked-`clientId` counterexample (`ohttpTargetAnon_broken_of_leaked_clientId`). -/
private theorem nonvacuity_target_anon :
    Experiment.advantage
        (ohttpTargetAnonExperiment toyWordKEM testReqKs toyWordAead [false] [true] [] [] [false]
          (fun _ _ _ => pure false) false)
        (ohttpTargetAnonExperiment toyWordKEM testReqKs toyWordAead [false] [true] [] [] [false]
          (fun _ _ _ => pure false) true) = 0 ∧
    Experiment.advantage
        (ohttpTargetAnonSwapExperiment toyWordKEM testReqKs toyWordAead [] [] [false] [true]
          (fun _ _ _ => pure false) false)
        (ohttpTargetAnonSwapExperiment toyWordKEM testReqKs toyWordAead [] [] [false] [true]
          (fun _ _ _ => pure false) true) = 0 ∧
    Experiment.advantage
        (ohttpTargetAnonLeakedExperiment toyWordKEM testReqKs toyWordAead [false] [true] [] []
          [false] (fun _ _ fwd => pure (fwd.1 == encProd encBits encBits ([true], []))) false)
        (ohttpTargetAnonLeakedExperiment toyWordKEM testReqKs toyWordAead [false] [true] [] []
          [false] (fun _ _ fwd => pure (fwd.1 == encProd encBits encBits ([true], []))) true) = 1 :=
  ⟨ohttpTargetAnon_advantage_eq_zero _ _ _ _ _ _ _ _ _,
   ohttpTargetAnonSwap_advantage_eq_zero _ _ _ _ _ _ _ _,
   ohttpTargetAnon_broken_of_leaked_clientId _ _ _ (by decide) [] [] [false]⟩

/-- Non-binding 2-bit word KEM whose decapsulation ignores the head bit (`decaps _ [_, b] =
some [b]`), so `flipHeadBit enc` collides on the exact same shared secret `ss` while
preserving ciphertext length `2` and `KEM.Correct`. -/
private noncomputable def collidingWordKEM :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := pure ([false], [false])
  encaps _ := do
    let c ← BitString.sampleList 2
    return (c, c.tail)
  decaps _ c := match c with
    | [_, b] => some [b]
    | _ => none

private theorem collidingWordKEM_enc_len :
    ∀ keys ∈ (ProbComp.eval collidingWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (collidingWordKEM.encaps keys.1)).support,
        encOut.1.length = 2 := by
  intro keys _ encOut henc
  simp only [collidingWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at henc
  obtain ⟨c, hc, rfl⟩ := henc
  exact BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)

private theorem collidingWordKEM_correct_and_collide :
    collidingWordKEM.Correct ∧
    (∀ keys ∈ (ProbComp.eval collidingWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (collidingWordKEM.encaps keys.1)).support,
        collidingWordKEM.decaps keys.2 (flipHeadBit encOut.1) = some encOut.2) := by
  have hmem : ∀ keys ∈ (ProbComp.eval collidingWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (collidingWordKEM.encaps keys.1)).support,
        ∃ a b, encOut = ([a, b], [b]) := by
    intro keys _ encOut henc
    simp only [collidingWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at henc
    obtain ⟨c, hc, rfl⟩ := henc
    have hlen : c.length = 2 :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
    match c, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine ⟨fun keys hk encOut he => ?_, fun keys hk encOut he => ?_⟩
  · obtain ⟨a, b, rfl⟩ := hmem keys hk encOut he; rfl
  · obtain ⟨a, b, rfl⟩ := hmem keys hk encOut he; rfl

/-- Non-vacuity witness for intermediate selective shared-exporter-secret binding
(`ohttpSelectiveSharedExpBinding_succProb_le`) and the fixed-length `E.decaps`-backed
missing-`enc`-in-salt splicing counterexample (`ohttpBindingNoEncInSalt_broken_of_kemCollision`)
on the explicit colliding KEM `collidingWordKEM`. -/
private theorem nonvacuity_binding_and_counterexample :
    let expKs : List Bool → List Bool → List Bool := fun _ _ => [false]
    let respKdf : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([false], [false])
    let sampleRN : ProbComp (List Bool) := pure [false]
    let sample1 : ProbComp (List Bool) := pure [false]
    let validR : List Bool → Bool := fun _ => true
    let adv : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery) :=
      fun _ => pure none
    Game.succProbability (ProbComp.eval
        (ohttpSelectiveSharedExpBindingExperiment toyWordKEM expKs respKdf toyWordAead sampleRN
          validR [] [false] adv)) ≤
      Experiment.advantage
          (toyWordKEM.cpaExperiment (BitString.sampleList 2)
            (ohttpSelectiveBindingKemRed expKs respKdf toyWordAead sampleRN validR [] [false] adv)
            false)
          (toyWordKEM.cpaExperiment (BitString.sampleList 2)
            (ohttpSelectiveBindingKemRed expKs respKdf toyWordAead sampleRN validR [] [false] adv)
            true) +
        Experiment.advantage
          (kdfPrfExperiment (ohttpExpAsPair expKs) (BitString.sampleList 2)
            (ohttpSampleExpAsPair sample1)
            (ohttpSelectiveBindingExpKdfRed toyWordKEM respKdf toyWordAead sampleRN validR []
              [false] 16 adv) false)
          (kdfPrfExperiment (ohttpExpAsPair expKs) (BitString.sampleList 2)
            (ohttpSampleExpAsPair sample1)
            (ohttpSelectiveBindingExpKdfRed toyWordKEM respKdf toyWordAead sampleRN validR []
              [false] 16 adv) true) +
        Experiment.advantage
          (kdfPrfExperiment respKdf sample1 (ohttpSampleRespKN sample1 sample1)
            (ohttpSelectiveBindingRespKdfRed toyWordKEM toyWordAead sampleRN validR [false] 16 adv)
            false)
          (kdfPrfExperiment respKdf sample1 (ohttpSampleRespKN sample1 sample1)
            (ohttpSelectiveBindingRespKdfRed toyWordKEM toyWordAead sampleRN validR [false] 16 adv)
            true) +
        Game.succProbability (ProbComp.eval (toyWordAead.ciGame sample1 validR validR
            (ohttpSelectiveBindingSameCiRed toyWordKEM toyWordAead sampleRN sample1 sample1 validR
              [false] 8 adv))) +
        Game.succProbability (ProbComp.eval (toyWordAead.ciGame sample1 validR validR
            (ohttpSelectiveBindingFreshCiRed toyWordKEM toyWordAead sampleRN sample1 sample1 validR
              [false] adv))) ∧
    collidingWordKEM.Correct ∧
    Game.succProbability (ProbComp.eval
        (ohttpBindingNoEncInSaltExperiment collidingWordKEM expKs respKdf toyWordAead sampleRN 2 1
          validR [] [false] (ohttpCrossRequestSpliceAdv [true]))) = 1 := by
  intro expKs respKdf sampleRN sample1 validR adv
  refine ⟨?_, collidingWordKEM_correct_and_collide.1, ?_⟩
  · refine ohttpSelectiveSharedExpBinding_succProb_le toyWordKEM (BitString.sampleList 2) sample1
      expKs respKdf toyWordAead sampleRN sample1 sample1 validR validR [] [false] adv (expCap := 16)
      (respKnCap := 16) (ctCap := 8) ?_ ?_ ?_ ?_ rfl (fun _ _ => rfl) ?_
    · intro _; decide
    · intro es hes
      simp only [sample1, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hes
      subst hes; decide
    · intro _ _; decide
    · intro k hk n hn
      simp only [sample1, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hk hn
      subst hk; subst hn; decide
    · intro _ _ _; simp [toyWordAead]
  · refine ohttpBindingNoEncInSalt_broken_of_kemCollision collidingWordKEM expKs respKdf toyWordAead
      toyWordAead_correct sampleRN 2 1 (by omega) (by omega) collidingWordKEM_enc_len ?_
      collidingWordKEM_correct_and_collide.2 validR [] [false] [true] rfl
    intro rn hrn
    simp only [sampleRN, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrn
    subst hrn; rfl

/-- Non-vacuity witness for both byte-level (`succProbability_chunkCIExperiment_noFinalAAD_eq_one`)
and word-level (`ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
`not_ohttpChunkedNoFinalAAD_truncation_negligible`, plus PPT certificates
`isOraclePPT_ohttpChunkedCPARed`, `isOraclePPT_ohttpChunkedCIRed`,
`isOraclePPT_ohttpChunkedNoFinalAADTruncAdv`) Chunked OHTTP streaming theorems. -/
private theorem nonvacuity_chunked_streaming_and_ppt :
    let E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      fun _ => toyWordAead
    let sampleKey : ℕ → ProbComp (List Bool) := fun _ => pure [false]
    let nonceLen : ℕ → ℕ := fun n => n + 1
    let validMsg : ℕ → List Bool → Bool := fun _ _ => true
    let validPair : ℕ → List Bool → List Bool → Bool := fun _ _ _ => true
    let ctBound : ℕ → ℕ → ℕ := fun _ m => m
    let m₀ : ℕ → List Bool := fun _ => [false]
    let m₁ : ℕ → List Bool := fun _ => [true]
    (Game.succProbability (ProbComp.eval
        (chunkCIExperiment taggedByteAead (pure [0x01, 0x02, 0x03, 0x04])
          (MultiChunkConfig.single (chunkedOHTTPConfigNoFinalAAD 4 [0xa0, 0xb0, 0xc0, 0xd0]))
          (truncationPrefixAdversary (asciiBytes "a") (asciiBytes "b")))) = 1) ∧
    (∀ n, Game.succProbability (ProbComp.eval
        (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
          (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n []))) = 1) ∧
    ¬ Negligible (fun n => Game.succProbability (ProbComp.eval
        (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
          (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])))) ∧
    IsOraclePPT encOHTTPChunkStreamOpt
      (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound) ∧
    IsOraclePPT encBool
      (ohttpChunkedCPARed nonceLen validPair ctBound fun _ _ => pure false) ∧
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpChunkedCIRed nonceLen validMsg ctBound fun _ _ => pure none) := by
  intro E sampleKey nonceLen validMsg validPair ctBound m₀ m₁
  let validNonce : ℕ → List Bool → Bool := fun _ _ => true
  have hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n) :=
    fun _ _ _ m _ _ _ _ => by simp [E, ctBound, toyWordAead_length]
  have hNoncePoly : ComputableInPolyTime nonceLen encUnary encUnary := by
    dsimp only [nonceLen]; realize_ppt
  have hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    dsimp only [ctBound]; realize_ppt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact succProbability_chunkCIExperiment_noFinalAAD_eq_one taggedByteAead taggedByteAead_correct
      (pure [0x01, 0x02, 0x03, 0x04]) (nN := 4) (by decide) [0xa0, 0xb0, 0xc0, 0xd0]
      (asciiBytes "a") (asciiBytes "b")
  · intro n
    exact ohttpChunkedNoFinalAAD_truncation_succProb_eq_one (E n) (sampleKey n) (nonceLen n)
      (validMsg n) (validNonce n) ctBound m₀ m₁ n (Nat.succ_le_succ (Nat.zero_le n))
      (fun _ _ => rfl) rfl rfl (hCt n) toyWordAead_correct
  · exact not_ohttpChunkedNoFinalAAD_truncation_negligible
      (fun n => Nat.succ_le_succ (Nat.zero_le n))
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hCt (fun _ => toyWordAead_correct)
  · exact isOraclePPT_ohttpChunkedNoFinalAADTruncAdv (.const [false]) (.const [true]) hCtPoly
  · exact isOraclePPT_ohttpChunkedCPARed hNoncePoly (.const true) hCtPoly
      (by realize_ppt)
  · exact isOraclePPT_ohttpChunkedCIRed hNoncePoly (.const true) hCtPoly
      (by realize_ppt)

/-! ### 4. Negative Witnesses (Probability-1 / Advantage-1 Attacks on Insecure Cipher) -/

/-- Trivially insecure identity cipher (`encrypt = id`, `decrypt = some`) witnessing that every
computational OHTTP security game is genuinely breakable (non-vacuous). -/
private def brokenWordAead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) where
  encrypt _ m _ _ := m
  decrypt _ c _ _ := some c

private noncomputable def brokenRelayAdv : OHTTPRelayAdv where
  choose _ := pure ⟨[false], [true], [false], [true], [], [], []⟩
  guess ch := pure (ch.ctReq == [true])

private noncomputable def brokenRelayUnlinkAdv : OHTTPRelayUnlinkAdv where
  choose _ := pure ⟨[false], [true], [false], [true], [], [], []⟩
  guess ch := pure (ch.session₀.ctReq == [true])

private theorem negative_witness_ohttpRelayIndepRespExperiment :
    Experiment.advantage
      (ohttpRelayIndepRespExperiment toyWordKEM testReqKs brokenWordAead testSample1 testSample1
        testSample1 testValidAll testValidAll brokenRelayAdv false)
      (ohttpRelayIndepRespExperiment toyWordKEM testReqKs brokenWordAead testSample1 testSample1
        testSample1 testValidAll testValidAll brokenRelayAdv true) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpRelayIndepRespExperiment toyWordKEM testReqKs brokenWordAead testSample1
        testSample1 testSample1 testValidAll testValidAll brokenRelayAdv b) = PMF.pure b := by
    intro b
    cases b <;> simp [ohttpRelayIndepRespExperiment, toyWordKEM, testReqKs, brokenWordAead,
      testSample1, testValidAll, brokenRelayAdv, PMF.map, Function.comp_def, PMF.bind_const]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpRelayExperiment :
    Experiment.advantage
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead testSample1
        testValidAll testValidAll brokenRelayAdv false)
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead testSample1
        testValidAll testValidAll brokenRelayAdv true) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead
        testSample1 testValidAll testValidAll brokenRelayAdv b) = PMF.pure b := by
    intro b
    cases b <;> simp [ohttpRelayExperiment, toyWordKEM, brokenWordAead,
      testSample1, testValidAll, brokenRelayAdv, PMF.map, Function.comp_def, PMF.bind_const]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpRelayUnlinkExperiment :
    Experiment.advantage
      (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead
        testSample1 testValidAll testValidAll brokenRelayUnlinkAdv false)
      (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead
        testSample1 testValidAll testValidAll brokenRelayUnlinkAdv true) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs testRespKdf
        brokenWordAead testSample1 testValidAll testValidAll brokenRelayUnlinkAdv b) =
      PMF.pure b := by
    intro b
    cases b <;> simp [ohttpRelayUnlinkExperiment, toyWordKEM, brokenWordAead,
      testSample1, testValidAll, brokenRelayUnlinkAdv, PMF.map, Function.comp_def, PMF.bind_const]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpSelectiveSharedExpBindingExperiment :
    Game.succProbability (ProbComp.eval
      (ohttpSelectiveSharedExpBindingExperiment toyWordKEM testExpKs testRespKdf brokenWordAead
        testSample1 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨inp.rnStar, true :: inp.ctHonest⟩)))) = 1 := by
  have hEval :
      ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment toyWordKEM testExpKs testRespKdf
        brokenWordAead testSample1 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨inp.rnStar, true :: inp.ctHonest⟩))) = PMF.pure true := by
    simp [ohttpSelectiveSharedExpBindingExperiment, toyWordKEM, testExpKs, testRespKdf,
      brokenWordAead, testSample1, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private theorem negative_witness_ohttpRespBindingGame :
    Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ _ => [false, false])
        (fun _ => brokenWordAead) (fun _ _ => true) (fun _ => [false])
        (fun _ _ => pure (some ⟨[], [true]⟩)) 1)) = 1 := by
  have hEval :
      ProbComp.eval (ohttpRespBindingGame (fun _ => 1) (fun _ => 0) (fun _ => 1)
        (fun _ _ => [false, false]) (fun _ => brokenWordAead) (fun _ _ => true)
        (fun _ => [false]) (fun _ _ => pure (some ⟨[], [true]⟩)) 1) = PMF.pure true := by
    simp [ohttpRespBindingGame, brokenWordAead, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private noncomputable def brokenChunkCPATypedAdv :
    ProbOracleComp (fun _ : OHTTPChunkCPAQuery => Option (List Bool)) Bool := do
  match ← ProbOracleComp.query ⟨[false], [true], true⟩ with
  | some ct => return (ct == [true])
  | none => return false

private theorem negative_witness_ohttpChunkedCPAExperiment :
    Game.advantage
      (ProbComp.eval (ohttpChunkedCPAExperiment brokenWordAead testSample1 1 testValidAll
        brokenChunkCPATypedAdv false))
      (ProbComp.eval (ohttpChunkedCPAExperiment brokenWordAead testSample1 1 testValidAll
        brokenChunkCPATypedAdv true)) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpChunkedCPAExperiment brokenWordAead testSample1 1 testValidAll
        brokenChunkCPATypedAdv b) = PMF.pure b := by
    intro b
    simp only [ohttpChunkedCPAExperiment, testSample1, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    cases b <;> simp [brokenChunkCPATypedAdv, ohttpChunkedCPAOracle, brokenWordAead, testValidAll,
      runWith_norm, pmf_norm, PMF.bind_const]
  rw [hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private noncomputable def brokenChunkCPAWordAdv : FunctionOracleComp Unit Bool := do
  let r ← ProbOracleComp.query ((), encOHTTPChunkCPAQuery ⟨[false], [true], true⟩)
  return (r == encSilentOption encBits (some [true]))

private theorem negative_witness_ohttpChunkedCPAGame :
    Game.advantage
      (ProbComp.eval (ohttpChunkedCPAGame brokenWordAead testSample1 1 testValidAll
        brokenChunkCPAWordAdv false))
      (ProbComp.eval (ohttpChunkedCPAGame brokenWordAead testSample1 1 testValidAll
        brokenChunkCPAWordAdv true)) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpChunkedCPAGame brokenWordAead testSample1 1 testValidAll
        brokenChunkCPAWordAdv b) = PMF.pure b := by
    intro b
    have hdec : decodeOHTTPChunkCPAQuery [true, false, false, true, true, false, true] =
        some ⟨[false], [true], true⟩ :=
      (decodeOHTTPChunkCPAQuery_eq_some_iff _ _).mpr rfl
    simp only [ohttpChunkedCPAGame, ohttpChunkedCPAExperiment, testSample1, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    cases b <;> simp [brokenChunkCPAWordAdv, ohttpChunkCPACodec, OracleCodec.adapt,
      OracleCodec.functionOracle, hdec, ohttpChunkedCPAOracle, brokenWordAead, testValidAll,
      runWith_norm, pmf_norm, PMF.bind_const]
  rw [hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpChunkedCIExperiment :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIExperiment brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]])))) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedCIExperiment brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]]))) = PMF.pure true := by
    simp [ohttpChunkedCIExperiment, ohttpChunkedCIWins, ohttpChunkedStreamDecrypts,
      brokenWordAead, testSample1, runWith_norm, pmf_norm, PMF.map, Function.comp_def,
      PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private theorem negative_witness_ohttpChunkedCIGame :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]])))) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedCIGame brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]]))) = PMF.pure true := by
    simp [ohttpChunkedCIGame, ohttpChunkedCIExperiment, ohttpChunkedCIWins,
      ohttpChunkedStreamDecrypts, brokenWordAead, testSample1, OracleCodec.adapt,
      runWith_norm, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private noncomputable def brokenChunkTruncTypedAdv :
    ProbOracleComp (fun _ : OHTTPChunkEncQuery => Option (List Bool))
      (Option (List (List Bool))) := do
  let _ ← ProbOracleComp.query ⟨[false], false⟩
  let _ ← ProbOracleComp.query ⟨[true], true⟩
  return some [[false]]

private theorem negative_witness_ohttpChunkedTruncationExperiment :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationExperiment brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncTypedAdv)) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedTruncationExperiment brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncTypedAdv) = PMF.pure true := by
    simp only [ohttpChunkedTruncationExperiment, testSample1, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    simp [brokenChunkTruncTypedAdv, ohttpChunkedEncOracle, ohttpChunkedTruncationWins,
      ohttpChunkedStreamDecrypts, brokenWordAead, runWith_norm, pmf_norm, PMF.map,
      Function.comp_def, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private noncomputable def brokenChunkTruncWordAdv :
    FunctionOracleComp Unit (Option (List (List Bool))) := do
  let _ ← ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨[false], false⟩)
  let _ ← ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨[true], true⟩)
  return some [[false]]

private theorem negative_witness_ohttpChunkedTruncationGame :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncWordAdv)) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedTruncationGame brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncWordAdv) = PMF.pure true := by
    have hdec₀ : decodeOHTTPChunkEncQuery [true, false, false, false] =
        some ⟨[false], false⟩ :=
      (decodeOHTTPChunkEncQuery_eq_some_iff _ _).mpr rfl
    have hdec₁ : decodeOHTTPChunkEncQuery [true, true, false, true] =
        some ⟨[true], true⟩ :=
      (decodeOHTTPChunkEncQuery_eq_some_iff _ _).mpr rfl
    simp only [ohttpChunkedTruncationGame, ohttpChunkedTruncationExperiment, testSample1,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    simp [brokenChunkTruncWordAdv, ohttpChunkEncCodec, OracleCodec.adapt,
      OracleCodec.functionOracle, hdec₀, hdec₁, ohttpChunkedEncOracle, ohttpChunkedTruncationWins,
      ohttpChunkedStreamDecrypts, brokenWordAead, runWith_norm, pmf_norm, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

/-! ### 5. Soundness & Boundary Witnesses (Missing-`enc`, Selective Model, Uniform PPT, Chunked) -/

/- Boundary/negative witness for `ohttpBindingNoEncInSaltExperiment`:
(0) a key-authenticating word AEAD (`encrypt k m = k ++ m`) is `Correct`;
(1) wrong-length `enc` and `rn` oracle queries are rejected with `[]`;
(2) wrong-length candidate forgeries are rejected with exact probability `0`;
(3) under the ciphertext-binding KEM `toyWordKEM` (`decaps` returns distinct shared secrets on
distinct 2-bit ciphertexts) with that key-authenticating AEAD, `ohttpCrossRequestSpliceAdv` fails
with exact probability `0`. -/
private example :
    let keyTaggedWordAead :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k m _ _ => k ++ m
        decrypt := fun k c _ _ =>
          if c.take k.length == k then some (c.drop k.length) else none }
    keyTaggedWordAead.Correct ∧
    ohttpBindingCrossOracleNoEncInSalt toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
      keyTaggedWordAead 2 1 (fun _ => true) [false] [] [false, false]
      ((), encOHTTPBindingQuery ⟨[true, false, false], [true], [true]⟩) = [] ∧
    ohttpBindingCrossOracleNoEncInSalt toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
      keyTaggedWordAead 2 1 (fun _ => true) [false] [] [false, false]
      ((), encOHTTPBindingQuery ⟨[true, false], [true, false], [true]⟩) = [] ∧
    Game.succProbability (ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
        brokenWordAead testSample1 2 1 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨true :: inp.rnStar, inp.ctHonest⟩)))) = 0 ∧
    Game.succProbability (ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
        keyTaggedWordAead testSample1 2 1 (fun _ => true) [] [false]
        (ohttpCrossRequestSpliceAdv [true]))) = 0 := by
  intro keyTaggedWordAead
  refine ⟨fun k m _ _ => by simp [keyTaggedWordAead], by decide, by decide, ?_, ?_⟩
  · have hEval : ProbComp.eval
        (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
          brokenWordAead testSample1 2 1 (fun _ => true) [] [false]
          (fun inp => pure (some ⟨true :: inp.rnStar, inp.ctHonest⟩))) = PMF.pure false := by
      simp only [ohttpBindingNoEncInSaltExperiment, toyWordKEM, testSample1, runWith_norm, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
      simp [runWith_norm, pmf_norm]
    rw [hEval]
    simp [Game.succProbability]
  · have hEval : ProbComp.eval
        (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
          keyTaggedWordAead testSample1 2 1 (fun _ => true) [] [false]
          (ohttpCrossRequestSpliceAdv [true])) = PMF.pure false := by
      simp only [ohttpBindingNoEncInSaltExperiment, ohttpCrossRequestSpliceAdv,
        ohttpBindingCrossOracleNoEncInSalt, decOHTTPBindingQuery.decode_enc, toyWordKEM,
        testSample1, runWith_norm, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc => ?_
      have hlen : c.length = 2 :=
        BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
      match c, hlen with
      | [a, b], _ =>
        have hlenFlip : ((flipHeadBit [a, b]).length == 2) = true := by
          cases a <;> cases b <;> decide
        have hneFlip : (flipHeadBit [a, b] != [a, b]) = true := by
          cases a <;> cases b <;> decide
        have hrnFlip : ((flipHeadBit [false]).length == 1) = true := by decide
        simp only [hlenFlip, hneFlip, hrnFlip, Bool.and_self, ↓reduceIte,
          (Decoder.option Decoder.bits).decode_enc, runWith_norm, pmf_norm]
        cases a <;> cases b <;> simp [flipHeadBit, keyTaggedWordAead]
    rw [hEval]
    simp [Game.succProbability]

/- Boundary witness for the selective, no-`ctReq` scope of
`ohttpSelectiveSharedExpBindingExperiment`: wrapping any correct AEAD `E` (including an
authenticating one) to prepend the 1-bit request nonce preserves `Correct` yet leaks `expSec`
through `ctReq` whenever `reqKs` shares `expSec` as request nonce, letting a relay observing `ctReq`
forge a distinct ciphertext decrypting to `some [true]`. -/
private example
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hE : E.Correct) :
    let noncePrefixAead :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k m ad n => n.take 1 ++ E.encrypt k m ad n
        decrypt := fun k c ad n =>
          let p := n.take 1
          if c.take p.length == p then E.decrypt k (c.drop p.length) ad n else none }
    noncePrefixAead.Correct ∧
    ∀ (ss rnStar : List Bool),
      let expSec := [ss.headD false]
      let rkn := ([false], expSec)
      let ctReq := noncePrefixAead.encrypt rkn.1 [false] [] rkn.2
      let ctHonest := noncePrefixAead.encrypt expSec [false] [] rnStar
      let ctEvil := noncePrefixAead.encrypt (ctReq.take 1) [true] [] rnStar
      ctEvil ≠ ctHonest ∧ noncePrefixAead.decrypt expSec ctEvil [] rnStar = some [true] := by
  intro noncePrefixAead
  have hCorr : noncePrefixAead.Correct := fun k m ad n => by
    simp [noncePrefixAead, hE k m ad n]
  refine ⟨hCorr, fun ss rnStar => ?_⟩
  have hTake : (noncePrefixAead.encrypt [false] [false] [] [ss.headD false]).take 1 =
      [ss.headD false] := by
    simp [noncePrefixAead]
  have hEvil : noncePrefixAead.decrypt [ss.headD false]
      (noncePrefixAead.encrypt
        ((noncePrefixAead.encrypt [false] [false] [] [ss.headD false]).take 1) [true] [] rnStar)
      [] rnStar = some [true] := by
    rw [hTake]
    exact hCorr _ _ _ _
  have hHon : noncePrefixAead.decrypt [ss.headD false]
      (noncePrefixAead.encrypt [ss.headD false] [false] [] rnStar) [] rnStar = some [false] :=
    hCorr _ _ _ _
  refine ⟨fun h => ?_, hEvil⟩
  have hEq : some [true] = some [false] :=
    hEvil.symm.trans
      ((congrArg (noncePrefixAead.decrypt [ss.headD false] · [] rnStar) h).trans hHon)
  simp at hEq

/-- Uniform `n`-indexed word KEM sampling `n`-bit ciphertexts and shared secrets. -/
private noncomputable def uniformWordKEM (n : ℕ) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := pure (List.replicate n false, List.replicate n false)
  encaps _ := do
    let c ← BitString.sampleList n
    return (c, c)
  decaps _ c := if c.length == n then some c else none

/-- Non-trivial `n`-indexed Relay adversary reading unary `n` and `pk` to output `n`-bit
challenge plaintexts and inspect the response ciphertext. -/
private noncomputable def uniformRelayAdv (n : ℕ) : OHTTPRelayAdv where
  choose pk := pure ⟨List.replicate n false, List.replicate n true,
    List.replicate n false, List.replicate n true, pk, [], []⟩
  guess ch := pure (ch.ctResp.headD false)

/-- Non-trivial `n`-indexed two-client Relay Unlinkability adversary reading unary `n` and `pk`. -/
private noncomputable def uniformUnlinkAdv (n : ℕ) : OHTTPRelayUnlinkAdv where
  choose pk := pure ⟨List.replicate n false, List.replicate n true,
    List.replicate n false, List.replicate n true, pk, [], []⟩
  guess ch := pure (ch.session₀.ctResp.headD false)

private theorem uniformWordKEM_and_toyAead_ppt :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => (uniformWordKEM n).keyGen) ∧
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (uniformWordKEM p.1).encaps p.2) ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (uniformWordKEM p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) ∧
    ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        toyWordAead.encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits ∧
    ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        toyWordAead.decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits) := by
  have hZipXor : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.zipWith Bool.xor p.1 p.2)
      (encProd encBits encBits) encBits := by realize_ppt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold uniformWordKEM; realize_ppt
  · unfold uniformWordKEM; realize_ppt
  · unfold uniformWordKEM; realize_ppt
  · unfold toyWordAead; realize_ppt
  · unfold toyWordAead; realize_ppt

private theorem uniformRelayAndUnlinkAdv_ppt :
    IsOraclePPT encOHTTPRelayChoice (fun n pk => (uniformRelayAdv n).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (uniformRelayAdv p.1).guess p.2) ∧
    IsOraclePPT encOHTTPRelayUnlinkChoice (fun n pk => (uniformUnlinkAdv n).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (uniformUnlinkAdv p.1).guess p.2) ∧
    IsPPTOn encUnary encBits (fun n => BitString.sampleList n) ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (fun n => (fun k => (k, k)) <$> BitString.sampleList n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold uniformRelayAdv; realize_ppt
  · unfold uniformRelayAdv; realize_ppt
  · unfold uniformUnlinkAdv; realize_ppt
  · unfold uniformUnlinkAdv; realize_ppt
  · realize_ppt
  · realize_ppt

/- Positive witness instantiating the 3 modular `RelaySecurity` uniform `n`-indexed PPT
certificates on `uniformRelayAdv` (reading `1^n`) and directly discharging `NonceCipher.INDCPAAD`
with equal-length `valid` through `isOraclePPT_ohttpRelayToRespCpaRed`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hCPA : NonceCipher.INDCPAAD E (fun n => BitString.sampleList n)
      (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true)) :
    let validEq : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    IsOraclePPT encHPKEBaseChoice (fun n pk =>
      (ohttpRelayToHpkeBaseRed (E n) (BitString.sampleList n) (BitString.sampleList n)
        (BitString.sampleList n) validEq (uniformRelayAdv n)).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encTripleBits) encBool (fun p =>
      (ohttpRelayToHpkeBaseRed (E p.1) (BitString.sampleList p.1) (BitString.sampleList p.1)
        (BitString.sampleList p.1) validEq
        (uniformRelayAdv p.1)).guess p.2.1 p.2.2.1 p.2.2.2) ∧
    Negligible (fun n => Game.advantage
      (ProbComp.eval ((E n).cpaExperiment (BitString.sampleList n) validEq (fun _ => true)
        (adCPACodec.adapt (ohttpRelayToRespCpaRed (uniformWordKEM n) testReqKs (E n)
          (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0
          (uniformRelayAdv n))) false))
      (ProbComp.eval ((E n).cpaExperiment (BitString.sampleList n) validEq (fun _ => true)
        (adCPACodec.adapt (ohttpRelayToRespCpaRed (uniformWordKEM n) testReqKs (E n)
          (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0
          (uniformRelayAdv n))) true))) := by
  intro validEq
  obtain ⟨hKG, hEncaps, hDecaps, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨hChoose, hGuess, _, _, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validEq p.2.1 p.2.2)
      encValidPairInput encBool := by dsimp only [validEq]; realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isOraclePPT_ohttpRelayToHpkeBaseRed_choose E (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
      uniformRelayAdv hChoose
  · exact isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess E (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
      uniformRelayAdv hEnc hSRN hSRN hSRN hValid hGuess
  · exact hCPA (fun n _ => ohttpRelayToRespCpaRed (uniformWordKEM n) testReqKs (E n)
      (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0 (uniformRelayAdv n))
      (isOraclePPT_ohttpRelayToRespCpaRed uniformWordKEM (fun _ => testReqKs) E
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
        (fun _ => validEq) (fun _ => 0) uniformRelayAdv hKG hEncaps hDecaps (.const _) hEnc hDec
        hSRN hSRN hValid hValid (.const 0) hChoose hGuess)

/- Positive witness instantiating the 4 two-client unlinkability uniform `n`-indexed PPT
certificates in `RelaySecurity` on `uniformUnlinkAdv` (reading `1^n`). -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits) :
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₀ (uniformWordKEM n) testReqKs testExpKs testRespKdf (E n)
        (BitString.sampleList n) 0 (uniformUnlinkAdv n)).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool (fun p =>
      (ohttpRelayUnlinkRed₀ (uniformWordKEM p.1) testReqKs testExpKs testRespKdf (E p.1)
        (BitString.sampleList p.1) 0 (uniformUnlinkAdv p.1)).guess p.2) ∧
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₁ (uniformWordKEM n) testReqKs testExpKs testRespKdf (E n)
        (BitString.sampleList n) 0 (uniformUnlinkAdv n)).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool (fun p =>
      (ohttpRelayUnlinkRed₁ (uniformWordKEM p.1) testReqKs testExpKs testRespKdf (E p.1)
        (BitString.sampleList p.1) 0 (uniformUnlinkAdv p.1)).guess p.2) := by
  obtain ⟨_, hEncaps, _, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨_, _, hUChoose, hUGuess, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isOraclePPT_ohttpRelayUnlinkRed₀_choose uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) (fun _ => 0)
      uniformUnlinkAdv hUChoose
  · exact isOraclePPTOn_ohttpRelayUnlinkRed₀_guess uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) (fun _ => 0)
      uniformUnlinkAdv hEncaps (.const _) (.const _) (.const _) hEnc hSRN (.const 0) hUGuess
  · exact isOraclePPT_ohttpRelayUnlinkRed₁_choose uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) (fun _ => 0)
      uniformUnlinkAdv hUChoose
  · exact isOraclePPTOn_ohttpRelayUnlinkRed₁_guess uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) (fun _ => 0)
      uniformUnlinkAdv hEncaps (.const _) (.const _) (.const _) hEnc hSRN (.const 0) hUGuess

/- Positive witness instantiating the 3 KEM and KDF uniform `n`-indexed PPT certificates in
`RelayCoupled` on `uniformRelayAdv` (reading `1^n`) with equal-length `valid`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits)) :
    let validEq : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    let sRKN : ℕ → ProbComp (List Bool × List Bool) :=
      fun n => (fun k => (k, k)) <$> BitString.sampleList n
    IsOraclePPTOn (encProd encUnary encKEMChallengeBits) encBool (fun p =>
      ohttpRelayKemRed testReqKs testExpKs testRespKdf (E p.1) (BitString.sampleList p.1)
        validEq validEq p.1 (uniformRelayAdv p.1) p.2) ∧
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayHpkeKdfRed (uniformWordKEM n) testReqKs testRespKdf (E n) (BitString.sampleList n)
        validEq validEq (4 * n + 8) (uniformRelayAdv n)) ∧
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayRespKdfRed (uniformWordKEM n) testReqKs (sRKN n) (E n) (BitString.sampleList n)
        validEq validEq (4 * n + 8) (uniformRelayAdv n)) := by
  intro validEq sRKN
  obtain ⟨hKG, hEncaps, hDecaps, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨hChoose, hGuess, _, _, hSRN, hSRKN⟩ := uniformRelayAndUnlinkAdv_ppt
  have hCap4 : ComputableInPolyTime (fun n => 4 * n + 8) encUnary encUnary := by realize_ppt
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validEq p.2.1 p.2.2)
      encValidPairInput encBool := by dsimp only [validEq]; realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isOraclePPTOn_ohttpRelayKemRed (fun _ => testReqKs) (fun _ => testExpKs)
      (fun _ => testRespKdf) E (fun n => BitString.sampleList n) (fun _ => validEq)
      (fun _ => validEq) id uniformRelayAdv (.const _) (.const _) (.const _) hEnc hDec hSRN
      hValid hValid ComputableInPolyTime.id' hChoose hGuess
  · exact isOraclePPT_ohttpRelayHpkeKdfRed uniformWordKEM (fun _ => testReqKs)
      (fun _ => testRespKdf) E (fun n => BitString.sampleList n) (fun _ => validEq)
      (fun _ => validEq) (fun n => 4 * n + 8) uniformRelayAdv hKG hEncaps hDecaps (.const _)
      (.const _) hEnc hDec hSRN hValid hValid hCap4 hChoose hGuess
  · exact isOraclePPT_ohttpRelayRespKdfRed uniformWordKEM (fun _ => testReqKs) sRKN E
      (fun n => BitString.sampleList n) (fun _ => validEq) (fun _ => validEq)
      (fun n => 4 * n + 8) uniformRelayAdv hKG hEncaps hDecaps (.const _) hSRKN hEnc hDec hSRN
      hValid hValid hCap4 hChoose hGuess

/- Positive witness instantiating the 3 AEAD uniform `n`-indexed PPT certificates in `RelayCoupled`
on `uniformRelayAdv` (reading `1^n`) and directly discharging `NonceCipher.INDCPAAD` with
equal-length `valid` through `isOraclePPT_ohttpRelayRespCpaRed`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hCPA : NonceCipher.INDCPAAD E (fun n => BitString.sampleList n)
      (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true)) :
    let validEq : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    let sRKN : ℕ → ProbComp (List Bool × List Bool) :=
      fun n => (fun k => (k, k)) <$> BitString.sampleList n
    IsPPTOn encUnary encAEADChoice (fun n =>
      (ohttpRelayReqAeadRed (uniformWordKEM n) testReqKs (sRKN n) (E n) (BitString.sampleList n)
        (BitString.sampleList n) (BitString.sampleList n) validEq 0
        (uniformRelayAdv n)).choose) ∧
    IsOraclePPTOn Encryption.encGuessInput encBool (fun p =>
      (ohttpRelayReqAeadRed (uniformWordKEM p.1) testReqKs (sRKN p.1) (E p.1)
        (BitString.sampleList p.1) (BitString.sampleList p.1) (BitString.sampleList p.1)
        validEq 0 (uniformRelayAdv p.1)).guess p.2.1 p.2.2) ∧
    Negligible (fun n => Game.advantage
      (ProbComp.eval ((E n).cpaExperiment (BitString.sampleList n) validEq (fun _ => true)
        (adCPACodec.adapt (ohttpRelayRespCpaRed (uniformWordKEM n) testReqKs (sRKN n) (E n)
          (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0
          (uniformRelayAdv n))) false))
      (ProbComp.eval ((E n).cpaExperiment (BitString.sampleList n) validEq (fun _ => true)
        (adCPACodec.adapt (ohttpRelayRespCpaRed (uniformWordKEM n) testReqKs (sRKN n) (E n)
          (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0
          (uniformRelayAdv n))) true))) := by
  intro validEq sRKN
  obtain ⟨hKG, hEncaps, hDecaps, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨hChoose, hGuess, _, _, hSRN, hSRKN⟩ := uniformRelayAndUnlinkAdv_ppt
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validEq p.2.1 p.2.2)
      encValidPairInput encBool := by dsimp only [validEq]; realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isPPTOn_ohttpRelayReqAeadRed_choose uniformWordKEM (fun _ => testReqKs) sRKN E
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) (fun _ => validEq) (fun _ => 0) uniformRelayAdv hKG
      hEncaps hDecaps (.const _) hEnc hDec hSRN hSRN hSRN hValid hChoose
  · exact isOraclePPTOn_ohttpRelayReqAeadRed_guess uniformWordKEM (fun _ => testReqKs) sRKN E
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) (fun _ => validEq) (fun _ => 0) uniformRelayAdv hDecaps
      (.const _) hSRKN hDec (.const 0) hGuess
  · exact hCPA (fun n _ => ohttpRelayRespCpaRed (uniformWordKEM n) testReqKs (sRKN n) (E n)
      (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0 (uniformRelayAdv n))
      (isOraclePPT_ohttpRelayRespCpaRed uniformWordKEM (fun _ => testReqKs) sRKN E
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
        (fun _ => validEq) (fun _ => 0) uniformRelayAdv hKG hEncaps hDecaps (.const _) hSRKN hEnc
        hDec hSRN hSRN hValid hValid (.const 0) hChoose hGuess)

/-- Non-trivial `n`-indexed selective binding adversary reading unary `n` and `inp` to issue an
`n`-bit cross-request query and assemble a candidate forgery. -/
private noncomputable def uniformBindingAdv (n : ℕ) (inp : OHTTPBindingInput) :
    FunctionOracleComp Unit (Option OHTTPBindingForgery) := do
  let r ← List.take (n + 1) <$>
    ProbOracleComp.query ((), encOHTTPBindingQuery ⟨List.replicate n true, inp.rnStar, []⟩)
  return some ⟨inp.rnStar, r.tail⟩

private theorem uniformBindingAdv_ppt :
    IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => uniformBindingAdv p.1 p.2) := by
  unfold uniformBindingAdv; realize_ppt

/- Positive witness instantiating the 3 KEM and KDF uniform `n`-indexed PPT certificates in
`BindingCore` on `uniformBindingAdv` (reading `1^n`). -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits)) :
    IsPPTOn (encProd encUnary encKEMChallengeBits) encBool (fun p =>
      ohttpSelectiveBindingKemRed testExpKs testRespKdf (E p.1) (BitString.sampleList p.1)
        (fun _ => true) (List.replicate p.1 false) (List.replicate p.1 false)
        (uniformBindingAdv p.1) p.2) ∧
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingExpKdfRed (uniformWordKEM n) testRespKdf (E n) (BitString.sampleList n)
        (fun _ => true) (List.replicate n false) (List.replicate n false) (4 * n + 8)
        (uniformBindingAdv n)) ∧
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingRespKdfRed (uniformWordKEM n) (E n) (BitString.sampleList n)
        (fun _ => true) (List.replicate n false) (4 * n + 8) (uniformBindingAdv n)) := by
  obtain ⟨hKG, hEncaps, _, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨_, _, _, _, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  have hInfo : ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
    realize_ppt
  have hCap : ComputableInPolyTime (fun n => 4 * n + 8) encUnary encUnary := by realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isPPTOn_ohttpSelectiveBindingKemRed (fun _ => testExpKs) (fun _ => testRespKdf) E
      (fun n => BitString.sampleList n) (fun _ _ => true) (fun n => List.replicate n false)
      (fun n => List.replicate n false) uniformBindingAdv (.const _) (.const _) hEnc hDec hSRN
      (.const true) hInfo hInfo uniformBindingAdv_ppt
  · exact isOraclePPT_ohttpSelectiveBindingExpKdfRed uniformWordKEM (fun _ => testRespKdf) E
      (fun n => BitString.sampleList n) (fun _ _ => true) (fun n => List.replicate n false)
      (fun n => List.replicate n false) (fun n => 4 * n + 8) uniformBindingAdv hKG hEncaps
      (.const _) hEnc hDec hSRN (.const true) hInfo hInfo hCap uniformBindingAdv_ppt
  · exact isOraclePPT_ohttpSelectiveBindingRespKdfRed uniformWordKEM E
      (fun n => BitString.sampleList n) (fun _ _ => true) (fun n => List.replicate n false)
      (fun n => 4 * n + 8) uniformBindingAdv hKG hEncaps hEnc hDec hSRN (.const true) hInfo hCap
      uniformBindingAdv_ppt

/- Positive witness instantiating both `CiphertextIntegrity` uniform `n`-indexed PPT certificates
in `BindingCore` on `uniformBindingAdv` (reading `1^n`) and directly discharging
`NonceCipher.CiphertextIntegrity`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hCI : NonceCipher.CiphertextIntegrity E (fun n => BitString.sampleList n)
      (fun _ _ => true) (fun _ _ => true)) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).ciGame (BitString.sampleList n) (fun _ => true) (fun _ => true)
        (ohttpSelectiveBindingSameCiRed (uniformWordKEM n) (E n) (BitString.sampleList n)
          (BitString.sampleList n) (BitString.sampleList n) (fun _ => true) (List.replicate n false)
          n (uniformBindingAdv n))))) ∧
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).ciGame (BitString.sampleList n) (fun _ => true) (fun _ => true)
        (ohttpSelectiveBindingFreshCiRed (uniformWordKEM n) (E n) (BitString.sampleList n)
          (BitString.sampleList n) (BitString.sampleList n) (fun _ => true) (List.replicate n false)
          (uniformBindingAdv n))))) := by
  obtain ⟨hKG, hEncaps, _, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨_, _, _, _, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  have hInfo : ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
    realize_ppt
  refine ⟨?_, ?_⟩
  · exact hCI.negligible (fun n _ => ohttpSelectiveBindingSameCiRed (uniformWordKEM n) (E n)
      (BitString.sampleList n) (BitString.sampleList n) (BitString.sampleList n) (fun _ => true)
      (List.replicate n false) n (uniformBindingAdv n))
      (isOraclePPT_ohttpSelectiveBindingSameCiRed uniformWordKEM E (fun n => BitString.sampleList n)
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ _ => true)
        (fun n => List.replicate n false) id uniformBindingAdv hKG hEncaps hEnc hSRN hSRN hSRN
        (.const true) hInfo ComputableInPolyTime.id' uniformBindingAdv_ppt)
  · exact hCI.negligible (fun n _ => ohttpSelectiveBindingFreshCiRed (uniformWordKEM n) (E n)
      (BitString.sampleList n) (BitString.sampleList n) (BitString.sampleList n) (fun _ => true)
      (List.replicate n false) (uniformBindingAdv n))
      (isOraclePPT_ohttpSelectiveBindingFreshCiRed uniformWordKEM E
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
        (fun n => BitString.sampleList n) (fun _ _ => true) (fun n => List.replicate n false)
        uniformBindingAdv hKG hEncaps hEnc hSRN hSRN hSRN (.const true) hInfo
        uniformBindingAdv_ppt)

/- Boundary witness separating pointwise `IsOraclePPTOn encUnit` from uniform `IsOraclePPT` and
confirming that exponential padding schedules (`ctPad n = 2 ^ n`) fail the lifted
`ComputableInPolyTime · encUnary encUnary` premise. -/
private example :
    (∀ n : ℕ, IsOraclePPTOn (Operation := Unit) encUnit encBits
      fun _ => pure (List.replicate (2 ^ n) false)) ∧
    ¬ IsOraclePPTOn (Operation := Unit) encUnary encBits
      (fun n => pure (List.replicate (2 ^ n) false)) ∧
    ¬ IsOraclePPT (Operation := Unit) encBits
      (fun n _ => pure (List.replicate (2 ^ n) false)) ∧
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
  have hNotUnary : ¬ IsOraclePPTOn (Operation := Unit) encUnary encBits
      (fun n => pure (List.replicate (2 ^ n) false)) := by
    intro h
    obtain ⟨c, d, hlen⟩ := h.length_le
    have hpoly : PolynomiallyBounded (fun n => c * (n + 1) ^ d) :=
      polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpoly.eventually_lt_two_pow
    have hmem : (List.replicate (2 ^ N) false, ()) ∈
        (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s))
          (pure (List.replicate (2 ^ N) false) : FunctionOracleComp Unit (List Bool)) ()).support :=
      by simp [ProbOracleComp.runWith_pure]
    have hle := hlen N Unit (fun _ s => PMF.pure ([], s)) () () _ hmem
    simp only [encBits_apply, encUnary_apply, List.length_replicate] at hle
    exact not_lt_of_ge hle (hN N le_rfl)
  have hNotExp : ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
    intro h
    obtain ⟨b, hbPoly, hle⟩ := h.polyBounded
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbPoly.eventually_lt_two_pow
    exact not_lt_of_ge (by simpa [encUnary_apply] using hle N) (hN N le_rfl)
  exact ⟨fun n => (ComputableInPolyTime.const (List.replicate (2 ^ n) false)).isOraclePPTOn,
    hNotUnary, fun h => hNotUnary (h.on.preprocess (prepare := fun n => (n, [])) (by realize_ppt)),
    hNotExp⟩

/- Positive specialization witness for `ohttpChunked_singleStream_cpa_ci_of_aead` on an abstract
`AEAD` cipher family `E` with equal-length `valid`, `(n + 1)`-bit nonces, and `ctBound n m = m + n`,
discharging every non-assumption hypothesis simultaneously. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hCt : ∀ n, (E n).CiphertextLengthLE (BitString.sampleList n) (fun _ => true)
      (fun x => x.length == n + 1) (fun m => m + n))
    (hAEAD : NonceCipher.AEAD E (fun n => BitString.sampleList n)
      (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true)
      (fun n x => x.length == n + 1)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (BitString.sampleList n) (n + 1)
          (fun m₀ m₁ => m₀.length == m₁.length) (A n []) false))
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (BitString.sampleList n) (n + 1)
          (fun m₀ m₁ => m₀.length == m₁.length) (A n []) true))
      (IsOraclePPT encBool) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedCIGame (E n) (BitString.sampleList n) (n + 1) (fun _ => true)
            (A n []))))) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedTruncationGame (E n) (BitString.sampleList n) (n + 1) (fun _ => true)
            (A n []))))) :=
  ohttpChunked_singleStream_cpa_ci_of_aead (ctBound := fun n m => m + n)
    (by realize_ppt) (by realize_ppt) (.const true) (by realize_ppt)
    (fun _ _ hx => by simp [hx]) (fun _ _ _ _ => ⟨rfl, rfl⟩) hCt hAEAD

/- Boundary witness (1) for the finalized-stream scope of
`ohttpChunked_singleStream_cpa_ci_of_aead`: modifying any correct AEAD `E` to accept arbitrary
ciphertexts whenever `ad = []` preserves `Correct` and leaves `ohttpChunkedCIGame` identically
distributed at `nonceLen = 0` for every `sampleKey`, `validMsg`, and adversary `A` (since every
admissible stream has length `1` and uses `chunkAADWord true`), while an online non-final receiver
(`ad = chunkAADWord false = []`) accepts every arbitrary ciphertext. -/
private example
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hE : E.Correct) :
    let nonFinalOpenAead :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := E.encrypt
        decrypt := fun k c ad n =>
          match E.decrypt k c ad n with
          | some m => some m
          | none => if ad == [] then some c else none }
    nonFinalOpenAead.Correct ∧
    (∀ sampleKey validMsg A,
      ohttpChunkedCIGame nonFinalOpenAead sampleKey 0 validMsg A =
        ohttpChunkedCIGame E sampleKey 0 validMsg A) ∧
    ∀ k c n, (nonFinalOpenAead.decrypt k c (chunkAADWord false) n).isSome = true := by
  intro nonFinalOpenAead
  refine ⟨fun k m ad n => by simp [nonFinalOpenAead, hE k m ad n], ?_, fun k c n => ?_⟩
  · intro sampleKey validMsg A
    have hfin : (bytesToBitsBE chunkFinalAAD == []) = false := by decide
    have hWins : ∀ k bn opt st,
        ohttpChunkedCIWins nonFinalOpenAead 0 k bn opt st =
          ohttpChunkedCIWins E 0 k bn opt st := by
      intro k bn opt st
      cases opt with
      | none => rfl
      | some cts =>
        cases cts with
        | nil => rfl
        | cons ct rest =>
          cases rest with
          | nil =>
            simp only [ohttpChunkedCIWins, ohttpChunkedStreamDecrypts, nonFinalOpenAead,
              chunkAADWord, List.length_singleton, List.zipIdx_cons, List.zipIdx_nil,
              List.all_cons, List.all_nil, Bool.and_true, Nat.reduceAdd, beq_self_eq_true,
              ↓reduceIte, hfin]
            cases E.decrypt k ct (bytesToBitsBE chunkFinalAAD) (chunkNonceWord 0 bn 0) <;> rfl
          | cons ct₂ rest' =>
            simp [ohttpChunkedCIWins]
    have hEncEq (k bn : List Bool) :
        ohttpChunkedEncOracle nonFinalOpenAead 0 validMsg k bn =
          ohttpChunkedEncOracle E 0 validMsg k bn := by
      funext q st
      rfl
    simp only [ohttpChunkedCIGame, ohttpChunkedCIExperiment, hEncEq, hWins]
  · cases h : E.decrypt k c [] n <;> simp [nonFinalOpenAead, chunkAADWord, h]

/- Boundary witness (2) for the LR-IND-CPA (not `IND$`) scope of
`ohttpChunked_singleStream_cpa_ci_of_aead`: prepending a constant `false` bit to any cipher family
`E` preserves both `Correct` and `NonceCipher.INDCPAAD` while separating every ciphertext from
uniform random bits (`head? = some false`). -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    (hE : ∀ n, (E n).Correct)
    (hCPA : NonceCipher.INDCPAAD E sampleKey valid validNonce) :
    let falsePrefixAead (n : ℕ) :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k m ad nonce => false :: (E n).encrypt k m ad nonce
        decrypt := fun k c ad nonce => match c with
          | false :: rest => (E n).decrypt k rest ad nonce
          | _ => none }
    (∀ n, (falsePrefixAead n).Correct) ∧
    NonceCipher.INDCPAAD falsePrefixAead sampleKey valid validNonce ∧
    ∀ n k m ad nonce, ((falsePrefixAead n).encrypt k m ad nonce).head? = some false := by
  intro falsePrefixAead
  refine ⟨fun n k m ad nonce => by simp [falsePrefixAead, hE n k m ad nonce], ?_,
    fun _ _ _ _ _ => rfl⟩
  intro W hW
  obtain ⟨_, _, _, machine, c, d, hrealize⟩ := hW.on.exists_halting_polyClock
  let fuel (p : ℕ × List Bool) : ℕ := c * ((encProd encUnary encBits p).length + 1) ^ d
  have hfuel : ComputableInPolyTime fuel (encProd encUnary encBits) encUnary := by
    realize_ppt [fuel]
  let prefixReply (r : List Bool) := if r.headD false then true :: false :: r.tail else r
  let capped (p : ℕ × List Bool) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
    prefixReply <$> (List.take (fuel p) <$> ProbOracleComp.query ((), req.2))
  let W' n x := ProbOracleComp.simulate (capped (n, x)) (W n x)
  have hW' : IsOraclePPT encBool W' :=
    (hW.isOraclePPTOn_simulate (input := encProd encUnary encBits) (operationEncoding := encUnit)
      (handler := capped) .id' (by
        realize_ppt [encStatelessHandlerCall, capped, prefixReply])).isOraclePPT
  have hTake (T : ℕ) (r : List Bool) :
      (prefixReply (r.take T)).take T = (prefixReply r).take T := by
    rcases r with _ | ⟨_ | _, tl⟩ <;> rcases T with _ | _ | T <;> simp [prefixReply, List.take_take]
  have hDecBool : ∀ g : Bool, (encBool g == encBool true) = g := by decide
  have hEq (n : ℕ) (b : Bool) :
      ProbComp.eval ((falsePrefixAead n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (adCPACodec.adapt (W n [])) b) =
      ProbComp.eval ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (adCPACodec.adapt (W' n [])) b) := by
    simp only [NonceCipher.cpaExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, adCPACodec.runWith_adapt]
    congr 1
    funext k
    let oE := adCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF) fun q s =>
      ProbComp.eval ((E n).cpaOracle (valid n) (validNonce n) k b q s)
    let oF := adCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF) fun q s =>
      ProbComp.eval ((falsePrefixAead n).cpaOracle (valid n) (validNonce n) k b q s)
    have hoF (req : Unit × List Bool) (s : Bool × List (List Bool)) :
        oF req s = (oE req s).map (fun p => (prefixReply p.1, p.2)) := by
      rcases s with ⟨ok, seen⟩
      simp only [oF, oE, OracleCodec.functionOracle]
      cases hdec : adCPACodec.decodeQuery req with
      | none => simp [prefixReply, Pure.pure, StateT.pure, PMF.map]
      | some q =>
        dsimp only [Functor.map, StateT.map, NonceCipher.cpaOracle, falsePrefixAead]
        split_ifs <;> simp [adCPACodec, encSilentOption, prefixReply, PMF.map]
    have hMapEq : (ProbOracleComp.runWith oF (W n []) (true, [])).map (Prod.map encBool id) =
        (ProbOracleComp.runWith oE (W' n []) (true, [])).map (Prod.map encBool id) := by
      rw [show W' n [] = ProbOracleComp.simulate (capped (n, [])) (W n []) from rfl,
        ProbOracleComp.runWith_simulate, (hrealize (n, []) _ oF _).1, (hrealize (n, []) _ _ _).1]
      rw [Turing.MultiTapePTM.runOracle_eq_simulate_take machine (fuel (n, [])),
        ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
      congr 1
      funext ⟨⟨⟩, req⟩ s
      simp only [capped, runWith_norm, pmf_norm, hoF, Prod.map, id_eq, hTake]
    have hRes := congrArg (PMF.map fun p : List Bool × (Bool × List (List Bool)) =>
      p.2.1 && (p.1 == encBool true)) hMapEq
    rw [PMF.map_comp, PMF.map_comp] at hRes
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, hDecBool,
      ← PMF.bind_pure_comp] using hRes
  simpa only [hEq] using hCPA W' hW'

end CslibFrontierTests.Crypto.OHTTP
