/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SSH.ChaCha20Poly1305

/-!
# Kernel-verified OpenSSH `chacha20-poly1305@openssh.com` test vectors

Pure-kernel (`decide` / `decide +kernel`, default heartbeats) test vector suite exercising the
canonical OpenSSH length-hiding AEAD definitions in
`CslibFrontier.Crypto.Protocols.SSH.ChaCha20Poly1305` directly with zero local redefinitions.

## Vector provenance

OpenSSH's `PROTOCOL.chacha20poly1305` specification does not publish a standalone hex test-vector
table. All vectors below are **`PROTOCOL.chacha20poly1305` spec-derived test cases** constructed
from canonical RFC 8439 [RFC8439] key material (`K_2` = RFC 8439 Section 2.8.2 key `0x80..0x9f`,
`K_1` = RFC 8439 Section 2.3.2 key `0x00..0x1f`) and independently cross-checked against both a
standalone Python RFC 8439 ChaCha20/Poly1305 reference implementation and OpenSSL
(`cryptography.hazmat` ChaCha20 and Poly1305) before kernel verification in Lean.

## Relationship to existing tests on `main`

This suite complements `CslibFrontierTests.Crypto.SSHPQStrictKEX` (which tests a synthetic linear
key `(i * 3 + 7) % 256` on a single 12-byte `SSH_MSG_EXT_INFO` packet at `seqno = 3` using
`.isSome`/`.isNone` acceptance/rejection checks alongside Strict KEX and PQ hybrid KEX witnesses)
with zero duplication: it uses canonical RFC 8439 key material across five distinct packet shapes
(0-byte empty payload, 16-byte `SSH_MSG_SERVICE_REQUEST`, 72-byte multi-block payload crossing
ChaCha20 counter `1 → 2`, multi-byte `seqno = 0x01020304`, and 64-bit carry `seqno = 2 ^ 32`),
verifies exact `= some pt` / `= none` recovery and `sshChaChaNonceCipher` byte equality, and adds
swapped `K_1`/`K_2` key rejection plus second-block (byte `64`) tamper rejection. Universal laws
(`splitOpenSSHKey_join`, `joinOpenSSHKey_split`, `initState_seqnoToNonce12_w13`,
`seqnoToNonce12_injective_lt`, `sshChaChaOpen_seal`, `sshChaChaOpen_eq_none_of_tag_ne`,
`correct_sshChaChaNonceCipher`, `tidy_sshChaChaNonceCipher`) live in
`CslibFrontier.Crypto.Protocols.SSH.ChaCha20Poly1305` and are not re-wrapped here.

## Coverage

1. **Key splitting & 64-bit big-endian sequence-number nonces:** exact `splitOpenSSHKey` /
   `joinOpenSSHKey` byte layouts (`K_2 = key[0..31]`, `K_1 = key[32..63]`), `seqnoToNonce12`
   across `seqno ∈ {0, 1, 7, 0x01020304, 2 ^ 32}` (exercising the 64-bit carry into byte `7`), and
   `ChaCha20.initState` `(w14, w15)` little-endian word placement.
2. **Per-packet Poly1305 OTK, length encryption, sealing & authenticated opening:**
   * **Packet 1 (`seqno = 0`, empty payload):** `sshChaChaPolyKey`, `sshChaChaEncryptLength`,
     `sshChaChaSeal`, and `sshChaChaOpen`.
   * **Packet 2 (`seqno = 1`, 16-byte RFC 4253 binary packet):** constructed via
     `OpenSSHPacketPlaintext.ofBinaryPacket` with `BinaryPacket.valid 8 false = true`, exercising
     exact `sshChaChaPolyKey`, `sshChaChaEncryptLength` encrypt/decrypt, whole-struct
     `sshChaChaSeal` / `sshChaChaNonceCipher.encrypt`, and exact `sshChaChaOpen` /
     `sshChaChaNonceCipher.decrypt` recovery.
   * **Packet 3 (`seqno = 7`, 72-byte multi-block payload crossing ChaCha20 counter `1 → 2`):**
     exercises multi-block stream encryption (including direct counter-`2` check on bytes `64..71`)
     and multi-block Poly1305 authentication over `encLength ‖ encPayload`.
   * **Packets 4 & 5 (`seqno = 0x01020304` and `seqno = 2 ^ 32`):** multi-byte big-endian and
     64-bit carry sequence-number packets.
3. **Tamper & key-separation rejection suite:** 1-bit flip in `encLength`, 1-bit flip in
   `encPayload` (including byte `64` in the second ChaCha20 block of Packet 3), 1-bit flip in
   `tag`, wrong `seqno` (`seqno + 1`), and swapped `K_1`/`K_2` keys all return `none` under
   `sshChaChaOpen`.
4. **Length-coupling & anti-smuggling regression suite:** authentic-tag frames with desynchronized
   `0`-length or `(2 ^ 32 - 1)`-length headers, authentic-tag single-`seqno` frames smuggling a
   second valid RFC 4253 `BinaryPacket`, and `2 ^ 32`-byte `ofBinaryPacket` overflow packets are
   all rejected with `none`, while accepted packets decode with zero trailing bytes.
-/

-- This test module verifies the exported OpenSSH ChaCha20-Poly1305 API and exports no fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.OpenSshChaCha20Poly1305

open Cslib.Crypto Cslib.Crypto.ChaCha20 Cslib.Crypto.Poly1305 Cslib.Crypto.ChaCha20Poly1305
open Cslib.Crypto.Protocols.SSH

/-! ### Helper utilities for fixed-byte fixtures and single-bit tampering -/

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

private def flipBit0Byte (b : Byte) : Byte :=
  ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩

private def flipFixedByteAt {n : ℕ} (idx : ℕ) (bs : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = idx then flipBit0Byte (bs i) else bs i

private def flipListByteAt : ℕ → List Byte → List Byte
  | _, [] => []
  | 0, b :: bs => flipBit0Byte b :: bs
  | n + 1, b :: bs => b :: flipListByteAt n bs

/-- Factor `sshChaChaPolyKey` through a single `chacha20Block` kernel evaluation rather than
recomputing the 64-byte ChaCha20 block per output index. -/
private theorem sshChaChaPolyKey_eq_of_block (key : OpenSSHChaChaKey) (seqno : ℕ)
    (expected : List Byte)
    (hblock : (chacha20Block key.kMain 0 (seqnoToNonce12 seqno)).take 32 = expected) :
    sshChaChaPolyKey key seqno = ofBytes expected := by
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) hblock
  simpa only [sshChaChaPolyKey, poly1305KeyGen, ofBytes, List.getD_eq_getElem?_getD,
    List.getElem?_take, i.isLt, ↓reduceIte] using hi

/-- Helper equating two `FixedBytes n` values from equality of their `.toList` views. -/
private theorem fixedBytes_eq_of_toList {n : ℕ} {a b : FixedBytes n}
    (h : a.toList = b.toList) : a = b := by
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) h
  simpa only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] using hi

/-- Helper equating `sshChaChaSeal` to a concrete `OpenSSHPacketCiphertext` from pre-verified
encrypted length, encrypted payload, and tag byte lists. -/
private theorem sshChaChaSeal_eq_of_parts (key : OpenSSHChaChaKey) (seqno : ℕ)
    (pt : OpenSSHPacketPlaintext) (ct : OpenSSHPacketCiphertext)
    (hlen : (sshChaChaEncryptLength key seqno pt.lengthField).toList = ct.encLength.toList)
    (hpay : chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) pt.payload = ct.encPayload)
    (htag : (sshChaChaSeal key seqno pt).tag.toList = ct.tag.toList) :
    sshChaChaSeal key seqno pt = ct :=
  OpenSSHPacketCiphertext.ext (fixedBytes_eq_of_toList hlen) hpay (fixedBytes_eq_of_toList htag)

/-- Helper proving `sshChaChaOpen` returns `some pt` from pre-verified OTK, tag verification,
length decryption, and payload decryption. -/
private theorem sshChaChaOpen_eq_some_of_parts (key : OpenSSHChaChaKey) (seqno : ℕ)
    (ct : OpenSSHPacketCiphertext) (pt : OpenSSHPacketPlaintext) (otk : FixedBytes 32)
    (hotk : sshChaChaPolyKey key seqno = otk)
    (hver : poly1305Verify otk (ct.encLength.toList ++ ct.encPayload) ct.tag = true)
    (hlen : (sshChaChaEncryptLength key seqno ct.encLength).toList = pt.lengthField.toList)
    (hpay : chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) ct.encPayload = pt.payload) :
    sshChaChaOpen key seqno ct = some pt := by
  have hlenEq :
      os2ip (sshChaChaEncryptLength key seqno ct.encLength).toList = ct.encPayload.length := by
    rw [hlen, pt.length_eq, ← hpay, length_chacha20Encrypt]
  simp only [sshChaChaOpen, hotk, hver, ↓reduceIte, hlenEq, ↓reduceDIte, hpay]
  exact congrArg some (OpenSSHPacketPlaintext.ext (fixedBytes_eq_of_toList hlen) rfl)

/-- Helper proving `sshChaChaOpen` returns `none` from pre-verified OTK and failed Poly1305 tag
verification. -/
private theorem sshChaChaOpen_eq_none_of_verify_false (key : OpenSSHChaChaKey) (seqno : ℕ)
    (ct : OpenSSHPacketCiphertext) (otk : FixedBytes 32)
    (hotk : sshChaChaPolyKey key seqno = otk)
    (hver : poly1305Verify otk (ct.encLength.toList ++ ct.encPayload) ct.tag = false) :
    sshChaChaOpen key seqno ct = none := by
  simp only [sshChaChaOpen, hotk, hver, Bool.false_eq_true, ↓reduceIte]

/-! ### 1. Canonical 64-byte OpenSSH key (`K_2 ‖ K_1`) and sequence-number nonces -/

/-- Canonical 64-byte SSH symmetric key material: `K_2` (`kMain`, bytes `0..31`) is RFC 8439
Section 2.8.2's key `0x80..0x9f`, and `K_1` (`kHeader`, bytes `32..63`) is RFC 8439 Section 2.3.2's
key `0x00..0x1f`. -/
private def canonicalKey64 : FixedBytes 64 :=
  ofBytes (byteRange 0x80 32 ++ byteRange 0x00 32)

private def canonicalKey : OpenSSHChaChaKey :=
  splitOpenSSHKey canonicalKey64

/-- Key with `K_1` and `K_2` swapped (`kMain ↔ kHeader`) for key-separation rejection checks. -/
private def swappedKey : OpenSSHChaChaKey :=
  { kMain := canonicalKey.kHeader, kHeader := canonicalKey.kMain }

/-- `PROTOCOL.chacha20poly1305` key schedule check: `splitOpenSSHKey` places bytes `0..31` into
`kMain` (`K_2`) and bytes `32..63` into `kHeader` (`K_1`), and `joinOpenSSHKey` reassembles the
exact 64-byte key material. -/
theorem openssh_key_split_and_join_vector :
    canonicalKey.kMain.toList = byteRange 0x80 32 ∧
    canonicalKey.kHeader.toList = byteRange 0x00 32 ∧
    (joinOpenSSHKey canonicalKey).toList = canonicalKey64.toList := by
  decide

/-- `PROTOCOL.chacha20poly1305` sequence-number nonce encoding (`seqnoToNonce12`) across `0`, `1`,
`7`, `0x01020304`, and `2 ^ 32` (exercising the 64-bit carry into byte `7`), plus `ChaCha20`
initial state `(w14, w15)` little-endian word placement. -/
theorem openssh_seqnoToNonce12_vectors :
    (seqnoToNonce12 0).toList =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ∧
    (seqnoToNonce12 1).toList =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01] ∧
    (seqnoToNonce12 7).toList =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07] ∧
    (seqnoToNonce12 0x01020304).toList =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04] ∧
    (seqnoToNonce12 (2 ^ 32)).toList =
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00] ∧
    (initState canonicalKey.kMain 1 (seqnoToNonce12 0x01020304)).w14 = 0 ∧
    (initState canonicalKey.kMain 1 (seqnoToNonce12 0x01020304)).w15 = 0x04030201 ∧
    (initState canonicalKey.kMain 1 (seqnoToNonce12 (2 ^ 32))).w14 = 0x01000000 ∧
    (initState canonicalKey.kMain 1 (seqnoToNonce12 (2 ^ 32))).w15 = 0 := by
  decide

/-! ### 2. Packet 1 (`seqno = 0`, empty payload — `PROTOCOL.chacha20poly1305` spec-derived) -/

private def pkt1Plaintext : OpenSSHPacketPlaintext :=
  { lengthField := ofBytes [0x00, 0x00, 0x00, 0x00], payload := [], length_eq := by decide }

private def pkt1OtkExpected : List Byte :=
  [0xf4, 0xfa, 0x2f, 0xcd, 0xf7, 0x2b, 0x1e, 0xde, 0xcd, 0x98, 0xae, 0xb7,
   0x63, 0x7c, 0xaf, 0xfb, 0x89, 0xeb, 0x57, 0xe2, 0xb2, 0xbf, 0x2d, 0x06,
   0xeb, 0xab, 0xc0, 0xe5, 0x8a, 0xb9, 0x1e, 0x46]

private def pkt1EncLenExpected : List Byte := [0x39, 0xfd, 0x2b, 0x7d]

private def pkt1TagExpected : List Byte :=
  [0x85, 0xa9, 0xc5, 0x9d, 0x9e, 0x59, 0xf4, 0x95,
   0xc9, 0xa1, 0xeb, 0x83, 0x3f, 0x76, 0xac, 0x1d]

private def pkt1Ciphertext : OpenSSHPacketCiphertext :=
  { encLength := ofBytes pkt1EncLenExpected
    encPayload := []
    tag := ofBytes pkt1TagExpected }

/-- Packet 1 (`seqno = 0`, spec-derived): exact 32-byte Poly1305 one-time key `sshChaChaPolyKey`.
-/
theorem openssh_pkt1_polyKey_seq0 :
    sshChaChaPolyKey canonicalKey 0 = ofBytes pkt1OtkExpected :=
  sshChaChaPolyKey_eq_of_block canonicalKey 0 pkt1OtkExpected (by decide +kernel)

/-- Packet 1 (`seqno = 0`, empty payload, spec-derived): exact encrypted length, empty encrypted
payload, 16-byte Poly1305 tag, whole-struct `sshChaChaSeal`, and authenticated `sshChaChaOpen`
recovery. -/
theorem openssh_pkt1_empty_seal_and_open :
    (sshChaChaEncryptLength canonicalKey 0 pkt1Plaintext.lengthField).toList =
      pkt1EncLenExpected ∧
    sshChaChaSeal canonicalKey 0 pkt1Plaintext = pkt1Ciphertext ∧
    sshChaChaOpen canonicalKey 0 pkt1Ciphertext = some pkt1Plaintext := by
  have hlen : (sshChaChaEncryptLength canonicalKey 0 pkt1Plaintext.lengthField).toList =
      pkt1EncLenExpected := by
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  have hpay : chacha20Encrypt canonicalKey.kMain 1 (seqnoToNonce12 0) pkt1Plaintext.payload = [] :=
    by decide
  have htag : (sshChaChaSeal canonicalKey 0 pkt1Plaintext).tag.toList = pkt1TagExpected := by
    simp only [sshChaChaSeal, hlen, hpay, openssh_pkt1_polyKey_seq0]
    decide +kernel
  have hseal : sshChaChaSeal canonicalKey 0 pkt1Plaintext = pkt1Ciphertext :=
    sshChaChaSeal_eq_of_parts canonicalKey 0 pkt1Plaintext pkt1Ciphertext
      (hlen.trans (by decide : pkt1EncLenExpected = pkt1Ciphertext.encLength.toList))
      hpay (htag.trans (by decide : pkt1TagExpected = pkt1Ciphertext.tag.toList))
  have hopen : sshChaChaOpen canonicalKey 0 pkt1Ciphertext = some pkt1Plaintext := by
    refine sshChaChaOpen_eq_some_of_parts canonicalKey 0 pkt1Ciphertext pkt1Plaintext
      (ofBytes pkt1OtkExpected) openssh_pkt1_polyKey_seq0 (by decide +kernel) ?_ (by decide)
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  exact ⟨hlen, hseal, hopen⟩

/-! ### 3. Packet 2 (`seqno = 1`, 16-byte SSH binary packet — spec-derived) -/

/-- RFC 4253 binary packet with 9-byte `SSH_MSG_SERVICE_REQUEST` payload and 6-byte padding
(`packetLength = 16`, aligned to 8 bytes with `lengthEncryptedInBlock = false`). -/
private def pkt2Binary : BinaryPacket :=
  { payload := [msgServiceRequest, 0x00, 0x00, 0x00, 0x04, 0x73, 0x73, 0x68, 0x21]
    padding := [0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6] }

private def pkt2Plaintext : OpenSSHPacketPlaintext :=
  (OpenSSHPacketPlaintext.ofBinaryPacket pkt2Binary).get (by decide)

private def pkt2OtkExpected : List Byte :=
  [0xbd, 0xa2, 0xc5, 0xe0, 0x56, 0x2f, 0x1a, 0x3a, 0xcb, 0xe7, 0xd3, 0x26,
   0x43, 0x1e, 0x51, 0x22, 0x19, 0x07, 0x33, 0xac, 0xdc, 0x02, 0x7e, 0x6e,
   0x45, 0xa4, 0xe4, 0xde, 0x40, 0x45, 0x4d, 0xa1]

private def pkt2EncLenExpected : List Byte := [0x01, 0x23, 0xb9, 0xf1]

private def pkt2EncPayExpected : List Byte :=
  [0x78, 0x6b, 0xc1, 0xd2, 0xa9, 0x83, 0x38, 0xec,
   0xa2, 0x47, 0x46, 0x26, 0x6b, 0x84, 0x8a, 0x2d]

private def pkt2TagExpected : List Byte :=
  [0x47, 0x89, 0xfc, 0x36, 0xf2, 0xe5, 0x23, 0x88,
   0x71, 0x73, 0x39, 0xb7, 0xb2, 0x57, 0x2c, 0x80]

private def pkt2Ciphertext : OpenSSHPacketCiphertext :=
  { encLength := ofBytes pkt2EncLenExpected
    encPayload := pkt2EncPayExpected
    tag := ofBytes pkt2TagExpected }

/-- Packet 2 (`seqno = 1`, spec-derived): exact 32-byte Poly1305 one-time key `sshChaChaPolyKey`.
-/
theorem openssh_pkt2_polyKey_seq1 :
    sshChaChaPolyKey canonicalKey 1 = ofBytes pkt2OtkExpected :=
  sshChaChaPolyKey_eq_of_block canonicalKey 1 pkt2OtkExpected (by decide +kernel)

/-- Packet 2 (`seqno = 1`, 16-byte RFC 4253 binary packet, spec-derived): exact framing validity,
`sshChaChaEncryptLength` encrypt/decrypt vectors, whole-struct `sshChaChaSeal` /
`sshChaChaNonceCipher.encrypt`, and exact `sshChaChaOpen` / `sshChaChaNonceCipher.decrypt`
recovery. -/
theorem openssh_pkt2_16byte_seal_and_open :
    pkt2Binary.packetLength = 16 ∧
    pkt2Binary.valid 8 false = true ∧
    (sshChaChaEncryptLength canonicalKey 1 pkt2Plaintext.lengthField).toList =
      pkt2EncLenExpected ∧
    (sshChaChaEncryptLength canonicalKey 1 pkt2Ciphertext.encLength).toList =
      pkt2Plaintext.lengthField.toList ∧
    sshChaChaNonceCipher.encrypt canonicalKey pkt2Plaintext () ⟨1, by decide⟩ = pkt2Ciphertext ∧
    sshChaChaNonceCipher.decrypt canonicalKey pkt2Ciphertext () ⟨1, by decide⟩ =
      some pkt2Plaintext := by
  have hlen : (sshChaChaEncryptLength canonicalKey 1 pkt2Plaintext.lengthField).toList =
      pkt2EncLenExpected := by
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  have hdecLen : (sshChaChaEncryptLength canonicalKey 1 pkt2Ciphertext.encLength).toList =
      pkt2Plaintext.lengthField.toList := by
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  have hpay : chacha20Encrypt canonicalKey.kMain 1 (seqnoToNonce12 1) pkt2Plaintext.payload =
      pkt2EncPayExpected := by
    decide +kernel
  have htag : (sshChaChaSeal canonicalKey 1 pkt2Plaintext).tag.toList = pkt2TagExpected := by
    simp only [sshChaChaSeal, hlen, hpay, openssh_pkt2_polyKey_seq1]
    decide +kernel
  have hseal : sshChaChaSeal canonicalKey 1 pkt2Plaintext = pkt2Ciphertext :=
    sshChaChaSeal_eq_of_parts canonicalKey 1 pkt2Plaintext pkt2Ciphertext
      (hlen.trans (by decide : pkt2EncLenExpected = pkt2Ciphertext.encLength.toList))
      hpay (htag.trans (by decide : pkt2TagExpected = pkt2Ciphertext.tag.toList))
  have hopen : sshChaChaOpen canonicalKey 1 pkt2Ciphertext = some pkt2Plaintext :=
    sshChaChaOpen_eq_some_of_parts canonicalKey 1 pkt2Ciphertext pkt2Plaintext
      (ofBytes pkt2OtkExpected) openssh_pkt2_polyKey_seq1 (by decide +kernel) hdecLen
      (by decide +kernel)
  exact ⟨by decide, by decide, hlen, hdecLen,
    by simp only [sshChaChaNonceCipher]; exact hseal,
    by simp only [sshChaChaNonceCipher]; exact hopen⟩

/-! ### 4. Packet 3 (`seqno = 7`, 72-byte multi-block payload crossing counter `1 → 2`) -/

/-- RFC 4253 binary packet with 64-byte payload (`0x10..0x4f`) and 7-byte padding (`0xf1..0xf7`),
producing a 72-byte (`0x48`) body that spans ChaCha20 block counter `1` (bytes `0..63`) and counter
`2` (bytes `64..71`). -/
private def pkt3Binary : BinaryPacket :=
  { payload := byteRange 0x10 64
    padding := [0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7] }

private def pkt3Plaintext : OpenSSHPacketPlaintext :=
  (OpenSSHPacketPlaintext.ofBinaryPacket pkt3Binary).get (by decide)

private def pkt3OtkExpected : List Byte :=
  [0x1f, 0x63, 0x22, 0xa8, 0x81, 0xb8, 0xdd, 0xad, 0x22, 0x65, 0x19, 0x92,
   0x42, 0xe3, 0xca, 0xc9, 0x6a, 0xc1, 0x4e, 0xb6, 0x6f, 0x3f, 0x10, 0xd3,
   0x16, 0x61, 0xa6, 0x5f, 0x73, 0x4b, 0xa5, 0xa8]

private def pkt3EncLenExpected : List Byte := [0xd7, 0x34, 0x75, 0x11]

private def pkt3EncPayExpected : List Byte :=
  [0xc9, 0x29, 0x2c, 0xb7, 0x41, 0x12, 0xbb, 0x59, 0x8c, 0xd1, 0xb5, 0x73,
   0xbd, 0x66, 0x27, 0xee, 0xaa, 0x1d, 0xb6, 0xbc, 0x80, 0xa2, 0x73, 0x3a,
   0x72, 0x2d, 0x70, 0xb6, 0xa7, 0x19, 0x83, 0xa9, 0x65, 0xe5, 0x89, 0xac,
   0x96, 0x49, 0x66, 0xfd, 0xaa, 0xe2, 0xc6, 0x50, 0xa4, 0x0c, 0xee, 0xec,
   0xda, 0xae, 0xd9, 0x9d, 0xca, 0xd5, 0xd4, 0xc5, 0xad, 0x7c, 0xfc, 0xb3,
   0x16, 0xbe, 0x71, 0x76, 0x9a, 0x8c, 0xd1, 0x21, 0x7d, 0x3a, 0x43, 0xb0]

private def pkt3TagExpected : List Byte :=
  [0xe6, 0x59, 0x02, 0x5b, 0x37, 0xb7, 0x99, 0x1c,
   0xf0, 0x66, 0x57, 0x50, 0x41, 0x25, 0x85, 0x7a]

private def pkt3Ciphertext : OpenSSHPacketCiphertext :=
  { encLength := ofBytes pkt3EncLenExpected
    encPayload := pkt3EncPayExpected
    tag := ofBytes pkt3TagExpected }

/-- Packet 3 (`seqno = 7`, spec-derived): exact 32-byte Poly1305 one-time key `sshChaChaPolyKey`.
-/
theorem openssh_pkt3_polyKey_seq7 :
    sshChaChaPolyKey canonicalKey 7 = ofBytes pkt3OtkExpected :=
  sshChaChaPolyKey_eq_of_block canonicalKey 7 pkt3OtkExpected (by decide +kernel)

/-- Packet 3 (`seqno = 7`, 72-byte multi-block payload crossing ChaCha20 block counter `1 → 2`,
spec-derived): exact `sshChaChaSeal` outputs, explicit verification that bytes `64..71` match
ChaCha20 counter `2`, and exact `sshChaChaOpen` recovery. -/
theorem openssh_pkt3_72byte_multiblock_seal_and_open :
    pkt3Binary.packetLength = 72 ∧
    pkt3Binary.valid 8 false = true ∧
    sshChaChaSeal canonicalKey 7 pkt3Plaintext = pkt3Ciphertext ∧
    chacha20Encrypt canonicalKey.kMain 2 (seqnoToNonce12 7) (pkt3Plaintext.payload.drop 64) =
      pkt3EncPayExpected.drop 64 ∧
    sshChaChaOpen canonicalKey 7 pkt3Ciphertext = some pkt3Plaintext := by
  have hlen : (sshChaChaEncryptLength canonicalKey 7 pkt3Plaintext.lengthField).toList =
      pkt3EncLenExpected := by
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  have hpay : chacha20Encrypt canonicalKey.kMain 1 (seqnoToNonce12 7) pkt3Plaintext.payload =
      pkt3EncPayExpected := by
    decide +kernel
  have hblk2 : chacha20Encrypt canonicalKey.kMain 2 (seqnoToNonce12 7)
      (pkt3Plaintext.payload.drop 64) = pkt3EncPayExpected.drop 64 := by
    decide +kernel
  have htag : (sshChaChaSeal canonicalKey 7 pkt3Plaintext).tag.toList = pkt3TagExpected := by
    simp only [sshChaChaSeal, hlen, hpay, openssh_pkt3_polyKey_seq7]
    decide +kernel
  have hseal : sshChaChaSeal canonicalKey 7 pkt3Plaintext = pkt3Ciphertext :=
    sshChaChaSeal_eq_of_parts canonicalKey 7 pkt3Plaintext pkt3Ciphertext
      (hlen.trans (by decide : pkt3EncLenExpected = pkt3Ciphertext.encLength.toList))
      hpay (htag.trans (by decide : pkt3TagExpected = pkt3Ciphertext.tag.toList))
  have hopen : sshChaChaOpen canonicalKey 7 pkt3Ciphertext = some pkt3Plaintext := by
    refine sshChaChaOpen_eq_some_of_parts canonicalKey 7 pkt3Ciphertext pkt3Plaintext
      (ofBytes pkt3OtkExpected) openssh_pkt3_polyKey_seq7 (by decide +kernel) ?_ (by decide +kernel)
    rw [toList_sshChaChaEncryptLength]
    decide +kernel
  exact ⟨by decide, by decide, hseal, hblk2, hopen⟩

/-! ### 5. Packets 4 & 5 (`seqno = 0x01020304` and 64-bit carry `seqno = 2 ^ 32`) -/

private def pkt45Binary : BinaryPacket :=
  { payload := [msgNewKeys], padding := [0x11, 0x22, 0x33, 0x44, 0x55, 0x66] }

private def pkt45Plaintext : OpenSSHPacketPlaintext :=
  (OpenSSHPacketPlaintext.ofBinaryPacket pkt45Binary).get (by decide)

private def pkt4OtkExpected : List Byte :=
  [0x48, 0xd3, 0x13, 0x7c, 0x34, 0xce, 0x8e, 0x53, 0xb2, 0x89, 0xe1, 0xd7,
   0x55, 0x9c, 0xc8, 0x91, 0x7d, 0x66, 0xd5, 0xc8, 0x47, 0x97, 0xd4, 0x18,
   0xae, 0x59, 0x85, 0xb9, 0x2f, 0x50, 0xdd, 0xe4]

private def pkt4EncLenExpected : List Byte := [0xac, 0xd8, 0x6b, 0x5b]
private def pkt4EncPayExpected : List Byte := [0xe7, 0x34, 0x44, 0xdc, 0xa3, 0x90, 0xce, 0x90]
private def pkt4TagExpected : List Byte :=
  [0x92, 0x14, 0x75, 0x47, 0x80, 0x72, 0xe8, 0x6f,
   0xe6, 0x25, 0xe8, 0x85, 0x34, 0xa4, 0x6f, 0x2c]

private def pkt5OtkExpected : List Byte :=
  [0xa8, 0xcb, 0x69, 0x78, 0xa0, 0x0e, 0x3c, 0xf5, 0x69, 0x9d, 0x32, 0xa2,
   0x90, 0xac, 0xa6, 0x4d, 0x81, 0x6a, 0xb3, 0xd0, 0x71, 0x89, 0xa0, 0xa0,
   0x38, 0x26, 0xe9, 0x19, 0x36, 0x66, 0xb2, 0x44]

private def pkt5EncLenExpected : List Byte := [0x22, 0xb5, 0x76, 0xda]
private def pkt5EncPayExpected : List Byte := [0xae, 0x11, 0xbb, 0xee, 0x83, 0x9f, 0x6f, 0xf9]
private def pkt5TagExpected : List Byte :=
  [0xfe, 0x55, 0x56, 0x96, 0x11, 0x05, 0x3e, 0x92,
   0x84, 0x76, 0x00, 0x2e, 0x83, 0x07, 0x99, 0xa6]

/-- Packet 4 (`seqno = 0x01020304`, multi-byte big-endian sequence number, spec-derived): exact
Poly1305 OTK, encrypted length, encrypted payload, tag, and authenticated open. -/
theorem openssh_pkt4_seq01020304_seal_and_open :
    sshChaChaPolyKey canonicalKey 0x01020304 = ofBytes pkt4OtkExpected ∧
    (sshChaChaSeal canonicalKey 0x01020304 pkt45Plaintext).encLength.toList = pkt4EncLenExpected ∧
    (sshChaChaSeal canonicalKey 0x01020304 pkt45Plaintext).encPayload = pkt4EncPayExpected ∧
    (sshChaChaSeal canonicalKey 0x01020304 pkt45Plaintext).tag.toList = pkt4TagExpected ∧
    sshChaChaOpen canonicalKey 0x01020304
      { encLength := ofBytes pkt4EncLenExpected
        encPayload := pkt4EncPayExpected
        tag := ofBytes pkt4TagExpected } = some pkt45Plaintext := by
  have hotk : sshChaChaPolyKey canonicalKey 0x01020304 = ofBytes pkt4OtkExpected :=
    sshChaChaPolyKey_eq_of_block canonicalKey 0x01020304 pkt4OtkExpected (by decide +kernel)
  have hlen : (sshChaChaEncryptLength canonicalKey 0x01020304 pkt45Plaintext.lengthField).toList =
      pkt4EncLenExpected := by
    rw [toList_sshChaChaEncryptLength]; decide +kernel
  have hpay : chacha20Encrypt canonicalKey.kMain 1 (seqnoToNonce12 0x01020304)
      pkt45Plaintext.payload = pkt4EncPayExpected := by decide +kernel
  have htag : (sshChaChaSeal canonicalKey 0x01020304 pkt45Plaintext).tag.toList =
      pkt4TagExpected := by
    simp only [sshChaChaSeal, hlen, hpay, hotk]; decide +kernel
  have hopen : sshChaChaOpen canonicalKey 0x01020304
      { encLength := ofBytes pkt4EncLenExpected
        encPayload := pkt4EncPayExpected
        tag := ofBytes pkt4TagExpected } = some pkt45Plaintext := by
    refine sshChaChaOpen_eq_some_of_parts canonicalKey 0x01020304 _ pkt45Plaintext
      (ofBytes pkt4OtkExpected) hotk (by decide +kernel) ?_ (by decide +kernel)
    rw [toList_sshChaChaEncryptLength]; decide +kernel
  exact ⟨hotk, hlen, hpay, htag, hopen⟩

/-- Packet 5 (`seqno = 2 ^ 32`, 64-bit carry into byte `7` of `seqnoToNonce12`, spec-derived):
exact Poly1305 OTK, encrypted length, encrypted payload, tag, and authenticated open. -/
theorem openssh_pkt5_seq2pow32_carry_seal_and_open :
    sshChaChaPolyKey canonicalKey (2 ^ 32) = ofBytes pkt5OtkExpected ∧
    (sshChaChaSeal canonicalKey (2 ^ 32) pkt45Plaintext).encLength.toList = pkt5EncLenExpected ∧
    (sshChaChaSeal canonicalKey (2 ^ 32) pkt45Plaintext).encPayload = pkt5EncPayExpected ∧
    (sshChaChaSeal canonicalKey (2 ^ 32) pkt45Plaintext).tag.toList = pkt5TagExpected ∧
    sshChaChaOpen canonicalKey (2 ^ 32)
      { encLength := ofBytes pkt5EncLenExpected
        encPayload := pkt5EncPayExpected
        tag := ofBytes pkt5TagExpected } = some pkt45Plaintext := by
  have hotk : sshChaChaPolyKey canonicalKey (2 ^ 32) = ofBytes pkt5OtkExpected :=
    sshChaChaPolyKey_eq_of_block canonicalKey (2 ^ 32) pkt5OtkExpected (by decide +kernel)
  have hlen : (sshChaChaEncryptLength canonicalKey (2 ^ 32) pkt45Plaintext.lengthField).toList =
      pkt5EncLenExpected := by
    rw [toList_sshChaChaEncryptLength]; decide +kernel
  have hpay : chacha20Encrypt canonicalKey.kMain 1 (seqnoToNonce12 (2 ^ 32))
      pkt45Plaintext.payload = pkt5EncPayExpected := by decide +kernel
  have htag : (sshChaChaSeal canonicalKey (2 ^ 32) pkt45Plaintext).tag.toList =
      pkt5TagExpected := by
    simp only [sshChaChaSeal, hlen, hpay, hotk]; decide +kernel
  have hopen : sshChaChaOpen canonicalKey (2 ^ 32)
      { encLength := ofBytes pkt5EncLenExpected
        encPayload := pkt5EncPayExpected
        tag := ofBytes pkt5TagExpected } = some pkt45Plaintext := by
    refine sshChaChaOpen_eq_some_of_parts canonicalKey (2 ^ 32) _ pkt45Plaintext
      (ofBytes pkt5OtkExpected) hotk (by decide +kernel) ?_ (by decide +kernel)
    rw [toList_sshChaChaEncryptLength]; decide +kernel
  exact ⟨hotk, hlen, hpay, htag, hopen⟩

/-! ### 6. Tamper & key-separation rejection suite -/

private def otkSeq2Expected : List Byte :=
  [0xf3, 0xf3, 0x46, 0xbb, 0x57, 0xb4, 0xa7, 0x4a, 0xb5, 0x0d, 0xdc, 0x19,
   0x45, 0x85, 0x6b, 0xa1, 0x64, 0x4d, 0x62, 0x8c, 0xc7, 0x41, 0x95, 0x39,
   0x29, 0x43, 0xd7, 0x66, 0xd1, 0xfb, 0x52, 0xed]

private def otkSeq8Expected : List Byte :=
  [0x4f, 0xe4, 0x41, 0xaf, 0x6d, 0xf6, 0xb3, 0xcc, 0x36, 0x23, 0xcb, 0xf0,
   0x35, 0x89, 0x02, 0xb9, 0xef, 0x27, 0xaa, 0x54, 0x85, 0xc5, 0xd1, 0x0f,
   0xe1, 0x94, 0xfd, 0x68, 0xda, 0x50, 0x9b, 0x01]

private def otkSwappedSeq1Expected : List Byte :=
  [0x01, 0x23, 0xb9, 0xe1, 0x1a, 0xfa, 0x89, 0xa6, 0xa9, 0x49, 0x2b, 0x62,
   0xf1, 0x51, 0xfa, 0xeb, 0x3a, 0xa3, 0xec, 0x5b, 0xe9, 0xfc, 0xbe, 0x70,
   0xb0, 0x58, 0xbf, 0x53, 0x9a, 0xf7, 0x7b, 0xec]

/-- Tamper rejection on Packet 2 (`seqno = 1`): 1-bit flip in `encLength` (header-length tamper),
1-bit flip in `encPayload`, 1-bit flip in `tag`, wrong `seqno` (`seqno + 1 = 2`), and swapped
`K_1`/`K_2` keys all return `none` under `sshChaChaOpen`. -/
theorem openssh_pkt2_tamper_and_key_rejection :
    sshChaChaOpen canonicalKey 1
      { pkt2Ciphertext with encLength := flipFixedByteAt 0 pkt2Ciphertext.encLength } = none ∧
    sshChaChaOpen canonicalKey 1
      { pkt2Ciphertext with encPayload := flipListByteAt 0 pkt2Ciphertext.encPayload } = none ∧
    sshChaChaOpen canonicalKey 1
      { pkt2Ciphertext with tag := flipFixedByteAt 0 pkt2Ciphertext.tag } = none ∧
    sshChaChaOpen canonicalKey 2 pkt2Ciphertext = none ∧
    sshChaChaOpen swappedKey 1 pkt2Ciphertext = none := by
  have hotk2 : sshChaChaPolyKey canonicalKey 2 = ofBytes otkSeq2Expected :=
    sshChaChaPolyKey_eq_of_block canonicalKey 2 otkSeq2Expected (by decide +kernel)
  have hotkSwap : sshChaChaPolyKey swappedKey 1 = ofBytes otkSwappedSeq1Expected :=
    sshChaChaPolyKey_eq_of_block swappedKey 1 otkSwappedSeq1Expected (by decide +kernel)
  exact ⟨
    sshChaChaOpen_eq_none_of_verify_false canonicalKey 1 _ (ofBytes pkt2OtkExpected)
      openssh_pkt2_polyKey_seq1 (by decide +kernel),
    sshChaChaOpen_eq_none_of_verify_false canonicalKey 1 _ (ofBytes pkt2OtkExpected)
      openssh_pkt2_polyKey_seq1 (by decide +kernel),
    sshChaChaOpen_eq_none_of_verify_false canonicalKey 1 _ (ofBytes pkt2OtkExpected)
      openssh_pkt2_polyKey_seq1 (by decide +kernel),
    sshChaChaOpen_eq_none_of_verify_false canonicalKey 2 _ (ofBytes otkSeq2Expected)
      hotk2 (by decide +kernel),
    sshChaChaOpen_eq_none_of_verify_false swappedKey 1 _ (ofBytes otkSwappedSeq1Expected)
      hotkSwap (by decide +kernel)⟩

/-- Multi-block tamper rejection on Packet 3 (`seqno = 7`, 72-byte payload): flipping 1 bit inside
byte `64` (second ChaCha20 block, counter `2`) or incrementing `seqno` (`7 → 8`) returns `none`. -/
theorem openssh_pkt3_multiblock_tamper_rejection :
    sshChaChaOpen canonicalKey 7
      { pkt3Ciphertext with encPayload := flipListByteAt 64 pkt3Ciphertext.encPayload } = none ∧
    sshChaChaOpen canonicalKey 8 pkt3Ciphertext = none := by
  have hotk8 : sshChaChaPolyKey canonicalKey 8 = ofBytes otkSeq8Expected :=
    sshChaChaPolyKey_eq_of_block canonicalKey 8 otkSeq8Expected (by decide +kernel)
  exact ⟨
    sshChaChaOpen_eq_none_of_verify_false canonicalKey 7 _ (ofBytes pkt3OtkExpected)
      openssh_pkt3_polyKey_seq7 (by decide +kernel),
    sshChaChaOpen_eq_none_of_verify_false canonicalKey 8 _ (ofBytes otkSeq8Expected)
      hotk8 (by decide +kernel)⟩

/-! ### 7. Length-coupling, anti-smuggling, and `2 ^ 32` wraparound regression suite -/

/-- Build a raw authenticated ciphertext under `(key, seqno)` from an arbitrary uncoupled
4-byte header `rawLen` and byte list `rawPayload` (carrying a genuine `poly1305Mac` tag over
`encLength ‖ encPayload`). -/
private def rawAuthenticatedFrame (key : OpenSSHChaChaKey) (seqno : ℕ)
    (rawLen : FixedBytes 4) (rawPayload : List Byte) : OpenSSHPacketCiphertext :=
  let encLength := sshChaChaEncryptLength key seqno rawLen
  let encPayload := chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) rawPayload
  let tag := poly1305Mac (sshChaChaPolyKey key seqno) (encLength.toList ++ encPayload)
  { encLength, encPayload, tag }

/-- Positive framing witness on Packet 2 (`seqno = 1`): `OpenSSHPacketPlaintext.ofBinaryPacket`
returns `some pkt2Plaintext`, and decoding the opened packet bytes recovers `(pkt2Binary, [])`
with zero trailing bytes. -/
theorem openssh_pkt2_ofBinaryPacket_and_single_frame_exactness :
    OpenSSHPacketPlaintext.ofBinaryPacket pkt2Binary = some pkt2Plaintext ∧
    BinaryPacket.decode (pkt2Plaintext.lengthField.toList ++ pkt2Plaintext.payload) =
      some (pkt2Binary, []) ∧
    ∀ pkt rest,
      BinaryPacket.decode (pkt2Plaintext.lengthField.toList ++ pkt2Plaintext.payload) =
        some (pkt, rest) →
      rest = [] ∧ pkt.packetLength = pkt2Plaintext.payload.length :=
  ⟨rfl, by decide, fun _ _ =>
    OpenSSHPacketPlaintext.decode_toList_append_payload_rest_nil pkt2Plaintext⟩

/-- Negative regression witness: authentic-tag ciphertexts whose encrypted `packet_length` header
claims `0` bytes or `2 ^ 32 - 1` bytes while `encPayload` has `6` bytes pass `poly1305Verify`
yet are rejected with `none` by `sshChaChaOpen` and `sshChaChaNonceCipher.decrypt` for every key
and 32-bit sequence number. -/
theorem openssh_desync_zero_and_max_length_headers_rejected
    (key : OpenSSHChaChaKey) (seqno : Fin (2 ^ 32)) :
    let body : List Byte := [4, msgIgnore, 0, 0, 0, 0]
    let ctZero := rawAuthenticatedFrame key seqno.val (encodeUint32BE 0) body
    let ctMax := rawAuthenticatedFrame key seqno.val (encodeUint32BE (2 ^ 32 - 1)) body
    poly1305Verify (sshChaChaPolyKey key seqno.val)
      (ctZero.encLength.toList ++ ctZero.encPayload) ctZero.tag = true ∧
    poly1305Verify (sshChaChaPolyKey key seqno.val)
      (ctMax.encLength.toList ++ ctMax.encPayload) ctMax.tag = true ∧
    sshChaChaOpen key seqno.val ctZero = none ∧
    sshChaChaOpen key seqno.val ctMax = none ∧
    sshChaChaNonceCipher.decrypt key ctZero () seqno = none ∧
    sshChaChaNonceCipher.decrypt key ctMax () seqno = none := by
  dsimp only
  have hzero :
      os2ip (sshChaChaEncryptLength key seqno.val
        (rawAuthenticatedFrame key seqno.val (encodeUint32BE 0)
          [4, msgIgnore, 0, 0, 0, 0]).encLength).toList ≠
      (rawAuthenticatedFrame key seqno.val (encodeUint32BE 0)
        [4, msgIgnore, 0, 0, 0, 0]).encPayload.length := by
    simp only [rawAuthenticatedFrame, sshChaChaEncryptLength_involutive, length_chacha20Encrypt,
      encodeUint32BE, os2ip_natToFixedBytesBE]
    decide
  have hmax :
      os2ip (sshChaChaEncryptLength key seqno.val
        (rawAuthenticatedFrame key seqno.val (encodeUint32BE (2 ^ 32 - 1))
          [4, msgIgnore, 0, 0, 0, 0]).encLength).toList ≠
      (rawAuthenticatedFrame key seqno.val (encodeUint32BE (2 ^ 32 - 1))
        [4, msgIgnore, 0, 0, 0, 0]).encPayload.length := by
    simp only [rawAuthenticatedFrame, sshChaChaEncryptLength_involutive, length_chacha20Encrypt,
      encodeUint32BE, os2ip_natToFixedBytesBE]
    decide
  have hoZero :
      sshChaChaOpen key seqno.val
        (rawAuthenticatedFrame key seqno.val (encodeUint32BE 0)
          [4, msgIgnore, 0, 0, 0, 0]) = none :=
    sshChaChaOpen_eq_none_of_length_ne key seqno.val _ hzero
  have hoMax :
      sshChaChaOpen key seqno.val
        (rawAuthenticatedFrame key seqno.val (encodeUint32BE (2 ^ 32 - 1))
          [4, msgIgnore, 0, 0, 0, 0]) = none :=
    sshChaChaOpen_eq_none_of_length_ne key seqno.val _ hmax
  refine ⟨poly1305Verify_poly1305Mac _ _, poly1305Verify_poly1305Mac _ _, hoZero, hoMax, ?_, ?_⟩
  · simp only [sshChaChaNonceCipher, hoZero]
  · simp only [sshChaChaNonceCipher, hoMax]

/-- Negative regression witness: smuggling a second valid RFC 4253 `BinaryPacket`
(`SSH_MSG_NEWKEYS`) behind a valid `SSH_MSG_IGNORE` packet inside a single `seqno` AEAD frame with
a valid Poly1305 tag is rejected with `none` by `sshChaChaOpen`. -/
theorem openssh_single_seqno_smuggled_second_packet_rejected
    (key : OpenSSHChaChaKey) (seqno : ℕ) :
    let pkt₁ : BinaryPacket := ⟨[msgIgnore, 0x11, 0x22], [1, 2, 3, 4]⟩
    let pkt₂ : BinaryPacket := ⟨[msgNewKeys, 0x33, 0x44], [5, 6, 7, 8]⟩
    let body₁ : List Byte := pkt₁.encodeBody.get (by decide)
    let enc₂ : List Byte := pkt₂.encode.get (by decide)
    let smuggledCt := rawAuthenticatedFrame key seqno pkt₁.encodeHeader (body₁ ++ enc₂)
    pkt₁.valid 8 false = true ∧
    pkt₂.valid 8 false = true ∧
    BinaryPacket.decode (pkt₁.encodeHeader.toList ++ (body₁ ++ enc₂)) =
      some (pkt₁, enc₂) ∧
    BinaryPacket.decode enc₂ = some (pkt₂, []) ∧
    poly1305Verify (sshChaChaPolyKey key seqno)
      (smuggledCt.encLength.toList ++ smuggledCt.encPayload) smuggledCt.tag = true ∧
    sshChaChaOpen key seqno smuggledCt = none := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, poly1305Verify_poly1305Mac _ _, ?_⟩
  apply sshChaChaOpen_eq_none_of_length_ne
  simp only [rawAuthenticatedFrame, sshChaChaEncryptLength_involutive, length_chacha20Encrypt]
  decide

/-- Negative regression witness: `OpenSSHPacketPlaintext.ofBinaryPacket` rejects every
`BinaryPacket` with `2 ^ 32 ≤ pkt.packetLength` (including the `packetLength = 2 ^ 32` boundary
where 32-bit `encodeHeader` wraps to `0`). -/
theorem openssh_ofBinaryPacket_uint32_overflow_rejected :
    (∀ pkt : BinaryPacket, 2 ^ 32 ≤ pkt.packetLength →
      OpenSSHPacketPlaintext.ofBinaryPacket pkt = none) ∧
    ∃ pkt : BinaryPacket,
      pkt.packetLength = 2 ^ 32 ∧
      os2ip pkt.encodeHeader.toList = 0 ∧
      OpenSSHPacketPlaintext.ofBinaryPacket pkt = none := by
  have hOfGe : ∀ pkt : BinaryPacket, 2 ^ 32 ≤ pkt.packetLength →
      OpenSSHPacketPlaintext.ofBinaryPacket pkt = none := fun pkt hge => by
    cases h : OpenSSHPacketPlaintext.ofBinaryPacket pkt with
    | none => rfl
    | some _ =>
      have hlt := ((BinaryPacket.valid_eq_true_iff pkt 8 false).mp
        ((OpenSSHPacketPlaintext.ofBinaryPacket_isSome_iff pkt).mp (by simp [h]))).2.2.1
      omega
  refine ⟨hOfGe, ?_⟩
  let pkt : BinaryPacket := ⟨List.replicate (2 ^ 32 - 5) 0, [0, 0, 0, 0]⟩
  have hpktLen : pkt.packetLength = 2 ^ 32 := by
    simp only [pkt, BinaryPacket.packetLength, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  have hos : os2ip pkt.encodeHeader.toList = 0 := by
    rw [BinaryPacket.encodeHeader, encodeUint32BE, hpktLen, os2ip_natToFixedBytesBE]
    decide
  exact ⟨pkt, hpktLen, hos, hOfGe pkt hpktLen.ge⟩

end CslibFrontierTests.Crypto.Vectors.OpenSshChaCha20Poly1305
