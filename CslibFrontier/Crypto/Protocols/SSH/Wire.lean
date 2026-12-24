/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian

/-!
# SSH Binary Packet Protocol, Wire Framing, and Strict KEX State Machine

This module formalizes the RFC 4251 / RFC 4253 SSH wire encoding, Binary Packet Protocol (BPP)
framing, and the transport-layer 32-bit sequence-number state machine in both legacy mode
(RFC 4253, Section 6.4) and Strict KEX mode (`kex-strict-c-v00@openssh.com` /
`kex-strict-s-v00@openssh.com`, mitigating the Terrapin prefix-truncation attack CVE-2023-48795;
locator not verified against published IETF `sshm-strict-kex` text).

## Main definitions

* `Cslib.Crypto.Protocols.SSH.msgIgnore`, `msgUnimplemented`, `msgDebug`, `msgServiceRequest`,
  `msgExtInfo`, `msgKexInit`, `msgNewKeys`, `msgKexHybridInit`, `msgKexHybridReply`: canonical SSH
  transport message numbers.
* `Cslib.Crypto.Protocols.SSH.encodeUint32`, `decodeUint32`, `encodeSSHString`,
  `encodeSSHStringBytes`, `decodeSSHString`: RFC 4251 Section 5 `uint32` and `string` codecs.
* `Cslib.Crypto.Protocols.SSH.BinaryPacket`, `BinaryPacket.valid`, `BinaryPacket.encodeHeader`,
  `BinaryPacket.encodeBody`, `BinaryPacket.encode`, `BinaryPacket.encodeValid`,
  `BinaryPacket.decode`, `BinaryPacket.decodeValid`: RFC 4253 Section 6 binary packet framing.
* `Cslib.Crypto.Protocols.SSH.strictKexClientExt`, `strictKexServerExt`, `strictKexNegotiated`:
  Strict KEX extension pseudo-algorithms and mutual negotiation predicate.
* `Cslib.Crypto.Protocols.SSH.TransportMode`, `KexPhase`, `DirectionState`, `seqNext`,
  `stepDirection`, `runDirection`, `postNewKeysSeq`: per-direction SSH transport sequence-number
  state machine in legacy and Strict KEX modes (including rekey `SSH_MSG_NEWKEYS` resets).

## Main results

* `Cslib.Crypto.Protocols.SSH.decodeSSHString_encodeSSHString_append`,
  `encodeSSHString_append_inj`, `encodeSSHStringBytes_append_inj`: round-trip and prefix-free
  injectivity of SSH `string` framing.
* `Cslib.Crypto.Protocols.SSH.BinaryPacket.valid_eq_true_iff`,
  `BinaryPacket.decode_encode`, `BinaryPacket.decodeValid_encodeValid_append`,
  `BinaryPacket.encode_append_inj`: validity characterization, round-trip, and injectivity of
  checked RFC 4253 binary packet framing.
* `Cslib.Crypto.Protocols.SSH.strictKex_rejects_ignored_preNewKeys`,
  `strictKex_preKexInit_requires_kexInit`, `strictKex_newKeys_resets_seq`,
  `strictKex_postNewKeys_newKeys_resets_seq`, `strictKex_run_ending_newKeys_seq_zero`: Strict KEX
  invariants forcing `seq = 0` immediately after initial and rekey `SSH_MSG_NEWKEYS` and forbidding
  `IGNORE`/`DEBUG`/`UNIMPLEMENTED` during initial key exchange.
* `Cslib.Crypto.Protocols.SSH.legacy_ignored_shift_newKeys`,
  `legacy_terrapin_seq_alignment`: arithmetic sequence-number shift in legacy mode underlying
  Terrapin (CVE-2023-48795) prefix truncation.

## References

* T. Ylonen and C. Lonvick, *The Secure Shell (SSH) Protocol Architecture / Transport Layer
  Protocol*, RFC 4251 & RFC 4253, January 2006 (locators not verified).
* D. Bider, *Extension Negotiation in Secure Shell (SSH)*, RFC 8308, March 2018 (locator not
  verified).
* F. Bäumer, M. Brinkmann, and J. Schwenk, *Terrapin Attack: Breaking SSH Channel Integrity By
  Sequence Number Manipulation*, USENIX Security 2024, CVE-2023-48795 (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib.Crypto

/-! ### 1. SSH transport message numbers (RFC 4253, RFC 8308, RFC 10042) -/

/-- `SSH_MSG_IGNORE` (2, RFC 4253 Section 12). -/
def msgIgnore : Byte := 2

/-- `SSH_MSG_UNIMPLEMENTED` (3, RFC 4253 Section 12). -/
def msgUnimplemented : Byte := 3

/-- `SSH_MSG_DEBUG` (4, RFC 4253 Section 12). -/
def msgDebug : Byte := 4

/-- `SSH_MSG_SERVICE_REQUEST` (5, RFC 4253 Section 12). -/
def msgServiceRequest : Byte := 5

/-- `SSH_MSG_EXT_INFO` (7, RFC 8308 Section 2.3). -/
def msgExtInfo : Byte := 7

/-- `SSH_MSG_KEXINIT` (20, RFC 4253 Section 12). -/
def msgKexInit : Byte := 20

/-- `SSH_MSG_NEWKEYS` (21, RFC 4253 Section 12). -/
def msgNewKeys : Byte := 21

/-- `SSH_MSG_KEX_HYBRID_INIT` (30, RFC 10042 / RFC 5656 KEX method-specific message). -/
def msgKexHybridInit : Byte := 30

/-- `SSH_MSG_KEX_HYBRID_REPLY` (31, RFC 10042 / RFC 5656 KEX method-specific message). -/
def msgKexHybridReply : Byte := 31

/-- Transport messages ignored by legacy RFC 4253 peers during initial key exchange
(`SSH_MSG_IGNORE`, `SSH_MSG_UNIMPLEMENTED`, `SSH_MSG_DEBUG`) and forbidden during initial KEX by
Strict KEX. -/
def isIgnoredTransportMsg (code : Byte) : Bool :=
  code == msgIgnore || code == msgUnimplemented || code == msgDebug

/-- Method-specific key-exchange payload messages exchanged between `SSH_MSG_KEXINIT` and
`SSH_MSG_NEWKEYS` (`SSH_MSG_KEX_HYBRID_INIT`, `SSH_MSG_KEX_HYBRID_REPLY`). -/
def isInitialKexPayloadMsg (code : Byte) : Bool :=
  code == msgKexHybridInit || code == msgKexHybridReply

/-- `SSH_MSG_IGNORE` is classified as an ignored transport message. -/
@[simp, scoped grind =]
theorem isIgnoredTransportMsg_ignore : isIgnoredTransportMsg msgIgnore = true := rfl

/-- `SSH_MSG_UNIMPLEMENTED` is classified as an ignored transport message. -/
@[simp, scoped grind =]
theorem isIgnoredTransportMsg_unimplemented : isIgnoredTransportMsg msgUnimplemented = true := rfl

/-- `SSH_MSG_DEBUG` is classified as an ignored transport message. -/
@[simp, scoped grind =]
theorem isIgnoredTransportMsg_debug : isIgnoredTransportMsg msgDebug = true := rfl

/-- `SSH_MSG_KEXINIT` is not an ignored transport message. -/
@[simp, scoped grind =]
theorem isIgnoredTransportMsg_kexInit : isIgnoredTransportMsg msgKexInit = false := rfl

/-- `SSH_MSG_NEWKEYS` is not an ignored transport message. -/
@[simp, scoped grind =]
theorem isIgnoredTransportMsg_newKeys : isIgnoredTransportMsg msgNewKeys = false := rfl

/-! ### 2. RFC 4251 Section 5 `uint32` and `string` wire framing -/

/-- Encode a natural number as an RFC 4251 `uint32` (4 big-endian bytes), returning `none` if
`2 ^ 32 ≤ n`. -/
def encodeUint32 (n : ℕ) : Option (List Byte) :=
  i2osp 4 n

/-- Total 4-byte big-endian `uint32` encoder (reducing modulo `2 ^ 32`). -/
def encodeUint32BE (n : ℕ) : FixedBytes 4 :=
  natToFixedBytesBE 4 n

/-- Decode a leading 4-byte big-endian `uint32`, returning the decoded value and trailing suffix. -/
def decodeUint32 : List Byte → Option (ℕ × List Byte)
  | b0 :: b1 :: b2 :: b3 :: rest => some (os2ip [b0, b1, b2, b3], rest)
  | _ => none

/-- `encodeUint32 n` succeeds if and only if `n < 2 ^ 32`. -/
@[simp, scoped grind =]
theorem encodeUint32_isSome_iff (n : ℕ) : (encodeUint32 n).isSome ↔ n < 2 ^ 32 := by
  simpa only [encodeUint32, show (256 : ℕ) ^ 4 = 2 ^ 32 by decide] using
    (i2osp_isSome_iff (len := 4) (n := n))

/-- Every successful `encodeUint32` output has exact length `4`. -/
theorem length_encodeUint32 {n : ℕ} {bs : List Byte} (h : encodeUint32 n = some bs) :
    bs.length = 4 :=
  i2osp_length h

/-- Decoding `encodeUint32 n` followed by any suffix `rest` recovers `(n, rest)`. -/
theorem decodeUint32_encodeUint32_append {n : ℕ} {bs : List Byte}
    (h : encodeUint32 n = some bs) (rest : List Byte) :
    decodeUint32 (bs ++ rest) = some (n, rest) := by
  have hlen : bs.length = 4 := length_encodeUint32 h
  match bs, hlen with
  | [b0, b1, b2, b3], _ =>
    simp only [List.cons_append, List.nil_append, decodeUint32, os2ip_i2osp h]

/-- Encode an octet string as an RFC 4251 `string` (`uint32(length) ‖ bytes`), returning `none` if
`2 ^ 32 ≤ bs.length`. -/
def encodeSSHString (bs : List Byte) : Option (List Byte) :=
  (encodeUint32 bs.length).map (· ++ bs)

/-- Total RFC 4251 `string` encoder using `encodeUint32BE` for the 4-byte length prefix. -/
def encodeSSHStringBytes (bs : List Byte) : List Byte :=
  (encodeUint32BE bs.length).toList ++ bs

/-- Decode one RFC 4251 `string` prefix, returning `(payload, remaining)`. -/
def decodeSSHString (raw : List Byte) : Option (List Byte × List Byte) :=
  match decodeUint32 raw with
  | some (len, rest) =>
    if len ≤ rest.length then
      some (rest.take len, rest.drop len)
    else
      none
  | none => none

/-- `encodeSSHStringBytes` always has length `4 + bs.length`. -/
@[simp, scoped grind =]
theorem length_encodeSSHStringBytes (bs : List Byte) :
    (encodeSSHStringBytes bs).length = 4 + bs.length := by
  simp only [encodeSSHStringBytes, encodeUint32BE, List.length_append, FixedBytes.length_toList]

/-- `encodeSSHString bs` agrees with `some (encodeSSHStringBytes bs)` whenever
`bs.length < 2 ^ 32`. -/
theorem encodeSSHString_eq_some_bytes {bs : List Byte} (hlt : bs.length < 2 ^ 32) :
    encodeSSHString bs = some (encodeSSHStringBytes bs) := by
  have hlt' : bs.length < 256 ^ 4 := by
    have hpow : (256 : ℕ) ^ 4 = 2 ^ 32 := by decide
    omega
  simp only [encodeSSHString, encodeUint32, i2osp_eq_natToFixedBytesBE hlt', Option.map_some,
    encodeSSHStringBytes, encodeUint32BE]

/-- Round-trip: decoding an encoded SSH `string` followed by `rest` recovers `(bs, rest)`. -/
theorem decodeSSHString_encodeSSHString_append {bs enc : List Byte}
    (h : encodeSSHString bs = some enc) (rest : List Byte) :
    decodeSSHString (enc ++ rest) = some (bs, rest) := by
  obtain ⟨lenBytes, hlen, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.append_assoc]
  unfold decodeSSHString
  rw [decodeUint32_encodeUint32_append hlen (bs ++ rest)]
  have hle : bs.length ≤ (bs ++ rest).length := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]

/-- Exact round-trip of `decodeSSHString` on `encodeSSHStringBytes bs ++ rest` for
`bs.length < 2 ^ 32`. -/
@[scoped grind =]
theorem decodeSSHString_encodeSSHStringBytes_append {bs : List Byte} (hlt : bs.length < 2 ^ 32)
    (rest : List Byte) :
    decodeSSHString (encodeSSHStringBytes bs ++ rest) = some (bs, rest) :=
  decodeSSHString_encodeSSHString_append (encodeSSHString_eq_some_bytes hlt) rest

/-- Prefix-free injectivity of RFC 4251 `string` framing (`encodeSSHString`). -/
theorem encodeSSHString_append_inj {a b ea eb r₁ r₂ : List Byte}
    (ha : encodeSSHString a = some ea) (hb : encodeSSHString b = some eb)
    (heq : ea ++ r₁ = eb ++ r₂) : a = b ∧ r₁ = r₂ := by
  have hdec : decodeSSHString (ea ++ r₁) = decodeSSHString (eb ++ r₂) := congrArg _ heq
  rw [decodeSSHString_encodeSSHString_append ha r₁,
    decodeSSHString_encodeSSHString_append hb r₂] at hdec
  simpa only [Option.some.injEq, Prod.mk.injEq] using hdec

/-- Prefix-free injectivity of `encodeSSHStringBytes` on byte lists shorter than `2 ^ 32`. -/
theorem encodeSSHStringBytes_append_inj {a b r₁ r₂ : List Byte}
    (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32)
    (heq : encodeSSHStringBytes a ++ r₁ = encodeSSHStringBytes b ++ r₂) : a = b ∧ r₁ = r₂ :=
  encodeSSHString_append_inj (encodeSSHString_eq_some_bytes ha)
    (encodeSSHString_eq_some_bytes hb) heq

/-! ### 3. RFC 4253 Section 6 Binary Packet Protocol (BPP) framing -/

/-- An unencrypted RFC 4253 Section 6 SSH binary packet payload with its random padding. -/
@[ext]
structure BinaryPacket where
  /-- Packet payload bytes (first byte is the SSH message number when non-empty). -/
  payload : List Byte
  /-- Random padding bytes (`4 ≤ padding.length ≤ 255`). -/
  padding : List Byte
  deriving DecidableEq, Repr

namespace BinaryPacket

/-- The RFC 4253 `packet_length` field (`1 + payload.length + padding.length`), excluding the
4-byte `packet_length` prefix itself and any trailing MAC. -/
def packetLength (pkt : BinaryPacket) : ℕ :=
  1 + pkt.payload.length + pkt.padding.length

/-- RFC 4253 Section 6 packet validity check:
* at least 4 and at most 255 padding bytes (`4 ≤ padding.length ≤ 255`);
* `packet_length < 2 ^ 32`;
* minimum packet size `16 ≤ 4 + packet_length` when the 4-byte length field is encrypted in the
  same cipher block (`lengthEncryptedInBlock = true`, RFC 4253 Section 6; for length-separated
  AEAD modes with `lengthEncryptedInBlock = false`, e.g. OpenSSH `chacha20-poly1305@openssh.com`,
  the 8-byte-aligned body minimum `8 ≤ packet_length` is enforced by alignment below);
* block alignment: `(4 + packet_length) % max 8 blockSize = 0` when
  `lengthEncryptedInBlock = true`, or `packet_length % max 8 blockSize = 0` when
  `lengthEncryptedInBlock = false`. -/
def valid (pkt : BinaryPacket) (blockSize : ℕ) (lengthEncryptedInBlock : Bool := true) : Bool :=
  let align := max 8 blockSize
  let total := if lengthEncryptedInBlock then 4 + pkt.packetLength else pkt.packetLength
  decide (4 ≤ pkt.padding.length) && decide (pkt.padding.length ≤ 255) &&
    decide (pkt.packetLength < 2 ^ 32) &&
    (!lengthEncryptedInBlock || decide (16 ≤ total)) &&
    decide (total % align = 0)

/-- Characterization of `BinaryPacket.valid`: acceptance holds iff RFC 4253 Section 6 padding
bounds (`4 ≤ padding.length ≤ 255`), `packetLength < 2 ^ 32`, minimum 16-byte packet size when
`lengthEncryptedInBlock = true`, and block alignment all hold. -/
theorem valid_eq_true_iff (pkt : BinaryPacket) (blockSize : ℕ)
    (lengthEncryptedInBlock : Bool) :
    pkt.valid blockSize lengthEncryptedInBlock = true ↔
      4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 ∧
      pkt.packetLength < 2 ^ 32 ∧
      (lengthEncryptedInBlock = true → 16 ≤ 4 + pkt.packetLength) ∧
      (if lengthEncryptedInBlock then 4 + pkt.packetLength else pkt.packetLength) %
        max 8 blockSize = 0 := by
  cases lengthEncryptedInBlock <;>
    simp only [valid, Bool.and_eq_true, Bool.not_true, Bool.not_false,
      Bool.false_or, Bool.true_or, decide_eq_true_eq, true_and, and_assoc,
      Bool.false_eq_true, IsEmpty.forall_iff, forall_const, ↓reduceIte]

/-- Unchecked total 4-byte big-endian `packet_length` header of `pkt` (reduces `pkt.packetLength`
modulo `2 ^ 32`, mirroring `encodeUint32BE`). Use `BinaryPacket.encode` or
`BinaryPacket.encodeValid` for checked framing. -/
def encodeHeader (pkt : BinaryPacket) : FixedBytes 4 :=
  encodeUint32BE pkt.packetLength

/-- Checked RFC 4253 Section 6 packet body `padding_length (1 byte) ‖ payload ‖ padding`
(length `packetLength pkt`), returning `none` unless `4 ≤ pkt.padding.length ≤ 255` (preventing
modulo-256 truncation of `padding_length`). -/
def encodeBody (pkt : BinaryPacket) : Option (List Byte) :=
  if hpad : 4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 then
    some (⟨pkt.padding.length, Nat.lt_succ_of_le hpad.2⟩ :: (pkt.payload ++ pkt.padding))
  else
    none

/-- Checked RFC 4253 Section 6 unencrypted binary packet wire encoding
`uint32(packet_length) ‖ encodeBody`, returning `none` unless `4 ≤ pkt.padding.length ≤ 255` and
`pkt.packetLength < 2 ^ 32` (mirroring `encodeSSHString`, with no modulo-256 or modulo-`2 ^ 32`
wraparound). -/
def encode (pkt : BinaryPacket) : Option (List Byte) :=
  match encodeUint32 pkt.packetLength, pkt.encodeBody with
  | some hdr, some body => some (hdr ++ body)
  | _, _ => none

/-- Block-aligned checked RFC 4253 Section 6 binary packet encoder: returns `pkt.encode` if
`pkt.valid blockSize lengthEncryptedInBlock = true`, and `none` otherwise. -/
def encodeValid (pkt : BinaryPacket) (blockSize : ℕ)
    (lengthEncryptedInBlock : Bool := true) : Option (List Byte) :=
  if pkt.valid blockSize lengthEncryptedInBlock then
    pkt.encode
  else
    none

/-- `pkt.encodeBody` succeeds if and only if `4 ≤ pkt.padding.length ≤ 255`. -/
@[simp]
theorem encodeBody_isSome_iff (pkt : BinaryPacket) :
    pkt.encodeBody.isSome ↔ 4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 := by
  unfold encodeBody
  split_ifs with hpad <;> simp [hpad]

/-- Every successful `pkt.encodeBody` output has exact length `pkt.packetLength`. -/
theorem encodeBody_length {pkt : BinaryPacket} {body : List Byte}
    (h : pkt.encodeBody = some body) : body.length = pkt.packetLength := by
  unfold encodeBody at h
  split_ifs at h with hpad
  simp only [Option.some.injEq] at h
  rw [← h, packetLength, List.length_cons, List.length_append]
  omega

/-- `pkt.encode` succeeds if and only if `4 ≤ pkt.padding.length ≤ 255` and
`pkt.packetLength < 2 ^ 32`. -/
@[simp]
theorem encode_isSome_iff (pkt : BinaryPacket) :
    pkt.encode.isSome ↔
      4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 ∧ pkt.packetLength < 2 ^ 32 := by
  unfold encode
  cases hhdr : encodeUint32 pkt.packetLength with
  | none =>
    have hge : ¬ pkt.packetLength < 2 ^ 32 := by
      rw [← encodeUint32_isSome_iff, hhdr]
      decide
    simp [hge]
  | some hdr =>
    have hlt : pkt.packetLength < 2 ^ 32 := (encodeUint32_isSome_iff _).mp (by simp [hhdr])
    cases hbody : pkt.encodeBody with
    | none =>
      have hbad : ¬ (4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255) := by
        rw [← encodeBody_isSome_iff, hbody]
        decide
      simp only [Option.isSome_none, Bool.false_eq_true, hlt, and_true, false_iff]
      exact hbad
    | some body =>
      have hok : 4 ≤ pkt.padding.length ∧ pkt.padding.length ≤ 255 :=
        (encodeBody_isSome_iff _).mp (by simp [hbody])
      simp [hok.1, hok.2, hlt]

/-- Every successful `pkt.encode` output has exact length `4 + pkt.packetLength`. -/
theorem encode_length {pkt : BinaryPacket} {enc : List Byte} (h : pkt.encode = some enc) :
    enc.length = 4 + pkt.packetLength := by
  unfold encode at h
  cases hhdr : encodeUint32 pkt.packetLength with
  | none => simp [hhdr] at h
  | some hdr =>
    cases hbody : pkt.encodeBody with
    | none => simp [hhdr, hbody] at h
    | some body =>
      simp only [hhdr, hbody, Option.some.injEq] at h
      rw [← h, List.length_append, length_encodeUint32 hhdr, encodeBody_length hbody]

/-- `pkt.encodeValid blockSize lengthEncryptedInBlock` succeeds if and only if
`pkt.valid blockSize lengthEncryptedInBlock = true`. -/
@[simp]
theorem encodeValid_isSome_iff (pkt : BinaryPacket) (blockSize : ℕ)
    (lengthEncryptedInBlock : Bool) :
    (pkt.encodeValid blockSize lengthEncryptedInBlock).isSome ↔
      pkt.valid blockSize lengthEncryptedInBlock = true := by
  unfold encodeValid
  by_cases hval : pkt.valid blockSize lengthEncryptedInBlock = true
  · have hspec := (valid_eq_true_iff pkt blockSize lengthEncryptedInBlock).mp hval
    simp only [hval, ↓reduceIte, encode_isSome_iff, hspec.1, hspec.2.1, hspec.2.2.1, and_self]
  · simp [hval]

/-- Decode an RFC 4253 Section 6 binary packet from a byte buffer, returning `(packet, remaining)`
if the 4-byte `packet_length` header fits within the buffer and the `padding_length` byte
satisfies RFC 4253 Section 6's mandatory bounds (`4 ≤ padding_length ≤ bodyRest.length`, with
`padding_length ≤ 255` enforced by the single-byte field). For cipher-block alignment and the
encrypted-length 16-byte minimum packet size, use `BinaryPacket.decodeValid`. -/
def decode (raw : List Byte) : Option (BinaryPacket × List Byte) :=
  match decodeUint32 raw with
  | some (pktLen, rest) =>
    if 1 ≤ pktLen ∧ pktLen ≤ rest.length then
      match rest.take pktLen with
      | padLenByte :: bodyRest =>
        let padLen := padLenByte.val
        if 4 ≤ padLen ∧ padLen ≤ bodyRest.length then
          let payloadLen := bodyRest.length - padLen
          some ({ payload := bodyRest.take payloadLen, padding := bodyRest.drop payloadLen },
            rest.drop pktLen)
        else
          none
      | [] => none
    else
      none
  | none => none

/-- Decode an RFC 4253 Section 6 binary packet and additionally check
`pkt.valid blockSize lengthEncryptedInBlock` (enforcing cipher-block alignment and the 16-byte
minimum size when `lengthEncryptedInBlock = true`). -/
def decodeValid (blockSize : ℕ) (lengthEncryptedInBlock : Bool := true) (raw : List Byte) :
    Option (BinaryPacket × List Byte) :=
  match decode raw with
  | some (pkt, rest) =>
    if pkt.valid blockSize lengthEncryptedInBlock then some (pkt, rest) else none
  | none => none

/-- Round-trip: decoding an encoded `BinaryPacket` followed by any trailing bytes `rest` recovers
`(pkt, rest)`. -/
@[scoped grind =>]
theorem decode_encode_append {pkt : BinaryPacket} {enc : List Byte}
    (h : pkt.encode = some enc) (rest : List Byte) :
    decode (enc ++ rest) = some (pkt, rest) := by
  unfold encode at h
  cases hhdr : encodeUint32 pkt.packetLength with
  | none => simp [hhdr] at h
  | some hdr =>
    cases hbody : pkt.encodeBody with
    | none => simp [hhdr, hbody] at h
    | some body =>
      simp only [hhdr, hbody, Option.some.injEq] at h
      subst h
      have hbodyLen : body.length = pkt.packetLength := encodeBody_length hbody
      unfold encodeBody at hbody
      split_ifs at hbody with hpad
      simp only [Option.some.injEq] at hbody
      have hge1 : 1 ≤ pkt.packetLength := by
        simp only [packetLength]
        omega
      have hle : pkt.packetLength ≤ (body ++ rest).length := by
        simp only [List.length_append, hbodyLen]
        omega
      have htake : (body ++ rest).take pkt.packetLength = body := by
        rw [← hbodyLen, List.take_left]
      have hdrop : (body ++ rest).drop pkt.packetLength = rest := by
        rw [← hbodyLen, List.drop_left]
      unfold decode
      rw [List.append_assoc, decodeUint32_encodeUint32_append hhdr (body ++ rest)]
      simp only [hge1, hle, and_self, ↓reduceIte]
      rw [htake, hdrop, ← hbody]
      have hpadLe : pkt.padding.length ≤ (pkt.payload ++ pkt.padding).length := by
        simp only [List.length_append]
        omega
      have hsub :
          (pkt.payload ++ pkt.padding).length - pkt.padding.length = pkt.payload.length := by
        simp only [List.length_append]
        omega
      simp only [hpad.1, hpadLe, and_self, ↓reduceIte, hsub, List.take_left, List.drop_left]

/-- Decoding a standalone encoded `BinaryPacket` recovers `(pkt, [])`. -/
@[scoped grind →]
theorem decode_encode {pkt : BinaryPacket} {enc : List Byte} (h : pkt.encode = some enc) :
    decode enc = some (pkt, []) := by
  simpa only [List.append_nil] using decode_encode_append h []

/-- Round-trip: `decodeValid` recovers `(pkt, rest)` from any `encodeValid` output followed by
`rest`. -/
theorem decodeValid_encodeValid_append {pkt : BinaryPacket} {blockSize : ℕ}
    {lengthEncryptedInBlock : Bool} {enc : List Byte}
    (h : pkt.encodeValid blockSize lengthEncryptedInBlock = some enc) (rest : List Byte) :
    decodeValid blockSize lengthEncryptedInBlock (enc ++ rest) = some (pkt, rest) := by
  unfold encodeValid at h
  split_ifs at h with hval
  simp only [decodeValid]
  grind

/-- Prefix-free injectivity of checked `BinaryPacket.encode`. -/
theorem encode_append_inj {p₁ p₂ : BinaryPacket} {e₁ e₂ r₁ r₂ : List Byte}
    (h₁ : p₁.encode = some e₁) (h₂ : p₂.encode = some e₂)
    (heq : e₁ ++ r₁ = e₂ ++ r₂) : p₁ = p₂ ∧ r₁ = r₂ := by
  have hdec := congrArg decode heq
  grind

end BinaryPacket

/-! ### 4. Strict KEX negotiation and 32-bit sequence-number state machine -/

/-- OpenSSH client Strict KEX pseudo-algorithm advertised in `kex_algorithms` of `SSH_MSG_KEXINIT`.
-/
def strictKexClientExt : String := "kex-strict-c-v00@openssh.com"

/-- OpenSSH server Strict KEX pseudo-algorithm advertised in `kex_algorithms` of `SSH_MSG_KEXINIT`.
-/
def strictKexServerExt : String := "kex-strict-s-v00@openssh.com"

/-- Strict KEX is enabled for a connection iff the client's initial `SSH_MSG_KEXINIT` advertises
`kex-strict-c-v00@openssh.com` and the server's initial `SSH_MSG_KEXINIT` advertises
`kex-strict-s-v00@openssh.com`. -/
def strictKexNegotiated (clientKexAlgs serverKexAlgs : List String) : Bool :=
  clientKexAlgs.contains strictKexClientExt && serverKexAlgs.contains strictKexServerExt

/-- SSH transport framing mode for initial key exchange and sequence-number resets. -/
inductive TransportMode where
  /-- Legacy RFC 4253 Section 6.4 transport: permits `IGNORE`/`DEBUG`/`UNIMPLEMENTED` during
  initial KEX and never resets sequence numbers upon `SSH_MSG_NEWKEYS`. -/
  | legacy
  /-- Strict KEX (`kex-strict-*-v00@openssh.com`): forbids unexpected/ignored messages during
  initial KEX, requires `SSH_MSG_KEXINIT` as packet 0, and resets sequence numbers to `0`
  immediately upon every `SSH_MSG_NEWKEYS` (both initial KEX and subsequent rekeying). -/
  | strictKex
  deriving DecidableEq, Repr

/-- Lifecycle phase of a unidirectional SSH transport stream. -/
inductive KexPhase where
  /-- Initial state before `SSH_MSG_KEXINIT` has been processed. -/
  | preKexInit
  /-- After `SSH_MSG_KEXINIT` and before `SSH_MSG_NEWKEYS`. -/
  | inInitialKex
  /-- After `SSH_MSG_NEWKEYS`, operating under active symmetric keys. -/
  | postNewKeys
  deriving DecidableEq, Repr

/-- Per-direction SSH transport sequence-number state. -/
@[ext]
structure DirectionState where
  /-- Negotiated transport mode (`legacy` or `strictKex`). -/
  mode : TransportMode
  /-- Current key-exchange phase. -/
  phase : KexPhase
  /-- Current 32-bit unsigned packet sequence number (`0 ≤ seq < 2 ^ 32`). -/
  seq : ℕ
  deriving DecidableEq, Repr

/-- Initial per-direction state at connection start (before any binary packets, `seq = 0`). -/
def DirectionState.init (mode : TransportMode) : DirectionState :=
  { mode, phase := .preKexInit, seq := 0 }

/-- Modulus `2 ^ 32` for RFC 4253 Section 6.4 32-bit wrapping sequence numbers. -/
def seqMod : ℕ := 2 ^ 32

/-- Increment a 32-bit SSH packet sequence number modulo `2 ^ 32` (RFC 4253 Section 6.4). -/
def seqNext (n : ℕ) : ℕ :=
  (n + 1) % seqMod

/-- `seqNext` always produces a value strictly below `2 ^ 32`. -/
theorem seqNext_lt (n : ℕ) : seqNext n < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

scoped grind_pattern seqNext_lt => seqNext n

/-- Compute the 32-bit sequence number assigned to the `idx`-th post-`NEWKEYS` packet starting from
base sequence number `baseSeq`. -/
def postNewKeysSeq (baseSeq idx : ℕ) : Fin (2 ^ 32) :=
  ⟨(baseSeq + idx) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩

/-- Advance a per-direction SSH transport state by one packet with message code `msgCode`.
Returns `none` when the packet violates transport framing rules (causing immediate disconnect under
Strict KEX during initial key exchange). In `.postNewKeys`, processing a rekey `SSH_MSG_NEWKEYS`
resets `seq` to `0` in `.strictKex` mode (OpenSSH `PROTOCOL` Section 1.9, locator not verified)
and increments `seq` modulo `2 ^ 32` in `.legacy` mode. -/
def stepDirection (st : DirectionState) (msgCode : Byte) : Option DirectionState :=
  match st.phase with
  | .postNewKeys =>
    if st.mode == .strictKex && msgCode == msgNewKeys then
      some { st with seq := 0 }
    else
      some { st with seq := seqNext st.seq }
  | .preKexInit =>
    if msgCode == msgKexInit then
      some { st with phase := .inInitialKex, seq := seqNext st.seq }
    else if st.mode == .legacy && isIgnoredTransportMsg msgCode then
      some { st with seq := seqNext st.seq }
    else
      none
  | .inInitialKex =>
    if msgCode == msgNewKeys then
      match st.mode with
      | .strictKex => some { st with phase := .postNewKeys, seq := 0 }
      | .legacy => some { st with phase := .postNewKeys, seq := seqNext st.seq }
    else if isInitialKexPayloadMsg msgCode then
      some { st with seq := seqNext st.seq }
    else if st.mode == .legacy && isIgnoredTransportMsg msgCode then
      some { st with seq := seqNext st.seq }
    else
      none

/-- Run `stepDirection` sequentially over a list of SSH message codes. -/
def runDirection (st : DirectionState) : List Byte → Option DirectionState
  | [] => some st
  | c :: cs => (stepDirection st c).bind fun st' => runDirection st' cs

/-- `runDirection` preserves `mode` across every accepted trace. -/
theorem runDirection_mode {st st' : DirectionState} {cs : List Byte}
    (h : runDirection st cs = some st') : st'.mode = st.mode := by
  induction cs generalizing st with
  | nil =>
    cases h
    rfl
  | cons c cs ih =>
    simp only [runDirection, Option.bind_eq_some_iff] at h
    obtain ⟨st₁, hstep, hrest⟩ := h
    have hmode : st₁.mode = st.mode := by
      unfold stepDirection at hstep
      cases hph : st.phase <;> simp only [hph] at hstep
      · split_ifs at hstep <;> cases hstep <;> rfl
      · split_ifs at hstep
        · cases hm : st.mode <;> simp only [hm] at hstep <;> cases hstep <;> rfl
        · cases hstep
          rfl
        · cases hstep
          rfl
      · split_ifs at hstep <;> cases hstep <;> rfl
    exact (ih hrest).trans hmode

/-- `runDirection` splits across trace concatenation. -/
theorem runDirection_append (st : DirectionState) (xs ys : List Byte) :
    runDirection st (xs ++ ys) = (runDirection st xs).bind fun st' => runDirection st' ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, runDirection, Option.bind_assoc]
    cases stepDirection st x with
    | none => rfl
    | some st₁ => exact ih st₁

/-- **Strict KEX ignored-packet prohibition**: in Strict KEX mode, receiving `SSH_MSG_IGNORE`,
`SSH_MSG_UNIMPLEMENTED`, or `SSH_MSG_DEBUG` before `SSH_MSG_NEWKEYS` always fails (`none`). -/
theorem strictKex_rejects_ignored_preNewKeys {st : DirectionState} {code : Byte}
    (hmode : st.mode = .strictKex) (hphase : st.phase ≠ .postNewKeys)
    (hign : isIgnoredTransportMsg code = true) :
    stepDirection st code = none := by
  have hneKex : (code == msgKexInit) = false := by
    simp only [isIgnoredTransportMsg, Bool.or_eq_true, beq_iff_eq] at hign
    rcases hign with (rfl | rfl) | rfl <;> decide
  have hneNew : (code == msgNewKeys) = false := by
    simp only [isIgnoredTransportMsg, Bool.or_eq_true, beq_iff_eq] at hign
    rcases hign with (rfl | rfl) | rfl <;> decide
  have hnePay : isInitialKexPayloadMsg code = false := by
    simp only [isIgnoredTransportMsg, Bool.or_eq_true, beq_iff_eq] at hign
    rcases hign with (rfl | rfl) | rfl <;> decide
  have hneLegacy : (TransportMode.strictKex == TransportMode.legacy) = false := rfl
  unfold stepDirection
  cases hph : st.phase with
  | postNewKeys => exact absurd hph hphase
  | preKexInit =>
    simp only [hmode, hneKex, hneLegacy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | inInitialKex =>
    simp only [hmode, hneNew, hnePay, hneLegacy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- **Strict KEX first-packet requirement**: in Strict KEX mode, packet 0 must be
`SSH_MSG_KEXINIT`; any other first message is rejected. -/
theorem strictKex_preKexInit_requires_kexInit {code : Byte} (hne : code ≠ msgKexInit) :
    stepDirection (DirectionState.init .strictKex) code = none := by
  have hbeq : (code == msgKexInit) = false := beq_eq_false_iff_ne.mpr hne
  have hneLegacy : (TransportMode.strictKex == TransportMode.legacy) = false := rfl
  simp only [DirectionState.init, stepDirection, hbeq, hneLegacy, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- **Strict KEX sequence-number reset**: processing `SSH_MSG_NEWKEYS` from `.inInitialKex` in
Strict KEX mode always transitions to `.postNewKeys` with `seq = 0`. -/
theorem strictKex_newKeys_resets_seq (seq : ℕ) :
    stepDirection { mode := .strictKex, phase := .inInitialKex, seq } msgNewKeys =
      some { mode := .strictKex, phase := .postNewKeys, seq := 0 } := by
  simp [stepDirection]

/-- **Strict KEX rekey sequence-number reset**: processing `SSH_MSG_NEWKEYS` during a subsequent
rekey (`.postNewKeys`) in Strict KEX mode also resets `seq` to `0`. -/
theorem strictKex_postNewKeys_newKeys_resets_seq (seq : ℕ) :
    stepDirection { mode := .strictKex, phase := .postNewKeys, seq } msgNewKeys =
      some { mode := .strictKex, phase := .postNewKeys, seq := 0 } := by
  simp [stepDirection]

/-- **Strict KEX end-to-end `SSH_MSG_NEWKEYS` reset invariant**: for any trace `pre` followed by
`SSH_MSG_NEWKEYS`, if `runDirection (DirectionState.init .strictKex)` accepts
`pre ++ [msgNewKeys]`, the resulting state is `.postNewKeys` with `seq = 0` unconditionally
(covering both initial key exchange and subsequent rekeying). -/
theorem strictKex_run_ending_newKeys_seq_zero {pre : List Byte} {st : DirectionState}
    (hrun : runDirection (DirectionState.init .strictKex) (pre ++ [msgNewKeys]) = some st) :
    st = { mode := .strictKex, phase := .postNewKeys, seq := 0 } := by
  rw [runDirection_append] at hrun
  simp only [Option.bind_eq_some_iff, runDirection] at hrun
  obtain ⟨⟨mode₁, phase₁, seq₁⟩, hpre, st₂, hnk, hEq⟩ := hrun
  cases hEq
  have hmode₁ : mode₁ = .strictKex := runDirection_mode hpre
  subst hmode₁
  cases phase₁ with
  | postNewKeys =>
    rw [strictKex_postNewKeys_newKeys_resets_seq] at hnk
    exact (Option.some.inj hnk).symm
  | preKexInit =>
    have hneKex : (msgNewKeys == msgKexInit) = false := rfl
    have hneLegacy : (TransportMode.strictKex == TransportMode.legacy) = false := rfl
    simp only [stepDirection, hneKex, hneLegacy, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq] at hnk
  | inInitialKex =>
    rw [strictKex_newKeys_resets_seq] at hnk
    exact (Option.some.inj hnk).symm

/-- In `.postNewKeys` with `seq < 2 ^ 32`, stepping through a non-rekey trace `cs` (containing no
`SSH_MSG_NEWKEYS` in `.strictKex` mode) leaves phase `.postNewKeys` and advances `seq` by
`cs.length` modulo `2 ^ 32`. -/
theorem runDirection_postNewKeys (mode : TransportMode) {seq : ℕ} (hseq : seq < 2 ^ 32)
    (cs : List Byte) (hno : mode = .strictKex → msgNewKeys ∉ cs) :
    runDirection { mode, phase := .postNewKeys, seq } cs =
      some { mode, phase := .postNewKeys, seq := (seq + cs.length) % 2 ^ 32 } := by
  induction cs generalizing seq with
  | nil =>
    simp only [runDirection, List.length_nil, Nat.add_zero, Nat.mod_eq_of_lt hseq]
  | cons c cs ih =>
    have hnotReset : (mode == .strictKex && c == msgNewKeys) = false := by
      cases mode with
      | legacy => rfl
      | strictKex =>
        have hne : c ≠ msgNewKeys := fun h => hno rfl (h ▸ List.mem_cons_self)
        simp [hne]
    have hno' : mode = .strictKex → msgNewKeys ∉ cs := fun hm hmem =>
      hno hm (List.mem_cons_of_mem c hmem)
    simp only [runDirection, stepDirection, hnotReset, Bool.false_eq_true, ↓reduceIte,
      Option.bind_some, List.length_cons]
    rw [ih (seqNext_lt seq) hno']
    simp only [Option.some.injEq, DirectionState.mk.injEq, true_and, seqNext, seqMod]
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-- **Legacy mode ignored-packet shift**: in legacy mode, before `SSH_MSG_NEWKEYS`, injecting `k`
`SSH_MSG_IGNORE` packets shifts the post-`NEWKEYS` sequence number by `+ k` modulo `2 ^ 32`. -/
theorem legacy_ignored_shift_newKeys (seq : ℕ) (k : ℕ) :
    runDirection { mode := .legacy, phase := .inInitialKex, seq }
        (List.replicate k msgIgnore ++ [msgNewKeys]) =
      some { mode := .legacy, phase := .postNewKeys, seq := (seq + k + 1) % 2 ^ 32 } := by
  induction k generalizing seq with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, runDirection, stepDirection,
      beq_self_eq_true, ↓reduceIte, Option.bind_some, seqNext, seqMod, Nat.add_zero]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, runDirection, stepDirection,
      show (msgIgnore == msgNewKeys) = false by decide,
      show isInitialKexPayloadMsg msgIgnore = false by decide,
      isIgnoredTransportMsg_ignore, beq_self_eq_true, Bool.and_self, Bool.false_eq_true,
      ↓reduceIte, Option.bind_some]
    rw [ih (seqNext seq)]
    simp only [Option.some.injEq, DirectionState.mk.injEq, true_and, seqNext, seqMod]
    rw [Nat.add_assoc, Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    omega

/-- **Terrapin sequence-number parity alignment**: shifting a receiver's post-`NEWKEYS` base
sequence number by `+ 1` (from one injected `SSH_MSG_IGNORE` before `NEWKEYS`) makes the `j`-th
received packet use the exact same 32-bit sequence number as the `(j + 1)`-th sent packet. -/
theorem legacy_terrapin_seq_alignment (baseSeq j : ℕ) :
    postNewKeysSeq ((baseSeq + 1) % 2 ^ 32) j = postNewKeysSeq baseSeq (j + 1) := by
  apply Fin.ext
  simp only [postNewKeysSeq, Nat.mod_add_mod]
  congr 1
  omega

end Cslib.Crypto.Protocols.SSH
