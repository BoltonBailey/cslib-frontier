/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
public import CslibFrontier.Crypto.Protocols.SSH.Wire

/-!
# OpenSSH Length-Hiding `chacha20-poly1305@openssh.com`

This module formalizes the OpenSSH dual-key length-hiding authenticated encryption construction
`chacha20-poly1305@openssh.com` (OpenSSH `PROTOCOL.chacha20poly1305`, rev. 1.5, tag `V_9_9_P1`,
Sections `Detailed Construction` and `Packet Handling`), reusing
`CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305`
(`ChaCha20`, `Poly1305`, `poly1305KeyGen`) and instantiating `Cslib.Crypto.NonceCipher` from
`CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic`.

Given 64 bytes of SSH key material split into two independent 32-byte ChaCha20 keys:
* `kMain` (`K_2`, first 32 bytes): derives the per-packet 32-byte Poly1305 one-time key at block
  counter `0` (`poly1305KeyGen kMain nonce`) and encrypts the packet payload at block counter `1`
  (`chacha20Encrypt kMain 1 nonce payload`).
* `kHeader` (`K_1`, second 32 bytes): encrypts the 4-byte packet length field at block counter `0`
  (`chacha20Encrypt kHeader 0 nonce lengthField`).

The per-packet nonce is the 64-bit big-endian SSH packet sequence number encoded into the trailing
8 bytes of a 12-byte IETF ChaCha20 nonce (`0x00000000 ‖ be64(seqno)`), which gives bit-for-bit
identical ChaCha20 initial matrix words `(w12 = counter, w13 = 0, w14, w15)` to DJB 64-bit-counter
ChaCha20 for every counter below `2 ^ 32`. Unlike RFC 8439 [RFC8439] IETF AEAD, the Poly1305 tag
is computed directly over `encLength ‖ encPayload` with no zero-padding or length footer.

## Main definitions

* `Cslib.Crypto.Protocols.SSH.OpenSSHChaChaKey`, `splitOpenSSHKey`, `joinOpenSSHKey`: 64-byte
  OpenSSH key split into `kMain` (`K_2`) and `kHeader` (`K_1`).
* `Cslib.Crypto.Protocols.SSH.seqnoToNonce12`: embedding of the 64-bit big-endian SSH packet
  sequence number into the 12-byte RFC 8439 ChaCha20 nonce format.
* `Cslib.Crypto.Protocols.SSH.OpenSSHPacketPlaintext`, `OpenSSHPacketCiphertext`: structured
  packet plaintext `(lengthField, payload)` and ciphertext `(encLength, encPayload, tag)`.
* `Cslib.Crypto.Protocols.SSH.sshChaChaPolyKey`, `sshChaChaEncryptLength`, `sshChaChaSeal`,
  `sshChaChaOpen`: OpenSSH `chacha20-poly1305@openssh.com` per-packet key derivation, length
  encryption, sealing, and authenticated opening.
* `Cslib.Crypto.Protocols.SSH.sshChaChaNonceCipher`: canonical `Cslib.Crypto.NonceCipher`
  instantiation indexed by 32-bit SSH sequence numbers `Fin (2 ^ 32)`.

## Main results

* `Cslib.Crypto.Protocols.SSH.splitOpenSSHKey_join`, `joinOpenSSHKey_split`: key-splitting
  round-trip laws.
* `Cslib.Crypto.Protocols.SSH.seqnoToNonce12_prefix_zero`, `seqnoToNonce12_injective_lt`:
  zero high-counter word and injectivity of sequence-number nonces.
* `Cslib.Crypto.Protocols.SSH.sshChaChaEncryptLength_involutive`: length encryption is an
  involution.
* `Cslib.Crypto.Protocols.SSH.sshChaChaOpen_seal`,
  `sshChaChaOpen_eq_none_of_tag_ne`, `sshChaChaOpen_eq_some_iff`,
  `sshChaChaOpen_eq_some_iff_eq_seal`: exact round-trip, tag-mismatch rejection, and deterministic
  AEAD characterization.
* `Cslib.Crypto.Protocols.SSH.correct_sshChaChaNonceCipher`,
  `tidy_sshChaChaNonceCipher`: `NonceCipher.Correct` and `NonceCipher.Tidy` certificates.

## References

* OpenSSH, *PROTOCOL.chacha20poly1305: ChaCha20-Poly1305 Authenticated Encryption for SSH*,
  rev. 1.5 (`2020/02/21`, `openssh-portable` tag `V_9_9_P1`), Sections `Detailed Construction`
  and `Packet Handling` (lines 31-82).
* [Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439,
  June 2018][RFC8439], Sections 2.3–2.6.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 5.5 and 9.5.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib.Crypto Cslib.Crypto.ChaCha20 Cslib.Crypto.Poly1305 Cslib.Crypto.ChaCha20Poly1305

/-! ### 1. OpenSSH dual-key schedule (`K_2`, `K_1`) and sequence-number nonce -/

/-- The 64-byte OpenSSH `chacha20-poly1305@openssh.com` key split into two independent 32-byte
ChaCha20 keys: `kMain` (`K_2`, first 32 bytes) for payload encryption and Poly1305 OTK derivation,
and `kHeader` (`K_1`, second 32 bytes) for 4-byte packet-length encryption. -/
@[ext]
structure OpenSSHChaChaKey where
  /-- Main key `K_2` (bytes `0..31` of SSH key material): payload encryption and Poly1305 OTK. -/
  kMain : FixedBytes 32
  /-- Header key `K_1` (bytes `32..63` of SSH key material): 4-byte packet-length encryption. -/
  kHeader : FixedBytes 32

/-- Split 64 bytes of SSH symmetric key material into `kMain = key[0..31]` (`K_2`) and
`kHeader = key[32..63]` (`K_1`). -/
def splitOpenSSHKey (key64 : FixedBytes 64) : OpenSSHChaChaKey where
  kMain i := key64 ⟨i.val, by omega⟩
  kHeader i := key64 ⟨32 + i.val, by omega⟩

/-- Reassemble `kMain` (`K_2`) and `kHeader` (`K_1`) into a single 64-byte key. -/
def joinOpenSSHKey (key : OpenSSHChaChaKey) : FixedBytes 64 := fun i =>
  if h : i.val < 32 then key.kMain ⟨i.val, h⟩
  else key.kHeader ⟨i.val - 32, by omega⟩

/-- Splitting a joined `OpenSSHChaChaKey` recovers the original pair `(kMain, kHeader)`. -/
@[simp, scoped grind =]
theorem splitOpenSSHKey_join (key : OpenSSHChaChaKey) :
    splitOpenSSHKey (joinOpenSSHKey key) = key := by
  ext i
  · simp only [splitOpenSSHKey, joinOpenSSHKey, i.isLt, ↓reduceDIte]
  · have hge : ¬ (32 + i.val < 32) := by omega
    simp only [splitOpenSSHKey, joinOpenSSHKey, hge, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Joining a split 64-byte key recovers the original 64 bytes. -/
@[simp, scoped grind =]
theorem joinOpenSSHKey_split (key64 : FixedBytes 64) :
    joinOpenSSHKey (splitOpenSSHKey key64) = key64 := by
  funext i
  dsimp only [joinOpenSSHKey, splitOpenSSHKey]
  split_ifs with h
  · rfl
  · congr 1
    exact Fin.ext (by dsimp only; omega)

/-- Encode an SSH packet sequence number `seqno` as the 12-byte ChaCha20 nonce
`0x00000000 ‖ be64(seqno mod 2^64)`. In RFC 8439 ChaCha20 (`initState`), bytes `0..3` populate
word `w13 = 0` (matching the high 32 bits of DJB ChaCha20's 64-bit block counter for counter
`< 2 ^ 32`), and bytes `4..11` populate words `w14, w15` with `be64(seqno)`. -/
def seqnoToNonce12 (seqno : ℕ) : FixedBytes 12 :=
  natToFixedBytesBE 12 (seqno % 2 ^ 64)

/-- The first four bytes of `seqnoToNonce12 seqno` are always `0x00`, so ChaCha20 state word `w13`
is `0`. -/
@[simp, scoped grind =]
theorem seqnoToNonce12_prefix_zero (seqno : ℕ) (i : Fin 12) (hi : i.val < 4) :
    seqnoToNonce12 seqno i = 0 := by
  apply Fin.ext
  dsimp only [seqnoToNonce12, natToFixedBytesBE]
  have hlt : seqno % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hpow : 2 ^ 64 ≤ 2 ^ (8 * (12 - 1 - i.val)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv : (seqno % 2 ^ 64) / 2 ^ (8 * (12 - 1 - i.val)) = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)
  simp only [hdiv, Nat.zero_mod, Fin.val_zero]

/-- In `ChaCha20.initState`, `seqnoToNonce12 seqno` sets word `w13` to `0`. -/
@[simp, scoped grind =]
theorem initState_seqnoToNonce12_w13 (key : FixedBytes 32) (counter seqno : ℕ) :
    (initState key counter (seqnoToNonce12 seqno)).w13 = 0 := by
  have h0 : seqnoToNonce12 seqno ⟨0, by decide⟩ = 0 :=
    seqnoToNonce12_prefix_zero seqno ⟨0, by decide⟩ (by decide)
  have h1 : seqnoToNonce12 seqno ⟨1, by decide⟩ = 0 :=
    seqnoToNonce12_prefix_zero seqno ⟨1, by decide⟩ (by decide)
  have h2 : seqnoToNonce12 seqno ⟨2, by decide⟩ = 0 :=
    seqnoToNonce12_prefix_zero seqno ⟨2, by decide⟩ (by decide)
  have h3 : seqnoToNonce12 seqno ⟨3, by decide⟩ = 0 :=
    seqnoToNonce12_prefix_zero seqno ⟨3, by decide⟩ (by decide)
  simp only [initState, loadLE32, h0, h1, h2, h3, Fin.val_zero]

/-- `seqnoToNonce12` is injective on 64-bit sequence numbers (`< 2 ^ 64`). -/
theorem seqnoToNonce12_injective_lt {s₁ s₂ : ℕ} (h₁ : s₁ < 2 ^ 64) (h₂ : s₂ < 2 ^ 64)
    (heq : seqnoToNonce12 s₁ = seqnoToNonce12 s₂) : s₁ = s₂ := by
  have hlt₁ : s₁ < 256 ^ 12 := lt_trans h₁ (by decide)
  have hlt₂ : s₂ < 256 ^ 12 := lt_trans h₂ (by decide)
  have hos₁ : os2ip (seqnoToNonce12 s₁).toList = s₁ := by
    simp only [seqnoToNonce12, Nat.mod_eq_of_lt h₁, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hlt₁]
  have hos₂ : os2ip (seqnoToNonce12 s₂).toList = s₂ := by
    simp only [seqnoToNonce12, Nat.mod_eq_of_lt h₂, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hlt₂]
  rw [← hos₁, ← hos₂, heq]

/-! ### 2. OpenSSH length-hiding packet plaintext, ciphertext, seal, and open -/

/-- Structured plaintext of an OpenSSH `chacha20-poly1305@openssh.com` binary packet: the 4-byte
big-endian `packet_length` header and the packet body (`padding_length ‖ payload ‖ padding`). -/
@[ext]
structure OpenSSHPacketPlaintext where
  /-- 4-byte big-endian `packet_length` header (encrypted under `kHeader`). -/
  lengthField : FixedBytes 4
  /-- Packet body `padding_length ‖ payload ‖ random_padding` (encrypted under `kMain`). -/
  payload : List Byte

/-- Structured ciphertext of an OpenSSH `chacha20-poly1305@openssh.com` binary packet: the
4-byte encrypted length, the encrypted packet body, and the 16-byte Poly1305 tag over
`encLength ‖ encPayload`. -/
@[ext]
structure OpenSSHPacketCiphertext where
  /-- 4-byte ChaCha20-encrypted `packet_length` under `kHeader` at counter `0`. -/
  encLength : FixedBytes 4
  /-- ChaCha20-encrypted packet body under `kMain` at counter `1`. -/
  encPayload : List Byte
  /-- 16-byte Poly1305 tag over `encLength.toList ++ encPayload`. -/
  tag : FixedBytes 16

/-- Construct an `OpenSSHPacketPlaintext` directly from an RFC 4253 `BinaryPacket`. -/
def OpenSSHPacketPlaintext.ofBinaryPacket (pkt : BinaryPacket) : OpenSSHPacketPlaintext where
  lengthField := pkt.encodeHeader
  payload := pkt.encodeBody

/-- Per-packet 32-byte Poly1305 one-time key derived from `kMain` (`K_2`) at counter `0` and
sequence number `seqno` (reusing `Cslib.Crypto.ChaCha20Poly1305.poly1305KeyGen`). -/
def sshChaChaPolyKey (key : OpenSSHChaChaKey) (seqno : ℕ) : FixedBytes 32 :=
  poly1305KeyGen key.kMain (seqnoToNonce12 seqno)

/-- Encrypt (or decrypt) the 4-byte SSH packet-length field using `kHeader` (`K_1`) at block
counter `0` and nonce `seqnoToNonce12 seqno`. -/
def sshChaChaEncryptLength (key : OpenSSHChaChaKey) (seqno : ℕ) (lenField : FixedBytes 4) :
    FixedBytes 4 :=
  FixedBytes.ofListExact
    (chacha20Encrypt key.kHeader 0 (seqnoToNonce12 seqno) lenField.toList)
    (by simp only [length_chacha20Encrypt, FixedBytes.length_toList])

/-- Byte-list view of `sshChaChaEncryptLength`. -/
@[simp, scoped grind =]
theorem toList_sshChaChaEncryptLength (key : OpenSSHChaChaKey) (seqno : ℕ)
    (lenField : FixedBytes 4) :
    (sshChaChaEncryptLength key seqno lenField).toList =
      chacha20Encrypt key.kHeader 0 (seqnoToNonce12 seqno) lenField.toList :=
  FixedBytes.toList_ofListExact _ _

/-- `sshChaChaEncryptLength` is an involution. -/
@[simp, scoped grind =]
theorem sshChaChaEncryptLength_involutive (key : OpenSSHChaChaKey) (seqno : ℕ)
    (lenField : FixedBytes 4) :
    sshChaChaEncryptLength key seqno (sshChaChaEncryptLength key seqno lenField) = lenField := by
  have hlist : (sshChaChaEncryptLength key seqno
      (sshChaChaEncryptLength key seqno lenField)).toList = lenField.toList := by
    simp only [toList_sshChaChaEncryptLength, chacha20Encrypt_involutive]
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) hlist
  simpa only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] using hi

/-- OpenSSH `chacha20-poly1305@openssh.com` authenticated packet sealing:
1. Encrypt the 4-byte length field under `kHeader` (`K_1`), counter `0`.
2. Encrypt the packet body under `kMain` (`K_2`), counter `1`.
3. Compute the 16-byte Poly1305 tag under `poly1305KeyGen kMain nonce` directly over
   `encLength ‖ encPayload`. -/
def sshChaChaSeal (key : OpenSSHChaChaKey) (seqno : ℕ) (pt : OpenSSHPacketPlaintext) :
    OpenSSHPacketCiphertext :=
  let encLength := sshChaChaEncryptLength key seqno pt.lengthField
  let encPayload := chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) pt.payload
  let tag := poly1305Mac (sshChaChaPolyKey key seqno) (encLength.toList ++ encPayload)
  { encLength, encPayload, tag }

/-- OpenSSH `chacha20-poly1305@openssh.com` authenticated packet opening: verifies the Poly1305
tag over `encLength ‖ encPayload` BEFORE decrypting the length field and payload. -/
def sshChaChaOpen (key : OpenSSHChaChaKey) (seqno : ℕ) (ct : OpenSSHPacketCiphertext) :
    Option OpenSSHPacketPlaintext :=
  if poly1305Verify (sshChaChaPolyKey key seqno) (ct.encLength.toList ++ ct.encPayload) ct.tag then
    some
      { lengthField := sshChaChaEncryptLength key seqno ct.encLength
        payload := chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) ct.encPayload }
  else
    none

/-- Sealing preserves the byte length of the packet payload. -/
@[simp, scoped grind =]
theorem length_sshChaChaSeal_encPayload (key : OpenSSHChaChaKey) (seqno : ℕ)
    (pt : OpenSSHPacketPlaintext) :
    (sshChaChaSeal key seqno pt).encPayload.length = pt.payload.length :=
  length_chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) pt.payload

/-- **AEAD round-trip correctness**: opening a sealed OpenSSH packet under the same key and
sequence number recovers the exact length field and payload. -/
@[simp, scoped grind =]
theorem sshChaChaOpen_seal (key : OpenSSHChaChaKey) (seqno : ℕ) (pt : OpenSSHPacketPlaintext) :
    sshChaChaOpen key seqno (sshChaChaSeal key seqno pt) = some pt := by
  simp only [sshChaChaOpen, sshChaChaSeal, poly1305Verify_poly1305Mac, ↓reduceIte,
    sshChaChaEncryptLength_involutive, chacha20Encrypt_involutive]

/-- **Tag-mismatch rejection**: any ciphertext whose Poly1305 tag disagrees with `poly1305Mac` is
rejected with `none`. -/
theorem sshChaChaOpen_eq_none_of_tag_ne (key : OpenSSHChaChaKey) (seqno : ℕ)
    (ct : OpenSSHPacketCiphertext)
    (hne : ct.tag ≠
      poly1305Mac (sshChaChaPolyKey key seqno) (ct.encLength.toList ++ ct.encPayload)) :
    sshChaChaOpen key seqno ct = none := by
  have hfalse : poly1305Verify (sshChaChaPolyKey key seqno)
      (ct.encLength.toList ++ ct.encPayload) ct.tag = false :=
    (poly1305Verify_eq_false_iff _ _ _).2 hne.symm
  simp only [sshChaChaOpen, hfalse, Bool.false_eq_true, ↓reduceIte]

/-- Exact characterization of when `sshChaChaOpen` accepts and returns `some pt`. -/
theorem sshChaChaOpen_eq_some_iff (key : OpenSSHChaChaKey) (seqno : ℕ)
    (ct : OpenSSHPacketCiphertext) (pt : OpenSSHPacketPlaintext) :
    sshChaChaOpen key seqno ct = some pt ↔
      poly1305Mac (sshChaChaPolyKey key seqno) (ct.encLength.toList ++ ct.encPayload) = ct.tag ∧
        sshChaChaEncryptLength key seqno ct.encLength = pt.lengthField ∧
        chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) ct.encPayload = pt.payload := by
  unfold sshChaChaOpen
  by_cases hv : poly1305Verify (sshChaChaPolyKey key seqno)
      (ct.encLength.toList ++ ct.encPayload) ct.tag = true
  · have htag := (poly1305Verify_eq_true_iff _ _ _).1 hv
    cases pt with
    | mk len pay =>
      simp only [hv, ↓reduceIte, Option.some.injEq, OpenSSHPacketPlaintext.mk.injEq, htag,
        true_and]
  · have hne : poly1305Mac (sshChaChaPolyKey key seqno)
        (ct.encLength.toList ++ ct.encPayload) ≠ ct.tag :=
      fun h => hv ((poly1305Verify_eq_true_iff _ _ _).2 h)
    simp only [hv, ↓reduceIte, reduceCtorEq, hne, false_and]

/-- **Exact deterministic AEAD characterization**: `sshChaChaOpen` returns `some pt` if and only if
`ct` is identically `sshChaChaSeal key seqno pt`. -/
theorem sshChaChaOpen_eq_some_iff_eq_seal (key : OpenSSHChaChaKey) (seqno : ℕ)
    (ct : OpenSSHPacketCiphertext) (pt : OpenSSHPacketPlaintext) :
    sshChaChaOpen key seqno ct = some pt ↔ ct = sshChaChaSeal key seqno pt := by
  rw [sshChaChaOpen_eq_some_iff]
  constructor
  · rintro ⟨htag, hlen, hpay⟩
    cases ct with
    | mk encLen encPay tg =>
      cases pt with
      | mk len pay =>
        dsimp only at htag hlen hpay
        have hlen' : encLen = sshChaChaEncryptLength key seqno len := by
          rw [← hlen, sshChaChaEncryptLength_involutive]
        have hpay' : encPay = chacha20Encrypt key.kMain 1 (seqnoToNonce12 seqno) pay := by
          rw [← hpay, chacha20Encrypt_involutive]
        subst hlen' hpay'
        exact congrArg (OpenSSHPacketCiphertext.mk _ _) htag.symm
  · rintro rfl
    simp only [sshChaChaSeal, sshChaChaEncryptLength_involutive, chacha20Encrypt_involutive,
      and_self]

/-! ### 3. Canonical `NonceCipher` instantiation -/

/-- Canonical `Cslib.Crypto.NonceCipher` view of OpenSSH `chacha20-poly1305@openssh.com` indexed
by 32-bit SSH sequence numbers `Fin (2 ^ 32)`. -/
def sshChaChaNonceCipher :
    NonceCipher OpenSSHChaChaKey OpenSSHPacketPlaintext Unit OpenSSHPacketCiphertext
      (Fin (2 ^ 32)) where
  encrypt key pt _ seqno := sshChaChaSeal key seqno.val pt
  decrypt key ct _ seqno := sshChaChaOpen key seqno.val ct

/-- `sshChaChaNonceCipher` satisfies `NonceCipher.Correct`. -/
theorem correct_sshChaChaNonceCipher : sshChaChaNonceCipher.Correct := by
  intro key pt _ seqno
  simp only [sshChaChaNonceCipher, sshChaChaOpen_seal]

/-- `sshChaChaNonceCipher` satisfies `NonceCipher.Tidy`. -/
theorem tidy_sshChaChaNonceCipher : sshChaChaNonceCipher.Tidy := by
  intro key ct _ seqno pt h
  simp only [sshChaChaNonceCipher] at h ⊢
  exact ((sshChaChaOpen_eq_some_iff_eq_seal key seqno.val ct pt).mp h).symm

end Cslib.Crypto.Protocols.SSH
