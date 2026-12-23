/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Curve25519
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Crypto.Protocols.SSH.Wire

/-!
# SSH Post-Quantum Hybrid Key Exchange (RFC 10042 / RFC 9941)

This module formalizes the byte-level specification of SSH post-quantum/traditional hybrid key
exchange methods:

* `mlkem768x25519-sha256` (IETF RFC 10042, Sections 2.1-2.2, 2.3.3, 2.4, and 2.5, combining NIST
  FIPS 203 [NISTFIPS203] ML-KEM-768 and RFC 7748 [LangleyHamburgTurner2016] X25519 with
  FIPS 180-4 [NISTFIPS1804] SHA-256).
* `sntrup761x25519-sha512` (IETF RFC 9941, Section 3, combining Streamlined NTRU Prime
  `sntrup761` and X25519 with SHA-512).

In both methods:
1. The client sends `SSH_MSG_KEX_HYBRID_INIT` (code `30`) carrying `C_INIT = C_PK2 ‖ C_PK1`
   (post-quantum encapsulation key followed by 32-byte X25519 ephemeral public key).
2. The server replies with `SSH_MSG_KEX_HYBRID_REPLY` (code `31`) carrying host key `K_S`,
   `S_REPLY = S_CT2 ‖ S_PK1` (post-quantum ciphertext followed by 32-byte X25519 public key), and
   a host-key signature over the exchange hash `H`.
3. Both peers verify that the X25519 shared secret is not the all-zero 32-byte string (small-order
   rejection) and compute the combined shared secret `K = HASH(K_PQ ‖ K_CL)`.
4. The exchange hash `H = HASH(string(V_C) ‖ string(V_S) ‖ string(I_C) ‖ string(I_S) ‖ string(K_S) ‖
   string(C_INIT) ‖ string(S_REPLY) ‖ string(K))` encodes `K` as an SSH `string` (not `mpint`),
   and transport keys follow RFC 4253 Section 7.2 key derivation with `string(K)`.

## Main definitions

* `Cslib.Crypto.Protocols.SSH.HybridKexMethod`, `mlkem768x25519Sha256`, `sntrup761x25519Sha512`:
  method parameter records and canonical RFC 10042 / RFC 9941 instantiations.
* `Cslib.Crypto.Protocols.SSH.HybridClientInit`, `encodeCInit`, `decodeCInit`,
  `HybridServerReply`, `encodeSReply`, `decodeSReply`: concatenated hybrid KEX wire payloads.
* `Cslib.Crypto.Protocols.SSH.isAllZeroBytes`, `combineSharedSecret`: combined secret derivation
  `K = HASH(K_PQ ‖ K_CL)` with all-zero classical shared-secret rejection.
* `Cslib.Crypto.Protocols.SSH.ExchangeHashInput`, `encodeExchangeHashInput`, `computeExchangeHash`:
  8-field RFC 10042 / RFC 9941 exchange hash framing.
* `Cslib.Crypto.Protocols.SSH.KeyLabel`, `deriveKeyInitial`, `deriveKeyExpand`, `deriveKey64`:
  RFC 4253 Section 7.2 key derivation and 64-byte OpenSSH ChaCha20-Poly1305 key expansion.

## Main results

* `Cslib.Crypto.Protocols.SSH.decodeCInit_encodeCInit`, `decodeSReply_encodeSReply`,
  `encodeCInit_injective`, `encodeSReply_injective`: round-trip and injectivity of `C_INIT` and
  `S_REPLY` framing.
* `Cslib.Crypto.Protocols.SSH.combineSharedSecret_eq_none_of_allZeroCL`: all-zero X25519 shared
  secrets are unconditionally rejected.
* `Cslib.Crypto.Protocols.SSH.encodeExchangeHashInput_injective`: unconditional 8-field
  transcript injectivity of `encodeExchangeHashInput`.
* `Cslib.Crypto.Protocols.SSH.KeyLabel.toByte_injective`, `deriveKeyInitialInput_injective`:
  domain separation across SSH key labels `'A'`–`'F'`.
* `Cslib.Crypto.Protocols.SSH.hybridKex_x25519_agreement`,
  `Cslib.Crypto.Protocols.SSH.hybridKex_mlkem_x25519_agreement`: honest client–server agreement
  reusing `Cslib.Crypto.Curve25519.x25519_dh_comm` and
  `Cslib.Crypto.MLKEM.kemDecaps_encrypt_of_noise_le`.

## References

* P. Kampanakis, D. Stebila, and T. Hansen, *Post-Quantum/Traditional Hybrid Key Exchange with
  the Module-Lattice-Based Key-Encapsulation Mechanism for Use in SSH*, IETF RFC 10042,
  August 2026, Sections 2.1-2.2, 2.3.3 (`mlkem768x25519-sha256`), 2.4, and 2.5.
* M. Friedl, J. Mojzis, and S. Josefsson, *Secure Shell (SSH) Key Exchange Method Using Hybrid
  Streamlined NTRU Prime sntrup761 and X25519 with SHA-512: sntrup761x25519-sha512*, IETF
  RFC 9941, April 2026, Section 3.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Section 6.1.
* [National Institute of Standards and Technology, *Secure Hash Standard*, FIPS PUB 180-4,
  August 2015][NISTFIPS1804].
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, FIPS 203][NISTFIPS203],
  Section 7.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib.Crypto Cslib.Crypto.SHA2 Cslib.Crypto.Curve25519

/-! ### 1. Hybrid KEX method parameters (RFC 10042 & RFC 9941) -/

/-- Parameter bundle for an SSH post-quantum/classical hybrid key-exchange method
`K = HASH(K_PQ ‖ K_CL)` with concatenated `C_INIT = C_PK2 ‖ C_PK1` and
`S_REPLY = S_CT2 ‖ S_PK1`. -/
structure HybridKexMethod where
  /-- Wire algorithm name negotiated in `SSH_MSG_KEXINIT`. -/
  name : String
  /-- Byte length of the post-quantum encapsulation key `C_PK2`. -/
  pqEkLen : ℕ
  /-- Byte length of the post-quantum ciphertext `S_CT2`. -/
  pqCtLen : ℕ
  /-- Byte length of the post-quantum shared secret `K_PQ`. -/
  pqSsLen : ℕ
  /-- Byte length of the classical public key (`C_PK1` and `S_PK1`). -/
  clPkLen : ℕ
  /-- Byte length of the classical shared secret `K_CL`. -/
  clSsLen : ℕ
  /-- Hash function `HASH` returning fixed-length digest bytes. -/
  hashBytes : List Byte → List Byte
  /-- Output byte length of `hashBytes`. -/
  hashLen : ℕ

/-- RFC 10042 `mlkem768x25519-sha256`: ML-KEM-768 (`1184`-byte `ek`, `1088`-byte `ct`, `32`-byte
shared secret) combined with X25519 (`32`-byte public keys and shared secret) via SHA-256. -/
def mlkem768x25519Sha256 : HybridKexMethod where
  name := "mlkem768x25519-sha256"
  pqEkLen := 1184
  pqCtLen := 1088
  pqSsLen := 32
  clPkLen := 32
  clSsLen := 32
  hashBytes := sha256Bytes
  hashLen := 32

/-- RFC 9941 `sntrup761x25519-sha512`: `sntrup761` (`1158`-byte `ek`, `1039`-byte `ct`, `32`-byte
shared secret) combined with X25519 (`32`-byte public keys and shared secret) via SHA-512. -/
def sntrup761x25519Sha512 : HybridKexMethod where
  name := "sntrup761x25519-sha512"
  pqEkLen := 1158
  pqCtLen := 1039
  pqSsLen := 32
  clPkLen := 32
  clSsLen := 32
  hashBytes := sha512Bytes
  hashLen := 64

/-- `mlkem768x25519Sha256.hashBytes` always outputs 32 bytes. -/
@[simp, scoped grind =]
theorem length_mlkem768x25519Sha256_hashBytes (bs : List Byte) :
    (mlkem768x25519Sha256.hashBytes bs).length = mlkem768x25519Sha256.hashLen :=
  length_sha256Bytes bs

/-- `sntrup761x25519Sha512.hashBytes` always outputs 64 bytes. -/
@[simp, scoped grind =]
theorem length_sntrup761x25519Sha512_hashBytes (bs : List Byte) :
    (sntrup761x25519Sha512.hashBytes bs).length = sntrup761x25519Sha512.hashLen :=
  length_sha512Bytes bs

/-! ### 2. `C_INIT`, `S_REPLY`, and SSH hybrid KEX message framing -/

/-- Client hybrid key-exchange initialization payload `C_INIT = C_PK2 ‖ C_PK1`. -/
@[ext]
structure HybridClientInit where
  /-- Post-quantum encapsulation key `C_PK2`. -/
  pqEk : List Byte
  /-- Classical ephemeral public key `C_PK1` (32-byte X25519 `u`-coordinate). -/
  clPk : List Byte
  deriving DecidableEq, Repr

/-- Server hybrid key-exchange reply payload `S_REPLY = S_CT2 ‖ S_PK1`. -/
@[ext]
structure HybridServerReply where
  /-- Post-quantum ciphertext `S_CT2`. -/
  pqCt : List Byte
  /-- Classical ephemeral public key `S_PK1` (32-byte X25519 `u`-coordinate). -/
  clPk : List Byte
  deriving DecidableEq, Repr

/-- Encode `C_INIT = C_PK2 ‖ C_PK1`. -/
def encodeCInit (c : HybridClientInit) : List Byte :=
  c.pqEk ++ c.clPk

/-- Decode `C_INIT` according to method `m`, checking exact total length `m.pqEkLen + m.clPkLen`. -/
def decodeCInit (m : HybridKexMethod) (raw : List Byte) : Option HybridClientInit :=
  if raw.length = m.pqEkLen + m.clPkLen then
    some { pqEk := raw.take m.pqEkLen, clPk := raw.drop m.pqEkLen }
  else
    none

/-- Encode `S_REPLY = S_CT2 ‖ S_PK1`. -/
def encodeSReply (s : HybridServerReply) : List Byte :=
  s.pqCt ++ s.clPk

/-- Decode `S_REPLY` according to method `m`, checking exact total length `m.pqCtLen + m.clPkLen`.
-/
def decodeSReply (m : HybridKexMethod) (raw : List Byte) : Option HybridServerReply :=
  if raw.length = m.pqCtLen + m.clPkLen then
    some { pqCt := raw.take m.pqCtLen, clPk := raw.drop m.pqCtLen }
  else
    none

/-- Exact byte length of `encodeCInit`. -/
@[simp, scoped grind =]
theorem length_encodeCInit (c : HybridClientInit) :
    (encodeCInit c).length = c.pqEk.length + c.clPk.length :=
  List.length_append

/-- Exact byte length of `encodeSReply`. -/
@[simp, scoped grind =]
theorem length_encodeSReply (s : HybridServerReply) :
    (encodeSReply s).length = s.pqCt.length + s.clPk.length :=
  List.length_append

/-- Round-trip decoding of `encodeCInit` when component lengths match `m`. -/
@[scoped grind =]
theorem decodeCInit_encodeCInit (m : HybridKexMethod) (c : HybridClientInit)
    (hpq : c.pqEk.length = m.pqEkLen) (hcl : c.clPk.length = m.clPkLen) :
    decodeCInit m (encodeCInit c) = some c := by
  simp only [decodeCInit, encodeCInit, List.length_append, hpq, hcl, ↓reduceIte,
    List.take_left' hpq, List.drop_left' hpq]

/-- Round-trip decoding of `encodeSReply` when component lengths match `m`. -/
@[scoped grind =]
theorem decodeSReply_encodeSReply (m : HybridKexMethod) (s : HybridServerReply)
    (hpq : s.pqCt.length = m.pqCtLen) (hcl : s.clPk.length = m.clPkLen) :
    decodeSReply m (encodeSReply s) = some s := by
  simp only [decodeSReply, encodeSReply, List.length_append, hpq, hcl, ↓reduceIte,
    List.take_left' hpq, List.drop_left' hpq]

/-- `encodeCInit` is injective on values with equal PQ key lengths. -/
theorem encodeCInit_injective {c₁ c₂ : HybridClientInit}
    (hpq : c₁.pqEk.length = c₂.pqEk.length) (heq : encodeCInit c₁ = encodeCInit c₂) :
    c₁ = c₂ := by
  obtain ⟨h1, h2⟩ := List.append_inj heq hpq
  exact HybridClientInit.ext h1 h2

/-- `encodeSReply` is injective on values with equal PQ ciphertext lengths. -/
theorem encodeSReply_injective {s₁ s₂ : HybridServerReply}
    (hpq : s₁.pqCt.length = s₂.pqCt.length) (heq : encodeSReply s₁ = encodeSReply s₂) :
    s₁ = s₂ := by
  obtain ⟨h1, h2⟩ := List.append_inj heq hpq
  exact HybridServerReply.ext h1 h2

/-! ### 3. Combined shared secret `K = HASH(K_PQ ‖ K_CL)` with all-zero check -/

/-- Test whether every byte in `bs` is `0x00` (used to reject X25519 small-subgroup all-zero
shared secrets per RFC 7748 Section 6.1 and RFC 10042). -/
def isAllZeroBytes (bs : List Byte) : Bool :=
  bs.all (· == 0)

/-- Compute the RFC 10042 / RFC 9941 combined shared secret `K = HASH(K_PQ ‖ K_CL)`, rejecting
wrong component lengths or an all-zero classical shared secret `K_CL`. -/
def combineSharedSecret (m : HybridKexMethod) (ssPQ ssCL : List Byte) : Option (List Byte) :=
  if ssPQ.length = m.pqSsLen ∧ ssCL.length = m.clSsLen ∧ isAllZeroBytes ssCL = false then
    some (m.hashBytes (ssPQ ++ ssCL))
  else
    none

/-- **Small-order rejection**: an all-zero classical shared secret is always rejected by
`combineSharedSecret`. -/
@[simp, scoped grind =]
theorem combineSharedSecret_eq_none_of_allZeroCL (m : HybridKexMethod) (ssPQ ssCL : List Byte)
    (hzero : isAllZeroBytes ssCL = true) :
    combineSharedSecret m ssPQ ssCL = none := by
  simp only [combineSharedSecret, hzero, Bool.true_eq_false, and_false, ↓reduceIte]

/-- Successful `combineSharedSecret` under `mlkem768x25519Sha256` yields a 32-byte digest. -/
theorem length_combineSharedSecret_mlkem {ssPQ ssCL K : List Byte}
    (h : combineSharedSecret mlkem768x25519Sha256 ssPQ ssCL = some K) :
    K.length = 32 := by
  simp only [combineSharedSecret] at h
  split_ifs at h
  cases h
  exact length_sha256Bytes _

/-- Successful `combineSharedSecret` under `sntrup761x25519Sha512` yields a 64-byte digest. -/
theorem length_combineSharedSecret_sntrup {ssPQ ssCL K : List Byte}
    (h : combineSharedSecret sntrup761x25519Sha512 ssPQ ssCL = some K) :
    K.length = 64 := by
  simp only [combineSharedSecret] at h
  split_ifs at h
  cases h
  exact length_sha512Bytes _

/-! ### 4. Exchange hash `H` and RFC 4253 Section 7.2 key derivation -/

/-- The eight SSH-`string`-framed fields hashed into the RFC 10042 / RFC 9941 exchange hash `H`. -/
@[ext]
structure ExchangeHashInput where
  /-- Client identification string `V_C` (without CR and LF). -/
  vC : List Byte
  /-- Server identification string `V_S` (without CR and LF). -/
  vS : List Byte
  /-- Payload of the client's `SSH_MSG_KEXINIT` packet `I_C`. -/
  iC : List Byte
  /-- Payload of the server's `SSH_MSG_KEXINIT` packet `I_S`. -/
  iS : List Byte
  /-- Server public host key blob `K_S`. -/
  kS : List Byte
  /-- Client hybrid KEX init string `C_INIT = C_PK2 ‖ C_PK1`. -/
  cInit : List Byte
  /-- Server hybrid KEX reply string `S_REPLY = S_CT2 ‖ S_PK1`. -/
  sReply : List Byte
  /-- Combined shared secret `K = HASH(K_PQ ‖ K_CL)`, encoded as SSH `string` (not `mpint`). -/
  sharedK : List Byte
  deriving DecidableEq, Repr

/-- Serialize all eight fields of `ExchangeHashInput` as concatenated RFC 4251 `string`s
(`encodeSSHString`), returning `none` if any field reaches `2 ^ 32` bytes. -/
def encodeExchangeHashInput (inp : ExchangeHashInput) : Option (List Byte) :=
  (encodeSSHString inp.vC).bind fun f1 =>
  (encodeSSHString inp.vS).bind fun f2 =>
  (encodeSSHString inp.iC).bind fun f3 =>
  (encodeSSHString inp.iS).bind fun f4 =>
  (encodeSSHString inp.kS).bind fun f5 =>
  (encodeSSHString inp.cInit).bind fun f6 =>
  (encodeSSHString inp.sReply).bind fun f7 =>
  (encodeSSHString inp.sharedK).map fun f8 =>
    f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7 ++ f8

/-- Compute the RFC 10042 / RFC 9941 exchange hash `H = HASH(encodeExchangeHashInput inp)`. -/
def computeExchangeHash (m : HybridKexMethod) (inp : ExchangeHashInput) : Option (List Byte) :=
  (encodeExchangeHashInput inp).map m.hashBytes

/-- **Unconditional 8-field transcript injectivity**: equal `encodeExchangeHashInput`
serializations uniquely determine all eight exchange-hash fields
`(V_C, V_S, I_C, I_S, K_S, C_INIT, S_REPLY, K)`. -/
theorem encodeExchangeHashInput_injective {inp₁ inp₂ : ExchangeHashInput} {out : List Byte}
    (h₁ : encodeExchangeHashInput inp₁ = some out)
    (h₂ : encodeExchangeHashInput inp₂ = some out) :
    inp₁ = inp₂ := by
  cases inp₁ with
  | mk vc1 vs1 ic1 is1 ks1 ci1 sr1 k1 =>
    cases inp₂ with
    | mk vc2 vs2 ic2 is2 ks2 ci2 sr2 k2 =>
      simp only [encodeExchangeHashInput, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨e1, he1, e2, he2, e3, he3, e4, he4, e5, he5, e6, he6, e7, he7, e8, he8, hEq1⟩ := h₁
      obtain ⟨f1, hf1, f2, hf2, f3, hf3, f4, hf4, f5, hf5, f6, hf6, f7, hf7, f8, hf8, hEq2⟩ := h₂
      have hcat := hEq1.trans hEq2.symm
      simp only [List.append_assoc] at hcat
      obtain ⟨rfl, t1⟩ := encodeSSHString_append_inj he1 hf1 hcat
      obtain ⟨rfl, t2⟩ := encodeSSHString_append_inj he2 hf2 t1
      obtain ⟨rfl, t3⟩ := encodeSSHString_append_inj he3 hf3 t2
      obtain ⟨rfl, t4⟩ := encodeSSHString_append_inj he4 hf4 t3
      obtain ⟨rfl, t5⟩ := encodeSSHString_append_inj he5 hf5 t4
      obtain ⟨rfl, t6⟩ := encodeSSHString_append_inj he6 hf6 t5
      obtain ⟨rfl, t7⟩ := encodeSSHString_append_inj he7 hf7 t6
      have h8 : e8 ++ [] = f8 ++ [] := by simpa only [List.append_nil] using t7
      obtain ⟨rfl, _⟩ := encodeSSHString_append_inj he8 hf8 h8
      rfl

/-- RFC 4253 Section 7.2 key-derivation domain-separation letters `'A'` through `'F'`. -/
inductive KeyLabel where
  /-- `'A'` (`0x41`): Initial IV client to server. -/
  | ivC2S
  /-- `'B'` (`0x42`): Initial IV server to client. -/
  | ivS2C
  /-- `'C'` (`0x43`): Encryption key client to server. -/
  | encC2S
  /-- `'D'` (`0x44`): Encryption key server to client. -/
  | encS2C
  /-- `'E'` (`0x45`): Integrity key client to server. -/
  | macC2S
  /-- `'F'` (`0x46`): Integrity key server to client. -/
  | macS2C
  deriving DecidableEq, Repr

/-- ASCII wire byte of each RFC 4253 Section 7.2 `KeyLabel`. -/
def KeyLabel.toByte : KeyLabel → Byte
  | .ivC2S => 0x41
  | .ivS2C => 0x42
  | .encC2S => 0x43
  | .encS2C => 0x44
  | .macC2S => 0x45
  | .macS2C => 0x46

/-- Distinct RFC 4253 key labels carry distinct ASCII wire bytes. -/
theorem KeyLabel.toByte_injective : Function.Injective KeyLabel.toByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Raw hash input for the first RFC 4253 Section 7.2 key-derivation block
`string(K) ‖ H ‖ labelByte ‖ session_id` (encoding `K` as `string` per RFC 10042 / RFC 9941). -/
def deriveKeyInitialInput (sharedK exchangeH sessionId : List Byte) (lbl : KeyLabel) :
    Option (List Byte) :=
  (encodeSSHString sharedK).map fun kEnc => kEnc ++ exchangeH ++ [lbl.toByte] ++ sessionId

/-- **Domain separation across key labels**: for equal exchange-hash lengths, equal initial
key-derivation inputs force equal `(sharedK, exchangeH, lbl, sessionId)`. -/
theorem deriveKeyInitialInput_injective {k₁ k₂ h₁ h₂ sid₁ sid₂ out : List Byte}
    {l₁ l₂ : KeyLabel} (hhLen : h₁.length = h₂.length)
    (heq₁ : deriveKeyInitialInput k₁ h₁ sid₁ l₁ = some out)
    (heq₂ : deriveKeyInitialInput k₂ h₂ sid₂ l₂ = some out) :
    k₁ = k₂ ∧ h₁ = h₂ ∧ l₁ = l₂ ∧ sid₁ = sid₂ := by
  simp only [deriveKeyInitialInput, Option.map_eq_some_iff] at heq₁ heq₂
  obtain ⟨e₁, hk₁, hOut₁⟩ := heq₁
  obtain ⟨e₂, hk₂, hOut₂⟩ := heq₂
  have hcat := hOut₁.trans hOut₂.symm
  simp only [List.append_assoc] at hcat
  obtain ⟨rfl, t1⟩ := encodeSSHString_append_inj hk₁ hk₂ hcat
  obtain ⟨rfl, t2⟩ := List.append_inj t1 hhLen
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at t2
  exact ⟨rfl, rfl, KeyLabel.toByte_injective t2.1, t2.2⟩

/-- First RFC 4253 Section 7.2 key block `K1 = HASH(string(K) ‖ H ‖ X ‖ session_id)`. -/
def deriveKeyInitial (m : HybridKexMethod) (sharedK exchangeH sessionId : List Byte)
    (lbl : KeyLabel) : Option (List Byte) :=
  (deriveKeyInitialInput sharedK exchangeH sessionId lbl).map m.hashBytes

/-- RFC 4253 Section 7.2 key expansion step `K_{i+1} = HASH(string(K) ‖ H ‖ K_1 ‖ … ‖ K_i)`. -/
def deriveKeyExpand (m : HybridKexMethod) (sharedK exchangeH prevBlocks : List Byte) :
    Option (List Byte) :=
  (encodeSSHString sharedK).map fun kEnc => m.hashBytes (kEnc ++ exchangeH ++ prevBlocks)

/-- Derive a 64-byte symmetric key (as required by OpenSSH `chacha20-poly1305@openssh.com`):
* if `m.hashLen ≥ 64` (e.g., SHA-512 in RFC 9941), take the first 64 bytes of `K1`;
* otherwise (e.g., 32-byte SHA-256 in RFC 10042), expand via `K1 ‖ K2` where
  `K2 = HASH(string(K) ‖ H ‖ K1)` and take the first 64 bytes. -/
def deriveKey64 (m : HybridKexMethod) (sharedK exchangeH sessionId : List Byte)
    (lbl : KeyLabel) : Option (List Byte) :=
  (deriveKeyInitial m sharedK exchangeH sessionId lbl).bind fun k1 =>
    if 64 ≤ m.hashLen then
      some (k1.take 64)
    else
      (deriveKeyExpand m sharedK exchangeH k1).map fun k2 => (k1 ++ k2).take 64

/-- For `mlkem768x25519Sha256`, `deriveKey64` returns exactly 64 bytes whenever
`sharedK.length < 2 ^ 32`. -/
theorem length_deriveKey64_mlkem {sharedK exchangeH sessionId key64 : List Byte} {lbl : KeyLabel}
    (h : deriveKey64 mlkem768x25519Sha256 sharedK exchangeH sessionId lbl = some key64) :
    key64.length = 64 := by
  simp only [deriveKey64, deriveKeyInitial, deriveKeyInitialInput, deriveKeyExpand,
    mlkem768x25519Sha256, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨k1, ⟨_, ⟨_, _, rfl⟩, rfl⟩, hrest⟩ := h
  simp only [show ¬ (64 ≤ 32) by decide, ↓reduceIte, Option.map_eq_some_iff] at hrest
  obtain ⟨k2, ⟨_, _, rfl⟩, rfl⟩ := hrest
  simp only [List.length_take, List.length_append, length_sha256Bytes]
  omega

/-! ### 5. End-to-end honest client–server agreement (ML-KEM + X25519) -/

/-- Serialize a 256-bit boolean vector (such as an `MLKEM` shared secret `Fin 256 → Bool`) into a
32-byte big-endian byte list. -/
def bits256ToBytes (bits : Fin 256 → Bool) : List Byte :=
  List.ofFn fun i : Fin 32 =>
    let b0 : ℕ := if bits ⟨8 * i.val, by omega⟩ then 128 else 0
    let b1 : ℕ := if bits ⟨8 * i.val + 1, by omega⟩ then 64 else 0
    let b2 : ℕ := if bits ⟨8 * i.val + 2, by omega⟩ then 32 else 0
    let b3 : ℕ := if bits ⟨8 * i.val + 3, by omega⟩ then 16 else 0
    let b4 : ℕ := if bits ⟨8 * i.val + 4, by omega⟩ then 8 else 0
    let b5 : ℕ := if bits ⟨8 * i.val + 5, by omega⟩ then 4 else 0
    let b6 : ℕ := if bits ⟨8 * i.val + 6, by omega⟩ then 2 else 0
    let b7 : ℕ := if bits ⟨8 * i.val + 7, by omega⟩ then 1 else 0
    ⟨b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7, by
      dsimp only [b0, b1, b2, b3, b4, b5, b6, b7]
      split_ifs <;> omega⟩

/-- `bits256ToBytes` always produces exactly 32 bytes. -/
@[simp, scoped grind =]
theorem length_bits256ToBytes (bits : Fin 256 → Bool) : (bits256ToBytes bits).length = 32 := by
  simp [bits256ToBytes]

/-- **Honest X25519 hybrid KEX agreement**: whenever client and server agree on the post-quantum
shared secret `ssPQ` and compute X25519 ephemeral shares from secret keys `clientClSk` and
`serverClSk`, both parties obtain identical `combineSharedSecret` outcomes (`Option (List Byte)`,
reusing `Cslib.Crypto.Curve25519.x25519_dh_comm`). -/
theorem hybridKex_x25519_agreement (m : HybridKexMethod) (ssPQ clientClSk serverClSk : List Byte) :
    combineSharedSecret m ssPQ (x25519 clientClSk (x25519KeyGen serverClSk)) =
      combineSharedSecret m ssPQ (x25519 serverClSk (x25519KeyGen clientClSk)) := by
  rw [x25519_dh_comm clientClSk serverClSk]

/-- **Honest ML-KEM + X25519 combined-secret agreement**: composing
`Cslib.Crypto.MLKEM.kemDecaps_encrypt_of_noise_le` with `Cslib.Crypto.Curve25519.x25519_dh_comm`,
for any noise-bounded ML-KEM encapsulation and any X25519 ephemeral key pair, the client
(decapsulating ML-KEM and running `x25519 clientClSk serverClPk`) and the server (encapsulating
ML-KEM and running `x25519 serverClSk clientClPk`) obtain the exact same `combineSharedSecret`
outcome (`Option (List Byte)` — both accept with the same `K`, or both return `none` on small-order
or invalid-length X25519 keys). -/
theorem hybridKex_mlkem_x25519_agreement (P : MLKEM.Params) [NeZero P.q] {B : ℕ}
    (hB : 4 * B + 2 < P.q)
    (G : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × MLKEM.Coins P)
    (Hpk : MLKEM.PublicKey P → Fin 256 → Bool)
    (J : (Fin 256 → Bool) × MLKEM.Ciphertext P → Fin 256 → Bool)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (s e : Fin P.k → Fin P.n → ZMod P.q)
    (z : Fin 256 → Bool) (msg : Fin P.n → Bool)
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q)
    (hG : (G (msg, Hpk (moduleLWEKeyGen A s e))).2 = (r, e₁, e₂))
    (hnoise : ∀ i, (MLKEM.decryptionNoise P A s e r e₁ e₂ msg i).valMinAbs.natAbs ≤ B)
    (clientClSk serverClSk : List Byte) :
    let pk := moduleLWEKeyGen A s e
    let dk : MLKEM.DecapsKey P := { sk := s, pk := pk, pkHash := Hpk pk, seed := z }
    let ct := MLKEM.encrypt P pk msg (G (msg, Hpk pk)).2
    let ssPQ_client := bits256ToBytes (MLKEM.kemDecaps P G J dk ct)
    let ssPQ_server := bits256ToBytes (G (msg, Hpk pk)).1
    combineSharedSecret mlkem768x25519Sha256 ssPQ_client
        (x25519 clientClSk (x25519KeyGen serverClSk)) =
      combineSharedSecret mlkem768x25519Sha256 ssPQ_server
        (x25519 serverClSk (x25519KeyGen clientClSk)) := by
  intro pk dk ct ssPQ_client ssPQ_server
  have hmlkem : MLKEM.kemDecaps P G J dk ct = (G (msg, Hpk pk)).1 :=
    MLKEM.kemDecaps_encrypt_of_noise_le P hB G Hpk J A s e z msg r e₁ e₂ hG hnoise
  simp only [ssPQ_client, ssPQ_server, hmlkem]
  exact hybridKex_x25519_agreement mlkem768x25519Sha256 _ clientClSk serverClSk

end Cslib.Crypto.Protocols.SSH
