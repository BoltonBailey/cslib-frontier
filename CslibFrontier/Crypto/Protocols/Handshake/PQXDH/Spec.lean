/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Curve25519
public import CslibFrontier.Crypto.Primitives.KDF.HKDF
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM

/-!
# Signal PQXDH Byte-Level Specification and Curve25519/ML-KEM/HKDF-SHA-256 Agreement

Canonical byte-level specification of the Signal **PQXDH** (Post-Quantum Extended Diffie–Hellman)
key-agreement protocol over:

* **X25519** (`CslibFrontier.Crypto.Primitives.Curves.Curve25519`: `x25519`, `x25519KeyGen`,
  `x25519_dh_comm`),
* **HKDF-SHA-256** (`CslibFrontier.Crypto.Primitives.KDF.HKDF`: `hkdfSHA256`,
  `hkdfExtractSHA256_nil`), and
* **ML-KEM** (`CslibFrontier.Crypto.Protocols.KEM.MLKEM`: `kemDecaps`, `encrypt`,
  `kemDecaps_encrypt_of_noise_le`).

For an initiator Alice (`IK_A`, `EK_A`) and a responder Bob publishing a prekey bundle
`(IK_B, SPK_B, [OPK_B], PQPK_B)` (where `PQPK_B` is either a last-resort `PQSPK_B` or a one-time
`PQOPK_B`), PQXDH derives the 32-byte shared secret key and 66-byte associated data:
```
IKM = 0xFF^32 ∥ DH(IK_A, SPK_B) ∥ DH(EK_A, IK_B) ∥ DH(EK_A, SPK_B) [∥ DH(EK_A, OPK_B)] ∥ SS_PQ
SK  = HKDF-SHA-256(salt = 0x00^32, IKM = IKM, info = info, L = 32)
AD  = EncodeEC(IK_A) ∥ EncodeEC(IK_B)
```
where `EncodeEC(PK) = 0x05 ∥ PK` prepends the Curve25519 type byte `0x05`. All byte-level
definitions are `@[expose]` so concrete RFC 7748 / RFC 5869 framing and derivation vectors
evaluate directly in the Lean kernel (`decide`/`rfl`).

## Model scope

* The byte-level functions in this module cover key framing (`pqxdhKeyMaterial`, `pqxdhAD`),
  HKDF-SHA-256 key derivation (`pqxdhDeriveSK`), honest X25519 agreement
  (`pqxdhBytes_honest_agreement`), and end-to-end X25519 + ML-KEM bounded-noise agreement
  (`pqxdhBytes_mlkem_agreement`).
* Algebraic game-based hybrid security reductions (classical + post-quantum Dual-PRF/HKDF
  key-indistinguishability, EUF-CMA active prekey-bundle authentication, and missing-check
  counterexamples for omitted signature checks and omitted `AD`) live in
  `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Security` and
  `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.PQXDH.pqxdhCurve25519Prefix`, `pqxdhDefaultSalt`,
  `pqxdhCurve25519TypeByte`, `pqxdhDefaultInfo`: canonical PQXDH domain-separation constants.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.pqxdhEncodeEC`, `pqxdhAD`, `pqxdhKeyMaterial`,
  `pqxdhDeriveSK`: exact Curve25519 key encoding, associated-data framing, IKM assembly, and
  HKDF-SHA-256 shared-key derivation.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.PQXDHBytePrekeyBundle`, `PQXDHByteInitialHeader`,
  `PQXDHByteSession`, `pqxdhInitiatorBytes`, `pqxdhResponderBytes`: initiator and responder
  byte-level protocol steps.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.bits256ToBytes`: canonical little-endian bit-to-byte
  packing bridging `MLKEM`'s `Fin 256 → Bool` shared secret to 32 bytes.

## Main results

* `Cslib.Crypto.Protocols.Handshake.PQXDH.pqxdhAD_injective`: `EncodeEC(IK_A) ∥ EncodeEC(IK_B)`
  unambiguously determines `(IK_A, IK_B)` on fixed-length public keys.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.pqxdhKeyMaterial_injective`: the 3-DH (160-byte) and
  4-DH (192-byte) IKM formats are disjoint and uniquely recover every DH share and PQ shared
  secret on 32-byte inputs.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.pqxdhBytes_honest_agreement`: unconditional initiator /
  responder key and AD agreement over `Curve25519` + `HKDF-SHA-256` (with or without `OPK_B`).
* `Cslib.Crypto.Protocols.Handshake.PQXDH.pqxdhBytes_mlkem_agreement`: end-to-end byte-level
  agreement combining `Curve25519.x25519_dh_comm` and `MLKEM.kemDecaps_encrypt_of_noise_le`.

## References

* E. Kret and R. Ehren, *The PQXDH Key Agreement Protocol*, Signal Specification, Revision 3,
  January 2024 (locator not verified).
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Sections 5 and 6.1.
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2--2.3.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, FIPS 203][NISTFIPS203],
  Sections 6 and 7.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Handshake.PQXDH

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.HKDF

/-! ### 1. Canonical Signal PQXDH byte constants and framing -/

/-- The 32-byte Curve25519 domain-separation prefix `F = 0xFF^32` prepended to PQXDH IKM. -/
def pqxdhCurve25519Prefix : List Byte :=
  List.replicate 32 0xFF

/-- The 32-byte all-zero HKDF salt (`0x00^32`) used by PQXDH with SHA-256. -/
def pqxdhDefaultSalt : List Byte :=
  List.replicate 32 0x00

/-- Single-byte Curve25519 public-key type prefix (`0x05`) for `EncodeEC`. -/
def pqxdhCurve25519TypeByte : Byte := 0x05

/-- ASCII bytes of the default Signal PQXDH protocol info string
`"MyProtocol_CURVE25519_SHA-256_CRYSTALS-KYBER-1024"`. -/
def pqxdhDefaultInfo : List Byte :=
  "MyProtocol_CURVE25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8.toList.map
    fun b => ⟨b.toNat, UInt8.toNat_lt b⟩

/-- Exact length of `pqxdhCurve25519Prefix` (32 bytes). -/
@[simp, scoped grind =] theorem length_pqxdhCurve25519Prefix :
    pqxdhCurve25519Prefix.length = 32 := rfl

/-- Exact length of `pqxdhDefaultSalt` (32 bytes). -/
@[simp, scoped grind =] theorem length_pqxdhDefaultSalt :
    pqxdhDefaultSalt.length = 32 := rfl

/-- Curve25519 public-key encoding `EncodeEC(PK) = 0x05 ∥ PK`. -/
def pqxdhEncodeEC (pk : List Byte) : List Byte :=
  pqxdhCurve25519TypeByte :: pk

/-- Exact length of `pqxdhEncodeEC pk`. -/
@[simp, scoped grind =] theorem length_pqxdhEncodeEC (pk : List Byte) :
    (pqxdhEncodeEC pk).length = pk.length + 1 := rfl

/-- `pqxdhEncodeEC` is injective. -/
theorem pqxdhEncodeEC_injective : Function.Injective pqxdhEncodeEC := by
  intro a b h
  exact (List.cons.inj h).2

/-- Signal PQXDH associated data `AD = EncodeEC(IK_A) ∥ EncodeEC(IK_B)`. -/
def pqxdhAD (ikAPub ikBPub : List Byte) : List Byte :=
  pqxdhEncodeEC ikAPub ++ pqxdhEncodeEC ikBPub

/-- Exact length of `pqxdhAD ikAPub ikBPub`. -/
@[simp, scoped grind =] theorem length_pqxdhAD (ikAPub ikBPub : List Byte) :
    (pqxdhAD ikAPub ikBPub).length = ikAPub.length + ikBPub.length + 2 := by
  simp only [pqxdhAD, List.length_append, length_pqxdhEncodeEC]
  omega

/-- On equal-length initiator identity keys (e.g., 32-byte Curve25519 keys), `pqxdhAD` is injective
in both `(IK_A, IK_B)`. -/
theorem pqxdhAD_injective {ikA₁ ikA₂ ikB₁ ikB₂ : List Byte}
    (hlen : ikA₁.length = ikA₂.length) (h : pqxdhAD ikA₁ ikB₁ = pqxdhAD ikA₂ ikB₂) :
    ikA₁ = ikA₂ ∧ ikB₁ = ikB₂ := by
  simp only [pqxdhAD] at h
  have hlenE : (pqxdhEncodeEC ikA₁).length = (pqxdhEncodeEC ikA₂).length := by
    simp only [length_pqxdhEncodeEC, hlen]
  have ⟨hA, hB⟩ := List.append_inj h hlenE
  exact ⟨pqxdhEncodeEC_injective hA, pqxdhEncodeEC_injective hB⟩

/-- Assemble the PQXDH HKDF input keying material
`IKM = 0xFF^32 ∥ DH1 ∥ DH2 ∥ DH3 [∥ DH4] ∥ SS_PQ`. -/
def pqxdhKeyMaterial (dh1 dh2 dh3 : List Byte) (dh4 : Option (List Byte))
    (ssPQ : List Byte) : List Byte :=
  pqxdhCurve25519Prefix ++ dh1 ++ dh2 ++ dh3 ++ dh4.getD [] ++ ssPQ

/-- Exact length of `pqxdhKeyMaterial` without a one-time classical prekey `OPK_B`. -/
@[simp, scoped grind =] theorem length_pqxdhKeyMaterial_none
    (dh1 dh2 dh3 ssPQ : List Byte) :
    (pqxdhKeyMaterial dh1 dh2 dh3 none ssPQ).length =
      32 + dh1.length + dh2.length + dh3.length + ssPQ.length := by
  simp only [pqxdhKeyMaterial, Option.getD_none, List.length_append, List.length_nil,
    length_pqxdhCurve25519Prefix, add_zero]

/-- Exact length of `pqxdhKeyMaterial` with a one-time classical prekey `OPK_B`. -/
@[simp, scoped grind =] theorem length_pqxdhKeyMaterial_some
    (dh1 dh2 dh3 dh4 ssPQ : List Byte) :
    (pqxdhKeyMaterial dh1 dh2 dh3 (some dh4) ssPQ).length =
      32 + dh1.length + dh2.length + dh3.length + dh4.length + ssPQ.length := by
  simp only [pqxdhKeyMaterial, Option.getD_some, List.length_append, length_pqxdhCurve25519Prefix]

/-- On 32-byte Curve25519 DH shares and 32-byte PQKEM shared secrets, `pqxdhKeyMaterial` cleanly
separates the 3-DH (160-byte) and 4-DH (192-byte) modes and uniquely recovers every share. -/
theorem pqxdhKeyMaterial_injective
    {dh1₁ dh2₁ dh3₁ ssPQ₁ dh1₂ dh2₂ dh3₂ ssPQ₂ : List Byte}
    {dh4₁ dh4₂ : Option (List Byte)}
    (h1₁ : dh1₁.length = 32) (h2₁ : dh2₁.length = 32) (h3₁ : dh3₁.length = 32)
    (hs₁ : ssPQ₁.length = 32) (h4₁ : ∀ x, dh4₁ = some x → x.length = 32)
    (h1₂ : dh1₂.length = 32) (h2₂ : dh2₂.length = 32) (h3₂ : dh3₂.length = 32)
    (hs₂ : ssPQ₂.length = 32) (h4₂ : ∀ x, dh4₂ = some x → x.length = 32)
    (heq : pqxdhKeyMaterial dh1₁ dh2₁ dh3₁ dh4₁ ssPQ₁ =
      pqxdhKeyMaterial dh1₂ dh2₂ dh3₂ dh4₂ ssPQ₂) :
    dh1₁ = dh1₂ ∧ dh2₁ = dh2₂ ∧ dh3₁ = dh3₂ ∧ dh4₁ = dh4₂ ∧ ssPQ₁ = ssPQ₂ := by
  have hlenEq : (pqxdhKeyMaterial dh1₁ dh2₁ dh3₁ dh4₁ ssPQ₁).length =
      (pqxdhKeyMaterial dh1₂ dh2₂ dh3₂ dh4₂ ssPQ₂).length := congrArg List.length heq
  simp only [pqxdhKeyMaterial, List.append_assoc] at heq
  have hrest := List.append_cancel_left heq
  have ⟨hdh1, hrest⟩ := List.append_inj hrest (by omega)
  have ⟨hdh2, hrest⟩ := List.append_inj hrest (by omega)
  have ⟨hdh3, hrest⟩ := List.append_inj hrest (by omega)
  cases dh4₁ with
  | none =>
    cases dh4₂ with
    | none =>
      simp only [Option.getD_none, List.nil_append] at hrest
      exact ⟨hdh1, hdh2, hdh3, rfl, hrest⟩
    | some x =>
      have hx := h4₂ x rfl
      simp only [length_pqxdhKeyMaterial_none, length_pqxdhKeyMaterial_some,
        h1₁, h2₁, h3₁, hs₁, h1₂, h2₂, h3₂, hs₂, hx] at hlenEq
      omega
  | some x =>
    cases dh4₂ with
    | none =>
      have hx := h4₁ x rfl
      simp only [length_pqxdhKeyMaterial_none, length_pqxdhKeyMaterial_some,
        h1₁, h2₁, h3₁, hs₁, h1₂, h2₂, h3₂, hs₂, hx] at hlenEq
      omega
    | some y =>
      have hx := h4₁ x rfl
      have hy := h4₂ y rfl
      simp only [Option.getD_some] at hrest
      have ⟨hxy, hss⟩ := List.append_inj hrest (by omega)
      exact ⟨hdh1, hdh2, hdh3, congrArg some hxy, hss⟩

/-- Canonical Signal PQXDH 32-byte shared-key derivation using RFC 5869 `HKDF-SHA-256` with the
32-byte all-zero salt `pqxdhDefaultSalt`. -/
def pqxdhDeriveSK (dh1 dh2 dh3 : List Byte) (dh4 : Option (List Byte))
    (ssPQ info : List Byte) : List Byte :=
  hkdfSHA256 pqxdhDefaultSalt (pqxdhKeyMaterial dh1 dh2 dh3 dh4 ssPQ) info 32

/-- `pqxdhDeriveSK` always returns a 32-byte shared secret key `SK`. -/
@[simp, scoped grind =] theorem length_pqxdhDeriveSK (dh1 dh2 dh3 : List Byte)
    (dh4 : Option (List Byte)) (ssPQ info : List Byte) :
    (pqxdhDeriveSK dh1 dh2 dh3 dh4 ssPQ info).length = 32 :=
  length_hkdfSHA256 _ _ _ _

/-- Because RFC 5869 replaces an empty salt with `HashLen = 32` zero bytes, `pqxdhDeriveSK`
agrees identically with passing `salt = []` to `hkdfSHA256`. -/
theorem pqxdhDeriveSK_eq_nil_salt (dh1 dh2 dh3 : List Byte) (dh4 : Option (List Byte))
    (ssPQ info : List Byte) :
    pqxdhDeriveSK dh1 dh2 dh3 dh4 ssPQ info =
      hkdfSHA256 [] (pqxdhKeyMaterial dh1 dh2 dh3 dh4 ssPQ) info 32 := by
  simp only [pqxdhDeriveSK, pqxdhDefaultSalt, hkdfSHA256, hkdfWith]
  rw [← hkdfExtractWith_nil_eq_zeros]

/-! ### 2. Byte-level PQXDH initiator, responder, and Curve25519 / ML-KEM agreement -/

/-- Bob's published byte-level PQXDH prekey bundle (holding 32-byte X25519 public keys and a
post-quantum KEM public key `pqpkB`, which may be `PQSPK_B` or `PQOPK_B`). -/
structure PQXDHBytePrekeyBundle (PK_PQ : Type) where
  /-- Bob's long-term X25519 identity public key `IK_B`. -/
  ikBPub : List Byte
  /-- Bob's signed medium-term X25519 prekey `SPK_B`. -/
  spkBPub : List Byte
  /-- Optional one-time X25519 prekey `OPK_B`. -/
  opkBPub : Option (List Byte)
  /-- Bob's signed PQKEM public key (`PQSPK_B` or `PQOPK_B`). -/
  pqpkB : PK_PQ
  deriving DecidableEq, Repr

/-- Alice's byte-level PQXDH initial message header sent to Bob. -/
structure PQXDHByteInitialHeader (CT_PQ : Type) where
  /-- Alice's X25519 identity public key `IK_A`. -/
  ikAPub : List Byte
  /-- Alice's freshly generated X25519 ephemeral public key `EK_A`. -/
  ekAPub : List Byte
  /-- PQKEM ciphertext encapsulating `SS_PQ` under `PQPK_B`. -/
  pqct : CT_PQ
  /-- Indicator recording whether Bob's optional `OPK_B` was included. -/
  usedOPK : Bool
  deriving DecidableEq, Repr

/-- Output of a byte-level PQXDH key agreement run: 32-byte shared key `SK` and 66-byte associated
data `AD = EncodeEC(IK_A) ∥ EncodeEC(IK_B)`. -/
structure PQXDHByteSession where
  /-- Derived 32-byte shared secret `SK`. -/
  sharedKey : List Byte
  /-- Derived associated data `AD = EncodeEC(IK_A) ∥ EncodeEC(IK_B)`. -/
  associatedData : List Byte
  deriving DecidableEq, Repr

/-- Byte-level PQXDH initiator key agreement using `Curve25519.x25519` and `HKDF.hkdfSHA256`,
given Alice's private X25519 scalars `(ikASk, ekASk)`, Bob's prekey bundle, and the PQKEM
encapsulation output `(pqct, ssPQ)`. -/
def pqxdhInitiatorBytes {PK_PQ CT_PQ : Type}
    (ikASk ekASk : List Byte) (bundle : PQXDHBytePrekeyBundle PK_PQ)
    (pqct : CT_PQ) (ssPQ info : List Byte) :
    PQXDHByteInitialHeader CT_PQ × PQXDHByteSession :=
  let ikAPub := x25519KeyGen ikASk
  let ekAPub := x25519KeyGen ekASk
  let dh1 := x25519 ikASk bundle.spkBPub
  let dh2 := x25519 ekASk bundle.ikBPub
  let dh3 := x25519 ekASk bundle.spkBPub
  let dh4 := bundle.opkBPub.map (x25519 ekASk)
  let sk := pqxdhDeriveSK dh1 dh2 dh3 dh4 ssPQ info
  let ad := pqxdhAD ikAPub bundle.ikBPub
  (⟨ikAPub, ekAPub, pqct, bundle.opkBPub.isSome⟩, ⟨sk, ad⟩)

/-- Byte-level PQXDH responder key agreement using `Curve25519.x25519` and `HKDF.hkdfSHA256`,
given Bob's private X25519 scalars `(ikBSk, spkBSk, opkBSk)`, Alice's initial header, and Bob's
decapsulated PQKEM shared secret `ssPQ`. -/
def pqxdhResponderBytes {CT_PQ : Type}
    (ikBSk spkBSk : List Byte) (opkBSk : Option (List Byte))
    (hdr : PQXDHByteInitialHeader CT_PQ) (ssPQ info : List Byte) :
    PQXDHByteSession :=
  let ikBPub := x25519KeyGen ikBSk
  let dh1 := x25519 spkBSk hdr.ikAPub
  let dh2 := x25519 ikBSk hdr.ekAPub
  let dh3 := x25519 spkBSk hdr.ekAPub
  let dh4 := opkBSk.map fun sk => x25519 sk hdr.ekAPub
  let sk := pqxdhDeriveSK dh1 dh2 dh3 dh4 ssPQ info
  let ad := pqxdhAD hdr.ikAPub ikBPub
  ⟨sk, ad⟩

private theorem option_map_x25519_comm (ekASk : List Byte) (opkBSk : Option (List Byte)) :
    (opkBSk.map x25519KeyGen).map (x25519 ekASk) =
      opkBSk.map fun sk => x25519 sk (x25519KeyGen ekASk) := by
  cases opkBSk with
  | none => rw [Option.map_none, Option.map_none, Option.map_none]
  | some opk => rw [Option.map_some, Option.map_some, Option.map_some, x25519_dh_comm ekASk opk]

/-- **Unconditional byte-level PQXDH agreement over Curve25519 and HKDF-SHA-256**: for arbitrary
32-byte scalars `(ikASk, ekASk, ikBSk, spkBSk, opkBSk)` (both with and without `OPK_B`), whenever
Alice's encapsulated `ssPQ` matches Bob's decapsulated `ssPQ`, Alice and Bob derive identical
32-byte `sharedKey` and 66-byte `associatedData`. -/
theorem pqxdhBytes_honest_agreement {PK_PQ CT_PQ : Type}
    (ikASk ekASk ikBSk spkBSk : List Byte) (opkBSk : Option (List Byte))
    (pqpkB : PK_PQ) (pqct : CT_PQ) (ssPQ info : List Byte) :
    let bundle : PQXDHBytePrekeyBundle PK_PQ :=
      ⟨x25519KeyGen ikBSk, x25519KeyGen spkBSk, opkBSk.map x25519KeyGen, pqpkB⟩
    let (hdr, sessA) := pqxdhInitiatorBytes ikASk ekASk bundle pqct ssPQ info
    let sessB := pqxdhResponderBytes ikBSk spkBSk opkBSk hdr ssPQ info
    sessA = sessB ∧ sessA.sharedKey.length = 32 ∧ sessA.associatedData.length = 66 := by
  simp only [pqxdhInitiatorBytes, pqxdhResponderBytes]
  refine ⟨?_, length_pqxdhDeriveSK _ _ _ _ _ _, by simp only [length_pqxdhAD, length_x25519KeyGen]⟩
  rw [x25519_dh_comm ikASk spkBSk, x25519_dh_comm ekASk ikBSk, x25519_dh_comm ekASk spkBSk,
    option_map_x25519_comm ekASk opkBSk]

/-- Pack a 256-bit ML-KEM shared secret (`Fin 256 → Bool`) into 32 bytes (little-endian bits within
each byte). -/
def bits256ToBytes (bits : Fin 256 → Bool) : List Byte :=
  List.ofFn fun i : Fin 32 =>
    let val : ℕ :=
      (if bits ⟨8 * i.val + 0, by omega⟩ then 1 else 0) +
      (if bits ⟨8 * i.val + 1, by omega⟩ then 2 else 0) +
      (if bits ⟨8 * i.val + 2, by omega⟩ then 4 else 0) +
      (if bits ⟨8 * i.val + 3, by omega⟩ then 8 else 0) +
      (if bits ⟨8 * i.val + 4, by omega⟩ then 16 else 0) +
      (if bits ⟨8 * i.val + 5, by omega⟩ then 32 else 0) +
      (if bits ⟨8 * i.val + 6, by omega⟩ then 64 else 0) +
      (if bits ⟨8 * i.val + 7, by omega⟩ then 128 else 0)
    ⟨val, by
      have hle (b : Bool) (c : ℕ) : (if b then c else 0) ≤ c := by cases b <;> simp
      have h0 := hle (bits ⟨8 * i.val + 0, by omega⟩) 1
      have h1 := hle (bits ⟨8 * i.val + 1, by omega⟩) 2
      have h2 := hle (bits ⟨8 * i.val + 2, by omega⟩) 4
      have h3 := hle (bits ⟨8 * i.val + 3, by omega⟩) 8
      have h4 := hle (bits ⟨8 * i.val + 4, by omega⟩) 16
      have h5 := hle (bits ⟨8 * i.val + 5, by omega⟩) 32
      have h6 := hle (bits ⟨8 * i.val + 6, by omega⟩) 64
      have h7 := hle (bits ⟨8 * i.val + 7, by omega⟩) 128
      omega⟩

/-- `bits256ToBytes` always returns exactly 32 bytes. -/
@[simp, scoped grind =] theorem length_bits256ToBytes (bits : Fin 256 → Bool) :
    (bits256ToBytes bits).length = 32 := by
  simp only [bits256ToBytes, List.length_ofFn]

/-- **End-to-end X25519 + ML-KEM + HKDF-SHA-256 byte-level agreement**: instantiating the PQKEM
layer with `Cslib.Crypto.MLKEM` under the bounded-noise condition of
`MLKEM.kemDecaps_encrypt_of_noise_le`, Alice's byte-level `pqxdhInitiatorBytes` and Bob's
byte-level `pqxdhResponderBytes` agree identically on both `sharedKey` and `associatedData`. -/
theorem pqxdhBytes_mlkem_agreement (P : MLKEM.Params) [NeZero P.q] {B : ℕ}
    (hB : 4 * B + 2 < P.q)
    (G : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × MLKEM.Coins P)
    (H : MLKEM.PublicKey P → Fin 256 → Bool)
    (J : (Fin 256 → Bool) × MLKEM.Ciphertext P → Fin 256 → Bool)
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) (z : Fin 256 → Bool) (m : Fin P.n → Bool)
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q)
    (hG : (G (m, H (moduleLWEKeyGen A s e))).2 = (r, e₁, e₂))
    (hnoise : ∀ i, (MLKEM.decryptionNoise P A s e r e₁ e₂ m i).valMinAbs.natAbs ≤ B)
    (ikASk ekASk ikBSk spkBSk : List Byte) (opkBSk : Option (List Byte)) (info : List Byte) :
    let pk := moduleLWEKeyGen A s e
    let dk : MLKEM.DecapsKey P := { sk := s, pk := pk, pkHash := H pk, seed := z }
    let derived := G (m, H pk)
    let pqct := MLKEM.encrypt P pk m derived.2
    let bundle : PQXDHBytePrekeyBundle (MLKEM.PublicKey P) :=
      ⟨x25519KeyGen ikBSk, x25519KeyGen spkBSk, opkBSk.map x25519KeyGen, pk⟩
    let (hdr, sessA) := pqxdhInitiatorBytes ikASk ekASk bundle pqct (bits256ToBytes derived.1) info
    let ssB := bits256ToBytes (MLKEM.kemDecaps P G J dk hdr.pqct)
    sessA = pqxdhResponderBytes ikBSk spkBSk opkBSk hdr ssB info := by
  intro pk dk derived pqct bundle
  have hmlkem : MLKEM.kemDecaps P G J dk pqct = derived.1 :=
    MLKEM.kemDecaps_encrypt_of_noise_le P hB G H J A s e z m r e₁ e₂ hG hnoise
  have hagree := pqxdhBytes_honest_agreement ikASk ekASk ikBSk spkBSk opkBSk pk pqct
    (bits256ToBytes derived.1) info
  simpa only [pqxdhInitiatorBytes, hmlkem] using hagree.1

end Cslib.Crypto.Protocols.Handshake.PQXDH
