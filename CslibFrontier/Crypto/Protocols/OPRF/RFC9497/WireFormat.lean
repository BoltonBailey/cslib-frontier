/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian

/-!
# RFC 9497 Byte-Level Wire Framing, Domain Separation, and Ciphersuite Parameters

This module formalizes the exact byte-level wire framing, context strings, standalone
domain-separation tags, length-prefixed hash transcripts, and ciphersuite parameter records of
IETF RFC 9497 (*Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups*, Davidson,
Faz-Hernandez, Sullivan, and Wood, December 2023; locator not verified) over
`List Cslib.Crypto.Byte`, building on `Cslib.Crypto.i2osp` and `Cslib.Crypto.os2ip`
(`CslibFrontier.Crypto.Primitives.ByteString.BigEndian`) so transcripts feed directly into the
library's byte-level hash functions (`SHA2.sha256`, `SHA2.sha512`, `Keccak.shake256`).

1. **2-byte length-prefixed framing (`lenPrefixed`, `parseLenPrefixed`, `frameFields`):** Exact
   RFC 9497 `I2OSP(|bs|, 2) || bs` framing (rejecting `|bs| ≥ 65536`) paired with a prefix-free
   parser and multi-field framing helper, proving unambiguous deserialization
   (`parseLenPrefixed_append`, `parseLenPrefixed_eq_some_iff`), prefix-free injectivity
   (`lenPrefixed_append_inj`, `lenPrefixed_injective`, `frameFields_append_inj`), and
   arity-separation (`frameFields_ne_of_length_ne`).
2. **Context strings and standalone DSTs:** `createContextString`
   (`"OPRFV1-" || modeByte || "-" || suiteID`) and RFC 9497's four standalone domain-separation
   tags (`hashToGroupDST`, `hashToScalarDST`, `deriveKeyPairDST`, `seedDST`), proving joint
   `(tag, modeByte, suiteID)` collision-freedom (`dst_injective`).
3. **Length-prefixed RFC 9497 hash transcripts:** `finalizeInput`, `poprfFinalizeInput`,
   `seedInput`, `compositeInput`, `challengeInput`, `framedInfo`, and `deriveKeyPairInput`,
   proving exact definedness characterizations (`*_isSome_iff`), round-trip parsing and joint
   injectivity, and cross-transcript disjointness (`finalizeInput_ne_poprfFinalizeInput`,
   `compositeInput_ne_challengeInput`, `framedInfo_ne_compositeInput`,
   `framedInfo_ne_challengeInput`).
4. **Ciphersuite parameter records (`Ciphersuite`, `CiphersuiteParams`):** The five ciphersuites of
   RFC 9497 (`p256Sha256`, `p384Sha384`, `p521Sha512`, `ristretto255Sha512`, `decaf448Shake256`)
   recording `suiteID`, `Ne`, `Ns`, and `Nh`, with pairwise-distinct suite identifiers
   (`ciphersuite_suiteID_injective`, `ciphersuite_suiteIDBytes_injective`), cross-suite DST
   disjointness (`ciphersuite_dst_injective`), and ciphersuite instantiations of POPRF
   cross-transcript disjointness (`ciphersuite_framedInfo_ne_compositeInput`,
   `ciphersuite_framedInfo_ne_challengeInput`).

## Scope

This module formalizes executable byte-level wire serialization, definedness characterizations,
and algebraic injectivity / domain-separation theorems across RFC 9497's framing, standalone
DSTs, and hash transcripts. It makes no claim about group-level serialization
(`SerializeElement` / `SerializeScalar`), hash-function collision resistance, or UC/computational
security, which are tracked separately under `#17987`.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.lenPrefixed`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.frameFields`: 2-byte length-prefixed framing,
  prefix-free parser, and multi-field concatenation.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.createContextString`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.DomainTag`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.dst`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.hashToGroupDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.hashToScalarDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.deriveKeyPairDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedDST`: context string and standalone
  domain-separation tags.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.poprfFinalizeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.challengeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.framedInfo`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.deriveKeyPairInput`: length-prefixed RFC 9497 byte
  transcripts.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.Ciphersuite`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.CiphersuiteParams`: the five ciphersuites of RFC 9497
  and their parameter records.

## Main results

* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed_append`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed_eq_some_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.lenPrefixed_append_inj`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.lenPrefixed_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.frameFields_append_inj`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.frameFields_ne_of_length_ne`: exact prefix-free parsing,
  injectivity, and arity-separation of 2-byte length-prefixed framing.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.createContextString_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.dst_injective`: cross-tag, cross-mode, and cross-suite
  DST disjointness.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput_isSome_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.poprfFinalizeInput_isSome_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedInput_isSome_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput_isSome_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.challengeInput_isSome_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.framedInfo_isSome_iff`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.deriveKeyPairInput_isSome_iff`: exact definedness
  characterizations of the seven RFC 9497 byte transcripts.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.poprfFinalizeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput_ne_poprfFinalizeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.challengeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed_framedInfo_drop`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.framedInfo_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed_deriveKeyPairInput_drop`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.deriveKeyPairInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput_ne_challengeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.framedInfo_ne_compositeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.framedInfo_ne_challengeInput`: transcript
  round-trip parsing, injectivity, and cross-transcript disjointness.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_suiteID_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_suiteIDBytes_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_dst_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_framedInfo_ne_compositeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_framedInfo_ne_challengeInput`:
  ciphersuite identifier distinctness, cross-suite DST disjointness, and ciphersuite-level
  cross-transcript separation.

## References

* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Sections 4.1–4.2.
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.RFC9497.Wire

open Cslib.Crypto

/-! ### 2-byte big-endian length-prefixed framing -/

/-- Frame a byte list `bs` with its 2-byte big-endian length prefix `I2OSP(|bs|, 2) || bs`,
returning `none` when `65536 ≤ bs.length` (RFC 9497, locator not verified). -/
@[expose] def lenPrefixed (bs : List Byte) : Option (List Byte) :=
  (i2osp 2 bs.length).map (· ++ bs)

/-- Parse one 2-byte big-endian length-prefixed byte list from the front of `stream`, returning
`some (payload, rest)` when the header and declared payload are present, and `none` if truncated. -/
@[expose] def parseLenPrefixed : List Byte → Option (List Byte × List Byte)
  | b₀ :: b₁ :: tail =>
      let len := os2ip [b₀, b₁]
      if len ≤ tail.length then
        some (tail.take len, tail.drop len)
      else
        none
  | _ => none

/-- `lenPrefixed bs` fails if and only if `65536 ≤ bs.length`. -/
@[simp, scoped grind =] theorem lenPrefixed_eq_none_iff {bs : List Byte} :
    lenPrefixed bs = none ↔ 65536 ≤ bs.length := by
  simp only [lenPrefixed, Option.map_eq_none_iff, i2osp_eq_none_iff]

/-- `lenPrefixed bs` succeeds if and only if `bs.length < 65536`. -/
@[simp, scoped grind =] theorem lenPrefixed_isSome_iff {bs : List Byte} :
    (lenPrefixed bs).isSome ↔ bs.length < 65536 := by
  rw [Option.isSome_iff_ne_none, ne_eq, lenPrefixed_eq_none_iff, Nat.not_le]

/-- Every successful `lenPrefixed bs` has exact length `2 + bs.length`. -/
theorem lenPrefixed_length {bs framed : List Byte} (h : lenPrefixed bs = some framed) :
    framed.length = 2 + bs.length := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, i2osp_length hhdr]

/-- Exact prefix-free deserialization: `parseLenPrefixed` applied to `framed ++ rest` recovers
`(bs, rest)` unambiguously for any trailing bytes `rest`. -/
theorem parseLenPrefixed_append {bs framed : List Byte}
    (h : lenPrefixed bs = some framed) (rest : List Byte) :
    parseLenPrefixed (framed ++ rest) = some (bs, rest) := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hlen : hdr.length = 2 := i2osp_length hhdr
  match hdr, hlen, hhdr with
  | [b₀, b₁], _, hhdr =>
    have hos : os2ip [b₀, b₁] = bs.length := os2ip_i2osp hhdr
    have hle : bs.length ≤ (bs ++ rest).length := by
      simp only [List.length_append]
      omega
    simp only [List.cons_append, List.nil_append, parseLenPrefixed, hos, hle, ↓reduceIte,
      List.take_left, List.drop_left]

/-- Exact characterization of `parseLenPrefixed`: a stream parses to `(payload, rest)` if and only
if it factors as `framed ++ rest` with `lenPrefixed payload = some framed`. -/
theorem parseLenPrefixed_eq_some_iff {stream payload rest : List Byte} :
    parseLenPrefixed stream = some (payload, rest) ↔
      ∃ framed, lenPrefixed payload = some framed ∧ stream = framed ++ rest := by
  constructor
  · intro h
    cases stream with
    | nil => cases h
    | cons b₀ t₀ =>
      cases t₀ with
      | nil => cases h
      | cons b₁ tail =>
        simp only [parseLenPrefixed] at h
        split at h
        · next hle =>
          cases h
          have hplen : (tail.take (os2ip [b₀, b₁])).length = os2ip [b₀, b₁] :=
            List.length_take_of_le hle
          refine ⟨[b₀, b₁] ++ tail.take (os2ip [b₀, b₁]), ?_, ?_⟩
          · simp only [lenPrefixed, hplen]
            have hi := i2osp_os2ip [b₀, b₁]
            simp only [List.length_cons, List.length_nil] at hi
            rw [hi, Option.map_some]
          · simp only [List.cons_append, List.nil_append, List.take_append_drop]
        · cases h
  · rintro ⟨_, hframed, rfl⟩
    exact parseLenPrefixed_append hframed rest

/-- Prefix-free injectivity of `lenPrefixed`: equality of two framed messages with arbitrary
trailing suffixes recovers both the payloads and the suffixes. -/
theorem lenPrefixed_append_inj {bs₁ bs₂ f₁ f₂ r₁ r₂ : List Byte}
    (h₁ : lenPrefixed bs₁ = some f₁) (h₂ : lenPrefixed bs₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : bs₁ = bs₂ ∧ r₁ = r₂ := by
  have hp := congrArg parseLenPrefixed heq
  rw [parseLenPrefixed_append h₁ r₁, parseLenPrefixed_append h₂ r₂] at hp
  exact Prod.mk.inj (Option.some.inj hp)

/-- `lenPrefixed` is injective on successful framings. -/
theorem lenPrefixed_injective {bs₁ bs₂ framed : List Byte}
    (h₁ : lenPrefixed bs₁ = some framed) (h₂ : lenPrefixed bs₂ = some framed) :
    bs₁ = bs₂ :=
  (lenPrefixed_append_inj (r₁ := []) (r₂ := []) h₁ h₂ (by simp)).1

/-- Frame a list of fields by concatenating `lenPrefixed f` for each `f`, returning `none` if any
field has length `≥ 65536`. -/
@[expose] def frameFields : List (List Byte) → Option (List Byte)
  | [] => some []
  | f :: fs => do
      let pf ← lenPrefixed f
      let pfs ← frameFields fs
      pure (pf ++ pfs)

/-- `frameFields` on the empty list returns `some []`. -/
@[simp, scoped grind =] theorem frameFields_nil : frameFields [] = some [] := rfl

/-- `frameFields` succeeds if and only if every field has length strictly below `65536`. -/
@[simp, scoped grind =] theorem frameFields_isSome_iff {fs : List (List Byte)} :
    (frameFields fs).isSome ↔ ∀ f ∈ fs, f.length < 65536 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.forall_mem_cons, ← ih, ← lenPrefixed_isSome_iff]
    simp only [frameFields, Option.bind_eq_bind, Option.pure_def, Option.isSome_iff_exists,
      Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨_, pf, hpf, pfs, hpfs, rfl⟩
      exact ⟨⟨pf, hpf⟩, ⟨pfs, hpfs⟩⟩
    · rintro ⟨⟨pf, hpf⟩, ⟨pfs, hpfs⟩⟩
      exact ⟨pf ++ pfs, pf, hpf, pfs, hpfs, rfl⟩

/-- Prefix-free injectivity of `frameFields` on equal-length field lists: equality of two framed
sequences followed by arbitrary suffixes recovers both field lists and both suffixes. -/
theorem frameFields_append_inj {fs₁ fs₂ : List (List Byte)} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : frameFields fs₁ = some b₁) (h₂ : frameFields fs₂ = some b₂)
    (hlen : fs₁.length = fs₂.length) (heq : b₁ ++ r₁ = b₂ ++ r₂) :
    fs₁ = fs₂ ∧ r₁ = r₂ := by
  induction fs₁ generalizing fs₂ b₁ b₂ with
  | nil =>
    cases fs₂ with
    | nil =>
      cases h₁
      cases h₂
      exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons f₁ fs₁ ih =>
    cases fs₂ with
    | nil => simp at hlen
    | cons f₂ fs₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [frameFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h₁ h₂
      obtain ⟨pf₁, hpf₁, pfs₁, hpfs₁, rfl⟩ := h₁
      obtain ⟨pf₂, hpf₂, pfs₂, hpfs₂, rfl⟩ := h₂
      simp only [List.append_assoc] at heq
      obtain ⟨hf, hrest⟩ := lenPrefixed_append_inj hpf₁ hpf₂ heq
      obtain ⟨hfs, hr⟩ := ih hpfs₁ hpfs₂ hlen hrest
      exact ⟨by rw [hf, hfs], hr⟩

/-- Arity separation for `frameFields`: two framed sequences of different field counts followed by
the same trailing suffix can never collide. -/
theorem frameFields_ne_of_length_ne {fs₁ fs₂ : List (List Byte)} {b₁ b₂ s : List Byte}
    (h₁ : frameFields fs₁ = some b₁) (h₂ : frameFields fs₂ = some b₂)
    (hlen : fs₁.length ≠ fs₂.length) :
    b₁ ++ s ≠ b₂ ++ s := by
  intro heq
  induction fs₁ generalizing fs₂ b₁ b₂ with
  | nil =>
    cases fs₂ with
    | nil => exact hlen rfl
    | cons f₂ fs₂ =>
      cases h₁
      simp only [frameFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h₂
      obtain ⟨pf₂, hpf₂, pfs₂, _, rfl⟩ := h₂
      have hlen_eq := congrArg List.length heq
      simp only [List.nil_append, List.length_append, lenPrefixed_length hpf₂] at hlen_eq
      omega
  | cons f₁ fs₁ ih =>
    cases fs₂ with
    | nil =>
      cases h₂
      simp only [frameFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h₁
      obtain ⟨pf₁, hpf₁, pfs₁, _, rfl⟩ := h₁
      have hlen_eq := congrArg List.length heq
      simp only [List.nil_append, List.length_append, lenPrefixed_length hpf₁] at hlen_eq
      omega
    | cons f₂ fs₂ =>
      simp only [List.length_cons, ne_eq, Nat.add_right_cancel_iff] at hlen
      simp only [frameFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h₁ h₂
      obtain ⟨pf₁, hpf₁, pfs₁, hpfs₁, rfl⟩ := h₁
      obtain ⟨pf₂, hpf₂, pfs₂, hpfs₂, rfl⟩ := h₂
      simp only [List.append_assoc] at heq
      obtain ⟨_, hrest⟩ := lenPrefixed_append_inj hpf₁ hpf₂ heq
      exact ih hpfs₁ hpfs₂ hlen hrest

/-! ### RFC 9497 context string, standalone DSTs, and wire transcripts -/

/-- Encode an ASCII string as a list of `Cslib.Crypto.Byte`, taking each character code modulo
`256`. Intended for ASCII protocol labels and ciphersuite identifiers. -/
@[expose] def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- RFC 9497 mode byte `0x00` for base `OPRF` (locator not verified). -/
@[expose] def modeOPRF : Byte := 0x00

/-- RFC 9497 mode byte `0x01` for verifiable `VOPRF` (locator not verified). -/
@[expose] def modeVOPRF : Byte := 0x01

/-- RFC 9497 mode byte `0x02` for partially oblivious `POPRF` (locator not verified). -/
@[expose] def modePOPRF : Byte := 0x02

/-- RFC 9497 `CreateContextString(mode, suiteID) = "OPRFV1-" || I2OSP(mode, 1) || "-" || suiteID`
(locator not verified). Since `modeByte : Byte` already represents a 1-byte unsigned integer
(`i2osp 1 modeByte.val = some [modeByte]`), it is embedded directly as `[modeByte]`. -/
@[expose] def createContextString (modeByte : Byte) (suiteID : List Byte) : List Byte :=
  asciiBytes "OPRFV1-" ++ [modeByte] ++ asciiBytes "-" ++ suiteID

/-- The context string adds exactly 9 header bytes (`"OPRFV1-"`, `modeByte`, `"-"`) to `suiteID`. -/
@[simp, scoped grind =] theorem createContextString_length (modeByte : Byte)
    (suiteID : List Byte) :
    (createContextString modeByte suiteID).length = 9 + suiteID.length := by
  simp [createContextString, asciiBytes]
  omega

/-- `createContextString` is jointly injective in the mode byte and ciphersuite identifier. -/
theorem createContextString_injective {m₁ m₂ : Byte} {s₁ s₂ : List Byte}
    (h : createContextString m₁ s₁ = createContextString m₂ s₂) :
    m₁ = m₂ ∧ s₁ = s₂ := by
  simp only [createContextString, List.append_assoc, List.cons_append, List.nil_append] at h
  have htail := List.append_cancel_left h
  simp only [List.cons.injEq] at htail
  exact ⟨htail.1, List.append_cancel_left htail.2⟩

/-- Standalone domain-separation tag kinds concatenated directly with `createContextString` in
RFC 9497 (locator not verified). -/
inductive DomainTag where
  /-- `"HashToGroup-"` prefix for input-to-group hashing `H1`. -/
  | hashToGroup
  /-- `"HashToScalar-"` prefix for scalar hashing (`H3`, composite weights, challenges). -/
  | hashToScalar
  /-- `"DeriveKeyPair"` prefix for deterministic key-pair derivation. -/
  | deriveKeyPair
  /-- `"Seed-"` prefix for batched DLEQ composite-weight seed derivation. -/
  | seed
  deriving DecidableEq, Repr

/-- Exact ASCII prefix bytes for each standalone `DomainTag`. -/
@[expose] def DomainTag.prefixBytes : DomainTag → List Byte
  | .hashToGroup => asciiBytes "HashToGroup-"
  | .hashToScalar => asciiBytes "HashToScalar-"
  | .deriveKeyPair => asciiBytes "DeriveKeyPair"
  | .seed => asciiBytes "Seed-"

/-- Standalone RFC 9497 domain-separation tag `tag.prefixBytes ++ createContextString modeByte
suiteID` (locator not verified). -/
@[expose] def dst (tag : DomainTag) (modeByte : Byte) (suiteID : List Byte) : List Byte :=
  tag.prefixBytes ++ createContextString modeByte suiteID

/-- RFC 9497 `HashToGroup` DST `"HashToGroup-" || contextString` (locator not verified). -/
abbrev hashToGroupDST (modeByte : Byte) (suiteID : List Byte) : List Byte :=
  dst .hashToGroup modeByte suiteID

/-- RFC 9497 `HashToScalar` DST `"HashToScalar-" || contextString` (locator not verified). -/
abbrev hashToScalarDST (modeByte : Byte) (suiteID : List Byte) : List Byte :=
  dst .hashToScalar modeByte suiteID

/-- RFC 9497 `DeriveKeyPair` DST `"DeriveKeyPair" || contextString` (locator not verified). -/
abbrev deriveKeyPairDST (modeByte : Byte) (suiteID : List Byte) : List Byte :=
  dst .deriveKeyPair modeByte suiteID

/-- RFC 9497 `Seed` DST `"Seed-" || contextString` (locator not verified). -/
abbrev seedDST (modeByte : Byte) (suiteID : List Byte) : List Byte :=
  dst .seed modeByte suiteID

/-- The four `DomainTag.prefixBytes` prefixes are pairwise prefix-free. -/
private theorem prefixBytes_append_inj {t₁ t₂ : DomainTag} {a b : List Byte}
    (h : t₁.prefixBytes ++ a = t₂.prefixBytes ++ b) :
    t₁ = t₂ ∧ a = b := by
  by_cases ht : t₁ = t₂
  · subst ht
    exact ⟨rfl, List.append_cancel_left h⟩
  · exfalso
    cases t₁ <;> cases t₂ <;> first | exact ht rfl | simp [DomainTag.prefixBytes, asciiBytes] at h

/-- Joint cross-tag, cross-mode, and cross-ciphersuite collision-freedom of `dst`: any two distinct
`(tag, modeByte, suiteID)` triples produce distinct DST byte lists. -/
theorem dst_injective {t₁ t₂ : DomainTag} {m₁ m₂ : Byte} {s₁ s₂ : List Byte}
    (h : dst t₁ m₁ s₁ = dst t₂ m₂ s₂) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  obtain ⟨ht, hctx⟩ := prefixBytes_append_inj h
  exact ⟨ht, createContextString_injective hctx⟩

/-! #### Length-prefixed RFC 9497 hash transcripts -/

/-- RFC 9497 `OPRF` / `VOPRF` `Finalize` hash input:
`I2OSP(|input|, 2) || input || I2OSP(|unblinded|, 2) || unblinded || "Finalize"`
(locator not verified). -/
@[expose] def finalizeInput (input unblinded : List Byte) : Option (List Byte) :=
  (frameFields [input, unblinded]).map (· ++ asciiBytes "Finalize")

/-- RFC 9497 `POPRF` `Finalize` hash input:
`I2OSP(|input|, 2) || input || I2OSP(|info|, 2) || info || I2OSP(|unblinded|, 2) || unblinded ||
"Finalize"` (locator not verified). -/
@[expose] def poprfFinalizeInput (input info unblinded : List Byte) : Option (List Byte) :=
  (frameFields [input, info, unblinded]).map (· ++ asciiBytes "Finalize")

/-- RFC 9497 `ComputeComposites` seed hash input:
`I2OSP(|pkS|, 2) || pkS || I2OSP(|seedDST|, 2) || seedDST` (locator not verified). -/
@[expose] def seedInput (pkS : List Byte) (modeByte : Byte) (suiteID : List Byte) :
    Option (List Byte) :=
  frameFields [pkS, seedDST modeByte suiteID]

/-- RFC 9497 `ComputeComposites` per-element `HashToScalar` input:
`I2OSP(|seed|, 2) || seed || I2OSP(index, 2) || I2OSP(|mi|, 2) || mi || I2OSP(|zi|, 2) || zi ||
"Composite"` (locator not verified). -/
@[expose] def compositeInput (seed : List Byte) (index : ℕ) (mi zi : List Byte) :
    Option (List Byte) := do
  let pSeed ← lenPrefixed seed
  let pIdx ← i2osp 2 index
  let pPair ← frameFields [mi, zi]
  pure (pSeed ++ pIdx ++ pPair ++ asciiBytes "Composite")

/-- RFC 9497 `GenerateProof` / `VerifyProof` Fiat–Shamir challenge `HashToScalar` input:
`I2OSP(|bm|, 2) || bm || I2OSP(|a0|, 2) || a0 || I2OSP(|a1|, 2) || a1 || I2OSP(|a2|, 2) || a2 ||
I2OSP(|a3|, 2) || a3 || "Challenge"` (locator not verified). -/
@[expose] def challengeInput (bm a0 a1 a2 a3 : List Byte) : Option (List Byte) :=
  (frameFields [bm, a0, a1, a2, a3]).map (· ++ asciiBytes "Challenge")

/-- RFC 9497 `POPRF` tweak `HashToScalar` input:
`"Info" || I2OSP(|info|, 2) || info`, returning `none` when `65536 ≤ info.length`
(locator not verified). -/
@[expose] def framedInfo (info : List Byte) : Option (List Byte) :=
  (lenPrefixed info).map (asciiBytes "Info" ++ ·)

/-- RFC 9497 `DeriveKeyPair` `HashToScalar` input:
`seed || I2OSP(|info|, 2) || info || I2OSP(counter, 1)`, returning `none` when
`65536 ≤ info.length` (locator not verified). -/
@[expose] def deriveKeyPairInput (seed info : List Byte) (counter : Byte) : Option (List Byte) :=
  (lenPrefixed info).map fun pInfo => seed ++ pInfo ++ [counter]

/-- `finalizeInput input unblinded` succeeds if and only if both inputs have length `< 65536`. -/
@[simp, scoped grind =] theorem finalizeInput_isSome_iff {input unblinded : List Byte} :
    (finalizeInput input unblinded).isSome ↔ input.length < 65536 ∧ unblinded.length < 65536 := by
  simp [finalizeInput]

/-- `poprfFinalizeInput input info unblinded` succeeds if and only if all three inputs have length
`< 65536`. -/
@[simp, scoped grind =] theorem poprfFinalizeInput_isSome_iff {input info unblinded : List Byte} :
    (poprfFinalizeInput input info unblinded).isSome ↔
      input.length < 65536 ∧ info.length < 65536 ∧ unblinded.length < 65536 := by
  simp [poprfFinalizeInput]

/-- `seedInput pkS modeByte suiteID` succeeds if and only if `pkS` and `seedDST modeByte suiteID`
both have length `< 65536`. -/
@[simp, scoped grind =] theorem seedInput_isSome_iff {pkS : List Byte} {modeByte : Byte}
    {suiteID : List Byte} :
    (seedInput pkS modeByte suiteID).isSome ↔
      pkS.length < 65536 ∧ (seedDST modeByte suiteID).length < 65536 := by
  simp [seedInput]

/-- `compositeInput seed index mi zi` succeeds if and only if `index < 65536` and `seed`, `mi`,
and `zi` all have length `< 65536`. -/
@[simp, scoped grind =] theorem compositeInput_isSome_iff {seed mi zi : List Byte} {index : ℕ} :
    (compositeInput seed index mi zi).isSome ↔
      seed.length < 65536 ∧ index < 65536 ∧ mi.length < 65536 ∧ zi.length < 65536 := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    simp only [compositeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ht
    obtain ⟨ps, hps, pi, hpi, pp, hpp, _⟩ := ht
    have hpair := frameFields_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨pp, hpp⟩)
    exact ⟨lenPrefixed_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨ps, hps⟩),
      by simpa using i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨pi, hpi⟩),
      hpair mi (by simp), hpair zi (by simp)⟩
  · rintro ⟨hseed, hidx, hmi, hzi⟩
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp (lenPrefixed_isSome_iff.mpr hseed)
    obtain ⟨pi, hpi⟩ :=
      Option.isSome_iff_exists.mp ((i2osp_isSome_iff (len := 2) (n := index)).mpr hidx)
    have hpair_some : (frameFields [mi, zi]).isSome := by
      simp [hmi, hzi]
    obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.mp hpair_some
    exact Option.isSome_iff_exists.mpr
      ⟨ps ++ pi ++ pp ++ asciiBytes "Composite", by simp [compositeInput, hps, hpi, hpp]⟩

/-- `challengeInput bm a0 a1 a2 a3` succeeds if and only if all five inputs have length
`< 65536`. -/
@[simp, scoped grind =] theorem challengeInput_isSome_iff {bm a0 a1 a2 a3 : List Byte} :
    (challengeInput bm a0 a1 a2 a3).isSome ↔
      bm.length < 65536 ∧ a0.length < 65536 ∧ a1.length < 65536 ∧
      a2.length < 65536 ∧ a3.length < 65536 := by
  simp [challengeInput]

/-- `framedInfo info` succeeds if and only if `info.length < 65536`. -/
@[simp, scoped grind =] theorem framedInfo_isSome_iff {info : List Byte} :
    (framedInfo info).isSome ↔ info.length < 65536 := by
  simp [framedInfo]

/-- `deriveKeyPairInput seed info counter` succeeds if and only if `info.length < 65536`. -/
@[simp, scoped grind =] theorem deriveKeyPairInput_isSome_iff {seed info : List Byte}
    {counter : Byte} :
    (deriveKeyPairInput seed info counter).isSome ↔ info.length < 65536 := by
  simp [deriveKeyPairInput]

/-- `finalizeInput` is jointly injective in `input` and `unblinded`. -/
theorem finalizeInput_injective {i₁ u₁ i₂ u₂ t : List Byte}
    (h₁ : finalizeInput i₁ u₁ = some t) (h₂ : finalizeInput i₂ u₂ = some t) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  have ⟨hlist, _⟩ := frameFields_append_inj hb₂ hb₁ rfl heq
  simpa only [List.cons.injEq, and_true] using hlist.symm

/-- `poprfFinalizeInput` is jointly injective in `input`, `info`, and `unblinded`. -/
theorem poprfFinalizeInput_injective {i₁ info₁ u₁ i₂ info₂ u₂ t : List Byte}
    (h₁ : poprfFinalizeInput i₁ info₁ u₁ = some t)
    (h₂ : poprfFinalizeInput i₂ info₂ u₂ = some t) :
    i₁ = i₂ ∧ info₁ = info₂ ∧ u₁ = u₂ := by
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  have ⟨hlist, _⟩ := frameFields_append_inj hb₂ hb₁ rfl heq
  simpa only [List.cons.injEq, and_true] using hlist.symm

/-- An `OPRF`/`VOPRF` `finalizeInput` transcript can never collide with a `POPRF`
`poprfFinalizeInput` transcript, even though both end in `"Finalize"`. -/
theorem finalizeInput_ne_poprfFinalizeInput {i₁ u₁ i₂ info₂ u₂ t : List Byte}
    (h₁ : finalizeInput i₁ u₁ = some t) :
    poprfFinalizeInput i₂ info₂ u₂ ≠ some t := by
  intro h₂
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  exact frameFields_ne_of_length_ne hb₂ hb₁ (by simp) heq

/-- `seedInput` is jointly injective in `pkS`, `modeByte`, and `suiteID`. -/
theorem seedInput_injective {pk₁ pk₂ s₁ s₂ t : List Byte} {m₁ m₂ : Byte}
    (h₁ : seedInput pk₁ m₁ s₁ = some t) (h₂ : seedInput pk₂ m₂ s₂ = some t) :
    pk₁ = pk₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  have ⟨hlist, _⟩ := frameFields_append_inj (r₁ := []) (r₂ := []) h₁ h₂ rfl (by simp)
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨_, hm, hs⟩ := dst_injective hlist.2
  exact ⟨hlist.1, hm, hs⟩

/-- `compositeInput` is jointly injective in `seed`, `index`, `mi`, and `zi`. -/
theorem compositeInput_injective {seed₁ mi₁ zi₁ seed₂ mi₂ zi₂ t : List Byte} {idx₁ idx₂ : ℕ}
    (h₁ : compositeInput seed₁ idx₁ mi₁ zi₁ = some t)
    (h₂ : compositeInput seed₂ idx₂ mi₂ zi₂ = some t) :
    seed₁ = seed₂ ∧ idx₁ = idx₂ ∧ mi₁ = mi₂ ∧ zi₁ = zi₂ := by
  simp only [compositeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁ h₂
  obtain ⟨ps₁, hps₁, pi₁, hpi₁, pp₁, hpp₁, rfl⟩ := h₁
  obtain ⟨ps₂, hps₂, pi₂, hpi₂, pp₂, hpp₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hseed, hrest₁⟩ := lenPrefixed_append_inj hps₂ hps₁ heq
  have hilen : pi₂.length = pi₁.length := by rw [i2osp_length hpi₂, i2osp_length hpi₁]
  obtain ⟨hidxBytes, hrest₂⟩ := List.append_inj hrest₁ hilen
  have hidx : idx₂ = idx₁ := i2osp_injective (hpi₂.trans (congrArg some hidxBytes)) hpi₁
  obtain ⟨hpair, _⟩ := frameFields_append_inj hpp₂ hpp₁ rfl hrest₂
  simp only [List.cons.injEq, and_true] at hpair
  exact ⟨hseed.symm, hidx.symm, hpair.1.symm, hpair.2.symm⟩

/-- `challengeInput` is jointly injective in all five serialized group elements. -/
theorem challengeInput_injective
    {bm₁ a0₁ a1₁ a2₁ a3₁ bm₂ a0₂ a1₂ a2₂ a3₂ t : List Byte}
    (h₁ : challengeInput bm₁ a0₁ a1₁ a2₁ a3₁ = some t)
    (h₂ : challengeInput bm₂ a0₂ a1₂ a2₂ a3₂ = some t) :
    bm₁ = bm₂ ∧ a0₁ = a0₂ ∧ a1₁ = a1₂ ∧ a2₁ = a2₂ ∧ a3₁ = a3₂ := by
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  have ⟨hlist, _⟩ := frameFields_append_inj hb₂ hb₁ rfl heq
  simpa only [List.cons.injEq, and_true] using hlist.symm

/-- A `compositeInput` transcript can never collide with a `challengeInput` transcript under the
shared `HashToScalar` oracle, because their trailing ASCII labels (`"Composite"` vs. `"Challenge"`)
differ at the penultimate byte. -/
theorem compositeInput_ne_challengeInput
    {seed mi zi bm a0 a1 a2 a3 t : List Byte} {idx : ℕ}
    (h₁ : compositeInput seed idx mi zi = some t) :
    challengeInput bm a0 a1 a2 a3 ≠ some t := by
  intro h₂
  simp only [compositeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁
  obtain ⟨ps, _, pi, _, pp, _, rfl⟩ := h₁
  obtain ⟨bc, _, heq⟩ := Option.map_eq_some_iff.mp h₂
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, asciiBytes] at hrev
  simp at hrev

/-- Round-trip deserialization for `framedInfo`: stripping the 4-byte `"Info"` prefix and calling
`parseLenPrefixed` recovers `info` and any trailing bytes `rest`. -/
theorem parseLenPrefixed_framedInfo_drop {info framed : List Byte}
    (h : framedInfo info = some framed) (rest : List Byte) :
    parseLenPrefixed ((framed ++ rest).drop 4) = some (info, rest) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hlen : (asciiBytes "Info").length = 4 := rfl
  rw [List.append_assoc, ← hlen, List.drop_left]
  exact parseLenPrefixed_append hp rest

/-- `framedInfo` is injective on successful framings. -/
theorem framedInfo_injective {info₁ info₂ t : List Byte}
    (h₁ : framedInfo info₁ = some t) (h₂ : framedInfo info₂ = some t) :
    info₁ = info₂ := by
  have hp := (parseLenPrefixed_framedInfo_drop h₁ []).symm.trans
    (parseLenPrefixed_framedInfo_drop h₂ [])
  exact (Prod.mk.inj (Option.some.inj hp)).1

/-- Round-trip deserialization for `deriveKeyPairInput`: stripping the fixed-length `seed` prefix
and calling `parseLenPrefixed` recovers `(info, [counter])`. -/
theorem parseLenPrefixed_deriveKeyPairInput_drop {seed info framed : List Byte} {counter : Byte}
    (h : deriveKeyPairInput seed info counter = some framed) :
    parseLenPrefixed (framed.drop seed.length) = some (info, [counter]) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.append_assoc, List.drop_left]
  exact parseLenPrefixed_append hp [counter]

/-- `deriveKeyPairInput` is jointly injective in `(seed, info, counter)` whenever both seeds have
the same byte length (e.g., the fixed ciphersuite seed length `Ns`). -/
theorem deriveKeyPairInput_injective {seed₁ info₁ seed₂ info₂ t : List Byte} {c₁ c₂ : Byte}
    (hlen : seed₁.length = seed₂.length)
    (h₁ : deriveKeyPairInput seed₁ info₁ c₁ = some t)
    (h₂ : deriveKeyPairInput seed₂ info₂ c₂ = some t) :
    seed₁ = seed₂ ∧ info₁ = info₂ ∧ c₁ = c₂ := by
  obtain ⟨p₁, hp₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨p₂, hp₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hseed, htail⟩ := List.append_inj heq hlen.symm
  obtain ⟨hinfo, hc⟩ := lenPrefixed_append_inj hp₂ hp₁ htail
  exact ⟨hseed.symm, hinfo.symm, (List.cons.inj hc).1.symm⟩

/-- If a `framedInfo` transcript begins with `lenPrefixed x`, then `x.length` must equal
`os2ip [0x49, 0x6e] = 0x496e` (`18798`), the 2-byte big-endian integer encoded by `"In"`. -/
private theorem length_eq_of_framedInfo_eq_lenPrefixed_append {info x px rest t : List Byte}
    (h₁ : framedInfo info = some t) (h₂ : lenPrefixed x = some px)
    (heq : px ++ rest = t) : x.length = 0x496e := by
  obtain ⟨pInfo, _, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h₂
  have hlen : hdr.length = 2 := i2osp_length hhdr
  match hdr, hlen, hhdr with
  | [b₀, b₁], _, hhdr =>
    have hinfo : asciiBytes "Info" = [0x49, 0x6e, 0x66, 0x6f] := by decide
    have htake := congrArg (List.take 2) heq
    rw [hinfo] at htake
    simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero] at htake
    have hos := os2ip_i2osp hhdr
    rw [htake] at hos
    exact hos.symm.trans (by decide)

/-- A `POPRF` `framedInfo` transcript can never collide with a `compositeInput` transcript under
the shared `HashToScalar` oracle whenever `seed.length ≠ 0x496e` (`18798`, the 2-byte big-endian
encoding of `"In"`). -/
theorem framedInfo_ne_compositeInput {info seed mi zi t : List Byte} {idx : ℕ}
    (hseed : seed.length ≠ 0x496e) (h₁ : framedInfo info = some t) :
    compositeInput seed idx mi zi ≠ some t := by
  intro h₂
  simp only [compositeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₂
  obtain ⟨ps, hps, pi, _, pp, _, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  exact hseed (length_eq_of_framedInfo_eq_lenPrefixed_append h₁ hps heq)

/-- A `POPRF` `framedInfo` transcript can never collide with a `challengeInput` transcript under
the shared `HashToScalar` oracle whenever `bm.length ≠ 0x496e` (`18798`, the 2-byte big-endian
encoding of `"In"`). -/
theorem framedInfo_ne_challengeInput {info bm a0 a1 a2 a3 t : List Byte}
    (hbm : bm.length ≠ 0x496e) (h₁ : framedInfo info = some t) :
    challengeInput bm a0 a1 a2 a3 ≠ some t := by
  intro h₂
  obtain ⟨bc, hbc, heq⟩ := Option.map_eq_some_iff.mp h₂
  simp only [frameFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hbc
  obtain ⟨pbm, hpbm, pRest, _, rfl⟩ := hbc
  simp only [List.append_assoc] at heq
  exact hbm (length_eq_of_framedInfo_eq_lenPrefixed_append h₁ hpbm heq)

/-! ### The five ciphersuites of RFC 9497 -/

/-- The five ciphersuites of RFC 9497 (locator not verified). -/
inductive Ciphersuite where
  /-- `OPRF(P-256, SHA-256)` (`"P256-SHA256"`). -/
  | p256Sha256
  /-- `OPRF(P-384, SHA-384)` (`"P384-SHA384"`). -/
  | p384Sha384
  /-- `OPRF(P-521, SHA-512)` (`"P521-SHA512"`). -/
  | p521Sha512
  /-- `OPRF(ristretto255, SHA-512)` (`"ristretto255-SHA512"`). -/
  | ristretto255Sha512
  /-- `OPRF(decaf448, SHAKE256)` (`"decaf448-SHAKE256"`). -/
  | decaf448Shake256
  deriving DecidableEq, Repr

/-- Wire-level parameter record for an RFC 9497 ciphersuite (locator not verified), using RFC 9497's
parameter names `Ne`, `Ns`, and `Nh`. -/
structure CiphersuiteParams where
  /-- ASCII ciphersuite identifier embedded in `createContextString`. -/
  suiteID : String
  /-- Serialized group-element (`SerializeElement`) length in bytes (`Ne` in RFC 9497). -/
  Ne : ℕ
  /-- Serialized scalar (`SerializeScalar`) length in bytes (`Ns` in RFC 9497). -/
  Ns : ℕ
  /-- Output length of `Hash` (`Finalize` / `Evaluate`) in bytes (`Nh` in RFC 9497). -/
  Nh : ℕ
  deriving DecidableEq, Repr

/-- ASCII byte representation of `p.suiteID`. -/
@[expose] def CiphersuiteParams.suiteIDBytes (p : CiphersuiteParams) : List Byte :=
  asciiBytes p.suiteID

/-- RFC 9497 parameters for `OPRF(P-256, SHA-256)` (SEC 1 compressed points; locator not
verified). -/
@[expose] def p256Sha256 : CiphersuiteParams where
  suiteID := "P256-SHA256"
  Ne := 33
  Ns := 32
  Nh := 32

/-- RFC 9497 parameters for `OPRF(P-384, SHA-384)` (SEC 1 compressed points; locator not
verified). -/
@[expose] def p384Sha384 : CiphersuiteParams where
  suiteID := "P384-SHA384"
  Ne := 49
  Ns := 48
  Nh := 48

/-- RFC 9497 parameters for `OPRF(P-521, SHA-512)` (SEC 1 compressed points; locator not
verified). -/
@[expose] def p521Sha512 : CiphersuiteParams where
  suiteID := "P521-SHA512"
  Ne := 67
  Ns := 66
  Nh := 64

/-- RFC 9497 parameters for `OPRF(ristretto255, SHA-512)` (locator not verified). -/
@[expose] def ristretto255Sha512 : CiphersuiteParams where
  suiteID := "ristretto255-SHA512"
  Ne := 32
  Ns := 32
  Nh := 64

/-- RFC 9497 parameters for `OPRF(decaf448, SHAKE256)` (64-byte `SHAKE256` output; locator not
verified). -/
@[expose] def decaf448Shake256 : CiphersuiteParams where
  suiteID := "decaf448-SHAKE256"
  Ne := 56
  Ns := 56
  Nh := 64

/-- Parameter record associated with each of the five ciphersuites of RFC 9497. -/
@[expose] def Ciphersuite.params : Ciphersuite → CiphersuiteParams
  | .p256Sha256 => Wire.p256Sha256
  | .p384Sha384 => Wire.p384Sha384
  | .p521Sha512 => Wire.p521Sha512
  | .ristretto255Sha512 => Wire.ristretto255Sha512
  | .decaf448Shake256 => Wire.decaf448Shake256

/-- All five ciphersuites of RFC 9497 have pairwise-distinct `suiteIDBytes`. -/
theorem ciphersuite_suiteIDBytes_injective :
    Function.Injective fun c : Ciphersuite => c.params.suiteIDBytes := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> first | rfl | exact absurd h (by decide)

/-- All five ciphersuites of RFC 9497 have pairwise-distinct string `suiteID`s. -/
theorem ciphersuite_suiteID_injective :
    Function.Injective fun c : Ciphersuite => c.params.suiteID :=
  fun _ _ h => ciphersuite_suiteIDBytes_injective (congrArg asciiBytes h)

/-- Cross-tag, cross-mode, and cross-ciphersuite DST collision-freedom over all five ciphersuites
of RFC 9497. -/
theorem ciphersuite_dst_injective {t₁ t₂ : DomainTag} {m₁ m₂ : Byte} {c₁ c₂ : Ciphersuite}
    (h : dst t₁ m₁ c₁.params.suiteIDBytes = dst t₂ m₂ c₂.params.suiteIDBytes) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  obtain ⟨ht, hm, hs⟩ := dst_injective h
  exact ⟨ht, hm, ciphersuite_suiteIDBytes_injective hs⟩

/-- For every ciphersuite of RFC 9497 and every mode byte, `seedDST` fits in 2-byte `lenPrefixed`
framing. -/
theorem ciphersuite_seedDST_fit_lenPrefixed (c : Ciphersuite) (m : Byte) :
    (lenPrefixed (seedDST m c.params.suiteIDBytes)).isSome := by
  rw [lenPrefixed_isSome_iff]
  simp only [seedDST, dst, DomainTag.prefixBytes, List.length_append, createContextString_length,
    CiphersuiteParams.suiteIDBytes, asciiBytes, List.length_map]
  cases c <;> decide

/-- For every ciphersuite of RFC 9497, a `POPRF` `framedInfo` transcript can never collide with a
`compositeInput` transcript whose `seed` has the ciphersuite hash output length `c.params.Nh`
(since `Nh ≤ 64 < 0x496e`). -/
theorem ciphersuite_framedInfo_ne_compositeInput (c : Ciphersuite)
    {info seed mi zi t : List Byte} {idx : ℕ}
    (hseed : seed.length = c.params.Nh) (h₁ : framedInfo info = some t) :
    compositeInput seed idx mi zi ≠ some t :=
  framedInfo_ne_compositeInput (hseed ▸ by cases c <;> decide) h₁

/-- For every ciphersuite of RFC 9497, a `POPRF` `framedInfo` transcript can never collide with a
`challengeInput` transcript whose leading serialized element `bm` has the ciphersuite element
length `c.params.Ne` (since `Ne ≤ 67 < 0x496e`). -/
theorem ciphersuite_framedInfo_ne_challengeInput (c : Ciphersuite)
    {info bm a0 a1 a2 a3 t : List Byte}
    (hbm : bm.length = c.params.Ne) (h₁ : framedInfo info = some t) :
    challengeInput bm a0 a1 a2 a3 ≠ some t :=
  framedInfo_ne_challengeInput (hbm ▸ by cases c <;> decide) h₁

/-! ### Concrete byte-layout evaluations -/

private example : lenPrefixed [] = some [0x00, 0x00] := rfl
private example : lenPrefixed [0xaa, 0xbb, 0xcc] = some [0x00, 0x03, 0xaa, 0xbb, 0xcc] := rfl
private example : parseLenPrefixed [0x00] = none := rfl
private example : parseLenPrefixed [0x00, 0x03, 0xaa, 0xbb] = none := by decide

private example :
    finalizeInput [0x01, 0x02] [0x03] =
      some ([0x00, 0x02, 0x01, 0x02, 0x00, 0x01, 0x03] ++ asciiBytes "Finalize") := rfl

private example :
    poprfFinalizeInput [0x01] [0x02] [0x03] =
      some ([0x00, 0x01, 0x01, 0x00, 0x01, 0x02, 0x00, 0x01, 0x03] ++ asciiBytes "Finalize") := rfl

private example :
    framedInfo [0x01, 0x02] = some (asciiBytes "Info" ++ [0x00, 0x02, 0x01, 0x02]) := rfl

private example :
    deriveKeyPairInput [0xaa, 0xbb] [0x01] 0x05 =
      some [0xaa, 0xbb, 0x00, 0x01, 0x01, 0x05] := rfl

end Cslib.Crypto.Protocols.OPRF.RFC9497.Wire
