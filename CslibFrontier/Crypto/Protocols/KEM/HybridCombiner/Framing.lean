/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core

/-!
# CFRG Hybrid KEM Wire Framing, Fixed-Length Combiners, and Suffix-Free Labels

This module formalizes the exact fixed-length byte framing and domain-separation rules of
[ConnollyBarnesGrubbs2026], Sections 3, 5, 5.1.3, 6.5.1, 6.5.2, and 7 (and PR `#130` Section 5.7),
reusing `HybridPublicKey`, `HybridCiphertext`, `QSFInput`, `XWingInput`, `xWingLabel`, and
`encodeXWingBytes` from `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core`.

Unlike the length-prefixed `encodeQSFBytes` in `Core`, [ConnollyBarnesGrubbs2026] Section 5.1.3
and Section 6.5.2 concatenate fixed-length component values directly without length prefixes,
relying on fixed per-component lengths (`Nek`, `Nct`, `Nelem`, `Nss`) for intra-instance
injectivity and suffix-free registered `Label` sets (Sections 6.5.1 and 7) for cross-instance
and cross-framework domain separation.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.splitBytes`: fallible byte-string splitting
  `split(N1, N2, x)` ([ConnollyBarnesGrubbs2026], Section 3), rejecting any input whose length
  differs from `N1 + N2`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeHybridPublicKeyBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decodeHybridPublicKeyBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeHybridCiphertextBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decodeHybridCiphertextBytes`: fixed-width wire
  serialization and fallible parsing for hybrid encapsulation keys and ciphertexts.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.C2PRIInput`: input record to `C2PRICombiner`
  `(ss_PQ, ss_T, ct_T, ek_T, label)` ([ConnollyBarnesGrubbs2026], Section 5.1.3).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeUniversalBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeC2PRIBytes`: exact fixed-length KDF input
  framings for `UniversalCombiner` and `C2PRICombiner`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.mlkem768P256Label`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.mlkem1024P384Label`: exact ASCII wire labels for the
  NIST-curve concrete profiles ([ConnollyBarnes2026], Sections 4.1 and 4.3), defined via
  `Cslib.Crypto.asciiBytes`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.splitBytes_append`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.splitBytes_eq_none_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.splitBytes_eq_some_iff`: exact specification and
  round-trip laws for `splitBytes`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeUniversalBytes_injective`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeC2PRIBytes_injective`: fixed-length
  intra-instance injectivity of `UniversalCombiner` and `C2PRICombiner` byte framings.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeUniversalBytes_injective_of_isSuffixFree`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeC2PRIBytes_injective_of_isSuffixFree`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodeUniversalBytes_ne_c2pri_of_isSuffixFree`:
  cross-instance (with label-guarded field lengths) and cross-framework domain separation for
  `Cslib.Language.IsSuffixFree` label sets.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.concreteHybridLabels_isSuffixFree`: the three
  concrete profile labels (`MLKEM768-P256`, `\.//^\`, `MLKEM1024-P384`) form a
  `Cslib.Language.IsSuffixFree` set.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 3, 5, 5.1.3, 6.5.1, 6.5.2, and 7.
* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnes2026], Sections 4.1–4.3.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto

/-! ### Fixed-Length Byte Splitting and Wire Codecs -/

/-- Fallible fixed-length byte-string split `split(n₁, n₂, x)` ([ConnollyBarnesGrubbs2026],
Section 3): returns `some (x.take n₁, x.drop n₁)` when `x.length = n₁ + n₂` and `none` otherwise.
-/
@[expose] def splitBytes (n₁ n₂ : ℕ) (x : List Byte) : Option (List Byte × List Byte) :=
  if x.length = n₁ + n₂ then some (x.take n₁, x.drop n₁) else none

/-- `splitBytes n₁ n₂ x` fails if and only if `x.length ≠ n₁ + n₂`. -/
@[simp, scoped grind =] theorem splitBytes_eq_none_iff {n₁ n₂ : ℕ} {x : List Byte} :
    splitBytes n₁ n₂ x = none ↔ x.length ≠ n₁ + n₂ := by
  simp only [splitBytes]
  split_ifs with h
  · simp only [false_iff, not_not, h]
  · simp only [ne_eq, h, not_false_eq_true]

/-- Exact characterization of `splitBytes n₁ n₂ x = some (a, b)`. -/
theorem splitBytes_eq_some_iff {n₁ n₂ : ℕ} {x a b : List Byte} :
    splitBytes n₁ n₂ x = some (a, b) ↔ a.length = n₁ ∧ b.length = n₂ ∧ a ++ b = x := by
  constructor
  · intro h
    simp only [splitBytes] at h
    split_ifs at h with hlen
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_, List.take_append_drop n₁ x⟩
    · simp only [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right n₁ n₂)]
    · simp only [List.length_drop, hlen, Nat.add_sub_cancel_left]
  · rintro ⟨ha, hb, rfl⟩
    have hlen : (a ++ b).length = n₁ + n₂ := by simp only [List.length_append, ha, hb]
    simp only [splitBytes, hlen, ↓reduceIte, ← ha, List.take_left, List.drop_left]

/-- `splitBytes` is the exact inverse of concatenation on matching fixed lengths. -/
@[simp, scoped grind =] theorem splitBytes_append {n₁ n₂ : ℕ} {a b : List Byte}
    (ha : a.length = n₁) (hb : b.length = n₂) :
    splitBytes n₁ n₂ (a ++ b) = some (a, b) :=
  splitBytes_eq_some_iff.mpr ⟨ha, hb, rfl⟩

/-- Serialize a hybrid public key as `concat(ek_PQ, ek_T)` ([ConnollyBarnesGrubbs2026],
Section 5.3–5.6). -/
@[expose] def encodeHybridPublicKeyBytes (pk : HybridPublicKey (List Byte) (List Byte)) :
    List Byte :=
  pk.pq ++ pk.trad

/-- Parse a hybrid public key byte string of expected component lengths `(nPQ, nTrad)` via
`splitBytes`, returning `none` on wrong length. -/
@[expose] def decodeHybridPublicKeyBytes (nPQ nTrad : ℕ) (ek : List Byte) :
    Option (HybridPublicKey (List Byte) (List Byte)) :=
  (splitBytes nPQ nTrad ek).map fun p => ⟨p.1, p.2⟩

/-- Byte length of an encoded hybrid public key (`KEM_H.Nek = KEM_PQ.Nek + T.Nek/Nelem`). -/
@[simp, scoped grind =] theorem length_encodeHybridPublicKeyBytes
    (pk : HybridPublicKey (List Byte) (List Byte)) :
    (encodeHybridPublicKeyBytes pk).length = pk.pq.length + pk.trad.length :=
  List.length_append

/-- `decodeHybridPublicKeyBytes` recovers `encodeHybridPublicKeyBytes` at matching lengths. -/
@[simp, scoped grind =] theorem decodeHybridPublicKeyBytes_encode {nPQ nTrad : ℕ}
    {pk : HybridPublicKey (List Byte) (List Byte)}
    (hPQ : pk.pq.length = nPQ) (hTrad : pk.trad.length = nTrad) :
    decodeHybridPublicKeyBytes nPQ nTrad (encodeHybridPublicKeyBytes pk) = some pk := by
  cases pk
  unfold decodeHybridPublicKeyBytes encodeHybridPublicKeyBytes
  grind

/-- `decodeHybridPublicKeyBytes` rejects any byte string of length other than `nPQ + nTrad`. -/
@[simp, scoped grind =] theorem decodeHybridPublicKeyBytes_eq_none_iff {nPQ nTrad : ℕ}
    {ek : List Byte} :
    decodeHybridPublicKeyBytes nPQ nTrad ek = none ↔ ek.length ≠ nPQ + nTrad := by
  unfold decodeHybridPublicKeyBytes
  simp only [Option.map_eq_none_iff]
  grind

/-- Exact characterization of `decodeHybridPublicKeyBytes nPQ nTrad ek = some pk`. -/
theorem decodeHybridPublicKeyBytes_eq_some_iff {nPQ nTrad : ℕ} {ek : List Byte}
    {pk : HybridPublicKey (List Byte) (List Byte)} :
    decodeHybridPublicKeyBytes nPQ nTrad ek = some pk ↔
      pk.pq.length = nPQ ∧ pk.trad.length = nTrad ∧ encodeHybridPublicKeyBytes pk = ek := by
  cases pk with
  | mk p t =>
    simp only [decodeHybridPublicKeyBytes, encodeHybridPublicKeyBytes, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hsp, hmk⟩
      cases hmk
      exact splitBytes_eq_some_iff.mp hsp
    · rintro ⟨hp, ht, hpt⟩
      exact ⟨(p, t), splitBytes_eq_some_iff.mpr ⟨hp, ht, hpt⟩, rfl⟩

/-- Serialize a hybrid ciphertext as `concat(ct_PQ, ct_T)` ([ConnollyBarnesGrubbs2026],
Section 5.3–5.6). -/
@[expose] def encodeHybridCiphertextBytes (ct : HybridCiphertext (List Byte) (List Byte)) :
    List Byte :=
  ct.pq ++ ct.trad

/-- Parse a hybrid ciphertext byte string of expected component lengths `(nPQ, nTrad)` via
`splitBytes`, returning `none` on wrong length. -/
@[expose] def decodeHybridCiphertextBytes (nPQ nTrad : ℕ) (ct : List Byte) :
    Option (HybridCiphertext (List Byte) (List Byte)) :=
  (splitBytes nPQ nTrad ct).map fun p => ⟨p.1, p.2⟩

/-- Byte length of an encoded hybrid ciphertext (`KEM_H.Nct = KEM_PQ.Nct + T.Nct/Nelem`). -/
@[simp, scoped grind =] theorem length_encodeHybridCiphertextBytes
    (ct : HybridCiphertext (List Byte) (List Byte)) :
    (encodeHybridCiphertextBytes ct).length = ct.pq.length + ct.trad.length :=
  List.length_append

/-- `decodeHybridCiphertextBytes` recovers `encodeHybridCiphertextBytes` at matching lengths. -/
@[simp, scoped grind =] theorem decodeHybridCiphertextBytes_encode {nPQ nTrad : ℕ}
    {ct : HybridCiphertext (List Byte) (List Byte)}
    (hPQ : ct.pq.length = nPQ) (hTrad : ct.trad.length = nTrad) :
    decodeHybridCiphertextBytes nPQ nTrad (encodeHybridCiphertextBytes ct) = some ct := by
  cases ct
  unfold decodeHybridCiphertextBytes encodeHybridCiphertextBytes
  grind

/-- `decodeHybridCiphertextBytes` rejects any byte string of length other than `nPQ + nTrad`. -/
@[simp, scoped grind =] theorem decodeHybridCiphertextBytes_eq_none_iff {nPQ nTrad : ℕ}
    {ct : List Byte} :
    decodeHybridCiphertextBytes nPQ nTrad ct = none ↔ ct.length ≠ nPQ + nTrad := by
  unfold decodeHybridCiphertextBytes
  simp only [Option.map_eq_none_iff]
  grind

/-- Exact characterization of `decodeHybridCiphertextBytes nPQ nTrad ctBytes = some ct`. -/
theorem decodeHybridCiphertextBytes_eq_some_iff {nPQ nTrad : ℕ} {ctBytes : List Byte}
    {ct : HybridCiphertext (List Byte) (List Byte)} :
    decodeHybridCiphertextBytes nPQ nTrad ctBytes = some ct ↔
      ct.pq.length = nPQ ∧ ct.trad.length = nTrad ∧ encodeHybridCiphertextBytes ct = ctBytes := by
  cases ct with
  | mk c₁ c₂ =>
    simp only [decodeHybridCiphertextBytes, encodeHybridCiphertextBytes, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hsp, hmk⟩
      cases hmk
      exact splitBytes_eq_some_iff.mp hsp
    · rintro ⟨h₁, h₂, hcat⟩
      exact ⟨(c₁, c₂), splitBytes_eq_some_iff.mpr ⟨h₁, h₂, hcat⟩, rfl⟩

/-! ### Exact CFRG `UniversalCombiner` and `C2PRICombiner` Byte Framing -/

/-- Input record to `C2PRICombiner(ss_PQ, ss_T, ct_T, ek_T, label)`
([ConnollyBarnesGrubbs2026], Section 5.1.3), used by the `CG` and `CK` frameworks. -/
@[ext] structure C2PRIInput (SS₁ SS₂ CT₂ PK₂ L : Type) where
  /-- Post-quantum shared secret `ss_PQ`. -/
  ssPQ : SS₁
  /-- Traditional shared secret `ss_T`. -/
  ssTrad : SS₂
  /-- Traditional ciphertext or ephemeral group element `ct_T`. -/
  ctTrad : CT₂
  /-- Traditional encapsulation key or recipient group element `ek_T`. -/
  pkTrad : PK₂
  /-- Domain-separation label `label`. -/
  label : L
  deriving DecidableEq, Repr

/-- Project a universal-combiner input (`QSFInput`) to its `C2PRIInput` view by dropping `ctPQ`
and `pkPQ`. -/
@[expose] def QSFInput.toC2PRIInput {SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L : Type}
    (inp : QSFInput SS₁ SS₂ CT₁ CT₂ PK₁ PK₂ L) : C2PRIInput SS₁ SS₂ CT₂ PK₂ L :=
  ⟨inp.ssPQ, inp.ssTrad, inp.ctTrad, inp.pkTrad, inp.label⟩

/-- Embed an `XWingInput` into `C2PRIInput` with the X-Wing domain-separation label `xWingLabel`.
-/
@[expose] def XWingInput.toC2PRIInput {SS₁ SS₂ CT₂ PK₂ : Type}
    (inp : XWingInput SS₁ SS₂ CT₂ PK₂) : C2PRIInput SS₁ SS₂ CT₂ PK₂ (List Byte) :=
  ⟨inp.ssPQ, inp.ssTrad, inp.ctTrad, inp.pkTrad, xWingLabel⟩

/-- Exact fixed-length byte framing of `UniversalCombiner`
`concat(ss_PQ, ss_T, ct_PQ, ct_T, ek_PQ, ek_T, label)` ([ConnollyBarnesGrubbs2026], Sections 5.1.3
and 6.5.2). -/
@[expose] def encodeUniversalBytes
    (inp : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)) : List Byte :=
  inp.ssPQ ++ inp.ssTrad ++ inp.ctPQ ++ inp.ctTrad ++ inp.pkPQ ++ inp.pkTrad ++ inp.label

/-- Exact fixed-length byte framing of `C2PRICombiner`
`concat(ss_PQ, ss_T, ct_T, ek_T, label)` ([ConnollyBarnesGrubbs2026], Sections 5.1.3 and 6.5.2).
-/
@[expose] def encodeC2PRIBytes
    (inp : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)) : List Byte :=
  inp.ssPQ ++ inp.ssTrad ++ inp.ctTrad ++ inp.pkTrad ++ inp.label

/-- Byte length of `encodeUniversalBytes`. -/
@[simp, scoped grind =] theorem length_encodeUniversalBytes
    (inp : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)) :
    (encodeUniversalBytes inp).length =
      inp.ssPQ.length + inp.ssTrad.length + inp.ctPQ.length + inp.ctTrad.length +
        inp.pkPQ.length + inp.pkTrad.length + inp.label.length := by
  simp only [encodeUniversalBytes, List.length_append]

/-- Byte length of `encodeC2PRIBytes`. -/
@[simp, scoped grind =] theorem length_encodeC2PRIBytes
    (inp : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)) :
    (encodeC2PRIBytes inp).length =
      inp.ssPQ.length + inp.ssTrad.length + inp.ctTrad.length + inp.pkTrad.length +
        inp.label.length := by
  simp only [encodeC2PRIBytes, List.length_append]

/-- `encodeC2PRIBytes` on `inp.toC2PRIInput` agrees identically with `encodeXWingBytes inp`. -/
@[simp, scoped grind =] theorem encodeC2PRIBytes_xWing
    (inp : XWingInput (List Byte) (List Byte) (List Byte) (List Byte)) :
    encodeC2PRIBytes inp.toC2PRIInput = encodeXWingBytes inp := rfl

/-- Fixed-length injectivity of `encodeUniversalBytes` for a shared label: matching the first five
field lengths uniquely determines all six fields (the trailing `pkTrad` length follows from total
length). -/
theorem encodeUniversalBytes_injective
    {inp₁ inp₂ : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)}
    (hLabel : inp₁.label = inp₂.label)
    (h1 : inp₁.ssPQ.length = inp₂.ssPQ.length)
    (h2 : inp₁.ssTrad.length = inp₂.ssTrad.length)
    (h3 : inp₁.ctPQ.length = inp₂.ctPQ.length)
    (h4 : inp₁.ctTrad.length = inp₂.ctTrad.length)
    (h5 : inp₁.pkPQ.length = inp₂.pkPQ.length)
    (heq : encodeUniversalBytes inp₁ = encodeUniversalBytes inp₂) : inp₁ = inp₂ := by
  cases inp₁ with
  | mk s1 t1 c1 d1 p1 q1 l1 =>
    cases inp₂ with
    | mk s2 t2 c2 d2 p2 q2 l2 =>
      dsimp only at hLabel h1 h2 h3 h4 h5
      subst hLabel
      simp only [encodeUniversalBytes, List.append_cancel_right_eq] at heq
      have hl12 : (s1 ++ t1).length = (s2 ++ t2).length := by
        simp only [List.length_append, h1, h2]
      have hl123 : (s1 ++ t1 ++ c1).length = (s2 ++ t2 ++ c2).length := by
        simp only [List.length_append, h1, h2, h3]
      have hl1234 : (s1 ++ t1 ++ c1 ++ d1).length = (s2 ++ t2 ++ c2 ++ d2).length := by
        simp only [List.length_append, h1, h2, h3, h4]
      have hl12345 : (s1 ++ t1 ++ c1 ++ d1 ++ p1).length =
          (s2 ++ t2 ++ c2 ++ d2 ++ p2).length := by
        simp only [List.length_append, h1, h2, h3, h4, h5]
      obtain ⟨h12345, hq⟩ := List.append_inj heq hl12345
      obtain ⟨h1234, hp⟩ := List.append_inj h12345 hl1234
      obtain ⟨h123, hd⟩ := List.append_inj h1234 hl123
      obtain ⟨h12, hc⟩ := List.append_inj h123 hl12
      obtain ⟨hs, ht⟩ := List.append_inj h12 h1
      subst hs ht hc hd hp hq
      rfl

/-- Fixed-length injectivity of `encodeC2PRIBytes` for a shared label: matching the first three
field lengths uniquely determines all four fields. -/
theorem encodeC2PRIBytes_injective
    {inp₁ inp₂ : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (hLabel : inp₁.label = inp₂.label)
    (h1 : inp₁.ssPQ.length = inp₂.ssPQ.length)
    (h2 : inp₁.ssTrad.length = inp₂.ssTrad.length)
    (h3 : inp₁.ctTrad.length = inp₂.ctTrad.length)
    (heq : encodeC2PRIBytes inp₁ = encodeC2PRIBytes inp₂) : inp₁ = inp₂ := by
  cases inp₁ with
  | mk s1 t1 c1 p1 l1 =>
    cases inp₂ with
    | mk s2 t2 c2 p2 l2 =>
      dsimp only at hLabel h1 h2 h3
      subst hLabel
      simp only [encodeC2PRIBytes, List.append_cancel_right_eq] at heq
      have hl12 : (s1 ++ t1).length = (s2 ++ t2).length := by
        simp only [List.length_append, h1, h2]
      have hl123 : (s1 ++ t1 ++ c1).length = (s2 ++ t2 ++ c2).length := by
        simp only [List.length_append, h1, h2, h3]
      obtain ⟨h123, hp⟩ := List.append_inj heq hl123
      obtain ⟨h12, hc⟩ := List.append_inj h123 hl12
      obtain ⟨hs, ht⟩ := List.append_inj h12 h1
      subst hs ht hc hp
      rfl

/-! ### Suffix-Free Domain Separation and Concrete Profile Labels -/

/-- Cross-instance injectivity of `encodeUniversalBytes` over any `Cslib.Language.IsSuffixFree`
label set ([ConnollyBarnesGrubbs2026], Sections 6.5.1 and 7): field lengths need only match when
the labels coincide, so profiles with distinct component sizes (e.g. P-256 vs. X25519 vs. P-384)
never collide. -/
theorem encodeUniversalBytes_injective_of_isSuffixFree {labels : Set (List Byte)}
    (hSF : Cslib.Language.IsSuffixFree labels)
    {inp₁ inp₂ : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)}
    (hl₁ : inp₁.label ∈ labels) (hl₂ : inp₂.label ∈ labels)
    (hlen : inp₁.label = inp₂.label →
      inp₁.ssPQ.length = inp₂.ssPQ.length ∧
      inp₁.ssTrad.length = inp₂.ssTrad.length ∧
      inp₁.ctPQ.length = inp₂.ctPQ.length ∧
      inp₁.ctTrad.length = inp₂.ctTrad.length ∧
      inp₁.pkPQ.length = inp₂.pkPQ.length)
    (heq : encodeUniversalBytes inp₁ = encodeUniversalBytes inp₂) : inp₁ = inp₂ := by
  have hLabel := (hSF.append_inj hl₁ hl₂ heq).2
  obtain ⟨h1, h2, h3, h4, h5⟩ := hlen hLabel
  exact encodeUniversalBytes_injective hLabel h1 h2 h3 h4 h5 heq

/-- Cross-instance injectivity of `encodeC2PRIBytes` over any `Cslib.Language.IsSuffixFree` label
set ([ConnollyBarnesGrubbs2026], Sections 6.5.1 and 7): field lengths need only match when the
labels coincide, accommodating distinct concrete profiles with different `ssTrad` and `ctTrad`
lengths. -/
theorem encodeC2PRIBytes_injective_of_isSuffixFree {labels : Set (List Byte)}
    (hSF : Cslib.Language.IsSuffixFree labels)
    {inp₁ inp₂ : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (hl₁ : inp₁.label ∈ labels) (hl₂ : inp₂.label ∈ labels)
    (hlen : inp₁.label = inp₂.label →
      inp₁.ssPQ.length = inp₂.ssPQ.length ∧
      inp₁.ssTrad.length = inp₂.ssTrad.length ∧
      inp₁.ctTrad.length = inp₂.ctTrad.length)
    (heq : encodeC2PRIBytes inp₁ = encodeC2PRIBytes inp₂) : inp₁ = inp₂ := by
  have hLabel := (hSF.append_inj hl₁ hl₂ heq).2
  obtain ⟨h1, h2, h3⟩ := hlen hLabel
  exact encodeC2PRIBytes_injective hLabel h1 h2 h3 heq

/-- Cross-framework domain separation: a `UniversalCombiner` KDF input and a `C2PRICombiner` KDF
input carrying distinct labels from a `Cslib.Language.IsSuffixFree` set never collide, regardless
of field lengths. -/
theorem encodeUniversalBytes_ne_c2pri_of_isSuffixFree {labels : Set (List Byte)}
    (hSF : Cslib.Language.IsSuffixFree labels)
    {inpU : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)}
    {inpC : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (hlU : inpU.label ∈ labels) (hlC : inpC.label ∈ labels) (hne : inpU.label ≠ inpC.label) :
    encodeUniversalBytes inpU ≠ encodeC2PRIBytes inpC :=
  fun heq => hne (hSF.append_inj hlU hlC heq).2

/-- Exact 13-byte ASCII label `MLKEM768-P256` (`4d4c4b454d3736382d50323536`) from
[ConnollyBarnes2026], Section 4.1. -/
@[expose] def mlkem768P256Label : List Byte :=
  asciiBytes "MLKEM768-P256"

/-- Exact 14-byte ASCII label `MLKEM1024-P384` (`4d4c4b454d313032342d50333834`) from
[ConnollyBarnes2026], Section 4.3. -/
@[expose] def mlkem1024P384Label : List Byte :=
  asciiBytes "MLKEM1024-P384"

/-- `mlkem768P256Label` has length `13` bytes. -/
@[simp, scoped grind =] theorem length_mlkem768P256Label : mlkem768P256Label.length = 13 := rfl

/-- `mlkem1024P384Label` has length `14` bytes. -/
@[simp, scoped grind =] theorem length_mlkem1024P384Label : mlkem1024P384Label.length = 14 := rfl

/-- The three concrete hybrid KEM labels registered in [ConnollyBarnes2026], Section 6
(`MLKEM768-P256`, `\.//^\`, `MLKEM1024-P384`) form a `Cslib.Language.IsSuffixFree` set. -/
theorem concreteHybridLabels_isSuffixFree :
    Cslib.Language.IsSuffixFree {mlkem768P256Label, xWingLabel, mlkem1024P384Label} := by
  have h : Cslib.Language.IsSuffixFree
      (({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Finset (List Byte)) :
        Set (List Byte)) := by decide
  simpa only [Finset.coe_insert, Finset.coe_singleton] using h

/-! ### Boundary Witnesses -/

section BoundaryWitnesses

private def isConcreteC2PRIProfile
    (inp : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)) : Prop :=
  (inp.label = mlkem768P256Label ∧
    inp.ssPQ.length = 32 ∧ inp.ssTrad.length = 32 ∧ inp.ctTrad.length = 65) ∨
  (inp.label = xWingLabel ∧
    inp.ssPQ.length = 32 ∧ inp.ssTrad.length = 32 ∧ inp.ctTrad.length = 32) ∨
  (inp.label = mlkem1024P384Label ∧
    inp.ssPQ.length = 32 ∧ inp.ssTrad.length = 48 ∧ inp.ctTrad.length = 97)

private example :
    -- Exact ASCII hex encodings match [ConnollyBarnes2026] Sections 4.1 and 4.3
    mlkem768P256Label =
      [0x4d, 0x4c, 0x4b, 0x45, 0x4d, 0x37, 0x36, 0x38, 0x2d, 0x50, 0x32, 0x35, 0x36] ∧
    mlkem1024P384Label =
      [0x4d, 0x4c, 0x4b, 0x45, 0x4d, 0x31, 0x30, 0x32, 0x34, 0x2d, 0x50, 0x33, 0x38, 0x34] ∧
    -- Wrong-length split fails
    splitBytes 2 3 [0x01, 0x02, 0x03, 0x04] = none ∧
    -- Exact-length split round-trips
    splitBytes 2 2 [0x01, 0x02, 0x03, 0x04] = some ([0x01, 0x02], [0x03, 0x04]) ∧
    -- Non-suffix-free labels admit colliding payload ++ label strings
    ¬ Cslib.Language.IsSuffixFree ({[0x01], [0x00, 0x01]} : Set (List Byte)) ∧
    ([0x00] ++ [0x01] : List Byte) = ([] ++ [0x00, 0x01] : List Byte) ∧
    -- Cross-profile injectivity across MLKEM768-P256 (65B ct, 32B ss), MLKEM768-X25519 (32B, 32B),
    -- and MLKEM1024-P384 (97B, 48B) without requiring equal field lengths across distinct labels
    (∀ inp₁ inp₂, isConcreteC2PRIProfile inp₁ → isConcreteC2PRIProfile inp₂ →
      encodeC2PRIBytes inp₁ = encodeC2PRIBytes inp₂ → inp₁ = inp₂) := by
  refine ⟨by decide, by decide, rfl, rfl, ?_, rfl, ?_⟩
  · have h : ¬ Cslib.Language.IsSuffixFree
        (({[0x01], [0x00, 0x01]} : Finset (List Byte)) : Set (List Byte)) := by decide
    simpa only [Finset.coe_insert, Finset.coe_singleton] using h
  · intro inp₁ inp₂ h₁ h₂ heq
    have hmem {inp} (hp : isConcreteC2PRIProfile inp) :
        inp.label ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)) := by
      rcases hp with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, _⟩ <;> simp only [hl, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]
    refine encodeC2PRIBytes_injective_of_isSuffixFree concreteHybridLabels_isSuffixFree
      (hmem h₁) (hmem h₂) ?_ heq
    intro hLabel
    rcases h₁ with ⟨hl₁, hs₁, ht₁, hc₁⟩ | ⟨hl₁, hs₁, ht₁, hc₁⟩ | ⟨hl₁, hs₁, ht₁, hc₁⟩ <;>
      rcases h₂ with ⟨hl₂, hs₂, ht₂, hc₂⟩ | ⟨hl₂, hs₂, ht₂, hc₂⟩ | ⟨hl₂, hs₂, ht₂, hc₂⟩ <;>
      first
      | exact ⟨hs₁.trans hs₂.symm, ht₁.trans ht₂.symm, hc₁.trans hc₂.symm⟩
      | (exfalso; rw [hl₁, hl₂] at hLabel; exact absurd hLabel (by decide))

end BoundaryWitnesses

end Cslib.Crypto.Protocols.KEM.HybridCombiner
