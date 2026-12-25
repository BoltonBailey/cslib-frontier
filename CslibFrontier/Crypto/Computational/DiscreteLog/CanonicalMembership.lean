/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Encodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Canonical encoding membership predicates for prime-order group families

A `CanonicalElemMembership F` bundles a polynomial-time Boolean predicate `isElem d w` recognizing
canonical element encodings `Set.range (F.encode d)` for a `PrimeOrderGroupFamily` `F`, without
requiring a full group-element decoder or round-trip inverse laws.

Any `DecodablePrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.DiscreteLog.Decodable`)
induces a `CanonicalElemMembership` via `(F.decode d w).isSome`
(`DecodablePrimeOrderGroupFamily.toCanonicalElemMembership`).

For scalar words, `PrimeOrderGroupFamily.isScalarWord d w` tests membership in
`Set.range (F.encScalar d)` by checking `(ofBits w % F.order d).bits == w`.

## Main definitions

* `Cslib.Crypto.CanonicalElemMembership`: polynomial-time canonical encoding membership predicate
  for a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.toCanonicalElemMembership`: canonical membership
  witness induced by a `DecodablePrimeOrderGroupFamily`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isScalarWord`: polynomial-time canonical reduced scalar word
  membership predicate.

## Main results

* `Cslib.Crypto.CanonicalElemMembership.computableInPolyTime_isElem_app`: `fun_prop` certificate
  for applying `isElem` to polynomial-time group parameters and candidate words.
* `Cslib.Crypto.PrimeOrderGroupFamily.isScalarWord_eq_true_iff`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isScalarWord_eq_true_iff_ofBits`: exact characterizations of
  canonical reduced scalar words via `F.encScalar d` and `ofBits`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_isScalarWord`: `fun_prop` certificate
  for `isScalarWord`.
-/

@[expose] public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- Polynomial-time membership predicate recognizing canonical encodings `Set.range (F.encode d)`
in a `PrimeOrderGroupFamily` `F`, omitting the partial-inverse `decode` field and round-trip
equations of `DecodablePrimeOrderGroupFamily` when only canonical encoding validity is needed. -/
structure CanonicalElemMembership (F : PrimeOrderGroupFamily) where
  /-- Test whether a bit string is the canonical encoding of an element of `F.Carrier d`. -/
  isElem : F.Desc → List Bool → Bool
  /-- `isElem d w = true` if and only if `w` canonically encodes some element of `F.Carrier d`. -/
  isElem_iff : ∀ d w, isElem d w = true ↔ ∃ x : F.Carrier d, w = F.encode d x
  /-- Testing canonical membership on `(d, w)` is computable in polynomial time. -/
  computableInPolyTime_isElem :
    ComputableInPolyTime (fun p : F.Desc × List Bool => isElem p.1 p.2)
      (encProd F.encDesc encBits) encBool

namespace CanonicalElemMembership

variable {F : PrimeOrderGroupFamily} (cm : CanonicalElemMembership F)

/-- Every canonical encoding `F.encode d x` satisfies `cm.isElem d`. -/
@[simp] theorem isElem_encode (d : F.Desc) (x : F.Carrier d) :
    cm.isElem d (F.encode d x) = true :=
  (cm.isElem_iff d (F.encode d x)).mpr ⟨x, rfl⟩

/-- Canonical encoding membership testing for computed group parameters and candidate words is
computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isElem_app {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => cm.isElem (d a) (w a)) enc encBool :=
  (cm.computableInPolyTime_isElem.comp (hd.prod hw)).of_enc_eq fun _ => rfl

end CanonicalElemMembership

/-- Any `DecodablePrimeOrderGroupFamily` induces a `CanonicalElemMembership` predicate on its
underlying `PrimeOrderGroupFamily` via `(F.decode d w).isSome`. -/
def DecodablePrimeOrderGroupFamily.toCanonicalElemMembership
    (F : DecodablePrimeOrderGroupFamily) :
    CanonicalElemMembership F.toPrimeOrderGroupFamily where
  isElem d w := F.isElem (d, w)
  isElem_iff d w := by
    rw [F.isElem_eq_true_iff, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩
  computableInPolyTime_isElem := F.computableInPolyTime_isElem

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Canonical reduced scalar word check: `scalarWord` equals the canonical binary encoding
`(ofBits scalarWord % F.order d).bits`, equivalently `ofBits scalarWord < F.order d` and
`(ofBits scalarWord).bits = scalarWord` (that is, `scalarWord ∈ Set.range (F.encScalar d)`). -/
def isScalarWord (d : F.Desc) (scalarWord : List Bool) : Bool :=
  (ofBits scalarWord % F.order d).bits == scalarWord

/-- Canonical reduced scalar words are exactly the images of `F.encScalar d`. -/
theorem isScalarWord_eq_true_iff (d : F.Desc) (w : List Bool) :
    F.isScalarWord d w = true ↔ ∃ a : ZMod (F.order d), w = F.encScalar d a := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [isScalarWord, beq_iff_eq]
  constructor
  · intro h
    refine ⟨(ofBits w : ZMod (F.order d)), ?_⟩
    simpa only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
      using h.symm
  · rintro ⟨a, rfl⟩
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      Nat.mod_eq_of_lt a.val_lt]

/-- Every canonically encoded scalar `F.encScalar d a` passes `isScalarWord`. -/
@[simp]
theorem isScalarWord_encScalar (d : F.Desc) (a : ZMod (F.order d)) :
    F.isScalarWord d (F.encScalar d a) = true :=
  (F.isScalarWord_eq_true_iff d _).mpr ⟨a, rfl⟩

/-- The empty word `[]` (`0`) is a canonical scalar word. -/
@[simp]
theorem isScalarWord_nil (d : F.Desc) : F.isScalarWord d [] = true := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_zero,
    show (0 : ℕ).bits = [] from rfl] using F.isScalarWord_encScalar d 0

/-- A trailing-zero word `[false]` is never a canonical scalar word. -/
@[simp]
theorem isScalarWord_false_singleton (d : F.Desc) :
    F.isScalarWord d [false] = false := by
  simp [isScalarWord, ofBits]

/-- Canonical scalar words are precisely those decoding strictly below `F.order d` with canonical
`Nat.bits` digits. -/
theorem isScalarWord_eq_true_iff_ofBits (d : F.Desc) (w : List Bool) :
    F.isScalarWord d w = true ↔ ofBits w < F.order d ∧ (ofBits w).bits = w := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := (F.isScalarWord_eq_true_iff d w).mp h
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, a.val_lt,
      and_self]
  · rintro ⟨hlt, hbits⟩
    simp only [isScalarWord, Nat.mod_eq_of_lt hlt, hbits, beq_self_eq_true]

/-- Appending a trailing `false` bit always fails `isScalarWord`. -/
theorem isScalarWord_append_false (d : F.Desc) (w : List Bool) :
    F.isScalarWord d (w ++ [false]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨_, hbits⟩ := (F.isScalarWord_eq_true_iff_ofBits d _).mp h
  have hof : ofBits (w ++ [false]) = ofBits w := by simp [ofBits]
  have hlen : (ofBits (w ++ [false])).bits.length ≤ w.length := by
    rw [hof, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (ofBits_lt_two_pow w)
  have heq := congrArg List.length hbits
  simp only [List.length_append, List.length_singleton] at heq
  omega

/-- Any scalar word decoding to at least `F.order d` fails `isScalarWord`. -/
theorem isScalarWord_of_le_ofBits (d : F.Desc) {w : List Bool} (hge : F.order d ≤ ofBits w) :
    F.isScalarWord d w = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact Nat.not_lt.mpr hge ((F.isScalarWord_eq_true_iff_ofBits d w).mp h).1

variable {F} in
/-- `isScalarWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isScalarWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => F.isScalarWord (d a) (w a)) encIn encBool := by
  have hmod : ComputableInPolyTime (fun a => (ofBits (w a) % F.order (d a)).bits) encIn encBits :=
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp hw)
      (F.computableInPolyTime_order.comp hd)).encoding_comp
  exact (hmod.decide_eq' hw).of_enc_eq fun a => by simp [isScalarWord, beq_eq_decide]

end PrimeOrderGroupFamily

end Cslib.Crypto
