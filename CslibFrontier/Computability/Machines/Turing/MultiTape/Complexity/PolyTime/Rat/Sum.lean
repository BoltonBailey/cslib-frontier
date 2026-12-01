/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational decoder, unary rational encoding, and polynomial-time rational list aggregation

A total polynomial-time decoder for `Turing.MultiTapeTM.encRat`, a unary sign-magnitude encoding
`Turing.MultiTapeTM.encRatUnary` of `ℚ` with polynomial-time unary-to-binary conversion and reduced
quotient construction, and multi-tape Turing-machine polynomial-time certificates for binary
rational list summation `List.sum : List ℚ → ℚ` and binary/list extrema over `encRat`.

## Main definitions

* `Turing.MultiTapeTM.Decoder.rat`: total polynomial-time decoder for `encRat` built from
  `Decoder.intBin`, `Decoder.nat`, and `Rat.divInt`.
* `Turing.MultiTapeTM.encRatUnaryData`: raw unary pair layout `((q.num < 0, q.num.natAbs), q.den)`.
* `Turing.MultiTapeTM.encRatUnary`: unary sign-magnitude numerator and unary denominator encoding
  of `ℚ`.

## Main results

* `Turing.MultiTapeTM.length_encRatUnary`, `Turing.MultiTapeTM.den_le_length_encRatUnary`,
  `Turing.MultiTapeTM.length_encRat_le_encRatUnary`: exact encoded bit length, denominator bound,
  and binary-vs-unary length comparison for `encRatUnary`.
* `Turing.MultiTapeTM.ComputableInPolyTime.ratUnary_den`,
  `Turing.MultiTapeTM.ComputableInPolyTime.ratUnary_to_rat`,
  `Turing.MultiTapeTM.ComputableInPolyTime.ratUnary_divNat`,
  `Turing.MultiTapeTM.ComputableInPolyTime.ratUnary_divNat'`: polynomial-time denominator
  projection, unary-to-binary conversion, and reduced nonnegative unary quotient formation.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_sum`: exact binary rational list summation
  `List.sum : List ℚ → ℚ` is computable in polynomial time under `encRat`, via common-denominator
  scaling using `binary_prod` and `intBin_sum`.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_max`,
  `Turing.MultiTapeTM.ComputableInPolyTime.rat_min`,
  `Turing.MultiTapeTM.ComputableInPolyTime.rat_listMaxD`,
  `Turing.MultiTapeTM.ComputableInPolyTime.rat_listMinD`: polynomial-time binary and list extrema
  on `ℚ` under `encRat`.
-/

public section

namespace Turing.MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Total polynomial-time decoder for binary-encoded rationals `encRat`. Decodes the framed
`(ℤ, ℕ)` pair via `Decoder.intBin` and `Decoder.nat` and normalizes with `Rat.divInt`; malformed
or zero-denominator words still decode totally (with denominator `0` mapping to `0`). -/
@[expose] def Decoder.rat : Decoder encRat where
  decode w :=
    let p := (Decoder.intBin.pair Decoder.nat).decode w
    Rat.divInt p.1 (p.2 : ℤ)
  decode_enc q := by
    have hp : (Decoder.intBin.pair Decoder.nat).decode (encRat q) = (q.num, q.den) :=
      (Decoder.intBin.pair Decoder.nat).decode_enc (q.num, q.den)
    dsimp only
    rw [hp, Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den]
  computable := by
    have hp := (Decoder.intBin.pair Decoder.nat).computableInPolyTime
    exact (rat_divInt' hp.fst' (intBin_natCast.comp hp.snd')).exists_degree

/-- Raw unary rational layout `((isNeg, natAbsNum), den)`: the first component is a framed pair of
the framed sign bit (`encBool`) and unary numerator magnitude (`encUnary`), framed before the unary
denominator (`encUnary`). -/
abbrev encRatUnaryData : (Bool × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encBool encUnary) encUnary

/-- Unary sign-magnitude encoding of `ℚ`: framed sign bit `q.num < 0` and unary numerator
magnitude `q.num.natAbs`, paired with unary denominator `q.den` via `encRatUnaryData`. -/
@[expose] def encRatUnary : ℚ ↪ List Bool where
  toFun q := encRatUnaryData ((decide (q.num < 0), q.num.natAbs), q.den)
  inj' q₁ q₂ h := by
    have hp := encRatUnaryData.injective h
    have h1 := congrArg Prod.fst hp
    have hden : q₁.den = q₂.den := congrArg Prod.snd hp
    have hlt : q₁.num < 0 ↔ q₂.num < 0 := decide_eq_decide.mp (congrArg Prod.fst h1)
    have habs : q₁.num.natAbs = q₂.num.natAbs := congrArg Prod.snd h1
    exact Rat.ext (by omega) hden

/-- Unfolding of `encRatUnary`. -/
@[simp]
theorem encRatUnary_apply (q : ℚ) :
    encRatUnary q = encRatUnaryData ((decide (q.num < 0), q.num.natAbs), q.den) :=
  rfl

/-- Exact bit length of `encRatUnary q`. -/
theorem length_encRatUnary (q : ℚ) :
    (encRatUnary q).length = 2 * q.num.natAbs + q.den + 7 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encRatUnary_apply, length_encPair, hb, encUnary_apply, List.length_replicate]
  omega

/-- Every rational's denominator is bounded above by `(encRatUnary q).length`. -/
theorem den_le_length_encRatUnary (q : ℚ) : q.den ≤ (encRatUnary q).length := by
  rw [length_encRatUnary]; omega

/-- The binary encoding length of `q : ℚ` is at most its unary encoding length. -/
theorem length_encRat_le_encRatUnary (q : ℚ) :
    (encRat q).length ≤ (encRatUnary q).length := by
  have hsz : ∀ k : ℕ, k.size ≤ k := fun k => Nat.size_le.mpr (Nat.lt_two_pow_self (n := k))
  have h1 := hsz q.num.natAbs
  have h2 := hsz q.den
  rw [length_encRat, length_encRatUnary]
  omega

namespace ComputableInPolyTime

/-- Extracting the unary denominator `q.den` from `encRatUnary q` runs in polynomial time. -/
@[fun_prop]
theorem ratUnary_den : ComputableInPolyTime Rat.den encRatUnary encUnary :=
  (ComputableInPolyTime.of_eq
    (f := fun q : ℚ => ((decide (q.num < 0), q.num.natAbs), q.den))
    (encIn := encRatUnary) (encOut := encRatUnaryData) fun _ => rfl).snd'

/-- Converting `encRatUnary` to binary `encRat` runs in polynomial time. -/
@[fun_prop]
theorem ratUnary_to_rat : ComputableInPolyTime (fun q : ℚ => q) encRatUnary encRat := by
  have hraw : ComputableInPolyTime
      (fun q : ℚ => ((decide (q.num < 0), q.num.natAbs), q.den)) encRatUnary encRatUnaryData :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnum := intBin_signMagnitude' hraw.fst'.fst' (unary_to_binary.comp hraw.fst'.snd')
  have hden := unary_to_binary.comp hraw.snd'
  refine (hnum.prod hden).of_enc_eq fun q => ?_
  rw [encRat_apply]
  refine congrArg encRatData (Prod.ext ?_ rfl)
  by_cases h : q.num < 0
  · simp only [Function.comp_apply, decide_eq_true h, ↓reduceIte]; omega
  · simp only [Function.comp_apply, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega

/-- Forming the reduced nonnegative rational quotient `(a : ℚ) / (b : ℚ)` from two unary natural
numbers `(a, b)` is computable in polynomial time with output in `encRatUnary`. -/
@[fun_prop]
theorem ratUnary_divNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))
      (encPair encUnary encUnary) encRatUnary := by
  have ha_u := fst encUnary encUnary
  have hb_u := snd encUnary encUnary
  have ha_b := unary_to_binary.comp ha_u
  have hb_b := unary_to_binary.comp hb_u
  have hg := binary_gcd' ha_b hb_b
  have hnum_u :=
    ite (unary_beq hb_u (const 0)) (const 0) (binary_min_unary' ha_u (binary_div' ha_b hg))
  have hden_u :=
    ite (unary_beq hb_u (const 0)) (const 1) (binary_min_unary' hb_u (binary_div' hb_b hg))
  have hraw : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((false, if p.2 == 0 then 0 else min p.1 (p.1 / p.1.gcd p.2)),
        if p.2 == 0 then 1 else min p.2 (p.2 / p.1.gcd p.2)))
      (encPair encUnary encUnary) encRatUnaryData :=
    (((const (encOut := encBool) false).prod hnum_u).prod hden_u).of_enc_eq fun _ => rfl
  refine hraw.of_enc_eq (encD := encRatUnary) (g := fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))
    fun ⟨a, b⟩ => ?_
  rw [encRatUnary_apply]
  have hnn : ¬ (((a : ℚ) / (b : ℚ)).num < 0) :=
    not_lt.mpr (Rat.num_nonneg.mpr (by positivity))
  have hdiv : ((a : ℚ) / (b : ℚ)) = Rat.divInt (a : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hb0' : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    refine congrArg encRatUnaryData (Prod.ext (Prod.ext (decide_eq_false hnn) ?_) ?_)
    · simp only [beq_iff_eq, hb0, ↓reduceIte, hdiv, Rat.natAbs_num_divInt, Int.natAbs_natCast,
        hb0', Nat.min_eq_right (Nat.div_le_self _ _)]
    · simp only [beq_iff_eq, hb0, ↓reduceIte, hdiv, Rat.den_divInt, Int.natAbs_natCast, hb0',
        Int.gcd, Nat.gcd_comm a b, Nat.min_eq_right (Nat.div_le_self _ _)]

/-- Compositional form of `ratUnary_divNat`. -/
@[fun_prop]
theorem ratUnary_divNat' {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => (a x : ℚ) / (b x : ℚ)) enc encRatUnary :=
  ratUnary_divNat.comp (ha.prod hb)

/-- Exact summation `List.sum : List ℚ → ℚ` of binary-encoded rationals is computable in
polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem rat_sum : ComputableInPolyTime List.sum (encList encRat) encRat := by
  have hD : ComputableInPolyTime (fun xs : List ℚ => (xs.map Rat.den).prod)
      (encList encRat) encNat :=
    binary_prod.comp (.map rat_den)
  have hscale : ComputableInPolyTime
      (fun p : ℕ × ℚ => p.2.num * ((p.1 / p.2.den : ℕ) : ℤ))
      (encPair encNat encRat) encIntBin := by
    fun_prop
  have hscaled := mapWith hscale hD (id' (encIn := encList encRat))
  have hnum := intBin_sum.comp hscaled
  refine (rat_divInt' hnum (intBin_natCast.comp hD)).of_enc_eq fun xs => congrArg encRat ?_
  set D := (xs.map Rat.den).prod
  have hDpos : 0 < D := by
    change 0 < (xs.map Rat.den).prod
    induction xs with
    | nil => simp
    | cons q rest ih => exact Nat.mul_pos q.den_pos ih
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  change xs.sum = Rat.divInt ((xs.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum) (D : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff hDne]
  have hsum : ∀ sub : List ℚ, (∀ q ∈ sub, q.den ∣ D) →
      (((sub.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) =
        sub.sum * (D : ℚ) := by
    intro sub hsub
    induction sub with
    | nil => simp
    | cons q rest ih =>
      have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hsub q List.mem_cons_self)
      have hq : (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) = q * (D : ℚ) := by
        have hdz : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hqn : q * (q.den : ℚ) = (q.num : ℚ) :=
          (eq_div_iff hdz).mp (Rat.num_div_den q).symm
        calc
          (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
              = q * (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) := by rw [hqn]
          _ = q * (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by ring
          _ = q * (D : ℚ) := by rw [hmul]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [hq, ih fun r hr => hsub r (List.mem_cons_of_mem q hr)]
      ring
  exact (hsum xs fun q hq => List.dvd_prod (List.mem_map_of_mem hq)).symm

/-- Binary maximum on `ℚ` is computable in polynomial time under `encRat`. -/
@[fun_prop]
theorem rat_max :
    ComputableInPolyTime (fun p : ℚ × ℚ => max p.1 p.2) (encPair encRat encRat) encRat :=
  (ite (rat_le' (fst _ _) (snd _ _)) (snd _ _) (fst _ _)).of_enc_eq fun p =>
    congrArg encRat (by simp only [max_def, decide_eq_true_eq])

/-- Binary minimum on `ℚ` is computable in polynomial time under `encRat`. -/
@[fun_prop]
theorem rat_min :
    ComputableInPolyTime (fun p : ℚ × ℚ => min p.1 p.2) (encPair encRat encRat) encRat :=
  (ite (rat_le' (fst _ _) (snd _ _)) (fst _ _) (snd _ _)).of_enc_eq fun p =>
    congrArg encRat (by simp only [min_def, decide_eq_true_eq])

/-- Folding any polynomial-time binary selector that always returns one of its inputs runs in
polynomial time, since every intermediate accumulator is the seed or an input list element. -/
private theorem foldl_selector {α : Type} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    {sel : α → α → α}
    (hsel : ComputableInPolyTime (fun p : α × α => sel p.1 p.2) (encPair encA encA) encA)
    (hchoice : ∀ a b, sel a b = a ∨ sel a b = b) :
    ComputableInPolyTime (fun p : α × List α => p.2.foldl sel p.1)
      (encPair encA encL) encA := by
  refine (foldl_spec (snd encA encL) (fst encA encL) hsel
    (invariant := fun p _ acc => acc = p.1 ∨ acc ∈ p.2)
    (fun _ => Or.inl rfl)
    (fun p consumed acc a hpre hacc => ?_)
    (size := fun p => (encPair encA encL p).length) .self
    (fun p _ acc _ hacc => ?_)).1
  · rcases hchoice acc a with h | h
    · rwa [h]
    · rw [h]; exact Or.inr (hpre.subset (by simp))
  · rcases hacc with rfl | hmem
    · exact length_le_encPair_left encA encL p
    · exact (SizedListEncoding.length_elem_le (encA := encA) (encL := encL) p.2 _ hmem).trans
        (length_le_encPair_right encA encL p)

/-- Computing `xs.foldl max d` on a binary-encoded rational list runs in polynomial time. -/
theorem rat_listMaxD :
    ComputableInPolyTime (fun p : ℚ × List ℚ => p.2.foldl max p.1)
      (encPair encRat (encList encRat)) encRat :=
  foldl_selector rat_max max_choice

/-- Computing `xs.foldl min d` on a binary-encoded rational list runs in polynomial time. -/
theorem rat_listMinD :
    ComputableInPolyTime (fun p : ℚ × List ℚ => p.2.foldl min p.1)
      (encPair encRat (encList encRat)) encRat :=
  foldl_selector rat_min min_choice

end ComputableInPolyTime

end Turing.MultiTapeTM
