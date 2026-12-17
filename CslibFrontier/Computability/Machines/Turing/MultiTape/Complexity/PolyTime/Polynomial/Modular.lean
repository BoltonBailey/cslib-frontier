/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import Mathlib.Data.List.GetD

/-!
# Modular polynomial arithmetic on binary and unary inputs

Reducing each intermediate value modulo the input modulus bounds the accumulator throughout each
fold. The binary machine certificate for Horner evaluation also handles unary input and output by
changing encodings and using the unary modulus as a bound for the returned value.

## Main definitions

* `Polynomial.evalCoeffListMod` evaluates a list of natural coefficients modulo a given modulus.
* `Polynomial.ofNatCoeffList` interprets a list of natural coefficients as a polynomial over
  `ZMod q`.
* `Polynomial.scaleCoeffListMod` and `Polynomial.addCoeffListMod` perform modular scalar
  multiplication and componentwise addition on natural coefficient lists.

## Main results

* `Polynomial.natCast_evalCoeffListMod` interprets the returned residue as a polynomial value.
* `Polynomial.ofNatCoeffList_scaleCoeffListMod` and `Polynomial.ofNatCoeffList_addCoeffListMod`
  bridge modular list scaling and addition to `Polynomial (ZMod q)`.
* `Turing.MultiTapeTM.ComputableInPolyTime.evalCoeffListMod`,
  `Turing.MultiTapeTM.ComputableInPolyTime.evalCoeffListMod_unary`,
  `Turing.MultiTapeTM.ComputableInPolyTime.scaleCoeffListMod`, and
  `Turing.MultiTapeTM.ComputableInPolyTime.addCoeffListMod` give the machine certificates.
-/

public section

namespace Polynomial

/-- Evaluate a polynomial modulo `p` by Horner's rule, taking the constant coefficient first.
For `p = 0` return zero. -/
@[expose] def evalCoeffListMod (p z : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun a acc => (a + z * acc) % max p 1) 0

/-- Every Horner accumulator is a residue, including the zero-modulus convention. -/
theorem evalCoeffListMod_lt (p z : ℕ) (l : List ℕ) : evalCoeffListMod p z l < max p 1 := by
  cases l with
  | nil =>
    change 0 < max p 1
    omega
  | cons a l => exact Nat.mod_lt _ (by omega)

/-- With a positive modulus, the returned representative is strictly below the modulus. -/
theorem evalCoeffListMod_lt_modulus {p : ℕ} [NeZero p] (z : ℕ) (l : List ℕ) :
    evalCoeffListMod p z l < p := by
  simpa only [max_eq_left (NeZero.one_le (n := p))] using evalCoeffListMod_lt p z l

/-- Modular Horner evaluation agrees with evaluation of the coefficient polynomial in `ZMod p`. -/
theorem natCast_evalCoeffListMod {p : ℕ} [NeZero p] (z : ℕ) (l : List ℕ) :
    (evalCoeffListMod p z l : ZMod p) = (ofCoeffList (l.map Nat.cast)).eval (z : ZMod p) := by
  rw [eval_ofCoeffList]
  induction l with
  | nil => simp [evalCoeffListMod]
  | cons a l ih =>
    change (((a + z * evalCoeffListMod p z l) % max p 1 : ℕ) : ZMod p) = _
    rw [Nat.max_eq_left (NeZero.one_le), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih]
    simp

/-- Interpret a list of natural-number coefficients (constant term first) as a polynomial over
`ZMod q`. -/
@[expose] noncomputable def ofNatCoeffList (q : ℕ) (coeffs : List ℕ) : Polynomial (ZMod q) :=
  ofCoeffList (coeffs.map Nat.cast)

/-- Scale polynomial coefficient list `xs` by `c` modulo `max q 1`. -/
@[expose] def scaleCoeffListMod (q c : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map fun a => (c * a) % max q 1

theorem scaleCoeffListMod_length (q c : ℕ) (xs : List ℕ) :
    (scaleCoeffListMod q c xs).length = xs.length := by
  simp [scaleCoeffListMod]

theorem scaleCoeffListMod_lt (q c : ℕ) (xs : List ℕ) {a : ℕ} (ha : a ∈ scaleCoeffListMod q c xs) :
    a < max q 1 := by
  simp only [scaleCoeffListMod, List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1))

theorem ofNatCoeffList_scaleCoeffListMod (q : ℕ) [NeZero q] (c : ℕ) (xs : List ℕ) :
    ofNatCoeffList q (scaleCoeffListMod q c xs) = (c : ZMod q) • ofNatCoeffList q xs := by
  have hmax : max q 1 = q := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne q))
  ext i
  simp only [ofNatCoeffList, scaleCoeffListMod, hmax, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, coeff_ofCoeffList, List.getD_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by simp [hi])]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    simp

/-- Add two polynomial coefficient lists componentwise modulo `max q 1`. -/
@[expose] def addCoeffListMod (q : ℕ) (xs ys : List ℕ) : List ℕ :=
  (List.range (max xs.length ys.length)).map fun i => (xs.getD i 0 + ys.getD i 0) % max q 1

theorem addCoeffListMod_length (q : ℕ) (xs ys : List ℕ) :
    (addCoeffListMod q xs ys).length = max xs.length ys.length := by
  simp [addCoeffListMod]

theorem addCoeffListMod_lt (q : ℕ) (xs ys : List ℕ) {a : ℕ} (ha : a ∈ addCoeffListMod q xs ys) :
    a < max q 1 := by
  simp only [addCoeffListMod, List.mem_map] at ha
  obtain ⟨i, _, rfl⟩ := ha
  exact Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1))

theorem ofNatCoeffList_addCoeffListMod (q : ℕ) [NeZero q] (xs ys : List ℕ) :
    ofNatCoeffList q (addCoeffListMod q xs ys) = ofNatCoeffList q xs + ofNatCoeffList q ys := by
  have hmax : max q 1 = q := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne q))
  have hgetD (l : List ℕ) (i : ℕ) :
      (l.map (Nat.cast : ℕ → ZMod q)).getD i 0 = (l.getD i 0 : ZMod q) := by
    simpa only [Nat.cast_zero] using
      List.getD_map (l := l) (n := i) (d := 0) (Nat.cast : ℕ → ZMod q)
  ext i
  simp only [ofNatCoeffList, addCoeffListMod, hmax, coeff_add, coeff_ofCoeffList, hgetD]
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < max xs.length ys.length
  · rw [List.getElem?_eq_getElem (by simp [hi])]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, ZMod.natCast_mod,
      Nat.cast_add]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show xs.length ≤ i by omega),
      List.getElem?_eq_none (show ys.length ≤ i by omega),
      Option.getD_none, Nat.cast_zero, add_zero]

end Polynomial

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Evaluate a polynomial given its binary natural coefficients, point and modulus. -/
@[fun_prop] theorem evalCoeffListMod {α : Type} {enc : α ↪ List Bool} {p z : α → ℕ}
    {l : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hz : ComputableInPolyTime z enc encNat) (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => Polynomial.evalCoeffListMod (p x) (z x) (l x)) enc encNat := by
  have hmod := binary_max' hp (const 1)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (q.2 + q.1.1.2 * q.1.2) % q.1.1.1)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encNat := by
    exact binary_mod' (binary_add' (snd _ _) (binary_mul' (by fun_prop) (by fun_prop)))
      (by fun_prop)
  have hfold := foldlWith (encA := encNat) (encB := encNat) (encL := encList encNat)
    (encP := encProd encNat encNat)
    (par := fun x => (max (p x) 1, z x)) (list := fun x => (l x).reverse) (init := fun _ => 0)
    (step := fun par acc a => (a + par.2 * acc) % par.1)
    (hmod.prod hz) (listReverseWithInput hl) (const 0) hstep
    (B := fun x => (encNat (max (p x) 1)).length) hmod.polyBounded_length
    (fun x i _ => by
      have hlt := Polynomial.evalCoeffListMod_lt (p x) (z x) ((List.take i (l x).reverse).reverse)
      rw [Polynomial.evalCoeffListMod, ← List.foldl_reverse, List.reverse_reverse] at hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hlt.le)
  simpa only [Polynomial.evalCoeffListMod, List.foldl_reverse] using hfold

/-- Modular evaluation of unary coefficients, point and modulus, returning the residue in
unary. The modulus bounds the conversion of the binary result back to unary. -/
@[fun_prop] theorem evalCoeffListMod_unary {α : Type} {enc : α ↪ List Bool} {p z : α → ℕ}
    {l : α → List ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => Polynomial.evalCoeffListMod (p x) (z x) (l x)) enc encUnary := by
  have hcoeff : ComputableInPolyTime l enc (encList encNat) := by
    simpa using (map unary_to_binary).comp hl
  apply binary_to_unary_bounded (evalCoeffListMod (unary_to_binary.comp hp)
    (unary_to_binary.comp hz) hcoeff) hp
  intro x
  change Polynomial.evalCoeffListMod (p x) (z x) (l x) ≤ p x
  have := Polynomial.evalCoeffListMod_lt (p x) (z x) (l x)
  omega

/-- Modular scalar multiplication of a binary polynomial coefficient list. -/
@[fun_prop] theorem scaleCoeffListMod {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {xs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encNat) (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => Polynomial.scaleCoeffListMod (q a) (c a) (xs a)) enc
      (encList encNat) := by
  unfold Polynomial.scaleCoeffListMod
  have hpar := (binary_max' hq (.const 1)).prod hc
  refine mapWith (encP := encProd encNat encNat) (encA := encNat) (encB := encNat)
    (f := fun p : (ℕ × ℕ) × ℕ => (p.1.2 * p.2) % p.1.1) ?_ hpar hxs
  exact binary_mod' (binary_mul' (by fun_prop) (by fun_prop)) (by fun_prop)

/-- Modular componentwise addition of two binary polynomial coefficient lists. -/
@[fun_prop] theorem addCoeffListMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {xs ys : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun a => Polynomial.addCoeffListMod (q a) (xs a) (ys a)) enc
      (encList encNat) := by
  unfold Polynomial.addCoeffListMod
  have hlen1 := length_list' hxs
  have hlen2 := length_list' hys
  have hrange : ComputableInPolyTime (fun a => List.range (max (xs a).length (ys a).length)) enc
      (encList encUnary) :=
    range.comp (unary_max.comp (hlen1.prod hlen2))
  let P := encProd (encProd (encList encNat) (encList encNat)) encNat
  have hpar : ComputableInPolyTime (fun a => ((xs a, ys a), max (q a) 1)) enc P :=
    (hxs.prod hys).prod (binary_max' hq (.const 1))
  refine mapWith (encP := P) (encA := encUnary) (encB := encNat)
    (f := fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => (p.1.1.1.getD p.2 0 + p.1.1.2.getD p.2 0) % p.1.2)
    ?_ hpar hrange
  let Q := encProd P encUnary
  have hgx : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1.getD p.2 0)
      Q encNat := listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hgy : ComputableInPolyTime (fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2.getD p.2 0)
      Q encNat := listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact binary_mod' (binary_add' hgx hgy) (by fun_prop)

end Turing.MultiTapeTM.ComputableInPolyTime
