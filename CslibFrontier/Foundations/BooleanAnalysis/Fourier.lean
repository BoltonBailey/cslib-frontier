/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Group.AddChar
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate

/-!
# Fourier analysis on the Boolean cube

The *character* of a set `S` of coordinates is `χ_S x = ∏_{i ∈ S} (-1) ^ (x i)`
(`BitString.chi`), the sign of the parity of the bits of `x : ι → Bool` in `S`
(`BitString.chi_eq_neg_one_pow_parityOn`), with values in any commutative ring `R`; Fourier
analysis takes `R = ℝ`, where the sign of a bit is `BitString.signVal`. Bit strings add
coordinatewise modulo two, `(x + y) i = (x i ^^ y i)`, through Mathlib's Boolean ring structure on
`Bool`, and the characters turn sums into products (`BitString.chi_add`): they are additive
characters of the cube (`BitString.chiChar`), whose sums cancel unless the set is empty
(`BitString.sum_chi`).
Summed over the subsets of `K`, `χ_S x χ_S y` is `2 ^ |K|` when `x` and `y` agree on `K` and
`0` otherwise (`BitString.sum_powerset_chi_mul_chi`). The characters are orthonormal for
the uniform expectation (`BitString.expect_chi_mul_chi`), and every real function on the cube is
the sum of its *Fourier expansion* `f = ∑_S f̂(S) χ_S`, with the
*Fourier coefficients* `f̂(S) = 𝔼_x f x χ_S x` (`BitString.fourierCoeff`,
`BitString.sum_fourierCoeff_mul_chi`), which are unique
(`BitString.fourierCoeff_sum_mul_chi`), so the Fourier transform is a linear equivalence
(`BitString.fourierTransform`). The expectation of a product is the sum of products of
coefficients (**Plancherel**, `BitString.expect_mul_eq_sum_fourierCoeff_mul`), so the squared
coefficients of a function with values `±1` sum to one (`BitString.sum_fourierCoeff_sq_signVal`).
For Boolean functions read as signs, correlation is one minus twice the relative Hamming distance
(`BitString.expect_signVal_mul_signVal`), so the coefficient on `S` measures the distance to the
parity on `S` (`BitString.fourierCoeff_signVal`) [O'Donnell, Chapter 1][ODonnell2014].

The coefficients are named `BitString.fourierCoeff`; Mathlib's root `fourierCoeff` is the Fourier
coefficient on the circle, so the name is meant to be used qualified.

## Main definitions

* `Cslib.BitString.chi`: the character of a set of coordinates, with values in a commutative ring,
  and `Cslib.BitString.chiChar` the same as an additive character.
* `Cslib.BitString.fourierCoeff`: the Fourier coefficient of a real function on the cube, and
  `Cslib.BitString.fourierCoeffₗ` the same as a linear map.
* `Cslib.BitString.fourierTransform`: the Fourier transform, as a linear equivalence.

## Main results

* `Cslib.BitString.expect_chi_mul_chi`, `Cslib.BitString.fourierCoeff_chi`: the characters are
  orthonormal.
* `Cslib.BitString.fourierCoeff_ite_eq`, `Cslib.BitString.fourierCoeff_signVal_decide_eq`: the
  Fourier coefficients of the indicator of a point.
* `Cslib.BitString.chi_add`, `Cslib.BitString.chi_mul_chi`: the characters are multiplicative,
  in the input and in the set.
* `Cslib.BitString.fourierCoeff_comp_add`, `Cslib.BitString.fourierCoeff_comp_not`: the
  coefficients of a translate `x ↦ g (x + y)` and of `x ↦ g(-x)`; so an even function has no
  weight on sets of odd size (`Cslib.BitString.fourierCoeff_eq_zero_of_odd_card`).
* `Cslib.BitString.sum_fourierCoeff_mul_chi`: the Fourier expansion.
* `Cslib.BitString.sum_powerset_chi_mul_chi`: summed over the subsets of `K`, the characters
  at two points detect their agreement on `K`.
* `Cslib.BitString.fourierCoeff_sum_mul_chi`, `Cslib.BitString.fourierCoeff_injective`:
  uniqueness of the Fourier coefficients.
* `Cslib.BitString.abs_fourierCoeff_le_expect_abs`, `Cslib.BitString.abs_le_sum_abs_fourierCoeff`:
  `‖f̂‖∞ ≤ ‖f‖₁` and `‖f‖∞ ≤ ‖f̂‖₁`; the second follows from `Cslib.BitString.abs_sum_mul_chi_le`,
  which bounds a combination of characters by the sum of its absolute weights.
* `Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul`: Plancherel's identity.
* `Cslib.BitString.fourierCoeff_comp_arrowCongr`: relabelling the coordinates relabels the
  Fourier coefficients.
* `Cslib.BitString.sum_fourierCoeff_sq_signVal`: Parseval's identity for functions with values
  `±1`; so their coefficients have square and absolute value at most one
  (`Cslib.BitString.fourierCoeff_sq_signVal_le_one`,
  `Cslib.BitString.abs_fourierCoeff_signVal_le_one`), every partial sum of their squares is at
  most one (`Cslib.BitString.sum_fourierCoeff_sq_signVal_le_one`), and their spectral norm is at
  least one (`Cslib.BitString.one_le_sum_abs_fourierCoeff_signVal`). For functions with values in
  `[-1, 1]` the same partial sums and absolute values are at most one
  (`Cslib.BitString.sum_fourierCoeff_sq_le_one_of_abs_le_one`,
  `Cslib.BitString.abs_fourierCoeff_le_one_of_abs_le_one`).
* `Cslib.BitString.expect_signVal_mul_signVal`, `Cslib.BitString.fourierCoeff_signVal`: the
  correlation of two Boolean functions is one minus twice their relative Hamming distance.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι R : Type*}

section CommRing

variable [CommRing R]

variable (R) in
/-- The character of a set `S` of coordinates, with values in a commutative ring `R`: the product
of the signs `(-1) ^ xᵢ` over `S`, the sign of the parity of the bits in `S`
(`chi_eq_neg_one_pow_parityOn`). The Fourier analysis of real functions uses `chi ℝ`. -/
def chi (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, (-1) ^ (x i).toNat

/-- The character of the empty set is the constant `1`. -/
@[simp] theorem chi_empty (x : ι → Bool) : chi R ∅ x = 1 :=
  prod_empty

variable (R) in
/-- The character of `S`, as an additive character of the cube: it sends sums of bit strings,
their coordinatewise exclusive or, to products. -/
def chiChar (S : Finset ι) : AddChar (ι → Bool) R where
  toFun := chi R S
  map_zero_eq_one' := prod_eq_one fun _ _ => by
    simp only [Pi.zero_apply, Bool.zero_eq_false, Bool.toNat_false, pow_zero]
  map_add_eq_mul' x y := by
    simp only [chi, Pi.add_apply, Bool.add_eq_xor, neg_one_pow_toNat_xor, prod_mul_distrib]

/-- The additive character `chiChar R S` is the character `chi R S` as a function. -/
@[simp] theorem coe_chiChar (S : Finset ι) : ⇑(chiChar R S) = chi R S :=
  rfl

/-- **Characters are multiplicative**: the character of the sum of two bit strings, their
coordinatewise exclusive or, is the product of their characters. -/
theorem chi_add (S : Finset ι) (x y : ι → Bool) : chi R S (x + y) = chi R S x * chi R S y :=
  (chiChar R S).map_add_eq_mul x y

/-- Every character is `1` at the all-`false` bit string. -/
@[simp] theorem chi_zero (S : Finset ι) : chi R S 0 = 1 :=
  (chiChar R S).map_zero_eq_one

/-- The character of `S` is the sign of the parity of the bits in `S`. -/
theorem chi_eq_neg_one_pow_parityOn (S : Finset ι) (x : ι → Bool) :
    chi R S x = (-1) ^ (parityOn S x).toNat := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [chi_empty, parityOn_empty, Bool.toNat_false, pow_zero]
  | insert i S hi ih =>
    rw [chi, prod_insert hi, ← chi, ih, parityOn_insert hi, neg_one_pow_toNat_xor]

/-- A character squares to one. -/
theorem chi_mul_self (S : Finset ι) (x : ι → Bool) : chi R S x * chi R S x = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by cases x i <;> simp only [Bool.toNat_false, Bool.toNat_true,
    pow_zero, pow_one, mul_one, neg_mul_neg]

/-- The characters of the subsets of `K` at two points, summed, are `2 ^ |K|` when the points agree
on `K` and `0` otherwise: the sum is the product over `K` of `1 + (-1) ^ xᵢ (-1) ^ yᵢ`. The
statement takes the decidability of the agreement as an instance argument, as `Finset.sum_boole`
does. -/
theorem sum_powerset_chi_mul_chi (K : Finset ι) (x y : ι → Bool)
    [Decidable (∀ i ∈ K, x i = y i)] :
    ∑ S ∈ K.powerset, chi R S x * chi R S y = if ∀ i ∈ K, x i = y i then 2 ^ #K else 0 := by
  have h (i : ι) :
      1 + (-1 : R) ^ (x i).toNat * (-1) ^ (y i).toNat = if x i = y i then 2 else 0 := by
    cases x i <;> cases y i <;>
      simp only [Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one, mul_one, one_mul,
        neg_mul_neg, one_add_one_eq_two, add_neg_cancel, ite_true, ite_false,
        Bool.false_eq_true, reduceCtorEq]
  simp only [chi, ← prod_mul_distrib]
  rw [← prod_one_add, prod_congr rfl fun i _ => h i, prod_ite_zero, prod_const]
  -- `prod_ite_zero` decides the agreement with its own instance; any two instances agree.
  convert rfl

/-- The character of `S` at the all-`true` bit string is `(-1) ^ |S|`. -/
theorem chi_const_true (S : Finset ι) : chi R S (fun _ => true) = (-1) ^ #S := by
  simp only [chi, Bool.toNat_true, pow_one, prod_const]

section DecidableEq

variable [DecidableEq ι]

/-- **Characters multiply** by the symmetric difference of their sets. -/
theorem chi_mul_chi (S T : Finset ι) (x : ι → Bool) :
    chi R S x * chi R T x = chi R (symmDiff S T) x := by
  have h {S U : Finset ι} (h : S ⊆ U) :
      chi R S x = ∏ i ∈ U, if i ∈ S then (-1) ^ (x i).toNat else 1 := by
    rw [prod_ite_mem, inter_eq_right.2 h, chi]
  rw [h subset_union_left, h subset_union_right, h (symmDiff_le_sup (α := Finset ι)),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp only [hS, hT, mem_symmDiff, not_true_eq_false, not_false_eq_true, and_true, and_false,
      or_false, or_true, ite_true, ite_false, mul_one, one_mul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]

/-- The character of a disjoint union is the product of the characters. -/
theorem chi_union {S T : Finset ι} (h : Disjoint S T) (x : ι → Bool) :
    chi R (S ∪ T) x = chi R S x * chi R T x :=
  prod_union h

variable {i : ι} {S : Finset ι}

/-- Changing a bit outside `S` leaves the character of `S` unchanged. -/
theorem chi_update_of_notMem (hi : i ∉ S) (x : ι → Bool) (b : Bool) :
    chi R S (Function.update x i b) = chi R S x :=
  prod_apply_update_of_notMem hi (fun _ (a : Bool) => (-1 : R) ^ a.toNat) x b

/-- Setting a bit in `S` to `b` splits off the sign `(-1) ^ b` from the character of `S`. -/
theorem chi_update_of_mem (hi : i ∈ S) (x : ι → Bool) (b : Bool) :
    chi R S (Function.update x i b) = (-1) ^ b.toNat * chi R (S.erase i) x :=
  prod_apply_update_of_mem hi (fun _ (a : Bool) => (-1 : R) ^ a.toNat) x b

end DecidableEq

end CommRing

/-- The real character of `S` is the product of the real signs of the bits in `S`. -/
theorem chi_eq_prod_signVal (S : Finset ι) (x : ι → Bool) :
    chi ℝ S x = ∏ i ∈ S, signVal (x i) :=
  prod_congr rfl fun i _ => (signVal_eq_neg_one_pow (x i)).symm

/-- The real character of a single coordinate is the sign of that bit. -/
theorem chi_singleton (i : ι) (x : ι → Bool) : chi ℝ {i} x = signVal (x i) := by
  rw [chi_eq_prod_signVal, prod_singleton]

/-- The real character of `S` is the real sign of the parity of the bits in `S`. -/
theorem chi_eq_signVal_parityOn (S : Finset ι) (x : ι → Bool) :
    chi ℝ S x = signVal (parityOn S x) := by
  rw [chi_eq_neg_one_pow_parityOn, signVal_eq_neg_one_pow]

/-- A real character has absolute value one. -/
@[simp] theorem abs_chi (T : Finset ι) (x : ι → Bool) : |chi ℝ T x| = 1 := by
  rw [chi_eq_signVal_parityOn, abs_signVal]

/-- A combination of real characters has absolute value at most the sum of the absolute values of
its weights. With the Fourier expansion this is `‖f‖∞ ≤ ‖f̂‖₁`
(`BitString.abs_le_sum_abs_fourierCoeff`). -/
theorem abs_sum_mul_chi_le (s : Finset (Finset ι)) (c : Finset ι → ℝ) (x : ι → Bool) :
    |∑ S ∈ s, c S * chi ℝ S x| ≤ ∑ S ∈ s, |c S| :=
  (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul, abs_chi, mul_one])

/-- The character of `S` is the trivial additive character exactly when `S` is empty. -/
@[simp] theorem chiChar_eq_zero_iff {S : Finset ι} : chiChar ℝ S = 0 ↔ S = ∅ := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hS
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hS
    have h' := DFunLike.congr_fun h (Function.update (0 : ι → Bool) i true)
    rw [coe_chiChar, chi_update_of_mem hi, chi_zero, AddChar.zero_apply, Bool.toNat_true,
      pow_one, mul_one] at h'
    exact one_ne_zero (self_eq_neg.1 h'.symm)
  · rintro rfl
    exact AddChar.ext _ _ chi_empty

section Fintype

variable [Fintype ι]

/-- The characters at two points, summed over all sets, detect equality of the points: the case
`K = univ` of `sum_powerset_chi_mul_chi`. -/
theorem sum_chi_mul_chi (x y : ι → Bool) :
    ∑ S, chi ℝ S x * chi ℝ S y = if x = y then 2 ^ Fintype.card ι else 0 := by
  classical
  rw [← powerset_univ, sum_powerset_chi_mul_chi, card_univ]
  simp only [mem_univ, forall_const, ← funext_iff]

variable [DecidableEq ι]

/-- The character as a product over all coordinates. -/
theorem chi_eq_prod_univ [CommRing R] (S : Finset ι) (x : ι → Bool) :
    chi R S x = ∏ i, if i ∈ S then (-1) ^ (x i).toNat else 1 := by
  rw [prod_ite_mem, univ_inter, chi]

/-- The characters of nonempty sets sum to zero. -/
theorem sum_chi (S : Finset ι) :
    ∑ x, chi ℝ S x = if S = ∅ then 2 ^ Fintype.card ι else 0 := by
  split_ifs with hS
  · subst hS
    simp only [chi_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hS
    have hchi : chi ℝ S (Function.update (0 : ι → Bool) i true) = -1 := by
      rw [chi_update_of_mem hi, chi_zero, Bool.toNat_true, pow_one, mul_one]
    let y : ι → Bool := Function.update 0 i true
    refine sum_involution (fun x _ => x + y) (fun x _ => ?_) (fun x _ _ h => ?_)
      (fun _ _ => mem_univ _) (fun x _ => ?_)
    · rw [chi_add, hchi, mul_neg_one, add_neg_cancel]
    · have hi' := congrFun (add_eq_left.1 h) i
      simp only [y, Function.update_self, Pi.zero_apply, Bool.zero_eq_false] at hi'
      exact Bool.noConfusion hi'
    · rw [add_assoc, show y + y = 0 from funext fun j => BooleanRing.add_self (y j), add_zero]

/-- The characters of nonempty sets have expectation zero. -/
theorem expect_chi (S : Finset ι) : 𝔼 x, chi ℝ S x = if S = ∅ then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_chi, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  split_ifs
  · exact div_self (pow_ne_zero _ two_ne_zero)
  · exact zero_div _

/-- **The characters are orthonormal.** -/
theorem expect_chi_mul_chi (S T : Finset ι) :
    𝔼 x, chi ℝ S x * chi ℝ T x = if S = T then 1 else 0 := by
  simp only [chi_mul_chi, expect_chi, ← bot_eq_empty, symmDiff_eq_bot]

/-- The Fourier coefficient of `f` on `S`: the correlation of `f` with the character of `S`. -/
noncomputable def fourierCoeff (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  𝔼 x, f x * chi ℝ S x

/-- The Fourier coefficient as a normalised sum. -/
theorem fourierCoeff_eq_sum (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff f S = (∑ x, f x * chi ℝ S x) / 2 ^ Fintype.card ι := by
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The Fourier coefficients are additive. -/
theorem fourierCoeff_add (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  simp only [fourierCoeff, add_mul, expect_add_distrib]

/-- The Fourier coefficients commute with subtraction. -/
theorem fourierCoeff_sub (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  simp only [fourierCoeff, sub_mul, expect_sub_distrib]

/-- The Fourier coefficients commute with scaling. -/
theorem fourierCoeff_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  simp only [fourierCoeff, mul_assoc, mul_expect]

/-- The Fourier coefficients commute with finite linear combinations. -/
theorem fourierCoeff_sum_mul {α : Type*} [Fintype α]
    (c : α → ℝ) (f : α → (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => ∑ i, c i * f i x) S = ∑ i, c i * fourierCoeff (f i) S := by
  simp only [fourierCoeff, sum_mul, mul_assoc]
  rw [expect_sum_comm]
  simp only [← mul_expect]

/-- Multiplying by a character shifts the coefficients by the symmetric difference. -/
theorem fourierCoeff_chi_mul (T : Finset ι) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => chi ℝ T x * f x) S = fourierCoeff f (symmDiff T S) := by
  simp only [fourierCoeff, ← chi_mul_chi, mul_comm (chi ℝ T _), mul_assoc]

/-- **The Fourier coefficients of a translate**: `x ↦ g (x + y)` has coefficient `χ_S(y) ĝ(S)`
on `S`, since adding `y` permutes the cube and `χ_S(x + y) = χ_S(x) χ_S(y)`. -/
theorem fourierCoeff_comp_add (g : (ι → Bool) → ℝ) (y : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x => g (x + y)) S = chi ℝ S y * fourierCoeff g S := by
  rw [fourierCoeff, fourierCoeff, mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight y) _ _ fun x => ?_
  rw [Equiv.coe_addRight, chi_add, mul_left_comm (chi ℝ S y), mul_left_comm (chi ℝ S y),
    chi_mul_self, mul_one]

/-- **Complementing the input multiplies the coefficient on `S` by `(-1) ^ |S|`**: the Fourier
coefficients of `x ↦ g(-x)`, the translate by the all-`true` string. This is the computation of
[O'Donnell, Exercise 1.8(a)][ODonnell2014], which is about the dual `x ↦ -g(-x)`, without the
outer sign. -/
theorem fourierCoeff_comp_not (g : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => g fun i => !x i) S = (-1) ^ #S * fourierCoeff g S := by
  have h (x : ι → Bool) : (fun i => !x i) = x + fun _ => true :=
    funext fun i => by rw [Pi.add_apply, Bool.add_eq_xor, Bool.xor_true]
  simp only [h, fourierCoeff_comp_add, chi_const_true]

/-- **An even function has no Fourier weight on sets of odd size**
[O'Donnell, Exercise 1.8(c)][ODonnell2014]. -/
theorem fourierCoeff_eq_zero_of_odd_card {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g (fun i => !x i) = g x) {S : Finset ι} (hS : Odd #S) : fourierCoeff g S = 0 := by
  have h := fourierCoeff_comp_not g S
  rw [funext hg, hS.neg_one_pow, neg_one_mul] at h
  exact self_eq_neg.1 h

/-- A constant has all its weight on the empty set. -/
theorem fourierCoeff_const (c : ℝ) (S : Finset ι) :
    fourierCoeff (fun _ => c) S = if S = ∅ then c else 0 := by
  simp only [fourierCoeff, ← mul_expect, expect_chi, mul_ite, mul_one, mul_zero]

/-- The indicator of a point `a` has Fourier coefficients `χ_S(a) / 2ⁿ`. -/
theorem fourierCoeff_ite_eq (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x => if x = a then (1 : ℝ) else 0) S = chi ℝ S a / 2 ^ Fintype.card ι := by
  rw [fourierCoeff_eq_sum]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- The Boolean indicator of a point `a`, read as signs, has Fourier coefficients
`[S = ∅] - 2 χ_S(a) / 2ⁿ`. -/
theorem fourierCoeff_signVal_decide_eq (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x => signVal (decide (x = a))) S =
      (if S = ∅ then 1 else 0) - 2 * (chi ℝ S a / 2 ^ Fintype.card ι) := by
  have h : (fun x => signVal (decide (x = a))) =
      fun x => (1 : ℝ) - 2 * (if x = a then 1 else 0) :=
    funext fun x => by simp only [signVal_eq_one_sub_two_mul_bitVal, bitVal, decide_eq_true_eq]
  rw [h, fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const, fourierCoeff_ite_eq]

/-- The Fourier coefficients of a character are `1` at its own set and `0` elsewhere. -/
@[simp]
theorem fourierCoeff_chi (S T : Finset ι) :
    fourierCoeff (chi ℝ S) T = if S = T then 1 else 0 :=
  expect_chi_mul_chi S T

/-- A literal `x ↦ b ⊕ x_i`, read as `±1`, is `signVal b` times the character of `{i}`, so its
only nonzero Fourier coefficient is `signVal b`, on `{i}`. -/
theorem fourierCoeff_signVal_xor (b : Bool) (i : ι) (S : Finset ι) :
    fourierCoeff (fun x => signVal (b ^^ x i)) S = if {i} = S then signVal b else 0 := by
  have h : (fun x : ι → Bool => signVal (b ^^ x i)) = fun x => signVal b * chi ℝ {i} x :=
    funext fun x => by rw [signVal_xor, chi_singleton]
  rw [h, fourierCoeff_const_mul, fourierCoeff_chi, mul_ite, mul_one, mul_zero]

/-- A parity, read as `±1`, is the character of its set, so all its weight is on that set. -/
theorem fourierCoeff_signVal_parityOn (S U : Finset ι) :
    fourierCoeff (fun x => signVal (parityOn S x)) U = if U = S then 1 else 0 := by
  have h : (fun x => signVal (parityOn S x)) = chi ℝ S :=
    funext fun x => (chi_eq_signVal_parityOn S x).symm
  rw [h, fourierCoeff_chi]
  exact if_congr eq_comm rfl rfl

/-- **Relabelling the coordinates relabels the Fourier coefficients**: renaming the coordinates
of `g` by `e`, the coefficient on `S` is the coefficient of `g` on the image of `S` under `e`.
For a permutation `π` this is `f̂^π(S) = f̂(π⁻¹(S))`, where `f^π(x) = f(x^π)` and
`(x^π)ᵢ = x_{π(i)}` [O'Donnell, Exercise 1.30(a)][ODonnell2014]. -/
theorem fourierCoeff_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : (κ → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun y : ι → Bool => g fun j => y (e.symm j)) S =
      fourierCoeff g (S.map e.toEmbedding) := by
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun x =>
    congrArg (_ * ·) ?_
  simp only [chi, prod_map, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Equiv.coe_toEmbedding, Equiv.symm_apply_apply]

/-- The coefficient on the empty set is the expectation. -/
@[simp] theorem fourierCoeff_empty (f : (ι → Bool) → ℝ) : fourierCoeff f ∅ = 𝔼 x, f x := by
  simp only [fourierCoeff, chi_empty, mul_one]

/-- A Fourier coefficient is at most the mean absolute value: `|f̂(S)| ≤ 𝔼 |f|`, that is
`‖f̂‖∞ ≤ ‖f‖₁`, the first half of [O'Donnell, Exercise 3.9][ODonnell2014]. -/
theorem abs_fourierCoeff_le_expect_abs (f : (ι → Bool) → ℝ) (S : Finset ι) :
    |fourierCoeff f S| ≤ 𝔼 x, |f x| := by
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
    Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul, abs_chi, mul_one])

/-- **The Fourier expansion**: every function is the sum of its characters weighted by its
Fourier coefficients. -/
theorem sum_fourierCoeff_mul_chi (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S, fourierCoeff f S * chi ℝ S x = f x := by
  simp only [fourierCoeff_eq_sum, div_eq_mul_inv, mul_right_comm _ ((2 : ℝ) ^ Fintype.card ι)⁻¹]
  rw [← sum_mul]
  refine (congrArg (· * _) ?_).trans (mul_inv_cancel_right₀ (pow_ne_zero _ two_ne_zero) (f x))
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true]

/-- A function is at most the sum of the absolute values of its Fourier coefficients:
`‖f‖∞ ≤ ‖f̂‖₁`, the second half of [O'Donnell, Exercise 3.9][ODonnell2014]. -/
theorem abs_le_sum_abs_fourierCoeff (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    |f x| ≤ ∑ S, |fourierCoeff f S| :=
  sum_fourierCoeff_mul_chi f x ▸ abs_sum_mul_chi_le univ (fourierCoeff f) x

/-- **The Fourier coefficients are unique**: a combination of characters has its weights as
coefficients. -/
theorem fourierCoeff_sum_mul_chi (c : Finset ι → ℝ) (T : Finset ι) :
    fourierCoeff (fun x => ∑ S, c S * chi ℝ S x) T = c T := by
  simp only [fourierCoeff, sum_mul, mul_assoc]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_chi_mul_chi, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

/-- A function is determined by its Fourier coefficients. -/
theorem fourierCoeff_injective : Function.Injective (fourierCoeff (ι := ι)) := fun f g h => by
  funext x
  rw [← sum_fourierCoeff_mul_chi f, ← sum_fourierCoeff_mul_chi g, h]

/-- The Fourier coefficient on `S`, as a linear map. -/
noncomputable def fourierCoeffₗ (S : Finset ι) : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := fourierCoeff f S
  map_add' f g := fourierCoeff_add f g S
  map_smul' c f := fourierCoeff_const_mul c f S

/-- The linear map `fourierCoeffₗ S` sends `f` to its Fourier coefficient on `S`. -/
@[simp] theorem fourierCoeffₗ_apply (S : Finset ι) (f : (ι → Bool) → ℝ) :
    fourierCoeffₗ S f = fourierCoeff f S :=
  rfl

/-- The Fourier transform, sending a real function on the cube to its Fourier coefficients, as a
linear equivalence: its inverse is the Fourier expansion. -/
noncomputable def fourierTransform : ((ι → Bool) → ℝ) ≃ₗ[ℝ] (Finset ι → ℝ) where
  toFun := fourierCoeff
  map_add' f g := funext (fourierCoeff_add f g)
  map_smul' c f := funext (fourierCoeff_const_mul c f)
  invFun c x := ∑ S, c S * chi ℝ S x
  left_inv f := funext (sum_fourierCoeff_mul_chi f)
  right_inv c := funext (fourierCoeff_sum_mul_chi c)

/-- The Fourier transform sends a function to its Fourier coefficients. -/
@[simp] theorem fourierTransform_apply (f : (ι → Bool) → ℝ) :
    fourierTransform f = fourierCoeff f :=
  rfl

/-- The inverse Fourier transform sends weights `c` to the combination `∑ S, c S * χ_S`. -/
@[simp] theorem fourierTransform_symm_apply (c : Finset ι → ℝ) (x : ι → Bool) :
    fourierTransform.symm c x = ∑ S, c S * chi ℝ S x :=
  rfl

/-- **Plancherel's identity**: the expectation of a product is the sum of the products of the
Fourier coefficients. -/
theorem expect_mul_eq_sum_fourierCoeff_mul (f g : (ι → Bool) → ℝ) :
    𝔼 x, f x * g x = ∑ S, fourierCoeff f S * fourierCoeff g S := by
  have h (x : ι → Bool) : f x * g x = ∑ S, fourierCoeff g S * (f x * chi ℝ S x) := by
    conv_lhs => rw [← sum_fourierCoeff_mul_chi g x]
    rw [mul_sum]
    exact sum_congr rfl fun S _ => mul_left_comm _ _ _
  rw [expect_congr rfl fun x _ => h x, expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_expect, mul_comm]
  rfl

/-- **Parseval's identity.** -/
theorem expect_sq_eq_sum_fourierCoeff_sq (f : (ι → Bool) → ℝ) :
    𝔼 x, f x ^ 2 = ∑ S, fourierCoeff f S ^ 2 := by
  simpa only [sq] using expect_mul_eq_sum_fourierCoeff_mul f f

/-- **Parseval's identity for functions with values `±1`**: the squared Fourier coefficients sum
to one. -/
theorem sum_fourierCoeff_sq_signVal (f : (ι → Bool) → Bool) :
    ∑ S, fourierCoeff (fun x => signVal (f x)) S ^ 2 = 1 := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  simp only [sq, signVal_mul_self]
  exact expect_const univ_nonempty 1

/-- A Fourier coefficient of a Boolean function, read as signs, has square at most one. -/
theorem fourierCoeff_sq_signVal_le_one (f : (ι → Bool) → Bool) (S : Finset ι) :
    fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ 1 := by
  rw [← sum_fourierCoeff_sq_signVal f]
  exact single_le_sum (f := fun S => fourierCoeff (fun x => signVal (f x)) S ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ S)

/-- **Partial Fourier weight of a bounded function**: over any family of sets, the squared Fourier
coefficients of a real function with values in `[-1, 1]` sum to at most one. -/
theorem sum_fourierCoeff_sq_le_one_of_abs_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (s : Finset (Finset ι)) : ∑ S ∈ s, fourierCoeff f S ^ 2 ≤ 1 := by
  refine (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ?_
  rw [← expect_sq_eq_sum_fourierCoeff_sq, Fintype.expect_eq_sum_div_card,
    div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
  exact (sum_le_sum fun x _ => sq_le_one_iff_abs_le_one _ |>.2 (hf x)).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one])

/-- **Partial Fourier weight**: over any family of sets, the squared Fourier coefficients of a
Boolean function, read as signs, sum to at most one. -/
theorem sum_fourierCoeff_sq_signVal_le_one (f : (ι → Bool) → Bool) (s : Finset (Finset ι)) :
    ∑ S ∈ s, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ 1 :=
  sum_fourierCoeff_sq_le_one_of_abs_le_one (fun x => (abs_signVal (f x)).le) s

/-- A Fourier coefficient of a Boolean function, read as signs, has absolute value at most one. -/
theorem abs_fourierCoeff_signVal_le_one (f : (ι → Bool) → Bool) (S : Finset ι) :
    |fourierCoeff (fun x => signVal (f x)) S| ≤ 1 :=
  (abs_fourierCoeff_le_expect_abs _ S).trans_eq <| by
    simp only [abs_signVal, expect_const univ_nonempty]

/-- A Fourier coefficient of a real function with values in `[-1, 1]` has absolute value at most
one. -/
theorem abs_fourierCoeff_le_one_of_abs_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (S : Finset ι) : |fourierCoeff f S| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← sum_singleton (fun S => fourierCoeff f S ^ 2) S]
  exact sum_fourierCoeff_sq_le_one_of_abs_le_one hf {S}

/-- A Boolean function, read as signs, has spectral norm `∑_S |f̂(S)|` at least one. -/
theorem one_le_sum_abs_fourierCoeff_signVal (f : (ι → Bool) → Bool) :
    1 ≤ ∑ S, |fourierCoeff (fun x => signVal (f x)) S| := by
  rw [← sum_fourierCoeff_sq_signVal f]
  refine sum_le_sum fun S _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_fourierCoeff_signVal_le_one f S)

/-! ### Distance and correlation -/

/-- **Correlation is one minus twice the distance**: the correlation of two Boolean functions,
read as signs, is one minus twice the fraction of the inputs on which they differ
[O'Donnell, Section 1.4][ODonnell2014]. -/
theorem expect_signVal_mul_signVal (f g : (ι → Bool) → Bool) :
    𝔼 x, signVal (f x) * signVal (g x) = 1 - 2 * hammingDist f g / 2 ^ Fintype.card ι := by
  rw [expect_eq_sum_div_card, sum_signVal_mul_signVal_eq_card_sub, card_univ, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (pow_ne_zero _ two_ne_zero)]

/-- The Fourier coefficient on `S` of a Boolean function read as signs is one minus twice the
relative Hamming distance from the function to the parity on `S`. -/
theorem fourierCoeff_signVal (f : (ι → Bool) → Bool) (S : Finset ι) :
    fourierCoeff (fun x => signVal (f x)) S =
      1 - 2 * hammingDist f (parityOn S) / 2 ^ Fintype.card ι := by
  simp only [fourierCoeff, chi_eq_signVal_parityOn]
  exact expect_signVal_mul_signVal f (parityOn S)

/-! ### Character sums for the inner product -/

/-- **Character orthogonality for the inner product**, over any ring: the signs `(-1) ^ (w ⬝ᵥ y)`
cancel over all bit strings `y` unless `w = 0`, since flipping a bit `i` with `w i = true`
negates them. Over `ℝ` this is `sum_chi` for the set of positions where `w` is `true`. -/
theorem sum_ite_dotProduct [Ring R] (w : ι → Bool) :
    ∑ y : ι → Bool, (if w ⬝ᵥ y then (-1 : R) else 1) =
      if w = 0 then 2 ^ Fintype.card ι else 0 := by
  split_ifs with hw
  · subst hw
    simp only [zero_dotProduct, Bool.zero_eq_false, Bool.false_eq_true, ite_false, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have hwi : w i = true := Bool.eq_true_of_not_eq_false (by simpa only [Pi.zero_apply,
      Bool.zero_eq_false] using hi)
    refine sum_involution (fun y _ => y + Pi.single i true) (fun y _ => ?_) (fun y _ _ => ?_)
      (fun y _ => mem_univ _) (fun y _ => ?_)
    · rw [dotProduct_add, dotProduct_single, hwi]
      cases w ⬝ᵥ y
      · exact add_neg_cancel (1 : R)
      · exact neg_add_cancel (1 : R)
    · intro h
      have hi' := congrFun (add_eq_left.mp h) i
      simp only [Pi.single_eq_same, Pi.zero_apply, Bool.zero_eq_false] at hi'
      exact Bool.noConfusion hi'
    · rw [add_assoc, ← Pi.single_add, BooleanRing.add_self, Pi.single_zero, add_zero]

end Fintype

end Cslib.BitString
