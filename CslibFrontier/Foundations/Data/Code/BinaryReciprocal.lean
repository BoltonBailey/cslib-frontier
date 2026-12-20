/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BCHBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.MinpolyReciprocal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases

/-!
# Binary cyclic codes from a primitive polynomial and its reciprocal

For a primitive binary polynomial of degree `m ≥ 3`, the inverse of a root is not
a conjugate of the root. This gives two distinct irreducible factors of
`X ^ (2 ^ m - 1) - 1`. Including the factor `X + 1` gives five consecutive roots
with exponents `-2, -1, 0, 1, 2`.

## Main results

* `Cslib.Code.binary_reciprocal_parameters` gives the dimension, cyclicity and
  minimum-distance bound for this family.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §8.5, Example 8.10, p. 254][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial BerlekampMasseyBCHForney

variable {P : (ZMod 2)[X]}

private theorem primitive_inv_not_root {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hi : IsIntegral (ZMod 2) α) (hP : P = minpoly (ZMod 2) α)
    (hm : 3 ≤ P.natDegree) (ho : orderOf α = 2 ^ P.natDegree - 1) :
    aeval α⁻¹ P ≠ 0 := by
  intro h
  have he := isConjRoot_iff_exists_pow_card_pow (F := ZMod 2) (y := α⁻¹) hi
  rw [isConjRoot_iff_aeval_eq_zero hi, ZMod.card, ← hP] at he
  obtain ⟨i, hi', heq⟩ := he.mp h
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
  rw [pow_succ] at h₂
  have hne : α ≠ 0 := (IsUnit.of_pow_eq_one
    (pow_orderOf_eq_one α) (by omega)).ne_zero
  -- But the order of the root exceeds every possible exponent 2^i + 1.
  have hd : orderOf α ∣ 2 ^ i + 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, heq, inv_mul_cancel₀ hne]
  have := Nat.le_of_dvd (Nat.succ_pos _) hd
  omega

private theorem reciprocal_distance {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} {n : ℕ} (hn : 2 ≤ n) (ho : orderOf α = n)
    (hp : aeval α P = 0) (hr : aeval α⁻¹ P.reverse = 0) :
    6 ≤ minDist (cyclicCodeOfGen n (P * (X + 1) * P.reverse) : Set (Fin n → ZMod 2)) := by
  let g := P * (X + 1) * P.reverse
  let ι := algebraMap (ZMod 2) E
  have pow : α ^ n = 1 := ho ▸ pow_orderOf_eq_one α
  have nz := (IsUnit.of_pow_eq_one pow (by omega)).ne_zero
  have h₁ : eval₂ ι α g = 0 := by
    rw [aeval_def] at hp
    unfold g
    rw [eval₂_mul, eval₂_mul, hp, zero_mul, zero_mul]
  have h₂ : eval₂ ι α⁻¹ g = 0 := by
    rw [aeval_def] at hr
    unfold g
    rw [eval₂_mul, hr, mul_zero]
  have h₀ : eval₂ ι 1 g = 0 := by
    rw [← map_one ι, eval₂_at_apply, eval_mul, eval_mul, eval_add, eval_X, eval_one,
      CharTwo.add_self_eq_zero, mul_zero, zero_mul, map_zero]
  apply le_minDist_cyclicCodeOfGen ι ho g (n - 2) 1 6 (Nat.coprime_one_left n)
  intro j hj
  rw [mul_one]
  interval_cases j
  · rw [Nat.add_zero, pow_sub₀ α nz hn, pow, one_mul, ← inv_pow]
    simpa only [ZMod.card, pow_one] using eval₂_pow_card_pow_eq_zero ι h₂ 1
  · rwa [show n - 2 + 1 = n - 1 by omega, pow_sub₀ α nz (by omega), pow, one_mul, pow_one]
  · rwa [Nat.sub_add_cancel hn, pow]
  · rwa [show n - 2 + 3 = n + 1 by omega, pow_succ, pow, one_mul]
  · rw [show n - 2 + 4 = n + 2 by omega, pow_add, pow, one_mul]
    simpa only [ZMod.card, pow_one] using eval₂_pow_card_pow_eq_zero ι h₁ 1

private theorem reciprocal_dvd [Fact (Irreducible P)] (hm : 3 ≤ P.natDegree)
    (hP : P = minpoly (ZMod 2) (AdjoinRoot.root P))
    (ho : orderOf (AdjoinRoot.root P) = 2 ^ P.natDegree - 1)
    (hr : P.reverse = minpoly (ZMod 2) (AdjoinRoot.root P)⁻¹)
    (hd : P.reverse.natDegree = P.natDegree) :
    P * (X + 1) * P.reverse ∣ X ^ (2 ^ P.natDegree - 1) - 1 := by
  have hi : Irreducible P := Fact.out
  have hir : Irreducible P.reverse := hr.symm ▸
    minpoly.irreducible (AdjoinRoot.isIntegral_root hi.ne_zero).inv
  have hcop : IsCoprime P.reverse P := by
    refine (hir.isCoprime_or_dvd _).resolve_right fun h =>
      primitive_inv_not_root (AdjoinRoot.isIntegral_root hi.ne_zero) hP hm ho ?_
    rw [hr] at h
    exact minpoly.dvd_iff.mp h
  have hX : (X + 1 : (ZMod 2)[X]) = X - C 1 := by rw [C_1, CharTwo.sub_eq_add]
  rw [hX]
  have hdeg := natDegree_X_sub_C (1 : ZMod 2)
  have hne := X_sub_C_ne_zero (1 : ZMod 2)
  have h₁ := (hi.isCoprime_or_dvd _).resolve_right
    (not_dvd_of_natDegree_lt hne (by omega))
  have h₂ := (hir.isCoprime_or_dvd _).resolve_right
    (not_dvd_of_natDegree_lt hne (by omega))
  apply (hcop.mul_right h₂).symm.mul_dvd
  · apply h₁.mul_dvd
    · exact dvd_X_pow_sub_one_iff_orderOf_root_dvd.mpr ho.dvd
    · rw [C_1]
      exact sub_one_dvd_pow_sub_one _ _
  · rw [hr]
    apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, map_one, inv_pow, ← ho, pow_orderOf_eq_one, inv_one,
      sub_self]

/-- [Roth2006], Example 8.10, p. 254. For a primitive binary polynomial `P` of degree
`m ≥ 3`, the product of `P`, `X + 1` and the reversal of `P` generates a cyclic code of
length `2 ^ m - 1` and dimension `2 ^ m - 2 * m - 2`. Its minimum distance is at least six.
Primitivity is stated as maximal multiplicative order of `X` modulo `P`, which implies
irreducibility. The BCH bound starts at `-2`, represented by the length minus two.
Roth states the parameters for `m > 3`, exactly when the dimension is positive.
We include `m = 3`, where the code is zero. Lean assigns a singleton minimum distance
`⊤`, whereas Roth defines distance for codes with more than one word (p. 6). -/
theorem binary_reciprocal_parameters (hm : 3 ≤ P.natDegree)
    (ho : orderOf (AdjoinRoot.root P) = 2 ^ P.natDegree - 1) :
    let m := P.natDegree
    let n := 2 ^ m - 1
    let g := P * (X + 1) * P.reverse
    g ∣ X ^ n - 1 ∧ IsCyclicSubmodule (cyclicCodeOfGen n g) ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen n g) = 2 ^ m - 2 * m - 2 ∧
      (0 < Module.finrank (ZMod 2) (cyclicCodeOfGen n g) ↔ 3 < m) ∧
      6 ≤ minDist (cyclicCodeOfGen n g : Set (Fin n → ZMod 2)) := by
  have hi : Irreducible P := irreducible_of_orderOf_root (by omega)
    (by rwa [ZMod.card])
  let : Fact (Irreducible P) := ⟨hi⟩
  have hn : 2 ≤ 2 ^ P.natDegree - 1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  have ha : AdjoinRoot.root P ≠ 0 := (IsUnit.of_pow_eq_one
    (pow_orderOf_eq_one (AdjoinRoot.root P)) (by omega)).ne_zero
  have hp : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have mp := minpoly.eq_of_irreducible_of_monic hi hp (monic_of_ne_zero hi.ne_zero)
  have hint := AdjoinRoot.isIntegral_root hi.ne_zero
  obtain ⟨hr, hd⟩ := minpoly_inv_eq_C_mul_reverse hint ha
  have h0 := ZMod.eq_one_of_ne_zero (minpoly.coeff_zero_ne_zero hint ha)
  rw [h0, inv_one, C_1, one_mul, ← mp] at hr
  rw [← mp] at hd
  symm at hr
  rw [← hr] at hd
  have hg := reciprocal_dvd hm mp ho hr hd
  have hx : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
  have hx0 := ne_zero_of_natDegree_gt (by omega : 0 < (X + 1 : (ZMod 2)[X]).natDegree)
  have hr0 := mt reverse_eq_zero.mp hi.ne_zero
  have hpx := mul_ne_zero hi.ne_zero hx0
  have dim : ∀ n, Module.finrank (ZMod 2) (cyclicCodeOfGen n (P * (X + 1) * P.reverse)) =
      n - (2 * P.natDegree + 1) := by
    intro n
    rw [finrank_cyclicCodeOfGen _ _ (mul_ne_zero hpx hr0), natDegree_mul hpx hr0,
      natDegree_mul hi.ne_zero hx0, hx, hd]
    omega
  refine ⟨hg, isCyclicSubmodule_cyclicCodeOfGen hg, ?_, ?_,
    reciprocal_distance hn ho hp (by rw [hr, minpoly.aeval])⟩
  · rw [dim]
    omega
  rw [dim]
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    decide
  refine iff_of_true ?_ h
  suffices ∀ m : ℕ, 4 ≤ m → 2 * m + 2 < 2 ^ m by
    have := this P.natDegree h
    omega
  intro m hm'
  induction m, hm' using Nat.le_induction with
  | base => decide
  | succ m hm' ih =>
    rw [pow_succ]
    omega

-- A first positive-dimensional case. There is a primitive polynomial with the
-- stated order, and it yields a binary length-15 code of dimension six.
private example : ∃ p : (ZMod 2)[X],
    let C := cyclicCodeOfGen 15 (p * (X + 1) * p.reverse)
    Module.finrank (ZMod 2) C = 6 ∧ 6 ≤ minDist (C : Set (Fin 15 → ZMod 2)) := by
  obtain ⟨p, _, _, hd, u, hu, ho⟩ := exists_primitive_binary_modulus (s := 4) (by decide)
  have h : orderOf (AdjoinRoot.root p) = 2 ^ p.natDegree - 1 := by
    rw [← hu, orderOf_units, hd, ← ho, Nat.add_sub_cancel]
  have hp := binary_reciprocal_parameters (P := p) (by omega) h
  rw [hd] at hp
  obtain ⟨_, _, dim, _, dist⟩ := hp
  exact ⟨p, dim, dist⟩

end Cslib.Code
