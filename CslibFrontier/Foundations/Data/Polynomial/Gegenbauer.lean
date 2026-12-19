/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gegenbauer (Ultraspherical) Polynomials

Algebraic theory of the Gegenbauer (ultraspherical) polynomials `C_n^{(λ)} ∈ R[X]` over an
arbitrary commutative `ℚ`-algebra `R` (and in particular over any characteristic-zero field `R`),
with `Real`-free and `Complex`-free proofs (`assert_not_exists Real`, `assert_not_exists Complex`)
following standard treatments ([AndrewsAskeyRoy1999], [Szego1975]).

Results such as `gegenbauer_ode`, `two_pow_mul_factorial_mul_gegenbauer_half`,
`gegenbauer_eq_sum`, and `christoffel_darboux*` are formalized here as standard library
infrastructure without primary-source locator verification or `CslibFrontierResults/` registration.
Downstream spherical-geometry and orthogonal-polynomial consumers, sibling tridiagonal unification,
and source-checked result registration are tracked in #17961.

## Main definitions

* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer`: the Gegenbauer polynomial
  `C_n^{(λ)} ∈ R[X]` defined by the three-term recurrence `C_0^{(λ)} = 1`, `C_1^{(λ)} = 2 λ X`,
  and `(m + 2) C_{m + 2}^{(λ)} = 2 (m + λ + 1) X C_{m + 1}^{(λ)} - (m + 2 λ) C_m^{(λ)}` (with the
  generating-function convention `C_{n + 1}^{(0)} = 0` at `λ = 0`).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauerSequence`: `C_n^{(λ)}` bundled as a
  `Polynomial.Sequence R` whenever `(ascPochhammer R n).eval lam ≠ 0` for all `n`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.monicGegenbauer`: the monic normalization of
  `gegenbauer lam n` (returning `0` by division by zero when `(λ)_n = 0`).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.jacobiBeta`: the monic off-diagonal recurrence ratio
  `((m + 1) * (m + 2 * λ)) / (4 * (λ + m) * (λ + m + 1))`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.jacobiMatrix`: the `n × n` tridiagonal Jacobi matrix
  for `monicGegenbauer lam` built from `Cslib.ForMathlib.Matrix.tridiagonal`.

## Main results

* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_comp_neg_X`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_eval_neg`: parity under `X ↦ -X`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.natDegree_gegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.leadingCoeff_gegenbauer`: exact degree and
  rising-factorial leading coefficient `2 ^ n * (ascPochhammer R n).eval lam / n !`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_eval_one`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_eval_one_nat_half`: evaluation at `1`
  (rising-factorial formula at arbitrary `λ` and binomial specialization at positive half-integers
  `λ = (m + 1) / 2` for `m : ℕ`).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_eq_sum`: explicit power-sum expansion.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.derivative_gegenbauer_succ`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.iterate_derivative_gegenbauer`: derivative parameter-shift
  identities.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_ode`: the Gegenbauer second-order linear
  differential equation `(1 - X ^ 2) C_n'' - (2 λ + 1) X C_n' + n (n + 2 λ) C_n = 0`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_one_eq_chebyshevU`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauer_half_comp_one_sub_two_mul_X`:
  specializations to Chebyshev polynomials `U_n` (`λ = 1`) and shifted Legendre polynomials
  (`λ = 1 / 2`).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffel_darboux`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffel_darboux_confluent`: algebraic and confluent
  Christoffel–Darboux identities.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.charpoly_jacobiMatrix`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.charpoly_tridiagonal_eq_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.jacobiMatrix_mulVec_of_eval_eq_zero`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.diagonal_mul_tridiagonal_jacobiMatrix`: characteristic
  polynomial of `jacobiMatrix` and tridiagonal realizations, eigenvector equation for
  `jacobiMatrix`, and diagonal intertwining with symmetric tridiagonal realizations (yielding
  similarity when the diagonal entries are units).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.four_mul_jacobiBeta`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.jacobiBeta_mono`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.jacobiBeta_anti`: `4 * jacobiBeta lam m` formula and
  monotonicity of `jacobiBeta lam` in the index for `1 ≤ lam` and antitonicity for `0 < lam ≤ 1`.

## References

* [G. E. Andrews, R. Askey, and R. Roy, *Special Functions*][AndrewsAskeyRoy1999]
* [G. Szegő, *Orthogonal Polynomials*][Szego1975]
-/

public section

assert_not_exists Real
assert_not_exists Complex

open Finset Polynomial
open Cslib.ForMathlib.Matrix

namespace Cslib.ForMathlib.Polynomial.Gegenbauer

section CommRingAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem algebraMap_rat_inv_mul_natCast (n : ℕ) [NeZero n] :
    algebraMap ℚ R ((n : ℚ)⁻¹) * (n : R) = 1 := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← map_natCast (algebraMap ℚ R) n, ← map_mul, inv_mul_cancel₀ hn, map_one]

private theorem isUnit_natCast {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) [NeZero n] :
    IsUnit (n : A) := by
  simpa only [map_natCast] using
    (IsUnit.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne n))).map (algebraMap ℚ A)

/-- The `n`-th Gegenbauer (ultraspherical) polynomial `C_n^{(λ)} ∈ R[X]` over any commutative
`ℚ`-algebra `R`, defined by `C_0^{(λ)} = 1`, `C_1^{(λ)} = 2 λ X`, and the three-term recurrence
`(m + 2) C_{m + 2}^{(λ)} = 2 (m + λ + 1) X C_{m + 1}^{(λ)} - (m + 2 λ) C_m^{(λ)}`.
At `λ = 0`, this uses the generating-function convention `C_0^{(0)} = 1` and `C_{n + 1}^{(0)} = 0`
(rather than the renormalized limit `(2 / n) T_n`). -/
noncomputable def gegenbauer (lam : R) : ℕ → R[X]
  | 0 => 1
  | 1 => C (2 * lam) * X
  | m + 2 =>
      C (algebraMap ℚ R ((m + 2 : ℚ)⁻¹)) *
        (C (2 * ((m : R) + lam + 1)) * X * gegenbauer lam (m + 1) -
          C ((m : R) + 2 * lam) * gegenbauer lam m)

/-- Base value `C_0^{(λ)} = 1`. -/
@[simp]
theorem gegenbauer_zero (lam : R) : gegenbauer lam 0 = 1 := by conv_lhs => unfold gegenbauer

/-- Linear value `C_1^{(λ)} = 2 λ X`. -/
@[simp]
theorem gegenbauer_one (lam : R) : gegenbauer lam 1 = C (2 * lam) * X := by
  conv_lhs => unfold gegenbauer

/-- Three-term recurrence defining `C_{m + 2}^{(λ)}` over any commutative `ℚ`-algebra. -/
theorem gegenbauer_add_two (lam : R) (m : ℕ) :
    gegenbauer lam (m + 2) =
      C (algebraMap ℚ R ((m + 2 : ℚ)⁻¹)) *
        (C (2 * ((m : R) + lam + 1)) * X * gegenbauer lam (m + 1) -
          C ((m : R) + 2 * lam) * gegenbauer lam m) := by
  conv_lhs => unfold gegenbauer

/-- Division-free form of the Gegenbauer three-term recurrence:
`(m + 2) C_{m + 2}^{(λ)} = 2 (m + λ + 1) X C_{m + 1}^{(λ)} - (m + 2 λ) C_m^{(λ)}`. -/
theorem natCast_add_two_mul_gegenbauer_add_two (lam : R) (m : ℕ) :
    ((m + 2 : ℕ) : R[X]) * gegenbauer lam (m + 2) =
      C (2 * ((m : R) + lam + 1)) * X * gegenbauer lam (m + 1) -
        C ((m : R) + 2 * lam) * gegenbauer lam m := by
  have hinv : C (algebraMap ℚ R (((m : ℚ) + 2)⁻¹)) * ((m + 2 : ℕ) : R[X]) = 1 := by
    rw [show ((m : ℚ) + 2) = ((m + 2 : ℕ) : ℚ) by norm_cast, ← C_eq_natCast, ← C_mul,
      algebraMap_rat_inv_mul_natCast (m + 2), C_1]
  rw [gegenbauer_add_two, ← mul_assoc, mul_comm ((m + 2 : ℕ) : R[X]), hinv, one_mul]

/-- Explicit quadratic polynomial `C_2^{(λ)} = 2 λ (λ + 1) X ^ 2 - λ`. -/
theorem gegenbauer_two (lam : R) :
    gegenbauer lam 2 = C (2 * lam * (lam + 1)) * X ^ 2 - C lam := by
  apply (isUnit_natCast (A := R[X]) 2).mul_left_cancel
  have h := natCast_add_two_mul_gegenbauer_add_two lam 0
  simp only [zero_add, gegenbauer_one, gegenbauer_zero, Nat.cast_zero, mul_one] at h
  rw [Nat.cast_ofNat] at h ⊢
  rw [h]
  simp only [C_mul, C_add, C_1, C_ofNat]
  ring

/-- At `λ = 0`, every Gegenbauer polynomial of positive index `n + 1` vanishes identically. -/
@[simp]
theorem gegenbauer_zero_param (n : ℕ) : gegenbauer (0 : R) (n + 1) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [gegenbauer_one, mul_zero, C_0, zero_mul]
  | one => rw [gegenbauer_two]; simp only [mul_zero, zero_mul, C_0, sub_zero]
  | more m ih1 ih2 => rw [gegenbauer_add_two, ih1, ih2, mul_zero, mul_zero, sub_zero, mul_zero]

/-- Functoriality of `gegenbauer` under any ring homomorphism between commutative `ℚ`-algebras. -/
@[simp]
theorem map_gegenbauer {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) (n : ℕ) :
    (gegenbauer lam n).map f = gegenbauer (f lam) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [gegenbauer_zero, Polynomial.map_one]
  | one => rw [gegenbauer_one, gegenbauer_one, Polynomial.map_mul, map_C, map_X, map_mul, map_ofNat]
  | more m ih1 ih2 =>
    rw [gegenbauer_add_two, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_C, map_X,
      RingHom.map_rat_algebraMap, ih1, ih2, gegenbauer_add_two]
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]

/-- Parity of Gegenbauer polynomials under `X ↦ -X`. -/
theorem gegenbauer_comp_neg_X (lam : R) (n : ℕ) :
    (gegenbauer lam n).comp (-X) = (-1 : R[X]) ^ n * gegenbauer lam n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [gegenbauer_zero, one_comp, pow_zero, mul_one]
  | one =>
    simp only [gegenbauer_one, mul_comp, C_comp, X_comp, pow_one]
    ring
  | more m ih1 ih2 =>
    apply (isUnit_natCast (A := R[X]) (m + 2)).mul_left_cancel
    have h := congrArg (·.comp (-X)) (natCast_add_two_mul_gegenbauer_add_two lam m)
    simp only [mul_comp, natCast_comp, sub_comp, C_comp, X_comp] at h
    rw [h, ih1, ih2, mul_left_comm ((m + 2 : ℕ) : R[X]),
      natCast_add_two_mul_gegenbauer_add_two, pow_succ']
    ring

/-- Parity of Gegenbauer polynomial evaluation: `C_n^{(λ)}(-t) = (-1)^n C_n^{(λ)}(t)`. -/
@[simp]
theorem gegenbauer_eval_neg (lam t : R) (n : ℕ) :
    (gegenbauer lam n).eval (-t) = (-1) ^ n * (gegenbauer lam n).eval t := by
  have h := congrArg (Polynomial.eval t) (gegenbauer_comp_neg_X lam n)
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one] using h

/-- The natural degree of `gegenbauer lam n` is at most `n`. -/
theorem natDegree_gegenbauer_le (lam : R) (n : ℕ) : (gegenbauer lam n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => nat_degree [gegenbauer_zero]
  | one => nat_degree [gegenbauer_one]
  | more m ih1 ih2 =>
    rw [gegenbauer_add_two]
    nat_degree

/-- The degree of `gegenbauer lam n` is at most `n`. -/
theorem degree_gegenbauer_le (lam : R) (n : ℕ) : (gegenbauer lam n).degree ≤ n :=
  Polynomial.degree_le_of_natDegree_le (natDegree_gegenbauer_le lam n)

/-- Vanishing of coefficients of `gegenbauer lam n` of opposite parity (`Odd (n - j)`). -/
theorem coeff_gegenbauer_eq_zero_of_odd_sub {lam : R} {n j : ℕ} (h : Odd (n - j)) :
    (gegenbauer lam n).coeff j = 0 := by
  have hjn : j ≤ n := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le hlt.le] at h
    exact (by decide : ¬Odd 0) h
  have hcomp := congrArg (fun p : R[X] => p.coeff j) (gegenbauer_comp_neg_X lam n)
  have hcoeff_neg : ((gegenbauer lam n).comp (-X)).coeff j =
      (-1 : R) ^ j * (gegenbauer lam n).coeff j := by
    rw [show (-X : R[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]
  have hneg_pow : ((-1 : R[X]) ^ n * gegenbauer lam n).coeff j =
      (-1 : R) ^ n * (gegenbauer lam n).coeff j := by
    rw [show (-1 : R[X]) ^ n = C ((-1 : R) ^ n) by simp, coeff_C_mul]
  rw [hcoeff_neg, hneg_pow] at hcomp
  have hpow_n : (-1 : R) ^ n = -((-1 : R) ^ j) := by
    rw [← Nat.add_sub_of_le hjn, pow_add, h.neg_one_pow]
    ring
  rw [hpow_n] at hcomp
  have hmul := congrArg ((-1 : R) ^ j * ·) hcomp
  have hsq : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by rw [← mul_pow]; simp
  exact (isUnit_natCast (A := R) 2).mul_right_eq_zero.mp (by
    rw [Nat.cast_ofNat]
    linear_combination hmul - (2 * (gegenbauer lam n).coeff j) * hsq)

/-- Rising-factorial formula for the `n`-th coefficient of `C_n^{(λ)}`:
`n ! * coeff (C_n^{(λ)}) n = 2 ^ n * (λ)_n`. -/
theorem factorial_mul_coeff_gegenbauer (lam : R) (n : ℕ) :
    (n.factorial : R) * (gegenbauer lam n).coeff n = 2 ^ n * (ascPochhammer R n).eval lam := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Nat.factorial_zero, Nat.cast_one, one_mul, gegenbauer_zero, coeff_one,
      ↓reduceIte, pow_zero, ascPochhammer_zero, eval_one]
  | one => simp only [Nat.factorial_one, Nat.cast_one, one_mul, gegenbauer_one, coeff_C_mul,
      coeff_X_one, mul_one, pow_one, ascPochhammer_one, eval_X]
  | more m _ ih2 =>
    have hrec := congrArg (fun p : R[X] => p.coeff (m + 2))
      (natCast_add_two_mul_gegenbauer_add_two lam m)
    have hcoeff0 : (gegenbauer lam m).coeff (m + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_gegenbauer_le lam m).trans_lt (by omega))
    rw [← C_eq_natCast, coeff_C_mul, coeff_sub, coeff_C_mul, mul_assoc (C _), coeff_C_mul,
      coeff_X_mul, hcoeff0, mul_zero, sub_zero] at hrec
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_comm ((m + 2 : ℕ) : R),
      mul_assoc ((m + 1).factorial : R), hrec, ← mul_assoc, mul_comm ((m + 1).factorial : R),
      mul_assoc (2 * ((m : R) + lam + 1)), ih2, ascPochhammer_succ_eval (m + 1), pow_succ']
    push_cast
    ring

private theorem coeff_gegenbauer_ne_zero {lam : R} {n : ℕ}
    (h : (ascPochhammer R n).eval lam ≠ 0) : (gegenbauer lam n).coeff n ≠ 0 := by
  intro hc
  have hfac := factorial_mul_coeff_gegenbauer lam n
  rw [hc, mul_zero] at hfac
  exact h (((isUnit_natCast (A := R) 2).pow n).mul_right_eq_zero.mp (by
    simpa only [Nat.cast_ofNat] using hfac.symm))

/-- Exact degree of `gegenbauer lam n` whenever `(λ)_n ≠ 0`. -/
theorem degree_gegenbauer {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    (gegenbauer lam n).degree = n :=
  (degree_gegenbauer_le lam n).antisymm (le_degree_of_ne_zero (coeff_gegenbauer_ne_zero h))

/-- Exact natural degree of `gegenbauer lam n` whenever `(λ)_n ≠ 0`. -/
theorem natDegree_gegenbauer {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    (gegenbauer lam n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_gegenbauer h)

/-- `gegenbauer lam n` is nonzero whenever `(λ)_n ≠ 0`. -/
theorem gegenbauer_ne_zero {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    gegenbauer lam n ≠ 0 :=
  fun h0 => coeff_gegenbauer_ne_zero h (by rw [h0, coeff_zero])

/-- Leading coefficient identity `n ! * leadingCoeff (C_n^{(λ)}) = 2 ^ n * (λ)_n` when
`(λ)_n ≠ 0`. -/
theorem factorial_mul_leadingCoeff_gegenbauer {lam : R} {n : ℕ}
    (h : (ascPochhammer R n).eval lam ≠ 0) :
    (n.factorial : R) * (gegenbauer lam n).leadingCoeff =
      2 ^ n * (ascPochhammer R n).eval lam := by
  rw [leadingCoeff, natDegree_gegenbauer h, factorial_mul_coeff_gegenbauer]

section Ordered

variable [PartialOrder R] [IsStrictOrderedRing R]

/-- For `0 < λ`, `gegenbauer lam n` has exact natural degree `n`. -/
theorem natDegree_gegenbauer_of_pos {lam : R} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauer lam n).natDegree = n :=
  natDegree_gegenbauer (ascPochhammer_pos n lam hlam).ne'

end Ordered

/-- Gegenbauer polynomials bundled as a `Polynomial.Sequence R` whenever `(λ)_n ≠ 0` for all
`n : ℕ`. -/
noncomputable def gegenbauerSequence (lam : R) (h : ∀ n : ℕ, (ascPochhammer R n).eval lam ≠ 0) :
    Polynomial.Sequence R where
  elems' := gegenbauer lam
  degree_eq' n := degree_gegenbauer (h n)

/-- Unfolding lemma for `gegenbauerSequence`. -/
@[simp]
theorem gegenbauerSequence_apply (lam : R) (h : ∀ n : ℕ, (ascPochhammer R n).eval lam ≠ 0)
    (n : ℕ) : gegenbauerSequence lam h n = gegenbauer lam n := by
  conv_lhs => unfold gegenbauerSequence

/-- Evaluation at `1` in factorial-cleared form: `n ! * C_n^{(λ)}(1) = (2 λ)_n`. -/
theorem factorial_mul_gegenbauer_eval_one (lam : R) (n : ℕ) :
    (n.factorial : R) * (gegenbauer lam n).eval 1 = (ascPochhammer R n).eval (2 * lam) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Nat.factorial_zero, Nat.cast_one, one_mul, gegenbauer_zero, eval_one,
      ascPochhammer_zero]
  | one => simp only [Nat.factorial_one, Nat.cast_one, one_mul, gegenbauer_one, eval_mul, eval_C,
      eval_X, mul_one, ascPochhammer_one]
  | more m ih1 ih2 =>
    have hrec := congrArg (Polynomial.eval (1 : R)) (natCast_add_two_mul_gegenbauer_add_two lam m)
    simp only [eval_mul, eval_natCast, eval_sub, eval_C, eval_X, mul_one] at hrec
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_comm ((m + 2 : ℕ) : R),
      mul_assoc ((m + 1).factorial : R), hrec, mul_sub]
    rw [← mul_assoc ((m + 1).factorial : R), mul_comm ((m + 1).factorial : R),
      mul_assoc (2 * ((m : R) + lam + 1)), ih2]
    rw [Nat.factorial_succ m, Nat.cast_mul]
    have hterm2 :
        ((m + 1 : ℕ) * m.factorial : R) * (((m : R) + 2 * lam) * (gegenbauer lam m).eval 1) =
          ((m + 1 : ℕ) : R) * ((m : R) + 2 * lam) * (ascPochhammer R m).eval (2 * lam) := by
      rw [← ih1]
      ring
    rw [hterm2, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    ring

/-- Odd Gegenbauer polynomials vanish at `0`: `C_{2 k + 1}^{(λ)}(0) = 0`. -/
@[simp]
theorem gegenbauer_eval_zero_odd (lam : R) (k : ℕ) :
    (gegenbauer lam (2 * k + 1)).eval 0 = 0 := by
  have h := gegenbauer_eval_neg lam 0 (2 * k + 1)
  rw [neg_zero, pow_add, pow_mul, pow_one] at h
  norm_num at h
  exact (isUnit_natCast (A := R) 2).mul_right_eq_zero.mp (by
    rw [Nat.cast_ofNat]
    linear_combination h)

/-- Evaluation of even Gegenbauer polynomials at `0` in factorial-cleared form:
`k ! * C_{2 k}^{(λ)}(0) = (-1) ^ k * (λ)_k`. -/
theorem factorial_mul_gegenbauer_eval_zero_even (lam : R) (k : ℕ) :
    (k.factorial : R) * (gegenbauer lam (2 * k)).eval 0 =
      (-1) ^ k * (ascPochhammer R k).eval lam := by
  induction k with
  | zero => simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, gegenbauer_zero,
      eval_one, pow_zero, ascPochhammer_zero]
  | succ k ih =>
    have hrec := congrArg (Polynomial.eval (0 : R))
      (natCast_add_two_mul_gegenbauer_add_two lam (2 * k))
    simp only [eval_mul, eval_natCast, eval_sub, eval_C, eval_X, mul_zero, zero_mul] at hrec
    have h2 : ((2 : ℕ) : R) * (((k + 1 : ℕ) : R) * (gegenbauer lam (2 * (k + 1))).eval 0 +
        ((k : R) + lam) * (gegenbauer lam (2 * k)).eval 0) = 0 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      push_cast at hrec ⊢
      linear_combination hrec
    have hk1 := (isUnit_natCast (A := R) 2).mul_right_eq_zero.mp h2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : R),
      mul_assoc (k.factorial : R), show ((k + 1 : ℕ) : R) *
        (gegenbauer lam (2 * (k + 1))).eval 0 = -(((k : R) + lam) * (gegenbauer lam (2 * k)).eval 0)
        from eq_neg_of_add_eq_zero_left hk1]
    have hlhs : (k.factorial : R) * -(((k : R) + lam) * (gegenbauer lam (2 * k)).eval 0) =
        -((k : R) + lam) * ((k.factorial : R) * (gegenbauer lam (2 * k)).eval 0) := by ring
    rw [hlhs, ih, ascPochhammer_succ_eval, pow_succ']
    ring

/-- Explicit coefficient formula in factorial-cleared form:
`k ! * j ! * coeff (C_{2 k + j}^{(λ)}) j = (-1) ^ k * 2 ^ j * (λ)_{k + j}`. -/
theorem factorial_mul_coeff_gegenbauer_two_mul_add (lam : R) :
    ∀ k j : ℕ,
      ((k.factorial * j.factorial : ℕ) : R) * (gegenbauer lam (2 * k + j)).coeff j =
        (-1) ^ k * 2 ^ j * (ascPochhammer R (k + j)).eval lam
  | 0, j => by
    simpa only [Nat.factorial_zero, one_mul, mul_zero, zero_add, pow_zero] using
      factorial_mul_coeff_gegenbauer lam j
  | k + 1, 0 => by
    simpa only [Nat.factorial_zero, mul_one, add_zero, coeff_zero_eq_eval_zero, pow_zero] using
      factorial_mul_gegenbauer_eval_zero_even lam (k + 1)
  | k + 1, j + 1 => by
    have hrec := congrArg (fun p : R[X] => p.coeff (j + 1))
      (natCast_add_two_mul_gegenbauer_add_two lam (2 * k + j + 1))
    rw [← C_eq_natCast, coeff_C_mul, coeff_sub, coeff_C_mul, mul_assoc (C _), coeff_C_mul,
      coeff_X_mul] at hrec
    have h1 := factorial_mul_coeff_gegenbauer_two_mul_add lam (k + 1) j
    have h2 := factorial_mul_coeff_gegenbauer_two_mul_add lam k (j + 1)
    rw [show 2 * (k + 1) + j = 2 * k + j + 2 by omega] at h1
    rw [show 2 * k + (j + 1) = 2 * k + j + 1 by omega] at h2
    have hmul := congrArg ((((k + 1).factorial * (j + 1).factorial : ℕ) : R) * ·) hrec
    have ha : (((k + 1).factorial * (j + 1).factorial : ℕ) : R) *
        (gegenbauer lam (2 * k + j + 1 + 1)).coeff j =
        ((j + 1 : ℕ) : R) * ((-1) ^ (k + 1) * 2 ^ j * (ascPochhammer R (k + 1 + j)).eval lam) := by
      rw [show 2 * k + j + 1 + 1 = 2 * k + j + 2 by omega, ← h1, Nat.cast_mul, Nat.cast_mul,
        Nat.factorial_succ j, Nat.cast_mul]
      ring
    have hb : (((k + 1).factorial * (j + 1).factorial : ℕ) : R) *
        (gegenbauer lam (2 * k + j + 1)).coeff (j + 1) =
        ((k + 1 : ℕ) : R) *
          ((-1) ^ k * 2 ^ (j + 1) * (ascPochhammer R (k + 1 + j)).eval lam) := by
      rw [show k + (j + 1) = k + 1 + j by omega] at h2
      rw [← h2, Nat.cast_mul, Nat.cast_mul, Nat.factorial_succ k, Nat.cast_mul]
      ring
    apply (isUnit_natCast (A := R) (2 * k + j + 3)).mul_left_cancel
    rw [show 2 * (k + 1) + (j + 1) = 2 * k + j + 1 + 2 by omega,
      show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega, ascPochhammer_succ_eval,
      pow_succ' (-1 : R) k, pow_succ' (2 : R) j]
    push_cast at hmul ha hb ⊢
    linear_combination hmul + 2 * ((k : R) * 2 + j + lam + 2) * ha -
      ((k : R) * 2 + j + 1 + 2 * lam) * hb

/-- Mixed parameter-shift identities connecting `C_n^{(λ)}` and `C^{(λ + 1)}`:
`(n + 1 + 2 λ) C_{n + 1}^{(λ)} = 2 λ (C_{n + 1}^{(λ + 1)} - X C_n^{(λ + 1)})` and
`(n + 2) C_{n + 2}^{(λ)} = 2 λ (X C_{n + 1}^{(λ + 1)} - C_n^{(λ + 1)})`. -/
private theorem gegenbauer_mixed_pair (lam : R) (n : ℕ) :
    C ((n + 1 : R) + 2 * lam) * gegenbauer lam (n + 1) =
        C (2 * lam) * (gegenbauer (lam + 1) (n + 1) - X * gegenbauer (lam + 1) n) ∧
      ((n + 2 : ℕ) : R[X]) * gegenbauer lam (n + 2) =
        C (2 * lam) * (X * gegenbauer (lam + 1) (n + 1) - gegenbauer (lam + 1) n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, zero_add, gegenbauer_one, gegenbauer_zero, mul_one, C_mul, C_add,
        C_1, C_ofNat]
      ring
    · rw [gegenbauer_two, gegenbauer_one, gegenbauer_zero]
      push_cast
      simp only [C_mul, C_add, C_1, C_ofNat]
      ring
  | succ n ih =>
    rcases ih with ⟨ihP, ihQ⟩
    have hP_succ : C ((n + 2 : R) + 2 * lam) * gegenbauer lam (n + 2) =
        C (2 * lam) * (gegenbauer (lam + 1) (n + 2) - X * gegenbauer (lam + 1) (n + 1)) := by
      apply (isUnit_natCast (A := R[X]) (n + 2)).mul_left_cancel
      have hrec := natCast_add_two_mul_gegenbauer_add_two (lam + 1) n
      push_cast at hrec ihQ ⊢
      simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at hrec ihQ ⊢
      linear_combination (C (n : R) + 2 + 2 * C lam) * ihQ - 2 * C lam * hrec
    have hQ_succ : ((n + 3 : ℕ) : R[X]) * gegenbauer lam (n + 3) =
        C (2 * lam) * (X * gegenbauer (lam + 1) (n + 2) - gegenbauer (lam + 1) (n + 1)) := by
      have hrec := natCast_add_two_mul_gegenbauer_add_two lam (n + 1)
      push_cast at hrec hP_succ ihP ihQ ⊢
      simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at hrec hP_succ ihP ihQ ⊢
      linear_combination hrec + X * (hP_succ + ihQ) - ihP
    have hcast : ((n + 1 : ℕ) : R) + 1 + 2 * lam = (n + 2 : R) + 2 * lam := by
      push_cast
      ring
    exact ⟨by rw [hcast]; exact hP_succ, hQ_succ⟩

/-- First mixed parameter-shift identity:
`(n + 1 + 2 λ) C_{n + 1}^{(λ)} = 2 λ (C_{n + 1}^{(λ + 1)} - X C_n^{(λ + 1)})`. -/
theorem gegenbauer_mixed_sub_X (lam : R) (n : ℕ) :
    C ((n + 1 : R) + 2 * lam) * gegenbauer lam (n + 1) =
      C (2 * lam) * (gegenbauer (lam + 1) (n + 1) - X * gegenbauer (lam + 1) n) :=
  (gegenbauer_mixed_pair lam n).1

/-- Second mixed parameter-shift identity:
`(n + 2) C_{n + 2}^{(λ)} = 2 λ (X C_{n + 1}^{(λ + 1)} - C_n^{(λ + 1)})`. -/
theorem gegenbauer_mixed_X_sub (lam : R) (n : ℕ) :
    ((n + 2 : ℕ) : R[X]) * gegenbauer lam (n + 2) =
      C (2 * lam) * (X * gegenbauer (lam + 1) (n + 1) - gegenbauer (lam + 1) n) :=
  (gegenbauer_mixed_pair lam n).2

/-- Difference-in-parameter identity:
`(n + 2 + λ) C_{n + 2}^{(λ)} = λ (C_{n + 2}^{(λ + 1)} - C_n^{(λ + 1)})`. -/
theorem gegenbauer_shift_param (lam : R) (n : ℕ) :
    C ((n + 2 : R) + lam) * gegenbauer lam (n + 2) =
      C lam * (gegenbauer (lam + 1) (n + 2) - gegenbauer (lam + 1) n) := by
  apply (isUnit_natCast (A := R[X]) 2).mul_left_cancel
  have h1 := gegenbauer_mixed_sub_X lam (n + 1)
  have h2 := gegenbauer_mixed_X_sub lam n
  push_cast at h1 h2 ⊢
  simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at h1 h2 ⊢
  linear_combination h1 + h2

/-- Derivative identity `(C_{n + 1}^{(λ)})' = 2 λ C_n^{(λ + 1)}`. -/
theorem derivative_gegenbauer_succ (lam : R) (n : ℕ) :
    derivative (gegenbauer lam (n + 1)) = C (2 * lam) * gegenbauer (lam + 1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [zero_add, gegenbauer_one, derivative_C_mul_X, gegenbauer_zero, mul_one]
  | one =>
    rw [gegenbauer_two, gegenbauer_one]
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero]
    simp only [C_mul, C_add, C_1, C_ofNat]
    ring
  | more m ih1 ih2 =>
    apply (isUnit_natCast (A := R[X]) (m + 3)).mul_left_cancel
    have hrec := congrArg derivative (natCast_add_two_mul_gegenbauer_add_two lam (m + 1))
    simp only [derivative_mul, derivative_natCast, zero_mul, zero_add, derivative_sub,
      derivative_C, derivative_X, mul_one] at hrec
    rw [show (m + 2 + 1 : ℕ) = m + 3 from rfl, show (m + 1 + 2 : ℕ) = m + 3 from rfl,
      show m + 1 + 1 = m + 2 from rfl] at hrec ⊢
    rw [hrec, ih1, ih2]
    have hrec1 := natCast_add_two_mul_gegenbauer_add_two (lam + 1) m
    have hshift := gegenbauer_shift_param lam m
    push_cast at hrec hrec1 hshift ⊢
    simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at hrec hrec1 hshift ⊢
    linear_combination 2 * hshift - 2 * C lam * hrec1

/-- Iterated derivative identity:
`derivative^[k] (C_{n + k}^{(λ)}) = 2 ^ k * (λ)_k * C_n^{(λ + k)}`. -/
theorem iterate_derivative_gegenbauer (lam : R) (k n : ℕ) :
    derivative^[k] (gegenbauer lam (n + k)) =
      C (2 ^ k * (ascPochhammer R k).eval lam) * gegenbauer (lam + k) n := by
  induction k generalizing lam with
  | zero => simp only [add_zero, Function.iterate_zero_apply, pow_zero, ascPochhammer_zero,
      eval_one, mul_one, C_1, one_mul, Nat.cast_zero]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, Function.iterate_succ_apply,
      derivative_gegenbauer_succ, iterate_derivative_C_mul, ih (lam + 1), ← mul_assoc, ← C_mul]
    have hlam : lam + 1 + (k : R) = lam + ((k + 1 : ℕ) : R) := by
      push_cast
      ring
    have hpoch : 2 * lam * (2 ^ k * (ascPochhammer R k).eval (lam + 1)) =
        2 ^ (k + 1) * (ascPochhammer R (k + 1)).eval lam := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        pow_succ']
      ring
    rw [hlam, hpoch]

/-- First-order differential-recurrence identity:
`X (C_{n + 1}^{(λ)})' - (C_n^{(λ)})' = (n + 1) C_{n + 1}^{(λ)}`. -/
theorem X_mul_derivative_gegenbauer_sub (lam : R) (n : ℕ) :
    X * derivative (gegenbauer lam (n + 1)) - derivative (gegenbauer lam n) =
      ((n + 1 : ℕ) : R[X]) * gegenbauer lam (n + 1) := by
  cases n with
  | zero =>
    simp only [zero_add, gegenbauer_one, derivative_C_mul_X, gegenbauer_zero, derivative_one,
      sub_zero, Nat.cast_one, one_mul]
    ring
  | succ m =>
    rw [derivative_gegenbauer_succ, derivative_gegenbauer_succ, mul_left_comm X, ← mul_sub]
    exact (gegenbauer_mixed_X_sub lam m).symm

/-- First-order differential identity:
`(1 - X ^ 2) (C_{n + 1}^{(λ)})' = (n + 2 λ) C_n^{(λ)} - (n + 1) X C_{n + 1}^{(λ)}`. -/
theorem one_sub_X_sq_mul_derivative_gegenbauer (lam : R) (n : ℕ) :
    (1 - X ^ 2) * derivative (gegenbauer lam (n + 1)) =
      C ((n : R) + 2 * lam) * gegenbauer lam n -
        ((n + 1 : ℕ) : R[X]) * X * gegenbauer lam (n + 1) := by
  cases n with
  | zero =>
    simp only [zero_add, Nat.cast_zero, gegenbauer_zero, gegenbauer_one, derivative_C_mul_X,
      Nat.cast_one, one_mul, mul_one]
    ring
  | succ m =>
    have hP := gegenbauer_mixed_sub_X lam m
    have hQ := gegenbauer_mixed_X_sub lam m
    rw [derivative_gegenbauer_succ]
    push_cast at hP hQ ⊢
    simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at hP hQ ⊢
    linear_combination X * hQ - hP

/-- Unregistered supporting algebraic identity (pending #17961, not a registered cited endpoint,
after the topic-level citations [AndrewsAskeyRoy1999] and [Szego1975]): second-order linear
differential equation for Gegenbauer polynomials,
`(1 - X ^ 2) C_n^{(λ)}'' - (2 λ + 1) X C_n^{(λ)}' + n (n + 2 λ) C_n^{(λ)} = 0`. -/
theorem gegenbauer_ode (lam : R) (n : ℕ) :
    (1 - X ^ 2) * derivative (derivative (gegenbauer lam n)) -
        C (2 * lam + 1) * X * derivative (gegenbauer lam n) +
        C ((n : R) * ((n : R) + 2 * lam)) * gegenbauer lam n = 0 := by
  cases n with
  | zero =>
    simp only [gegenbauer_zero, derivative_one, derivative_zero, mul_zero, sub_zero, Nat.cast_zero,
      zero_mul, C_0, add_zero]
  | succ m =>
    have hd := congrArg derivative (one_sub_X_sq_mul_derivative_gegenbauer lam m)
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, Nat.cast_ofNat,
      zero_sub, derivative_C, zero_mul, zero_add, derivative_natCast, derivative_X, mul_one] at hd
    have hsub := X_mul_derivative_gegenbauer_sub lam m
    push_cast at hd hsub ⊢
    simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at hd hsub ⊢
    linear_combination hd - (C (m : R) + 2 * C lam) * hsub

/-- Specialization at `λ = 1`: `C_n^{(1)} = U_n`, Chebyshev polynomial of the second kind. -/
theorem gegenbauer_one_eq_chebyshevU (n : ℕ) :
    gegenbauer (1 : R) n = Polynomial.Chebyshev.U R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [gegenbauer_zero, Nat.cast_zero, Polynomial.Chebyshev.U_zero]
  | one => simp only [gegenbauer_one, mul_one, C_ofNat, Nat.cast_one, Polynomial.Chebyshev.U_one]
  | more m ih1 ih2 =>
    apply (isUnit_natCast (A := R[X]) (m + 2)).mul_left_cancel
    rw [natCast_add_two_mul_gegenbauer_add_two, ih1, ih2]
    push_cast
    rw [Polynomial.Chebyshev.U_add_two]
    simp only [← C_eq_natCast, C_mul, C_add, C_1, C_ofNat]
    ring

private theorem two_pow_mul_factorial_mul_ascPochhammer_half (m : ℕ) :
    (2 : R) ^ (2 * m) * (m.factorial : R) *
        (ascPochhammer R m).eval (algebraMap ℚ R (1 / 2 : ℚ)) =
      ((2 * m).factorial : R) := by
  have hhalf : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [one_div, mul_comm]
    exact algebraMap_rat_inv_mul_natCast 2
  induction m with
  | zero => simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      ascPochhammer_zero, eval_one]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add,
      Nat.factorial_succ m, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
    push_cast
    linear_combination (2 * (m : R) + 2) * (2 * (m : R) + 1) * ih +
      (2 * (m : R) + 2) * (2 : R) ^ (2 * m) * (m.factorial : R) *
        (ascPochhammer R m).eval (algebraMap ℚ R (1 / 2 : ℚ)) * hhalf

/-- Unregistered supporting algebraic identity (pending #17961, not a registered cited endpoint,
after the topic-level citations [AndrewsAskeyRoy1999] and [Szego1975]): Rodrigues-form identity
at `λ = 1 / 2`, `2 ^ n * n ! * C_n^{(1 / 2)} = (d / dX)^n ((X ^ 2 - 1) ^ n)`. -/
theorem two_pow_mul_factorial_mul_gegenbauer_half (n : ℕ) :
    ((2 ^ n * n.factorial : ℕ) : R[X]) * gegenbauer (algebraMap ℚ R (1 / 2 : ℚ)) n =
      derivative^[n] ((X ^ 2 - 1 : R[X]) ^ n) := by
  have hpow : (X ^ 2 - 1 : R[X]) ^ n =
      ∑ i ∈ range (n + 1), C ((-1 : R) ^ (n - i) * (n.choose i : R)) * X ^ (2 * i) := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← C_1, ← C_neg, ← C_pow, ← C_eq_natCast]
    simp only [C_mul]
    ring
  rw [hpow, iterate_derivative_sum]
  ext j
  rw [← C_eq_natCast, coeff_C_mul, finsetSum_coeff]
  have hterm (i : ℕ) :
      (derivative^[n] (C ((-1 : R) ^ (n - i) * (n.choose i : R)) * X ^ (2 * i))).coeff j =
        if j + n = 2 * i then
          (-1 : R) ^ (n - i) * (n.choose i : R) * ((2 * i).descFactorial n : R)
        else 0 := by
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow]
    by_cases hjn : n ≤ 2 * i
    · simp only [show (j = 2 * i - n) ↔ (j + n = 2 * i) by omega]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show 2 * i < n by omega), Nat.cast_zero,
        mul_zero, ite_self, ite_self]
  simp_rw [hterm]
  by_cases hcond : j ≤ n ∧ Even (n - j)
  · obtain ⟨k, hk⟩ := hcond.2
    have hn : n = 2 * k + j := by omega
    rw [sum_eq_single_of_mem (k + j) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega), show n - (k + j) = k by omega]
      have : NeZero (k.factorial * j.factorial * (k + j).factorial) :=
        ⟨(Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos j))
          (Nat.factorial_pos (k + j))).ne'⟩
      apply (isUnit_natCast (A := R)
        (k.factorial * j.factorial * (k + j).factorial)).mul_left_cancel
      have hcoeff := factorial_mul_coeff_gegenbauer_two_mul_add (algebraMap ℚ R (1 / 2 : ℚ)) k j
      have hhalf := two_pow_mul_factorial_mul_ascPochhammer_half (R := R) (k + j)
      have hc := congrArg (Nat.cast (R := R)) (by
        simpa only [show n - (k + j) = k by omega] using
          Nat.choose_mul_factorial_mul_factorial (show k + j ≤ n by omega))
      have hd := congrArg (Nat.cast (R := R)) (by
        simpa only [show 2 * (k + j) - n = j by omega] using
          Nat.factorial_mul_descFactorial (show n ≤ 2 * (k + j) by omega))
      rw [← hn] at hcoeff
      conv_lhs at hhalf => rw [show 2 * (k + j) = n + j by omega, pow_add]
      push_cast at hcoeff hhalf hc hd ⊢
      linear_combination (2 : R) ^ n * (n.factorial : R) * ((k + j).factorial : R) * hcoeff +
        (-1 : R) ^ k * (n.factorial : R) * hhalf -
        (-1 : R) ^ k * ((2 * (k + j)).factorial : R) * hc -
        (-1 : R) ^ k * (n.choose (k + j) : R) * ((k + j).factorial : R) * (k.factorial : R) * hd
    · exact fun _ _ hi => ite_eq_right (by omega)
  · have hzero : (gegenbauer (algebraMap ℚ R (1 / 2 : ℚ)) n).coeff j = 0 := by
      by_cases hlt : n < j
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_gegenbauer_le _ n).trans_lt hlt)
      · exact coeff_gegenbauer_eq_zero_of_odd_sub
          (Nat.not_even_iff_odd.mp fun he => hcond ⟨Nat.le_of_not_lt hlt, he⟩)
    rw [hzero, mul_zero]
    refine (sum_eq_zero fun i hi => ite_eq_right fun hji => ?_).symm
    have := mem_range.mp hi
    exact hcond ⟨by omega, ⟨i - j, by omega⟩⟩

/-- Change of variables from `gegenbauer (1 / 2)` to `Polynomial.shiftedLegendre`. -/
theorem gegenbauer_half_comp_one_sub_two_mul_X (n : ℕ) :
    (gegenbauer (algebraMap ℚ R (1 / 2 : ℚ)) n).comp (1 - 2 * X) =
      (Polynomial.shiftedLegendre n).map (algebraMap ℤ R) := by
  have hcomp_deriv (k : ℕ) (p : R[X]) :
      (derivative^[k] p).comp (1 - 2 * X) * (-2 : R[X]) ^ k =
        derivative^[k] (p.comp (1 - 2 * X)) := by
    induction k generalizing p with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    | succ k ih =>
      have hc : derivative (p.comp (1 - 2 * X)) =
          C (-2 : R) * (derivative p).comp (1 - 2 * X) := by
        rw [derivative_comp, derivative_sub, derivative_one, derivative_mul, derivative_ofNat,
          zero_mul, zero_add, derivative_X, mul_one, zero_sub, C_neg, C_ofNat]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hc, iterate_derivative_C_mul,
        ← ih (derivative p), C_neg, C_ofNat]
      ring
  have hmul : ((4 ^ n * n.factorial : ℕ) : R[X]) *
      (gegenbauer (algebraMap ℚ R (1 / 2 : ℚ)) n).comp (1 - 2 * X) =
      ((4 ^ n * n.factorial : ℕ) : R[X]) *
        (Polynomial.shiftedLegendre n).map (algebraMap ℤ R) := by
    have hrod := congrArg (·.comp (1 - 2 * X))
      (two_pow_mul_factorial_mul_gegenbauer_half (R := R) n)
    rw [mul_comp, natCast_comp] at hrod
    have hpoly : ((X ^ 2 - 1 : R[X]) ^ n).comp (1 - 2 * X) =
        (-4 : R[X]) ^ n * (X ^ n * (1 - X) ^ n) := by
      rw [pow_comp, sub_comp, pow_comp, X_comp, one_comp, ← mul_pow, ← mul_pow]
      congr 1
      ring
    have hshifted := congrArg (Polynomial.map (algebraMap ℤ R))
      (Polynomial.factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map] at hshifted
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one] at hshifted
    have hfour : (-4 : R[X]) ^ n = C ((-4 : R) ^ n) := by rw [← C_ofNat, ← C_neg, ← C_pow]
    have h1 := congrArg ((-2 : R[X]) ^ n * ·) hrod
    rw [mul_left_comm ((-2 : R[X]) ^ n), mul_comm ((-2 : R[X]) ^ n) ((derivative^[n] _).comp _),
      hcomp_deriv, hpoly, hfour, iterate_derivative_C_mul, ← hshifted, ← hfour] at h1
    have hcancel := congrArg ((-1 : R[X]) ^ n * ·) h1
    have h4split : (4 : R[X]) ^ n = (2 : R[X]) ^ n * (2 : R[X]) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [mul_left_comm ((-1 : R[X]) ^ n), ← mul_assoc ((-1 : R[X]) ^ n),
      show (-1 : R[X]) ^ n * (-2 : R[X]) ^ n = (2 : R[X]) ^ n by rw [← mul_pow]; ring_nf,
      ← mul_assoc ((-1 : R[X]) ^ n),
      show (-1 : R[X]) ^ n * (-4 : R[X]) ^ n = (4 : R[X]) ^ n by rw [← mul_pow]; ring_nf]
      at hcancel
    push_cast at hcancel ⊢
    rw [h4split] at hcancel ⊢
    linear_combination hcancel
  have : NeZero (4 ^ n * n.factorial) :=
    ⟨(Nat.mul_pos (pow_pos (by decide : 0 < 4) n) (Nat.factorial_pos n)).ne'⟩
  exact (isUnit_natCast (A := R[X]) (4 ^ n * n.factorial)).mul_left_cancel hmul

/-- Connection with `Polynomial.shiftedLegendre` via `2 * X - 1`. -/
theorem gegenbauer_half_comp_two_mul_X_sub_one (n : ℕ) :
    (gegenbauer (algebraMap ℚ R (1 / 2 : ℚ)) n).comp (2 * X - 1) =
      (-1 : R[X]) ^ n * (Polynomial.shiftedLegendre n).map (algebraMap ℤ R) := by
  have h2 := congrArg (·.comp (2 * X - 1))
    (gegenbauer_comp_neg_X (algebraMap ℚ R (1 / 2 : ℚ)) n)
  rw [comp_assoc, neg_comp, X_comp, mul_comp, pow_comp, neg_comp, one_comp,
    show -(2 * X - 1 : R[X]) = 1 - 2 * X by ring, gegenbauer_half_comp_one_sub_two_mul_X] at h2
  have hmul := congrArg ((-1 : R[X]) ^ n * ·) h2
  rw [← mul_assoc, show (-1 : R[X]) ^ n * (-1 : R[X]) ^ n = 1 by rw [← mul_pow]; simp,
    one_mul] at hmul
  exact hmul.symm

/-- Inverse change of variables from `Polynomial.shiftedLegendre` to `gegenbauer (1 / 2)`. -/
theorem shiftedLegendre_map_comp_half_one_sub_X (n : ℕ) :
    ((Polynomial.shiftedLegendre n).map (algebraMap ℤ R)).comp
        (C (algebraMap ℚ R (1 / 2 : ℚ)) * (1 - X)) =
      gegenbauer (algebraMap ℚ R (1 / 2 : ℚ)) n := by
  have hhalf : (2 : R[X]) * C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
    rw [← C_ofNat, ← C_mul, one_div, mul_comm]
    simpa only [Nat.cast_ofNat, C_1] using congrArg C (algebraMap_rat_inv_mul_natCast (R := R) 2)
  rw [← gegenbauer_half_comp_one_sub_two_mul_X, comp_assoc, sub_comp, one_comp, mul_comp,
    ofNat_comp, show ((2 : ℕ) : R[X]) = 2 from Nat.cast_ofNat, X_comp, ← mul_assoc, hhalf,
    one_mul, sub_sub_cancel, comp_X]

end CommRingAlgebra

section FieldCharZero

variable {R : Type*} [Field R] [CharZero R]

/-- Coefficient of `X ^ n` in `C_n^{(λ)}` over a characteristic-zero field:
`coeff (C_n^{(λ)}) n = 2 ^ n * (λ)_n / n !`. -/
theorem coeff_gegenbauer_self (lam : R) (n : ℕ) :
    (gegenbauer lam n).coeff n = 2 ^ n * (ascPochhammer R n).eval lam / (n.factorial : R) := by
  have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact eq_div_of_mul_eq hfac ((mul_comm _ _).trans (factorial_mul_coeff_gegenbauer lam n))

/-- Exact leading coefficient of `C_n^{(λ)}` over a characteristic-zero field when `(λ)_n ≠ 0`. -/
theorem leadingCoeff_gegenbauer {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    (gegenbauer lam n).leadingCoeff = 2 ^ n * (ascPochhammer R n).eval lam / (n.factorial : R) := by
  rw [leadingCoeff, natDegree_gegenbauer h, coeff_gegenbauer_self]

/-- Evaluation at `1` over a characteristic-zero field: `C_n^{(λ)}(1) = (2 λ)_n / n !`. -/
theorem gegenbauer_eval_one (lam : R) (n : ℕ) :
    (gegenbauer lam n).eval 1 = (ascPochhammer R n).eval (2 * lam) / (n.factorial : R) := by
  have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact eq_div_of_mul_eq hfac ((mul_comm _ _).trans (factorial_mul_gegenbauer_eval_one lam n))

/-- Evaluation at `1` for `λ = (m + 1) / 2`: `C_n^{((m + 1) / 2)}(1) = choose (n + m) n`. -/
theorem gegenbauer_eval_one_nat_half (m n : ℕ) :
    (gegenbauer (((m + 1 : ℕ) : R) / 2) n).eval 1 = ((n + m).choose n : R) := by
  rw [gegenbauer_eval_one, mul_div_cancel₀ _ two_ne_zero,
    ascPochhammer_nat_eq_natCast_descFactorial, show m + 1 + n - 1 = n + m by omega,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Even Gegenbauer evaluation at `0`: `C_{2 k}^{(λ)}(0) = (-1) ^ k * (λ)_k / k !`. -/
theorem gegenbauer_eval_zero_even (lam : R) (k : ℕ) :
    (gegenbauer lam (2 * k)).eval 0 =
      (-1) ^ k * (ascPochhammer R k).eval lam / (k.factorial : R) := by
  have hfac : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact eq_div_of_mul_eq hfac ((mul_comm _ _).trans (factorial_mul_gegenbauer_eval_zero_even lam k))

/-- Explicit power-sum expansion of `C_n^{(λ)}` over a characteristic-zero field. -/
theorem gegenbauer_eq_sum (lam : R) (n : ℕ) :
    gegenbauer lam n =
      ∑ k ∈ range (n / 2 + 1),
        C ((-1 : R) ^ k * (ascPochhammer R (n - k)).eval lam /
            ((k.factorial : R) * ((n - 2 * k).factorial : R))) *
          (2 * X) ^ (n - 2 * k) := by
  ext r
  rw [finsetSum_coeff]
  have hterm (k : ℕ) : (C ((-1 : R) ^ k * (ascPochhammer R (n - k)).eval lam /
        ((k.factorial : R) * ((n - 2 * k).factorial : R))) * (2 * X) ^ (n - 2 * k)).coeff r =
      if r = n - 2 * k then (-1 : R) ^ k * 2 ^ (n - 2 * k) * (ascPochhammer R (n - k)).eval lam /
        ((k.factorial : R) * ((n - 2 * k).factorial : R)) else 0 := by
    rw [mul_pow, ← C_ofNat, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs <;> [ring; rfl]
  simp_rw [hterm]
  by_cases hcond : r ≤ n ∧ Even (n - r)
  · obtain ⟨k₀, hk₀⟩ := hcond.2
    rw [sum_eq_single k₀]
    · have hr_eq : r = n - 2 * k₀ := by omega
      have hfac := factorial_mul_coeff_gegenbauer_two_mul_add lam k₀ r
      rw [← show n = 2 * k₀ + r by omega] at hfac
      push_cast at hfac
      rw [ite_eq_left hr_eq, ← hr_eq, show n - k₀ = k₀ + r by omega]
      exact eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ((mul_comm _ _).trans hfac)
    · intro k hk _; have := mem_range.mp hk; exact ite_eq_right (by omega)
    · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
  · have hcond' : n < r ∨ Odd (n - r) := by_cases (fun hlt : n < r => Or.inl hlt)
      fun hlt => Or.inr (Nat.not_even_iff_odd.mp fun he => hcond ⟨Nat.le_of_not_lt hlt, he⟩)
    rcases hcond' with hlt | hodd
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_gegenbauer_le lam n).trans_lt hlt)]
      refine (sum_eq_zero fun k hk => ite_eq_right fun hr => ?_).symm
      have hk_lt := mem_range.mp hk
      exact hcond ⟨by omega, ⟨k, by omega⟩⟩
    · rw [coeff_gegenbauer_eq_zero_of_odd_sub hodd]
      refine (sum_eq_zero fun k hk => ite_eq_right fun hr => ?_).symm
      have hk_lt := mem_range.mp hk
      exact hcond ⟨by omega, ⟨k, by omega⟩⟩

/-- Monic normalization of the `n`-th Gegenbauer polynomial:
`monicGegenbauer lam n = (n ! / (2 ^ n * (λ)_n)) * C_n^{(λ)}`.
When `(λ)_n = 0` (e.g. `λ = 0` with `n ≥ 1`, or `λ = -k` with `n > k`), this returns `0` by
Lean's division-by-zero convention. -/
noncomputable def monicGegenbauer (lam : R) (n : ℕ) : R[X] :=
  C ((n.factorial : R) / (2 ^ n * (ascPochhammer R n).eval lam)) * gegenbauer lam n

/-- Unfolding lemma for `monicGegenbauer`. -/
theorem monicGegenbauer_def (lam : R) (n : ℕ) :
    monicGegenbauer lam n =
      C ((n.factorial : R) / (2 ^ n * (ascPochhammer R n).eval lam)) * gegenbauer lam n := by
  conv_lhs => unfold monicGegenbauer

/-- Base value of the monic Gegenbauer sequence: `monicGegenbauer lam 0 = 1`. -/
@[simp]
theorem monicGegenbauer_zero (lam : R) : monicGegenbauer lam 0 = 1 := by
  simp only [monicGegenbauer_def, Nat.factorial_zero, Nat.cast_one, pow_zero, ascPochhammer_zero,
    eval_one, mul_one, div_one, C_1, gegenbauer_zero]

/-- Linear term of the monic Gegenbauer sequence when `λ ≠ 0`: `monicGegenbauer lam 1 = X`. -/
@[simp]
theorem monicGegenbauer_one {lam : R} (hlam : lam ≠ 0) : monicGegenbauer lam 1 = X := by
  rw [monicGegenbauer_def, gegenbauer_one]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, ascPochhammer_one, eval_X, ← mul_assoc,
    ← C_mul]
  rw [mul_assoc (1 / (2 * lam)), one_div_mul_cancel (mul_ne_zero two_ne_zero hlam), C_1, one_mul]

/-- The monic off-diagonal recurrence coefficient
`jacobiBeta lam m = (m + 1) * (m + 2 λ) / (4 * (λ + m) * (λ + m + 1))`.
Defined without `[CharZero R]`; returns `0` by division by zero when `λ + m = 0`,
`λ + m + 1 = 0`, or `char R = 2` (where `4 = 0`). -/
def jacobiBeta (lam : R) (m : ℕ) : R :=
  ((m + 1 : R) * ((m : R) + 2 * lam)) / (4 * (lam + m) * (lam + m + 1))

omit [CharZero R] in
/-- Unfolding lemma for `jacobiBeta`. -/
theorem jacobiBeta_def (lam : R) (m : ℕ) :
    jacobiBeta lam m = ((m + 1 : R) * ((m : R) + 2 * lam)) / (4 * (lam + m) * (lam + m + 1)) := by
  conv_lhs => unfold jacobiBeta

omit [CharZero R] in
private theorem ascPochhammer_ne_zero_of_le {a : R} {k t : ℕ} (hk : k ≤ t)
    (ht : (ascPochhammer R t).eval a ≠ 0) : (ascPochhammer R k).eval a ≠ 0 := fun h =>
  ht ((ascPochhammer_eval_eq_zero_iff t a).mpr (by
    obtain ⟨i, hi, he⟩ := (ascPochhammer_eval_eq_zero_iff k a).mp h
    exact ⟨i, hi.trans_le hk, he⟩))

/-- Three-term recurrence for monic Gegenbauer polynomials when `(λ)_{m + 2} ≠ 0`:
`\tilde C_{m + 2}^{(λ)} = X \tilde C_{m + 1}^{(λ)} - jacobiBeta lam m * \tilde C_m^{(λ)}`. -/
theorem monicGegenbauer_add_two {lam : R} {m : ℕ}
    (h : (ascPochhammer R (m + 2)).eval lam ≠ 0) :
    monicGegenbauer lam (m + 2) =
      X * monicGegenbauer lam (m + 1) - C (jacobiBeta lam m) * monicGegenbauer lam m := by
  have hp1 : (ascPochhammer R (m + 1)).eval lam ≠ 0 :=
    ascPochhammer_ne_zero_of_le (Nat.le_succ (m + 1)) h
  have hm1 : lam + m ≠ 0 := fun h0 => hp1 (by rw [ascPochhammer_succ_eval, h0, mul_zero])
  have hm2 : lam + m + 1 ≠ 0 := fun h0 => h (by
    rw [ascPochhammer_succ_eval, show lam + ((m + 1 : ℕ) : R) = lam + m + 1 by push_cast; ring,
      h0, mul_zero])
  have hp1' : (ascPochhammer R (m + 2)).eval lam =
      (ascPochhammer R (m + 1)).eval lam * (lam + m + 1) := by
    rw [ascPochhammer_succ_eval]; push_cast; ring
  have hc1 : (((m + 1).factorial : R) / (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam)) *
      (2 * ((m : R) + lam + 1)) =
      ((m + 1).factorial : R) / (2 ^ (m + 1) * (ascPochhammer R (m + 1)).eval lam) := by
    rw [hp1', pow_succ']
    field_simp
    ring
  have hc2 : (((m + 1).factorial : R) / (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam)) *
      ((m : R) + 2 * lam) = jacobiBeta lam m *
        ((m.factorial : R) / (2 ^ m * (ascPochhammer R m).eval lam)) := by
    rw [jacobiBeta_def, hp1', ascPochhammer_succ_eval, Nat.factorial_succ, pow_add]
    push_cast
    field_simp
    ring
  have hrec := congrArg (C (((m + 1).factorial : R) /
    (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam)) * ·)
    (natCast_add_two_mul_gegenbauer_add_two lam m)
  rw [← mul_assoc, ← C_eq_natCast, ← C_mul, mul_sub, show ((m + 1).factorial : R) /
      (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam) * ((m + 2 : ℕ) : R) =
      ((m + 2).factorial : R) / (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam) by
    rw [Nat.factorial_succ (m + 1)]
    push_cast; ring] at hrec
  have hl1 : C (((m + 1).factorial : R) / (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam)) *
      (C (2 * ((m : R) + lam + 1)) * X * gegenbauer lam (m + 1)) = X *
      (C (((m + 1).factorial : R) / (2 ^ (m + 1) * (ascPochhammer R (m + 1)).eval lam)) *
        gegenbauer lam (m + 1)) := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, hc1]
    ring
  have hl2 : C (((m + 1).factorial : R) / (2 ^ (m + 2) * (ascPochhammer R (m + 2)).eval lam)) *
      (C ((m : R) + 2 * lam) * gegenbauer lam m) = C (jacobiBeta lam m) *
      (C ((m.factorial : R) / (2 ^ m * (ascPochhammer R m).eval lam)) * gegenbauer lam m) := by
    rw [← mul_assoc, ← C_mul, hc2, C_mul, mul_assoc]
  rw [monicGegenbauer_def, hrec, hl1, hl2, monicGegenbauer_def, monicGegenbauer_def]

/-- `monicGegenbauer lam n` is monic whenever `(λ)_n ≠ 0`. -/
theorem monic_monicGegenbauer {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    (monicGegenbauer lam n).Monic := by
  rw [Polynomial.Monic, monicGegenbauer_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_gegenbauer h]
  field_simp

/-- Natural degree of `monicGegenbauer lam n` when `(λ)_n ≠ 0`. -/
theorem natDegree_monicGegenbauer {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    (monicGegenbauer lam n).natDegree = n := by
  rw [monicGegenbauer_def]
  have hc : ((n.factorial : R) / (2 ^ n * (ascPochhammer R n).eval lam)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (mul_ne_zero (pow_ne_zero n two_ne_zero) h)
  rw [natDegree_C_mul hc, natDegree_gegenbauer h]

/-- Unregistered supporting algebraic identity (pending #17961, not a registered cited endpoint,
after the topic-level citations [AndrewsAskeyRoy1999] and [Szego1975]): polynomial
Christoffel–Darboux identity for Gegenbauer polynomials,
`2 (X - C y) ∑_{k ≤ t} (k ! (k + λ) / (2 λ)_k) C_k^{(λ)}(y) C_k^{(λ)}(X) =`
`((t + 1)! / (2 λ)_t) (C_t^{(λ)}(y) C_{t + 1}^{(λ)}(X) - C_{t + 1}^{(λ)}(y) C_t^{(λ)}(X))`. -/
theorem christoffel_darboux_poly {lam : R} {t : ℕ}
    (hlam : (ascPochhammer R t).eval (2 * lam) ≠ 0) (y : R) :
    2 * (X - C y) *
        ∑ k ∈ range (t + 1),
          C (((k.factorial : R) * ((k : R) + lam) / (ascPochhammer R k).eval (2 * lam)) *
            (gegenbauer lam k).eval y) * gegenbauer lam k =
      C (((t + 1).factorial : R) / (ascPochhammer R t).eval (2 * lam)) *
        (C ((gegenbauer lam t).eval y) * gegenbauer lam (t + 1) -
          C ((gegenbauer lam (t + 1)).eval y) * gegenbauer lam t) := by
  induction t with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, Nat.cast_zero, one_mul, ascPochhammer_zero, eval_one, div_one, gegenbauer_zero,
      mul_one, gegenbauer_one, eval_mul, eval_C, eval_X, C_1]
    simp only [C_mul, C_ofNat]
    ring
  | succ k ih =>
    have hk_ne : (ascPochhammer R k).eval (2 * lam) ≠ 0 :=
      ascPochhammer_ne_zero_of_le (Nat.le_succ k) hlam
    have hkt : (k : R) + 2 * lam ≠ 0 := by
      rw [ascPochhammer_succ_eval, add_comm] at hlam
      exact right_ne_zero_of_mul hlam
    rw [sum_range_succ, mul_add, ih hk_ne]
    have hrec_X := natCast_add_two_mul_gegenbauer_add_two lam k
    have hrec_y := congrArg (Polynomial.eval y) (natCast_add_two_mul_gegenbauer_add_two lam k)
    simp only [eval_mul, eval_natCast, eval_sub, eval_C, eval_X] at hrec_y
    have hy_poly := congrArg C (show 2 * ((k : R) + lam + 1) * y *
          (gegenbauer lam (k + 1)).eval y =
        ((k + 2 : ℕ) : R) * (gegenbauer lam (k + 2)).eval y +
          ((k : R) + 2 * lam) * (gegenbauer lam k).eval y by
      push_cast at hrec_y ⊢
      linear_combination -hrec_y)
    have hstep : C (2 * ((k + 1 : R) + lam)) * (X - C y) *
        (C ((gegenbauer lam (k + 1)).eval y) * gegenbauer lam (k + 1)) =
        ((k + 2 : ℕ) : R[X]) * (C ((gegenbauer lam (k + 1)).eval y) * gegenbauer lam (k + 2) -
            C ((gegenbauer lam (k + 2)).eval y) * gegenbauer lam (k + 1)) -
        ((k : R[X]) + 2 * C lam) * (C ((gegenbauer lam k).eval y) * gegenbauer lam (k + 1) -
            C ((gegenbauer lam (k + 1)).eval y) * gegenbauer lam k) := by
      push_cast at hrec_X hy_poly ⊢
      simp only [← C_eq_natCast, C_add, C_mul, C_1, C_ofNat] at hrec_X hy_poly ⊢
      linear_combination (C ((gegenbauer lam (k + 1)).eval y)) * (-hrec_X) -
        (gegenbauer lam (k + 1)) * hy_poly
    let c := ((k + 1).factorial : R) / (ascPochhammer R (k + 1)).eval (2 * lam)
    have hc1 := congrArg C (show c * ((k + 2 : ℕ) : R) =
        ((k + 2).factorial : R) / (ascPochhammer R (k + 1)).eval (2 * lam) by
      dsimp only [c]
      rw [Nat.factorial_succ (k + 1)]
      push_cast
      ring)
    have hc2 := congrArg C (show c * ((k : R) + 2 * lam) =
        ((k + 1).factorial : R) / (ascPochhammer R k).eval (2 * lam) by
      dsimp only [c]
      rw [ascPochhammer_succ_eval, add_comm (2 * lam) (k : R)]
      field_simp)
    have hsc := congrArg (C c * ·) hstep
    simp only [map_mul, map_add, map_natCast, map_ofNat] at hc1 hc2
    rw [mul_sub (C c), ← mul_assoc (C c) ((k + 2 : ℕ) : R[X]), hc1,
      ← mul_assoc (C c) ((k : R[X]) + 2 * C lam), hc2] at hsc
    rw [show ((k + 1).factorial : R) * (((k + 1 : ℕ) : R) + lam) /
        (ascPochhammer R (k + 1)).eval (2 * lam) = c * ((k : R) + 1 + lam) by
      dsimp only [c]
      push_cast
      ring]
    simp only [C_mul, C_add, C_ofNat, C_1] at hsc ⊢
    linear_combination hsc

/-- Unregistered supporting algebraic identity (pending #17961, not a registered cited endpoint,
after the topic-level citations [AndrewsAskeyRoy1999] and [Szego1975]): Christoffel–Darboux
identity for Gegenbauer polynomials over any characteristic-zero field `R`. -/
theorem christoffel_darboux {lam : R} {t : ℕ}
    (hlam : (ascPochhammer R t).eval (2 * lam) ≠ 0) (x y : R) :
    2 * (x - y) *
        ∑ k ∈ range (t + 1),
          ((k.factorial : R) * ((k : R) + lam) / (ascPochhammer R k).eval (2 * lam)) *
            (gegenbauer lam k).eval x * (gegenbauer lam k).eval y =
      ((t + 1).factorial : R) / (ascPochhammer R t).eval (2 * lam) *
        ((gegenbauer lam (t + 1)).eval x * (gegenbauer lam t).eval y -
          (gegenbauer lam t).eval x * (gegenbauer lam (t + 1)).eval y) := by
  have h := congrArg (Polynomial.eval x) (christoffel_darboux_poly hlam y)
  simp only [eval_mul, eval_ofNat, eval_sub, eval_X, eval_C, eval_finsetSum] at h
  rw [mul_sum] at h ⊢
  calc
    _ = ∑ k ∈ range (t + 1), 2 * (x - y) *
        (((k.factorial : R) * ((k : R) + lam) / (ascPochhammer R k).eval (2 * lam)) *
          (gegenbauer lam k).eval y * (gegenbauer lam k).eval x) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; ring

/-- Unregistered supporting algebraic identity (pending #17961, not a registered cited endpoint,
after the topic-level citations [AndrewsAskeyRoy1999] and [Szego1975]): confluent
Christoffel–Darboux identity for Gegenbauer polynomials,
`2 ∑_{k ≤ t} (k ! (k + λ) / (2 λ)_k) (C_k^{(λ)}(x))^2 =`
`((t + 1)! / (2 λ)_t) ((C_{t + 1}^{(λ)})'(x) C_t^{(λ)}(x) - (C_t^{(λ)})'(x) C_{t + 1}^{(λ)}(x))`. -/
theorem christoffel_darboux_confluent {lam : R} {t : ℕ}
    (hlam : (ascPochhammer R t).eval (2 * lam) ≠ 0) (x : R) :
    2 * ∑ k ∈ range (t + 1),
        ((k.factorial : R) * ((k : R) + lam) / (ascPochhammer R k).eval (2 * lam)) *
          ((gegenbauer lam k).eval x) ^ 2 =
      ((t + 1).factorial : R) / (ascPochhammer R t).eval (2 * lam) *
        ((derivative (gegenbauer lam (t + 1))).eval x * (gegenbauer lam t).eval x -
          (derivative (gegenbauer lam t)).eval x * (gegenbauer lam (t + 1)).eval x) := by
  have hd := congrArg (fun p : R[X] => (derivative p).eval x) (christoffel_darboux_poly hlam x)
  simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one, eval_add, eval_mul, eval_ofNat, eval_sub, eval_X, eval_C,
    eval_finsetSum, sub_self, mul_zero, add_zero] at hd
  rw [mul_sum] at hd ⊢
  calc
    _ = ∑ i ∈ range (t + 1),
        2 * ((i.factorial : R) * ((i : R) + lam) / (ascPochhammer R i).eval (2 * lam) *
          (gegenbauer lam i).eval x * (gegenbauer lam i).eval x) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hd]; ring

/-- Leading `n × n` tridiagonal Jacobi matrix of `monicGegenbauer lam`
(with `0` diagonal, `1` superdiagonal, and `jacobiBeta lam` subdiagonal). -/
def jacobiMatrix (lam : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  tridiagonal (fun _ => 1) 0 (jacobiBeta lam) n

omit [CharZero R] in
/-- Entrywise specification of `jacobiMatrix`. -/
theorem jacobiMatrix_apply (lam : R) (n : ℕ) (i j : Fin n) :
    jacobiMatrix lam n i j =
      if i.val = j.val then 0
      else if i.val + 1 = j.val then 1
      else if j.val + 1 = i.val then jacobiBeta lam j.val
      else 0 := by
  conv_lhs => unfold jacobiMatrix
  exact tridiagonal_apply _ _ _ _ _ _

/-- Characteristic polynomial of any zero-diagonal tridiagonal realization `tridiagonal a 0 c n`
satisfying `a m * c m = jacobiBeta lam m` for `m + 1 < n`. -/
theorem charpoly_tridiagonal_eq_monicGegenbauer {lam : R} {a c : ℕ → R} {n : ℕ}
    (h : (ascPochhammer R n).eval lam ≠ 0)
    (hac : ∀ m : ℕ, m + 1 < n → a m * c m = jacobiBeta lam m) :
    (tridiagonal a 0 c n).charpoly = monicGegenbauer lam n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [monicGegenbauer_zero]
    exact Matrix.charpoly_isEmpty
  | one =>
    rw [charpoly_tridiagonal_one, Pi.zero_apply, C_0, sub_zero,
      monicGegenbauer_one (by simpa using h)]
  | more m ih1 ih2 =>
    rw [charpoly_tridiagonal_add_two, Pi.zero_apply, C_0, sub_zero, hac m (by omega),
      ih1 (ascPochhammer_ne_zero_of_le (by omega) h) (fun k hk => hac k (by omega)),
      ih2 (ascPochhammer_ne_zero_of_le (Nat.le_succ _) h) (fun k hk => hac k (by omega)),
      monicGegenbauer_add_two h]

/-- Characteristic polynomial of `jacobiMatrix lam n` when `(λ)_n ≠ 0`. -/
theorem charpoly_jacobiMatrix {lam : R} {n : ℕ} (h : (ascPochhammer R n).eval lam ≠ 0) :
    (jacobiMatrix lam n).charpoly = monicGegenbauer lam n :=
  charpoly_tridiagonal_eq_monicGegenbauer h fun _ _ => one_mul _

/-- Action of `jacobiMatrix lam n` on `(monicGegenbauer lam i).eval x`. -/
theorem jacobiMatrix_mulVec_monicGegenbauer {lam : R} {n : ℕ}
    (h : (ascPochhammer R n).eval lam ≠ 0) (x : R) (i : Fin n) :
    (jacobiMatrix lam n).mulVec (fun j => (monicGegenbauer lam j.val).eval x) i =
      x * (monicGegenbauer lam i.val).eval x -
        (if i.val + 1 = n then (monicGegenbauer lam n).eval x else 0) := by
  change (tridiagonal (fun _ => 1) 0 (jacobiBeta lam) n).mulVec
      (fun j => (monicGegenbauer lam j.val).eval x) i = _
  rw [tridiagonal_mulVec (u := fun k => (monicGegenbauer lam k).eval x),
    Pi.zero_apply, zero_mul, zero_add]
  cases hi : i.val with
  | zero =>
    have hlam : lam ≠ 0 := by simpa using ascPochhammer_ne_zero_of_le (show 1 ≤ n by omega) h
    rw [ite_eq_right (lt_irrefl 0), add_zero, monicGegenbauer_zero, eval_one, mul_one]
    by_cases h1n : 1 < n
    · rw [ite_eq_left h1n, ite_eq_right (by omega : ¬(0 + 1 = n)), monicGegenbauer_one hlam,
        eval_X, one_mul, sub_zero]
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [ite_eq_right (lt_irrefl 1), monicGegenbauer_one hlam, eval_X]
      simp
  | succ m =>
    have hrec := congrArg (Polynomial.eval x)
      (monicGegenbauer_add_two (ascPochhammer_ne_zero_of_le (by omega : m + 2 ≤ n) h))
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hrec
    rw [ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel]
    by_cases hlt : m + 1 + 1 < n
    · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬(m + 1 + 1 = n)), one_mul, sub_zero]
      linear_combination hrec
    · have hmn : m + 1 + 1 = n := by omega
      rw [ite_eq_right hlt, ite_eq_left hmn, show n = m + 2 by omega, zero_add]
      linear_combination hrec

/-- A root `x` of `C_n^{(λ)}` satisfies the eigenvector equation for `jacobiMatrix lam n` with
eigenvalue `x`. -/
theorem jacobiMatrix_mulVec_of_eval_eq_zero {lam x : R} {n : ℕ}
    (h : (ascPochhammer R n).eval lam ≠ 0) (hx : (gegenbauer lam n).eval x = 0) :
    (jacobiMatrix lam n).mulVec (fun j => (monicGegenbauer lam j.val).eval x) =
      x • (fun j => (monicGegenbauer lam j.val).eval x) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, jacobiMatrix_mulVec_monicGegenbauer h x i]
  simp [monicGegenbauer_def, hx]

omit [CharZero R] in
/-- Diagonal intertwining `D * tridiagonal s 0 s n = jacobiMatrix lam n * D` when
`s m ^ 2 = jacobiBeta lam m`, with `D = diagonal (fun i => ∏ j ∈ range i.val, s j)`. -/
theorem diagonal_mul_tridiagonal_jacobiMatrix {lam : R} {s : ℕ → R} {n : ℕ}
    (hs : ∀ m : ℕ, m + 1 < n → s m ^ 2 = jacobiBeta lam m) :
    Matrix.diagonal (fun i : Fin n => ∏ j ∈ range i.val, s j) * tridiagonal s 0 s n =
      jacobiMatrix lam n * Matrix.diagonal (fun i : Fin n => ∏ j ∈ range i.val, s j) := by
  have h1 := diagonal_mul_tridiagonal (fun _ : ℕ => (1 : R)) 0 s s n
  simp only [mul_one] at h1
  rw [h1]
  refine congrArg (· * Matrix.diagonal (fun i : Fin n => ∏ j ∈ range i.val, s j)) ?_
  refine tridiagonal_congr (fun _ _ => rfl) (fun _ _ => rfl) fun m hm => ?_
  rw [← sq]
  exact hs m hm

end FieldCharZero

section OrderedField

variable {R : Type*} [Field R] [PartialOrder R] [IsStrictOrderedRing R]

/-- For `0 < λ`, `gegenbauer lam n` has leading coefficient `2 ^ n * (λ)_n / n !`. -/
theorem leadingCoeff_gegenbauer_of_pos {lam : R} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauer lam n).leadingCoeff = 2 ^ n * (ascPochhammer R n).eval lam / (n.factorial : R) :=
  leadingCoeff_gegenbauer (ascPochhammer_pos n lam hlam).ne'

/-- For `0 < lam`, `4 * jacobiBeta lam m = 1 - lam * (lam - 1) / ((lam + m) * (lam + m + 1))`. -/
theorem four_mul_jacobiBeta {lam : R} (hlam : 0 < lam) (m : ℕ) :
    4 * jacobiBeta lam m = 1 - lam * (lam - 1) / ((lam + m) * (lam + m + 1)) := by
  rw [jacobiBeta_def]
  have hm : (0 : R) ≤ m := Nat.cast_nonneg m
  have h1 : lam + (m : R) ≠ 0 := (add_pos_of_pos_of_nonneg hlam hm).ne'
  have h2 : lam + (m : R) + 1 ≠ 0 := (add_pos (add_pos_of_pos_of_nonneg hlam hm) one_pos).ne'
  field_simp
  ring

end OrderedField

section LinearOrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem jacobiBeta_denom_pos {lam : R} (hlam : 0 < lam) (a : ℕ) :
    0 < (lam + (a : R)) * (lam + (a : R) + 1) :=
  mul_pos (add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg a))
    (add_pos (add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg a)) one_pos)

private theorem jacobiBeta_denom_mono {lam : R} (hlam : 0 < lam) {a b : ℕ} (hab : a ≤ b) :
    (lam + (a : R)) * (lam + (a : R) + 1) ≤ (lam + (b : R)) * (lam + (b : R) + 1) := by
  have habR : (a : R) ≤ (b : R) := Nat.cast_le.mpr hab
  have ha0 : 0 < lam + (a : R) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg a)
  have hb0 : 0 < lam + (b : R) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg b)
  exact mul_le_mul (add_le_add le_rfl habR) (add_le_add (add_le_add le_rfl habR) le_rfl)
    (add_pos ha0 one_pos).le hb0.le

/-- For `1 ≤ lam`, `m ↦ jacobiBeta lam m` is monotone increasing. -/
theorem jacobiBeta_mono {lam : R} (hlam : 1 ≤ lam) : Monotone (jacobiBeta lam) := by
  intro a b hab
  have hpos : 0 < lam := lt_of_lt_of_le one_pos hlam
  have hnum : 0 ≤ lam * (lam - 1) := mul_nonneg hpos.le (sub_nonneg.mpr hlam)
  have hdiv : lam * (lam - 1) / ((lam + (b : R)) * (lam + (b : R) + 1)) ≤
      lam * (lam - 1) / ((lam + (a : R)) * (lam + (a : R) + 1)) :=
    div_le_div_of_nonneg_left hnum (jacobiBeta_denom_pos hpos a) (jacobiBeta_denom_mono hpos hab)
  have h4 : 4 * jacobiBeta lam a ≤ 4 * jacobiBeta lam b := by
    rw [four_mul_jacobiBeta hpos a, four_mul_jacobiBeta hpos b]
    exact sub_le_sub_left hdiv 1
  exact le_of_mul_le_mul_left h4 (by norm_num : (0 : R) < 4)

/-- For `0 < lam ≤ 1`, `m ↦ jacobiBeta lam m` is antitone. -/
theorem jacobiBeta_anti {lam : R} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Antitone (jacobiBeta lam) := by
  intro a b hab
  have hnum : lam * (lam - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam0.le (sub_nonpos.mpr hlam1)
  have hdiv : lam * (lam - 1) / ((lam + (a : R)) * (lam + (a : R) + 1)) ≤
      lam * (lam - 1) / ((lam + (b : R)) * (lam + (b : R) + 1)) := by
    simp_rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left
      (inv_anti₀ (jacobiBeta_denom_pos hlam0 a) (jacobiBeta_denom_mono hlam0 hab)) hnum
  have h4 : 4 * jacobiBeta lam b ≤ 4 * jacobiBeta lam a := by
    rw [four_mul_jacobiBeta hlam0 b, four_mul_jacobiBeta hlam0 a]
    exact sub_le_sub_left hdiv 1
  exact le_of_mul_le_mul_left h4 (by norm_num : (0 : R) < 4)

end LinearOrderedField

-- Boundary checks: explicit `λ = 3` quadratic and degenerate `λ = -1` / `λ = 0` witnesses.
private example : gegenbauer (3 : ℚ) 2 = C 24 * X ^ 2 - C 3 := by
  rw [gegenbauer_two]
  norm_num

private example : gegenbauer (-1 : ℚ) 2 = 1 ∧ (ascPochhammer ℚ 2).eval (-1 : ℚ) = 0 := by
  constructor
  · rw [gegenbauer_two]
    norm_num
  · rw [ascPochhammer_succ_eval, ascPochhammer_one]
    norm_num

private example : monicGegenbauer (0 : ℚ) 2 = 0 ∧ jacobiBeta (0 : ℚ) 0 = 0 := by
  simp [monicGegenbauer_def, jacobiBeta_def]

end Cslib.ForMathlib.Polynomial.Gegenbauer
