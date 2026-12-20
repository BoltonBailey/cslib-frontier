/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.SudanInterpolant
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount

/-!
# Reed–Solomon list decoding with a hint

List decoding a Reed–Solomon codeword from a small fraction of agreements returns several
candidate polynomials. In local list decoding of Reed–Muller codes [SudanTrevisanVadhan2001] the
right candidate is singled out by its value `a = P(τ)` at one further point, supplied as advice.
This module computes the value `P(0)` of that candidate from the received word, `τ` and `a`
alone, with linear algebra and Newton iteration, and no root finding or factoring.

Let `Q` be the Sudan interpolant of least `Y`-degree of the received word
(`Cslib.Code.Sudan.interpolant`). If `P` has degree at most `d` and more than `D` agreements, then
`Q = (Y - P) * S` with `S(X, P(X)) ≠ 0` of degree at most `D - d`
(`Cslib.Code.Sudan.exists_eq_mul_eval_ne_zero`), so for all but `D - d` points `τ` the root `P` is
simple at `(τ, P(τ))`: `∂Q/∂Y (τ, P(τ)) = S(τ, P(τ)) ≠ 0`. Then the Taylor coefficients of `P` at
`τ` are determined one at a time by Newton's (Hensel's) rule: if `A` has degree less than
`k ≤ d` and agrees with `P(X + τ)` below degree `k`, then the coefficient of `X ^ k` in
`P(X + τ)` is `-[X ^ k] Q(X + τ, A(X)) / ∂Q/∂Y (τ, a)` (`Cslib.Code.henselCoeff_eq`). The
coefficient `[X ^ k] Q(X + τ, A(X))` is a fixed linear combination of the values
`Q(s + τ, A(s))` for `s ∈ F` (`Cslib.Code.sum_coeffWeight_mul_eval`), because this polynomial has
degree at most `D < |F|`. So the whole computation `Cslib.Code.hintDecode` is an arithmetic
computation on the received word, the hint and fixed constants, with no other branching than the
tests for zero in the elimination; the decoded value is correct for all but `D - d` of the hint
points (`Cslib.Code.card_hintDecode_ne_le`).

## Main definitions

* `Cslib.Code.coeffWeight`: the weights extracting a coefficient from the values on all of `F`.
* `Cslib.Code.henselCoeff`: the coefficient chosen by one Newton step.
* `Cslib.Code.henselTrunc`: the Newton iteration from a hint.
* `Cslib.Code.henselSeq`: the coefficients chosen by the Newton iteration.
* `Cslib.Code.henselValue`: the value at `0` of the lifted root.
* `Cslib.Code.hintDecode`: Sudan decoding with a hint.

## Main results

* `Cslib.Code.sum_coeffWeight_mul_eval`: coefficients from values.
* `Cslib.Code.henselValue_eq`: Newton iteration recovers a simple root of degree at most `d`.
* `Cslib.Code.card_hintDecode_ne_le`: decoding with a hint is correct at all but `D - d` hint
  points.

## References

* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
-/

@[expose] public section

namespace Cslib.Code

open Finset Polynomial
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Coefficients from values -/

/-- The weights extracting the coefficient of `X ^ k` from the values at all points of `F`: the
coefficients of the Lagrange basis polynomials of `F`. -/
noncomputable def coeffWeight (k : ℕ) (s : F) : F :=
  (Lagrange.basis (univ : Finset F) id s).coeff k

/-- **Coefficients from values.** A polynomial of degree less than `|F|` has coefficient
`∑ s, coeffWeight k s * R(s)` at `X ^ k`. -/
theorem sum_coeffWeight_mul_eval {R : F[X]} (hR : R.natDegree < Fintype.card F) (k : ℕ) :
    ∑ s, coeffWeight k s * R.eval s = R.coeff k := by
  have hdeg : R.degree < #(univ : Finset F) :=
    degree_le_natDegree.trans_lt (by simpa only [card_univ] using Nat.cast_lt.2 hR)
  conv_rhs => rw [Lagrange.eq_interpolate (s := univ) (v := id) (Set.injOn_id _) hdeg]
  simp [Lagrange.interpolate_apply, coeffWeight, mul_comm]

/-! ### Newton iteration -/

/-- The polynomial `Q(X + τ, A(X))`. -/
private noncomputable abbrev shiftEval (Q : F[X][Y]) (τ : F) (A : F[X]) : F[X] :=
  (Q.map (taylorAlgHom τ : F[X] →+* F[X])).eval A

omit [Fintype F] [DecidableEq F] in
/-- The value of `Q(X + τ, A(X))` at `s` is `Q(s + τ, A(s))`. -/
private theorem eval_shiftEval (Q : F[X][Y]) (τ : F) (A : F[X]) (s : F) :
    (shiftEval Q τ A).eval s = Q.evalEval (s + τ) (A.eval s) := by
  rw [shiftEval, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom,
    show (evalRingHom s).comp (taylorAlgHom τ : F[X] →+* F[X]) = evalRingHom (s + τ) from
      RingHom.ext fun p => by simp [taylor_eval], ← eval₂_evalRingHom]

/-- The coefficient chosen by one Newton step: `-[X ^ k] Q(X + τ, A(X)) / λ`, computed from the
values of `Q(X + τ, A(X))` on `F`. -/
noncomputable def henselCoeff (Q : F[X][Y]) (τ lam : F) (A : F[X]) (k : ℕ) : F :=
  -(∑ s, coeffWeight k s * Q.evalEval (s + τ) (A.eval s)) / lam

/-- **Newton iteration from a hint.** Starting from the constant `a`, the step to `k + 1` adds the
monomial `henselCoeff Q τ lam A (k + 1) * X ^ (k + 1)`. -/
noncomputable def henselTrunc (Q : F[X][Y]) (τ a lam : F) : ℕ → F[X]
  | 0 => C a
  | k + 1 => henselTrunc Q τ a lam k +
      C (henselCoeff Q τ lam (henselTrunc Q τ a lam k) (k + 1)) * X ^ (k + 1)

/-- The coefficients chosen by the Newton iteration: `a` and then the successive steps. -/
noncomputable def henselSeq (Q : F[X][Y]) (τ a lam : F) : ℕ → F
  | 0 => a
  | k + 1 => henselCoeff Q τ lam (henselTrunc Q τ a lam k) (k + 1)

/-- The iterate to degree `k` is the polynomial with the first `k + 1` chosen coefficients. -/
theorem henselTrunc_eq_sum (Q : F[X][Y]) (τ a lam : F) (k : ℕ) :
    henselTrunc Q τ a lam k = ∑ i ∈ range (k + 1), C (henselSeq Q τ a lam i) * X ^ i := by
  induction k with
  | zero => simp [henselTrunc, henselSeq]
  | succ k ih => exact (congrArg (· + _) ih).trans (sum_range_succ _ _).symm

/-- The value at `s` of the iterate to degree `k`. -/
theorem eval_henselTrunc (Q : F[X][Y]) (τ a lam : F) (k : ℕ) (s : F) :
    (henselTrunc Q τ a lam k).eval s = ∑ i ∈ range (k + 1), henselSeq Q τ a lam i * s ^ i := by
  simp [henselTrunc_eq_sum, eval_finsetSum]

/-- The value at `0` of the root lifted from the hint `a` at `τ`, to degree `d`. -/
noncomputable def henselValue (Q : F[X][Y]) (τ a : F) (d : ℕ) : F :=
  (henselTrunc Q τ a ((derivative Q).evalEval τ a) d).eval (-τ)

omit [Fintype F] [DecidableEq F] in
/-- Substituting a polynomial of degree at most `d` into `Q(X + τ, Y)` gives degree at most `D`
when `Q` has `(1, d)`-weighted degree at most `D`. -/
private theorem natDegree_shiftEval_le {d D : ℕ} {Q : F[X][Y]}
    (hQ : Sudan.WeightedDegreeLE d D Q) (τ : F) {A : F[X]}
    (hA : A.natDegree ≤ d) : (shiftEval Q τ A).natDegree ≤ D :=
  Sudan.WeightedDegreeLE.natDegree_eval_le (fun a b hab => by
    have := hQ _ b (leadingCoeff_ne_zero.2 fun h => hab (by simp [coeff_map, h]))
    have := (le_natDegree_of_ne_zero (coeff_map (taylorAlgHom τ : F[X] →+* F[X]) b ▸ hab)).trans_eq
      (natDegree_taylor (r := τ) (p := Q.coeff b))
    omega) hA

/-- **One Newton step.** Let `Q(X, P(X)) = 0` with `P` of degree at most `d`, let `Q` have
`(1, d)`-weighted degree at most `D < |F|`, and let `λ = ∂Q/∂Y (τ, P(τ)) ≠ 0`. If `A` has
degree at most `k < d` and agrees with `P(X + τ)` below degree `k + 1`, then the Newton step
returns the coefficient of `X ^ (k + 1)` in `P(X + τ)`. -/
theorem henselCoeff_eq {d D : ℕ} {Q : F[X][Y]}
    (hQ : Sudan.WeightedDegreeLE d D Q) (hD : D < Fintype.card F)
    {P : F[X]} (hQP : Q.eval P = 0) {τ : F}
    (hlam : (derivative Q).evalEval τ (P.eval τ) ≠ 0) {A : F[X]} {k : ℕ} (hk : k < d)
    (hA : A.natDegree ≤ k) (hAP : ∀ i ≤ k, A.coeff i = (taylor τ P).coeff i) :
    henselCoeff Q τ ((derivative Q).evalEval τ (P.eval τ)) A (k + 1) =
      (taylor τ P).coeff (k + 1) := by
  set G := Q.map (taylorAlgHom τ : F[X] →+* F[X])
  obtain ⟨R, hR⟩ : X ^ (k + 1) ∣ taylor τ P - A :=
    X_pow_dvd_iff.2 fun i hi => by rw [coeff_sub, hAP i (by omega), sub_self]
  have hPA : taylor τ P = A + X ^ (k + 1) * R := eq_add_of_sub_eq' hR
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add G A (X ^ (k + 1) * R)
  have hcoeff := congrArg (·.coeff (k + 1)) (hc.trans (hPA ▸ (eval_map _ _).trans
    ((eval₂_hom (taylorAlgHom τ : F[X] →+* F[X]) P).trans (by rw [hQP, map_zero]))))
  have hR0 : R.coeff 0 = (taylor τ P).coeff (k + 1) := by
    simpa [coeff_X_pow_mul', coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k + 1)] using
      (congrArg (·.coeff (k + 1)) hPA).symm
  rw [coeff_add, coeff_add, coeff_zero,
    show c * (X ^ (k + 1) * R) ^ 2 = X ^ (2 * (k + 1)) * (c * R ^ 2) by ring,
    mul_left_comm (G.derivative.eval A), coeff_X_pow_mul', coeff_X_pow_mul',
    ite_eq_right (by omega), ite_eq_left le_rfl, Nat.sub_self, zero_add, mul_coeff_zero,
    coeff_zero_eq_eval_zero, derivative_map, eval_shiftEval, zero_add,
    ← coeff_zero_eq_eval_zero, hAP 0 (Nat.zero_le _), taylor_coeff_zero, hR0,
    ← sum_coeffWeight_mul_eval ((natDegree_shiftEval_le hQ τ (hA.trans hk.le)).trans_lt hD)]
    at hcoeff
  simp only [eval_shiftEval] at hcoeff
  rw [henselCoeff, div_eq_iff hlam]
  linear_combination -hcoeff

/-- **Newton iteration recovers a simple root.** Let `Q(X, P(X)) = 0` with `P` of degree at most
`d`, let `Q` have `(1, d)`-weighted degree at most `D < |F|`, and let
`∂Q/∂Y (τ, P(τ)) ≠ 0`. Then Newton iteration from the hint `P(τ)` returns `P(0)`. -/
theorem henselValue_eq {d D : ℕ} {Q : F[X][Y]}
    (hQ : Sudan.WeightedDegreeLE d D Q) (hD : D < Fintype.card F)
    {P : F[X]} (hP : P.natDegree ≤ d) (hQP : Q.eval P = 0) {τ : F}
    (hlam : (derivative Q).evalEval τ (P.eval τ) ≠ 0) :
    henselValue Q τ (P.eval τ) d = P.eval 0 := by
  have key : ∀ k ≤ d, henselTrunc Q τ (P.eval τ) ((derivative Q).evalEval τ (P.eval τ)) k =
      ∑ i ∈ range (k + 1), C ((taylor τ P).coeff i) * X ^ i :=
    Nat.rec (fun _ => by simp [henselTrunc, taylor_coeff_zero]) fun k ih hk => by
      rw [henselTrunc, sum_range_succ, ih (by omega), henselCoeff_eq hQ hD hQP hlam (by omega)
        (natDegree_sum_le_of_forall_le _ _ fun i hi =>
          (natDegree_C_mul_X_pow_le _ _).trans (by grind))
        (fun i hi => by simp [mem_range.2 (by omega : i < k + 1)])]
  rw [henselValue, key d le_rfl,
    ← as_sum_range_C_mul_X_pow' (p := taylor τ P) (n := d + 1)
      (natDegree_taylor (r := τ) (p := P) ▸ Nat.lt_succ_of_le hP),
    taylor_eval, neg_add_cancel]

omit [Fintype F] [DecidableEq F] in
/-- The derivative in `Y` of `bivariateOf M c` at `(x, y)`. -/
theorem evalEval_derivative_bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (x y : F) :
    (derivative (Sudan.bivariateOf M c)).evalEval x y =
      ∑ m ∈ M, c m * (m.2 * x ^ m.1 * y ^ (m.2 - 1)) := by
  simp only [Sudan.bivariateOf, derivative_sum, derivative_monomial, evalEval_finsetSum,
    evalEval, eval_monomial, eval_mul, eval_natCast, eval_pow, eval_C]
  exact sum_congr rfl fun _ _ => by ring

/-! ### Decoding with a hint -/

variable {ι : Type*} [Fintype ι]

/-- **Sudan decoding with a hint.** The value at `0` of the root of the least-`Y`-degree Sudan
interpolant of the received word `w` (with evaluation points `α`), lifted by Newton iteration from
the hint `a` at `τ`. -/
noncomputable def hintDecode (α w : ι → F) (d D : ℕ) (τ a : F) : F :=
  henselValue (Sudan.interpolant α w d D) τ a d

/-- **Decoding with a hint is correct at almost every hint point.** With distinct points, `d ≥ 1`,
more monomials of `(1, d)`-weighted degree at most `D` than points, and `D < |F|`: if `P` has
degree at most `d` and agrees with the received word at more than `D` points, then
`hintDecode α w d D τ (P τ) = P 0` for all but at most `D - d` points `τ`. -/
theorem card_hintDecode_ne_le {α w : ι → F} {d D : ℕ} (hα : Function.Injective α)
    (hd : 1 ≤ d) (hn : Fintype.card ι < #(Sudan.monomials d D)) (hD : D < Fintype.card F)
    {P : F[X]} (hP : P.natDegree ≤ d) (hagree : D < #{i | P.eval (α i) = w i}) :
    #{τ | hintDecode α w d D τ (P.eval τ) ≠ P.eval 0} ≤ D - d := by
  have hQ := Sudan.isInterpolant_interpolant α w hd hn
  obtain ⟨S, hQS, hS0, hSdeg⟩ := Sudan.exists_eq_mul_eval_ne_zero hα hQ
    (fun _ => Sudan.natDegree_interpolant_le α w hd hn) hP hagree
  refine (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hS0 fun τ hτ => ?_).trans hSdeg
  exact by_contra fun hne => (mem_filter.1 hτ).2
    (henselValue_eq hQ.weightedDegree_le hD hP (by simp [hQS]) (by
      simpa only [hQS, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul, evalEval_add, evalEval_mul, evalEval_sub, evalEval_X, evalEval_C, sub_self,
        zero_mul, add_zero, ← eval_eval_eq_evalEval] using hne))

end Cslib.Code
