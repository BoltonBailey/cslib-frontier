/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Expand
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial Characterization for Quantum Signal Processing

This module formalizes the polynomial algebra, parity/conjugation predicates, and noncomputable
algebraic factorization theorems underlying `SU(2)` Quantum Signal Processing
([GilyenSuLowWiebe2019], §3.1, Theorems 4–5 and Lemma 6, pp. 10–12):

1. **Parity, conjugation, and real/imaginary decomposition (`HasParity`, `starPoly`, `rePoly`,
   `imPoly`):** coefficient parity `i ≡ p (mod 2)` (`0` has every parity), coefficientwise
   conjugation `P^*`, and `P(x) = (rePoly P)(x) + I * (imPoly P)(x)` on `ℝ`.
2. **Single-polynomial QSP completion (`exists_Q_of_P`, `exists_P_of_Q`,
   `exists_Q_iff_of_P`, `exists_P_iff_of_Q`):** exact characterization of complex QSP polynomials
   `P` and `Q` satisfying the Theorem 3 unitarity identity `|P(x)|^2 + (1 - x^2)|Q(x)|^2 = 1`
   ([GilyenSuLowWiebe2019], Theorem 4, p. 10).
3. **Even nonnegative polynomial SOS decomposition (`even_nonneg_eq_sq_add_one_sub_sq`):**
   every even real polynomial `A` of degree `≤ 2k` with `A(x) ≥ 0` on `[-1, 1]` decomposes as
   `B^2 + (1 - X^2) C^2` with `deg B ≤ k`, `deg C < k`, and opposite parities
   ([GilyenSuLowWiebe2019], Lemma 6, pp. 11–12).
4. **Real-part QSP completion (`exists_complex_qsp_of_real`,
   `exists_complex_qsp_of_real_iff`):** every real pair `(P_R, Q_R)` satisfying the parity,
   degree, and `P_R(x)^2 + (1 - x^2) Q_R(x)^2 ≤ 1` bounds lifts to a full complex QSP pair
   `(P, Q)` with `rePoly P = P_R` and `rePoly Q = Q_R` ([GilyenSuLowWiebe2019], Theorem 5, p. 11).

## Main definitions

* `Cslib.Quantum.QSVT.HasParity`: coefficient parity predicate `i % 2 ≠ p % 2 → P.coeff i = 0`.
* `Cslib.Quantum.QSVT.starPoly`: coefficientwise complex conjugation `P^*`.
* `Cslib.Quantum.QSVT.rePoly`, `Cslib.Quantum.QSVT.imPoly`: coefficientwise real and imaginary
  parts of `P : Polynomial ℂ`.

## Main results

* `Cslib.Quantum.QSVT.exists_Q_of_P`, `Cslib.Quantum.QSVT.exists_Q_iff_of_P`,
  `Cslib.Quantum.QSVT.exists_P_of_Q`, `Cslib.Quantum.QSVT.exists_P_iff_of_Q`:
  single-polynomial QSP characterizations ([GilyenSuLowWiebe2019], Theorem 4).
* `Cslib.Quantum.QSVT.even_nonneg_eq_sq_add_one_sub_sq`: real sum-of-squares decomposition on
  `[-1, 1]` ([GilyenSuLowWiebe2019], Lemma 6).
* `Cslib.Quantum.QSVT.exists_complex_qsp_of_real`,
  `Cslib.Quantum.QSVT.exists_complex_qsp_of_real_iff`: real-part QSP characterization
  ([GilyenSuLowWiebe2019], Theorem 5).

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.1.
-/

public section

namespace Cslib.Quantum.QSVT

open Polynomial Finset
open scoped BigOperators ComplexOrder

/-! ### Parity, Conjugation, and Real/Imaginary Parts -/

section ParityAndConjugation

/-- Parity predicate on polynomials: `HasParity P p` holds iff every coefficient of index
`i ≢ p (mod 2)` vanishes. Note `0` satisfies `HasParity 0 p` for every `p`. -/
@[expose] def HasParity {R : Type*} [Semiring R] (P : Polynomial R) (p : ℕ) : Prop :=
  ∀ i : ℕ, i % 2 ≠ p % 2 → P.coeff i = 0

/-- Polynomial obtained by conjugating every coefficient (`P^*` in [GilyenSuLowWiebe2019]). -/
@[expose] noncomputable def starPoly (P : Polynomial ℂ) : Polynomial ℂ :=
  P.map (starRingEnd ℂ)

/-- Polynomial obtained by taking the real part of every coefficient (`P_ℝ`). -/
@[expose] noncomputable def rePoly (P : Polynomial ℂ) : Polynomial ℝ :=
  P.sum fun e a => C a.re * X ^ e

/-- Polynomial obtained by taking the imaginary part of every coefficient (`Im(P)`). -/
@[expose] noncomputable def imPoly (P : Polynomial ℂ) : Polynomial ℝ :=
  P.sum fun e a => C a.im * X ^ e

@[simp]
theorem starPoly_coeff (P : Polynomial ℂ) (i : ℕ) :
    (starPoly P).coeff i = star (P.coeff i) :=
  Polynomial.coeff_map _ i

@[simp]
theorem starPoly_eval (P : Polynomial ℂ) (z : ℂ) :
    (starPoly P).eval z = star (P.eval (star z)) := by
  rw [starPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def, Polynomial.sum_def, Complex.star_def, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem starPoly_eval_ofReal (P : Polynomial ℂ) (x : ℝ) :
    (starPoly P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  simp [starPoly_eval]

@[simp]
theorem starPoly_zero : starPoly 0 = 0 := by rw [starPoly, Polynomial.map_zero]

@[simp]
theorem starPoly_one : starPoly 1 = 1 := by rw [starPoly, Polynomial.map_one]

@[simp]
theorem starPoly_X : starPoly X = X := by rw [starPoly, Polynomial.map_X]

@[simp]
theorem starPoly_C (c : ℂ) : starPoly (C c) = C (star c) := by
  rw [starPoly, Polynomial.map_C]; rfl

@[simp]
theorem starPoly_add (P Q : Polynomial ℂ) : starPoly (P + Q) = starPoly P + starPoly Q := by
  rw [starPoly, Polynomial.map_add]; rfl

@[simp]
theorem starPoly_sub (P Q : Polynomial ℂ) : starPoly (P - Q) = starPoly P - starPoly Q := by
  rw [starPoly, Polynomial.map_sub]; rfl

@[simp]
theorem starPoly_mul (P Q : Polynomial ℂ) : starPoly (P * Q) = starPoly P * starPoly Q := by
  rw [starPoly, Polynomial.map_mul]; rfl

@[simp]
theorem starPoly_pow (P : Polynomial ℂ) (n : ℕ) : starPoly (P ^ n) = starPoly P ^ n := by
  rw [starPoly, Polynomial.map_pow]; rfl

@[simp]
theorem starPoly_starPoly (P : Polynomial ℂ) : starPoly (starPoly P) = P := by
  ext i; simp

@[simp]
theorem starPoly_degree (P : Polynomial ℂ) : (starPoly P).degree = P.degree :=
  Polynomial.degree_map_eq_of_injective (starRingEnd ℂ).injective P

@[simp]
theorem starPoly_natDegree (P : Polynomial ℂ) : (starPoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P

@[simp]
theorem rePoly_coeff (P : Polynomial ℂ) (i : ℕ) : (rePoly P).coeff i = (P.coeff i).re := by
  rw [rePoly, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [coeff_C_mul, coeff_X_pow, Ne.symm hb])
      (fun hni => absurd hi hni)]
    simp [coeff_C_mul, coeff_X_pow]
  · rw [Finset.sum_eq_zero fun b hb => by
        have hne : b ≠ i := fun h => hi (h ▸ hb)
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hne],
      Polynomial.notMem_support_iff.mp hi, Complex.zero_re]

@[simp]
theorem imPoly_coeff (P : Polynomial ℂ) (i : ℕ) : (imPoly P).coeff i = (P.coeff i).im := by
  rw [imPoly, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [coeff_C_mul, coeff_X_pow, Ne.symm hb])
      (fun hni => absurd hi hni)]
    simp [coeff_C_mul, coeff_X_pow]
  · rw [Finset.sum_eq_zero fun b hb => by
        have hne : b ≠ i := fun h => hi (h ▸ hb)
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hne],
      Polynomial.notMem_support_iff.mp hi, Complex.zero_im]

/-- Evaluation decomposition `P(x) = (rePoly P)(x) + I * (imPoly P)(x)` at real `x`. -/
theorem eval_ofReal_eq_rePoly_add_I_imPoly (P : Polynomial ℂ) (x : ℝ) :
    P.eval (x : ℂ) = (((rePoly P).eval x : ℝ) : ℂ) + Complex.I * (((imPoly P).eval x : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
      have hre : rePoly (P₁ + P₂) = rePoly P₁ + rePoly P₂ := by ext i; simp
      have him : imPoly (P₁ + P₂) = imPoly P₁ + imPoly P₂ := by ext i; simp
      rw [eval_add, hre, him, eval_add, eval_add, ih₁, ih₂]
      push_cast; ring
  | monomial n a =>
      have hre : rePoly (monomial n a) = C a.re * X ^ n := by
        ext i; simp only [rePoly_coeff, coeff_monomial, coeff_C_mul, coeff_X_pow]
        split_ifs with h <;> simp [h]
      have him : imPoly (monomial n a) = C a.im * X ^ n := by
        ext i; simp only [imPoly_coeff, coeff_monomial, coeff_C_mul, coeff_X_pow]
        split_ifs with h <;> simp [h]
      rw [hre, him, ← C_mul_X_pow_eq_monomial]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      have hc : a = (a.re : ℂ) + Complex.I * (a.im : ℂ) := by apply Complex.ext <;> simp
      conv_lhs => rw [hc]
      push_cast; ring

theorem rePoly_eq_iff_re_eval {P : Polynomial ℂ} {P_R : Polynomial ℝ} :
    rePoly P = P_R ↔ ∀ x : ℝ, (P.eval (x : ℂ)).re = P_R.eval x := by
  constructor
  · rintro rfl x
    rw [eval_ofReal_eq_rePoly_add_I_imPoly]; simp
  · intro h
    refine Polynomial.funext fun x => ?_
    have hre : (rePoly P).eval x = (P.eval (x : ℂ)).re := by
      rw [eval_ofReal_eq_rePoly_add_I_imPoly]; simp
    exact hre.trans (h x)

/-- Real-part recovery `(P(x) + P*(x)) / 2 = P_R(x)` for `x : ℝ`. -/
theorem half_eval_add_starPoly_eq_rePoly {P : Polynomial ℂ} {P_R : Polynomial ℝ}
    (hre : rePoly P = P_R) (x : ℝ) :
    (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ)) = Complex.ofReal (P_R.eval x) := by
  rw [starPoly_eval_ofReal, ← rePoly_eq_iff_re_eval.mp hre x, Complex.star_def, Complex.add_conj]
  push_cast; ring

/-- `P(x) * P*(x) = ‖P(x)‖^2` on `ℝ`. -/
theorem eval_mul_star_ofReal (P : Polynomial ℂ) (x : ℝ) :
    P.eval (x : ℂ) * (starPoly P).eval (x : ℂ) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [starPoly_eval_ofReal, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- Real evaluation identity implied by `P * P* + (1 - X^2) * (Q * Q*) = 1`. -/
theorem qspPair_norm_sq_eq_one_of_poly {P Q : Polynomial ℂ}
    (hid : P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) (x : ℝ) :
    ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := by
  have hev := congrArg (Polynomial.eval (x : ℂ)) hid
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
    eval_mul_star_ofReal] at hev
  exact_mod_cast hev

/-- Polynomial identity implied by `‖P(x)‖^2 + (1 - x^2) * ‖Q(x)‖^2 = 1` on `[-1, 1]`. -/
theorem qspPair_poly_of_Icc {P Q : Polynomial ℂ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
    Complex.ofReal_injective.injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
    eval_mul_star_ofReal]
  exact_mod_cast h x hx

lemma HasParity.zero {R : Type*} [Semiring R] (p : ℕ) : HasParity (0 : Polynomial R) p :=
  fun _ _ => rfl

lemma HasParity.const {R : Type*} [Semiring R] (c : R) : HasParity (C c) 0 := by
  intro i hi
  cases i with
  | zero => exact absurd rfl hi
  | succ i => simp

lemma HasParity.one {R : Type*} [Semiring R] : HasParity (1 : Polynomial R) 0 := by
  rw [← C_1]; exact HasParity.const 1

lemma HasParity.X {R : Type*} [Semiring R] : HasParity (Polynomial.X : Polynomial R) 1 := by
  intro i hi
  rcases i with _ | _ | i <;> simp [coeff_X] at hi ⊢

lemma HasParity.add {R : Type*} [Semiring R] {P Q : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (hQ : HasParity Q p) : HasParity (P + Q) p := fun i hi => by
  simp [hP i hi, hQ i hi]

lemma HasParity.sub {R : Type*} [Ring R] {P Q : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (hQ : HasParity Q p) : HasParity (P - Q) p := fun i hi => by
  simp [hP i hi, hQ i hi]

lemma HasParity.C_mul {R : Type*} [Semiring R] (c : R) {P : Polynomial R} {p : ℕ}
    (hP : HasParity P p) : HasParity (C c * P) p := fun i hi => by
  simp [hP i hi]

lemma HasParity.mod_two {R : Type*} [Semiring R] {P : Polynomial R} {p q : ℕ}
    (hpq : p % 2 = q % 2) (hP : HasParity P p) : HasParity P q := fun i hi =>
  hP i (hpq ▸ hi)

lemma HasParity.mul {R : Type*} [Semiring R] {P Q : Polynomial R} {p q : ℕ}
    (hP : HasParity P p) (hQ : HasParity Q q) : HasParity (P * Q) (p + q) := by
  intro i hi
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : ab.1 % 2 = p % 2
  · rw [hQ ab.2 (by omega), mul_zero]
  · rw [hP ab.1 ha, zero_mul]

lemma HasParity.pow {R : Type*} [Semiring R] {P : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (n : ℕ) : HasParity (P ^ n) (p * n) := by
  induction n with
  | zero => simpa using HasParity.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hP

lemma hasParity_X_sq {R : Type*} [Semiring R] :
    HasParity (Polynomial.X ^ 2 : Polynomial R) 0 := by
  rw [sq]; exact (HasParity.X.mul HasParity.X).mod_two (by decide)

lemma HasParity.starPoly {P : Polynomial ℂ} {p : ℕ} (hP : HasParity P p) :
    HasParity (starPoly P) p := fun i hi => by simp [hP i hi]

lemma HasParity.rePoly {P : Polynomial ℂ} {p : ℕ} (hP : HasParity P p) :
    HasParity (rePoly P) p := fun i hi => by simp [hP i hi]

lemma HasParity.map_ofReal {P : Polynomial ℝ} {p : ℕ} (hP : HasParity P p) :
    HasParity (P.map Complex.ofRealHom) p := fun i hi => by
  simp [Polynomial.coeff_map, hP i hi]

lemma HasParity.eval_neg {R : Type*} [CommRing R] {P : Polynomial R} {p : ℕ}
    (hP : HasParity P p) (x : R) :
    P.eval (-x) = (if p % 2 = 0 then 1 else -1) * P.eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hip : i % 2 = p % 2
  · rw [neg_pow, show (-1 : R) ^ i = if p % 2 = 0 then 1 else -1 by
      rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;> simp only [hp, ↓reduceIte]
      · exact Even.neg_one_pow (Nat.even_iff.mpr (hip.trans hp))
      · exact Odd.neg_one_pow (Nat.odd_iff.mpr (hip.trans hp))]
    ring
  · simp [hP i hip]

lemma hasParity_comp_X_sq {R : Type*} [CommSemiring R] (Q : Polynomial R) :
    HasParity (Q.comp (X ^ 2)) 0 := by
  rw [← Polynomial.expand_eq_comp_X_pow]
  intro i hi
  rw [Polynomial.coeff_expand two_pos]
  split_ifs with h
  · exfalso; obtain ⟨k, rfl⟩ := h; omega
  · rfl

/-- An even polynomial `P` satisfies `(Polynomial.contract 2 P).comp (Polynomial.X ^ 2) = P`. -/
theorem HasParity.eq_comp_X_sq {R : Type*} [CommSemiring R] {P : Polynomial R}
    (hP : HasParity P 0) : (Polynomial.contract 2 P).comp (Polynomial.X ^ 2) = P := by
  rw [← Polynomial.expand_eq_comp_X_pow]
  ext n
  rw [Polynomial.coeff_expand two_pos]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ two_pos, Polynomial.coeff_contract two_ne_zero, mul_comm]
  · exact (hP n (by omega)).symm

private lemma contract_two_natDegree_le {R : Type*} [CommSemiring R] (P : Polynomial R) :
    (Polynomial.contract 2 P).natDegree ≤ P.natDegree / 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Polynomial.coeff_contract two_ne_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- An odd polynomial `P` satisfies
`P = Polynomial.X * (Polynomial.contract 2 (Polynomial.divX P)).comp (Polynomial.X ^ 2)`. -/
theorem HasParity.eq_X_mul_comp_X_sq {R : Type*} [CommRing R] {P : Polynomial R}
    (hP : HasParity P 1) :
    P = Polynomial.X * (Polynomial.contract 2 (Polynomial.divX P)).comp (Polynomial.X ^ 2) := by
  have hdiv : HasParity (Polynomial.divX P) 0 := fun i hi => by
    rw [Polynomial.coeff_divX]
    exact hP (i + 1) (by omega)
  have h0 : P.coeff 0 = 0 := hP 0 (by decide)
  rw [hdiv.eq_comp_X_sq, mul_comm]
  nth_rw 1 [← Polynomial.divX_mul_X_add P]
  rw [h0, C_0, add_zero]

private lemma starPoly_eq_self_of_real {P : Polynomial ℂ} (h : starPoly P = P) :
    (rePoly P).map Complex.ofRealHom = P := by
  ext i
  have hi := congrArg (fun Q : Polynomial ℂ => Q.coeff i) h
  rw [starPoly_coeff, Complex.star_def] at hi
  apply Complex.ext
  · simp [Polynomial.coeff_map]
  · have him := congrArg Complex.im hi
    simp only [Complex.conj_im] at him
    simp [Polynomial.coeff_map, show (P.coeff i).im = 0 by linarith]

end ParityAndConjugation

/-! ### Theorem 4: Single-Polynomial QSP Completion -/

section Theorem4

private lemma eval_contract_two_nonneg {A : Polynomial ℝ} {A_C : Polynomial ℂ}
    (hA_par : HasParity A 0) (hA_map : A.map Complex.ofRealHom = A_C) {y : ℝ} (hy : 0 ≤ y) :
    (((Polynomial.contract 2 A).eval y : ℝ) : ℂ) = A_C.eval ((Real.sqrt y : ℝ) : ℂ) := by
  calc (((Polynomial.contract 2 A).eval y : ℝ) : ℂ)
      = ((Polynomial.contract 2 A).map Complex.ofRealHom).eval (y : ℂ) := by
          simp_rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]
    _ = ((Polynomial.contract 2 A).map Complex.ofRealHom).eval (((Real.sqrt y : ℝ) : ℂ) ^ 2) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hy]
    _ = ((Polynomial.contract 2 A).comp (Polynomial.X ^ 2) |>.map Complex.ofRealHom).eval
          ((Real.sqrt y : ℝ) : ℂ) := by
          simp [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp]
    _ = A_C.eval ((Real.sqrt y : ℝ) : ℂ) := by rw [hA_par.eq_comp_X_sq, hA_map]

private lemma eval_contract_two_nonpos {A : Polynomial ℝ} {A_C : Polynomial ℂ}
    (hA_par : HasParity A 0) (hA_map : A.map Complex.ofRealHom = A_C) {y : ℝ} (hy : y ≤ 0) :
    (((Polynomial.contract 2 A).eval y : ℝ) : ℂ) = A_C.eval (Complex.I * (Real.sqrt (-y) : ℂ)) := by
  have hx2 : (Complex.I * (Real.sqrt (-y) : ℂ)) ^ 2 = (y : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  calc (((Polynomial.contract 2 A).eval y : ℝ) : ℂ)
      = ((Polynomial.contract 2 A).map Complex.ofRealHom).eval (y : ℂ) := by
          simp_rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]
    _ = ((Polynomial.contract 2 A).map Complex.ofRealHom).eval
          ((Complex.I * (Real.sqrt (-y) : ℂ)) ^ 2) := by rw [hx2]
    _ = ((Polynomial.contract 2 A).comp (Polynomial.X ^ 2) |>.map Complex.ofRealHom).eval
          (Complex.I * (Real.sqrt (-y) : ℂ)) := by
          simp [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp]
    _ = A_C.eval (Complex.I * (Real.sqrt (-y) : ℂ)) := by rw [hA_par.eq_comp_X_sq, hA_map]

private lemma eval_mul_star_I_mul {P : Polynomial ℂ} {p : ℕ} (hP : HasParity P p) (x : ℝ) :
    P.eval (Complex.I * (x : ℂ)) * (starPoly P).eval (Complex.I * (x : ℂ)) =
      (if p % 2 = 0 then 1 else -1) * ((‖P.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [starPoly_eval]
  have hstar : star (Complex.I * (x : ℂ)) = -(Complex.I * (x : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hstar, hP.eval_neg (Complex.I * (x : ℂ))]
  split_ifs
  · rw [one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, one_mul]
  · rw [neg_one_mul, star_neg, mul_neg, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; ring

private lemma isRoot_quot_of_nonneg_on_Ioo {F Q : Polynomial ℝ} {a r b : ℝ}
    (har : a < r) (hrb : r < b) (hF : ∀ y ∈ Set.Ioo a b, 0 ≤ F.eval y)
    (heq : F = (X - C r) * Q) : Q.IsRoot r := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp Q.continuous.continuousAt
      (-Q.eval r / 2) (by linarith)
    set ε := min (δ / 2) ((b - r) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hy_mem : r + ε ∈ Set.Ioo a b :=
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - r) / 2)]⟩
    have hy_dist : dist (r + ε) r < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hFy : F.eval (r + ε) < 0 := by
      rw [heq, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith [(abs_lt.mp (hδ hy_dist)).2])
    exact absurd (hF _ hy_mem) (not_le.mpr hFy)
  · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp Q.continuous.continuousAt
      (Q.eval r / 2) (by linarith)
    set ε := min (δ / 2) ((r - a) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hy_mem : r - ε ∈ Set.Ioo a b :=
      ⟨by linarith [min_le_right (δ / 2) ((r - a) / 2)], by linarith⟩
    have hy_dist : dist (r - ε) r < δ := by
      rw [Real.dist_eq, show r - ε - r = -ε by ring, abs_neg, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hFy : F.eval (r - ε) < 0 := by
      rw [heq, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith [(abs_lt.mp (hδ hy_dist)).1])
    exact absurd (hF _ hy_mem) (not_le.mpr hFy)

private lemma eval_nonneg_of_punctured_Ioo {Q : Polynomial ℝ} {a r b : ℝ}
    (hr : r ∈ Set.Icc a b) (hab : a < b) (hQ : ∀ y ∈ Set.Ioo a b, y ≠ r → 0 ≤ Q.eval y) :
    0 ≤ Q.eval r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp Q.continuous.continuousAt
    (-Q.eval r / 2) (by linarith)
  have hmid : ∃ y ∈ Set.Ioo a b, y ≠ r ∧ dist y r < δ := by
    by_cases hr_lt : r < b
    · set ε := min (δ / 2) ((b - r) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      refine ⟨r + ε, ⟨by linarith [hr.1], by linarith [min_le_right (δ / 2) ((b - r) / 2)]⟩,
        by linarith, ?_⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · set ε := min (δ / 2) ((r - a) / 2)
      have har : a < r := lt_of_lt_of_le hab (le_of_not_gt hr_lt)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      refine ⟨r - ε, ⟨by linarith [min_le_right (δ / 2) ((r - a) / 2)], by linarith [hr.2]⟩,
        by linarith, ?_⟩
      rw [Real.dist_eq, show r - ε - r = -ε by ring, abs_neg, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨y, hy_mem, hy_ne, hy_dist⟩ := hmid
  exact absurd (hQ y hy_mem hy_ne) (not_le.mpr (by linarith [(abs_lt.mp (hδ hy_dist)).2]))

private lemma nonneg_dvd_sq_sub_C {F : Polynomial ℝ} {a r b : ℝ} (har : a < r) (hrb : r < b)
    (hF : ∀ y ∈ Set.Ioo a b, 0 ≤ F.eval y) (hF_all : ∀ y : ℝ, a ≤ y → 0 ≤ F.eval y)
    (hr : F.IsRoot r) :
    ∃ F₁ : Polynomial ℝ, F = (X - C r) ^ 2 * F₁ ∧ ∀ y : ℝ, a ≤ y → 0 ≤ F₁.eval y := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  obtain ⟨F₁, hF₁⟩ := Polynomial.dvd_iff_isRoot.mpr (isRoot_quot_of_nonneg_on_Ioo har hrb hF hQ)
  have hF_eq : F = (X - C r) ^ 2 * F₁ := by rw [hQ, hF₁]; ring
  refine ⟨F₁, hF_eq, fun y hy => ?_⟩
  have hne : ∀ t : ℝ, a ≤ t → t ≠ r → 0 ≤ F₁.eval t := fun t hat htr => by
    have hv := hF_all t hat
    rw [hF_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hv
    exact nonneg_of_mul_nonneg_right hv (sq_pos_of_ne_zero (sub_ne_zero.mpr htr))
  by_cases hyr : y = r
  · subst hyr
    exact eval_nonneg_of_punctured_Ioo (a := a) (b := b) ⟨har.le, hrb.le⟩ (har.trans hrb)
      fun t ht htn => hne t ht.1.le htn
  · exact hne y hy hyr

private lemma quadratic_factor_complex (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : Polynomial ℝ).map Complex.ofRealHom =
      (X - C z) * (X - C (star z)) := by
  have hzs : Complex.ofRealHom (2 * z.re) = z + star z := by
    apply Complex.ext
    · simp; ring
    · simp
  have hzm : Complex.ofRealHom (‖z‖ ^ 2) = z * star z := by
    rw [Complex.ofRealHom_eq_coe, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, hzs, hzm, map_add, map_mul]
  ring

private lemma nonneg_complex_quadratic_dvd {F : Polynomial ℝ} {z : ℂ}
    (hz : (F.map Complex.ofRealHom).eval z = 0) (hzim : z.im ≠ 0) :
    let Q₂ : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    ∃ F₁ : Polynomial ℝ, F = Q₂ * F₁ ∧ Q₂.natDegree = 2 ∧
      (∀ y : ℝ, 0 < Q₂.eval y) ∧ (∀ y : ℝ, 0 ≤ F.eval y → 0 ≤ F₁.eval y) := by
  set Q₂ : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
  obtain ⟨F₁, hF_eq⟩ := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero F
    (by rw [Polynomial.aeval_def]; change Polynomial.eval₂ Complex.ofRealHom z F = 0
        rw [← Polynomial.eval_map]; exact hz) hzim
  have hQ₂_pos : ∀ y : ℝ, 0 < Q₂.eval y := fun y => by
    rw [show Q₂.eval y = (y - z.re) ^ 2 + z.im ^ 2 by
      simp only [Q₂, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, Complex.sq_norm,
        Complex.normSq_apply]; ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)
  have hQ₂_deg : Q₂.natDegree = 2 := by
    rw [show Q₂ = C 1 * X ^ 2 + C (-(2 * z.re)) * X + C (‖z‖ ^ 2) by
      dsimp [Q₂]; simp [sub_eq_add_neg], Polynomial.natDegree_quadratic one_ne_zero]
  exact ⟨F₁, hF_eq, hQ₂_deg, hQ₂_pos, fun y hy =>
    nonneg_of_mul_nonneg_right (by rw [← eval_mul, ← hF_eq]; exact hy) (hQ₂_pos y)⟩

/-- Real polynomial `F` nonnegative on all `ℝ` factors over `ℂ[X]` as `W * starPoly W` with
`2 * W.natDegree ≤ F.natDegree`. -/
private lemma nonneg_realPoly_eq_mul_star :
    ∀ (n : ℕ) (F : Polynomial ℝ), F.natDegree ≤ n → (∀ y : ℝ, 0 ≤ F.eval y) →
      ∃ W : Polynomial ℂ, 2 * W.natDegree ≤ F.natDegree ∧
        F.map Complex.ofRealHom = W * starPoly W
  | 0, F, hn, hF => by
      set c := F.coeff 0
      have hC : F = C c := Polynomial.eq_C_of_natDegree_le_zero hn
      refine ⟨C (Real.sqrt c : ℂ), by simp, ?_⟩
      rw [hC, Polynomial.map_C, starPoly_C, ← map_mul, Complex.star_def, Complex.ofRealHom_eq_coe,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by simpa [hC] using hF 0)]
  | n + 1, F, hn, hF => by
      by_cases hdeg : F.natDegree ≤ n
      · exact nonneg_realPoly_eq_mul_star n F hdeg hF
      have hF_deg : F.natDegree = n + 1 := by omega
      have hF_ne : F ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
      have hdeg_pos : 0 < (F.map Complex.ofRealHom).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofRealHom.injective,
          Polynomial.degree_eq_natDegree hF_ne, hF_deg]
        exact_mod_cast Nat.succ_pos n
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      have lift_step : ∀ {K : Polynomial ℝ} {L : Polynomial ℂ} (F₁ : Polynomial ℝ),
          F = K * F₁ → K.natDegree = 2 → L.natDegree ≤ 1 →
          K.map Complex.ofRealHom = L * starPoly L → (∀ y : ℝ, 0 ≤ F₁.eval y) →
          ∃ W : Polynomial ℂ, 2 * W.natDegree ≤ F.natDegree ∧
            F.map Complex.ofRealHom = W * starPoly W := by
        intro K L F₁ hF_eq hK_deg hL_deg hK_map hF₁_nn
        have hdeg_eq : F.natDegree = 2 + F₁.natDegree := by
          have hK0 : K ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
          have hF₁0 : F₁ ≠ 0 := fun h => by rw [h, mul_zero] at hF_eq; exact hF_ne hF_eq
          rw [hF_eq, Polynomial.natDegree_mul hK0 hF₁0, hK_deg]
        obtain ⟨W₁, hW₁_deg, hW₁⟩ := nonneg_realPoly_eq_mul_star n F₁ (by omega) hF₁_nn
        have hLW := (Polynomial.natDegree_mul_le (p := L) (q := W₁)).trans
          (Nat.add_le_add hL_deg le_rfl)
        exact ⟨L * W₁, by omega, by rw [hF_eq, Polynomial.map_mul, hK_map, hW₁, starPoly_mul]; ring⟩
      by_cases hzim : z.im = 0
      · set r := z.re
        have hr_root : F.IsRoot r := by
          have hz' := hz
          rw [show z = Complex.ofRealHom r from Complex.ext rfl hzim, Polynomial.IsRoot,
            Polynomial.eval_map_apply] at hz'
          exact Complex.ofRealHom.injective hz'
        obtain ⟨F₁, hF_eq, hF₁_r⟩ := nonneg_dvd_sq_sub_C (a := r - 1) (b := r + 1)
          (by linarith) (by linarith) (fun y _ => hF y) (fun y _ => hF y) hr_root
        refine lift_step (K := (X - C r) ^ 2) (L := X - C (r : ℂ)) F₁ hF_eq
          (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C])
          (Polynomial.natDegree_X_sub_C_le _)
          (by simp [Complex.ofRealHom_eq_coe, sq, starPoly_sub, starPoly_X, starPoly_C]) fun y => ?_
        by_cases hyr : y = r
        · exact hyr ▸ hF₁_r r (by linarith)
        · exact nonneg_of_mul_nonneg_right
            (by simpa [hF_eq] using hF y) (sq_pos_of_ne_zero (sub_ne_zero.mpr hyr))
      · obtain ⟨F₁, hF_eq, hQ₂_deg, _, hF₁_nn⟩ := nonneg_complex_quadratic_dvd hz hzim
        refine lift_step (L := X - C z) F₁ hF_eq hQ₂_deg (Polynomial.natDegree_X_sub_C_le _) ?_
          fun y => hF₁_nn y (hF y)
        rw [quadratic_factor_complex z, starPoly_sub, starPoly_X, starPoly_C]

private lemma exists_dvd_root_sign {H : Polynomial ℝ} {r : ℝ}
    (hroot : H.IsRoot r) (hpos : ∀ y > r, 0 ≤ H.eval y) (hneg : ∀ y < r, H.eval y ≤ 0) :
    ∃ F : Polynomial ℝ, H = (X - C r) * F ∧ ∀ y : ℝ, 0 ≤ F.eval y := by
  obtain ⟨F, hF⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨F, hF, fun y => ?_⟩
  have hne : ∀ t : ℝ, t ≠ r → 0 ≤ F.eval t := fun t htr => by
    rcases lt_or_gt_of_ne htr with ht | ht
    · have hv := hneg t ht; rw [hF, eval_mul, eval_sub, eval_X, eval_C] at hv
      exact nonneg_of_mul_nonpos_right hv (by linarith)
    · have hv := hpos t ht; rw [hF, eval_mul, eval_sub, eval_X, eval_C] at hv
      exact nonneg_of_mul_nonneg_right hv (by linarith)
  by_cases hyr : y = r
  · subst hyr
    exact eval_nonneg_of_punctured_Ioo (a := y - 1) (b := y + 1) ⟨by linarith, by linarith⟩
      (by linarith) fun t _ htn => hne t htn
  · exact hne y hyr

private lemma exists_mul_star_of_parity {H : Polynomial ℝ} {m p : ℕ} (hH_deg : H.natDegree ≤ m)
    (hH_even : p % 2 = 0 → ∀ y : ℝ, 0 ≤ H.eval y)
    (hH_odd : p % 2 ≠ 0 → H.IsRoot 0 ∧ (∀ y > 0, 0 ≤ H.eval y) ∧ (∀ y < 0, H.eval y ≤ 0)) :
    ∃ S : Polynomial ℂ, S.natDegree ≤ m ∧ HasParity S p ∧
      S * starPoly S = (H.map Complex.ofRealHom).comp (X ^ 2) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · obtain ⟨W, hW_deg, hW⟩ := nonneg_realPoly_eq_mul_star H.natDegree H le_rfl (hH_even hp)
    refine ⟨W.comp (X ^ 2), ?_, (hasParity_comp_X_sq W).mod_two (by omega), ?_⟩
    · have h1 : (W.comp (X ^ 2)).natDegree ≤ W.natDegree * 2 :=
        Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_pow])
      omega
    · rw [starPoly, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        ← Polynomial.mul_comp, ← starPoly, ← hW]
  · obtain ⟨h0, hpos, hneg⟩ := hH_odd (by omega)
    obtain ⟨F, hHF, hF_nn⟩ := exists_dvd_root_sign h0 hpos hneg
    rw [C_0, sub_zero] at hHF
    by_cases hF0 : F = 0
    · refine ⟨0, by simp, HasParity.zero p, ?_⟩
      simp [hHF, hF0]
    have hH_deg' : H.natDegree = 1 + F.natDegree := by
      rw [hHF, Polynomial.natDegree_mul Polynomial.X_ne_zero hF0, Polynomial.natDegree_X]
    obtain ⟨W, hW_deg, hW⟩ := nonneg_realPoly_eq_mul_star F.natDegree F le_rfl hF_nn
    refine ⟨X * W.comp (X ^ 2), ?_,
      (HasParity.X.mul (hasParity_comp_X_sq W)).mod_two (by omega), ?_⟩
    · have h2 : (W.comp (X ^ 2)).natDegree ≤ W.natDegree * 2 :=
        Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_pow])
      have h1 := (Polynomial.natDegree_mul_le (p := X) (q := W.comp (X ^ 2))).trans
        (Nat.add_le_add Polynomial.natDegree_X_le h2)
      omega
    · rw [starPoly_mul, starPoly_X, starPoly, Polynomial.map_comp, Polynomial.map_pow,
        Polynomial.map_X]
      have heq : (X * W.comp (X ^ 2)) * (X * (starPoly W).comp (X ^ 2)) =
          (X * (W * starPoly W)).comp (X ^ 2) := by
        simp only [Polynomial.mul_comp, Polynomial.X_comp]; ring
      rw [show W.map (starRingEnd ℂ) = starPoly W from rfl, heq, ← hW]
      conv_lhs =>
        rw [← Polynomial.map_X Complex.ofRealHom, ← Polynomial.map_mul, ← hHF]
      simp [Polynomial.map_X]

private lemma contract_two_one_sub {k : ℕ} {R : Polynomial ℂ} (hR_star : starPoly R = R)
    (hR_par : HasParity R 0) (hR_deg : R.natDegree ≤ 2 * k) :
    let H : Polynomial ℝ := Polynomial.contract 2 (rePoly (1 - R))
    (H.map Complex.ofRealHom).comp (X ^ 2) = 1 - R ∧ H.natDegree ≤ k ∧
      (∀ y : ℝ, 0 ≤ y → H.eval y = 1 - (R.eval (Real.sqrt y : ℂ)).re) ∧
      (∀ y : ℝ, y ≤ 0 → H.eval y = 1 - (R.eval (Complex.I * (Real.sqrt (-y) : ℂ))).re) := by
  intro H
  have hAC_star : starPoly (1 - R) = 1 - R := by rw [starPoly_sub, starPoly_one, hR_star]
  have hA_map : (rePoly (1 - R)).map Complex.ofRealHom = 1 - R := starPoly_eq_self_of_real hAC_star
  have hA_par : HasParity (rePoly (1 - R)) 0 := (HasParity.one.sub hR_par).rePoly
  have hAC_deg : (1 - R).natDegree ≤ 2 * k :=
    (Polynomial.natDegree_sub_le (1 : Polynomial ℂ) R).trans (by simpa using hR_deg)
  have hA_deg : (rePoly (1 - R)).natDegree ≤ 2 * k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hAC_deg hn),
      Complex.zero_re]
  refine ⟨?_, (contract_two_natDegree_le _).trans (by omega), fun y hy => ?_, fun y hy => ?_⟩
  · rw [← Polynomial.map_X (f := Complex.ofRealHom), ← Polynomial.map_pow, ← Polynomial.map_comp,
      hA_par.eq_comp_X_sq, hA_map]
  · have h := congrArg Complex.re (eval_contract_two_nonneg hA_par hA_map hy)
    simpa [H] using h
  · have h := congrArg Complex.re (eval_contract_two_nonpos hA_par hA_map hy)
    simpa [H] using h

private lemma one_sub_factor_pos {k : ℕ} {H : Polynomial ℝ} (hH_deg : H.natDegree ≤ k)
    (hH_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H.eval y) (hH_ge1 : ∀ y : ℝ, 1 ≤ y → H.eval y ≤ 0) :
    ∃ G₁ : Polynomial ℝ, H = (1 - X) * G₁ ∧ G₁.natDegree ≤ k - 1 ∧
      ∀ y : ℝ, 0 < y → 0 ≤ G₁.eval y := by
  obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr
    (le_antisymm (hH_ge1 1 le_rfl) (hH_01 1 ⟨zero_le_one, le_rfl⟩))
  refine ⟨-G, by rw [hG, C_1]; ring, ?_, fun y hy => ?_⟩
  · by_cases hG0 : -G = 0
    · simp [hG0]
    · have h1X : (1 - X : Polynomial ℝ).natDegree = 1 := by compute_degree!
      rw [show H = (1 - X) * -G by rw [hG, C_1]; ring, Polynomial.natDegree_mul
        (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)) hG0, h1X] at hH_deg
      omega
  · have hne : ∀ t : ℝ, 0 < t → t ≠ 1 → 0 ≤ (-G).eval t := fun t ht0 ht1 =>
      (lt_or_gt_of_ne ht1).elim
        (fun hlt => nonneg_of_mul_nonneg_right
          (by simpa [show H = (1 - X) * -G by rw [hG, C_1]; ring] using
            hH_01 t ⟨ht0.le, hlt.le⟩) (by linarith))
        (fun hgt => nonneg_of_mul_nonpos_right
          (by simpa [show H = (1 - X) * -G by rw [hG, C_1]; ring] using
            hH_ge1 t hgt.le) (by linarith))
    exact (eq_or_ne y 1).elim
      (· ▸ eval_nonneg_of_punctured_Ioo (a := 0) (b := 2) (by constructor <;> norm_num)
        (by norm_num) fun t ht => hne t ht.1)
      (hne y hy)

/-- If `P ∈ ℂ[X]` has degree `≤ k`, parity `k mod 2`, `|P(x)| ≤ 1` on `[-1, 1]`, `|P(x)| ≥ 1`
for `|x| ≥ 1`, and `1 ≤ |P(ix)|` on `ℝ` when `k` is even, then there exists `Q ∈ ℂ[X]` completing
`(P, Q)` to a Theorem 3 QSP pair ([GilyenSuLowWiebe2019], Theorem 4, first part). -/
theorem exists_Q_of_P (k : ℕ) (P : Polynomial ℂ) (hP_deg : P.natDegree ≤ k)
    (hP_par : HasParity P k) (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even k → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) :
    ∃ Q : Polynomial ℂ,
      Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    set c := P.coeff 0
    have hPc : P = C c := Polynomial.eq_C_of_natDegree_le_zero hP_deg
    have hnorm1 : ‖c‖ = 1 := le_antisymm
      (by simpa [hPc] using hP_le 1 ⟨by norm_num, by norm_num⟩)
      (by simpa [hPc] using hP_ge 1 (by norm_num))
    refine ⟨0, WithBot.bot_lt_coe 0, HasParity.zero 1, ?_⟩
    rw [hPc, starPoly_C, starPoly_zero, mul_zero, mul_zero, add_zero, ← map_mul,
      Complex.star_def, Complex.mul_conj', hnorm1, Complex.ofReal_one, one_pow, map_one]
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set R : Polynomial ℂ := P * starPoly P
  obtain ⟨hcomp_map, hH_deg, hH_nn, hH_np⟩ := contract_two_one_sub (k := k)
    (by rw [starPoly_mul, starPoly_starPoly, mul_comm] : starPoly R = R)
    ((hP_par.mul hP_par.starPoly).mod_two (by omega))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hP_deg
      ((starPoly_natDegree P).le.trans hP_deg)).trans_eq (two_mul k).symm))
  set H : Polynomial ℝ := Polynomial.contract 2 (rePoly (1 - R))
  have hR_re (y : ℝ) : (R.eval (Real.sqrt y : ℂ)).re = ‖P.eval (Real.sqrt y : ℂ)‖ ^ 2 := by
    rw [show R = P * starPoly P from rfl, eval_mul, eval_mul_star_ofReal, Complex.ofReal_re]
  have hH_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H.eval y := fun y hy => by
    rw [hH_nn y hy.1, hR_re y]
    nlinarith [hP_le (Real.sqrt y)
      ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_one ▸ Real.sqrt_le_sqrt hy.2⟩,
      norm_nonneg (P.eval (Real.sqrt y : ℂ))]
  have hH_ge1 : ∀ y : ℝ, 1 ≤ y → H.eval y ≤ 0 := fun y hy => by
    rw [hH_nn y (by linarith), hR_re y]
    nlinarith [hP_ge (Real.sqrt y)
      (by simpa [abs_of_nonneg (Real.sqrt_nonneg y)] using Real.sqrt_le_sqrt hy),
      norm_nonneg (P.eval (Real.sqrt y : ℂ))]
  have hH_le0 : ∀ y ≤ (0 : ℝ), (Even k → H.eval y ≤ 0) ∧ (Odd k → 0 ≤ H.eval y) := fun y hy => by
    rw [hH_np y hy, show R = P * starPoly P from rfl, eval_mul, eval_mul_star_I_mul hP_par]
    refine ⟨fun hk_ev => ?_, fun hk_odd => ?_⟩
    · simp only [Nat.even_iff.mp hk_ev, ↓reduceIte, one_mul, Complex.ofReal_re]
      nlinarith [hP_imag hk_ev (Real.sqrt (-y)),
        norm_nonneg (P.eval (Complex.I * (Real.sqrt (-y) : ℂ)))]
    · have hk1 := Nat.odd_iff.mp hk_odd
      simp only [show k % 2 ≠ 0 by omega, ↓reduceIte, neg_one_mul, Complex.neg_re,
        Complex.ofReal_re]
      nlinarith [sq_nonneg ‖P.eval (Complex.I * (Real.sqrt (-y) : ℂ))‖]
  obtain ⟨G₁, hH_G₁, hG₁_deg, hG₁_pos⟩ := one_sub_factor_pos hH_deg hH_01 hH_ge1
  obtain ⟨Q, hQ_deg, hQ_par, hQ_eq⟩ := exists_mul_star_of_parity (H := G₁) (m := k - 1)
    (p := k + 1) hG₁_deg
    (fun hmod y => (le_or_gt y 0).elim
      (fun hy0 => nonneg_of_mul_nonneg_right
        (by simpa [hH_G₁] using (hH_le0 y hy0).2 (Nat.odd_iff.mpr (by omega))) (by linarith))
      (hG₁_pos y))
    (fun hmod => ⟨by
        simpa [Polynomial.IsRoot, hH_G₁] using le_antisymm
          ((hH_le0 0 le_rfl).1 (Nat.even_iff.mpr (by omega))) (hH_01 0 ⟨le_rfl, zero_le_one⟩),
      hG₁_pos, fun y hy => by
        have hv := (hH_le0 y hy.le).1 (Nat.even_iff.mpr (by omega))
        rw [hH_G₁, eval_mul, eval_sub, eval_one, eval_X] at hv
        nlinarith [show 0 < 1 - y by linarith]⟩)
  have hrem : (1 - X ^ 2) * (Q * starPoly Q) = 1 - R := by
    rw [hQ_eq, ← hcomp_map, hH_G₁, Polynomial.map_mul, Polynomial.mul_comp]
    simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  refine ⟨Q, lt_of_le_of_lt Polynomial.degree_le_natDegree
    (by exact_mod_cast Nat.lt_of_le_pred hk_pos hQ_deg), hQ_par, ?_⟩
  rw [hrem, add_sub_cancel]

/-- Characterization of complex QSP polynomials `P` ([GilyenSuLowWiebe2019], Theorem 4,
first equivalence). -/
theorem exists_Q_iff_of_P (k : ℕ) (P : Polynomial ℂ) :
    (P.natDegree ≤ k ∧ HasParity P k ∧
      ∃ Q : Polynomial ℂ, Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) ↔
      P.natDegree ≤ k ∧ HasParity P k ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1) ∧
        (∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖) ∧
        (Even k → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) := by
  constructor
  · rintro ⟨hP_deg, hP_par, Q, _, hQ_par, hid⟩
    refine ⟨hP_deg, hP_par, fun x hx => ?_, fun x hx => ?_, fun hk_ev x => ?_⟩
    · have hev := qspPair_norm_sq_eq_one_of_poly hid x
      have hsq : ‖P.eval (x : ℂ)‖ ^ 2 ≤ 1 := by
        have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        nlinarith [mul_nonneg h1x (sq_nonneg ‖Q.eval (x : ℂ)‖)]
      nlinarith [norm_nonneg (P.eval (x : ℂ))]
    · have hev := qspPair_norm_sq_eq_one_of_poly hid x
      have hsq : 1 ≤ ‖P.eval (x : ℂ)‖ ^ 2 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - x ^ 2 ≤ 0 by nlinarith [sq_abs x])
          (sq_nonneg ‖Q.eval (x : ℂ)‖)]
      nlinarith [norm_nonneg (P.eval (x : ℂ))]
    · have hev := congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hid
      have hmod_Q : (k + 1) % 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hk_ev; omega
      have hI2 : (Complex.I * (x : ℂ)) ^ 2 = -((x ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_I_mul hP_par, eval_mul_star_I_mul hQ_par, Nat.even_iff.mp hk_ev, ↓reduceIte,
        ite_eq_right_iff.mpr (fun h => absurd h hmod_Q), one_mul, neg_one_mul, hI2] at hev
      norm_cast at hev
      have hpos : 0 ≤ (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (P.eval (Complex.I * (x : ℂ)))]
  · rintro ⟨hP_deg, hP_par, hP_le, hP_ge, hP_imag⟩
    exact ⟨hP_deg, hP_par, exists_Q_of_P k P hP_deg hP_par hP_le hP_ge hP_imag⟩

/-- If `Q ∈ ℂ[X]` has degree `< k`, parity `(k + 1) mod 2`, `√(1 - x^2) |Q(x)| ≤ 1` on `[-1, 1]`,
and `1 ≤ (1 + x^2) |Q(ix)|^2` on `ℝ` when `k` is odd, then there exists `P ∈ ℂ[X]` completing
`(P, Q)` to a Theorem 3 QSP pair ([GilyenSuLowWiebe2019], Theorem 4, second part). -/
theorem exists_P_of_Q (k : ℕ) (Q : Polynomial ℂ) (hQ_deg : Q.degree < (k : WithBot ℕ))
    (hQ_par : HasParity Q (k + 1))
    (hQ_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ≤ 1)
    (hQ_imag : Odd k → ∀ x : ℝ, 1 ≤ (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2) :
    ∃ P : Polynomial ℂ,
      P.natDegree ≤ k ∧ HasParity P k ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hQ0 : Q = 0 := Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hQ_deg)
    refine ⟨1, by simp, HasParity.one.mod_two (by decide), by simp [hQ0]⟩
  have hQ_nat := Polynomial.natDegree_le_pred_of_degree_lt hQ_deg
  set R : Polynomial ℂ := (1 - X ^ 2) * (Q * starPoly Q)
  obtain ⟨hcomp_map, hH_deg, hH_nn, hH_np⟩ := contract_two_one_sub (k := k)
    (by simp only [R, starPoly_mul, starPoly_sub, starPoly_one, starPoly_pow, starPoly_X,
      starPoly_starPoly, mul_comm (starPoly Q) Q] : starPoly R = R)
    (((HasParity.one.sub hasParity_X_sq).mul (hQ_par.mul hQ_par.starPoly)).mod_two (by omega))
    (Polynomial.natDegree_mul_le.trans (by
      have h1x : (1 - X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
      have hm := Polynomial.natDegree_mul_le (p := Q) (q := starPoly Q)
      rw [starPoly_natDegree] at hm
      omega))
  set H : Polynomial ℝ := (rePoly (1 - R)).contract 2
  have hR_re : ∀ {y : ℝ}, 0 ≤ y → (R.eval (Real.sqrt y : ℂ)).re =
      (1 - y) * ‖Q.eval (Real.sqrt y : ℂ)‖ ^ 2 := fun hy => by
    simp only [R, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_mul_star_ofReal,
      ← Complex.ofReal_pow, Real.sq_sqrt hy, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hH_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H.eval y := fun y hy => by
    rw [hH_nn y hy.1, hR_re hy.1]
    have hle := hQ_le (Real.sqrt y) ⟨by linarith [Real.sqrt_nonneg y],
      Real.sqrt_one ▸ Real.sqrt_le_sqrt hy.2⟩
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hle 2
    rw [mul_pow, Real.sq_sqrt (by linarith [Real.sq_sqrt hy.1, hy.2]), Real.sq_sqrt hy.1] at hsq
    linarith
  have hH_ge1 : ∀ y : ℝ, 1 ≤ y → 0 ≤ H.eval y := fun y hy => by
    rw [hH_nn y (by linarith), hR_re (by linarith)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - y ≤ 0)
      (sq_nonneg ‖Q.eval ((Real.sqrt y : ℝ) : ℂ)‖)]
  have hH_le0 : ∀ y ≤ (0 : ℝ), (Even k → 0 ≤ H.eval y) ∧ (Odd k → H.eval y ≤ 0) := fun y hy => by
    have hx_sq : (1 : ℂ) - (Complex.I * (Real.sqrt (-y) : ℂ)) ^ 2 =
        ((1 + Real.sqrt (-y) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
      push_cast
      ring
    rw [hH_np y hy]
    simp only [R, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_mul_star_I_mul hQ_par, hx_sq]
    refine ⟨fun hk_ev => ?_, fun hk_odd => ?_⟩
    · have hk0 : k % 2 = 0 := Nat.even_iff.mp hk_ev
      simp only [show (k + 1) % 2 ≠ 0 by omega, ↓reduceIte, neg_one_mul, mul_neg,
        Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + Real.sqrt (-y) ^ 2)
        (sq_nonneg ‖Q.eval (Complex.I * (Real.sqrt (-y) : ℂ))‖)]
    · have hk1 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
      simp only [show (k + 1) % 2 = 0 by omega, ↓reduceIte, one_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      linarith [hQ_imag hk_odd (Real.sqrt (-y))]
  obtain ⟨P, hP_deg, hP_par, hP_eq⟩ := exists_mul_star_of_parity hH_deg
    (fun hmod y => if hy0 : y ≤ 0 then (hH_le0 y hy0).1 (Nat.even_iff.mpr hmod)
      else if hy1 : y ≤ 1 then hH_01 y ⟨by linarith, hy1⟩ else hH_ge1 y (by linarith))
    (fun hmod => ⟨le_antisymm ((hH_le0 0 le_rfl).2 (Nat.odd_iff.mpr (by omega)))
        (hH_01 0 ⟨le_rfl, zero_le_one⟩),
      fun y hy => if hy1 : y ≤ 1 then hH_01 y ⟨hy.le, hy1⟩ else hH_ge1 y (by linarith),
      fun y hy => (hH_le0 y hy.le).2 (Nat.odd_iff.mpr (by omega))⟩)
  refine ⟨P, hP_deg, hP_par, ?_⟩
  rw [hP_eq, hcomp_map]
  exact sub_add_cancel _ _

/-- Characterization of complex QSP complementary polynomials `Q` ([GilyenSuLowWiebe2019],
Theorem 4, second equivalence). -/
theorem exists_P_iff_of_Q (k : ℕ) (Q : Polynomial ℂ) :
    (Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
      ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ HasParity P k ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1) ↔
      Q.degree < (k : WithBot ℕ) ∧ HasParity Q (k + 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ≤ 1) ∧
        (Odd k → ∀ x : ℝ, 1 ≤ (1 + x ^ 2) * ‖Q.eval (Complex.I * (x : ℂ))‖ ^ 2) := by
  constructor
  · rintro ⟨hQ_deg, hQ_par, P, _, hP_par, hid⟩
    refine ⟨hQ_deg, hQ_par, fun x hx => ?_, fun hk_odd x => ?_⟩
    · have hev := qspPair_norm_sq_eq_one_of_poly hid x
      have hsq : (Real.sqrt (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
        nlinarith [sq_nonneg ‖P.eval (x : ℂ)‖]
      nlinarith [Real.sqrt_nonneg (1 - x ^ 2), norm_nonneg (Q.eval (x : ℂ))]
    · have hev := congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hid
      have hmod_P : k % 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hk_odd; omega
      have hmod_Q : (k + 1) % 2 = 0 := by obtain ⟨m, rfl⟩ := hk_odd; omega
      have hI2 : (Complex.I * (x : ℂ)) ^ 2 = -((x ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
        eval_mul_star_I_mul hP_par, eval_mul_star_I_mul hQ_par,
        ite_eq_right_iff.mpr (fun h => absurd h hmod_P), hmod_Q, ↓reduceIte, neg_one_mul,
        one_mul, hI2] at hev
      norm_cast at hev
      nlinarith [sq_nonneg ‖P.eval (Complex.I * (x : ℂ))‖]
  · rintro ⟨hQ_deg, hQ_par, hQ_le, hQ_imag⟩
    exact ⟨hQ_deg, hQ_par, exists_P_of_Q k Q hQ_deg hQ_par hQ_le hQ_imag⟩

end Theorem4

/-! ### Lemma 6 and Theorem 5: Real-Part QSP Completion -/

section Lemma6AndTheorem5

private lemma brahmagupta_X_mul_sq {A₁ B₁ A₂ B₂ : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hA₁ : 2 * A₁.natDegree ≤ d₁) (hB₁ : B₁ = 0 ∨ 2 * B₁.natDegree + 1 ≤ d₁)
    (hA₂ : 2 * A₂.natDegree ≤ d₂) (hB₂ : B₂ = 0 ∨ 2 * B₂.natDegree + 1 ≤ d₂) (hd : 1 ≤ d₁ + d₂) :
    let A := A₁ * A₂ - X * B₁ * B₂
    let B := A₁ * B₂ + B₁ * A₂
    (A₁ ^ 2 + X * B₁ ^ 2) * (A₂ ^ 2 + X * B₂ ^ 2) = A ^ 2 + X * B ^ 2 ∧
      2 * A.natDegree ≤ d₁ + d₂ ∧ (B = 0 ∨ 2 * B.natDegree + 1 ≤ d₁ + d₂) := by
  refine ⟨by ring, ?_, Or.inr ?_⟩
  · have hm := Polynomial.natDegree_mul_le (p := A₁) (q := A₂)
    have hxb : 2 * (X * B₁ * B₂).natDegree ≤ d₁ + d₂ := by
      rcases hB₁ with rfl | hb1
      · simp
      · rcases hB₂ with rfl | hb2
        · simp
        · have hm₁ := Polynomial.natDegree_mul_le (p := X * B₁) (q := B₂)
          have hm₂ := Polynomial.natDegree_mul_le (p := X) (q := B₁)
          have hX := Polynomial.natDegree_X_le (R := ℝ)
          omega
    have hs := Polynomial.natDegree_sub_le (A₁ * A₂) (X * B₁ * B₂)
    omega
  · have h1 : 2 * (A₁ * B₂).natDegree + 1 ≤ d₁ + d₂ := by
      rcases hB₂ with rfl | hb2
      · simpa using hd
      · have hm := Polynomial.natDegree_mul_le (p := A₁) (q := B₂)
        omega
    have h2 : 2 * (B₁ * A₂).natDegree + 1 ≤ d₁ + d₂ := by
      rcases hB₁ with rfl | hb1
      · simpa using hd
      · have hm := Polynomial.natDegree_mul_le (p := B₁) (q := A₂)
        omega
    have ha := Polynomial.natDegree_add_le (A₁ * B₂) (B₁ * A₂)
    omega

/-- Every real polynomial nonnegative on `[0, ∞)` is of the form `A^2 + X * B^2` with
`2 * deg A ≤ deg H` and `2 * deg B + 1 ≤ deg H` (or `B = 0`). -/
private lemma nonneg_Ici_eq_sq_add_X_mul_sq :
    ∀ (n : ℕ) (H : Polynomial ℝ), H.natDegree ≤ n → (∀ y : ℝ, 0 ≤ y → 0 ≤ H.eval y) →
      ∃ A B : Polynomial ℝ, H = A ^ 2 + X * B ^ 2 ∧
        2 * A.natDegree ≤ H.natDegree ∧ (B = 0 ∨ 2 * B.natDegree + 1 ≤ H.natDegree)
  | 0, H, hn, hH => by
      set c := H.coeff 0
      have hC : H = C c := Polynomial.eq_C_of_natDegree_le_zero hn
      refine ⟨C (Real.sqrt c), 0, ?_, by simp, Or.inl rfl⟩
      rw [hC, zero_pow two_ne_zero, mul_zero, add_zero, ← C_pow,
        Real.sq_sqrt (by simpa [hC] using hH 0 le_rfl)]
  | n + 1, H, hn, hH => by
      by_cases hdeg : H.natDegree ≤ n
      · exact nonneg_Ici_eq_sq_add_X_mul_sq n H hdeg hH
      have hH_deg : H.natDegree = n + 1 := by omega
      have hH_ne : H ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
      obtain ⟨z, hz⟩ := Complex.exists_root (by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofRealHom.injective,
          Polynomial.degree_eq_natDegree hH_ne, hH_deg]
        exact_mod_cast Nat.succ_pos n : 0 < (H.map Complex.ofRealHom).degree)
      have step_factor : ∀ {K A₀ B₀ H₁ : Polynomial ℝ}, H = K * H₁ → 1 ≤ K.natDegree →
          K = A₀ ^ 2 + X * B₀ ^ 2 → 2 * A₀.natDegree ≤ K.natDegree →
          (B₀ = 0 ∨ 2 * B₀.natDegree + 1 ≤ K.natDegree) → (∀ y : ℝ, 0 ≤ y → 0 ≤ H₁.eval y) →
          ∃ A B : Polynomial ℝ, H = A ^ 2 + X * B ^ 2 ∧ 2 * A.natDegree ≤ H.natDegree ∧
            (B = 0 ∨ 2 * B.natDegree + 1 ≤ H.natDegree) := by
        intro K A₀ B₀ H₁ hH_eq hK_pos hK_sq hA₀ hB₀ hH₁_nn
        have hdeg_eq := hH_eq ▸ Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt
          (n := 0) (by omega)) fun h => hH_ne (hH_eq.trans (h ▸ mul_zero K))
        obtain ⟨A₁, B₁, hH₁_eq, hA₁, hB₁⟩ := nonneg_Ici_eq_sq_add_X_mul_sq n H₁ (by omega) hH₁_nn
        obtain ⟨hprod, hA, hB⟩ := brahmagupta_X_mul_sq hA₀ hB₀ hA₁ hB₁ (by omega)
        exact ⟨_, _, by rw [hH_eq, hK_sq, hH₁_eq, hprod], by omega, hB.imp id fun h => by omega⟩
      by_cases hzim : z.im = 0
      · set r := z.re
        have hr_root : H.IsRoot r := Complex.ofRealHom.injective <| by
          rw [← Polynomial.eval_map_apply,
            show Complex.ofRealHom r = z from Complex.ext rfl hzim.symm]
          exact hz
        rcases lt_trichotomy r 0 with hr_neg | hr0 | hr_pos
        · obtain ⟨H₁, hH_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
          refine step_factor (K := X - C r) (A₀ := C (Real.sqrt (-r))) (B₀ := 1) hH_eq
            (by rw [Polynomial.natDegree_X_sub_C]) (by rw [← C_pow, Real.sq_sqrt (by linarith),
              C_neg, one_pow, mul_one, add_comm, sub_eq_add_neg]) (by simp) (Or.inr (by simp))
            fun y hy => nonneg_of_mul_nonneg_right (by simpa [hH_eq] using hH y hy)
              (by simp [show 0 < y - r by linarith])
        · obtain ⟨H₁, hH_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (hr0 ▸ hr_root)
          rw [C_0, sub_zero] at hH_eq
          refine step_factor (K := X) (A₀ := 0) (B₀ := 1) hH_eq (by simp) (by ring) (by simp)
            (Or.inr (by simp)) fun y hy => eval_nonneg_of_punctured_Ioo (a := 0)
              (b := max 1 (y + 1)) ⟨hy, by simp⟩ (by positivity) fun t ht _ =>
                nonneg_of_mul_nonneg_right (by simpa [hH_eq] using hH t ht.1.le) ht.1
        · obtain ⟨H₁, hH_eq, hH₁_nn⟩ := nonneg_dvd_sq_sub_C (a := 0) (b := r + 1)
            hr_pos (by linarith) (fun y hy => hH y hy.1.le) hH hr_root
          exact step_factor (K := (X - C r) ^ 2) (A₀ := X - C r) (B₀ := 0) hH_eq
            (by simp [Polynomial.natDegree_pow]) (by simp) (by simp [Polynomial.natDegree_pow])
            (Or.inl rfl) hH₁_nn
      · obtain ⟨H₁, hH_eq, hQ₂_deg, _, hH₁_nn⟩ := nonneg_complex_quadratic_dvd hz hzim
        refine step_factor (K := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)) (A₀ := X - C ‖z‖)
          (B₀ := C (Real.sqrt (2 * (‖z‖ - z.re)))) hH_eq (by omega) ?_
          (by rw [hQ₂_deg, Polynomial.natDegree_X_sub_C])
          (Or.inr (by rw [hQ₂_deg, Polynomial.natDegree_C]; omega)) fun y hy =>
            hH₁_nn y (hH y hy)
        rw [← C_pow, Real.sq_sqrt (by linarith [Complex.abs_re_le_norm z, le_abs_self z.re])]
        simp only [map_mul, map_sub, map_ofNat, C_pow]
        ring

private noncomputable def homogPair (m : ℕ) (s : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1), C (Q.coeff i) * X ^ i * (1 + C s * X) ^ (m - i)

private lemma homogPair_natDegree_le (m : ℕ) (s : ℝ) (Q : Polynomial ℝ) :
    (homogPair m s Q).natDegree ≤ m := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have h1sx : (1 + C s * X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])))
  have hpow : ((1 + C s * X : Polynomial ℝ) ^ (m - i)).natDegree ≤ m - i :=
    (Polynomial.natDegree_pow_le (p := 1 + C s * X) (n := m - i)).trans
      ((Nat.mul_le_mul_left (m - i) h1sx).trans_eq (mul_one _))
  have hcx : (C (Q.coeff i) * X ^ i).natDegree ≤ i :=
    (Polynomial.natDegree_C_mul_le (Q.coeff i) (X ^ i)).trans_eq (Polynomial.natDegree_X_pow i)
  exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma homogPair_eval {m : ℕ} (s : ℝ) {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ m)
    {y : ℝ} (hy : 1 + s * y ≠ 0) :
    (homogPair m s Q).eval y = (1 + s * y) ^ m * Q.eval (y / (1 + s * y)) := by
  rw [homogPair, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self m)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  have hsplit : (1 + s * y) ^ m = (1 + s * y) ^ i * (1 + s * y) ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)]
  rw [mul_left_comm ((1 + s * y) ^ m), hsplit, div_pow]
  field_simp [hy]

private lemma homogPair_neg_one_sq_eval {m : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ m)
    {y : ℝ} (hy : y ≠ 1) :
    (homogPair m (-1) Q).eval y ^ 2 = (1 - y) ^ (2 * m) * Q.eval (y / (1 - y)) ^ 2 := by
  have hy1 : 1 + (-1 : ℝ) * y ≠ 0 := fun h => hy (by linarith)
  rw [homogPair_eval (-1) hdeg hy1, mul_pow, ← pow_mul, mul_comm m 2]
  simp [sub_eq_add_neg]

/-- Markov–Lukács decomposition on `[0, 1]`: a polynomial `H` of degree `≤ k` nonnegative on
`[0, 1]` writes as `B₀^2 + X * (1 - X) * C₀^2` (`k = 2m`) or `X * B₀^2 + (1 - X) * C₀^2`
(`k = 2m + 1`). -/
private lemma nonneg_Icc_zero_one_eq (k : ℕ) (H : Polynomial ℝ) (hH_deg : H.natDegree ≤ k)
    (hH_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H.eval y) :
    (∀ m, k = 2 * m → ∃ B₀ C₀ : Polynomial ℝ, H = B₀ ^ 2 + X * (1 - X) * C₀ ^ 2 ∧
      B₀.natDegree ≤ m ∧ (m = 0 → C₀ = 0) ∧ (1 ≤ m → C₀.natDegree ≤ m - 1)) ∧
    (∀ m, k = 2 * m + 1 → ∃ B₀ C₀ : Polynomial ℝ, H = X * B₀ ^ 2 + (1 - X) * C₀ ^ 2 ∧
      B₀.natDegree ≤ m ∧ C₀.natDegree ≤ m) := by
  set G₀ : Polynomial ℝ := homogPair k 1 H
  have hG₀_deg : G₀.natDegree ≤ k := homogPair_natDegree_le k 1 H
  obtain ⟨Q₁, Q₂, hG₀_eq, hQ₁_deg, hQ₂_deg⟩ :=
    nonneg_Ici_eq_sq_add_X_mul_sq k G₀ hG₀_deg fun t ht => by
    have h1t : 0 < 1 + 1 * t := by linarith
    rw [homogPair_eval 1 hH_deg h1t.ne']
    exact mul_nonneg (pow_nonneg h1t.le _)
      (hH_01 _ ⟨div_nonneg ht h1t.le, (div_le_one h1t).mpr (by linarith)⟩)
  have hH_pt : ∀ y ∈ Set.Ioo (0 : ℝ) 1, H.eval y = (1 - y) ^ k *
      (Q₁.eval (y / (1 - y)) ^ 2 + (y / (1 - y)) * Q₂.eval (y / (1 - y)) ^ 2) := fun y hy => by
    have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
    have ht1 : 1 + 1 * (y / (1 - y)) = (1 - y)⁻¹ := by field_simp [hy1]; ring
    have hGt := congrArg (Polynomial.eval (y / (1 - y))) hG₀_eq
    rw [homogPair_eval 1 hH_deg (by rw [ht1]; exact inv_ne_zero hy1),
      show y / (1 - y) / (1 + 1 * (y / (1 - y))) = y by rw [ht1]; field_simp [hy1],
      ht1, inv_pow, eval_add, eval_pow, eval_mul, eval_X, eval_pow] at hGt
    have hmul := congrArg ((1 - y) ^ k * ·) hGt
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy1), one_mul] at hmul
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · subst hm
    have hQ₁_m : Q₁.natDegree ≤ m := by omega
    have hQ₂_m : Q₂.natDegree ≤ m - 1 := by rcases hQ₂_deg with rfl | h <;> [simp; omega]
    set B₀ := homogPair m (-1) Q₁
    set C₀ := homogPair (m - 1) (-1) Q₂
    refine ⟨B₀, C₀, Polynomial.eq_of_infinite_eval_eq H _ (hinf.mono fun y hy => ?_),
      homogPair_natDegree_le m (-1) Q₁,
      fun hm0 => by subst hm0; rcases hQ₂_deg with rfl | h <;> [simp [C₀, homogPair]; omega],
      fun _ => homogPair_natDegree_le (m - 1) (-1) Q₂⟩
    change H.eval y = (B₀ ^ 2 + X * (1 - X) * C₀ ^ 2).eval y
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_sub, eval_one, hH_pt y hy, B₀, C₀,
      homogPair_neg_one_sq_eval hQ₁_m hy.2.ne, homogPair_neg_one_sq_eval hQ₂_m hy.2.ne]
    rcases m with _ | m'
    · have hQ₂0 : Q₂ = 0 := by rcases hQ₂_deg with rfl | h <;> [rfl; omega]
      simp [hQ₂0]
    · rw [show (1 - y) ^ (2 * (m' + 1)) = (1 - y) ^ 2 * (1 - y) ^ (2 * (m' + 1 - 1)) by
        rw [← pow_add, show 2 + 2 * (m' + 1 - 1) = 2 * (m' + 1) by omega], mul_add]
      congr 1; field_simp [show 1 - y ≠ 0 by linarith [hy.2]]
  · subst hm
    have hQ₁_m : Q₁.natDegree ≤ m := by omega
    have hQ₂_m : Q₂.natDegree ≤ m := by rcases hQ₂_deg with rfl | h <;> [simp; omega]
    refine ⟨homogPair m (-1) Q₂, homogPair m (-1) Q₁,
      Polynomial.eq_of_infinite_eval_eq H _ (hinf.mono fun y hy => ?_),
      homogPair_natDegree_le m (-1) Q₂, homogPair_natDegree_le m (-1) Q₁⟩
    change H.eval y = (X * homogPair m (-1) Q₂ ^ 2 + (1 - X) * homogPair m (-1) Q₁ ^ 2).eval y
    simp only [eval_add, eval_mul, eval_X, eval_pow, eval_sub, eval_one, hH_pt y hy,
      homogPair_neg_one_sq_eval hQ₂_m hy.2.ne, homogPair_neg_one_sq_eval hQ₁_m hy.2.ne]
    rw [show (1 - y) ^ (2 * m + 1) = (1 - y) * (1 - y) ^ (2 * m) by rw [add_comm, pow_add, pow_one]]
    field_simp [show 1 - y ≠ 0 by linarith [hy.2]]
    ring

/-- Real-polynomial SOS decomposition on `[-1, 1]` ([GilyenSuLowWiebe2019], Lemma 6): every even
polynomial `A ∈ ℝ[X]` of degree `≤ 2k` with `0 ≤ A(x)` on `[-1, 1]` decomposes as
`B^2 + (1 - X^2) C^2` with `deg B ≤ k`, `deg C < k`, `HasParity B k`, and
`HasParity C (k + 1)`. -/
theorem even_nonneg_eq_sq_add_one_sub_sq (k : ℕ) (A : Polynomial ℝ) (hA_ev : HasParity A 0)
    (hA_deg : A.natDegree ≤ 2 * k) (hA_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ A.eval x) :
    ∃ B C : Polynomial ℝ,
      A = B ^ 2 + (1 - X ^ 2) * C ^ 2 ∧
        B.natDegree ≤ k ∧ C.degree < (k : WithBot ℕ) ∧
        HasParity B k ∧ HasParity C (k + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    set c := A.coeff 0
    have hA_c : A = C c := Polynomial.eq_C_of_natDegree_le_zero (by simpa using hA_deg)
    refine ⟨C (Real.sqrt c), 0, ?_, by simp, WithBot.bot_lt_coe 0,
      HasParity.const _, HasParity.zero 1⟩
    rw [hA_c, zero_pow two_ne_zero, mul_zero, add_zero, ← C_pow,
      Real.sq_sqrt (by simpa [hA_c] using hA_nonneg 0 ⟨by norm_num, by norm_num⟩)]
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set H := Polynomial.contract 2 A
  have hH_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H.eval y := fun y hy => by
    have hv := hA_nonneg (Real.sqrt y) ⟨by linarith [Real.sqrt_nonneg y],
      by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2⟩
    rwa [← hA_ev.eq_comp_X_sq, Polynomial.eval_comp, Polynomial.eval_X_pow, Real.sq_sqrt hy.1] at hv
  obtain ⟨heven, hodd⟩ :=
    nonneg_Icc_zero_one_eq k H ((contract_two_natDegree_le A).trans (by omega)) hH_01
  have hX : (X : Polynomial ℝ).natDegree = 1 := Polynomial.natDegree_X
  have hcomp_deg : ∀ Q : Polynomial ℝ, (Q.comp (X ^ 2)).natDegree ≤ Q.natDegree * 2 := fun Q =>
    Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_pow])
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨B₀, C₀, hH_eq, hB₀, _, hC₀⟩ := heven m (by omega)
    refine ⟨B₀.comp (X ^ 2), X * C₀.comp (X ^ 2), ?_,
      (hcomp_deg B₀).trans (by omega),
      lt_of_le_of_lt Polynomial.degree_le_natDegree (by
        have h1 := Polynomial.natDegree_mul_le (p := X) (q := C₀.comp (X ^ 2))
        have h2 := hcomp_deg C₀
        have hC₀' := hC₀ (by omega)
        exact_mod_cast (by omega : _ < k)),
      (hasParity_comp_X_sq B₀).mod_two (by omega),
      (HasParity.X.mul (hasParity_comp_X_sq C₀)).mod_two (by omega)⟩
    rw [← hA_ev.eq_comp_X_sq]
    change H.comp (X ^ 2) = _
    rw [hH_eq]
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring
  · obtain ⟨B₀, C₀, hH_eq, hB₀, hC₀⟩ := hodd m (by omega)
    refine ⟨X * B₀.comp (X ^ 2), C₀.comp (X ^ 2), ?_,
      Polynomial.natDegree_mul_le.trans (by have := hcomp_deg B₀; omega),
      lt_of_le_of_lt Polynomial.degree_le_natDegree (by
        have := hcomp_deg C₀
        exact_mod_cast (by omega : _ < k)),
      (HasParity.X.mul (hasParity_comp_X_sq B₀)).mod_two (by omega),
      (hasParity_comp_X_sq C₀).mod_two (by omega)⟩
    rw [← hA_ev.eq_comp_X_sq]
    change H.comp (X ^ 2) = _
    rw [hH_eq]
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring

private lemma mul_star_real_add_I_imag (A B : Polynomial ℝ) :
    (A.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom) *
      starPoly (A.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom) =
      (A ^ 2 + B ^ 2).map Complex.ofRealHom := by
  have hstar_map : ∀ F : Polynomial ℝ,
      starPoly (F.map Complex.ofRealHom) = F.map Complex.ofRealHom := fun F => by
    ext i; simp [Polynomial.coeff_map]
  have hIsq : (C Complex.I : Polynomial ℂ) * C (-Complex.I) = 1 := by rw [← C_mul]; simp
  rw [starPoly_add, starPoly_mul, starPoly_C, hstar_map, hstar_map,
    show star Complex.I = -Complex.I by simp,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_pow]
  calc (A.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom) *
          (A.map Complex.ofRealHom + C (-Complex.I) * B.map Complex.ofRealHom)
      = (A.map Complex.ofRealHom) ^ 2 +
          (C Complex.I + C (-Complex.I)) * (A.map Complex.ofRealHom * B.map Complex.ofRealHom) +
          (C Complex.I * C (-Complex.I)) * (B.map Complex.ofRealHom) ^ 2 := by ring
    _ = (A.map Complex.ofRealHom) ^ 2 + (B.map Complex.ofRealHom) ^ 2 := by
        rw [← C_add, add_neg_cancel, C_0, zero_mul, add_zero, hIsq, one_mul]

/-- Real-part QSP completion ([GilyenSuLowWiebe2019], Theorem 5): given real polynomials `P_R, Q_R`
with `deg P_R ≤ k`, `deg Q_R < k`, parities `k mod 2` and `(k + 1) mod 2`, and
`P_R(x)^2 + (1 - x^2) Q_R(x)^2 ≤ 1` on `[-1, 1]`, there exists a Theorem 3 complex QSP pair
`(P, Q)` with `rePoly P = P_R` and `rePoly Q = Q_R`. -/
theorem exists_complex_qsp_of_real (k : ℕ) (P_R Q_R : Polynomial ℝ) (hP_deg : P_R.natDegree ≤ k)
    (hQ_deg : Q_R.degree < (k : WithBot ℕ)) (hP_par : HasParity P_R k)
    (hQ_par : HasParity Q_R (k + 1))
    (hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P_R.eval x ^ 2 + (1 - x ^ 2) * Q_R.eval x ^ 2 ≤ 1) :
    ∃ P Q : Polynomial ℂ,
      P.natDegree ≤ k ∧ Q.degree < (k : WithBot ℕ) ∧
        HasParity P k ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 ∧
        rePoly P = P_R ∧ rePoly Q = Q_R := by
  set A : Polynomial ℝ := 1 - P_R ^ 2 - (1 - X ^ 2) * Q_R ^ 2
  have hA_ev : HasParity A 0 := by
    have hp2 : HasParity (P_R ^ 2) 0 := by rw [sq]; exact (hP_par.mul hP_par).mod_two (by omega)
    have hq2 : HasParity ((1 - X ^ 2) * Q_R ^ 2) 0 := by
      rw [sq Q_R]
      exact ((HasParity.one.sub hasParity_X_sq).mul
        ((hQ_par.mul hQ_par).mod_two (by omega : (k + 1 + (k + 1)) % 2 = 0 % 2))).mod_two
        (by decide)
    exact (HasParity.one.sub hp2).sub hq2
  have hA_deg : A.natDegree ≤ 2 * k := by
    have hp2 : (P_R ^ 2).natDegree ≤ 2 * k := (Polynomial.natDegree_pow_le).trans (by omega)
    have hq2 : ((1 - X ^ 2) * Q_R ^ 2).natDegree ≤ 2 * k := by
      by_cases hk0 : k = 0
      · subst hk0; simp [Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hQ_deg)]
      · have hQ_nat := Polynomial.natDegree_le_pred_of_degree_lt hQ_deg
        have h1x : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have hqpow : (Q_R ^ 2).natDegree ≤ 2 * (k - 1) :=
          (Polynomial.natDegree_pow_le).trans (by omega)
        exact (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (by simpa using hp2)) hq2)
  have hA_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ A.eval x := fun x hx => by
    have h := hle x hx; simp only [A, eval_sub, eval_one, eval_pow, eval_mul, eval_X]; linarith
  obtain ⟨B, C_poly, hA_eq, hB_deg, hC_deg, hB_par, hC_par⟩ :=
    even_nonneg_eq_sq_add_one_sub_sq k A hA_ev hA_deg hA_nonneg
  set P : Polynomial ℂ := P_R.map Complex.ofRealHom + C Complex.I * B.map Complex.ofRealHom
  set Q : Polynomial ℂ := Q_R.map Complex.ofRealHom + C Complex.I * C_poly.map Complex.ofRealHom
  refine ⟨P, Q, ?_, ?_, hP_par.map_ofReal.add (hB_par.map_ofReal.C_mul Complex.I),
    hQ_par.map_ofReal.add (hC_par.map_ofReal.C_mul Complex.I), ?_,
    by ext i; simp [P, Polynomial.coeff_map, Polynomial.coeff_C_mul],
    by ext i; simp [Q, Polynomial.coeff_map, Polynomial.coeff_C_mul]⟩
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_map_le).trans hP_deg)
        ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_map_le).trans hB_deg)))
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (lt_of_le_of_lt Polynomial.degree_map_le hQ_deg) ?_)
    rw [Polynomial.C_mul']
    exact (Polynomial.degree_smul_le _ _).trans_lt (lt_of_le_of_lt Polynomial.degree_map_le hC_deg)
  · have hsum : P_R ^ 2 + B ^ 2 + (1 - X ^ 2) * (Q_R ^ 2 + C_poly ^ 2) = 1 := by
      have hA_def : A = 1 - P_R ^ 2 - (1 - X ^ 2) * Q_R ^ 2 := rfl
      rw [hA_eq] at hA_def; linear_combination hA_def
    have h1x : (1 - X ^ 2 : Polynomial ℝ).map Complex.ofRealHom = 1 - X ^ 2 := by
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    rw [mul_star_real_add_I_imag P_R B, mul_star_real_add_I_imag Q_R C_poly, ← h1x,
      ← Polynomial.map_mul, ← Polynomial.map_add, hsum, Polynomial.map_one]

/-- Equivalence characterizing real-part QSP pairs `(P_R, Q_R)` ([GilyenSuLowWiebe2019],
Theorem 5). -/
theorem exists_complex_qsp_of_real_iff (k : ℕ) (P_R Q_R : Polynomial ℝ) :
    (∃ P Q : Polynomial ℂ,
      P.natDegree ≤ k ∧ Q.degree < (k : WithBot ℕ) ∧
        HasParity P k ∧ HasParity Q (k + 1) ∧
        P * starPoly P + (1 - X ^ 2) * (Q * starPoly Q) = 1 ∧
        rePoly P = P_R ∧ rePoly Q = Q_R) ↔
      P_R.natDegree ≤ k ∧ Q_R.degree < (k : WithBot ℕ) ∧
        HasParity P_R k ∧ HasParity Q_R (k + 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, P_R.eval x ^ 2 + (1 - x ^ 2) * Q_R.eval x ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨P, Q, hP_deg, hQ_deg, hP_par, hQ_par, hid, rfl, rfl⟩
    refine ⟨?_, ?_, hP_par.rePoly, hQ_par.rePoly, fun x hx => ?_⟩
    · refine (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_).trans hP_deg
      rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Complex.zero_re]
    · refine lt_of_le_of_lt ((Polynomial.degree_le_iff_coeff_zero _ _).mpr fun m hm => ?_) hQ_deg
      rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_degree_lt hm, Complex.zero_re]
    · have hev := qspPair_norm_sq_eq_one_of_poly hid x
      have hre : ∀ F : Polynomial ℂ, (rePoly F).eval x ^ 2 ≤ ‖F.eval (x : ℂ)‖ ^ 2 := fun F => by
        rw [eval_ofReal_eq_rePoly_add_I_imPoly F x, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, sub_self, add_zero, Complex.add_im, Complex.mul_im, one_mul,
          zero_add]
        linarith [sq_nonneg ((imPoly F).eval x)]
      nlinarith [mul_le_mul_of_nonneg_left (hre Q) (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2]),
        hre P]
  · rintro ⟨hP_deg, hQ_deg, hP_par, hQ_par, hle⟩
    exact exists_complex_qsp_of_real k P_R Q_R hP_deg hQ_deg hP_par hQ_par hle

end Lemma6AndTheorem5

end Cslib.Quantum.QSVT
