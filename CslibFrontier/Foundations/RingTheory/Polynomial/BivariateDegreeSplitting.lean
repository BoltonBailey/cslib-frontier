/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate (Mathlib, bivariate polynomials)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Splitting a univariate degree bound into two variables

Repeated division by a positive-degree polynomial `q` writes `p(X) = Q(X, q(X))`.
The coefficients of `Q` as a polynomial in its second variable have degree below
the degree of `q`, and its second-variable degree is the quotient of the degrees.
This is the algebraic step in [BenSassonSudan2008], §6.1, Proposition 6.3, used to
replace the degree bound of a Reed–Solomon word by two separate degree bounds.
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Polynomial

open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

private theorem eval_ne_zero_and_natDegree_div {q : F[X]} (hq : 0 < q.natDegree)
    (Q : F[X][Y]) (hQ : Q ≠ 0) (hcoeff : ∀ i, (Q.coeff i).degree < q.degree) :
    Q.eval q ≠ 0 ∧ (Q.eval q).natDegree / q.natDegree = Q.natDegree := by
  by_cases htail : Q.divX = 0
  · have hconst := divX_eq_zero_iff.mp htail
    have hne : Q.coeff 0 ≠ 0 := by
      intro hz
      exact hQ (hconst.trans (hz ▸ C_0))
    have hdeg : (Q.coeff 0).natDegree < q.natDegree :=
      natDegree_lt_natDegree hne (hcoeff 0)
    rw [hconst, eval_C, natDegree_C, Nat.div_eq_of_lt hdeg]
    exact ⟨hne, rfl⟩
  have hnd : Q.natDegree = Q.divX.natDegree + 1 := by
    conv_lhs => rw [← X_mul_divX_add Q]
    rw [natDegree_add_C, natDegree_X_mul htail]
  have ⟨hne, hdeg⟩ := eval_ne_zero_and_natDegree_div hq Q.divX htail
    (fun i => by simpa only [coeff_divX] using hcoeff (i + 1))
  have hqne : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  have hlt : (Q.coeff 0).degree < (q * Q.divX.eval q).degree :=
    (hcoeff 0).trans_le (degree_le_mul_left q hne)
  have heval : Q.eval q = q * Q.divX.eval q + Q.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add Q]
    rw [eval_add, eval_mul, eval_X, eval_C]
  rw [heval]
  refine ⟨ne_zero_of_degree_gt (n := ⊥) ?_, ?_⟩
  · rw [degree_add_eq_left_of_degree_lt hlt]
    exact bot_le.trans_lt hlt
  · rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_mul hqne hne,
      Nat.add_comm q.natDegree, Nat.add_div_right _ hq, hdeg, hnd]
termination_by Q.natDegree
decreasing_by omega

private theorem exists_eval_eq_of_coeff_degree_lt {q : F[X]} (hq : 0 < q.natDegree)
    (p : F[X]) : ∃ Q : F[X][Y], Q.eval q = p ∧ ∀ i, (Q.coeff i).degree < q.degree := by
  have hqd := natDegree_pos_iff_degree_pos.mp hq
  have hqne : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  by_cases hdeg : p.degree < q.degree
  · refine ⟨C p, eval_C, fun i => ?_⟩
    cases i with
    | zero => simpa only [coeff_C_zero] using hdeg
    | succ i =>
      rw [coeff_C_succ, degree_zero]
      exact bot_le.trans_lt hqd
  have hp : p ≠ 0 := by
    intro hz
    exact hdeg (by rw [hz, degree_zero]; exact bot_le.trans_lt hqd)
  have hlt : (p / q).natDegree < p.natDegree := by
    exact natDegree_lt_natDegree
      (mt (Polynomial.div_eq_zero_iff hqne).mp hdeg) (degree_div_lt hp hqd)
  obtain ⟨Q, heval, hcoeff⟩ := exists_eval_eq_of_coeff_degree_lt hq (p / q)
  refine ⟨X * Q + C (p % q), ?_, fun i => ?_⟩
  · rw [eval_add, eval_mul, eval_X, eval_C, heval, EuclideanDomain.div_add_mod]
  · cases i with
    | zero => simpa only [coeff_add, coeff_X_mul_zero, coeff_C_zero, zero_add] using
        degree_mod_lt p hqne
    | succ i => simpa only [coeff_add, coeff_X_mul, coeff_C_succ, add_zero] using hcoeff i
termination_by p.natDegree

/-- Substitution into the second variable scales the degree cutoff by `q.natDegree`
when all first-variable coefficients have degree below `q.degree`. -/
theorem degree_eval_lt_mul_iff {q : F[X]} (hq : 0 < q.natDegree) (Q : F[X][Y])
    (hcoeff : ∀ i, (Q.coeff i).degree < q.degree) (k : ℕ) :
    (Q.eval q).degree < ↑(q.natDegree * k) ↔ Q.degree < ↑k := by
  by_cases hz : Q = 0
  · simp only [hz, eval_zero, degree_zero, Nat.cast_withBot, WithBot.bot_lt_coe]
  obtain ⟨heval, hdiv⟩ := eval_ne_zero_and_natDegree_div hq Q hz hcoeff
  simp only [degree_eq_natDegree heval, degree_eq_natDegree hz, Nat.cast_withBot,
    WithBot.coe_lt_coe]
  rw [← hdiv, Nat.div_lt_iff_lt_mul hq, Nat.mul_comm k]

/-- The representation `p(X) = Q(X, q(X))` with all first-variable degrees below
`q.degree` is unique. Its degree in the second variable is the integer quotient of the
original degree by `q.natDegree`. Natural degree uses zero for the zero polynomial. -/
theorem existsUnique_eval_eq_of_natDegree_pos {q : F[X]} (hq : 0 < q.natDegree)
    (p : F[X]) : ∃! Q : F[X][Y],
      Q.eval q = p ∧ Q.natDegree = p.natDegree / q.natDegree ∧
        ∀ i, (Q.coeff i).degree < q.degree := by
  obtain ⟨Q, heval, hcoeff⟩ := exists_eval_eq_of_coeff_degree_lt hq p
  have hnd : Q.natDegree = p.natDegree / q.natDegree := by
    by_cases hz : Q = 0
    · rw [hz, eval_zero] at heval
      simp [hz, ← heval]
    · rw [← heval]
      exact (eval_ne_zero_and_natDegree_div hq Q hz hcoeff).2.symm
  refine ⟨Q, ⟨heval, hnd, hcoeff⟩, fun R hR => ?_⟩
  by_contra hne
  have hbound (i : ℕ) : ((R - Q).coeff i).degree < q.degree := by
    rw [coeff_sub]
    exact (degree_sub_le _ _).trans_lt (max_lt (hR.2.2 i) (hcoeff i))
  have hz : (R - Q).eval q = 0 := by rw [eval_sub, hR.1, heval, sub_self]
  exact (eval_ne_zero_and_natDegree_div hq _ (sub_ne_zero.mpr hne) hbound).1 hz

end Cslib.ForMathlib.Polynomial
