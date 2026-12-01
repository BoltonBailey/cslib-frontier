/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.KoiranSequence
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Koiran's zero-avoiding sequence and arithmetic circuit

Ordinary-import client tests exercising `koiranSeq`, `eval_koiranSeq_ne_zero`,
`koiranSeqCircuit`, `eval_koiranSeqCircuit`, `size_koiranSeqCircuit_le`, and
`koiranSeq_mem_of_dense_of_sign_determined` on nontrivial concrete and boundary instances.
-/

public section

namespace CslibFrontierTests.KoiranSequence

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Concrete sequence values and boundary monotonicity -/

/-- Concrete entries of `koiranSeq 1 2`: `α_0 = 2`, `α_1 = 25`, `α_2 = 11251`. -/
theorem koiranSeq_one_two_values :
    koiranSeq 1 2 0 = 2 ∧ koiranSeq 1 2 1 = 25 ∧ koiranSeq 1 2 2 = 11251 := by
  decide

/-- Boundary `D = 0`: `koiranSeq 2 0` is `4, 5, 5, …` and monotone without a `1 ≤ D` guard. -/
theorem koiranSeq_two_zero_boundary :
    koiranSeq 2 0 0 = 4 ∧ koiranSeq 2 0 1 = 5 ∧ koiranSeq 2 0 0 ≤ koiranSeq 2 0 2 :=
  ⟨rfl, rfl, koiranSeq_mono 2 0 (Nat.zero_le 2)⟩

/-! ### Nontrivial bivariate polynomial zero-avoidance and boundaries -/

private noncomputable abbrev sampleParabola : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 - X 1

private theorem sampleParabola_totalDegree_le : sampleParabola.totalDegree ≤ 2 := by
  rw [sampleParabola, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · rw [← neg_one_mul, ← map_one MvPolynomial.C, ← map_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])

private theorem sampleParabola_coeff_lt (d : Fin 2 →₀ ℕ) :
    |sampleParabola.coeff d| < (2 ^ 1 : ℤ) := by
  change |(X (0 : Fin 2) ^ 2 - X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).coeff d| < 2
  rw [show (X (0 : Fin 2) ^ 2 - X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).coeff d =
      (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℤ).coeff d -
        (X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).coeff d from
      by simp [AddMonoidAlgebra.coeff_sub],
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X]
  split_ifs <;> decide

/-- Concrete bivariate polynomial `X_0 ^ 2 - X_1 ∈ ℤ[X_0, X_1]` of total degree `2` and
coefficients in `{-1, 0, 1}` is nonzero at `koiranSeq 1 2` (evaluating to `2 ^ 2 - 25 = -21`). -/
theorem eval_koiranSeq_ne_zero_bivariate :
    MvPolynomial.eval (fun j : Fin 2 ↦ (koiranSeq 1 2 j.val : ℤ))
      ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2 - X 1) ≠ 0 := by
  have h0 : sampleParabola ≠ 0 := by
    intro hz
    have hv := congrArg (MvPolynomial.eval ![1, 0]) hz
    norm_num [sampleParabola] at hv
  exact eval_koiranSeq_ne_zero (L := 1) (D := 2) h0 sampleParabola_totalDegree_le
    sampleParabola_coeff_lt

/-- Boundary `k = 0`: a nonzero constant polynomial in `0` variables is nonzero at `koiranSeq`. -/
theorem eval_koiranSeq_ne_zero_zero_vars :
    MvPolynomial.eval (fun j : Fin 0 ↦ (koiranSeq 1 0 j.val : ℤ))
      (C (1 : ℤ) : MvPolynomial (Fin 0) ℤ) ≠ 0 := by
  refine eval_koiranSeq_ne_zero (L := 1) (D := 0) (by simp) (by simp) fun d ↦ ?_
  rw [MvPolynomial.coeff_C]
  split_ifs <;> decide

/-! ### Concrete arithmetic circuit evaluation across semirings and size bounds -/

/-- Exact evaluation and gate-count bound of `koiranSeqCircuit 3 1 2` over `ℤ`,
plus fan-in `≤ 2`. -/
theorem koiranSeqCircuit_three_one_two_int :
    let c := koiranSeqCircuit 3 1 2
    let I := arithInterpretationWith Unit (fun _ ↦ (1 : ℤ))
    c.eval I Fin.elim0 0 = 2 ∧
      c.eval I Fin.elim0 1 = 25 ∧
      c.eval I Fin.elim0 2 = 11251 ∧
      c.size ≤ 16 ∧
      c.FanInAtMost 2 := by
  refine ⟨?_, ?_, ?_, ?_, Circuit.fanInAtMost_two_arith _⟩
  · rw [eval_koiranSeqCircuit]; rfl
  · rw [eval_koiranSeqCircuit]; rfl
  · rw [eval_koiranSeqCircuit]; rfl
  · exact (size_koiranSeqCircuit_le 3 1 2).trans (by decide)

/-- Evaluation over a semiring without subtraction (`ℕ`) at `(k, L, D) = (2, 2, 1)`. -/
theorem koiranSeqCircuit_two_two_one_nat :
    let c := koiranSeqCircuit 2 2 1
    let I := arithInterpretationWith Unit (fun _ ↦ (1 : ℕ))
    c.eval I Fin.elim0 0 = 4 ∧ c.eval I Fin.elim0 1 = 33 ∧ c.size ≤ 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_koiranSeqCircuit]; rfl
  · rw [eval_koiranSeqCircuit]; rfl
  · exact (size_koiranSeqCircuit_le 2 2 1).trans (by decide)

/-- Characteristic-2 boundary: over `ZMod 2`, `koiranSeq 1 2 0 = 0` and `koiranSeq 1 2 1 = 1`,
with output wires certified in bounds by the type of `Circuit`. -/
theorem koiranSeqCircuit_two_one_two_zmod2 :
    let c := koiranSeqCircuit 2 1 2
    let I := arithInterpretationWith Unit (fun _ ↦ (1 : ZMod 2))
    c.eval I Fin.elim0 0 = 0 ∧ c.eval I Fin.elim0 1 = 1 := by
  constructor
  · rw [eval_koiranSeqCircuit]; decide
  · rw [eval_koiranSeqCircuit]; decide

/-- Boundary `(k, L, D) = (2, 0, 0)` evaluates to `(1, 2)` in `ℕ`. -/
theorem koiranSeqCircuit_zero_params :
    let c := koiranSeqCircuit 2 0 0
    let I := arithInterpretationWith Unit (fun _ ↦ (1 : ℕ))
    c.eval I Fin.elim0 0 = 1 ∧ c.eval I Fin.elim0 1 = 2 := by
  constructor
  · rw [eval_koiranSeqCircuit]; rfl
  · rw [eval_koiranSeqCircuit]; rfl

/-! ### Nontrivial generic-point step witness -/

/-- Non-vacuous witness for `koiranSeq_mem_of_dense_of_sign_determined`: the complement of the
parabola `x_0 ^ 2 = x_1` in `ℝ ^ 2` is Euclidean-dense and determined by the sign of
`X_0 ^ 2 - X_1`, so it contains `(koiranSeq 1 2 0, koiranSeq 1 2 1) = (2, 25)`. -/
theorem koiranSeq_mem_parabola_compl :
    (fun j : Fin 2 ↦ (koiranSeq 1 2 j.val : ℝ)) ∈
      {x : Fin 2 → ℝ | x 0 ^ 2 - x 1 ≠ 0} := by
  have heval : ∀ x : Fin 2 → ℝ,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) x sampleParabola = x 0 ^ 2 - x 1 := by
    intro x
    simp [sampleParabola]
  have hdeg : ∀ p ∈ ({sampleParabola} : Finset (MvPolynomial (Fin 2) ℤ)), p.totalDegree ≤ 2 := by
    intro p hp
    rw [Finset.mem_singleton.1 hp]
    exact sampleParabola_totalDegree_le
  have hcoeff : ∀ p ∈ ({sampleParabola} : Finset (MvPolynomial (Fin 2) ℤ)),
      ∀ d, |p.coeff d| < (2 ^ 1 : ℤ) := by
    intro p hp d
    rw [Finset.mem_singleton.1 hp]
    exact sampleParabola_coeff_lt d
  have hdet : ∀ x y : Fin 2 → ℝ,
      (∀ p ∈ ({sampleParabola} : Finset (MvPolynomial (Fin 2) ℤ)),
        SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) =
          SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y p)) →
      (x ∈ {z : Fin 2 → ℝ | z 0 ^ 2 - z 1 ≠ 0} ↔ y ∈ {z : Fin 2 → ℝ | z 0 ^ 2 - z 1 ≠ 0}) := by
    intro x y hsign
    have hs := hsign sampleParabola (Finset.mem_singleton_self _)
    rw [heval x, heval y] at hs
    simp only [Set.mem_ofPred_eq, ne_eq]
    constructor <;> intro hne hzero
    · rw [hzero, sign_zero] at hs
      exact hne (sign_eq_zero_iff.1 hs)
    · rw [hzero, sign_zero] at hs
      exact hne (sign_eq_zero_iff.1 hs.symm)
  have hdense : Dense {x : Fin 2 → ℝ | x 0 ^ 2 - x 1 ≠ 0} := by
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx : x 0 ^ 2 - x 1 = 0
    · refine ⟨![x 0, x 1 + r / 2], ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        fin_cases i
        · simp [hr]
        · change dist (![x 0, x 1 + r / 2] 1) (x 1) < r
          rw [Real.dist_eq]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left]
          rw [abs_of_pos (half_pos hr)]
          linarith
      · simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          ne_eq]
        linarith
    · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  exact koiranSeq_mem_of_dense_of_sign_determined (L := 1) (D := 2) hdeg hcoeff hdet hdense

end CslibFrontierTests.KoiranSequence
