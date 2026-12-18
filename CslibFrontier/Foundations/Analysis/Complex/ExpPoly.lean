/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Foundations.Analysis.Complex.BorelCaratheodoryBall
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-free entire functions of integer-order exponential growth are `exp` of a polynomial

This module proves that any zero-free entire function `H : ℂ → ℂ` with integer-order
exponential growth `‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)` has the form
`H z = Complex.exp (Polynomial.eval z P)` for a polynomial `P : Polynomial ℂ` with
`P.natDegree ≤ n` ([Hadamard1893], §12, eq. (17), pp. 186–187; §14, eq. (18), pp. 187–188).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, module `ExpPoly`), using
`Differentiable.isExactOn_univ`, `borelCaratheodory_closedBall`, and Mathlib's polynomial
Liouville theorem `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow`.

## Main results

* `Cslib.ForMathlib.Complex.exists_cexp_of_differentiable_ne_zero`: every zero-free entire
  function has an entire complex logarithm.
* `Cslib.ForMathlib.Complex.exists_eq_polynomial_eval_of_re_le`: an entire function whose real
  part satisfies `(f z).re ≤ C * (1 + ‖z‖) ^ n` is a polynomial of degree at most `n`
  ([Hadamard1893], §12, eq. (17), pp. 186–187).
* `Cslib.ForMathlib.Complex.zero_free_exp_pow_growth_is_exp_poly`: a zero-free entire function
  with exponential growth `‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)` equals `Complex.exp ∘ P.eval`
  for a polynomial `P` with `P.natDegree ≤ n` ([Hadamard1893], §14, eq. (18), pp. 187–188).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9, 171–215][Hadamard1893]
-/

public section

noncomputable section

namespace Cslib.ForMathlib.Complex

open Asymptotics Bornology Filter Metric Polynomial

/-- Every zero-free entire function `H : ℂ → ℂ` admits an entire logarithm `k` with
`H z = Complex.exp (k z)`. -/
theorem exists_cexp_of_differentiable_ne_zero {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) (hne : ∀ z, H z ≠ 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ∀ z, H z = Complex.exp (k z) := by
  have hderivH : Differentiable ℂ (deriv H) := fun z => (hH.analyticAt z).deriv.differentiableAt
  have hL : Differentiable ℂ (fun z => deriv H z / H z) := hderivH.div hH hne
  obtain ⟨h, hh⟩ := hL.isExactOn_univ
  let k : ℂ → ℂ := fun z => h z - h 0 + Complex.log (H 0)
  have hk_deriv : ∀ z, HasDerivAt k (deriv H z / H z) z := fun z =>
    ((hh z (Set.mem_univ z)).sub_const (h 0)).add_const _
  let g : ℂ → ℂ := fun z => H z * Complex.exp (-k z)
  have hg_deriv : ∀ z, deriv g z = 0 := fun z => by
    have hmul := (hH z).hasDerivAt.mul (hk_deriv z).neg.cexp
    change deriv (H * fun x => Complex.exp ((-k) x)) z = 0
    rw [hmul.deriv]
    field_simp [hne z]
    ring
  have hg_diff : Differentiable ℂ g := hH.mul (fun z => (hk_deriv z).differentiableAt.neg.cexp)
  have hg_const : ∀ z, g z = 1 := fun z => by
    rw [is_const_of_deriv_eq_zero hg_diff hg_deriv z 0]
    simp [g, k, Complex.exp_neg, Complex.exp_log (hne 0), hne 0]
  refine ⟨k, fun z => (hk_deriv z).differentiableAt, fun z => ?_⟩
  have hprod : H z * (Complex.exp (k z))⁻¹ = 1 := by
    simpa [g, Complex.exp_neg] using hg_const z
  exact eq_of_mul_inv_eq_one hprod

/-- An entire function whose real part grows at most like `C * (1 + ‖z‖) ^ n` is a polynomial
of degree at most `n` ([Hadamard1893], §12, eq. (17), pp. 186–187). -/
theorem exists_eq_polynomial_eval_of_re_le {f : ℂ → ℂ} {n : ℕ} {C : ℝ}
    (hf : Differentiable ℂ f) (hre : ∀ z, (f z).re ≤ C * (1 + ‖z‖) ^ n) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ f = P.eval := by
  refine hf.exists_eq_polynomial_eval_of_isBigO_pow ?_
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ 2 * C' * (1 + 2 * (1 + ‖z‖)) ^ n + 3 * ‖f 0‖ := by
    intro z
    let r : ℝ := 1 + ‖z‖
    let R : ℝ := 2 * r
    have hr0 : 0 ≤ r := by positivity
    have hlt : r < R := by dsimp [r, R]; linarith [norm_nonneg z]
    have hre_ball : ∀ w ∈ ball (0 : ℂ) R, (f w).re ≤ C' * (1 + R) ^ n := by
      intro w hw
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
      have h1 : 1 + ‖w‖ ≤ 1 + R := by linarith
      exact (hre w).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 n) hC'))
    have hbc := borelCaratheodory_closedBall hf.differentiableOn hr0 hlt hre_ball
      (z := z) (by dsimp [r]; linarith)
    have hRsub : R - r = r := by dsimp [R]; ring
    have hRadd : R + r = 3 * r := by dsimp [R]; ring
    have hrne : r ≠ 0 := by dsimp [r]; positivity
    calc ‖f z‖
        ≤ 2 * (C' * (1 + R) ^ n) * r / (R - r) + ‖f 0‖ * (R + r) / (R - r) := hbc
      _ = 2 * C' * (1 + 2 * (1 + ‖z‖)) ^ n + 3 * ‖f 0‖ := by
          rw [hRsub, hRadd]
          field_simp [hrne]
          simp only [R, r]
  refine IsBigO.of_bound (2 * C' * 5 ^ n + 3 * ‖f 0‖) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with z hz1
  have h5 : 1 + 2 * (1 + ‖z‖) ≤ 5 * ‖z‖ := by linarith
  have hpow5 : (1 + 2 * (1 + ‖z‖)) ^ n ≤ 5 ^ n * ‖z‖ ^ n := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h5 n
  have h1pow : (1 : ℝ) ≤ ‖z‖ ^ n := one_le_pow₀ hz1
  have h3 : 3 * ‖f 0‖ ≤ 3 * ‖f 0‖ * ‖z‖ ^ n := le_mul_of_one_le_right (by positivity) h1pow
  calc ‖f z‖
      ≤ 2 * C' * (1 + 2 * (1 + ‖z‖)) ^ n + 3 * ‖f 0‖ := hnorm z
    _ ≤ 2 * C' * (5 ^ n * ‖z‖ ^ n) + 3 * ‖f 0‖ * ‖z‖ ^ n := by
        linarith [mul_le_mul_of_nonneg_left hpow5 (by positivity : 0 ≤ 2 * C')]
    _ = (2 * C' * 5 ^ n + 3 * ‖f 0‖) * ‖z ^ n‖ := by
        rw [norm_pow]
        ring

/-- A zero-free entire function `H : ℂ → ℂ` satisfying `‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)`
equals `Complex.exp (Polynomial.eval z P)` for a polynomial `P` with `P.natDegree ≤ n`
([Hadamard1893], §14, eq. (18), pp. 187–188). -/
theorem zero_free_exp_pow_growth_is_exp_poly {H : ℂ → ℂ} {n : ℕ} {C : ℝ}
    (hH : Differentiable ℂ H) (h_nonzero : ∀ z, H z ≠ 0)
    (h_bound : ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P) := by
  obtain ⟨k, hk, hHk⟩ := exists_cexp_of_differentiable_ne_zero hH h_nonzero
  have hk_re : ∀ z, (k z).re ≤ C * (1 + ‖z‖) ^ n := by
    intro z
    rw [← Real.exp_le_exp, ← Complex.norm_exp, ← hHk z]
    exact h_bound z
  obtain ⟨P, hPdeg, rfl⟩ := exists_eq_polynomial_eval_of_re_le hk hk_re
  exact ⟨P, hPdeg, hHk⟩

private example :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2 ∧
      ∀ z, Complex.exp (z ^ 2) = Complex.exp (Polynomial.eval z P) :=
  zero_free_exp_pow_growth_is_exp_poly
    (H := fun z => Complex.exp (z ^ 2)) (n := 2) (C := 1)
    (by fun_prop) (fun z => Complex.exp_ne_zero _) (fun z => by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hsq : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
      have hnorm : ‖z ^ 2‖ ≤ (1 + ‖z‖) ^ 2 := by
        rw [norm_pow]
        nlinarith [norm_nonneg z]
      linarith)

end Cslib.ForMathlib.Complex
