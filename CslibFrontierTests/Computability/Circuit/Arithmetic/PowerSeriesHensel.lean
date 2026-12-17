/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel`

Concrete non-vacuity and boundary witnesses covering:

* Strict matrix-rank drop: `diag(1, X)` over `ℚ⟦X⟧` has rank `1` at `X = 0` and rank `2` over
  `ℚ⸨X⸩`.
* Characteristic-free univariate Hensel lifting: `T² - (1 + X)` lifts root `1` in `ℚ⟦X⟧`, and
  `T² + T + X` lifts root `1` in `(ZMod 2)⟦X⟧` (characteristic `2`).
* Multivariate smooth-zero Hensel lifting over `ℚ` (`f(x, y) = x² - 1 + y`,
  `Q(x, y) = f(x, y) + ε x`).
* Characteristic-2 smooth-zero lifting and Hessian-rank lower-semicontinuity over `ZMod 2`
  (`f(x, y) = x y`, `Q(x, y) = x y + ε`), with explicit Hessian rank `2` at `(0, 1)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.PowerSeriesHensel

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped PowerSeries LaurentSeries

/-! ### 1. Strict matrix-rank drop (`rank 1` at `X = 0` vs `rank 2` over `ℚ⸨X⸩`) -/

private noncomputable def rankDropMatrix : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => PowerSeries.X
    | _, _ => 0

example :
    (rankDropMatrix.map PowerSeries.constantCoeff).rank = 1 ∧
      (rankDropMatrix.map (HahnSeries.ofPowerSeries ℤ ℚ)).rank = 2 := by
  have hL : (rankDropMatrix.map (HahnSeries.ofPowerSeries ℤ ℚ)).rank = 2 := by
    have hdet : (rankDropMatrix.map (HahnSeries.ofPowerSeries ℤ ℚ)).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [rankDropMatrix, Matrix.map_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        map_one, map_zero, one_mul, mul_zero, sub_zero]
      intro h0
      have h1 := congrArg (fun s : ℚ⸨X⸩ => s.coeff ((1 : ℕ) : ℤ)) h0
      rw [HahnSeries.ofPowerSeries_apply_coeff (n := 1), PowerSeries.coeff_X,
        HahnSeries.coeff_zero] at h1
      exact one_ne_zero (by simpa only [↓reduceIte] using h1)
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have h0 : (rankDropMatrix.map PowerSeries.constantCoeff).rank = 1 := by
    have hmat : rankDropMatrix.map PowerSeries.constantCoeff =
        Matrix.of (fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℚ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rankDropMatrix, PowerSeries.constantCoeff_X]
    have hle1 : (rankDropMatrix.map PowerSeries.constantCoeff).rank ≤ 1 := by
      have hfac : rankDropMatrix.map PowerSeries.constantCoeff =
          Matrix.of (fun i (_ : Fin 1) => if i = 0 then (1 : ℚ) else 0) *
            Matrix.of (fun (_ : Fin 1) j => if j = 0 then (1 : ℚ) else 0) := by
        rw [hmat]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      rw [hfac]
      have hle := (Matrix.rank_mul_le_left
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) => if i = 0 then (1 : ℚ) else 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then (1 : ℚ) else 0)).trans
        (Matrix.rank_le_card_width _)
      simpa only [Fintype.card_fin] using hle
    have hne0 : rankDropMatrix.map PowerSeries.constantCoeff ≠ 0 := by
      intro hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [rankDropMatrix] at h00
    have hpos : 0 < (rankDropMatrix.map PowerSeries.constantCoeff).rank :=
      Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hne0)
    omega
  exact ⟨h0, hL⟩

/-! ### 2. Characteristic-free univariate Hensel lifting (`ℚ⟦X⟧` and `(ZMod 2)⟦X⟧`) -/

/-- Lifting root `1` of `T² - (1 + X)` in `ℚ⟦X⟧` yields a formal square root of `1 + X`. -/
example : ∃ u : ℚ⟦X⟧, PowerSeries.constantCoeff u = 1 ∧ u ^ 2 = 1 + PowerSeries.X := by
  let P : Polynomial ℚ⟦X⟧ := Polynomial.X ^ 2 - Polynomial.C (1 + PowerSeries.X)
  have hmap : P.map PowerSeries.constantCoeff = Polynomial.X ^ 2 - 1 := by
    simp [P, PowerSeries.constantCoeff_X]
  have hzero : (P.map PowerSeries.constantCoeff).eval (1 : ℚ) = 0 := by
    rw [hmap]
    norm_num
  have hderiv : (P.map PowerSeries.constantCoeff).derivative.eval (1 : ℚ) ≠ 0 := by
    rw [hmap]
    simp [Polynomial.derivative_pow]
  obtain ⟨u, hu0, hu⟩ := exists_powerSeries_root_of_smooth_univariate P 1 hzero hderiv
  refine ⟨u, hu0, ?_⟩
  simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hu
  exact sub_eq_zero.mp hu

/-- Over characteristic `2` (`ZMod 2`), `T² + T + X` has derivative `1 ≠ 0` at `T = 1` and lifts
to an exact root in `(ZMod 2)⟦X⟧`. -/
example :
    ∃ u : (ZMod 2)⟦X⟧, PowerSeries.constantCoeff u = 1 ∧ u ^ 2 + u + PowerSeries.X = 0 := by
  let P : Polynomial (ZMod 2)⟦X⟧ := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C PowerSeries.X
  have hmap : P.map PowerSeries.constantCoeff = Polynomial.X ^ 2 + Polynomial.X := by
    simp [P, PowerSeries.constantCoeff_X]
  have hzero : (P.map PowerSeries.constantCoeff).eval (1 : ZMod 2) = 0 := by
    rw [hmap]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hderiv : (P.map PowerSeries.constantCoeff).derivative.eval (1 : ZMod 2) ≠ 0 := by
    rw [hmap]
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    decide
  obtain ⟨u, hu0, hu⟩ := exists_powerSeries_root_of_smooth_univariate P 1 hzero hderiv
  refine ⟨u, hu0, ?_⟩
  simpa only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] using hu

/-! ### 3. Multivariate smooth-zero Hensel lifting and Hessian-rank lower-semicontinuity -/

/-- Over `ℚ`, lifting the smooth zero `(1, 0)` of `f(x, y) = x² - 1 + y` against
`Q(x, y) = x² - 1 + y + ε * x`. -/
example :
    let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 - 1 + X 1
    let Q : MvPolynomial (Fin 2) ℚ⸨X⸩ :=
      MvPolynomial.map HahnSeries.C f +
        MvPolynomial.C (HahnSeries.single 1 1) * X 0
    let x₀ : Fin 2 → ℚ := ![1, 0]
    ∃ xtilde : Fin 2 → ℚ⟦X⟧,
      (∀ i, PowerSeries.constantCoeff (xtilde i) = x₀ i) ∧
      MvPolynomial.eval (fun i => HahnSeries.ofPowerSeries ℤ ℚ (xtilde i)) Q = 0 := by
  intro f Q x₀
  have hQ : Approximates Q f := by
    intro d i hi
    simp only [Q, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_map,
      HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    by_cases hd : Finsupp.single (0 : Fin 2) 1 = d
    · simp only [hd, ite_true, mul_one, HahnSeries.coeff_single,
        show ¬ (i = 1) by omega, ite_false, add_zero]
      split_ifs <;> rfl
    · simp only [Ne.symm hd, ite_false, mul_zero, HahnSeries.coeff_zero, add_zero]
      split_ifs <;> rfl
  have hzero : MvPolynomial.eval x₀ f = 0 := by
    simp only [f, x₀, map_add, map_sub, map_pow, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hsmooth : MvPolynomial.eval x₀ (MvPolynomial.pderiv (1 : Fin 2) f) ≠ 0 := by
    simp only [f, x₀, map_add, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_one, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, sub_zero, zero_add, map_one]
    exact one_ne_zero
  exact exists_powerSeries_zero_of_smooth_approximates hQ hzero hsmooth

/-- Over `ZMod 2` (characteristic `2`), lifting the smooth zero `(0, 1)` of `f(x, y) = x * y`
against `Q(x, y) = x * y + ε`, where the Hessian at `(0, 1)` has rank `2` so the lifted Hessian
over `(ZMod 2)⸨X⸩` also has rank `≥ 2`. -/
example :
    let f : MvPolynomial (Fin 2) (ZMod 2) := X 0 * X 1
    let Q : MvPolynomial (Fin 2) (ZMod 2)⸨X⸩ :=
      MvPolynomial.map HahnSeries.C f + MvPolynomial.C (HahnSeries.single 1 1)
    let x₀ : Fin 2 → ZMod 2 := ![0, 1]
    ∃ xtilde : Fin 2 → (ZMod 2)⟦X⟧,
      (∀ i, PowerSeries.constantCoeff (xtilde i) = x₀ i) ∧
      MvPolynomial.eval (fun i => HahnSeries.ofPowerSeries ℤ (ZMod 2) (xtilde i)) Q = 0 ∧
      2 ≤ (MvPolynomial.hessian
          (fun i => HahnSeries.ofPowerSeries ℤ (ZMod 2) (xtilde i)) Q).rank := by
  intro f Q x₀
  have hQ : Approximates Q f := by
    intro d i hi
    simp only [Q, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_map,
      HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single, MvPolynomial.coeff_C]
    by_cases hd : 0 = d
    · simp only [hd, ite_true, HahnSeries.coeff_single, show ¬ (i = 1) by omega, ite_false,
        add_zero]
      split_ifs <;> rfl
    · simp only [Ne.symm hd, ite_false, HahnSeries.coeff_zero, add_zero]
      split_ifs <;> rfl
  have hzero : MvPolynomial.eval x₀ f = 0 := by
    simp only [f, x₀, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul]
  have hsmooth : MvPolynomial.eval x₀ (MvPolynomial.pderiv (0 : Fin 2) f) ≠ 0 := by
    simp only [f, x₀, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, MvPolynomial.eval_X,
      Matrix.cons_val_one, one_mul]
    exact one_ne_zero
  have hhess : (MvPolynomial.hessian x₀ f).rank = 2 := by
    have hdet : (MvPolynomial.hessian x₀ f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [f, MvPolynomial.hessian, MvPolynomial.pderiv_X, Pi.single_eq_same]
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  obtain ⟨xtilde, hx, heval⟩ := exists_powerSeries_zero_of_smooth_approximates hQ hzero hsmooth
  exact ⟨xtilde, hx, heval,
    hhess.symm.trans_le (rank_hessian_le_rank_hessian_of_approximates hQ hx)⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.PowerSeriesHensel
