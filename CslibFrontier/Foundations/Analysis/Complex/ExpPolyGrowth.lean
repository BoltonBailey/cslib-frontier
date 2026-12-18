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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.Complex.ExpPoly
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-free entire functions of finite-order exponential growth

This module upgrades the integer-exponent `exp (P)` theorem from
`CslibFrontier.Foundations.Analysis.Complex.ExpPoly` to arbitrary real exponents `ρ ≥ 0`:
if `(P.eval z).re ≤ C * (1 + ‖z‖) ^ ρ` or `‖exp (P.eval z)‖ ≤ exp (C * (1 + ‖z‖) ^ ρ)`, then
`P.natDegree ≤ ⌊ρ⌋` ([Hadamard1893], §12, eq. (17), pp. 186–187; §14, eq. (18),
pp. 187–188). Combining this with `zero_free_exp_pow_growth_is_exp_poly` characterizes
zero-free entire functions of finite-order exponential radial-power growth
`‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` as `H z = Complex.exp (P.eval z)` with
`P.natDegree ≤ ⌊ρ⌋` (`zero_free_exp_rpow_growth_is_exp_poly`).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, modules `ExpPoly.Growth` and `ExpGrowth`),
reusing `Polynomial.isEquivalent_cobounded_leading_monomial`.

## Main results

* `Cslib.ForMathlib.Complex.natDegree_le_floor_of_re_eval_le`: `(P.eval z).re ≤ C * (1 + ‖z‖) ^ ρ`
  implies `P.natDegree ≤ ⌊ρ⌋` ([Hadamard1893], §12, eq. (17), pp. 186–187; §14, p. 188).
* `Cslib.ForMathlib.Complex.natDegree_le_floor_of_exp_eval_norm_bound`:
  `‖Complex.exp (P.eval z)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)` implies `P.natDegree ≤ ⌊τ⌋`.
* `Cslib.ForMathlib.Complex.zero_free_exp_rpow_growth_is_exp_poly`: a zero-free entire function
  `H` with finite-order exponential radial-power growth `‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)`
  (`0 ≤ ρ`) equals `Complex.exp ∘ P.eval` for a polynomial `P` with `P.natDegree ≤ ⌊ρ⌋`
  ([Hadamard1893], §14, eq. (18), pp. 187–188).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9, 171–215][Hadamard1893]
-/

public section

noncomputable section

namespace Cslib.ForMathlib.Complex

open Filter Polynomial Real

/-- Along a ray aligning the leading term with the positive real axis, `(P.eval z).re` grows at
least as `(‖P.leadingCoeff‖ / 2) * ‖z‖ ^ P.natDegree` for large `‖z‖`. -/
private lemma exists_z_norm_eq_re_eval_ge (P : Polynomial ℂ) (hn : 0 < P.natDegree) :
    ∀ᶠ R : ℝ in atTop,
      ∃ z : ℂ, ‖z‖ = R ∧ (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re := by
  let w : ℂ := Complex.exp (-(Complex.arg P.leadingCoeff : ℂ) / P.natDegree * Complex.I)
  have hw_norm : ‖w‖ = 1 := by
    simpa [w, neg_div] using
      Complex.norm_exp_ofReal_mul_I (-Complex.arg P.leadingCoeff / P.natDegree)
  have ha_mul : P.leadingCoeff * w ^ P.natDegree = (‖P.leadingCoeff‖ : ℂ) := by
    have hnC : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow : w ^ P.natDegree = Complex.exp (-(Complex.arg P.leadingCoeff : ℂ) * Complex.I) := by
      rw [← Complex.exp_natCast_mul]; congr 1; field_simp [hnC]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I P.leadingCoeff, hpow]
    rw [mul_assoc, ← Complex.exp_add]; simp
  have hray : Tendsto (fun R : ℝ => (R : ℂ) * w) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 <| tendsto_id.congr' <|
      (eventually_ge_atTop 0).mono fun R hR => by simp [hw_norm, abs_of_nonneg hR]
  have hbound := (P.isEquivalent_cobounded_leading_monomial.isLittleO.comp_tendsto hray).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 0, hbound] with R hR hRbound
  refine ⟨(R : ℂ) * w, by simp [hw_norm, abs_of_nonneg hR], ?_⟩
  have hlead : P.leadingCoeff * ((R : ℂ) * w) ^ P.natDegree =
      ((‖P.leadingCoeff‖ * R ^ P.natDegree : ℝ) : ℂ) := by
    rw [mul_pow, mul_left_comm, ha_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  dsimp only [Function.comp_apply, Pi.sub_apply] at hRbound
  rw [hlead, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev] at hRbound
  have hdiff := (Complex.re_le_norm _).trans hRbound
  rw [Complex.sub_re, Complex.ofReal_re] at hdiff
  linarith

/-- If `(P.eval z).re ≤ C * (1 + ‖z‖) ^ ρ` everywhere (`0 ≤ ρ`), then `P.natDegree ≤ ⌊ρ⌋`
([Hadamard1893], §12, eq. (17), pp. 186–187; §14, p. 188). -/
theorem natDegree_le_floor_of_re_eval_le {ρ C : ℝ} (hρ : 0 ≤ ρ) (P : Polynomial ℂ)
    (hre : ∀ z : ℂ, (Polynomial.eval z P).re ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  by_cases hdeg : P.natDegree = 0
  · simp [hdeg]
  let c : ℝ := ‖P.leadingCoeff‖ / 2
  have hcpos : 0 < c := half_pos <| norm_pos_iff.2 <|
    Polynomial.leadingCoeff_ne_zero.2 fun h0 => by simp [h0] at hdeg
  refine (Nat.le_floor_iff hρ).2 <| le_of_not_gt fun hnlt => ?_
  let C' : ℝ := max C 0
  let K : ℝ := C' * (2 : ℝ) ^ ρ / c
  have h1 := (tendsto_rpow_atTop (sub_pos.2 hnlt)).eventually_ge_atTop (K + 1)
  have h2 := exists_z_norm_eq_re_eval_ge P (Nat.pos_of_ne_zero hdeg)
  obtain ⟨R, hR1, hRδ, z, hz_norm, hz_re⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (h1.and h2)).exists
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hbound : c * R ^ (P.natDegree : ℝ) ≤ C' * (2 : ℝ) ^ ρ * R ^ ρ := by
    calc c * R ^ (P.natDegree : ℝ)
        = c * R ^ P.natDegree := by rw [Real.rpow_natCast]
      _ ≤ C' * (1 + R) ^ ρ :=
          hz_re.trans ((hz_norm ▸ hre z).trans (by gcongr; exact le_max_left C 0))
      _ ≤ C' * (2 * R) ^ ρ := by gcongr; linarith
      _ = C' * (2 : ℝ) ^ ρ * R ^ ρ := by rw [Real.mul_rpow (by norm_num) hRpos.le, mul_assoc]
  have hRδ_le : R ^ ((P.natDegree : ℝ) - ρ) ≤ K := by
    rw [Real.rpow_sub hRpos, div_le_iff₀ (Real.rpow_pos_of_pos hRpos _)]
    refine le_of_mul_le_mul_left (hbound.trans_eq ?_) hcpos
    dsimp [K]; field_simp [hcpos.ne']
  linarith

/-- If `‖Complex.exp (P.eval z)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)` everywhere (`0 ≤ τ`),
then `P.natDegree ≤ ⌊τ⌋`. -/
theorem natDegree_le_floor_of_exp_eval_norm_bound {τ C : ℝ} (hτ : 0 ≤ τ) (P : Polynomial ℂ)
    (hbound : ∀ z : ℂ,
      ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    P.natDegree ≤ Nat.floor τ := by
  refine natDegree_le_floor_of_re_eval_le (C := C) hτ P fun z => ?_
  rw [← Real.exp_le_exp, ← Complex.norm_exp]
  exact hbound z

/-- A zero-free entire function `H : ℂ → ℂ` of finite-order exponential radial-power growth
`‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) has the form `H z = Complex.exp (P.eval z)`
for a polynomial `P` with `P.natDegree ≤ ⌊ρ⌋` ([Hadamard1893], §14, eq. (18), pp. 187–188). -/
theorem zero_free_exp_rpow_growth_is_exp_poly {H : ℂ → ℂ} {ρ C : ℝ}
    (hH : Differentiable ℂ H) (h_nonzero : ∀ z, H z ≠ 0) (hρ : 0 ≤ ρ)
    (h_bound : ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    ∃ P : Polynomial ℂ,
      P.natDegree ≤ Nat.floor ρ ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P) := by
  let C' : ℝ := max C 0
  have h_nat : ∀ z, ‖H z‖ ≤ Real.exp (C' * (1 + ‖z‖) ^ (Nat.floor ρ + 1)) := by
    intro z
    refine (h_bound z).trans (Real.exp_le_exp.2 ?_)
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hpow : (1 + ‖z‖) ^ ρ ≤ (1 + ‖z‖) ^ (Nat.floor ρ + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast (Nat.lt_floor_add_one ρ).le)
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow (le_max_right C 0))
  obtain ⟨P, -, hP⟩ := zero_free_exp_pow_growth_is_exp_poly hH h_nonzero h_nat
  refine ⟨P, natDegree_le_floor_of_exp_eval_norm_bound (C := C) hρ P fun z => ?_, hP⟩
  simpa [hP z] using h_bound z

private example :
    ∃ P : Polynomial ℂ, P.natDegree ≤ Nat.floor (1 / 2 : ℝ) ∧
      ∀ z, (1 : ℂ) = Complex.exp (Polynomial.eval z P) :=
  zero_free_exp_rpow_growth_is_exp_poly
    (H := fun _ => (1 : ℂ)) (ρ := 1 / 2) (C := 0)
    (differentiable_const _) (fun _ => one_ne_zero) (by norm_num) (fun _ => by simp)

private example :
    ∃ P : Polynomial ℂ, P.natDegree ≤ Nat.floor (2 : ℝ) ∧
      ∀ z, Complex.exp (z ^ 2) = Complex.exp (Polynomial.eval z P) :=
  zero_free_exp_rpow_growth_is_exp_poly
    (H := fun z => Complex.exp (z ^ 2)) (ρ := 2) (C := 1)
    (by fun_prop) (fun z => Complex.exp_ne_zero _) (by norm_num) (fun z => by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hsq : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
      have hnorm : ‖z ^ 2‖ ≤ (1 + ‖z‖) ^ (2 : ℝ) := by
        rw [Real.rpow_two, norm_pow]
        nlinarith [norm_nonneg z]
      linarith)

end Cslib.ForMathlib.Complex
