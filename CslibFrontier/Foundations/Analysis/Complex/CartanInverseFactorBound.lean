/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.CartanBound
public import CslibFrontier.Foundations.Analysis.Complex.WeierstrassFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pointwise inverse bounds for Weierstrass elementary factors

This module derives two pointwise upper bounds on `‖(weierstrassFactor m z)⁻¹‖` for use in
Cartan-style minimum-modulus estimates in Hadamard factorization:

* a near-regime bound (for all `z : ℂ` with `‖z‖ ≠ 1` and `(m : ℝ) ≤ τ`), combining
  `Cslib.ForMathlib.Complex.CartanBound.neg_φ_le_log_norm_one_sub` with
  `log_norm_weierstrassFactor_ge_log_norm_one_sub_nat_mul_max_one_norm_pow`;
* a far-regime bound (for `‖z‖ ≤ 1 / 2` and `τ ≤ m + 1`), derived from
  `Cslib.ForMathlib.Complex.log_norm_weierstrassFactor_ge_neg_two_pow`.

In both regimes `weierstrassFactor m z ≠ 0`, so neither theorem relies on `0⁻¹ = 0`. These are
elementary factor bounds rather than Cartan's planar exclusion-disk theorem ([Cartan1928],
Chapitre II, §I, no 15, Théorème III, p. 273).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanInverseFactorBound`), stated directly in
terms of `z : ℂ` (instantiated at `z = u / a` by quotient-factor callers) without the redundant
radius equality `‖u‖ = r` and denominator parameters `a`, and reusing
`log_norm_weierstrassFactor_ge_log_norm_one_sub_nat_mul_max_one_norm_pow`.

## Main results

* `Cslib.ForMathlib.Complex.norm_inv_weierstrassFactor_le_exp_near`: near-regime exponential
  upper bound `‖(weierstrassFactor m z)⁻¹‖ ≤ Real.exp (CartanBound.φ ‖z‖ + m * (1 + ‖z‖ ^ τ))`
  for `‖z‖ ≠ 1` and `(m : ℝ) ≤ τ`.
* `Cslib.ForMathlib.Complex.norm_inv_weierstrassFactor_le_exp_far`: far-regime exponential
  upper bound `‖(weierstrassFactor m z)⁻¹‖ ≤ Real.exp (2 * ‖z‖ ^ τ)` for `‖z‖ ≤ 1 / 2` and
  `τ ≤ m + 1`.

## References

* [H. Cartan, *Sur les systèmes de fonctions holomorphes à variétés linéaires lacunaires et
  leurs applications*, Ann. Sci. Éc. Norm. Supér. (3) 45 (1928), 255–346][Cartan1928]
-/

public section

noncomputable section

namespace Cslib.ForMathlib.Complex

private lemma norm_inv_le_exp_of_neg_le_log {z : ℂ} {B : ℝ}
    (hz : z ≠ 0) (hlog : -B ≤ Real.log ‖z‖) : ‖z⁻¹‖ ≤ Real.exp B := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_inv, inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpos)

/-- Near-regime inverse bound on a Weierstrass elementary factor: for `‖z‖ ≠ 1` and
`(m : ℝ) ≤ τ`, `‖(E_m(z))⁻¹‖ ≤ exp (φ ‖z‖ + m * (1 + ‖z‖ ^ τ))`. -/
theorem norm_inv_weierstrassFactor_le_exp_near {m : ℕ} {τ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≠ 1) (hmτ : (m : ℝ) ≤ τ) :
    ‖(weierstrassFactor m z)⁻¹‖ ≤
      Real.exp (CartanBound.φ ‖z‖ + (m : ℝ) * (1 + ‖z‖ ^ τ)) := by
  have hne : weierstrassFactor m z ≠ 0 := by
    intro h0
    exact hz (by simp [(weierstrassFactor_eq_zero_iff m z).mp h0])
  refine norm_inv_le_exp_of_neg_le_log hne ?_
  have hmax : max 1 (‖z‖ ^ m) ≤ 1 + ‖z‖ ^ τ := by
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · have hr : (1 : ℝ) ≤ 1 + ‖z‖ ^ τ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg z) _)
      exact max_le hr ((pow_le_one₀ (norm_nonneg z) h1).trans hr)
    · have hpow : ‖z‖ ^ m ≤ ‖z‖ ^ τ := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le h1.le hmτ
      exact max_le (by linarith [Real.rpow_nonneg (norm_nonneg z) τ]) (by linarith)
  have hm : (m : ℝ) * max 1 (‖z‖ ^ m) ≤ (m : ℝ) * (1 + ‖z‖ ^ τ) :=
    mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg m)
  linarith [CartanBound.neg_φ_le_log_norm_one_sub hz,
    log_norm_weierstrassFactor_ge_log_norm_one_sub_nat_mul_max_one_norm_pow m z]

/-- Far-regime inverse bound on a Weierstrass elementary factor: for `‖z‖ ≤ 1 / 2` and
`τ ≤ m + 1`, `‖(E_m(z))⁻¹‖ ≤ exp (2 * ‖z‖ ^ τ)`. At `z = 0` with `τ < 0`, `0 ^ τ = 0` under
Lean's real-power convention, where `E_m(0) = 1` still satisfies `1 ≤ exp 0`. -/
theorem norm_inv_weierstrassFactor_le_exp_far {m : ℕ} {τ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hτ : τ ≤ m + 1) :
    ‖(weierstrassFactor m z)⁻¹‖ ≤ Real.exp (2 * ‖z‖ ^ τ) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [weierstrassFactor_at_zero, inv_one, norm_one, norm_zero, Real.one_le_exp_iff]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
  have hne : weierstrassFactor m z ≠ 0 := by
    intro h0
    rw [(weierstrassFactor_eq_zero_iff m z).mp h0, norm_one] at hz
    norm_num at hz
  refine norm_inv_le_exp_of_neg_le_log hne ?_
  have hpow : ‖z‖ ^ (m + 1) ≤ ‖z‖ ^ τ := by
    have hτ' : τ ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hτ
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz0) (hz.trans (by norm_num)) hτ'
  linarith [log_norm_weierstrassFactor_ge_neg_two_pow (m := m) hz]

private example : ‖(weierstrassFactor 0 (2 : ℂ))⁻¹‖ ≤ Real.exp (CartanBound.φ ‖(2 : ℂ)‖) := by
  simpa using norm_inv_weierstrassFactor_le_exp_near (m := 0) (τ := 0) (z := (2 : ℂ))
    (by norm_num) (by norm_num)

private example :
    ‖(weierstrassFactor 1 (1 / 2 : ℂ))⁻¹‖ ≤ Real.exp (2 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) := by
  simpa using norm_inv_weierstrassFactor_le_exp_far (m := 1) (τ := 3 / 2) (z := (1 / 2 : ℂ))
    (by norm_num) (by norm_num)

end Cslib.ForMathlib.Complex
