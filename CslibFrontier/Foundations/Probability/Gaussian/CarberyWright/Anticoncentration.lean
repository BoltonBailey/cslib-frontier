/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Real
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.GaussianDecoupling
import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.PolynomialPoincare
import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.SurfaceAreaFilter
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.PiLinear
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Multivariate Gaussian Carbery–Wright anticoncentration

This module completes the degree-induction proof of multivariate Gaussian polynomial
anticoncentration after [Carbery and Wright][CarberyWright2001] (see also
[O'Donnell, §11.6, p. 363][ODonnell2014]):

1. **Vector-valued Carbery–Wright anticoncentration**
   (`measureReal_pi_gaussianReal_vec_norm_le`): for any degree-`d` (`d ≥ 1`) vector-valued
   polynomial `P : Fin m → MvPolynomial (Fin n) ℝ` with positive mean squared norm
   `M₂ = E[‖P(X)‖²]` under `X ~ N(0, Iₙ)` and any `ε ≥ 0`,
   `Pr[‖P(X)‖ ≤ ε √M₂] ≤ 13 d² ε^(1 / d)`.
   The induction on `d` splits `{‖P(X)‖ ≤ ε}` on whether `‖DP(X)‖_F ≤ γ` (handled by the
   induction hypothesis on the degree-`(d - 1)` Jacobian `DP`) or `‖DP(X)‖_F > γ` (handled by
   Markov's inequality against `CarberyWright.surface_area_star`), optimizing `γ > 0`.
2. **Scalar `L²`-normalized and variance-normalized bounds**
   (`measureReal_pi_gaussianReal_abs_eval_le`, `carberyWright_gaussian_anticoncentration`):
   specializing `m = 1` over any finite index type `ι` gives
   `Pr[|p(X)| ≤ ε √E[p(X)²]] ≤ 13 d² ε^(1 / d)` and, shifting by `t` via `Var[p] ≤ E[(p - t)²]`,
   `Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ 13 d² ε^(1 / d)`.
3. **Sharp degree-one bound** (`carberyWright_gaussian_anticoncentration_deg_one`): for any
   affine polynomial `p` (`totalDegree p ≤ 1`) with `Var[p(X)] > 0`,
   `Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ √(2 / π) ε`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_vec_norm_le`: vector-valued
  Carbery–Wright anticoncentration `≤ 13 d² ε^(1 / d)` for `d ≥ 1`.
* `Cslib.ForMathlib.ProbabilityTheory.measureReal_pi_gaussianReal_abs_eval_le`: scalar
  `L²`-normalized Carbery–Wright over any finite index type `ι`.
* `Cslib.ForMathlib.ProbabilityTheory.carberyWright_gaussian_anticoncentration`: shift-invariant,
  variance-normalized Carbery–Wright `≤ 13 d² ε^(1 / d)`.
* `Cslib.ForMathlib.ProbabilityTheory.carberyWright_gaussian_anticoncentration_deg_one`: sharp
  degree-one Gaussian anticoncentration `≤ √(2 / π) ε`.

## Implementation notes

* All Carbery–Wright proof machinery is imported privately from
  `CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.*`, keeping this module's public
  surface focused strictly on the four anticoncentration theorems.
* `vec_norm_le_of_normalized` factors out `L²` rescaling, the degenerate zero-variance case
  (`measureReal_vec_norm_zero_var_eq_zero`), and the trivial large-`ε` regime (`ε > 1 / 12`),
  passing a `CarberyWright.NormalizedVecPoly` bundle to both the `d = 1` base case and the
  inductive step.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 11.6 (p. 363).
-/

public section

open MeasureTheory ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory.CarberyWright Finset Real
open scoped BigOperators ENNReal NNReal

namespace Cslib.ForMathlib.ProbabilityTheory

noncomputable section

/-! ### Induction parameter optimization and constant bounds -/

section InductionConstants

/-- Exact optimal parameter `γ > 0` balancing `a * γ^(1 / (d - 1)) + b / γ` for `d ≥ 2`. -/
private theorem gammaSplit_opt {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ γ > 0, a * γ ^ ((1 : ℝ) / (d - 1 : ℕ)) + b / γ =
      d * (a / (d - 1 : ℕ)) ^ (((d - 1 : ℕ) : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
  set m : ℕ := d - 1
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_eq : (d : ℝ) = (m : ℝ) + 1 := by
    have : d = m + 1 := by omega
    exact_mod_cast this
  set r : ℝ := (m : ℝ) * b / a
  have hr_pos : 0 < r := by positivity
  set γ : ℝ := r ^ ((m : ℝ) / d)
  have hγ_pos : 0 < γ := rpow_pos_of_pos hr_pos _
  refine ⟨γ, hγ_pos, ?_⟩
  have hexp_sum : ((m : ℝ) / d) + ((1 : ℝ) / d) = 1 := by
    rw [← add_div, ← hd_eq, div_self hd_pos.ne']
  have hγ_pow1 : γ ^ ((1 : ℝ) / m) = r ^ ((1 : ℝ) / d) := by
    rw [← rpow_mul hr_pos.le]
    congr 1
    field_simp [hm_pos.ne', hd_pos.ne']
  have hγ_inv : b / γ = (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
    have hrinv : r ^ (-((m : ℝ) / d)) = (a / (m * b)) ^ ((m : ℝ) / d) := by
      rw [rpow_neg hr_pos.le, ← inv_rpow hr_pos.le, inv_div]
    have hγinv : γ⁻¹ = r ^ (-((m : ℝ) / d)) := by rw [rpow_neg hr_pos.le]
    have hdiv_rew : a / ((m : ℝ) * b) = (a / m) / b := by ring
    rw [div_eq_mul_inv, hγinv, hrinv, hdiv_rew, div_rpow (by positivity) hb.le]
    calc b * ((a / m) ^ ((m : ℝ) / d) / b ^ ((m : ℝ) / d))
        = (a / m) ^ ((m : ℝ) / d) * (b ^ (1 : ℝ) / b ^ ((m : ℝ) / d)) := by
            rw [rpow_one]
            ring
      _ = (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) - (m : ℝ) / d) := by rw [← rpow_sub hb]
      _ = (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
            congr 2
            linarith
  have hterm1 : a * γ ^ ((1 : ℝ) / m) = m * (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
    rw [hγ_pow1]
    have hpow_a : a = a ^ ((m : ℝ) / d) * a ^ ((1 : ℝ) / d) := by
      rw [← rpow_add ha, hexp_sum, rpow_one]
    have hpow_m : (m : ℝ) = (m : ℝ) ^ ((m : ℝ) / d) * (m : ℝ) ^ ((1 : ℝ) / d) := by
      rw [← rpow_add hm_pos, hexp_sum, rpow_one]
    have hr_def : r = ((m : ℝ) * b) / a := rfl
    rw [hr_def, div_rpow (by positivity) ha.le, mul_rpow hm_pos.le hb.le,
      div_rpow ha.le hm_pos.le]
    have ha_ne : a ^ ((1 : ℝ) / d) ≠ 0 := (rpow_pos_of_pos ha _).ne'
    have hm_pow_ne : (m : ℝ) ^ ((m : ℝ) / d) ≠ 0 := (rpow_pos_of_pos hm_pos _).ne'
    calc a * ((m : ℝ) ^ ((1 : ℝ) / d) * b ^ ((1 : ℝ) / d) / a ^ ((1 : ℝ) / d))
        = (a ^ ((m : ℝ) / d) * a ^ ((1 : ℝ) / d)) *
            ((m : ℝ) ^ ((1 : ℝ) / d) * b ^ ((1 : ℝ) / d) / a ^ ((1 : ℝ) / d)) := by
          rw [← hpow_a]
      _ = a ^ ((m : ℝ) / d) * (m : ℝ) ^ ((1 : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
          field_simp [ha_ne]
      _ = (m : ℝ) ^ ((m : ℝ) / d) * (m : ℝ) ^ ((1 : ℝ) / d) *
            (a ^ ((m : ℝ) / d) / (m : ℝ) ^ ((m : ℝ) / d)) * b ^ ((1 : ℝ) / d) := by
          field_simp [hm_pow_ne]
      _ = (m : ℝ) * (a ^ ((m : ℝ) / d) / (m : ℝ) ^ ((m : ℝ) / d)) * b ^ ((1 : ℝ) / d) := by
          rw [← hpow_m]
  rw [hterm1, hγ_inv, hd_eq]
  ring

/-- Inductive step constant check for `d ≥ 2`:
`d * ((13 * (d - 1) ^ 2) / (d - 1)) ^ ((d - 1) / d) * (13 * d) ^ (1 / d) ≤ 13 * d ^ 2`. -/
private theorem step_const_sq_le {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / (d - 1 : ℕ)) ^ (((d - 1 : ℕ) : ℝ) / d)) *
      (13 * (d : ℝ)) ^ ((1 : ℝ) / d) ≤ 13 * (d : ℝ) ^ 2 := by
  set m : ℕ := d - 1
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm_le_d : (m : ℝ) ≤ d := by
    have : m ≤ d := Nat.sub_le d 1
    exact_mod_cast this
  have hdiv : (13 * (m : ℝ) ^ 2) / m = 13 * m := by field_simp [hm_pos.ne']
  rw [hdiv]
  have hrpow_le : (13 * (m : ℝ)) ^ ((m : ℝ) / d) ≤ (13 * (d : ℝ)) ^ ((m : ℝ) / d) :=
    rpow_le_rpow (by positivity) (by gcongr) (by positivity)
  have hd_eq : ((m : ℝ) / d) + ((1 : ℝ) / d) = 1 := by
    rw [← add_div]
    have : (m : ℝ) + 1 = d := by
      have hdm : m + 1 = d := by omega
      exact_mod_cast hdm
    rw [this, div_self hd_pos.ne']
  calc (d : ℝ) * (13 * (m : ℝ)) ^ ((m : ℝ) / d) * (13 * (d : ℝ)) ^ ((1 : ℝ) / d)
      ≤ (d : ℝ) * (13 * (d : ℝ)) ^ ((m : ℝ) / d) * (13 * (d : ℝ)) ^ ((1 : ℝ) / d) := by gcongr
    _ = (d : ℝ) * ((13 * (d : ℝ)) ^ ((m : ℝ) / d) * (13 * (d : ℝ)) ^ ((1 : ℝ) / d)) := by ring
    _ = (d : ℝ) * (13 * (d : ℝ)) ^ ((m : ℝ) / d + (1 : ℝ) / d) := by
        rw [← rpow_add (by positivity)]
    _ = (d : ℝ) * (13 * (d : ℝ)) := by rw [hd_eq, rpow_one]
    _ = 13 * (d : ℝ) ^ 2 := by ring

private theorem step_gammaSplit_cancel {d : ℕ} (hd2 : 2 ≤ d) {sM ε : ℝ} (hsM : 0 < sM)
    (hε : 0 < ε) :
    (d : ℝ) * ((13 * ((d - 1 : ℕ) : ℝ) ^ 2 * sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)))) /
          ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        (13 * (d : ℝ) * sM * ε) ^ ((1 : ℝ) / (d : ℝ)) ≤
      13 * (d : ℝ) ^ 2 * ε ^ ((1 : ℝ) / (d : ℝ)) := by
  have hd1_nat : 0 < d - 1 := by omega
  have hd1pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd1_nat
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have ha_eq : (13 * ((d - 1 : ℕ) : ℝ) ^ 2 * sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)))) /
        ((d - 1 : ℕ) : ℝ) =
      ((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
        sM ^ (-(1 / ((d - 1 : ℕ) : ℝ))) := by ring
  rw [ha_eq, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) hsM.le,
    ← Real.rpow_mul hsM.le]
  have hexp0 : -(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) +
      (1 : ℝ) / (d : ℝ) = 0 := by
    field_simp [hd1pos.ne', hdpos.ne']
    ring
  have hsM_cancel :
      sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
        sM ^ ((1 : ℝ) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hsM, hexp0, Real.rpow_zero]
  have hrew : (d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)))) *
      ((13 * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * sM ^ ((1 : ℝ) / (d : ℝ)) *
        ε ^ ((1 : ℝ) / (d : ℝ))) =
      ((d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^
          (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
        (13 * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) * ε ^ ((1 : ℝ) / (d : ℝ)) := by
    calc _ = ((d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^
              (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
            (13 * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) *
          (sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
            sM ^ ((1 : ℝ) / (d : ℝ))) * ε ^ ((1 : ℝ) / (d : ℝ)) := by ring
      _ = _ := by rw [hsM_cancel, mul_one]
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (step_const_sq_le hd2) (by positivity)

end InductionConstants

/-! ### Vector Carbery–Wright anticoncentration by degree induction -/

section VectorCarberyWright

variable {n m : ℕ}

/-- A unit-`L²` vector polynomial with zero total variance has `‖P'(x)‖₂ = 1` a.e., so
`{‖P'(x)‖₂ ≤ ε}` is null whenever `ε ≤ 1 / 12`. -/
private theorem measureReal_vec_norm_zero_var_eq_zero (P' : Fin m → MvPolynomial (Fin n) ℝ)
    (hM1 : ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = 1)
    {ε : ℝ} (hε12 : ε ≤ 1 / 12)
    (hv_eq : 0 = ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P' j) -
      ∫ y, MvPolynomial.eval y (P' j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n) :
    (gaussMeasure n).real {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} = 0 := by
  let μ : Fin m → ℝ := fun j => ∫ y, MvPolynomial.eval y (P' j) ∂gaussMeasure n
  have hzero (j : Fin m) :
      ∫ x, (MvPolynomial.eval x (P' j) - μ j) ^ 2 ∂gaussMeasure n = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      integral_nonneg fun _ => sq_nonneg _).1 hv_eq.symm j (Finset.mem_univ j)
  have hae : ∀ᵐ x ∂gaussMeasure n, ∀ j : Fin m, MvPolynomial.eval x (P' j) = μ j := by
    rw [ae_all_iff]
    intro j
    have hint : Integrable (fun x => (MvPolynomial.eval x (P' j) - μ j) ^ 2) (gaussMeasure n) := by
      have h := (memLp_eval_pi_gaussianReal (P' j - MvPolynomial.C (μ j))).integrable_sq
      simpa only [map_sub, MvPolynomial.eval_C] using h
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).1 (hzero j)
    filter_upwards [h0] with x hx
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
  have hμsum : ∑ j : Fin m, μ j ^ 2 = 1 := by
    have h1 : ∑ j : Fin m, ∫ x, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = 1 := by
      rw [← integral_finsetSum Finset.univ fun j _ =>
        (memLp_eval_pi_gaussianReal (P' j)).integrable_sq]
      exact hM1
    have hj (j : Fin m) : ∫ x, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = μ j ^ 2 := by
      have h := integral_sq_sub_mean_add_sq (P' j) 0
      simp only [sub_zero] at h
      change ∫ x, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n =
        (∫ x, (MvPolynomial.eval x (P' j) - μ j) ^ 2 ∂gaussMeasure n) + μ j ^ 2 at h
      rw [hzero j, zero_add] at h
      exact h
    simpa only [hj] using h1
  have hnull : (gaussMeasure n) {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} = 0 := by
    refine measure_mono_null (t := {x | ¬ ∀ j : Fin m, MvPolynomial.eval x (P' j) = μ j})
      ?_ (by simpa [ae_iff] using hae)
    intro x hx hEq
    have hnorm1 : √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) = 1 := by simp [hEq, hμsum]
    have hx' : √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε := hx
    linarith
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- In the large-threshold regime `ε > 1 / 12`, the Carbery–Wright right-hand side already exceeds
`1` for every `d ≥ 1`. -/
private theorem one_le_carberyWright_rhs_of_gt_inv_twelve {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε12 : 1 / 12 < ε) :
    1 ≤ 13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  have h12 : (1 / 12 : ℝ) ≤ (1 / 12 : ℝ) ^ (1 / (d : ℝ)) := by
    have hle1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hd
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 12)
      (by norm_num) hle1
  have hεpow : (1 / 12 : ℝ) ^ (1 / (d : ℝ)) ≤ ε ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) hε12.le (by positivity)
  have hd1sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by cast_nlinarith
  calc (1 : ℝ) ≤ 13 * (1 / 12 : ℝ) := by norm_num
    _ ≤ 13 * (d : ℝ) ^ 2 * (1 / 12 : ℝ) := by nlinarith
    _ ≤ 13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (h12.trans hεpow) (by positivity)

private theorem vec_norm_le_of_normalized {d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (hM : 0 < ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n)
    {ε : ℝ} (hε : 0 < ε)
    (hcore : ∀ (P' : Fin m → MvPolynomial (Fin n) ℝ), NormalizedVecPoly P' d → ε ≤ 1 / 12 →
      (gaussMeasure n).real {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} ≤
        13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ))) :
    (gaussMeasure n).real
        {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
          ε * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  -- Rescale `P` to `P' = (√M₂)⁻¹ P` with unit mean squared norm.
  let M₂ := ∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n
  have hM₂ : 0 < M₂ := hM
  let c := (√M₂)⁻¹
  have hc : 0 < c := by positivity
  let P' : Fin m → MvPolynomial (Fin n) ℝ := fun j => MvPolynomial.C c * P j
  have hdeg' : ∀ j, (P' j).totalDegree ≤ d := fun j =>
    (MvPolynomial.totalDegree_C_mul_le c (P j)).trans (hdeg j)
  have hscale (x : Fin n → ℝ) :
      ∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2 =
        c ^ 2 * ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 := by
    simp only [P', map_mul, MvPolynomial.eval_C, mul_pow, ← Finset.mul_sum]
  have hM1 : ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = 1 := by
    simp_rw [hscale, integral_const_mul]
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hM₂.le]
    exact inv_mul_cancel₀ hM₂.ne'
  have hset :
      {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε * √M₂} =
        {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, hscale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    dsimp only [c]
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hM₂), mul_comm (√M₂)]
  rw [hset]
  by_cases hε12 : ε ≤ 1 / 12
  · let v := ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P' j) -
      ∫ y, MvPolynomial.eval y (P' j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n
    have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rcases hv0.eq_or_lt with hv_eq | hv_pos
    · rw [measureReal_vec_norm_zero_var_eq_zero P' hM1 hε12 hv_eq]
      positivity
    · exact hcore P' ⟨hdeg', hM1, hv_pos⟩ hε12
  · push Not at hε12
    exact measureReal_le_one.trans (one_le_carberyWright_rhs_of_gt_inv_twelve hd hε12)

private theorem vec_norm_le_of_pos_deg_one (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ 1)
    (hM : 0 < ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n)
    {ε : ℝ} (hε : 0 < ε) :
    (gaussMeasure n).real
        {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
          ε * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n)} ≤
      13 * ((1 : ℕ) : ℝ) ^ 2 * ε ^ (1 / ((1 : ℕ) : ℝ)) := by
  refine vec_norm_le_of_normalized (d := 1) le_rfl P hdeg hM hε ?_
  intro P' hP' hε12
  have hstar := surface_area_star P' hP' hε12
  -- For degree `≤ 1`, every partial derivative is constant, so `frobDPSq P' x = M'`.
  let M' := ∫ x, frobDPSq P' x ∂gaussMeasure n
  have hconst_dp (x : Fin n → ℝ) : frobDPSq P' x = M' := by
    have hpt (y : Fin n → ℝ) : frobDPSq P' y = frobDPSq P' x := by
      simp only [frobDPSq_def]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      set q := MvPolynomial.pderiv i (P' j)
      have hC : q = MvPolynomial.C (q.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1
          ((Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le (P' j) i).trans
            (Nat.sub_le_sub_right (hP'.deg_le j) 1)))
      conv_lhs => rw [hC]
      conv_rhs => rw [hC]
      rw [MvPolynomial.eval_C, MvPolynomial.eval_C]
    dsimp only [M']
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hM'pos : 0 < M' := lt_of_lt_of_le hP'.var_pos (sum_var_le_integral_frobDPSq P')
  let E : Set (Fin n → ℝ) := {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε}
  have hEm : MeasurableSet E := (isClosed_le (Real.continuous_sqrt.comp
    (continuous_finsetSum Finset.univ fun j _ => (MvPolynomial.continuous_eval (P' j)).pow 2))
    continuous_const).measurableSet
  have hS_eq : ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε
      then ENNReal.ofReal √(frobDPSq P' x) else 0) ∂gaussMeasure n =
        ENNReal.ofReal √M' * (gaussMeasure n) E := by
    have hpt (x : Fin n → ℝ) : (if √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P' x) else 0) =
          E.indicator (fun _ => ENNReal.ofReal √M') x := by
      by_cases hx : x ∈ E
      · have hx' : √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε := hx
        rw [Set.indicator_of_mem hx, ite_eq_left hx', hconst_dp x]
      · have hx' : ¬ √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε := hx
        rw [Set.indicator_of_notMem hx, ite_eq_right hx']
    simp_rw [hpt, lintegral_indicator hEm, setLIntegral_const]
  rw [hS_eq] at hstar
  have hsqrtM' : 0 < √M' := Real.sqrt_pos.2 hM'pos
  have hmeas : (gaussMeasure n) E ≤ ENNReal.ofReal (13 * ε) := by
    rw [← ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal √M' ≠ 0)
      ENNReal.ofReal_ne_top]
    refine hstar.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Nat.cast_one, mul_one]
    ring
  simpa [measureReal_def] using ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas

private theorem vec_norm_le_of_pos :
    ∀ (k : ℕ) {m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ j, (P j).totalDegree ≤ k + 1) →
      (0 < ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n) →
      ∀ {ε : ℝ}, 0 < ε →
      (gaussMeasure n).real
          {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
            ε * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n)} ≤
        13 * ((k + 1 : ℕ) : ℝ) ^ 2 * ε ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero => exact fun P hdeg hM _ hε => vec_norm_le_of_pos_deg_one P hdeg hM hε
  | succ k ih =>
    intro m P hdeg hM ε hε
    let d := k + 2
    have hd1 : 1 ≤ d := by omega
    have hd2 : 2 ≤ d := by omega
    have hd_sub : d - 1 = k + 1 := by omega
    refine vec_norm_le_of_normalized (d := d) hd1 P hdeg hM hε ?_
    intro P' hP' hε12
    have hstar := surface_area_star P' hP' hε12
    let M' := ∫ x, frobDPSq P' x ∂gaussMeasure n
    have hM'pos : 0 < M' := lt_of_lt_of_le hP'.var_pos (sum_var_le_integral_frobDPSq P')
    -- Flatten the Jacobian `∂ᵢ P'_j` into a degree-`(k + 1)` vector polynomial `DP'`.
    let DP' : Fin (m * n) → MvPolynomial (Fin n) ℝ := fun r =>
      MvPolynomial.pderiv (finProdFinEquiv.symm r).2 (P' (finProdFinEquiv.symm r).1)
    have hDP_sum (x : Fin n → ℝ) :
        ∑ r : Fin (m * n), MvPolynomial.eval x (DP' r) ^ 2 = frobDPSq P' x := by
      symm
      rw [frobDPSq_def]
      dsimp only [DP']
      rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv p.2 (P' p.1)) ^ 2)]
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp
    have hDP_deg (r : Fin (m * n)) : (DP' r).totalDegree ≤ k + 1 :=
      ((Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le _ _).trans
        (Nat.sub_le_sub_right (hP'.deg_le _) 1)).trans
        (by omega)
    -- Choose the optimal gradient threshold `γ` balancing IH on `E₁` and Markov on `E₂`.
    let sM := √M'
    have hsM : 0 < sM := Real.sqrt_pos.2 hM'pos
    let a : ℝ := 13 * ((k + 1 : ℕ) : ℝ) ^ 2 * sM ^ (-(1 / ((k + 1 : ℕ) : ℝ)))
    let b : ℝ := 13 * (d : ℝ) * sM * ε
    obtain ⟨γ, hγ, hopt⟩ := gammaSplit_opt hd2 (by positivity : 0 < a) (by positivity : 0 < b)
    let E : Set (Fin n → ℝ) := {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε}
    let E₁ : Set (Fin n → ℝ) := {x | √(frobDPSq P' x) ≤ γ}
    let E₂ : Set (Fin n → ℝ) :=
      {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε ∧ γ < √(frobDPSq P' x)}
    have hsub : E ⊆ E₁ ∪ E₂ := fun x hx =>
      if h1 : √(frobDPSq P' x) ≤ γ then Or.inl h1 else Or.inr ⟨hx, lt_of_not_ge h1⟩
    have hE₁ : (gaussMeasure n).real E₁ ≤ a * γ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have hIH := ih DP' hDP_deg (by simpa only [hDP_sum] using hM'pos)
        (ε := γ / sM) (by positivity)
      have hEq1 : E₁ = {x | √(∑ r : Fin (m * n), MvPolynomial.eval x (DP' r) ^ 2) ≤
          (γ / sM) * √(∫ y, ∑ r : Fin (m * n), MvPolynomial.eval y (DP' r) ^ 2
            ∂gaussMeasure n)} := by
        ext x
        simp only [E₁, Set.mem_ofPred_eq, hDP_sum]
        change √(frobDPSq P' x) ≤ γ ↔ √(frobDPSq P' x) ≤ γ / sM * sM
        rw [div_mul_cancel₀ γ hsM.ne']
      rw [hEq1]
      refine hIH.trans_eq ?_
      dsimp only [a]
      rw [Real.div_rpow hγ.le hsM.le, div_eq_mul_inv, ← Real.rpow_neg hsM.le]
      ring
    have hE₂ : (gaussMeasure n).real E₂ ≤ b / γ := by
      have hE₂m : MeasurableSet E₂ :=
        (isClosed_le (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
            (MvPolynomial.continuous_eval (P' j)).pow 2)) continuous_const).measurableSet.inter
          (isOpen_lt continuous_const (Real.continuous_sqrt.comp
            (continuous_frobDPSq_comp continuous_id P'))).measurableSet
      have hle_S : ENNReal.ofReal γ * (gaussMeasure n) E₂ ≤ ENNReal.ofReal b := by
        have hpt (x : Fin n → ℝ) : E₂.indicator (fun _ => ENNReal.ofReal γ) x ≤
            (if √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε
              then ENNReal.ofReal √(frobDPSq P' x) else 0) := by
          by_cases hx : x ∈ E₂
          · simp only [Set.indicator_of_mem hx, ite_eq_left hx.1]
            exact ENNReal.ofReal_le_ofReal hx.2.le
          · simp [hx]
        have h1 := lintegral_mono (μ := gaussMeasure n) hpt
        rw [lintegral_indicator hE₂m, setLIntegral_const] at h1
        exact h1.trans hstar
      have hmeas : (gaussMeasure n) E₂ ≤ ENNReal.ofReal (b / γ) := by
        rw [← ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal γ ≠ 0)
          ENNReal.ofReal_ne_top]
        refine hle_S.trans_eq ?_
        rw [← ENNReal.ofReal_mul hγ.le, mul_div_cancel₀ b hγ.ne']
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas
    have htot : (gaussMeasure n).real E ≤ a * γ ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) + b / γ := by
      rw [hd_sub]
      exact ((measureReal_mono hsub).trans (measureReal_union_le E₁ E₂)).trans
        (add_le_add hE₁ hE₂)
    refine htot.trans (hopt.trans_le ?_)
    simpa only [a, b, hd_sub] using step_gammaSplit_cancel hd2 hsM hε

/-- **Vector-valued multivariate Carbery–Wright anticoncentration**
([CarberyWright2001]; see also [O'Donnell, §11.6, p. 363][ODonnell2014]):
if `P : Fin m → MvPolynomial (Fin n) ℝ` has coordinate degrees at most `d ≥ 1` and positive
mean squared norm under `N(0, Iₙ)`, then for every `ε ≥ 0`,
`Pr[‖P(X)‖ ≤ ε √E[‖P(X)‖²]] ≤ 13 d² ε^(1 / d)`.

Specializes Carbery–Wright anticoncentration to `X = ℓ₂ᵐ`, `μ = N(0, Iₙ)`, and `L²` normalization
(replacing `C d` with explicit `13 d²` and extending to `ε = 0`). -/
theorem measureReal_pi_gaussianReal_vec_norm_le {d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (hM : 0 < ∫ x, ∑ j : Fin m, (MvPolynomial.eval x (P j)) ^ 2
      ∂Measure.pi fun _ : Fin n => gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {x | √(∑ j : Fin m, (MvPolynomial.eval x (P j)) ^ 2) ≤
          ε * √(∫ y, ∑ j : Fin m, (MvPolynomial.eval y (P j)) ^ 2
            ∂Measure.pi fun _ : Fin n => gaussianReal 0 1)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rcases hε.eq_or_lt with rfl | hpos
  · have hinv0 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.zero_rpow hinv0, mul_zero]
    have htend : Filter.Tendsto (fun r : ℕ =>
        13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (((r : ℝ) + 1)⁻¹) ^ (1 / ((k + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hr : Filter.Tendsto (fun r : ℕ => (((r : ℝ) + 1)⁻¹) ^ (1 / ((k + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds (0 ^ (1 / ((k + 1 : ℕ) : ℝ)))) :=
        (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp h0
      rw [Real.zero_rpow hinv0] at hr
      simpa using hr.const_mul (13 * ((k + 1 : ℕ) : ℝ) ^ 2)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun r => ?_
    refine (measureReal_mono (s₂ := {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
          ((r : ℝ) + 1)⁻¹ * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2
            ∂gaussMeasure n)}) ?_).trans (vec_norm_le_of_pos k P hdeg hM (by positivity))
    intro x hx
    have hx' : √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ 0 := by simpa using hx
    exact hx'.trans (by positivity)
  · exact vec_norm_le_of_pos k P hdeg hM hpos

end VectorCarberyWright

/-! ### Scalar and sharp degree-one Gaussian anticoncentration -/

section ScalarAndDegreeOneCarberyWright

variable {ι : Type*} [Fintype ι]

/-- **Scalar multivariate Carbery–Wright anticoncentration** (`L²`-normalized)
([CarberyWright2001]; [O'Donnell, §11.6, p. 363][ODonnell2014]): for any degree-`d` (`d ≥ 1`)
polynomial `p` in finitely many independent standard Gaussians with positive second moment and any
`ε ≥ 0`, `Pr[|p(X)| ≤ ε √E[p(X)²]] ≤ 13 d² ε^(1 / d)`.

Specializes `measureReal_pi_gaussianReal_vec_norm_le` to `m = 1` over arbitrary `[Fintype ι]`,
replacing `C d` with explicit `13 d²`. -/
theorem measureReal_pi_gaussianReal_abs_eval_le
    {d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ d)
    (hM : 0 < ∫ x, (MvPolynomial.eval x p) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x p| ≤
          ε * √(∫ y, (MvPolynomial.eval y p) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename e p
  let Φ : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : ι => gaussianReal 0 1)
      (gaussMeasure (Fintype.card ι)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) e
  have heval (x : ι → ℝ) : MvPolynomial.eval (Φ x) q = MvPolynomial.eval x p := by
    rw [MvPolynomial.eval_rename]
    congr 2
    funext i
    simp [Φ, MeasurableEquiv.coe_piCongrLeft]
  have hM_eq : ∫ y, MvPolynomial.eval y q ^ 2 ∂gaussMeasure (Fintype.card ι) =
      ∫ x, MvPolynomial.eval x p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
    rw [← hmp.integral_comp' (g := fun y => MvPolynomial.eval y q ^ 2)]
    congr 1 with x
    rw [heval]
  let P : Fin 1 → MvPolynomial (Fin (Fintype.card ι)) ℝ := fun _ => q
  have hPdeg : ∀ j : Fin 1, (P j).totalDegree ≤ d := fun _ =>
    (MvPolynomial.totalDegree_rename_le e p).trans hdeg
  have hPM :
      0 < ∫ y, ∑ j : Fin 1, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure (Fintype.card ι) := by
    simpa [P, hM_eq] using hM
  have hmain := measureReal_pi_gaussianReal_vec_norm_le hd P hPdeg hPM hε
  have hpre :
      {x : ι → ℝ | |MvPolynomial.eval x p| ≤
          ε * √(∫ y, (MvPolynomial.eval y p) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)} =
        Φ ⁻¹' {y | √(∑ j : Fin 1, (MvPolynomial.eval y (P j)) ^ 2) ≤
          ε * √(∫ z, ∑ j : Fin 1, (MvPolynomial.eval z (P j)) ^ 2
            ∂gaussMeasure (Fintype.card ι))} := by
    ext x
    simp [P, heval, hM_eq, Real.sqrt_sq_eq_abs]
  have hmeas_set : MeasurableSet {y | √(∑ j : Fin 1, (MvPolynomial.eval y (P j)) ^ 2) ≤
      ε * √(∫ z, ∑ j : Fin 1, (MvPolynomial.eval z (P j)) ^ 2 ∂gaussMeasure (Fintype.card ι))} :=
    (isClosed_le (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
      (MvPolynomial.continuous_eval (P j)).pow 2)) continuous_const).measurableSet
  rw [hpre, hmp.measureReal_preimage hmeas_set.nullMeasurableSet]
  exact hmain

/-- **Multivariate Carbery–Wright anticoncentration** (shift-invariant, variance-normalized)
([CarberyWright2001]; [O'Donnell, §11.6, p. 363][ODonnell2014]): for any degree-`d` (`d ≥ 1`)
polynomial `p` in independent standard Gaussians with positive variance, any shift `t : ℝ`, and
any `ε ≥ 0`, `Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ 13 d² ε^(1 / d)`.

Derived from `measureReal_pi_gaussianReal_abs_eval_le` applied to `p - C t` using
`Var[p] ≤ E[(p - t)²]`, giving explicit `13 d²` instead of `C d`. -/
theorem carberyWright_gaussian_anticoncentration
    {d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ d)
    (hvar : 0 < ∫ x, (MvPolynomial.eval x p -
      ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
      ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x p - t| ≤
          ε * √(∫ x, (MvPolynomial.eval x p -
            ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
            ∂Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  let q : MvPolynomial ι ℝ := p - MvPolynomial.C t
  have hqdeg : q.totalDegree ≤ d := by
    dsimp only [q]
    have hneg : p - MvPolynomial.C t = p + MvPolynomial.C (-t) := by
      rw [sub_eq_add_neg, map_neg]
    rw [hneg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hdeg ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le d
  have hqM : ∫ x, (MvPolynomial.eval x p -
      ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤
      ∫ x, MvPolynomial.eval x q ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
    have h := integral_sq_sub_mean_add_sq p t
    have hqeq (x : ι → ℝ) : MvPolynomial.eval x q ^ 2 = (MvPolynomial.eval x p - t) ^ 2 := by
      simp [q]
    simp_rw [hqeq, h]
    have hsq := sq_nonneg
      ((∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) - t)
    linarith
  have hqpos : 0 < ∫ x, MvPolynomial.eval x q ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
    lt_of_lt_of_le hvar hqM
  refine (measureReal_mono (s₂ := {x | |MvPolynomial.eval x q| ≤
      ε * √(∫ y, MvPolynomial.eval y q ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)}) ?_).trans
    (measureReal_pi_gaussianReal_abs_eval_le hd q hqdeg hqpos hε)
  intro x hx
  have hqev : MvPolynomial.eval x q = MvPolynomial.eval x p - t := by simp [q]
  rw [Set.mem_ofPred_eq, hqev]
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqM) hε)

/-- **Sharp degree-one Gaussian anticoncentration**: an affine function `p` of
independent standard Gaussians with positive variance satisfies
`Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ √(2 / π) ε` for every shift `t` and every `ε ≥ 0`. -/
theorem carberyWright_gaussian_anticoncentration_deg_one
    (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ 1)
    (hvar : 0 < ∫ x, (MvPolynomial.eval x p -
      ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
      ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x p - t| ≤
          ε * √(∫ x, (MvPolynomial.eval x p -
            ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
            ∂Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
      √(2 / π) * ε := by
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  let c₀ : ℝ := p.coeff 0
  let w : ι → ℝ := fun i => p.coeff (Finsupp.single i 1)
  have heval (x : ι → ℝ) : MvPolynomial.eval x p = c₀ + w ⬝ᵥ x :=
    MvPolynomial.eval_eq_affine_of_totalDegree_le_one hdeg x
  -- Compute the mean `c₀` and variance `‖w‖₂²` of the affine form `p(X)`.
  have hmean_dot : ∫ y, w ⬝ᵥ y ∂γ = 0 := by
    simpa [γ] using integral_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) w
  have hmean : ∫ y, MvPolynomial.eval y p ∂γ = c₀ := by
    simp_rw [heval]
    rw [integral_add (integrable_const c₀)
          (integrable_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) w),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hmean_dot, add_zero]
  have hvar_eq : ∫ x, (MvPolynomial.eval x p - ∫ y, MvPolynomial.eval y p ∂γ) ^ 2 ∂γ =
      ‖WithLp.toLp 2 w‖ ^ 2 := by
    simp_rw [hmean, heval, add_sub_cancel_left]
    have hL : ∫ x, (w ⬝ᵥ x) ^ 2 ∂γ = ∫ s, s ^ 2 ∂(γ.map (w ⬝ᵥ ·)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hL, pi_gaussianReal_map_dotProduct_eq_map_const_mul w,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow, integral_const_mul, integral_sq_gaussianReal, mul_one,
      sqrt_dotProduct_self_eq_norm]
  rw [hvar_eq] at hvar ⊢
  have hnorm_pos : 0 < ‖WithLp.toLp 2 w‖ := by
    by_contra h
    have h0 : ‖WithLp.toLp 2 w‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    simp [h0] at hvar
  rw [Real.sqrt_sq (norm_nonneg _)]
  -- Push forward `w ⬝ᵥ X` to `N(0, ‖w‖₂²)` and bound its interval mass by peak density times width.
  let r : ℝ := ε * ‖WithLp.toLp 2 w‖
  have hr : 0 ≤ r := by positivity
  have hpre : {x : ι → ℝ | |MvPolynomial.eval x p - t| ≤ r} =
      (w ⬝ᵥ ·) ⁻¹' Set.Icc (t - c₀ - r) (t - c₀ + r) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, heval, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Icc,
    pi_gaussianReal_map_dotProduct w]
  have hv_ne : ‖WithLp.toLp 2 w‖₊ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (nnNorm_ne_zero_iff.2 (norm_pos_iff.1 hnorm_pos))
  have hle : gaussianReal 0 (‖WithLp.toLp 2 w‖₊ ^ 2) (Set.Icc (t - c₀ - r) (t - c₀ + r)) ≤
      ENNReal.ofReal ((√(2 * π * (‖WithLp.toLp 2 w‖₊ ^ 2 : ℝ≥0)))⁻¹ *
        ((t - c₀ + r) - (t - c₀ - r))) := by
    refine (gaussianReal_le_ofReal_mul_volume 0 hv_ne _).trans_eq ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  have hreal : (gaussianReal 0 (‖WithLp.toLp 2 w‖₊ ^ 2)).real (Set.Icc (t - c₀ - r) (t - c₀ + r)) ≤
      (√(2 * π * (‖WithLp.toLp 2 w‖₊ ^ 2 : ℝ≥0)))⁻¹ * ((t - c₀ + r) - (t - c₀ - r)) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (by linarith)) hle
  refine hreal.trans_eq ?_
  rw [NNReal.coe_pow, coe_nnNorm, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  dsimp only [r]
  calc (√(2 * π) * ‖WithLp.toLp 2 w‖)⁻¹ * (t - c₀ + ε * ‖WithLp.toLp 2 w‖ -
          (t - c₀ - ε * ‖WithLp.toLp 2 w‖))
      = (2 * (√(2 * π))⁻¹) * ε := by
          field_simp [hnorm_pos.ne']
          ring
    _ = √(2 / π) * ε := by
          rw [Real.sqrt_div' 2 pi_pos.le, Real.sqrt_mul (by norm_num)]
          field_simp
          norm_num

end ScalarAndDegreeOneCarberyWright

end

end Cslib.ForMathlib.ProbabilityTheory
