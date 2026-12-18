/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Complex/WeierstrassFactor.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.WeierstrassLogBounds
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Weierstrass elementary factors

We define the Weierstrass elementary factors
`E_m(z) = (1 - z) * exp (∑_{k=1}^m z^k / k)` as `Cslib.ForMathlib.Complex.weierstrassFactor`,
matching the primary-factor form `(1 - x / ξ_μ) exp (Q_μ(x))` of [Hadamard1893] §1 eq. (1)
(p. 171), and prove their basic analytic properties, power bounds near the origin, lower bounds on
`Real.log ‖E_m(z)‖`, and locally uniform convergence criteria for scaled factor products as
building blocks toward the full finite-order Hadamard factorization theorem
(`e^{G(x)} ∏ E_m(z / a_n)`).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.WeierstrassFactor` and `Norm`).

## Main definitions

* `Cslib.ForMathlib.Complex.weierstrassFactor`: the elementary factor `E_m(z)`.

## Main results

* `Cslib.ForMathlib.Complex.analyticOrderAt_weierstrassFactor_div_self`: `z ↦ E_m(z / a)` has a
  simple zero at `a ≠ 0`.
* `Cslib.ForMathlib.Complex.weierstrassFactor_eq_exp_neg_tail`: on `‖z‖ < 1`,
  `E_m(z) = exp (-logTail m z)`.
* `Cslib.ForMathlib.Complex.weierstrassFactor_sub_one_pow_bound`: `‖E_m(z) - 1‖ ≤ 2 * ‖z‖^(m+1)`
  for `‖z‖ ≤ 1 / 2`.
* `log_norm_weierstrassFactor_ge_log_norm_one_sub_nat_mul_max_one_norm_pow`:
  global lower bound for `Real.log ‖E_m(z)‖` in terms of `Real.log ‖1 - z‖`.
* `Cslib.ForMathlib.Complex.hasProdLocallyUniformlyOn_weierstrassFactor_div_of_summable_inv_pow`:
  locally uniform convergence on `ℂ` of `∏' n, E_m(z / a n)` when `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set

namespace Cslib.ForMathlib.Complex

/-! ## The Weierstrass factor -/

/-- The Weierstrass elementary factor `E_m(z) = (1 - z) * exp (partialLogSum m z)`. -/
def weierstrassFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp (partialLogSum m z)

/-- Defining formula for `weierstrassFactor m z`. -/
theorem weierstrassFactor_def (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = (1 - z) * Complex.exp (partialLogSum m z) := by
  unfold weierstrassFactor
  rfl

/-- At genus `0`, `E_0(z) = 1 - z`. -/
@[simp]
theorem weierstrassFactor_zero (z : ℂ) : weierstrassFactor 0 z = 1 - z := by
  simp [weierstrassFactor]

/-- At `z = 0`, every Weierstrass factor equals `1`. -/
@[simp]
theorem weierstrassFactor_at_zero (m : ℕ) : weierstrassFactor m 0 = 1 := by
  simp [weierstrassFactor]

/-- At `z = 1`, every Weierstrass factor vanishes. -/
@[simp]
theorem weierstrassFactor_at_one (m : ℕ) : weierstrassFactor m 1 = 0 := by
  simp [weierstrassFactor]

/-- `E_m(z) = 0` if and only if `z = 1`. -/
@[simp]
theorem weierstrassFactor_eq_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = 0 ↔ z = 1 := by
  rw [weierstrassFactor_def, mul_eq_zero]
  simp only [Complex.exp_ne_zero, or_false, sub_eq_zero]
  exact eq_comm

/-- For `a ≠ 0`, `E_m(z / a) = 0` if and only if `z = a`. -/
theorem weierstrassFactor_div_eq_zero_iff (m : ℕ) {a z : ℂ} (ha : a ≠ 0) :
    weierstrassFactor m (z / a) = 0 ↔ z = a := by
  simp [div_eq_one_iff_eq ha]

/-- Every Weierstrass elementary factor `E_m` is entire. -/
@[fun_prop]
theorem differentiable_weierstrassFactor (m : ℕ) :
    Differentiable ℂ (weierstrassFactor m) := by
  change Differentiable ℂ (fun z => (1 - z) * Complex.exp (partialLogSum m z))
  fun_prop

/-- Derivative of `E_m` at its root `z = 1`. -/
theorem hasDerivAt_weierstrassFactor_at_one (m : ℕ) :
    HasDerivAt (weierstrassFactor m) (-Complex.exp (partialLogSum m 1)) 1 := by
  have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1) 1 := by
    simpa using (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id 1)
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (partialLogSum m z))
      (Complex.exp (partialLogSum m 1) * ∑ j ∈ Finset.range m, (1 : ℂ) ^ j) 1 :=
    (Complex.hasDerivAt_exp (partialLogSum m 1)).comp 1 (hasDerivAt_partialLogSum m 1)
  rw [funext (weierstrassFactor_def m)]
  simpa using hsub.fun_mul hexp

/-- Value of `deriv (weierstrassFactor m) 1`. -/
@[simp]
theorem deriv_weierstrassFactor_at_one (m : ℕ) :
    deriv (weierstrassFactor m) 1 = -Complex.exp (partialLogSum m 1) :=
  (hasDerivAt_weierstrassFactor_at_one m).deriv

/-- Derivative of `z ↦ E_m(z / a)` at its root `z = a` for `a ≠ 0`. -/
theorem hasDerivAt_weierstrassFactor_div_at_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    HasDerivAt (fun z : ℂ => weierstrassFactor m (z / a))
      ((-Complex.exp (partialLogSum m 1)) / a) a := by
  have hcomp : HasDerivAt (fun z : ℂ => weierstrassFactor m (z / a))
      ((-Complex.exp (partialLogSum m 1)) * (1 / a)) a :=
    HasDerivAt.comp (x := a) (h := fun z : ℂ => z / a) (h₂ := weierstrassFactor m)
      (by simpa [ha] using hasDerivAt_weierstrassFactor_at_one m)
      ((hasDerivAt_id a).div_const a)
  simpa [div_eq_mul_inv] using hcomp

/-- Value of `deriv (fun z => weierstrassFactor m (z / a)) a` for `a ≠ 0`. -/
@[simp]
theorem deriv_weierstrassFactor_div_at_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    deriv (fun z : ℂ => weierstrassFactor m (z / a)) a = (-Complex.exp (partialLogSum m 1)) / a :=
  (hasDerivAt_weierstrassFactor_div_at_self m ha).deriv

/-- The elementary factor `z ↦ E_m(z / a)` has a simple zero at `a ≠ 0`. -/
theorem analyticOrderAt_weierstrassFactor_div_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (fun z : ℂ => weierstrassFactor m (z / a)) a = (1 : ℕ∞) := by
  have hF : AnalyticAt ℂ (fun z => weierstrassFactor m (z / a)) a :=
    (show Differentiable ℂ (fun z => weierstrassFactor m (z / a)) by fun_prop).analyticAt a
  refine hF.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((weierstrassFactor_div_eq_zero_iff m ha).2 rfl) ?_
  rw [deriv_weierstrassFactor_div_at_self m ha]
  exact div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) ha

/-- The natural-valued analytic order of `z ↦ E_m(z / a)` at `a ≠ 0` is `1`. -/
theorem analyticOrderNatAt_weierstrassFactor_div_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderNatAt (fun z : ℂ => weierstrassFactor m (z / a)) a = 1 := by
  simp [analyticOrderNatAt, analyticOrderAt_weierstrassFactor_div_self m ha]

/-- On the open unit disk `‖z‖ < 1`, `E_m(z) = exp (-logTail m z)`. -/
theorem weierstrassFactor_eq_exp_neg_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    weierstrassFactor m z = Complex.exp (-logTail m z) := by
  have hz_ne_1 : 1 - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl _ hz
  rw [weierstrassFactor_def, ← Complex.exp_log hz_ne_1, ← Complex.exp_add]
  have hdecomp := neg_log_one_sub_eq_partialLogSum_add_logTail hz m
  congr 1
  linear_combination -hdecomp

/-! ## Power bound -/

/-- For `‖z‖ ≤ 1 / 2`, `‖E_m(z) - 1‖ ≤ 2 * ‖z‖^(m+1)`. -/
theorem weierstrassFactor_sub_one_pow_bound {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor m z - 1‖ ≤ 2 * ‖z‖ ^ (m + 1) := by
  cases m with
  | zero =>
      simp only [weierstrassFactor_zero, sub_sub_cancel_left, norm_neg, zero_add, pow_one]
      linarith [norm_nonneg z]
  | succ m =>
      have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
      rw [weierstrassFactor_eq_exp_neg_tail (m + 1) hz_lt]
      have htail : ‖logTail (m + 1) z‖ ≤ ‖z‖ ^ (m + 2) := by
        have h := norm_logTail_le_two_mul_norm_pow_div hz (m + 1)
        have hdiv : (2 : ℝ) * ‖z‖ ^ (m + 2) / ((m + 1 : ℕ) + 1 : ℝ) ≤ ‖z‖ ^ (m + 2) := by
          have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by
            norm_cast
            omega
          calc (2 : ℝ) * ‖z‖ ^ (m + 2) / ((m + 1 : ℕ) + 1 : ℝ)
              ≤ (2 : ℝ) * ‖z‖ ^ (m + 2) / 2 := by gcongr
            _ = ‖z‖ ^ (m + 2) := by ring
        exact h.trans hdiv
      have hle1 : ‖-logTail (m + 1) z‖ ≤ 1 := by
        rw [norm_neg]
        calc ‖logTail (m + 1) z‖
            ≤ ‖z‖ ^ (m + 2) := htail
          _ ≤ (1 / 2 : ℝ) ^ (m + 2) := pow_le_pow_left₀ (norm_nonneg z) hz _
          _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hexp := (Complex.norm_exp_sub_one_le hle1).trans_eq (by rw [norm_neg])
      exact hexp.trans (by gcongr)

/-! ## Lower bounds on `Real.log ‖weierstrassFactor m z‖` -/

/-- Global lower bound `Real.log ‖1 - z‖ - ‖partialLogSum m z‖ ≤ Real.log ‖E_m(z)‖`. -/
theorem log_norm_weierstrassFactor_ge_log_norm_one_sub_sub (m : ℕ) (z : ℂ) :
    Real.log ‖1 - z‖ - ‖partialLogSum m z‖ ≤ Real.log ‖weierstrassFactor m z‖ := by
  by_cases hz1 : z = 1
  · subst hz1
    simp
  have hnorm_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have hlog : Real.log ‖weierstrassFactor m z‖ = Real.log ‖1 - z‖ + (partialLogSum m z).re := by
    rw [weierstrassFactor_def, norm_mul, Complex.norm_exp,
      Real.log_mul hnorm_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hre : -‖partialLogSum m z‖ ≤ (partialLogSum m z).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  linarith

/-- Lower bound `(-2) * ‖z‖^(m+1) ≤ Real.log ‖E_m(z)‖` for `‖z‖ ≤ 1 / 2`. -/
theorem log_norm_weierstrassFactor_ge_neg_two_pow {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (-2 : ℝ) * ‖z‖ ^ (m + 1) ≤ Real.log ‖weierstrassFactor m z‖ := by
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  rw [weierstrassFactor_eq_exp_neg_tail m hz_lt, Complex.norm_exp, Real.log_exp]
  have hre : -‖logTail m z‖ ≤ (-logTail m z).re := by
    simpa [norm_neg] using neg_le_of_abs_le (Complex.abs_re_le_norm (-logTail m z))
  have htail := (norm_logTail_le_two_mul_norm_pow_div hz m).trans
    (div_le_self (by positivity) (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]))
  linarith

/-- Global lower bound `Real.log ‖1 - z‖ - m * max 1 (‖z‖^m) ≤ Real.log ‖E_m(z)‖`. -/
theorem log_norm_weierstrassFactor_ge_log_norm_one_sub_nat_mul_max_one_norm_pow
    (m : ℕ) (z : ℂ) :
    Real.log ‖1 - z‖ - (m : ℝ) * max 1 (‖z‖ ^ m) ≤ Real.log ‖weierstrassFactor m z‖ := by
  calc Real.log ‖1 - z‖ - (m : ℝ) * max 1 (‖z‖ ^ m)
      ≤ Real.log ‖1 - z‖ - ‖partialLogSum m z‖ := by
        gcongr
        exact norm_partialLogSum_le_nat_mul_max_one_norm_pow m z
    _ ≤ Real.log ‖weierstrassFactor m z‖ :=
        log_norm_weierstrassFactor_ge_log_norm_one_sub_sub m z

/-! ## Locally uniform convergence of products of scaled factors -/

/-- If `∑ ‖a n‖⁻¹ ^ (m + 1)` converges and `a n ≠ 0` everywhere, then `‖a n‖ → ∞`. -/
theorem tendsto_norm_atTop_of_summable_inv_pow {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    Filter.Tendsto (fun n : ℕ => ‖a n‖) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro C
  let M : ℝ := max C 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have htend : Filter.Tendsto (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1)) Filter.atTop (nhds 0) := by
    simpa [Nat.cofinite_eq_atTop] using h_sum.tendsto_cofinite_zero
  filter_upwards [htend.eventually (eventually_lt_nhds (pow_pos (inv_pos.mpr hMpos) (m + 1)))]
    with n hn
  have hinv_lt : ‖a n‖⁻¹ < M⁻¹ :=
    lt_of_pow_lt_pow_left₀ (m + 1) (inv_nonneg.mpr hMpos.le) hn
  have hanorm_pos : 0 < ‖a n‖ := norm_pos_iff.mpr (h_nonzero n)
  exact (le_max_left C 1).trans ((inv_lt_inv₀ hanorm_pos hMpos).1 hinv_lt).le

private lemma eventually_le_norm_div_two_of_summable_inv_pow {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    ∀ R : ℝ, ∀ᶠ n in Filter.atTop, R ≤ ‖a n‖ / 2 := by
  intro R
  have htend := tendsto_norm_atTop_of_summable_inv_pow h_sum h_nonzero
  filter_upwards [(Filter.tendsto_atTop.1 htend) (2 * R)] with n hn
  linarith

/-- Scaled power bound `‖E_m(z / a) - 1‖ ≤ 2 * ‖z‖^(m+1) / ‖a‖^(m+1)` for `‖z‖ ≤ ‖a‖ / 2`. -/
theorem norm_weierstrassFactor_div_sub_one_le_pow_div (m : ℕ) {a z : ℂ}
    (hza : ‖z‖ ≤ ‖a‖ / 2) :
    ‖weierstrassFactor m (z / a) - 1‖ ≤ 2 * ‖z‖ ^ (m + 1) / ‖a‖ ^ (m + 1) := by
  by_cases ha : a = 0
  · have hz : z = 0 := norm_eq_zero.mp (le_antisymm (by simpa [ha] using hza) (norm_nonneg z))
    simp [ha, hz]
  · have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hza' : ‖z / a‖ ≤ 1 / 2 := by
      rw [Complex.norm_div, div_le_iff₀ ha']
      linarith
    have hbase := weierstrassFactor_sub_one_pow_bound (m := m) (z := z / a) hza'
    calc ‖weierstrassFactor m (z / a) - 1‖
        ≤ 2 * (‖z‖ / ‖a‖) ^ (m + 1) := by simpa [Complex.norm_div] using hbase
      _ = 2 * ‖z‖ ^ (m + 1) / ‖a‖ ^ (m + 1) := by rw [div_pow, mul_div_assoc']

/-- Pointwise absolute summability of `‖E_m(z / a n) - 1‖` under `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`. -/
theorem summable_norm_weierstrassFactor_div_sub_one_of_summable_inv_pow {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) (z : ℂ) :
    Summable (fun n : ℕ => ‖weierstrassFactor m (z / a n) - 1‖) := by
  have hbound : Summable (fun n : ℕ => 2 * ‖z‖ ^ (m + 1) / ‖a n‖ ^ (m + 1)) := by
    simpa [div_eq_mul_inv, inv_pow, mul_assoc] using h_sum.mul_left (2 * ‖z‖ ^ (m + 1))
  refine Summable.of_norm_bounded_eventually_nat hbound ?_
  filter_upwards [eventually_le_norm_div_two_of_summable_inv_pow h_sum h_nonzero ‖z‖] with n hn
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    norm_weierstrassFactor_div_sub_one_le_pow_div m hn

/-- Uniform convergence on a compact set `K` of `∏' n, E_{m n}(z / a n)`. -/
theorem hasProdUniformlyOn_weierstrassFactor_div_of_bound {K : Set ℂ} (hK : IsCompact K)
    {m : ℕ → ℕ} {a : ℕ → ℂ} {R : ℝ}
    (hR : ∀ z ∈ K, ‖z‖ ≤ R) (hsmall : ∀ᶠ n in Filter.atTop, R ≤ ‖a n‖ / 2)
    (hsumm : Summable (fun n : ℕ => R ^ (m n + 1) / ‖a n‖ ^ (m n + 1))) :
    HasProdUniformlyOn (fun n z => weierstrassFactor (m n) (z / a n))
      (fun z => ∏' n, weierstrassFactor (m n) (z / a n)) K := by
  have hbound :
      ∀ᶠ n in Filter.atTop, ∀ z ∈ K,
        ‖weierstrassFactor (m n) (z / a n) - 1‖ ≤ 2 * R ^ (m n + 1) / ‖a n‖ ^ (m n + 1) := by
    filter_upwards [hsmall] with n hn z hz
    refine (norm_weierstrassFactor_div_sub_one_le_pow_div (m n) ((hR z hz).trans hn)).trans ?_
    gcongr
    exact hR z hz
  have hcts : ∀ n, ContinuousOn (fun z => weierstrassFactor (m n) (z / a n) - 1) K := by
    intro n
    exact (((differentiable_weierstrassFactor (m n)).continuous.comp
      (continuous_id.div_const (a n))).sub continuous_const).continuousOn
  have hsumm2 : Summable (fun n : ℕ => 2 * R ^ (m n + 1) / ‖a n‖ ^ (m n + 1)) := by
    simpa [mul_div_assoc'] using hsumm.mul_left 2
  simpa using hsumm2.hasProdUniformlyOn_nat_one_add (K := K)
    (f := fun n z => weierstrassFactor (m n) (z / a n) - 1) hK hbound hcts

/-- Locally uniform convergence on `ℂ` of `∏' n, E_{m n}(z / a n)` when `a n → ∞` and
`∑ (R / ‖a n‖)^(m n + 1)` converges for all `R ≥ 0`. -/
theorem hasProdLocallyUniformlyOn_weierstrassFactor_div
    {m : ℕ → ℕ} {a : ℕ → ℂ}
    (hsmall : ∀ R ≥ 0, ∀ᶠ n in Filter.atTop, R ≤ ‖a n‖ / 2)
    (hsumm : ∀ R ≥ 0, Summable (fun n : ℕ => R ^ (m n + 1) / ‖a n‖ ^ (m n + 1))) :
    HasProdLocallyUniformlyOn (fun n z => weierstrassFactor (m n) (z / a n))
      (fun z => ∏' n, weierstrassFactor (m n) (z / a n)) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := (hK.image continuous_norm).bddAbove
  let R' := max R 0
  refine hasProdUniformlyOn_weierstrassFactor_div_of_bound hK (fun z hz => ?_)
    (hsmall R' (le_max_right _ _)) (hsumm R' (le_max_right _ _))
  exact (hR (mem_image_of_mem _ hz)).trans (le_max_left _ _)

/-- Locally uniform convergence on `ℂ` for fixed genus `m` under `∑ ‖a n‖⁻¹ ^ (m + 1) < ∞`. -/
theorem hasProdLocallyUniformlyOn_weierstrassFactor_div_of_summable_inv_pow {m : ℕ} {a : ℕ → ℂ}
    (h_sum : Summable (fun n : ℕ => ‖a n‖⁻¹ ^ (m + 1))) (h_nonzero : ∀ n, a n ≠ 0) :
    HasProdLocallyUniformlyOn (fun n z => weierstrassFactor m (z / a n))
      (fun z => ∏' n, weierstrassFactor m (z / a n)) Set.univ := by
  refine hasProdLocallyUniformlyOn_weierstrassFactor_div
    (fun R _ => eventually_le_norm_div_two_of_summable_inv_pow h_sum h_nonzero R) (fun R _ => ?_)
  simpa [div_eq_mul_inv, inv_pow, mul_comm] using h_sum.mul_left (R ^ (m + 1))

private example (z : ℂ) : weierstrassFactor 0 z = 1 - z := by simp
private example : weierstrassFactor 1 1 = 0 := by simp
private example : weierstrassFactor 2 0 = 1 := by simp

end Cslib.ForMathlib.Complex
