/-
Copyright (c) 2025 Stefan Kebekus, 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Complex/EntireZeroCounting.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Zero-counting bounds and convergence-exponent summability

This file establishes closed-ball zero-counting bounds under finite-order exponential
radial-power growth `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) and Hadamard's
zero-exponent summability theorem ([Hadamard1893], Part II, §§26–28, pp. 198–204 (PDF pp. 29–35)).

Hadamard proves the root-modulus growth theorem (§27, pp. 199–202) and deduces convergence of
`∑ ρ_p ^ (-(E + 1))` for any integer `E + 1 > λ` (§28, pp. 202–204) via Taylor-coefficient
determinants; here the stronger real-exponent conclusion for every `τ > ρ` (and every natural
exponent `n > ρ`) is obtained by building internally on Mathlib's `ValueDistribution` Jensen
machinery and dyadic-shell estimates on `MeromorphicOn.divisor f Set.univ`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`Analysis.Complex.ValueDistribution.LogCounting.{Basic,Growth}`,
`Analysis.Complex.HadamardFactorization.Summability`, and
`Analysis.SpecialFunctions.Log.Dyadic`), reusing Mathlib's `sum_toClosedBall_le_logCounting` and
`locallyFinsuppWithin.discreteSupport`.

## Main definitions

* `Cslib.ForMathlib.Complex.massClosedBall₀`: multiplicity-weighted count of nonzero support points
  in a closed ball `closedBall 0 |R|`.

## Main results

* `Cslib.ForMathlib.Complex.massClosedBall₀_nonneg`: non-negativity of `massClosedBall₀` for
  `0 ≤ D`.
* `Cslib.ForMathlib.Complex.massClosedBall₀_mono`: monotonicity of `massClosedBall₀` in `|R|`.
* `Cslib.ForMathlib.Complex.finite_nonzero_support_norm_le` and
  `Cslib.ForMathlib.Complex.ncard_nonzero_support_norm_le_massClosedBall₀`: finiteness and
  cardinality bound for nonzero zeros with `‖z‖ ≤ |R|`.
* `Cslib.ForMathlib.Complex.jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff`:
  supporting Jensen identity for `ValueDistribution.logCounting f 0 R` of an entire function `f`.
* `Cslib.ForMathlib.Complex.log_two_mul_massClosedBall₀_le_logCounting`: supporting counting
  inequality `Real.log 2 * massClosedBall₀ D R ≤ D.logCounting (2 * R)` for `1 / 2 ≤ R`.
* `Cslib.ForMathlib.Complex.logCounting_divisor_le_of_log_growth` and
  `Cslib.ForMathlib.Complex.massClosedBall₀_divisor_le_of_growth`: `O((1 + R) ^ ρ)` bounds under
  `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)`.
* `Cslib.ForMathlib.Complex.tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth`:
  explicit geometric dyadic-shell upper bound.
* `Cslib.ForMathlib.Complex.summable_norm_inv_rpow_of_exp_growth`,
  `Cslib.ForMathlib.Complex.summable_norm_inv_rpow_support_of_exp_growth`, and
  `Cslib.ForMathlib.Complex.summable_norm_inv_pow_of_exp_growth`: Hadamard zero-exponent
  summability for every real `τ > ρ` and integer `n > ρ` ([Hadamard1893], Part II, §§26–28,
  pp. 198–204 (PDF pp. 29–35)).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Filter Function MeromorphicOn Metric Real Set
open scoped Topology

namespace Cslib.ForMathlib.Complex

/-! ### Closed-ball zero mass and cardinality bounds -/

open Classical in
/-- Total multiplicity of nonzero support points of `D` in `closedBall (0 : E) |R|`.
Requires `[ProperSpace E]` (matching `Function.locallyFinsuppWithin.logCounting`) so that
`closedBall (0 : E) |R|` is compact and `D.toClosedBall R` has finite support rather than
`finsum` falling back to `0` on an infinite support set. -/
-- `[ProperSpace E]` restricts the public domain; `finsum` itself does not require it.
@[expose, nolint unusedArguments]
def massClosedBall₀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : Function.locallyFinsupp E ℤ) (R : ℝ) : ℝ :=
  ∑ᶠ z : E, if z = 0 then (0 : ℝ) else (D.toClosedBall R z : ℝ)

/-- For a non-negative `D`, `massClosedBall₀ D R` is non-negative. -/
theorem massClosedBall₀_nonneg {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) :
    0 ≤ massClosedBall₀ D R := by
  classical
  refine finsum_nonneg fun z => ?_
  split_ifs
  · rfl
  · exact Int.cast_nonneg
      (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R) hD z)

/-- Monotonicity of `massClosedBall₀` in `|R|` for non-negative `D`. -/
theorem massClosedBall₀_mono {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) {R₁ R₂ : ℝ} (hR : |R₁| ≤ |R₂|) :
    massClosedBall₀ D R₁ ≤ massClosedBall₀ D R₂ := by
  classical
  have hfin (R : ℝ) : (Function.support fun z : E =>
      if z = 0 then (0 : ℝ) else (D.toClosedBall R z : ℝ)).Finite :=
    ((D.toClosedBall R).finiteSupport (isCompact_closedBall 0 |R|)).subset fun _ hz hz0 =>
      hz (by simp [hz0])
  refine finsum_le_finsum (hfin R₁) (hfin R₂) fun z => ?_
  split_ifs
  · rfl
  · by_cases hz1 : z ∈ closedBall (0 : E) |R₁|
    · rw [D.toClosedBall_eval_within hz1,
        D.toClosedBall_eval_within (closedBall_subset_closedBall hR hz1)]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz1, Int.cast_zero]
      exact Int.cast_nonneg
        (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R₂) hD z)

/-- Nonzero support points of `D` in the closed ball `closedBall 0 |R|` form a finite set. -/
theorem finite_nonzero_support_norm_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : Function.locallyFinsupp E ℤ) (R : ℝ) :
    {z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|}.Finite :=
  ((D.toClosedBall R).finiteSupport (isCompact_closedBall (0 : E) |R|)).subset
    fun _ ⟨hzD, _, hzR⟩ => by
      simpa [D.toClosedBall_eval_within (mem_closedBall_zero_iff.mpr hzR)] using hzD

private lemma tsum_divisor_norm_le_massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) {R : ℝ}
    {s : Set E} (hs : ∀ z ∈ s, z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|) :
    ∑' z : s, (D z.val : ℝ) ≤ massClosedBall₀ D R := by
  classical
  have hfin : (s.indicator fun z => (D z : ℝ)).support.Finite :=
    ((finite_nonzero_support_norm_le D R).subset hs).subset Set.support_indicator_subset
  rw [tsum_subtype s fun z => (D z : ℝ), tsum_eq_finsum hfin]
  refine finsum_le_finsum hfin
    (((D.toClosedBall R).finiteSupport (isCompact_closedBall 0 |R|)).subset fun _ hz hz0 =>
      hz (by simp [hz0])) fun z => ?_
  by_cases hz : z ∈ s
  · obtain ⟨-, hz0, hzR⟩ := hs z hz
    rw [Set.indicator_of_mem hz, ite_eq_right hz0,
      D.toClosedBall_eval_within (mem_closedBall_zero_iff.mpr hzR)]
  · rw [Set.indicator_of_notMem hz]
    split_ifs
    · rfl
    · exact Int.cast_nonneg
        (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R) hD z)

/-- The number of distinct nonzero support points in `closedBall 0 |R|` is at most
`massClosedBall₀ D R`. -/
theorem ncard_nonzero_support_norm_le_massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) :
    ({z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|}.ncard : ℝ) ≤ massClosedBall₀ D R := by
  set s : Set E := {z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|}
  have : Fintype s := (finite_nonzero_support_norm_le D R).fintype
  calc (s.ncard : ℝ)
      = ∑' _ : s, (1 : ℝ) := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, tsum_fintype, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ ∑' z : s, (D z.val : ℝ) := Summable.tsum_le_tsum
        (fun z => by exact_mod_cast Int.add_one_le_of_lt ((hD z.val).lt_of_ne' z.property.1))
        Summable.of_finite Summable.of_finite
    _ ≤ massClosedBall₀ D R := tsum_divisor_norm_le_massClosedBall₀ hD fun _ hz => hz

/-! ### Supporting Jensen formula and growth bounds on integrated counting -/

/-- Supporting Jensen identity for `ValueDistribution.logCounting` on the zero divisor of an
entire function `f`. At `f = 0`, the identity holds by Mathlib's junk-value conventions
(`Real.log 0 = 0`, `MeromorphicOn.divisor 0 Set.univ = 0`, `meromorphicTrailingCoeffAt 0 0 = 0`). -/
theorem jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℝ} (hR : R ≠ 0) :
    ValueDistribution.logCounting f 0 R =
      Real.circleAverage (fun z => Real.log ‖f z‖) 0 R -
        Real.log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hD := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  simpa [ValueDistribution.logCounting_top, negPart_eq_zero.mpr hD] using
    ValueDistribution.logCounting_zero_sub_logCounting_top_eq_circleAverage_sub_const
      (fun z => (hf.analyticAt z).meromorphicAt) hR

/-- Supporting zero-counting inequality: for non-negative `D` on `ℂ` and `1 / 2 ≤ R`,
`Real.log 2 * massClosedBall₀ D R ≤ D.logCounting (2 * R)`. -/
theorem log_two_mul_massClosedBall₀_le_logCounting {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {R : ℝ} (hR : 1 / 2 ≤ R) :
    Real.log 2 * massClosedBall₀ D R ≤ Function.locallyFinsuppWithin.logCounting D (2 * R) := by
  classical
  have hRpos : 0 < R := by linarith
  have hsub : closedBall (0 : ℂ) |R| ⊆ closedBall (0 : ℂ) |2 * R| :=
    closedBall_subset_closedBall <| by
      simpa [abs_mul] using le_mul_of_one_le_left (abs_nonneg R) one_le_two
  rw [massClosedBall₀, mul_finsum, Function.locallyFinsuppWithin.logCounting,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine le_add_of_le_of_nonneg (finsum_le_finsum
    (((D.toClosedBall R).finiteSupport (isCompact_closedBall 0 |R|)).subset fun _ hz hz0 =>
      hz (by simp [hz0]))
    (((D.toClosedBall (2 * R)).finiteSupport (isCompact_closedBall 0 |2 * R|)).subset
      fun _ hz hz0 => hz (by simp [hz0])) fun z => ?_)
    (mul_nonneg (Int.cast_nonneg (hD 0)) (Real.log_nonneg (by linarith)))
  by_cases hz2R : z ∈ closedBall (0 : ℂ) |2 * R|
  · by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [ite_eq_right hz0, D.toClosedBall_eval_within hz2R]
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      by_cases hzR : z ∈ closedBall (0 : ℂ) |R|
      · have hzn : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff, abs_of_pos hRpos] using hzR
        rw [D.toClosedBall_eval_within hzR, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log two_pos ((le_mul_inv_iff₀ hzpos).2 (by linarith)))
          (Int.cast_nonneg (hD z))
      · have hzn : ‖z‖ ≤ 2 * R := by
          simpa [mem_closedBall_zero_iff, abs_of_pos (mul_pos two_pos hRpos)] using hz2R
        rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzR, Int.cast_zero, mul_zero]
        exact mul_nonneg (Int.cast_nonneg (hD z))
          (Real.log_nonneg ((le_mul_inv_iff₀ hzpos).2 (by linarith)))
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz2R,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ fun h => hz2R (hsub h)]

private lemma const_of_exp_growth_lt_zero {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) (hCneg : C < 0) :
    ρ = 0 ∧ (∃ c : ℂ, c ≠ 0 ∧ f = fun _ => c) ∧
      0 ≤ C + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  obtain ⟨c, hc_eq⟩ := hf.exists_eq_const_of_bounded <| isBounded_iff_forall_norm_le.2 ⟨1, by
    rintro _ ⟨z, rfl⟩
    exact (hC z).trans <| Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg hCneg.le (by positivity)⟩
  have hfc : f = fun _ => c := hc_eq
  subst hfc
  have hc : c ≠ 0 := fun hc0 => hf_ne (funext fun _ => hc0)
  have hρ0 : ρ = 0 := by
    by_contra hρne
    obtain ⟨R, hR, hR1⟩ := (((tendsto_rpow_atTop (hρ.lt_of_ne' hρne)).eventually_gt_atTop
      (-Real.log ‖c‖ / (-C))).and (eventually_ge_atTop (1 : ℝ))).exists
    have hlog := Real.log_le_log (norm_pos_iff.mpr hc) (hC (R - 1 : ℝ))
    rw [Real.log_exp, Complex.norm_real, Real.norm_of_nonneg (by linarith), add_sub_cancel] at hlog
    have := (div_lt_iff₀ (neg_pos.mpr hCneg)).mp hR
    nlinarith
  have hlogc : Real.log ‖c‖ ≤ C :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr hc)).2 (by simpa using hC 0)
  refine ⟨hρ0, ⟨c, hc, rfl⟩, ?_⟩
  rw [meromorphicTrailingCoeffAt_const]
  linarith [neg_le_abs (Real.log ‖c‖)]

/-- An entire growth bound `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`, `f ≠ 0`) controls
`ValueDistribution.logCounting f 0 R` by `O((1 + |R|) ^ ρ)`. -/
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) (R : ℝ) :
    ValueDistribution.logCounting f 0 R ≤
      C * (1 + |R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  by_cases hC0 : 0 ≤ C
  · rcases eq_or_ne R 0 with rfl | hR
    · simp only [ValueDistribution.logCounting_eval_zero, abs_zero, add_zero]
      positivity
    · rw [jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff hf hR]
      have hAvg := circleAverage_mono_on_of_le_circle (a := C * (1 + |R|) ^ ρ)
        (MeromorphicOn.circleIntegrable_log_norm fun z _ => (hf.analyticAt z).meromorphicAt)
        (fun z (hz : z ∈ sphere (0 : ℂ) |R|) => by
          by_cases hfz : f z = 0
          · rw [hfz, norm_zero, Real.log_zero]
            positivity
          · simpa [mem_sphere_zero_iff_norm.mp hz] using
              Real.log_le_log (norm_pos_iff.mpr hfz) (hC z))
      linarith [neg_le_abs (Real.log ‖meromorphicTrailingCoeffAt f 0‖)]
  · obtain ⟨hρ0, ⟨c, -, rfl⟩, hconst⟩ :=
      const_of_exp_growth_lt_zero hρ hf hf_ne hC (lt_of_not_ge hC0)
    simpa [hρ0] using hconst

/-- Under `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`, `f ≠ 0`), the closed-ball nonzero
divisor mass at radius `R ≥ 1` is `O((1 + R) ^ ρ)`. -/
theorem massClosedBall₀_divisor_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (MeromorphicOn.divisor f Set.univ) R ≤
      (C * (1 + 2 * R) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2 := by
  have hD := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have hupp := logCounting_divisor_le_of_log_growth hρ hf hf_ne hC (2 * R)
  rw [ValueDistribution.logCounting_zero, posPart_eq_self.mpr hD, abs_of_pos (by linarith)] at hupp
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).2 <| by
    linarith [(log_two_mul_massClosedBall₀_le_logCounting hD (by linarith)).trans hupp]

/-! ### Dyadic-shell estimates and Hadamard zero-exponent summability -/

/-- Explicit geometric dyadic-shell upper bound for the weighted inverse-power sum of nonzero
zeros of an entire function `f` satisfying `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)`. -/
theorem tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth
    {f : ℂ → ℂ} {ρ τ C r0 : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ))
    (hr0 : 0 < r0) (k : ℕ) (hk : 1 ≤ r0 * (2 : ℝ) ^ (k + 1)) :
    (∑' z : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0 ∧
        r0 * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)},
      ((MeromorphicOn.divisor f Set.univ z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ)) ≤
      ((C / Real.log 2) * (1 + 4 * r0) ^ ρ * r0 ^ (-τ)) * ((2 : ℝ) ^ (ρ - τ)) ^ k +
        ((|Real.log ‖meromorphicTrailingCoeffAt f 0‖| / Real.log 2) * r0 ^ (-τ)) *
          ((2 : ℝ) ^ (-τ)) ^ k := by
  set D := MeromorphicOn.divisor f Set.univ
  have hD := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  by_cases hC0 : 0 ≤ C
  · set rk : ℝ := r0 * (2 : ℝ) ^ k
    let S : Set ℂ := {z | z ∈ D.support ∧ z ≠ 0 ∧ rk ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)}
    have hS : ∀ z ∈ S, z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |r0 * (2 : ℝ) ^ (k + 1)| := fun _ hz =>
      ⟨hz.1, hz.2.1, hz.2.2.2.le.trans (le_abs_self _)⟩
    have : Fintype S := ((finite_nonzero_support_norm_le D _).subset hS).fintype
    have hdyad : (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      rw [Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by
        rw [pow_succ]
        nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)]) hρ
    calc (∑' z : S, (D z.val : ℝ) * ‖z.val‖ ^ (-τ))
        ≤ (∑' z : S, (D z.val : ℝ)) * rk ^ (-τ) := by
            rw [← tsum_mul_right]
            exact Summable.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) z.property.2.2.1 (neg_nonpos.mpr hτ))
              (Int.cast_nonneg (hD z.val))) Summable.of_finite Summable.of_finite
      _ ≤ ((C * ((1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k) +
            |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2) * rk ^ (-τ) :=
          mul_le_mul_of_nonneg_right
            ((tsum_divisor_norm_le_massClosedBall₀ hD hS).trans
              ((massClosedBall₀_divisor_le_of_growth hρ hf hf_ne hC hk).trans (by gcongr)))
            (by positivity)
      _ = _ := by
          rw [Real.mul_rpow hr0.le (by positivity), ← Real.rpow_pow_comm zero_le_two,
            sub_eq_add_neg, Real.rpow_add two_pos, mul_pow]
          ring
  · obtain ⟨hρ0, ⟨c, -, rfl⟩, hconst⟩ :=
      const_of_exp_growth_lt_zero hρ hf hf_ne hC (lt_of_not_ge hC0)
    rw [show (∑' z : {z : ℂ // z ∈ D.support ∧ z ≠ 0 ∧ r0 * (2 : ℝ) ^ k ≤ ‖z‖ ∧
        ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)}, ((D z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ)) = 0 by simp [D],
      hρ0, zero_sub, Real.rpow_zero, mul_one]
    exact (mul_nonneg (div_nonneg hconst (Real.log_nonneg one_le_two))
      (by positivity : 0 ≤ r0 ^ (-τ) * ((2 : ℝ) ^ (-τ)) ^ k)).trans_eq (by ring)

/-- **Hadamard zero-exponent summability** ([Hadamard1893], Part II, §§26–28, pp. 198–204
(PDF pp. 29–35)): for an entire function `f ≠ 0` satisfying
`‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) and any real exponent `τ > ρ`, the
multiplicity-weighted series `∑ (divisor f univ a) * ‖a‖ ^ (-τ)` over nonzero points `a ≠ 0` is
summable. -/
theorem summable_norm_inv_rpow_of_exp_growth {f : ℂ → ℂ} {ρ τ C : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) * ‖a.val‖ ^ (-τ)) := by
  set D := MeromorphicOn.divisor f Set.univ
  have hD := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  let s : Set {z : ℂ // z ≠ 0} := {a | a.val ∈ D.support ∧ ‖a.val‖ < 1}
  have hs : s.Finite :=
    ((finite_nonzero_support_norm_le D 1).preimage Subtype.val_injective.injOn).subset
      fun a ⟨h1, h2⟩ => ⟨h1, a.property, by simpa using h2.le⟩
  refine hs.summable_compl_iff.mp ?_
  let Shell (k : ℕ) : Set ℂ :=
    {z | z ∈ D.support ∧ z ≠ 0 ∧ 1 * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < 1 * (2 : ℝ) ^ (k + 1)}
  let φ : (Σ k : ℕ, Shell k) → (sᶜ : Set {z : ℂ // z ≠ 0}) := fun ⟨_, ⟨z, _, hz0, hlo, _⟩⟩ =>
    ⟨⟨z, hz0⟩, fun h => not_lt_of_ge
      ((one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)).trans (by simpa using hlo)) h.right⟩
  have hφ : Function.Injective φ := by
    rintro ⟨k₁, z₁, _, _, h1lo, h1hi⟩ ⟨k₂, z₂, _, _, h2lo, h2hi⟩ h
    obtain rfl : z₁ = z₂ := congrArg (fun x : (sᶜ : Set {z : ℂ // z ≠ 0}) => x.val.val) h
    have hk {a b : ℕ} (ha : 1 * (2 : ℝ) ^ a ≤ ‖z₁‖) (hb : ‖z₁‖ < 1 * (2 : ℝ) ^ (b + 1)) :
        a ≤ b := Nat.lt_add_one_iff.1 <|
      (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (by linarith)
    obtain rfl : k₁ = k₂ := le_antisymm (hk h1lo h2hi) (hk h2lo h1hi)
    rfl
  refine (hφ.summable_iff fun a ha => ?_).mp ?_
  · have haD : a.val.val ∉ D.support := fun haD =>
      have h1 : 1 ≤ ‖a.val.val‖ := not_lt.1 fun hlt => a.property ⟨haD, hlt⟩
      ha ⟨⟨⌊Real.logb 2 ‖a.val.val‖⌋₊, a.val.val, haD, a.val.property,
        by simpa using (Real.le_logb_iff_rpow_le (one_lt_two : (1 : ℝ) < 2) (by linarith)).1
            (Nat.floor_le (Real.logb_nonneg (one_lt_two : (1 : ℝ) < 2) h1)),
        by simpa [← Real.rpow_natCast, Nat.cast_add_one] using
            (Real.logb_lt_iff_lt_rpow (b := 2) (one_lt_two : (1 : ℝ) < 2) (by linarith)).1
              (Nat.lt_floor_add_one _)⟩, Subtype.ext (Subtype.ext rfl)⟩
    simp [Function.notMem_support.mp haD]
  refine (summable_sigma_of_nonneg
    (f := fun p : Σ k : ℕ, Shell k => ((D p.snd.val : ℤ) : ℝ) * ‖p.snd.val‖ ^ (-τ)) fun p =>
      mul_nonneg (Int.cast_nonneg (hD p.snd.val)) (by positivity)).mpr ⟨fun k =>
    ((finite_nonzero_support_norm_le D (1 * (2 : ℝ) ^ (k + 1))).subset (t := Shell k)
      fun _ ⟨hzD, hz0, _, hhi⟩ => ⟨hzD, hz0, hhi.le.trans (le_abs_self _)⟩).summable
      (fun z : ℂ => ((D z : ℤ) : ℝ) * ‖z‖ ^ (-τ)), ?_⟩
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  have hgeom {r : ℝ} (hr : r < 0) : Summable fun k : ℕ => ((2 : ℝ) ^ r) ^ k :=
    summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr)
  exact Summable.of_nonneg_of_le
    (fun _ => tsum_nonneg fun z => mul_nonneg (Int.cast_nonneg (hD z.val)) (by positivity))
    (fun k => tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth
      hρ hτpos.le hf hf_ne hC one_pos k
      (by simpa using one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)))
    (((hgeom (sub_neg.2 hτ)).mul_left _).add ((hgeom (neg_neg_of_pos hτpos)).mul_left _))

/-- Unweighted support version of `summable_norm_inv_rpow_of_exp_growth`: for any `τ > ρ`,
`∑ ‖a‖ ^ (-τ)` over distinct nonzero zeros `a ∈ (MeromorphicOn.divisor f Set.univ).support`
(`a ≠ 0`) is summable. -/
theorem summable_norm_inv_rpow_support_of_exp_growth {f : ℂ → ℂ} {ρ τ C : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} =>
      ‖a.val‖ ^ (-τ)) := by
  have hD := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  refine ((summable_norm_inv_rpow_of_exp_growth hρ hτ hf hf_ne hC).comp_injective
    (i := fun a : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} =>
      (⟨a.val, a.property.2⟩ : {z : ℂ // z ≠ 0}))
    fun _ _ h => Subtype.ext (congrArg (fun x : {z : ℂ // z ≠ 0} => x.val) h)).of_nonneg_of_le
      (fun _ => by positivity) fun a => ?_
  have h1 : (1 : ℝ) ≤ (MeromorphicOn.divisor f Set.univ a.val : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt ((hD a.val).lt_of_ne' a.property.1)
  simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖a.val‖ ^ (-τ))

/-- Natural-exponent form of Hadamard zero-exponent summability ([Hadamard1893], Part II,
§28, pp. 202–204 (PDF pp. 33–35)): for every integer `n > ρ` (for example `n = ⌊ρ⌋₊ + 1`),
`∑ (divisor f univ a) * ‖a‖⁻¹ ^ n` over `a ≠ 0` is summable. -/
theorem summable_norm_inv_pow_of_exp_growth {f : ℂ → ℂ} {ρ C : ℝ} {n : ℕ}
    (hρ : 0 ≤ ρ) (hn : ρ < (n : ℝ)) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) * ‖a.val‖⁻¹ ^ n) := by
  refine (summable_norm_inv_rpow_of_exp_growth hρ hn hf hf_ne hC).congr fun a => ?_
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]

/-! ### Checked boundary and polynomial witnesses -/

/-- Simple-zero witness: `z - 1` has `1` nonzero zero in `closedBall 0 |1|` (`ncard = 1` and
`massClosedBall₀ = 1`) and satisfies natural-exponent summability at `n = ⌊1⌋₊ + 1 = 2`. -/
private example :
    {z : ℂ | z ∈ (MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ).support ∧
        z ≠ 0 ∧ ‖z‖ ≤ |(1 : ℝ)|}.ncard = 1 ∧
    massClosedBall₀ (MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ) 1 = 1 ∧
    Summable (fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ a.val : ℤ) : ℝ) *
        ‖a.val‖⁻¹ ^ (Nat.floor (1 : ℝ) + 1)) := by
  set D := MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ
  have hD_ne : ∀ z : ℂ, z ≠ 1 → D z = 0 := fun _ hz => MeromorphicOn.divisor_sub_const_of_ne hz
  have hD_one : D 1 = 1 := MeromorphicOn.divisor_sub_const_self (Set.mem_univ 1)
  have hsupp : {z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |(1 : ℝ)|} = {1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Function.mem_support]
    refine ⟨fun ⟨hzD, _, _⟩ => by_contra fun hz1 => hzD (hD_ne z hz1), ?_⟩
    rintro rfl
    exact ⟨by simp [hD_one], one_ne_zero, by simp⟩
  have hmass : massClosedBall₀ D 1 = 1 := by
    classical
    rw [massClosedBall₀, finsum_eq_single _ (1 : ℂ) fun z hz => ?_]
    · simp [D.toClosedBall_eval_within (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) |1|), hD_one]
    · by_cases hz0 : z = 0
      · simp [hz0]
      · simp only [ite_eq_right hz0]
        by_cases hzb : z ∈ closedBall (0 : ℂ) |1|
        · simp [D.toClosedBall_eval_within hzb, hD_ne z hz]
        · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzb]
  have hf : Differentiable ℂ (fun w : ℂ => w - 1) := differentiable_id.sub_const 1
  have hne : (fun w : ℂ => w - 1) ≠ 0 := fun h => by simpa using congrArg (fun g => g 0) h
  have hC : ∀ z : ℂ, ‖z - 1‖ ≤ Real.exp (1 * (1 + ‖z‖) ^ (1 : ℝ)) := fun z => by
    have htri : ‖z - 1‖ ≤ 1 + ‖z‖ := (norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])
    have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
    simpa using htri.trans hexp
  exact ⟨by rw [hsupp, Set.ncard_singleton], hmass,
    summable_norm_inv_pow_of_exp_growth (by norm_num) (by simp) hf hne hC⟩

/-- Origin exclusion and negative-`C` boundary witness: `f z = z` has `massClosedBall₀ = 0`, and
constant `Real.exp (-1)` shows negative `C` is admitted when `f ≠ 0`. -/
private example :
    massClosedBall₀ (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ) 1 = 0 ∧
    ValueDistribution.logCounting (fun _ : ℂ => (Real.exp (-1) : ℂ)) 0 1 ≤
      (-1 : ℝ) * (1 + |1|) ^ (0 : ℝ) +
        |Real.log ‖meromorphicTrailingCoeffAt (fun _ : ℂ => (Real.exp (-1) : ℂ)) 0‖| := by
  refine ⟨?_, ?_⟩
  · have hsupp : (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ).support ⊆ ({0} : Set ℂ) := by
      intro z hz
      by_contra hz0
      have hdiv : (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ) z = 0 := by
        change (MeromorphicOn.divisor id Set.univ) z = 0
        rw [MeromorphicOn.divisor_apply (fun _ _ => (analyticAt_id (𝕜 := ℂ)).meromorphicAt)
          (Set.mem_univ _), (analyticAt_id (𝕜 := ℂ)).meromorphicOrderAt_eq,
          ((analyticAt_id (𝕜 := ℂ)).analyticOrderAt_eq_zero).2 hz0]
        rfl
      exact hz hdiv
    rw [massClosedBall₀]
    refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [ite_eq_right hz0]
      by_cases hzb : z ∈ closedBall (0 : ℂ) |1|
      · have hznot : z ∉ (MeromorphicOn.divisor (fun w : ℂ => w) Set.univ).support :=
          fun h => hz0 (hsupp h)
        rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzb,
          Function.notMem_support.mp hznot, Int.cast_zero]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzb]
  · refine logCounting_divisor_le_of_log_growth (by norm_num) (differentiable_const _)
      (fun h => by simpa using congrArg (fun g => g 0) h) (fun z => ?_) 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp

/-- Counterexample showing `hR : 1 / 2 ≤ R` cannot be relaxed to `0 < R` in
`log_two_mul_massClosedBall₀_le_logCounting`, and `hf_ne : f ≠ 0` cannot be dropped in
`logCounting_divisor_le_of_log_growth`. -/
private example :
    (∃ D : Function.locallyFinsupp ℂ ℤ, 0 ≤ D ∧
      ¬ (Real.log 2 * massClosedBall₀ D (1 / 4) ≤ D.logCounting (2 * (1 / 4)))) ∧
    ¬ (ValueDistribution.logCounting (0 : ℂ → ℂ) 0 1 ≤
        (-1 : ℝ) * (1 + |1|) ^ (0 : ℝ) +
          |Real.log ‖meromorphicTrailingCoeffAt (0 : ℂ → ℂ) 0‖|) := by
  refine ⟨⟨Function.locallyFinsuppWithin.single (0 : ℂ) (2 : ℤ) +
      Function.locallyFinsuppWithin.single (1 / 4 : ℂ) (1 : ℤ), ?_, ?_⟩, ?_⟩
  · exact add_nonneg (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num))
      (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num))
  · set D := Function.locallyFinsuppWithin.single (0 : ℂ) (2 : ℤ) +
      Function.locallyFinsuppWithin.single (1 / 4 : ℂ) (1 : ℤ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hlc : D.logCounting (2 * (1 / 4)) = -Real.log 2 := by
      have h214 : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
      rw [h214, map_add, Pi.add_apply,
        Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by norm_num),
        Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by rw [h14]; norm_num)]
      have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hl14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
        ring
      rw [norm_zero, Real.log_zero, sub_zero, h14, hl12, hl14]
      ring
    have hmass : 1 ≤ massClosedBall₀ D (1 / 4) := by
      have hle := ncard_nonzero_support_norm_le_massClosedBall₀
        (add_nonneg (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num))
          (Function.locallyFinsuppWithin.single_nonneg.2 (by norm_num)) : 0 ≤ D) (1 / 4)
      have hmem : (1 / 4 : ℂ) ∈ {z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |(1 / 4 : ℝ)|} := by
        refine ⟨?_, by norm_num, by rw [h14]; norm_num⟩
        rw [Function.mem_support]
        simp [D]
      have hpos : 0 < ({z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |(1 / 4 : ℝ)|}).ncard :=
        (Set.ncard_pos (finite_nonzero_support_norm_le D (1 / 4))).2 ⟨1 / 4, hmem⟩
      have h1 : (1 : ℝ) ≤ ({z : ℂ | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |(1 / 4 : ℝ)|}).ncard := by
        exact_mod_cast hpos
      exact h1.trans hle
    intro hle
    rw [hlc] at hle
    nlinarith
  · simp

end Cslib.ForMathlib.Complex
