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

private lemma toClosedBall_nonneg_cast {E : Type*} [NormedAddCommGroup E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) (z : E) :
    (0 : ℝ) ≤ (D.toClosedBall R z : ℝ) :=
  Int.cast_nonneg (by simpa using map_nonneg (Function.locallyFinsuppWithin.toClosedBall R) hD z)

open Classical in
private lemma finite_support_massClosedBall₀_term {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (D : Function.locallyFinsupp E ℤ) (R : ℝ) :
    (Function.support fun z : E =>
      if z = 0 then (0 : ℝ) else (D.toClosedBall R z : ℝ)).Finite := by
  refine ((D.toClosedBall R).finiteSupport (isCompact_closedBall (0 : E) |R|)).subset ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro hz0
  exact hz (by simp [hz0])

/-- For a non-negative `D`, `massClosedBall₀ D R` is non-negative. -/
theorem massClosedBall₀_nonneg {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) :
    0 ≤ massClosedBall₀ D R := by
  classical
  refine finsum_nonneg fun z => ?_
  by_cases hz : z = 0
  · simp [hz]
  · simp only [ite_eq_right hz]
    exact toClosedBall_nonneg_cast hD R z

/-- Monotonicity of `massClosedBall₀` in `|R|` for non-negative `D`. -/
theorem massClosedBall₀_mono {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) {R₁ R₂ : ℝ} (hR : |R₁| ≤ |R₂|) :
    massClosedBall₀ D R₁ ≤ massClosedBall₀ D R₂ := by
  classical
  refine finsum_le_finsum (finite_support_massClosedBall₀_term D R₁)
    (finite_support_massClosedBall₀_term D R₂) fun z => ?_
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [ite_eq_right hz0]
    by_cases hz1 : z ∈ closedBall (0 : E) |R₁|
    · have hz2 : z ∈ closedBall (0 : E) |R₂| := closedBall_subset_closedBall hR hz1
      rw [D.toClosedBall_eval_within hz1, D.toClosedBall_eval_within hz2]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz1, Int.cast_zero]
      exact toClosedBall_nonneg_cast hD R₂ z

/-- Nonzero support points of `D` in the closed ball `closedBall 0 |R|` form a finite set. -/
theorem finite_nonzero_support_norm_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : Function.locallyFinsupp E ℤ) (R : ℝ) :
    {z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|}.Finite := by
  refine ((D.toClosedBall R).finiteSupport (isCompact_closedBall (0 : E) |R|)).subset ?_
  rintro z ⟨hzD, -, hzR⟩
  rw [Function.mem_support, D.toClosedBall_eval_within (mem_closedBall_zero_iff.mpr hzR)]
  exact hzD

private lemma tsum_divisor_norm_le_massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) {R : ℝ}
    {s : Set E} (hs : ∀ z ∈ s, z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|) :
    ∑' z : s, (D z.val : ℝ) ≤ massClosedBall₀ D R := by
  classical
  have hsfin : s.Finite := (finite_nonzero_support_norm_le D R).subset hs
  have : Fintype s := hsfin.fintype
  let g : E → ℝ := fun z => if z = 0 then 0 else (D.toClosedBall R z : ℝ)
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => by
    by_cases hz : z = 0
    · simp [g, hz]
    · simp only [g, ite_eq_right hz]
      exact toClosedBall_nonneg_cast hD R z
  have hg_eq : ∀ z : s, (D z.val : ℝ) = g z.val := fun z => by
    obtain ⟨-, hz0, hzR⟩ := hs z.val z.property
    simp only [g, ite_eq_right hz0]
    rw [D.toClosedBall_eval_within (mem_closedBall_zero_iff.mpr hzR)]
  have htsum : ∑' z : s, (D z.val : ℝ) = ∑ z ∈ hsfin.toFinset, g z := by
    rw [tsum_congr hg_eq, tsum_fintype]
    exact (Finset.sum_subtype hsfin.toFinset (fun z => hsfin.mem_toFinset) g).symm
  rw [htsum, massClosedBall₀]
  let F : Finset E := hsfin.toFinset ∪ (finite_support_massClosedBall₀_term D R).toFinset
  have hsub : hsfin.toFinset ⊆ F := Finset.subset_union_left
  have hsupp : Function.support g ⊆ F := fun z hz =>
    Finset.mem_union_right _ ((finite_support_massClosedBall₀_term D R).mem_toFinset.2 hz)
  rw [finsum_eq_sum_of_support_subset g hsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hg_nonneg z

/-- The number of distinct nonzero support points in `closedBall 0 |R|` is at most
`massClosedBall₀ D R`. -/
theorem ncard_nonzero_support_norm_le_massClosedBall₀ {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {D : Function.locallyFinsupp E ℤ} (hD : 0 ≤ D) (R : ℝ) :
    ({z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|}.ncard : ℝ) ≤ massClosedBall₀ D R := by
  set s : Set E := {z : E | z ∈ D.support ∧ z ≠ 0 ∧ ‖z‖ ≤ |R|}
  have hs : s.Finite := finite_nonzero_support_norm_le D R
  have : Fintype s := hs.fintype
  have h1 : (s.ncard : ℝ) = ∑' _z : s, (1 : ℝ) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, tsum_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [h1]
  have hle : ∑' z : s, (1 : ℝ) ≤ ∑' z : s, (D z.val : ℝ) := by
    refine Summable.tsum_le_tsum (fun z => ?_) Summable.of_finite Summable.of_finite
    have hne : D z.val ≠ 0 := z.property.1
    have h0 : 0 ≤ D z.val := hD z.val
    exact_mod_cast show (1 : ℤ) ≤ D z.val by omega
  exact hle.trans (tsum_divisor_norm_le_massClosedBall₀ hD fun _ hz => hz)

/-! ### Supporting Jensen formula and growth bounds on integrated counting -/

private lemma logCounting_zero_eq_logCounting_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ValueDistribution.logCounting f 0 =
      Function.locallyFinsuppWithin.logCounting (MeromorphicOn.divisor f Set.univ) := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  rw [ValueDistribution.logCounting_zero, posPart_eq_self.mpr hD]

/-- Supporting Jensen identity for `ValueDistribution.logCounting` on the zero divisor of an
entire function `f`. At `f = 0`, the identity holds by Mathlib's junk-value conventions
(`Real.log 0 = 0`, `MeromorphicOn.divisor 0 Set.univ = 0`, `meromorphicTrailingCoeffAt 0 0 = 0`). -/
theorem jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℝ} (hR : R ≠ 0) :
    ValueDistribution.logCounting f 0 R =
      Real.circleAverage (fun z => Real.log ‖f z‖) 0 R -
        Real.log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hf_mero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have htop : ValueDistribution.logCounting f ⊤ R = 0 := by
    rw [ValueDistribution.logCounting_top, negPart_eq_zero.mpr hD, map_zero, Pi.zero_apply]
  simpa [htop] using
    ValueDistribution.logCounting_zero_sub_logCounting_top_eq_circleAverage_sub_const hf_mero hR

/-- Supporting zero-counting inequality: for non-negative `D` on `ℂ` and `1 / 2 ≤ R`,
`Real.log 2 * massClosedBall₀ D R ≤ D.logCounting (2 * R)`. -/
theorem log_two_mul_massClosedBall₀_le_logCounting {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {R : ℝ} (hR : 1 / 2 ≤ R) :
    Real.log 2 * massClosedBall₀ D R ≤ Function.locallyFinsuppWithin.logCounting D (2 * R) := by
  classical
  have hRpos : 0 < R := by linarith
  have h2R1 : 1 ≤ 2 * R := by linarith
  have hsub : closedBall (0 : ℂ) |R| ⊆ closedBall (0 : ℂ) |2 * R| :=
    closedBall_subset_closedBall (by rw [abs_of_pos hRpos, abs_of_pos (by linarith)]; linarith)
  have hfin : (D.toClosedBall (2 * R)).support.Finite :=
    (D.toClosedBall (2 * R)).finiteSupport (isCompact_closedBall (0 : ℂ) |2 * R|)
  set t : Finset ℂ := hfin.toFinset
  have ht_mass : Function.support (fun z : ℂ =>
      if z = 0 then (0 : ℝ) else (D.toClosedBall R z : ℝ)) ⊆ t := by
    intro z hz
    rw [Function.mem_support] at hz
    have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    simp only [ite_eq_right hz0, ne_eq, Int.cast_eq_zero] at hz
    have hzR : z ∈ closedBall (0 : ℂ) |R| := by
      by_contra hnot
      exact hz (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
    rw [D.toClosedBall_eval_within hzR] at hz
    exact hfin.mem_toFinset.2 (by rwa [Function.mem_support, D.toClosedBall_eval_within (hsub hzR)])
  have ht_lc : Function.support (fun z : ℂ =>
      (D.toClosedBall (2 * R) z : ℝ) * Real.log (2 * R * ‖z‖⁻¹)) ⊆ t := fun z hz =>
    hfin.mem_toFinset.2 fun h => hz (by simp [h])
  rw [massClosedBall₀, finsum_eq_sum_of_support_subset _ ht_mass, Finset.mul_sum,
    Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    finsum_eq_sum_of_support_subset _ ht_lc]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun z hz => ?_)
    (mul_nonneg (Int.cast_nonneg (hD 0)) (Real.log_nonneg h2R1))
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [ite_eq_right hz0]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases hzR : z ∈ closedBall (0 : ℂ) |R|
    · rw [D.toClosedBall_eval_within hzR, D.toClosedBall_eval_within (hsub hzR), mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ?_) (Int.cast_nonneg (hD z))
      have hzn : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right, abs_of_pos hRpos] using hzR
      rw [le_mul_inv_iff₀ hzpos]
      linarith
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzR, Int.cast_zero, mul_zero]
      have hzn : ‖z‖ ≤ 2 * R := by
        have hz2R := Function.locallyFinsuppWithin.toClosedBall_support_subset_closedBall D
          (hfin.mem_toFinset.1 hz)
        simpa [mem_closedBall, dist_zero_right, abs_of_pos (by linarith : 0 < 2 * R)] using hz2R
      exact mul_nonneg (toClosedBall_nonneg_cast hD (2 * R) z)
        (Real.log_nonneg (by rw [le_mul_inv_iff₀ hzpos, one_mul]; exact hzn))

private lemma const_of_exp_growth_lt_zero {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) (hCneg : C < 0) :
    ρ = 0 ∧ (∃ c : ℂ, c ≠ 0 ∧ f = fun _ => c) ∧
      0 ≤ C + |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hbdd : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by
      rintro _ ⟨z, rfl⟩
      exact (hC z).trans <| Real.exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg hCneg.le (by positivity)⟩
  obtain ⟨c, hc_eq⟩ := hf.exists_eq_const_of_bounded hbdd
  have hfc : f = fun _ => c := hc_eq
  subst hfc
  have hc : c ≠ 0 := fun hc0 => hf_ne (by ext; simp [hc0])
  have hρ0 : ρ = 0 := by
    by_contra hρne
    have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρne)
    obtain ⟨R, hR, hR1⟩ := ((tendsto_rpow_atTop hρpos).eventually_gt_atTop
      (-Real.log ‖c‖ / (-C))).and (eventually_ge_atTop (1 : ℝ)) |>.exists
    have hle := hC (R - 1 : ℝ)
    have hnorm : 1 + ‖((R - 1 : ℝ) : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      ring
    rw [hnorm] at hle
    have hlog := Real.log_le_log (norm_pos_iff.mpr hc) hle
    rw [Real.log_exp] at hlog
    have hmul : -Real.log ‖c‖ < (-C) * R ^ ρ := by
      simpa [mul_comm] using (div_lt_iff₀ (neg_pos.mpr hCneg)).mp hR
    linarith
  have hc_le : ‖c‖ ≤ Real.exp C := by simpa using hC 0
  have hlogc : Real.log ‖c‖ ≤ C := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hc)).2 hc_le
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
    · have hEq := jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff hf hR
      have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := fun z _ =>
        (hf.analyticAt z).meromorphicAt
      have hInt : CircleIntegrable (fun z : ℂ => Real.log ‖f z‖) 0 R :=
        MeromorphicOn.circleIntegrable_log_norm hf_sphere
      have hbound : ∀ z ∈ sphere (0 : ℂ) |R|, Real.log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
        intro z hz
        have hzn : ‖z‖ = |R| := by simpa [mem_sphere, dist_zero_right] using hz
        by_cases hfz : f z = 0
        · rw [hfz, norm_zero, Real.log_zero]
          positivity
        · have hlog := Real.log_le_log (norm_pos_iff.mpr hfz) (hC z)
          rwa [Real.log_exp, hzn] at hlog
      have hAvg := circleAverage_mono_on_of_le_circle hInt hbound
      linarith [neg_le_abs (Real.log ‖meromorphicTrailingCoeffAt f 0‖)]
  · obtain ⟨hρ0, ⟨c, -, rfl⟩, hconst⟩ :=
      const_of_exp_growth_lt_zero hρ hf hf_ne hC (lt_of_not_ge hC0)
    simp only [hρ0, Real.rpow_zero, mul_one, ValueDistribution.logCounting_const, Pi.zero_apply]
    exact hconst

/-- Under `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`, `f ≠ 0`), the closed-ball nonzero
divisor mass at radius `R ≥ 1` is `O((1 + R) ^ ρ)`. -/
theorem massClosedBall₀_divisor_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (MeromorphicOn.divisor f Set.univ) R ≤
      (C * (1 + 2 * R) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2 := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  have hlow := log_two_mul_massClosedBall₀_le_logCounting hD (R := R) (by linarith)
  have hupp := logCounting_divisor_le_of_log_growth hρ hf hf_ne hC (2 * R)
  rw [logCounting_zero_eq_logCounting_divisor hf] at hupp
  have h2R : |2 * R| = 2 * R := abs_of_pos (by linarith)
  rw [h2R] at hupp
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact (le_div_iff₀ hlog2pos).2 (by linarith [hlow.trans hupp])

/-! ### Dyadic-shell estimates and Hadamard zero-exponent summability -/

private lemma exists_pos_le_norm_of_divisor_support {E : Type*} [NormedAddCommGroup E]
    (D : Function.locallyFinsupp E ℤ) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ z ∈ D.support, z ≠ 0 → r0 ≤ ‖z‖ := by
  by_cases h0 : (0 : E) ∈ D.support
  · obtain ⟨r0, hr0pos, hr0⟩ :=
      Metric.exists_ball_inter_eq_singleton_of_mem_discrete D.discreteSupport h0
    exact ⟨r0, hr0pos, fun z hzD hz0 => le_of_not_gt fun hlt =>
      hz0 (hr0 ▸ ⟨by simpa [mem_ball, dist_zero_right] using hlt, hzD⟩ : z ∈ ({0} : Set E))⟩
  · obtain ⟨r0, hr0pos, hr0⟩ :=
      Metric.isOpen_iff.1 (D.closedSupport isClosed_univ).isOpen_compl 0 h0
    exact ⟨r0, hr0pos, fun z hzD _ => le_of_not_gt fun hlt =>
      hr0 (by simpa [mem_ball, dist_zero_right] using hlt) hzD⟩

private lemma one_add_two_mul_dyadic_rpow_le {r0 ρ : ℝ} (hr0 : 0 < r0) (hρ : 0 ≤ ρ) (k : ℕ) :
    (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hbase : 1 + 2 * (r0 * (2 : ℝ) ^ (k + 1)) ≤ (1 + 4 * r0) * (2 : ℝ) ^ k := by
    rw [pow_succ]
    nlinarith
  calc (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ
      ≤ ((1 + 4 * r0) * (2 : ℝ) ^ k) ^ ρ := Real.rpow_le_rpow (by positivity) hbase hρ
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm (by norm_num)]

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
  have hD : 0 ≤ D := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  by_cases hC0 : 0 ≤ C
  · set rk : ℝ := r0 * (2 : ℝ) ^ k
    set Rk : ℝ := r0 * (2 : ℝ) ^ (k + 1)
    let S : Set ℂ := {z | z ∈ D.support ∧ z ≠ 0 ∧ rk ≤ ‖z‖ ∧ ‖z‖ < Rk}
    have : Fintype S := ((finite_nonzero_support_norm_le D Rk).subset (t := S) fun _ hz =>
      ⟨hz.1, hz.2.1, hz.2.2.2.le.trans (le_abs_self _)⟩).fintype
    have hrk_pos : 0 < rk := mul_pos hr0 (by positivity)
    have htsum_le : (∑' z : S, (D z.val : ℝ) * ‖z.val‖ ^ (-τ)) ≤
        (∑' z : S, (D z.val : ℝ)) * rk ^ (-τ) := by
      rw [← tsum_mul_right]
      exact Summable.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hrk_pos z.property.2.2.1 (neg_nonpos.mpr hτ))
        (Int.cast_nonneg (hD z.val))) Summable.of_finite Summable.of_finite
    have hgrowth : massClosedBall₀ D Rk ≤
        (C * ((1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k) +
          |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2 :=
      (massClosedBall₀_divisor_le_of_growth hρ hf hf_ne hC hk).trans
        (by gcongr; exact one_add_two_mul_dyadic_rpow_le hr0 hρ k)
    have hcomb := htsum_le.trans <| mul_le_mul_of_nonneg_right
      ((tsum_divisor_norm_le_massClosedBall₀ hD (s := S) fun _ hz =>
        ⟨hz.1, hz.2.1, hz.2.2.2.le.trans (le_abs_self _)⟩).trans hgrowth)
      (Real.rpow_nonneg hrk_pos.le _)
    refine hcomb.trans_eq ?_
    rw [Real.mul_rpow hr0.le (by positivity), ← Real.rpow_pow_comm (by norm_num),
      show (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num)], mul_pow]
    ring
  · obtain ⟨hρ0, ⟨c, -, hc⟩, hconst⟩ :=
      const_of_exp_growth_lt_zero hρ hf hf_ne hC (lt_of_not_ge hC0)
    have hD0 : D = 0 := by simp [D, hc]
    have hsum0 : (∑' z : {z : ℂ // z ∈ D.support ∧ z ≠ 0 ∧
        r0 * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)},
        ((D z.val : ℤ) : ℝ) * ‖z.val‖ ^ (-τ)) = 0 := by simp [hD0]
    rw [hsum0, hρ0, zero_sub, Real.rpow_zero, mul_one]
    have hnonneg : 0 ≤ ((C + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) / Real.log 2) *
        (r0 ^ (-τ) * ((2 : ℝ) ^ (-τ)) ^ k) :=
      mul_nonneg (div_nonneg hconst (Real.log_nonneg (by norm_num))) (by positivity)
    exact hnonneg.trans_eq (by ring)

private lemma exists_dyadicShell {r0 x : ℝ} (hr0 : 0 < r0) (hx : r0 ≤ x) :
    ∃ k : ℕ, r0 * (2 : ℝ) ^ k ≤ x ∧ x < r0 * (2 : ℝ) ^ (k + 1) := by
  have hxpos : 0 < x / r0 := div_pos (hr0.trans_le hx) hr0
  refine ⟨⌊Real.logb 2 (x / r0)⌋₊, (le_div_iff₀' hr0).1 ?_, (div_lt_iff₀' hr0).1 ?_⟩
  · simpa using (Real.le_logb_iff_rpow_le (by norm_num) hxpos).1 <|
      Nat.floor_le (Real.logb_nonneg (by norm_num) ((one_le_div hr0).2 hx))
  · simpa [← Real.rpow_natCast, Nat.cast_add_one] using
      (Real.logb_lt_iff_lt_rpow (b := 2) (by norm_num) hxpos).1 (Nat.lt_floor_add_one _)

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
  have hD : 0 ≤ D := (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  obtain ⟨r0, hr0pos, hr0⟩ := exists_pos_le_norm_of_divisor_support D
  let Shell (k : ℕ) : Set ℂ :=
    {z | z ∈ D.support ∧ z ≠ 0 ∧ r0 * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < r0 * (2 : ℝ) ^ (k + 1)}
  let φ : (Σ k : ℕ, Shell k) → {z : ℂ // z ≠ 0} := fun p => ⟨p.snd.val, p.snd.property.2.1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨k₁, z₁, _, _, h1lo, h1hi⟩ ⟨k₂, z₂, _, _, h2lo, h2hi⟩ h
    have hval : z₁ = z₂ := congrArg Subtype.val h
    have hk {a b : ℕ} (ha : r0 * (2 : ℝ) ^ a ≤ ‖z₁‖) (hb : ‖z₁‖ < r0 * (2 : ℝ) ^ (b + 1)) :
        a ≤ b := Nat.lt_succ_iff.1 <| (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
      (lt_of_mul_lt_mul_left (ha.trans_lt hb) hr0pos.le)
    obtain rfl : k₁ = k₂ := le_antisymm (hk h1lo (hval ▸ h2hi)) (hk (hval ▸ h2lo) h1hi)
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))
  let g : {z : ℂ // z ≠ 0} → ℝ := fun a => ((D a.val : ℤ) : ℝ) * ‖a.val‖ ^ (-τ)
  refine (hφ.summable_iff (f := g) fun a ha => ?_).1 ?_
  · simp only [g, Function.notMem_support.mp fun haD =>
      let ⟨k, hk⟩ := exists_dyadicShell hr0pos (hr0 a.val haD a.property)
      ha ⟨⟨k, a.val, haD, a.property, hk⟩, rfl⟩, Int.cast_zero, zero_mul]
  refine (summable_sigma_of_nonneg (f := g ∘ φ) fun p =>
      mul_nonneg (Int.cast_nonneg (hD p.snd.val)) (by positivity)).2 ⟨fun k => ?_, ?_⟩
  · exact ((finite_nonzero_support_norm_le D (r0 * (2 : ℝ) ^ (k + 1))).subset (t := Shell k)
      fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.2.le.trans (le_abs_self _)⟩).summable
      (fun z : ℂ => ((D z : ℤ) : ℝ) * ‖z‖ ^ (-τ))
  · have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
    obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (1 / r0) (by norm_num : (1 : ℝ) < 2)
    have hgeom : ∀ {r : ℝ}, r < 0 → Summable fun k : ℕ => ((2 : ℝ) ^ r) ^ k := fun hr =>
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hr)
    refine (summable_nat_add_iff k0).1 (Summable.of_nonneg_of_le
      (fun _ => tsum_nonneg fun z => mul_nonneg (Int.cast_nonneg (hD z.val)) (by positivity))
      (fun k => tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth
        hρ hτpos.le hf hf_ne hC hr0pos (k + k0) (by
          simpa [one_div, hr0pos.ne'] using mul_le_mul_of_nonneg_left
            (hk0.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) hr0pos.le))
      ((((hgeom (sub_neg.2 hτ)).mul_left _).add
        ((hgeom (neg_neg_of_pos hτpos)).mul_left _)).comp_injective (add_left_injective k0)))

/-- Unweighted support version of `summable_norm_inv_rpow_of_exp_growth`: for any `τ > ρ`,
`∑ ‖a‖ ^ (-τ)` over distinct nonzero zeros `a ∈ (MeromorphicOn.divisor f Set.univ).support`
(`a ≠ 0`) is summable. -/
theorem summable_norm_inv_rpow_support_of_exp_growth {f : ℂ → ℂ} {ρ τ C : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun a : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} =>
      ‖a.val‖ ^ (-τ)) := by
  have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).divisor_nonneg
  let ι : {z : ℂ // z ∈ (MeromorphicOn.divisor f Set.univ).support ∧ z ≠ 0} →
      {z : ℂ // z ≠ 0} := fun a => ⟨a.val, a.property.2⟩
  have hι : Function.Injective ι := fun _ _ hab =>
    Subtype.ext (congrArg (fun x : {z : ℂ // z ≠ 0} => x.val) hab)
  have hweighted := (summable_norm_inv_rpow_of_exp_growth hρ hτ hf hf_ne hC).comp_injective hι
  refine hweighted.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) fun a => ?_
  have h1 : (1 : ℝ) ≤ (MeromorphicOn.divisor f Set.univ a.val : ℝ) := by
    have hne : MeromorphicOn.divisor f Set.univ a.val ≠ 0 := a.property.1
    have h0 : 0 ≤ MeromorphicOn.divisor f Set.univ a.val := hD a.val
    exact_mod_cast show (1 : ℤ) ≤ MeromorphicOn.divisor f Set.univ a.val by omega
  simpa using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)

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
