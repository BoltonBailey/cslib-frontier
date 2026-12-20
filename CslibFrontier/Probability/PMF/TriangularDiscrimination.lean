/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive and Symmetric Triangular Discrimination on Discrete Distributions

This module develops positive triangular discrimination $\Lambda(\mu, \nu)$ and symmetric
triangular discrimination $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$ on discrete
probability mass functions (`PMF α`), under standard Lean axioms.

Given discrete probability distributions $\mu, \nu$ on $\alpha$, the positive triangular
discrimination is
$$\Lambda(\mu, \nu) = \sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}
  = \sum_x \frac{\max(0, \mu(x) - \nu(x))^2}{\mu(x) + \nu(x)},$$
and $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)
= \sum_x \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$ is symmetric triangular discrimination
(also known as Le Cam's divergence / squared Le Cam distance; see [LeCam1973], [Tsybakov2009],
Section 2.4, and [SasonVerdu2016], §II-B).

Identifying `posTriangularDiscr` with a Csiszár `f`-divergence (`ofReal_posTriangularDiscr_eq_efDiv`
with generator `t ↦ max 0 (t - 1) ^ 2 / (t + 1)` and recession slope `1`, routing through
`CslibFrontier.Probability.FDivergence` after [Csiszar1967], [PolyanskiyWu2025], §7.1–§7.2) yields
joint convexity over arbitrary mixtures (`posTriangularDiscr_bind_mixture_le`), Markov-kernel and
deterministic data processing (`posTriangularDiscr_bind_le`, `posTriangularDiscr_map_le`), and
injective invariance (`posTriangularDiscr_map_of_injective`) without finiteness restrictions.
The asymmetric positive half `posTriangularDiscr` and the expectation-transfer inequality
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) M + 6\,\mathbb{E}_\nu[f]$
(`expect_le_posTriangularDiscr_mul_add_six_mul`) are library-native derivations.

## Main definitions

* `Cslib.Probability.PMF.posTriangularDiscr`: the positive triangular discrimination
  $\Lambda(\mu, \nu)$.
* `Cslib.Probability.PMF.triangularDiscr`: symmetric triangular discrimination
  $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$.

## Main results

* `Cslib.Probability.PMF.ofReal_posTriangularDiscr_eq_efDiv`: identification as a Csiszár
  `f`-divergence.
* `Cslib.Probability.PMF.dist_sq_div_two_le_posTriangularDiscr`,
  `Cslib.Probability.PMF.posTriangularDiscr_le_dist`,
  `Cslib.Probability.PMF.posTriangularDiscr_bounds`,
  `Cslib.Probability.PMF.tvDist_sq_div_eight_le_posTriangularDiscr`,
  `Cslib.Probability.PMF.posTriangularDiscr_le_tvDist_div_two`: two-sided total-variation
  sandwich bounds in terms of half-`L¹` `dist` and full-`L¹` `MeasureTheory.tvDist`.
* `Cslib.Probability.PMF.expect_le_posTriangularDiscr_mul_add_six_mul` and
  `Cslib.Probability.PMF.expect_le_posTriangularDiscr_mul_sup_add_six_mul`: expectation
  transfer inequality $\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) M + 6\,\mathbb{E}_\nu[f]$
  for nonnegative bounded functions $f$.
* `Cslib.Probability.PMF.posTriangularDiscr_bind_mixture_le`,
  `Cslib.Probability.PMF.posTriangularDiscr_bind_le`,
  `Cslib.Probability.PMF.posTriangularDiscr_map_le`,
  `Cslib.Probability.PMF.posTriangularDiscr_map_of_injective`: joint convexity over mixtures,
  Markov-kernel and deterministic data processing, and injective invariance on arbitrary types.

## References

* [L. Le Cam, *Convergence of Estimates Under Dimensionality Restrictions*][LeCam1973]
* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Section 2.4
* [I. Csiszár, *Information-Type Measures of Difference of Probability Distributions and Indirect
  Observations*][Csiszar1967]
* [I. Sason, S. Verdú, *$f$-Divergence Inequalities*][SasonVerdu2016], §II-B
* [Y. Polyanskiy, Y. Wu, *Information Theory: From Coding to Learning*][PolyanskiyWu2025], §7.1–§7.2
-/

public section

open scoped BigOperators Cslib.Probability.PMF ENNReal

namespace Cslib.Probability.PMF

section Pointwise

private noncomputable def posDiscrTerm (u v : ℝ) : ℝ :=
  max 0 (u - v) ^ 2 / (u + v)

private lemma posDiscrTerm_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ posDiscrTerm u v :=
  div_nonneg (sq_nonneg _) (add_nonneg hu hv)

private lemma posDiscrTerm_le_max_sub {u v : ℝ} (hv : 0 ≤ v) :
    posDiscrTerm u v ≤ max 0 (u - v) := by
  unfold posDiscrTerm
  rcases le_or_gt u v with h | h
  · simp [max_eq_left (sub_nonpos.mpr h)]
  · rw [max_eq_right (sub_nonneg.mpr h.le), sq, mul_div_assoc]
    exact mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr (by linarith))

private lemma posDiscrTerm_eq_ite (u v : ℝ) :
    posDiscrTerm u v = if v < u then (u - v) ^ 2 / (u + v) else 0 := by
  unfold posDiscrTerm
  split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
  · simp [max_eq_left (sub_nonpos.mpr (not_lt.mp h))]

private lemma posDiscrTerm_smul {c u v : ℝ} (hc : 0 ≤ c) :
    posDiscrTerm (c * u) (c * v) = c * posDiscrTerm u v := by
  unfold posDiscrTerm
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · have hmax : max 0 (c * u - c * v) = c * max 0 (u - v) := by
      simpa only [mul_zero, mul_sub] using (mul_max_of_nonneg 0 (u - v) hc).symm
    rw [hmax, ← mul_add, mul_pow, sq c, mul_assoc, mul_div_mul_left _ _ hcpos.ne', mul_div_assoc]

private lemma posDiscrTerm_add_le {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    posDiscrTerm (u₁ + u₂) (v₁ + v₂) ≤ posDiscrTerm u₁ v₁ + posDiscrTerm u₂ v₂ := by
  have hle : max 0 (u₁ + u₂ - (v₁ + v₂)) ≤ max 0 (u₁ - v₁) + max 0 (u₂ - v₂) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith [le_max_right 0 (u₁ - v₁), le_max_right 0 (u₂ - v₂)])
  unfold posDiscrTerm
  rcases (add_nonneg hu₁ hv₁).eq_or_lt with hd₁ | hp₁
  · simp [show u₁ = 0 by linarith, show v₁ = 0 by linarith]
  rcases (add_nonneg hu₂ hv₂).eq_or_lt with hd₂ | hp₂
  · simp [show u₂ = 0 by linarith, show v₂ = 0 by linarith]
  calc max 0 (u₁ + u₂ - (v₁ + v₂)) ^ 2 / (u₁ + u₂ + (v₁ + v₂))
      ≤ (max 0 (u₁ - v₁) + max 0 (u₂ - v₂)) ^ 2 / ((u₁ + v₁) + (u₂ + v₂)) := by
        rw [show u₁ + u₂ + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) by ring]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hle 2) (by positivity)
    _ ≤ max 0 (u₁ - v₁) ^ 2 / (u₁ + v₁) + max 0 (u₂ - v₂) ^ 2 / (u₂ + v₂) := by
        rw [div_add_div _ _ hp₁.ne' hp₂.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (max 0 (u₁ - v₁) * (u₂ + v₂) - max 0 (u₂ - v₂) * (u₁ + v₁))]

private lemma isFDivGen_posTriangularGen :
    IsFDivGen (fun t => max 0 (t - 1) ^ 2 / (t + 1)) 1 := by
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
  refine IsFDivGen.of_sub_le zero_le_one ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    (fun t ht => div_nonneg (sq_nonneg _) (by linarith)) fun t h ht hh => ?_
  · simp only [smul_eq_mul]
    calc max 0 (a * x + b * y - 1) ^ 2 / (a * x + b * y + 1)
        = posDiscrTerm (a * x + b * y) (a * 1 + b * 1) := by rw [mul_one, mul_one, hab]; rfl
      _ ≤ posDiscrTerm (a * x) (a * 1) + posDiscrTerm (b * y) (b * 1) :=
          posDiscrTerm_add_le (mul_nonneg ha hx) (by positivity) (mul_nonneg hb hy) (by positivity)
      _ = a * (max 0 (x - 1) ^ 2 / (x + 1)) + b * (max 0 (y - 1) ^ 2 / (y + 1)) := by
          rw [posDiscrTerm_smul ha, posDiscrTerm_smul hb]; rfl
  · rcases le_or_gt (t + h) 1 with hth | hth
    · rw [max_eq_left (sub_nonpos.mpr hth), zero_pow two_ne_zero, zero_div]
      exact add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    · rw [max_eq_right (sub_nonneg.mpr hth.le), one_mul]
      rcases le_or_gt t 1 with ht1 | ht1
      · rw [max_eq_left (sub_nonpos.mpr ht1), zero_pow two_ne_zero, zero_div, zero_add,
          div_le_iff₀ (by linarith)]
        nlinarith
      · rw [max_eq_right (sub_nonneg.mpr ht1.le), ← sub_le_iff_le_add',
          div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by positivity)]
        nlinarith

private lemma sq_sub_mul_div_add_le {u v f M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf0 : 0 ≤ f) (hfM : f ≤ M) :
    (u - v) ^ 2 * f / (u + v) ≤ posDiscrTerm u v * M + v * f := by
  have hM : 0 ≤ M := hf0.trans hfM
  rcases (add_nonneg hu hv).eq_or_lt with hd | hden
  · rw [← hd, div_zero]
    exact add_nonneg (mul_nonneg (posDiscrTerm_nonneg hu hv) hM) (mul_nonneg hv hf0)
  · rcases le_or_gt v u with hle | hlt
    · have h1 : (u - v) ^ 2 * f / (u + v) ≤ posDiscrTerm u v * M := by
        rw [posDiscrTerm, max_eq_right (sub_nonneg.mpr hle), div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfM (sq_nonneg _)) hden.le
      linarith [mul_nonneg hv hf0]
    · have hsq : (u - v) ^ 2 ≤ v * (u + v) := by nlinarith
      have h2 : (u - v) ^ 2 * f / (u + v) ≤ v * f :=
        (div_le_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_right hsq hf0])
      linarith [mul_nonneg (posDiscrTerm_nonneg hu hv) hM]

private lemma sum_abs_mul_sq_le_sum_div_mul {ι : Type*} (s : Finset ι) (a b d : ι → ℝ)
    (hb : ∀ x ∈ s, 0 ≤ b x) (hd : ∀ x ∈ s, 0 ≤ d x) (hz : ∀ x ∈ s, d x = 0 → a x = 0) :
    (∑ x ∈ s, |a x| * b x) ^ 2 ≤
      (∑ x ∈ s, a x ^ 2 * b x / d x) * ∑ x ∈ s, d x * b x := by
  have hrew (x : ι) (hx : x ∈ s) :
      |a x| * b x = Real.sqrt (a x ^ 2 * b x / d x) * Real.sqrt (d x * b x) := by
    rcases (hd x hx).eq_or_lt with h0 | hpos
    · simp [← h0, hz x hx h0.symm]
    · rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (sq_nonneg _) (hb x hx)) hpos.le),
        show a x ^ 2 * b x / d x * (d x * b x) = (a x * b x) ^ 2 by field_simp [hpos.ne'],
        Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (hb x hx)]
  calc (∑ x ∈ s, |a x| * b x) ^ 2
      = (∑ x ∈ s, Real.sqrt (a x ^ 2 * b x / d x) * Real.sqrt (d x * b x)) ^ 2 := by
        rw [Finset.sum_congr rfl hrew]
    _ ≤ (∑ x ∈ s, Real.sqrt (a x ^ 2 * b x / d x) ^ 2) * ∑ x ∈ s, Real.sqrt (d x * b x) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = _ := by
        congr 1 <;> exact Finset.sum_congr rfl fun x hx =>
          Real.sq_sqrt (by have := hb x hx; have := hd x hx; positivity)

private lemma le_add_two_mul_of_sq_le {η a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : η ^ 2 ≤ a * (b + η)) : η ≤ a + 2 * b := by
  by_contra! hlt
  nlinarith

end Pointwise

section Definitions

variable {α β : Type*}

private lemma summable_max_sub (μ ν : PMF α) :
    Summable (fun x ↦ max 0 ((μ x).toReal - (ν x).toReal)) :=
  Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _)
    (fun x ↦ max_le ENNReal.toReal_nonneg (by linarith [ENNReal.toReal_nonneg (a := ν x)]))
    (summable_toReal μ)

private lemma summable_posDiscrTerm (μ ν : PMF α) :
    Summable (fun x ↦ posDiscrTerm (μ x).toReal (ν x).toReal) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ ↦ posDiscrTerm_le_max_sub ENNReal.toReal_nonneg)
    (summable_max_sub μ ν)

/-- Positive triangular discrimination
$\Lambda(\mu, \nu) = \sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$
between two discrete probability mass functions. -/
@[expose] noncomputable def posTriangularDiscr (μ ν : PMF α) : ℝ :=
  ∑' x, max 0 ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal)

/-- Symmetric triangular discrimination $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$
between two discrete probability mass functions. -/
@[expose] noncomputable def triangularDiscr (μ ν : PMF α) : ℝ :=
  posTriangularDiscr μ ν + posTriangularDiscr ν μ

/-- Finite-sum formula for `posTriangularDiscr` on a `Fintype`. -/
theorem posTriangularDiscr_eq_sum [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν =
      ∑ x, max 0 ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) :=
  tsum_fintype _

/-- Filtered finite-sum formula matching the classical definition
$\sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$. -/
theorem posTriangularDiscr_eq_sum_filter [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (ν x).toReal < (μ x).toReal),
        ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) := by
  rw [posTriangularDiscr_eq_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ posDiscrTerm_eq_ite _ _

/-- Positive triangular discrimination is nonnegative. -/
theorem posTriangularDiscr_nonneg (μ ν : PMF α) : 0 ≤ posTriangularDiscr μ ν :=
  tsum_nonneg fun _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `posTriangularDiscr μ μ = 0`. -/
@[simp]
theorem posTriangularDiscr_self (μ : PMF α) : posTriangularDiscr μ μ = 0 := by
  simp [posTriangularDiscr]

/-- Symmetric triangular discrimination is nonnegative. -/
theorem triangularDiscr_nonneg (μ ν : PMF α) : 0 ≤ triangularDiscr μ ν :=
  add_nonneg (posTriangularDiscr_nonneg μ ν) (posTriangularDiscr_nonneg ν μ)

/-- Symmetric triangular discrimination is symmetric. -/
theorem triangularDiscr_symm (μ ν : PMF α) : triangularDiscr μ ν = triangularDiscr ν μ :=
  add_comm _ _

/-- `triangularDiscr μ μ = 0`. -/
@[simp]
theorem triangularDiscr_self (μ : PMF α) : triangularDiscr μ μ = 0 := by
  simp [triangularDiscr]

/-! ### Identification as a Csiszár `f`-divergence -/

/-- Identification of positive triangular discrimination as a Csiszár `f`-divergence with
generator `t ↦ max 0 (t - 1) ^ 2 / (t + 1)` and recession slope `1`. -/
theorem ofReal_posTriangularDiscr_eq_efDiv (μ ν : PMF α) :
    ENNReal.ofReal (posTriangularDiscr μ ν) =
      efDiv (fun t => max 0 (t - 1) ^ 2 / (t + 1)) 1 μ ν := by
  change ENNReal.ofReal (∑' x, posDiscrTerm (μ x).toReal (ν x).toReal) = _
  rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (summable_posDiscrTerm μ ν),
    efDiv_eq_tsum]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (ν x) 0 with hν | hν
  · simp only [posDiscrTerm, hν, ENNReal.toReal_zero, sub_zero, add_zero, efDivTerm_zero_right,
      one_mul, max_eq_right (ENNReal.toReal_nonneg (a := μ x))]
    rcases eq_or_ne (μ x) 0 with hμ | hμ
    · simp [hμ]
    · rw [sq, mul_div_cancel_right₀ _ (ENNReal.toReal_pos hμ (μ.apply_ne_top x)).ne',
        ENNReal.ofReal_toReal (μ.apply_ne_top x)]
  · have hνpos : 0 < (ν x).toReal := ENNReal.toReal_pos hν (ν.apply_ne_top x)
    rw [efDivTerm_of_ne_zero _ _ hν]
    conv_rhs => arg 1; rw [← ENNReal.ofReal_toReal (ν.apply_ne_top x)]
    rw [← ENNReal.ofReal_mul hνpos.le]
    congr 1
    simpa only [posDiscrTerm, mul_div_cancel₀ _ hνpos.ne', mul_one] using
      posDiscrTerm_smul (u := (μ x).toReal / (ν x).toReal) (v := 1) hνpos.le

/-! ### Total-Variation Sandwich Bounds (`dist` and `tvDist`) -/

private lemma ofReal_tsum_max_sub_eq_tsum_tsub (μ ν : PMF α) :
    ENNReal.ofReal (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) = ∑' x, (μ x - ν x) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_left _ _) (summable_max_sub μ ν)]
  refine tsum_congr fun x => ?_
  rcases le_total (μ x) (ν x) with h | h
  · rw [tsub_eq_zero_of_le h,
      max_eq_left (sub_nonpos.mpr (ENNReal.toReal_mono (ν.apply_ne_top x) h)), ENNReal.ofReal_zero]
  · rw [max_eq_right (sub_nonneg.mpr (ENNReal.toReal_mono (μ.apply_ne_top x) h)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top x),
      ENNReal.ofReal_toReal (ν.apply_ne_top x)]

private lemma posTriangularDiscr_le_tsum_max_sub (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ ∑' x, max 0 ((μ x).toReal - (ν x).toReal) :=
  Summable.tsum_le_tsum (fun _ ↦ posDiscrTerm_le_max_sub ENNReal.toReal_nonneg)
    (summable_posDiscrTerm μ ν) (summable_max_sub μ ν)

private lemma tsum_max_sub_sq_div_two_le_posTriangularDiscr (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) ^ 2 / 2 ≤ posTriangularDiscr μ ν := by
  have hfin (s : Finset α) :
      ∑ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal) ≤ Real.sqrt (2 * posTriangularDiscr μ ν) := by
    have hcs := sum_abs_mul_sq_le_sum_div_mul s
      (fun x => max 0 ((μ x).toReal - (ν x).toReal)) (fun _ => 1)
      (fun x => (μ x).toReal + (ν x).toReal) (fun _ _ => zero_le_one)
      (fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      fun x _ h0 => by
        have hμ0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
        have hν0 : 0 ≤ (ν x).toReal := ENNReal.toReal_nonneg
        simp [show (μ x).toReal = 0 by linarith, show (ν x).toReal = 0 by linarith]
    simp only [abs_of_nonneg (le_max_left (0 : ℝ) _), mul_one] at hcs
    have hpd : ∑ x ∈ s, posDiscrTerm (μ x).toReal (ν x).toReal ≤ posTriangularDiscr μ ν :=
      Summable.sum_le_tsum s
        (fun _ _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (summable_posDiscrTerm μ ν)
    have h2 : ∑ x ∈ s, ((μ x).toReal + (ν x).toReal) ≤ 2 := by
      refine (Summable.sum_le_tsum s
        (fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ((summable_toReal μ).add (summable_toReal ν))).trans_eq ?_
      rw [Summable.tsum_add (summable_toReal μ) (summable_toReal ν), tsum_toReal μ, tsum_toReal ν]
      norm_num
    refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
    dsimp only [posDiscrTerm] at hpd
    nlinarith [posTriangularDiscr_nonneg μ ν,
      Finset.sum_nonneg (s := s) fun x _ => add_nonneg (ENNReal.toReal_nonneg (a := μ x))
        (ENNReal.toReal_nonneg (a := ν x))]
  have hsq := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ le_max_left _ _)
    (Summable.tsum_le_of_sum_le (summable_max_sub μ ν) hfin) 2
  rw [Real.sq_sqrt (mul_nonneg zero_le_two (posTriangularDiscr_nonneg μ ν))] at hsq
  linarith

private lemma tsum_max_sub_eq_dist [Fintype α] (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) = dist μ ν :=
  (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => le_max_left _ _) dist_nonneg).mp
    ((ofReal_tsum_max_sub_eq_tsum_tsub μ ν).trans (ofReal_dist μ ν).symm)

private lemma tsum_max_sub_eq_tvDist_div_two [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) =
      MeasureTheory.tvDist μ.toMeasure ν.toMeasure / 2 := by
  have hnn : 0 ≤ ∑' x, max 0 ((μ x).toReal - (ν x).toReal) := tsum_nonneg fun _ => le_max_left _ _
  rw [MeasureTheory.tvDist, etvDist_toMeasure, ← ofReal_tsum_max_sub_eq_tsum_tsub]
  ennreal_to_real
  ring

/-- Upper bound $\Lambda(\mu, \nu) \le 1$ on any type `α`. -/
theorem posTriangularDiscr_le_one (μ ν : PMF α) : posTriangularDiscr μ ν ≤ 1 :=
  (posTriangularDiscr_le_tsum_max_sub μ ν).trans <|
    (Summable.tsum_le_tsum
      (fun x ↦ max_le ENNReal.toReal_nonneg (by linarith [ENNReal.toReal_nonneg (a := ν x)]))
      (summable_max_sub μ ν) (summable_toReal μ)).trans_eq (tsum_toReal μ)

/-- Upper bound in terms of half-`L¹` statistical distance:
$\Lambda(\mu, \nu) \le \mathrm{dist}(\mu, \nu)$. -/
theorem posTriangularDiscr_le_dist [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ dist μ ν :=
  tsum_max_sub_eq_dist μ ν ▸ posTriangularDiscr_le_tsum_max_sub μ ν

/-- Upper bound for symmetric triangular discrimination:
$\Delta(\mu, \nu) \le 2\,\mathrm{dist}(\mu, \nu)$. -/
theorem triangularDiscr_le_two_mul_dist [Fintype α] (μ ν : PMF α) :
    triangularDiscr μ ν ≤ 2 * dist μ ν := by
  unfold triangularDiscr
  linarith [posTriangularDiscr_le_dist μ ν, posTriangularDiscr_le_dist ν μ, dist_comm ν μ]

/-- Cauchy–Schwarz lower bound in terms of half-`L¹` statistical distance:
$\mathrm{dist}(\mu, \nu)^2 / 2 \le \Lambda(\mu, \nu)$. -/
theorem dist_sq_div_two_le_posTriangularDiscr [Fintype α] (μ ν : PMF α) :
    dist μ ν ^ 2 / 2 ≤ posTriangularDiscr μ ν :=
  tsum_max_sub_eq_dist μ ν ▸ tsum_max_sub_sq_div_two_le_posTriangularDiscr μ ν

/-- Complete two-sided sandwich in terms of half-`L¹` statistical distance:
$0 \le \mathrm{dist}(\mu, \nu)^2 / 2 \le \Lambda(\mu, \nu) \le \mathrm{dist}(\mu, \nu) \le 1$. -/
theorem posTriangularDiscr_bounds [Fintype α] (μ ν : PMF α) :
    0 ≤ dist μ ν ^ 2 / 2 ∧
      dist μ ν ^ 2 / 2 ≤ posTriangularDiscr μ ν ∧
      posTriangularDiscr μ ν ≤ dist μ ν ∧
      dist μ ν ≤ 1 :=
  ⟨by positivity, dist_sq_div_two_le_posTriangularDiscr μ ν,
    posTriangularDiscr_le_dist μ ν, dist_le_one μ ν⟩

/-- Upper bound in terms of Mathlib's full-`L¹` total variation distance on an arbitrary type:
$\Lambda(\mu, \nu) \le \mathrm{tvDist}(\mu, \nu) / 2$. -/
theorem posTriangularDiscr_le_tvDist_div_two [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ MeasureTheory.tvDist μ.toMeasure ν.toMeasure / 2 :=
  tsum_max_sub_eq_tvDist_div_two μ ν ▸ posTriangularDiscr_le_tsum_max_sub μ ν

/-- Lower bound in terms of Mathlib's full-`L¹` total variation distance on an arbitrary type:
$\mathrm{tvDist}(\mu, \nu)^2 / 8 \le \Lambda(\mu, \nu)$. -/
theorem tvDist_sq_div_eight_le_posTriangularDiscr [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    MeasureTheory.tvDist μ.toMeasure ν.toMeasure ^ 2 / 8 ≤ posTriangularDiscr μ ν := by
  have h := tsum_max_sub_sq_div_two_le_posTriangularDiscr μ ν
  rw [tsum_max_sub_eq_tvDist_div_two] at h
  linarith

/-- Upper bound for symmetric triangular discrimination in terms of Mathlib's full-`L¹`
total variation distance on an arbitrary type: $\Delta(\mu, \nu) \le \mathrm{tvDist}(\mu, \nu)$. -/
theorem triangularDiscr_le_tvDist [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    triangularDiscr μ ν ≤ MeasureTheory.tvDist μ.toMeasure ν.toMeasure := by
  unfold triangularDiscr
  linarith [posTriangularDiscr_le_tvDist_div_two μ ν, posTriangularDiscr_le_tvDist_div_two ν μ,
    MeasureTheory.tvDist_comm μ.toMeasure ν.toMeasure]

/-! ### Expectation Transfer Inequality -/

/-- Expectation transfer inequality for positive triangular discrimination: for any
nonnegative function $f : \alpha \to [0, M]$ on a finite type,
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \cdot M + 6\,\mathbb{E}_\nu[f]$. -/
theorem expect_le_posTriangularDiscr_mul_add_six_mul [Fintype α] (μ ν : PMF α)
    {f : α → ℝ} {M : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    expect μ f ≤ posTriangularDiscr μ ν * M + 6 * expect ν f := by
  obtain ⟨x₀, _⟩ := μ.support_nonempty
  have hM : 0 ≤ M := (hf0 x₀).trans (hfM x₀)
  set η : ℝ := expect μ f - expect ν f
  have hEν : 0 ≤ expect ν f := sum_toReal_mul_nonneg ν fun x _ ↦ hf0 x
  have hEμ : 0 ≤ expect μ f := sum_toReal_mul_nonneg μ fun x _ ↦ hf0 x
  have habs_le : |η| ≤ ∑ x, |(μ x).toReal - (ν x).toReal| * f x := by
    have hdiff : η = ∑ x, ((μ x).toReal - (ν x).toReal) * f x := by
      simp only [η, expect, sub_mul, Finset.sum_sub_distrib]
    exact hdiff ▸ (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (hf0 x)]
  have hcs := sum_abs_mul_sq_le_sum_div_mul Finset.univ
    (fun x => (μ x).toReal - (ν x).toReal) f (fun x => (μ x).toReal + (ν x).toReal)
    (fun x _ => hf0 x) (fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    fun x _ h0 => by linarith [ENNReal.toReal_nonneg (a := μ x), ENNReal.toReal_nonneg (a := ν x)]
  have hsumA : ∑ x, ((μ x).toReal - (ν x).toReal) ^ 2 * f x / ((μ x).toReal + (ν x).toReal) ≤
      posTriangularDiscr μ ν * M + expect ν f := by
    refine (Finset.sum_le_sum fun x _ ↦
      sq_sub_mul_div_add_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hf0 x) (hfM x)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, posTriangularDiscr_eq_sum]; rfl
  have hsumB : ∑ x, ((μ x).toReal + (ν x).toReal) * f x = 2 * expect ν f + η := by
    simp only [η, expect, add_mul, Finset.sum_add_distrib]; ring
  have hη_sq : η ^ 2 ≤ (posTriangularDiscr μ ν * M + expect ν f) * (2 * expect ν f + η) := by
    calc η ^ 2 = |η| ^ 2 := (sq_abs η).symm
      _ ≤ (∑ x, |(μ x).toReal - (ν x).toReal| * f x) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg η) habs_le 2
      _ ≤ _ := hcs.trans (by rw [hsumB]; exact mul_le_mul_of_nonneg_right hsumA (by linarith))
  linarith [le_add_two_mul_of_sq_le
    (add_nonneg (mul_nonneg (posTriangularDiscr_nonneg μ ν) hM) hEν) (by positivity) hη_sq]

/-- Expectation transfer inequality in `sup'` form on a nonempty finite type:
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \cdot \max_{x} f(x) + 6\,\mathbb{E}_\nu[f]$. -/
theorem expect_le_posTriangularDiscr_mul_sup_add_six_mul [Fintype α] [Nonempty α]
    (μ ν : PMF α) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    expect μ f ≤
      posTriangularDiscr μ ν * Finset.univ.sup' Finset.univ_nonempty f + 6 * expect ν f :=
  expect_le_posTriangularDiscr_mul_add_six_mul μ ν hf0
    fun x ↦ Finset.le_sup' f (Finset.mem_univ x)

/-! ### Joint Convexity, Data Processing, and Injective Invariance -/

/-- Joint convexity of positive triangular discrimination over arbitrary mixtures (`PMF.bind`),
derived from `efDiv_bind_mixture_le`:
$\Lambda(\sum_a w(a)\mu_a, \sum_a w(a)\nu_a) \le \sum_a w(a) \Lambda(\mu_a, \nu_a)$. -/
theorem posTriangularDiscr_bind_mixture_le (w : PMF α) (μ ν : α → PMF β) :
    posTriangularDiscr (w.bind μ) (w.bind ν) ≤
      ∑' a, (w a).toReal * posTriangularDiscr (μ a) (ν a) := by
  have hle := efDiv_bind_mixture_le isFDivGen_posTriangularGen w μ ν
  simp only [← ofReal_posTriangularDiscr_eq_efDiv] at hle
  have : ∀ a, 0 ≤ posTriangularDiscr (μ a) (ν a) := fun a => posTriangularDiscr_nonneg _ _
  have : (∑' a, w a * ENNReal.ofReal (posTriangularDiscr (μ a) (ν a))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (tsum_le_tsum fun a => mul_le_of_le_one_right'
        (ENNReal.ofReal_le_one.mpr (posTriangularDiscr_le_one _ _))).trans_eq w.tsum_coe
  ennreal_to_real using hle

/-- Markov-kernel data-processing inequality for positive triangular discrimination on arbitrary
types, derived from `efDiv_bind_le`. -/
theorem posTriangularDiscr_bind_le (μ ν : PMF α) (kernel : α → PMF β) :
    posTriangularDiscr (μ.bind kernel) (ν.bind kernel) ≤ posTriangularDiscr μ ν := by
  have h := efDiv_bind_le isFDivGen_posTriangularGen μ ν kernel
  rw [← ofReal_posTriangularDiscr_eq_efDiv, ← ofReal_posTriangularDiscr_eq_efDiv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (posTriangularDiscr_nonneg μ ν)).mp h

/-- Data-processing inequality for positive triangular discrimination under deterministic maps
(`PMF.map`) on arbitrary types. -/
theorem posTriangularDiscr_map_le (μ ν : PMF α) (g : α → β) :
    posTriangularDiscr (_root_.PMF.map g μ) (_root_.PMF.map g ν) ≤ posTriangularDiscr μ ν := by
  simpa only [_root_.PMF.map, Function.comp_def] using
    posTriangularDiscr_bind_le μ ν (fun a => _root_.PMF.pure (g a))

/-- Injective relabeling preserves positive triangular discrimination on arbitrary types. -/
theorem posTriangularDiscr_map_of_injective (μ ν : PMF α) {g : α → β} (hg : Function.Injective g) :
    posTriangularDiscr (_root_.PMF.map g μ) (_root_.PMF.map g ν) = posTriangularDiscr μ ν := by
  have h := efDiv_map_of_injective (fun t => max 0 (t - 1) ^ 2 / (t + 1)) 1 μ ν hg
  rw [← ofReal_posTriangularDiscr_eq_efDiv, ← ofReal_posTriangularDiscr_eq_efDiv] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (posTriangularDiscr_nonneg _ _)
    (posTriangularDiscr_nonneg _ _)).mp h

private example :
    posTriangularDiscr (PMF.pure (0 : Fin 3)) (PMF.pure (1 : Fin 3)) = 1 := by
  rw [posTriangularDiscr_eq_sum, Fin.sum_univ_three]
  simp [PMF.pure_apply]

private example :
    posTriangularDiscr (uniformOfFintype Bool) (PMF.pure true) = 1 / 2 ∧
      posTriangularDiscr (PMF.pure true) (uniformOfFintype Bool) = 1 / 6 := by
  constructor <;>
  · rw [posTriangularDiscr_eq_sum, Fintype.sum_bool]
    simp only [uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_one, ENNReal.toReal_zero]
    norm_num

end Definitions

end Cslib.Probability.PMF
