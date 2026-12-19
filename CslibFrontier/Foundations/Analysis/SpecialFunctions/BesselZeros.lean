/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BesselIntegrals

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sonin Energy Monotonicity, First Positive Zeros, First-Zero Interlacing, and Rational Bounds

This module formalizes positivity, Sonin energy monotonicity, first positive zero existence,
first-zero interlacing, and explicit rational enclosures for `besselJReal ν`.

## Main definitions

* `Cslib.ForMathlib.Bessel.soninEnergy`: the Sonin energy functional
  `J_ν(x)^2 + (x^2 / (x^2 - ν^2)) * J_ν'(x)^2`.
* `Cslib.ForMathlib.Bessel.besselTerm`: the alternating-sign-stripped `n`-th power-series term
  `((x / 2)^2)^n / (n! * Γ(ν + 1 + n))` of `besselJReal ν x`.
* `Cslib.ForMathlib.Bessel.firstBesselZero`: the first positive zero `j_{ν, 1}` of `J_ν`.
* `Cslib.ForMathlib.Bessel.firstBesselDerivZero`: the first positive zero `j'_{ν, 1}` of `J_ν'`.

## Main results

* `Cslib.ForMathlib.Bessel.antitoneOn_soninEnergy_Ioi_abs`: Sonin energy is antitone on `(|ν|, ∞)`
  for all `ν : ℝ`, proved directly from Bessel's ODE (`besselODE`).
* `Cslib.ForMathlib.Bessel.besselJReal_sq_add_deriv_sq_pos`: `J_ν(x)^2 + J_ν'(x)^2 > 0` for
  all `ν : ℝ` and `0 < x`.
* `Cslib.ForMathlib.Bessel.besselJReal_ge_sum_range_even`,
  `Cslib.ForMathlib.Bessel.besselJReal_le_sum_range_odd`: shifted alternating-series lower and
  upper bounds for `besselJReal ν x` (all `ν : ℝ`, `0 ≤ x`).
* `Cslib.ForMathlib.Bessel.exists_besselJReal_zero`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_spec`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_pos`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_gt`,
  `Cslib.ForMathlib.Bessel.besselJReal_firstBesselZero`,
  `Cslib.ForMathlib.Bessel.besselJReal_pos_of_Ioo_firstBesselZero`: existence of a positive zero,
  `0 < j_{ν, 1}`, `ν < j_{ν, 1}`, and `J_ν(j_{ν, 1}) = 0` for all `ν : ℝ` (with `1 < j_{ν, 1}`
  for `0 ≤ ν`, and positivity on `(0, j_{ν, 1})` for `-1 < ν`).
* `Cslib.ForMathlib.Bessel.firstBesselDerivZero_pos`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_gt`,
  `Cslib.ForMathlib.Bessel.deriv_besselJReal_firstBesselDerivZero`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_spec`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_lt_firstBesselZero`,
  `Cslib.ForMathlib.Bessel.strictMonoOn_besselJReal_firstBesselDerivZero`,
  `Cslib.ForMathlib.Bessel.firstBesselZero_lt_succ`,
  `Cslib.ForMathlib.Bessel.firstBesselDerivZero_zero_eq`: `0 < j'_{ν, 1}`, `ν < j'_{ν, 1}`, and
  `J_ν'(j'_{ν, 1}) = 0` for all `ν : ℝ`, first-zero interlacing
  `ν < j'_{ν, 1} < j_{ν, 1} < j_{ν + 1, 1}` (`0 < ν`), `j_{ν, 1} < j_{ν + 1, 1}` (`-1 < ν`), and
  fixed-order identity `j'_{0, 1} = j_{1, 1}`.
* Rational enclosures: `240/100 < j_{0, 1} < 241/100`, `383/100 < j_{1, 1} < 384/100`, and
  `184/100 < j'_{1, 1} < 185/100`.

## References

* [N. Sonin, *Recherches sur les fonctions cylindriques et le développement des fonctions
  continues en séries*][Sonin1880], Math. Ann. 16 (1880), 1–80 (§I No. 1 eqs. (2)–(3), p. 2;
  §II No. 9 eq. (40), p. 11; §V eq. (85), p. 66): prerequisite recurrences and Bessel's ODE in
  `BesselIntegrals`. `Sonin1880` does not contain Sonin's later 1893 energy-monotonicity
  criterion; `antitoneOn_soninEnergy_Ioi_abs` is proved directly from `besselODE`.
* [A. Hurwitz, *Ueber die Nullstellen der Bessel'schen Function*][Hurwitz1889], Math. Ann. 33
  (1889), 246–266 (eqs. (1)–(3) and p. 246 overview of real zeros for `n ≥ -1`, Schläfli's
  monotonicity remark, and Heine/Hankel existence of infinitely many zeros, pp. 246–247):
  historical background. `Hurwitz1889` does not explicitly state `J_ν` / `J_{ν+1}` / `J'_ν`
  first-zero interlacing nor the explicit rational enclosures, and Hurwitz §5 (pp. 256–257,
  reality of all complex roots of `f_n(z) = 0` for `n > -2`, where
  `J_n(z) = (z/2)^n f_n(-z^2/4)`) is unformalized background. Zero-localization and first-zero
  theorems here work on `(0, ∞)` (with alternating-series bounds on `0 ≤ x` and
  `strictMonoOn_besselJReal_firstBesselDerivZero` on `[0, j'_{ν, 1}]`): `hasDerivAt_soninEnergy`,
  `antitoneOn_soninEnergy_Ioi_abs`, `besselJReal_sq_add_deriv_sq_pos`,
  `besselJReal_ge_sum_range_even`, `besselJReal_le_sum_range_odd`, `exists_besselJReal_zero`,
  `firstBesselZero_pos`, `besselJReal_firstBesselZero`, `firstBesselZero_le_of_zero`,
  `firstBesselZero_gt`, `firstBesselDerivZero_pos`, `firstBesselDerivZero_le_of_zero`,
  `firstBesselDerivZero_gt`, and `deriv_besselJReal_firstBesselDerivZero` hold for all `ν : ℝ`,
  `firstBesselDerivZero_zero_eq` is a fixed-order identity at `ν = 0`,
  `besselJReal_pos_of_Ioo_firstBesselZero`, `deriv_besselJReal_firstBesselZero_neg`, and
  `firstBesselZero_lt_succ` hold for `-1 < ν`, `firstBesselZero_spec` and
  `firstBesselZero_gt_one` hold for `0 ≤ ν`, and `firstBesselDerivZero_spec`,
  `firstBesselDerivZero_lt_firstBesselZero`, `deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero`,
  and `strictMonoOn_besselJReal_firstBesselDerivZero` hold for `0 < ν`; they prove no exclusion
  of non-real complex zeros or infinitude of zeros, and are proved directly from `besselODE`,
  Sturm comparison, Rolle's theorem, and alternating-series brackets.
-/

public section

namespace Cslib.ForMathlib.Bessel

open Set Filter Topology
open scoped Real Nat

/-! ### Sonin energy monotonicity and non-simultaneous vanishing -/

/-- The Sonin energy `J_ν(x)^2 + (x^2 / (x^2 - ν^2)) * J_ν'(x)^2`. -/
@[expose] noncomputable def soninEnergy (ν x : ℝ) : ℝ :=
  besselJReal ν x ^ 2 + x ^ 2 / (x ^ 2 - ν ^ 2) * deriv (besselJReal ν) x ^ 2

private lemma deriv_deriv_besselJReal_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (besselJReal ν)) x =
      -(x * deriv (besselJReal ν) x + (x ^ 2 - ν ^ 2) * besselJReal ν x) / x ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hx.ne')]
  linear_combination besselODE ν hx

private lemma hasDerivAt_soninEnergy_coeff (ν : ℝ) {x : ℝ} (hx : |ν| < x) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (t ^ 2 - ν ^ 2))
      (-(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2) x := by
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 - ν ^ 2) (2 * x) x := by
    simpa using hnum.sub_const (ν ^ 2)
  have hdiv := hnum.div hd hden
  have hval : (2 * x * (x ^ 2 - ν ^ 2) - x ^ 2 * (2 * x)) / (x ^ 2 - ν ^ 2) ^ 2 =
      -(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2 := by ring
  exact hval ▸ hdiv

/-- Derivative of `soninEnergy ν` at `x > |ν|`. -/
theorem hasDerivAt_soninEnergy {ν x : ℝ} (hx : |ν| < x) :
    HasDerivAt (soninEnergy ν)
      (-(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2)) x := by
  have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have hJ : HasDerivAt (besselJReal ν) (deriv (besselJReal ν) x) x :=
    (hasDerivAt_besselJReal hx0).differentiableAt.hasDerivAt
  have hdJ : HasDerivAt (deriv (besselJReal ν)) (deriv (deriv (besselJReal ν)) x) x :=
    (hasDerivAt_deriv_besselJReal hx0).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun t => besselJReal ν t ^ 2)
      (2 * besselJReal ν x * deriv (besselJReal ν) x) x :=
    (hJ.fun_pow 2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t => deriv (besselJReal ν) t ^ 2)
      (2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) x :=
    (hdJ.fun_pow 2).congr_deriv (by norm_num)
  have hcomb := h1.fun_add ((hasDerivAt_soninEnergy_coeff ν hx).fun_mul h2)
  have hval : 2 * besselJReal ν x * deriv (besselJReal ν) x +
      (-(2 * x * ν ^ 2) / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2 +
        x ^ 2 / (x ^ 2 - ν ^ 2) *
          (2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) =
      -(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2) := by
    rw [deriv_deriv_besselJReal_eq ν hx0]
    field_simp [hden, hx0.ne']
    ring
  exact hcomb.congr_deriv hval

/-- Sonin energy is antitone on `(|ν|, ∞)` for every `ν : ℝ`. -/
theorem antitoneOn_soninEnergy_Ioi_abs (ν : ℝ) : AntitoneOn (soninEnergy ν) (Ioi |ν|) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi |ν|) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_soninEnergy hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_soninEnergy hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
    rw [(hasDerivAt_soninEnergy hx).deriv]
    exact neg_nonpos.mpr (by positivity)

private lemma besselJReal_sq_add_deriv_sq_pos_of_le {ν a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpos : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2) :
    0 < besselJReal ν b ^ 2 + deriv (besselJReal ν) b ^ 2 := by
  let C : ℝ := ν ^ 2 / a ^ 2 + 2 / a
  let E : ℝ → ℝ := fun t =>
    Real.exp (C * t) * (besselJReal ν t ^ 2 + deriv (besselJReal ν) t ^ 2)
  have hderiv : ∀ x, a ≤ x → HasDerivAt E (Real.exp (C * x) *
      (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
        2 * besselJReal ν x * deriv (besselJReal ν) x +
        2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) x := fun x hax => by
    have hx0 : 0 < x := lt_of_lt_of_le ha hax
    have hJ := (hasDerivAt_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt
    have hdJ := (hasDerivAt_deriv_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt
    have hE := ((hasDerivAt_id x).const_mul C).exp
    exact (hE.fun_mul ((hJ.fun_pow 2).fun_add (hdJ.fun_pow 2))).congr_deriv (by
      dsimp only [id_eq]
      ring)
  have hmono : MonotoneOn E (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
    fun x hx => by
      have hax : a ≤ x := (interior_subset hx).1
      have hx0 : 0 < x := lt_of_lt_of_le ha hax
      rw [(hderiv x hax).deriv]
      refine mul_nonneg (Real.exp_pos _).le (nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hx0))
      have hnum : x ^ 2 * (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
            2 * besselJReal ν x * deriv (besselJReal ν) x +
            2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) =
          (C * x ^ 2 - ν ^ 2) * besselJReal ν x ^ 2 +
            (C * x ^ 2 - ν ^ 2 - 2 * x) * deriv (besselJReal ν) x ^ 2 +
            ν ^ 2 * (besselJReal ν x + deriv (besselJReal ν) x) ^ 2 := by
        linear_combination 2 * deriv (besselJReal ν) x * besselODE ν hx0
      have hca : ν ^ 2 ≤ ν ^ 2 / a ^ 2 * x ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg ν)
      have hca2 : 2 * x ≤ 2 / a * x ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith
      have hCx : ν ^ 2 + 2 * x ≤ C * x ^ 2 := by simp only [C, add_mul]; linarith
      rw [hnum]
      nlinarith [sq_nonneg (besselJReal ν x), sq_nonneg (deriv (besselJReal ν) x),
        sq_nonneg (besselJReal ν x + deriv (besselJReal ν) x), sq_nonneg ν]
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (C * b))).mp
    (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) hle)

/-! ### Alternating series brackets and small-argument positivity -/

/-- The alternating-sign-stripped `n`-th term `((x / 2)^2)^n / (n! * Γ(ν + 1 + n))` of the
`besselJReal ν x` power series (nonnegative for `-1 < ν`, and tail-nonnegative from `N` whenever
`0 < ν + 1 + N`). -/
@[expose] noncomputable def besselTerm (ν x : ℝ) (n : ℕ) : ℝ :=
  ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))

private lemma besselTerm_succ_le {ν x : ℝ} (k : ℕ) (hk_pos : 0 < ν + 1 + k)
    (hk : (x / 2) ^ 2 ≤ (k + 1 : ℝ) * (ν + 1 + k)) :
    besselTerm ν x (k + 1) ≤ besselTerm ν x k := by
  unfold besselTerm
  have hg : 0 < Real.Gamma (ν + 1 + k) := Real.Gamma_pos_of_pos hk_pos
  have hgn : Real.Gamma (ν + 1 + (k + 1 : ℕ)) = (ν + 1 + k) * Real.Gamma (ν + 1 + k) := by
    rw [show ν + 1 + ((k + 1 : ℕ) : ℝ) = (ν + 1 + k) + 1 by push_cast; ring,
      Real.Gamma_add_one hk_pos.ne']
  have hden : 0 < (k ! : ℝ) * Real.Gamma (ν + 1 + k) := by positivity
  have heq : ((x / 2) ^ 2) ^ (k + 1) / (((k + 1)! : ℝ) * Real.Gamma (ν + 1 + (k + 1 : ℕ))) =
      ((x / 2) ^ 2 / (((k : ℝ) + 1) * (ν + 1 + k))) *
        (((x / 2) ^ 2) ^ k / ((k ! : ℝ) * Real.Gamma (ν + 1 + k))) := by
    rw [hgn, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hden.ne', show (k : ℝ) + 1 ≠ 0 by positivity, hk_pos.ne']
  rw [heq]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (div_le_one (by positivity)).mpr hk

private lemma antitone_besselTerm_shift {ν x : ℝ} (h : 0 < x ∨ ν = 0) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ (N + 1 : ℝ) * (ν + 1 + N)) :
    Antitone fun k : ℕ => besselTerm ν x (k + N) := by
  have hN_pos : 0 < ν + 1 + N := by
    rcases h with hx0 | rfl
    · have hsq : 0 < (x / 2) ^ 2 := by positivity
      have hN1 : 0 < (N + 1 : ℝ) := by positivity
      nlinarith
    · positivity
  refine antitone_nat_of_succ_le fun k => ?_
  rw [show k + 1 + N = (k + N) + 1 by omega]
  have h1 : (N + 1 : ℝ) ≤ (k + N : ℕ) + 1 := by cast_linarith
  have h2 : ν + 1 + N ≤ ν + 1 + (k + N : ℕ) := by cast_linarith
  refine besselTerm_succ_le (k + N) (lt_of_lt_of_le hN_pos h2) ?_
  exact hN.trans (mul_le_mul h1 h2 hN_pos.le (by positivity))

private lemma besselJReal_tsum_split {ν x : ℝ} (m : ℕ) (hx : 0 ≤ x) :
    besselJReal ν x = (x / 2) ^ ν *
      ((∑ i ∈ Finset.range (2 * m), (-1) ^ i * besselTerm ν x i) +
        ∑' k : ℕ, (-1) ^ k * besselTerm ν x (k + 2 * m)) := by
  rw [besselJReal_eq_tsum hx]
  congr 1
  have hsum : Summable fun n : ℕ => (-1) ^ n * besselTerm ν x n := by
    refine (summable_besselJReal_series ν x).congr fun n => ?_
    simp only [besselTerm, mul_div_assoc']
  have hsplit := hsum.sum_add_tsum_nat_add (2 * m)
  rw [show (∑' n : ℕ, (-1) ^ n * ((x / 2) ^ 2) ^ n / (n ! * Real.Gamma (ν + 1 + n))) =
      ∑' n : ℕ, (-1) ^ n * besselTerm ν x n from
    tsum_congr fun n => by simp only [besselTerm, mul_div_assoc'], ← hsplit]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma besselJReal_shift_hasSum (ν x : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ => (-1) ^ j * besselTerm ν x (j + 2 * m))
      (∑' j : ℕ, (-1) ^ j * besselTerm ν x (j + 2 * m)) := by
  refine (((summable_besselJReal_series ν x).comp_injective
    (add_left_injective (2 * m))).congr fun j => ?_).hasSum
  simp only [Function.comp_apply, besselTerm, mul_div_assoc', pow_add, pow_mul,
    neg_one_sq, one_pow, mul_one]

private lemma besselJReal_shift_sum_eq (ν x : ℝ) (m l : ℕ) :
    ∑ i ∈ Finset.range l, (-1) ^ (2 * m + i) * besselTerm ν x (2 * m + i) =
      ∑ i ∈ Finset.range l, (-1) ^ i * besselTerm ν x (i + 2 * m) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, add_comm]

/-- Alternating series lower bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_ge_sum_range_even {ν x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + 2 * k), (-1) ^ i * besselTerm ν x i ≤
      besselJReal ν x := by
  by_cases h0 : x = 0 ∧ ν ≠ 0
  · rcases h0 with ⟨rfl, hν0⟩
    simp [zero_div, Real.zero_rpow hν0, besselJReal_zero, hν0]
  · have h : 0 < x ∨ ν = 0 := by
      rcases eq_or_lt_of_le hx with rfl | hx0
      · exact Or.inr (by tauto)
      · exact Or.inl hx0
    rw [besselJReal_tsum_split m hx]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) ν)
    have hle := (antitone_besselTerm_shift h (2 * m) hm).alternating_series_le_tendsto
      (besselJReal_shift_hasSum ν x m).tendsto_sum_nat k
    rw [Finset.sum_range_add, besselJReal_shift_sum_eq]
    linarith [hle]

/-- Alternating series upper bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_le_sum_range_odd {ν x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    besselJReal ν x ≤
      (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + (2 * k + 1)), (-1) ^ i * besselTerm ν x i := by
  by_cases h0 : x = 0 ∧ ν ≠ 0
  · rcases h0 with ⟨rfl, hν0⟩
    simp [zero_div, Real.zero_rpow hν0, besselJReal_zero, hν0]
  · have h : 0 < x ∨ ν = 0 := by
      rcases eq_or_lt_of_le hx with rfl | hx0
      · exact Or.inr (by tauto)
      · exact Or.inl hx0
    rw [besselJReal_tsum_split m hx]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) ν)
    have hle := (antitone_besselTerm_shift h (2 * m) hm).tendsto_le_alternating_series
      (besselJReal_shift_hasSum ν x m).tendsto_sum_nat k
    rw [Finset.sum_range_add, besselJReal_shift_sum_eq]
    linarith [hle]

/-- Explicit form of `besselTerm` at natural-number order `k : ℕ`. -/
lemma besselTerm_nat (k : ℕ) (x : ℝ) (n : ℕ) :
    besselTerm (k : ℝ) x n = ((x / 2) ^ 2) ^ n / ((n ! : ℝ) * ((k + n)! : ℝ)) := by
  unfold besselTerm
  rw [show (k : ℝ) + 1 + n = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

private lemma besselJReal_ge_sub_sq {ν x : ℝ} (hx0 : 0 < x) (hx : (x / 2) ^ 2 ≤ ν + 1) :
    (x / 2) ^ ν * ((ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1))) ≤
      besselJReal ν x := by
  have hν1 : 0 < ν + 1 := lt_of_lt_of_le (by positivity) hx
  have hlo := besselJReal_ge_sum_range_even hx0.le 0 (by simpa using hx) 1
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos hν1
  have hg1 := Real.Gamma_add_one hν1.ne'
  rw [Nat.mul_zero, zero_add, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_one] at hlo
  refine le_trans ?_ hlo
  apply le_of_eq
  simp only [besselTerm, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, hg1]
  field_simp [hg.ne']
  ring

private lemma besselJReal_pos_of_Ioc_zero_one {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < besselJReal ν x := by
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsq : (x / 2) ^ 2 < ν + 1 := by nlinarith [hx.1, hx.2, hν]
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith [hx.1]) ν
  have hnum : 0 < ν + 1 - (x / 2) ^ 2 := by linarith
  exact lt_of_lt_of_le (by positivity) (besselJReal_ge_sub_sq hx.1 hsq.le)

private noncomputable def besselRegFactor (ν x : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re

private lemma continuousAt_besselRegFactor (ν : ℝ) : ContinuousAt (besselRegFactor ν) 0 := by
  have hc : Continuous fun x : ℝ =>
      Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn.comp_continuous
      (by fun_prop) fun _ => mem_univ _
  exact (Complex.continuous_re.comp hc).continuousAt

private lemma besselRegFactor_zero (ν : ℝ) : besselRegFactor ν 0 = (Real.Gamma (ν + 1))⁻¹ := by
  simp only [besselRegFactor, Complex.ofReal_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, Complex.regularizedHGFun_zero,
    Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul, Multiset.map_singleton, Multiset.prod_singleton, Nat.cast_zero,
    add_zero, one_div]
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma exists_besselJReal_ne_zero_Ioo (ν : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, besselJReal ν t ≠ 0 := by
  by_cases hneg : ∃ n : ℕ, ν = -(n : ℝ)
  · obtain ⟨n, rfl⟩ := hneg
    refine ⟨1, one_pos, fun t ht => ?_⟩
    rw [show -(n : ℝ) = -((n : ℤ) : ℝ) by push_cast; rfl, besselJReal_neg_int (n : ℤ) t,
      Int.cast_natCast, zpow_natCast]
    exact mul_ne_zero (pow_ne_zero n (by norm_num))
      (besselJReal_pos_of_Ioc_zero_one (Nat.cast_nonneg n) ⟨ht.1, ht.2.le⟩).ne'
  · have hgamma : Real.Gamma (ν + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm =>
      hneg ⟨m + 1, by push_cast; linarith⟩
    have h0 : besselRegFactor ν 0 ≠ 0 := by
      rw [besselRegFactor_zero]
      exact inv_ne_zero hgamma
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((continuousAt_besselRegFactor ν).eventually_ne h0)
    refine ⟨δ, hδ0, fun t ht => ?_⟩
    rw [besselJReal_eq_re_regularizedHGFun ht.1.le]
    exact mul_ne_zero (Real.rpow_pos_of_pos (by linarith [ht.1]) ν).ne'
      (hδ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2))

/-- For all `ν : ℝ` and `0 < x`, `J_ν(x)` and `J_ν'(x)` never vanish simultaneously. -/
theorem besselJReal_sq_add_deriv_sq_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_besselJReal_ne_zero_Ioo ν
  let a : ℝ := min x (δ / 2)
  have ha0 : 0 < a := lt_min hx (half_pos hδ0)
  have haδ : a < δ := (min_le_right x (δ / 2)).trans_lt (half_lt_self hδ0)
  have hJa : besselJReal ν a ≠ 0 := hδ a ⟨ha0, haδ⟩
  have hpos_a : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2 := by
    nlinarith [sq_pos_iff.mpr hJa, sq_nonneg (deriv (besselJReal ν) a)]
  exact besselJReal_sq_add_deriv_sq_pos_of_le ha0 (min_le_left x (δ / 2)) hpos_a

private lemma deriv_besselJReal_pos_of_small {ν x : ℝ}
    (hx1 : 0 < x) (hx2 : x ≤ min 1 ν) : 0 < deriv (besselJReal ν) x := by
  obtain ⟨hx_le_1, hx_le_ν⟩ := le_min_iff.mp hx2
  have hν : 0 < ν := hx1.trans_le hx_le_ν
  have hJlo := mul_le_mul_of_nonneg_left
    (besselJReal_ge_sub_sq (ν := ν) hx1 (by nlinarith [hx1, hx_le_1, hν])) hν.le
  have hJhi := besselJReal_le_sum_range_odd (ν := ν + 1) hx1.le 0 (by nlinarith) 0
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, besselTerm, pow_zero, one_mul,
    Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
    Real.Gamma_add_one (by positivity : ν + 1 ≠ 0),
    Real.rpow_add (by linarith : 0 < x / 2), Real.rpow_one] at hJhi
  have hJhi' := mul_le_mul_of_nonneg_left hJhi hx1.le
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) ν
  have hnum : 0 < 4 * ν * (ν + 1) - (ν + 2) * x ^ 2 := by nlinarith [show x ^ 2 ≤ ν by nlinarith]
  have hpos : 0 < (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
      (4 * (ν + 1) * Real.Gamma (ν + 1)) := by positivity
  have hdiff : (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
      (4 * (ν + 1) * Real.Gamma (ν + 1)) =
      ν * ((x / 2) ^ ν * ((ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1)))) -
      x * ((x / 2) ^ ν * (x / 2) * (1 / ((ν + 1) * Real.Gamma (ν + 1)))) := by
    field_simp [hg.ne']
    ring
  exact (mul_pos_iff_of_pos_left hx1).mp (by linarith [mul_deriv_besselJReal_eq_add_one ν hx1])

private lemma hasDerivAt_mul_deriv_besselJReal {ν y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => t * deriv (besselJReal ν) t)
      ((ν ^ 2 - y ^ 2) / y * besselJReal ν y) y := by
  have hd := (hasDerivAt_deriv_besselJReal (ν := ν) hy).differentiableAt.hasDerivAt
  refine ((hasDerivAt_id y).fun_mul hd).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hy]
  dsimp only [id_eq]
  field_simp [hy.ne']
  ring

private lemma deriv_besselJReal_pos_of_Ioc {ν x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < deriv (besselJReal ν) x := by
  have hν : 0 < ν := hx.1.trans_le hx.2
  let δ : ℝ := min 1 ν
  have hδ0 : 0 < δ := lt_min one_pos hν
  by_cases hle : x ≤ δ
  · exact deriv_besselJReal_pos_of_small hx.1 hle
  · by_contra! hnonpos
    let S : Set ℝ := Icc δ ν ∩ deriv (besselJReal ν) ⁻¹' Iic 0
    have hbdd : BddBelow S := ⟨δ, fun _ hy => hy.1.1⟩
    have hc_mem : sInf S ∈ S := (ContinuousOn.preimage_isClosed_of_isClosed
      ((continuousOn_deriv_besselJReal_Ioi ν).mono (fun y (hy : y ∈ Icc δ ν) => hδ0.trans_le hy.1))
      isClosed_Icc isClosed_Iic).csInf_mem ⟨x, ⟨(lt_of_not_ge hle).le, hx.2⟩, hnonpos⟩ hbdd
    set c : ℝ := sInf S
    have hδ_pos := deriv_besselJReal_pos_of_small hδ0 le_rfl
    have hδc : δ < c := lt_of_le_of_ne hc_mem.1.1 fun heq => hδ_pos.not_ge (heq ▸ hc_mem.2)
    have hJmono : MonotoneOn (besselJReal ν) (Icc δ c) := monotoneOn_of_deriv_nonneg
      (convex_Icc δ c)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ hy => (hδ0.trans_le hy.1).le)
      (fun _ hy => (differentiableAt_besselJReal
        (hδ0.trans_le (interior_subset hy).1)).differentiableWithinAt)
      fun y hy => by
        rw [interior_Icc] at hy
        exact le_of_not_gt fun hneg =>
          (csInf_le hbdd ⟨⟨hy.1.le, hy.2.le.trans hc_mem.1.2⟩, hneg.le⟩).not_gt hy.2
    have hD {y : ℝ} (hy : δ ≤ y) := hasDerivAt_mul_deriv_besselJReal (ν := ν) (hδ0.trans_le hy)
    have hJδ := (besselJReal_pos_of_Ioc_zero_one hν.le ⟨hδ0, min_le_left _ _⟩).le
    have hg_mono : MonotoneOn (fun y => y * deriv (besselJReal ν) y) (Icc δ c) :=
      monotoneOn_of_deriv_nonneg (convex_Icc δ c)
        (fun _ hy => (hD hy.1).continuousAt.continuousWithinAt)
        (fun _ hy => (hD (interior_subset hy).1).differentiableAt.differentiableWithinAt)
        fun y hy => by
          have hy' := interior_subset hy
          have hy0 : 0 < y := hδ0.trans_le hy'.1
          rw [(hD hy'.1).deriv]
          have hyn : 0 ≤ ν ^ 2 - y ^ 2 := by nlinarith [hy'.2.trans hc_mem.1.2]
          have hJy := hJδ.trans (hJmono ⟨le_rfl, hδc.le⟩ hy' hy'.1)
          positivity
    nlinarith [hg_mono ⟨le_rfl, hδc.le⟩ ⟨hδc.le, le_rfl⟩ hδc.le, mul_pos hδ0 hδ_pos,
      show deriv (besselJReal ν) c ≤ 0 from hc_mem.2, hδ0.trans hδc]

private lemma besselJReal_pos_of_Ioc {ν x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < besselJReal ν x := by
  have hν : 0 < ν := hx.1.trans_le hx.2
  have hmono : StrictMonoOn (besselJReal ν) (Icc 0 ν) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ν)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1) ?_
    rw [interior_Icc]
    intro y hy
    exact deriv_besselJReal_pos_of_Ioc ⟨hy.1, hy.2.le⟩
  have h0 : besselJReal ν 0 = 0 := by simp [besselJReal_zero, hν.ne']
  calc
    0 = besselJReal ν 0 := h0.symm
    _ < besselJReal ν x := hmono ⟨le_rfl, hν.le⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-! ### Sturm comparison and existence of the first positive zero -/

private lemma hasDerivAt_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJReal ν t)
      ((2 * Real.sqrt x)⁻¹ * besselJReal ν x + Real.sqrt x * deriv (besselJReal ν) x) x :=
  ((Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)).fun_mul
    (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun t => Real.sqrt t * besselJReal ν t))
      (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * besselJReal ν x)) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hinv := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).fun_inv
    (by positivity : 2 * Real.sqrt x ≠ 0)
  have hJ := (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hdJ := (hasDerivAt_deriv_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt
  have hev := (eventually_gt_nhds hx).mono fun _ ht => (hasDerivAt_sqrt_mul_besselJReal ν ht).deriv
  have hg := (hinv.fun_mul hJ).fun_add
    (((Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)).fun_mul hdJ)
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hx]
  field_simp [hs, hx.ne']
  rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, Real.sq_sqrt hx.le]
  ring

private lemma exists_besselJReal_zero_in_Icc (ν : ℝ) {X : ℝ} (hX : 2 * |ν| + 1 ≤ X) :
    ∃ z ∈ Icc X (X + 2 * Real.pi), besselJReal ν z = 0 := by
  have hX0 : 0 < X := by linarith [abs_nonneg ν]
  have hpi := Real.pi_pos
  let u : ℝ → ℝ := fun t => Real.sqrt t * besselJReal ν t
  let W : ℝ → ℝ := fun t =>
    deriv u t * Real.sin ((t - X) / 2) - u t * ((1 / 2 : ℝ) * Real.cos ((t - X) / 2))
  have hW : ∀ t, X ≤ t → HasDerivAt W
      (-((3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4) / t ^ 2 * u t * Real.sin ((t - X) / 2))) t :=
    fun t ht => by
      have ht0 : 0 < t := by linarith
      have hlin : HasDerivAt (fun s => (s - X) / 2) (1 / 2 : ℝ) t := by
        simpa using ((hasDerivAt_id t).sub_const X).div_const 2
      refine (((hasDerivAt_deriv_sqrt_mul_besselJReal ν ht0).fun_mul hlin.sin).fun_sub
        ((hasDerivAt_sqrt_mul_besselJReal ν ht0).differentiableAt.hasDerivAt.fun_mul
          (hlin.cos.const_mul (1 / 2 : ℝ)))).congr_deriv ?_
      field_simp [ht0.ne']
      ring
  by_contra! hne
  let s : ℝ := if 0 < besselJReal ν X then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
  have hsX : 0 < s * besselJReal ν X := by
    dsimp only [s]
    split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp h) (hne X ⟨le_rfl, by linarith⟩)]
  have hs_pos : ∀ t ∈ Icc X (X + 2 * Real.pi), 0 < s * besselJReal ν t := fun t ht => by
    by_contra! ht_le
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.1
      ((continuousOn_const.mul fun y hy => (differentiableAt_besselJReal
        (by linarith [hy.1])).continuousAt.continuousWithinAt).mono (Icc_subset_Icc le_rfl ht.2))
      ⟨ht_le, hsX.le⟩
    exact hne z ⟨hz.1, hz.2.trans ht.2⟩ ((mul_eq_zero.mp hz0).resolve_left hs_ne)
  have hant : AntitoneOn (fun t => s * W t) (Icc X (X + 2 * Real.pi)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc X (X + 2 * Real.pi))
      (fun t ht => ((hW t ht.1).const_mul s).continuousAt.continuousWithinAt)
      (fun t ht =>
        ((hW t (interior_subset ht).1).const_mul s).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        have hnum : 0 ≤ 3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4 := by
          nlinarith [sq_abs ν, abs_nonneg ν, ht'.1]
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := (t - X) / 2)
          (by linarith [ht'.1]) (by linarith [ht'.2])
        have hsu : 0 ≤ s * u t := by
          simpa [u, mul_left_comm] using mul_nonneg (Real.sqrt_nonneg t) (hs_pos t ht').le
        rw [((hW t ht'.1).const_mul s).deriv,
          show s * -((3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4) / t ^ 2 * u t * Real.sin ((t - X) / 2)) =
            -((3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4) / t ^ 2 * (s * u t) * Real.sin ((t - X) / 2)) by
            ring, neg_nonpos]
        positivity
  have hle := hant ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hJX : 0 < s * u X := by
    simpa [u, mul_left_comm] using mul_pos (Real.sqrt_pos.mpr hX0) hsX
  have hJXp : 0 < s * u (X + 2 * Real.pi) := by
    simpa [u, mul_left_comm] using mul_pos (Real.sqrt_pos.mpr (by linarith))
      (hs_pos _ ⟨by linarith, le_rfl⟩)
  simp only [W, sub_self, zero_div, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_sub,
    add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi,
    Real.cos_pi, mul_neg, sub_neg_eq_add] at hle
  linarith

/-- Every `besselJReal ν` has a positive zero. -/
theorem exists_besselJReal_zero (ν : ℝ) : ∃ x > 0, besselJReal ν x = 0 := by
  obtain ⟨z, hz, hz0⟩ := exists_besselJReal_zero_in_Icc ν le_rfl
  exact ⟨z, by linarith [hz.1, abs_nonneg ν], hz0⟩

/-! ### First positive zeros and first-zero interlacing -/

private lemma sInf_mem_Ioi_of_ne_zero_near {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    (hf_near : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, f t ≠ 0) (hf_ex : ∃ x > 0, f x = 0) :
    0 < sInf {x : ℝ | 0 < x ∧ f x = 0} ∧ f (sInf {x : ℝ | 0 < x ∧ f x = 0}) = 0 := by
  obtain ⟨δ, hδ0, hδ⟩ := hf_near
  let S : Set ℝ := {x : ℝ | 0 < x ∧ f x = 0}
  have hS_eq : S = Ici δ ∩ f ⁻¹' {0} := by
    ext x
    refine ⟨fun ⟨hx0, hzx⟩ => ⟨?_, hzx⟩, fun ⟨hxδ, hzx⟩ => ⟨hδ0.trans_le hxδ, hzx⟩⟩
    by_contra hx_lt
    exact hδ x ⟨hx0, not_le.mp hx_lt⟩ hzx
  have hS_closed : IsClosed S := hS_eq ▸
    (hf_cont.mono fun _ ht => hδ0.trans_le ht).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton
  exact hS_closed.csInf_mem hf_ex ⟨0, fun _ hx => hx.1.le⟩

/-- The first positive zero `j_{ν, 1}` of `besselJReal ν`. -/
@[expose] noncomputable def firstBesselZero (ν : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ besselJReal ν x = 0}

private lemma firstBesselZero_mem (ν : ℝ) :
    0 < firstBesselZero ν ∧ besselJReal ν (firstBesselZero ν) = 0 :=
  sInf_mem_Ioi_of_ne_zero_near
    (fun _ ht => (differentiableAt_besselJReal ht).continuousAt.continuousWithinAt)
    (exists_besselJReal_ne_zero_Ioo ν) (exists_besselJReal_zero ν)

/-- For all `ν : ℝ`, `0 < firstBesselZero ν`. -/
theorem firstBesselZero_pos (ν : ℝ) : 0 < firstBesselZero ν :=
  (firstBesselZero_mem ν).1

/-- For all `ν : ℝ`, `besselJReal ν` vanishes at `firstBesselZero ν`. -/
theorem besselJReal_firstBesselZero (ν : ℝ) : besselJReal ν (firstBesselZero ν) = 0 :=
  (firstBesselZero_mem ν).2

/-- For `0 ≤ ν`, `1 < firstBesselZero ν` and `besselJReal ν (firstBesselZero ν) = 0`. -/
theorem firstBesselZero_spec {ν : ℝ} (hν : 0 ≤ ν) :
    1 < firstBesselZero ν ∧ besselJReal ν (firstBesselZero ν) = 0 := by
  have hj0 : 0 < firstBesselZero ν := firstBesselZero_pos ν
  have hj_zero : besselJReal ν (firstBesselZero ν) = 0 := besselJReal_firstBesselZero ν
  refine ⟨?_, hj_zero⟩
  by_contra! hle
  exact (besselJReal_pos_of_Ioc_zero_one hν ⟨hj0, hle⟩).ne' hj_zero

/-- For `0 ≤ ν`, `1 < firstBesselZero ν`. -/
theorem firstBesselZero_gt_one {ν : ℝ} (hν : 0 ≤ ν) : 1 < firstBesselZero ν :=
  (firstBesselZero_spec hν).1

/-- Minimality of `firstBesselZero ν`: every positive zero `x` satisfies `firstBesselZero ν ≤ x`. -/
theorem firstBesselZero_le_of_zero {ν x : ℝ} (hx : 0 < x) (hz : besselJReal ν x = 0) :
    firstBesselZero ν ≤ x :=
  csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨hx, hz⟩

/-- For `-1 < ν`, `besselJReal ν x > 0` on `(0, firstBesselZero ν)`. -/
theorem besselJReal_pos_of_Ioo_firstBesselZero {ν : ℝ} (hν : -1 < ν)
    {x : ℝ} (hx : x ∈ Ioo 0 (firstBesselZero ν)) : 0 < besselJReal ν x := by
  by_contra! hnonpos
  have hν1 : 0 < ν + 1 := by linarith
  let a : ℝ := min x (Real.sqrt (ν + 1))
  have ha0 : 0 < a := lt_min hx.1 (Real.sqrt_pos.mpr hν1)
  have hax : a ≤ x := min_le_left x (Real.sqrt (ν + 1))
  have ha_sq : a ^ 2 ≤ ν + 1 := by
    have ha_le : a ≤ Real.sqrt (ν + 1) := min_le_right x (Real.sqrt (ν + 1))
    calc
      a ^ 2 ≤ Real.sqrt (ν + 1) ^ 2 := by nlinarith
      _ = ν + 1 := Real.sq_sqrt hν1.le
  have hhalf : (a / 2) ^ 2 < ν + 1 := by linarith
  have hJa : 0 < besselJReal ν a := by
    have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos hν1
    have hpow : 0 < (a / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) ν
    have hnum : 0 < ν + 1 - (a / 2) ^ 2 := by linarith
    exact lt_of_lt_of_le (by positivity) (besselJReal_ge_sub_sq ha0 hhalf.le)
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hax
    (fun t ht => (differentiableAt_besselJReal
      (lt_of_lt_of_le ha0 ht.1)).continuousAt.continuousWithinAt)
    ⟨hnonpos, hJa.le⟩
  have hle := firstBesselZero_le_of_zero (lt_of_lt_of_le ha0 hz_mem.1) hz0
  linarith [hz_mem.2, hx.2]

/-- For all `ν : ℝ`, `ν < firstBesselZero ν`. -/
theorem firstBesselZero_gt (ν : ℝ) : ν < firstBesselZero ν := by
  rcases le_or_gt ν 0 with hν | hν
  · exact hν.trans_lt (firstBesselZero_pos ν)
  · by_contra! hle
    have hpos := besselJReal_pos_of_Ioc ⟨firstBesselZero_pos ν, hle⟩
    rw [besselJReal_firstBesselZero ν] at hpos
    exact lt_irrefl 0 hpos

/-- For `-1 < ν`, `deriv (besselJReal ν) (firstBesselZero ν) < 0`. -/
theorem deriv_besselJReal_firstBesselZero_neg {ν : ℝ} (hν : -1 < ν) :
    deriv (besselJReal ν) (firstBesselZero ν) < 0 := by
  let j : ℝ := firstBesselZero ν
  have hj0 : 0 < j := firstBesselZero_pos ν
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((hasDerivAt_besselJReal (ν := ν) hj0).differentiableAt.hasDerivAt)).1
  have hev : ∀ᶠ t in 𝓝[<] j, slope (besselJReal ν) j t ≤ 0 := by
    have hmem : Ioo 0 j ∈ 𝓝[<] j :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hj0, fun t ⟨ht0, htj⟩ => ⟨ht0, htj⟩⟩
    filter_upwards [hmem] with t ht
    rw [slope_def_field, besselJReal_firstBesselZero ν, sub_zero]
    have hJt : 0 < besselJReal ν t := besselJReal_pos_of_Ioo_firstBesselZero hν ht
    exact (div_neg_of_pos_of_neg hJt (sub_neg.mpr ht.2)).le
  have hle : deriv (besselJReal ν) j ≤ 0 := le_of_tendsto hslope hev
  have hW := besselJReal_sq_add_deriv_sq_pos ν hj0
  rw [besselJReal_firstBesselZero ν, zero_pow two_ne_zero, zero_add] at hW
  exact lt_of_le_of_ne hle fun heq => by rw [heq, zero_pow two_ne_zero] at hW; exact lt_irrefl 0 hW

/-- The first positive zero `j'_{ν, 1}` of `deriv (besselJReal ν)` (taking the infimum over
strictly positive `x > 0`, so `j'_{0, 1} = j_{1, 1}` even though `deriv (besselJReal 0) 0 = 0`;
note some references index `0` as `j'_{0, 1}` and `j_{1, 1}` as `j'_{0, 2}`). -/
@[expose] noncomputable def firstBesselDerivZero (ν : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ deriv (besselJReal ν) x = 0}

/-- Minimality of `firstBesselDerivZero ν`: every positive zero `x` of `J_ν'` satisfies
`firstBesselDerivZero ν ≤ x`. -/
theorem firstBesselDerivZero_le_of_zero {ν x : ℝ} (hx : 0 < x)
    (hz : deriv (besselJReal ν) x = 0) : firstBesselDerivZero ν ≤ x :=
  csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨hx, hz⟩

private lemma exists_deriv_besselJReal_ne_zero_Ioo (ν : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, deriv (besselJReal ν) t ≠ 0 := by
  rcases lt_trichotomy ν 0 with hν | rfl | hν
  · by_cases hneg : ∃ n : ℕ, ν = -(n : ℝ)
    · obtain ⟨n, rfl⟩ := hneg
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hν
      refine ⟨1, one_pos, fun t ht => ?_⟩
      have hfn : besselJReal (-(n : ℝ)) = fun s => (-1 : ℝ) ^ (n : ℤ) * besselJReal n s := by
        ext s
        rw [show -(n : ℝ) = -((n : ℤ) : ℝ) by norm_cast, besselJReal_neg_int (n : ℤ) s]
        norm_cast
      have hd : deriv (besselJReal (-(n : ℝ))) t =
          (-1 : ℝ) ^ (n : ℤ) * deriv (besselJReal n) t := by
        rw [hfn, deriv_const_mul _ (differentiableAt_besselJReal ht.1)]
      rw [hd]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num))
        (deriv_besselJReal_pos_of_Ioc ⟨ht.1, ht.2.le.trans hn1⟩).ne'
    · have hgamma : Real.Gamma (ν + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm =>
        hneg ⟨m + 1, by push_cast; linarith⟩
      let h : ℝ → ℝ := fun t => ν * besselRegFactor ν t - t ^ 2 / 2 * besselRegFactor (ν + 1) t
      have hcont : ContinuousAt h 0 :=
        ((continuousAt_besselRegFactor ν).const_mul ν).sub
          (((continuousAt_id.pow 2).div_const 2).mul (continuousAt_besselRegFactor (ν + 1)))
      have h0 : h 0 ≠ 0 := by
        simp only [h, ne_eq, zero_pow two_ne_zero, zero_div, zero_mul, sub_zero,
          besselRegFactor_zero]
        exact mul_ne_zero hν.ne (inv_ne_zero hgamma)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne h0)
      refine ⟨δ, hδ0, fun t ht => ?_⟩
      intro hdz
      have hmul := mul_deriv_besselJReal_eq_add_one ν ht.1
      rw [hdz, mul_zero, besselJReal_eq_re_regularizedHGFun ht.1.le,
        besselJReal_eq_re_regularizedHGFun ht.1.le,
        Real.rpow_add (by linarith [ht.1] : 0 < t / 2), Real.rpow_one] at hmul
      have hfac : (t / 2) ^ ν * h t = 0 := by
        dsimp only [h, besselRegFactor]
        linarith
      exact hδ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
        ((mul_eq_zero.mp hfac).resolve_left (Real.rpow_pos_of_pos (by linarith [ht.1]) ν).ne')
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    rw [deriv_besselJReal_zero]
    exact neg_ne_zero.mpr (besselJReal_pos_of_Ioc_zero_one zero_le_one ⟨ht.1, ht.2.le⟩).ne'
  · exact ⟨ν, hν, fun t ht => (deriv_besselJReal_pos_of_Ioc ⟨ht.1, ht.2.le⟩).ne'⟩

private lemma firstBesselDerivZero_mem (ν : ℝ) :
    0 < firstBesselDerivZero ν ∧ deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 := by
  let X : ℝ := 2 * |ν| + 1
  obtain ⟨z₁, hz₁, hz₁0⟩ := exists_besselJReal_zero_in_Icc ν (le_rfl : 2 * |ν| + 1 ≤ X)
  obtain ⟨z₂, hz₂, hz₂0⟩ := exists_besselJReal_zero_in_Icc ν
    (show 2 * |ν| + 1 ≤ X + 3 * Real.pi by linarith [Real.pi_pos])
  have hz₁_pos : 0 < z₁ := by linarith [hz₁.1, abs_nonneg ν]
  obtain ⟨c, hc_mem, hc0⟩ := exists_deriv_eq_zero (by linarith [hz₁.2, hz₂.1, Real.pi_pos])
    (fun t ht => (differentiableAt_besselJReal
      (hz₁_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
    (hz₁0.trans hz₂0.symm)
  exact sInf_mem_Ioi_of_ne_zero_near (continuousOn_deriv_besselJReal_Ioi ν)
    (exists_deriv_besselJReal_ne_zero_Ioo ν) ⟨c, hz₁_pos.trans hc_mem.1, hc0⟩

/-- For all `ν : ℝ`, `0 < firstBesselDerivZero ν`. -/
theorem firstBesselDerivZero_pos (ν : ℝ) : 0 < firstBesselDerivZero ν :=
  (firstBesselDerivZero_mem ν).1

/-- For all `ν : ℝ`, `deriv (besselJReal ν)` vanishes at `firstBesselDerivZero ν`. -/
theorem deriv_besselJReal_firstBesselDerivZero (ν : ℝ) :
    deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 :=
  (firstBesselDerivZero_mem ν).2

/-- For `0 < ν`, `ν < firstBesselDerivZero ν < firstBesselZero ν` and
`deriv (besselJReal ν) (firstBesselDerivZero ν) = 0`. -/
theorem firstBesselDerivZero_spec {ν : ℝ} (hν : 0 < ν) :
    ν < firstBesselDerivZero ν ∧
      firstBesselDerivZero ν < firstBesselZero ν ∧
      deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 := by
  have hd0 : deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 :=
    deriv_besselJReal_firstBesselDerivZero ν
  have hlt_ν : ν < firstBesselDerivZero ν := by
    by_contra! hle
    have hpos := deriv_besselJReal_pos_of_Ioc ⟨firstBesselDerivZero_pos ν, hle⟩
    linarith
  have hνj : ν < firstBesselZero ν := firstBesselZero_gt ν
  have hd_pos : 0 < deriv (besselJReal ν) ν := deriv_besselJReal_pos_of_Ioc ⟨hν, le_rfl⟩
  have hd_neg : deriv (besselJReal ν) (firstBesselZero ν) < 0 :=
    deriv_besselJReal_firstBesselZero_neg (by linarith)
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hνj.le
    ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy.1)
    ⟨hd_neg.le, hd_pos.le⟩
  have hle := firstBesselDerivZero_le_of_zero (lt_of_lt_of_le hν hz_mem.1) hz0
  have hlt_j : firstBesselDerivZero ν < firstBesselZero ν := by
    refine lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => ?_
    rw [← heq, hd0] at hd_neg
    exact lt_irrefl 0 hd_neg
  exact ⟨hlt_ν, hlt_j, hd0⟩

/-- `j'_{0, 1} = j_{1, 1}` because `J_0'(x) = -J_1(x)` (excluding `x = 0` by definition of
`firstBesselDerivZero`). -/
theorem firstBesselDerivZero_zero_eq : firstBesselDerivZero 0 = firstBesselZero 1 := by
  unfold firstBesselDerivZero firstBesselZero
  congr 1
  ext x
  simp [deriv_besselJReal_zero]

/-- For all `ν : ℝ`, `ν < firstBesselDerivZero ν`. -/
theorem firstBesselDerivZero_gt (ν : ℝ) : ν < firstBesselDerivZero ν := by
  rcases le_or_gt ν 0 with hν | hν
  · exact hν.trans_lt (firstBesselDerivZero_pos ν)
  · exact (firstBesselDerivZero_spec hν).1

/-- For `0 < ν`, `firstBesselDerivZero ν < firstBesselZero ν`. -/
theorem firstBesselDerivZero_lt_firstBesselZero {ν : ℝ} (hν : 0 < ν) :
    firstBesselDerivZero ν < firstBesselZero ν :=
  (firstBesselDerivZero_spec hν).2.1

/-- For `0 < ν`, `deriv (besselJReal ν) x > 0` on `(0, firstBesselDerivZero ν)`. -/
theorem deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν)
    {x : ℝ} (hx : x ∈ Ioo 0 (firstBesselDerivZero ν)) : 0 < deriv (besselJReal ν) x := by
  by_cases hle : x ≤ ν
  · exact deriv_besselJReal_pos_of_Ioc ⟨hx.1, hle⟩
  · by_contra! hnonpos
    have hνx : ν < x := lt_of_not_ge hle
    have hνpos : 0 < deriv (besselJReal ν) ν := deriv_besselJReal_pos_of_Ioc ⟨hν, le_rfl⟩
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hνx.le
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun y hy => lt_of_lt_of_le hν hy.1)
      ⟨hnonpos, hνpos.le⟩
    have hle_sInf := firstBesselDerivZero_le_of_zero (lt_of_lt_of_le hν hz_mem.1) hz0
    linarith [hz_mem.2, hx.2]

/-- For `0 < ν`, `besselJReal ν` is strictly increasing on `[0, firstBesselDerivZero ν]`. -/
theorem strictMonoOn_besselJReal_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (besselJReal ν) (Icc 0 (firstBesselDerivZero ν)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (firstBesselDerivZero ν))
    ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1) ?_
  rw [interior_Icc]
  intro x hx
  exact deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero hν hx

/-- **First-zero interlacing**: `j_{ν, 1} < j_{ν + 1, 1}` for all `-1 < ν`. -/
theorem firstBesselZero_lt_succ {ν : ℝ} (hν : -1 < ν) :
    firstBesselZero ν < firstBesselZero (ν + 1) := by
  have hν1 : 0 < ν + 1 := by linarith
  let b : ℝ := firstBesselZero (ν + 1)
  have hb_pos : 0 < b := firstBesselZero_pos (ν + 1)
  let f : ℝ → ℝ := fun t => t ^ (ν + 1) * besselJReal (ν + 1) t
  have hf_cont : ContinuousOn f (Icc 0 b) :=
    ((Real.continuous_rpow_const hν1.le).continuousOn).mul
      ((continuousOn_besselJReal_Ici hν1.le).mono fun _ ht => ht.1)
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow hν1.ne']
  have hfb : f b = 0 := by
    simp only [f, b, besselJReal_firstBesselZero (ν + 1), mul_zero]
  have hf_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt f (t ^ (ν + 1) * besselJReal ν t) t := by
    intro t ht
    simpa [f, add_sub_cancel_right] using hasDerivAt_rpow_mul_besselJReal (ν + 1) ht.1
  obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero hb_pos hf_cont (hf0.trans hfb.symm) hf_deriv
  have hc_pow : c ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos hc_mem.1 (ν + 1)).ne'
  have hJc : besselJReal ν c = 0 := (mul_eq_zero.mp hc0).resolve_left hc_pow
  exact lt_of_le_of_lt (firstBesselZero_le_of_zero hc_mem.1 hJc) hc_mem.2

/-! ### Explicit rational enclosures for `j_{0, 1}`, `j_{1, 1}`, and `j'_{1, 1}` -/

private lemma besselJReal_two_pos_of_Ioc {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 2 x := by
  let u : ℝ := (x / 2) ^ 2
  have hu0 : 0 < u := sq_pos_of_pos (by linarith [hx.1])
  have hu_le : u ≤ (383 / 200 : ℝ) ^ 2 := by
    have : x / 2 ≤ 383 / 200 := by linarith [hx.2]
    exact sq_le_sq' (by linarith [hx.1]) this
  have hu_lt : u < 37 / 10 := lt_of_le_of_lt hu_le (by norm_num)
  have hcond : (x / 2) ^ 2 ≤ ((2 * 2 : ℕ) + 1 : ℝ) * ((2 : ℝ) + 1 + (2 * 2 : ℕ)) := by
    dsimp only [u] at hu_lt
    cast_linarith [hu_lt]
  have hlo := besselJReal_ge_sum_range_even hx.1.le 2 hcond 0
  rw [Nat.mul_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hlo
  have hsum_val : (((0 + (-1) ^ 0 * besselTerm 2 x 0 + (-1) ^ 1 * besselTerm 2 x 1) +
      (-1) ^ 2 * besselTerm 2 x 2) + (-1) ^ 3 * besselTerm 2 x 3) =
      1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, besselTerm_nat, Nat.factorial]
    dsimp only [u]
    ring
  have hpoly : 0 < 1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    have hu3 : u ^ 3 ≤ (37 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hu0.le hu_lt.le 3
    have hnum : (0 : ℝ) < 1 / 6 - (37 / 10 : ℝ) ^ 3 / 720 := by norm_num
    linarith [sq_nonneg (u - 4)]
  have hpos_pow : 0 < (x / 2) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith [hx.1]) 2
  rw [hsum_val] at hlo
  exact lt_of_lt_of_le (mul_pos hpos_pow hpoly) hlo

private lemma besselJReal_nat_gt_of_sum_even {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : c < (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ)))) :
    c < besselJReal ν x := by
  subst hk
  have hlo := besselJReal_ge_sum_range_even hx m hm 0
  simp only [Nat.mul_zero, add_zero, besselTerm_nat, Real.rpow_natCast] at hlo
  exact lt_of_lt_of_le hc hlo

private lemma besselJReal_nat_lt_of_sum_odd {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m + 1),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ))) < c) :
    besselJReal ν x < c := by
  subst hk
  have hhi := besselJReal_le_sum_range_odd hx m hm 0
  simp only [Nat.mul_zero, zero_add, besselTerm_nat, Real.rpow_natCast] at hhi
  exact lt_of_le_of_lt hhi hc

private lemma besselJReal_zero_at_240_pos : 0 < besselJReal 0 (240 / 100) := by
  refine besselJReal_nat_gt_of_sum_even 0 (by norm_num) (240 / 100) (by norm_num) 3 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_zero_at_241_neg : besselJReal 0 (241 / 100) < 0 := by
  refine besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (241 / 100) (by norm_num) 2 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_at_383_pos : 0 < besselJReal 1 (383 / 100) := by
  refine besselJReal_nat_gt_of_sum_even 1 (by norm_num) (383 / 100) (by norm_num) 4 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_at_384_neg : besselJReal 1 (384 / 100) < 0 := by
  refine besselJReal_nat_lt_of_sum_odd 1 (by norm_num) (384 / 100) (by norm_num) 3 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma besselJReal_one_pos_of_Ioc_383 {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 1 x := by
  have hant : AntitoneOn (fun t : ℝ => t ^ (-1 : ℝ) * besselJReal 1 t) (Ioc 0 (383 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (383 / 100)) ?_ ?_ ?_
    · exact fun t ht =>
        (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun t ht =>
        (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      rw [(hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).deriv, show (1 : ℝ) + 1 = 2 by norm_num]
      have ht_pos : 0 < t ^ (-1 : ℝ) := Real.rpow_pos_of_pos ht.1 (-1)
      have hJ2 : 0 < besselJReal 2 t := besselJReal_two_pos_of_Ioc ⟨ht.1, ht.2.le⟩
      nlinarith
  have hle := hant hx ⟨by norm_num, le_rfl⟩ hx.2
  have h383 : 0 < (383 / 100 : ℝ) ^ (-1 : ℝ) * besselJReal 1 (383 / 100) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) (-1)) besselJReal_one_at_383_pos
  have hx_pow : 0 < x ^ (-1 : ℝ) := Real.rpow_pos_of_pos hx.1 (-1)
  exact (mul_pos_iff_of_pos_left hx_pow).mp (lt_of_lt_of_le h383 hle)

private lemma firstBesselZero_lt_of_sign_change {ν a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (hJa : 0 < besselJReal ν a) (hJb : besselJReal ν b < 0) : firstBesselZero ν < b := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hab
    (fun _ ht =>
      (differentiableAt_besselJReal (lt_of_lt_of_le ha0 ht.1)).continuousAt.continuousWithinAt)
    ⟨hJb.le, hJa.le⟩
  have hle := firstBesselZero_le_of_zero (lt_of_lt_of_le ha0 hz_mem.1) hz0
  refine lt_of_le_of_ne (hle.trans hz_mem.2) fun _ => ?_
  have hz_eq : z = b := by linarith [hz_mem.2]
  rw [hz_eq] at hz0
  linarith

/-- `383 / 100 < firstBesselZero 1`. -/
theorem firstBesselZero_one_gt : (383 / 100 : ℝ) < firstBesselZero 1 := by
  by_contra! hle
  have hpos := besselJReal_one_pos_of_Ioc_383 ⟨firstBesselZero_pos 1, hle⟩
  rw [besselJReal_firstBesselZero 1] at hpos
  exact lt_irrefl 0 hpos

/-- `firstBesselZero 1 < 384 / 100`. -/
theorem firstBesselZero_one_lt : firstBesselZero 1 < 384 / 100 :=
  firstBesselZero_lt_of_sign_change (by norm_num) (by norm_num)
    besselJReal_one_at_383_pos besselJReal_one_at_384_neg

/-- `240 / 100 < firstBesselZero 0`. -/
theorem firstBesselZero_zero_gt : (240 / 100 : ℝ) < firstBesselZero 0 := by
  have hant : AntitoneOn (besselJReal 0) (Icc 0 (240 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (240 / 100))
      ((continuousOn_besselJReal_Ici le_rfl).mono fun _ ht => ht.1) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (differentiableAt_besselJReal ht.1).differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [deriv_besselJReal_zero]
      exact neg_nonpos.mpr (besselJReal_one_pos_of_Ioc_383 ⟨ht.1, by linarith [ht.2]⟩).le
  have hpos : ∀ x ∈ Ioc 0 (240 / 100), 0 < besselJReal 0 x := fun x hx =>
    lt_of_lt_of_le besselJReal_zero_at_240_pos (hant ⟨hx.1.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2)
  by_contra! hle
  have h0 := hpos (firstBesselZero 0) ⟨firstBesselZero_pos 0, hle⟩
  rw [besselJReal_firstBesselZero 0] at h0
  exact lt_irrefl 0 h0

/-- `firstBesselZero 0 < 241 / 100`. -/
theorem firstBesselZero_zero_lt : firstBesselZero 0 < 241 / 100 :=
  firstBesselZero_lt_of_sign_change (by norm_num) (by norm_num)
    besselJReal_zero_at_240_pos besselJReal_zero_at_241_neg

private lemma deriv_besselJReal_one_at_184_pos : 0 < deriv (besselJReal 1) (184 / 100) := by
  have h0_val : (316 / 1000 : ℝ) < besselJReal 0 (184 / 100) := by
    refine besselJReal_nat_gt_of_sum_even 0 (by norm_num) (184 / 100) (by norm_num) 3
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2_val : besselJReal 2 (184 / 100) < (316 / 1000 : ℝ) := by
    refine besselJReal_nat_lt_of_sum_odd 2 (by norm_num) (184 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 184 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

private lemma deriv_besselJReal_one_at_185_neg : deriv (besselJReal 1) (185 / 100) < 0 := by
  have h0_val : besselJReal 0 (185 / 100) < (315 / 1000 : ℝ) := by
    refine besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2_val : (315 / 1000 : ℝ) < besselJReal 2 (185 / 100) := by
    refine besselJReal_nat_gt_of_sum_even 2 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 185 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

/-- `184 / 100 < firstBesselDerivZero 1`. -/
theorem firstBesselDerivZero_one_gt : (184 / 100 : ℝ) < firstBesselDerivZero 1 := by
  have hant : AntitoneOn (fun y : ℝ => y * deriv (besselJReal 1) y) (Icc 1 (184 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (184 / 100)) ?_ ?_ ?_
    · exact continuousOn_id.mul
        ((continuousOn_deriv_besselJReal_Ioi 1).mono fun y hy => lt_of_lt_of_le one_pos hy.1)
    · rw [interior_Icc]
      exact fun y hy => (hasDerivAt_mul_deriv_besselJReal
        (lt_trans one_pos hy.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hasDerivAt_mul_deriv_besselJReal (lt_trans one_pos hy.1)).deriv]
      have hy0 : 0 < y := lt_trans one_pos hy.1
      have hJ1 : 0 < besselJReal 1 y :=
        besselJReal_one_pos_of_Ioc_383 ⟨hy0, by linarith [hy.2]⟩
      have hnum : (1 : ℝ) ^ 2 - y ^ 2 ≤ 0 := by nlinarith [hy.1]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hy0.le) hJ1.le
  have hpos_all : ∀ x ∈ Ioc 0 (184 / 100), 0 < deriv (besselJReal 1) x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact deriv_besselJReal_pos_of_Ioc ⟨hx.1, hx1⟩
    · have hx1_le : 1 ≤ x := (lt_of_not_ge hx1).le
      have hle := hant ⟨hx1_le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have h184 : 0 < (184 / 100 : ℝ) * deriv (besselJReal 1) (184 / 100) :=
        mul_pos (by norm_num) deriv_besselJReal_one_at_184_pos
      exact (mul_pos_iff_of_pos_left hx.1).mp (lt_of_lt_of_le h184 hle)
  by_contra! hle
  have hpos := hpos_all (firstBesselDerivZero 1)
    ⟨lt_trans one_pos (firstBesselDerivZero_gt 1), hle⟩
  rw [deriv_besselJReal_firstBesselDerivZero 1] at hpos
  exact lt_irrefl 0 hpos

/-- `firstBesselDerivZero 1 < 185 / 100`. -/
theorem firstBesselDerivZero_one_lt : firstBesselDerivZero 1 < 185 / 100 := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (by norm_num : (184 / 100 : ℝ) ≤ 185 / 100)
    ((continuousOn_deriv_besselJReal_Ioi 1).mono fun _ ht =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 184 / 100) ht.1)
    ⟨deriv_besselJReal_one_at_185_neg.le, deriv_besselJReal_one_at_184_pos.le⟩
  have hle := firstBesselDerivZero_le_of_zero
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 184 / 100) hz_mem.1) hz0
  refine lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => ?_
  have hz_eq : z = 185 / 100 := by linarith [hz_mem.2]
  rw [hz_eq] at hz0
  linarith [deriv_besselJReal_one_at_185_neg]

end Cslib.ForMathlib.Bessel
