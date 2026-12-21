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
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact (hnum.div (hnum.sub_const (ν ^ 2)) hden).congr_deriv (by ring)

/-- Derivative of `soninEnergy ν` at `x > |ν|`. -/
theorem hasDerivAt_soninEnergy {ν x : ℝ} (hx : |ν| < x) :
    HasDerivAt (soninEnergy ν)
      (-(2 * x ^ 3 / (x ^ 2 - ν ^ 2) ^ 2 * deriv (besselJReal ν) x ^ 2)) x := by
  have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) hx
  have hden : x ^ 2 - ν ^ 2 ≠ 0 := by nlinarith [sq_abs ν, abs_nonneg ν]
  have h1 := (hasDerivAt_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt.fun_pow 2
  have h2 := (hasDerivAt_deriv_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt.fun_pow 2
  refine (h1.fun_add ((hasDerivAt_soninEnergy_coeff ν hx).fun_mul h2)).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hx0]
  push_cast
  field_simp [hden, hx0.ne']
  ring

/-- Sonin energy is antitone on `(|ν|, ∞)` for every `ν : ℝ`. -/
theorem antitoneOn_soninEnergy_Ioi_abs (ν : ℝ) : AntitoneOn (soninEnergy ν) (Ioi |ν|) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi |ν|)
    (fun _ hx => (hasDerivAt_soninEnergy hx).continuousAt.continuousWithinAt)
    (fun _ hx =>
      (hasDerivAt_soninEnergy (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => ?_
  have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg ν) (interior_subset hx)
  rw [(hasDerivAt_soninEnergy (interior_subset hx)).deriv]
  exact neg_nonpos.mpr (by positivity)

private lemma besselJReal_sq_add_deriv_sq_pos_of_le {ν a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpos : 0 < besselJReal ν a ^ 2 + deriv (besselJReal ν) a ^ 2) :
    0 < besselJReal ν b ^ 2 + deriv (besselJReal ν) b ^ 2 := by
  let C : ℝ := ν ^ 2 / a ^ 2 + 2 / a
  let E : ℝ → ℝ := fun t => Real.exp (C * t) * (besselJReal ν t ^ 2 + deriv (besselJReal ν) t ^ 2)
  have hderiv (x : ℝ) (hax : a ≤ x) : HasDerivAt E (Real.exp (C * x) *
      (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
        2 * besselJReal ν x * deriv (besselJReal ν) x +
        2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x)) x :=
    let hx0 := ha.trans_le hax
    ((((hasDerivAt_id' x).const_mul C).exp).fun_mul
      (((hasDerivAt_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt.fun_pow 2).fun_add
        ((hasDerivAt_deriv_besselJReal (ν := ν) hx0).differentiableAt.hasDerivAt.fun_pow 2)))
      |>.congr_deriv (by push_cast; ring)
  have hmono : MonotoneOn E (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
    fun x hx => by
      have hax : a ≤ x := (interior_subset hx).1
      have hx0 : 0 < x := ha.trans_le hax
      rw [(hderiv x hax).deriv]
      refine mul_nonneg (Real.exp_pos _).le (nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hx0))
      have hnum : x ^ 2 * (C * (besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2) +
            2 * besselJReal ν x * deriv (besselJReal ν) x +
            2 * deriv (besselJReal ν) x * deriv (deriv (besselJReal ν)) x) =
          (C * x ^ 2 - ν ^ 2) * besselJReal ν x ^ 2 +
            (C * x ^ 2 - ν ^ 2 - 2 * x) * deriv (besselJReal ν) x ^ 2 +
            ν ^ 2 * (besselJReal ν x + deriv (besselJReal ν) x) ^ 2 := by
        linear_combination 2 * deriv (besselJReal ν) x * besselODE ν hx0
      have hC : ν ^ 2 + 2 * x ≤ C * x ^ 2 := by
        rw [show C * x ^ 2 = ν ^ 2 * (x / a) ^ 2 + 2 * x * (x / a) by dsimp [C]; field_simp]
        have hxa : 1 ≤ x / a := (one_le_div ha).mpr hax
        nlinarith [sq_nonneg ν, mul_nonneg (sq_nonneg ν) (show 0 ≤ (x / a) ^ 2 - 1 by nlinarith)]
      rw [hnum]
      nlinarith [sq_nonneg (besselJReal ν x), sq_nonneg (deriv (besselJReal ν) x),
        sq_nonneg (besselJReal ν x + deriv (besselJReal ν) x), sq_nonneg ν]
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (C * b))).mp
    (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))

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
  have hden : 0 < (k ! : ℝ) * Real.Gamma (ν + 1 + k) := by positivity
  rw [show ((x / 2) ^ 2) ^ (k + 1) / (((k + 1)! : ℝ) * Real.Gamma (ν + 1 + (k + 1 : ℕ))) =
      ((x / 2) ^ 2 / (((k : ℝ) + 1) * (ν + 1 + k))) *
        (((x / 2) ^ 2) ^ k / ((k ! : ℝ) * Real.Gamma (ν + 1 + k))) by
    rw [show ν + 1 + ((k + 1 : ℕ) : ℝ) = (ν + 1 + k) + 1 by push_cast; ring,
      Real.Gamma_add_one hk_pos.ne', Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hden.ne', show (k : ℝ) + 1 ≠ 0 by positivity, hk_pos.ne']]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hk)

private lemma antitone_besselTerm_shift {ν x : ℝ} (h : 0 < x ∨ ν = 0) (N : ℕ)
    (hN : (x / 2) ^ 2 ≤ (N + 1 : ℝ) * (ν + 1 + N)) :
    Antitone fun k : ℕ => besselTerm ν x (k + N) := by
  have hN_pos : 0 < ν + 1 + N := h.elim (fun _ => by
      nlinarith [(show 0 < (x / 2) ^ 2 by positivity), (show (0 : ℝ) < (N + 1 : ℝ) by positivity)])
    (fun h => by subst h; positivity)
  refine antitone_nat_of_succ_le fun k => ?_
  rw [show k + 1 + N = (k + N) + 1 by omega]
  have h2 : ν + 1 + N ≤ ν + 1 + (k + N : ℕ) := by cast_linarith
  exact besselTerm_succ_le (k + N) (lt_of_lt_of_le hN_pos h2)
    (hN.trans (mul_le_mul (by cast_linarith) h2 hN_pos.le (by positivity)))

private lemma besselJReal_tsum_split {ν x : ℝ} (m : ℕ) (hx : 0 ≤ x) :
    besselJReal ν x = (x / 2) ^ ν *
      ((∑ i ∈ Finset.range (2 * m), (-1) ^ i * besselTerm ν x i) +
        ∑' k : ℕ, (-1) ^ k * besselTerm ν x (k + 2 * m)) := by
  have hsum : Summable fun n : ℕ => (-1) ^ n * besselTerm ν x n :=
    (summable_besselJReal_series ν x).congr fun _ => by simp only [besselTerm, mul_div_assoc']
  rw [besselJReal_eq_tsum hx, show (∑' n : ℕ, (-1) ^ n * ((x / 2) ^ 2) ^ n /
      (n ! * Real.Gamma (ν + 1 + n))) = ∑' n : ℕ, (-1) ^ n * besselTerm ν x n from
      tsum_congr fun _ => by simp only [besselTerm, mul_div_assoc'],
    ← hsum.sum_add_tsum_nat_add (2 * m)]
  exact congrArg (fun t => (x / 2) ^ ν * (_ + t)) <| tsum_congr fun _ => by
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma besselShift_hasSum (ν x : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ => (-1) ^ j * besselTerm ν x (j + 2 * m))
      (∑' j : ℕ, (-1) ^ j * besselTerm ν x (j + 2 * m)) :=
  (((summable_besselJReal_series ν x).comp_injective
    (add_left_injective (2 * m))).congr fun _ => by
      simp only [Function.comp_apply, besselTerm, mul_div_assoc', pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]).hasSum

private lemma besselJReal_shift_sum_eq (ν x : ℝ) (m l : ℕ) :
    ∑ i ∈ Finset.range l, (-1) ^ (2 * m + i) * besselTerm ν x (2 * m + i) =
      ∑ i ∈ Finset.range l, (-1) ^ i * besselTerm ν x (i + 2 * m) :=
  Finset.sum_congr rfl fun _ _ => by rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, add_comm]

/-- Alternating series lower bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_ge_sum_range_even {ν x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + 2 * k), (-1) ^ i * besselTerm ν x i ≤
      besselJReal ν x := by
  by_cases h0 : x = 0 ∧ ν ≠ 0
  · simp [h0.1, h0.2, Real.zero_rpow h0.2]
  · rw [besselJReal_tsum_split m hx, Finset.sum_range_add, besselJReal_shift_sum_eq]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((antitone_besselTerm_shift ((eq_or_lt_of_le hx).elim (fun _ => Or.inr (by tauto)) Or.inl)
        (2 * m) hm).alternating_series_le_tendsto (besselShift_hasSum ν x m).tendsto_sum_nat k))
      (Real.rpow_nonneg (by positivity) ν)

/-- Alternating series upper bound for `besselJReal ν x` starting from index `2 * m`. -/
lemma besselJReal_le_sum_range_odd {ν x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * (ν + 1 + (2 * m : ℕ))) (k : ℕ) :
    besselJReal ν x ≤
      (x / 2) ^ ν * ∑ i ∈ Finset.range (2 * m + (2 * k + 1)), (-1) ^ i * besselTerm ν x i := by
  by_cases h0 : x = 0 ∧ ν ≠ 0
  · simp [h0.1, h0.2, Real.zero_rpow h0.2]
  · rw [besselJReal_tsum_split m hx, Finset.sum_range_add, besselJReal_shift_sum_eq]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((antitone_besselTerm_shift ((eq_or_lt_of_le hx).elim (fun _ => Or.inr (by tauto)) Or.inl)
        (2 * m) hm).tendsto_le_alternating_series (besselShift_hasSum ν x m).tendsto_sum_nat k))
      (Real.rpow_nonneg (by positivity) ν)

/-- Explicit form of `besselTerm` at natural-number order `k : ℕ`. -/
lemma besselTerm_nat (k : ℕ) (x : ℝ) (n : ℕ) :
    besselTerm (k : ℝ) x n = ((x / 2) ^ 2) ^ n / ((n ! : ℝ) * ((k + n)! : ℝ)) := by
  unfold besselTerm
  rw [show (k : ℝ) + 1 + n = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

private lemma besselJReal_ge_sub_sq {ν x : ℝ} (hx0 : 0 < x) (hx : (x / 2) ^ 2 ≤ ν + 1) :
    (x / 2) ^ ν * ((ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1))) ≤
      besselJReal ν x := by
  have hν1 : 0 < ν + 1 := lt_of_lt_of_le (by positivity) hx
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos hν1
  have hlo := besselJReal_ge_sum_range_even hx0.le 0 (by simpa using hx) 1
  rw [Nat.mul_zero, zero_add, Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_one] at hlo
  refine le_trans (le_of_eq ?_) hlo
  simp only [besselTerm, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, Real.Gamma_add_one hν1.ne']
  field_simp [hg.ne']
  ring

private lemma besselJReal_pos_of_Ioc_zero_one {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < besselJReal ν x := by
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsq : (x / 2) ^ 2 < ν + 1 := by nlinarith [hx.1, hx.2, hν]
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith [hx.1]) ν
  exact lt_of_lt_of_le (by positivity) (besselJReal_ge_sub_sq hx.1 hsq.le)

private noncomputable def besselRegFactor (ν x : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((x : ℂ) / 2) ^ 2)).re

private lemma contAt_besselReg (ν : ℝ) : ContinuousAt (besselRegFactor ν) 0 :=
  (Complex.continuous_re.comp <|
    Complex.analyticOnNhd_regularizedHGFun_zero.continuousOn.comp_continuous
      (by fun_prop) fun _ => mem_univ _).continuousAt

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
  · have h0 : besselRegFactor ν 0 ≠ 0 := besselRegFactor_zero ν ▸
      inv_ne_zero (Real.Gamma_ne_zero fun m hm => hneg ⟨m + 1, by push_cast; linarith⟩)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((contAt_besselReg ν).eventually_ne h0)
    refine ⟨δ, hδ0, fun t ht => ?_⟩
    rw [besselJReal_eq_re_regularizedHGFun ht.1.le]
    exact mul_ne_zero (Real.rpow_pos_of_pos (by linarith [ht.1]) ν).ne'
      (hδ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2))

/-- For all `ν : ℝ` and `0 < x`, `J_ν(x)` and `J_ν'(x)` never vanish simultaneously. -/
theorem besselJReal_sq_add_deriv_sq_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < besselJReal ν x ^ 2 + deriv (besselJReal ν) x ^ 2 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_besselJReal_ne_zero_Ioo ν
  let a : ℝ := min x (δ / 2)
  have hJa := hδ a ⟨lt_min hx (half_pos hδ0), (min_le_right _ _).trans_lt (half_lt_self hδ0)⟩
  exact besselJReal_sq_add_deriv_sq_pos_of_le (lt_min hx (half_pos hδ0)) (min_le_left _ _)
    (by nlinarith [sq_pos_iff.mpr hJa, sq_nonneg (deriv (besselJReal ν) a)])

private lemma deriv_besselJReal_pos_of_small {ν x : ℝ}
    (hx1 : 0 < x) (hx2 : x ≤ min 1 ν) : 0 < deriv (besselJReal ν) x := by
  obtain ⟨hx_le_1, hx_le_ν⟩ := le_min_iff.mp hx2
  have hν : 0 < ν := hx1.trans_le hx_le_ν
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hJlo := mul_le_mul_of_nonneg_left (besselJReal_ge_sub_sq (ν := ν) hx1 (by nlinarith)) hν.le
  have hJhi := mul_le_mul_of_nonneg_left
    (besselJReal_le_sum_range_odd (ν := ν + 1) hx1.le 0 (by nlinarith) 0) hx1.le
  simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, besselTerm, pow_zero, one_mul,
    Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
    Real.Gamma_add_one (by positivity : ν + 1 ≠ 0),
    Real.rpow_add (by linarith : 0 < x / 2), Real.rpow_one] at hJhi
  have hpow : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) ν
  have hpos : 0 < (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
      (4 * (ν + 1) * Real.Gamma (ν + 1)) :=
    div_pos (mul_pos hpow (by nlinarith [show x ^ 2 ≤ ν by nlinarith])) (by positivity)
  have hdiff : (x / 2) ^ ν * (4 * ν * (ν + 1) - (ν + 2) * x ^ 2) /
      (4 * (ν + 1) * Real.Gamma (ν + 1)) =
      ν * ((x / 2) ^ ν * ((ν + 1 - (x / 2) ^ 2) / ((ν + 1) * Real.Gamma (ν + 1)))) -
      x * ((x / 2) ^ ν * (x / 2) * (1 / ((ν + 1) * Real.Gamma (ν + 1)))) := by
    field_simp [hg.ne']
    ring
  exact (mul_pos_iff_of_pos_left hx1).mp (by linarith [mul_deriv_besselJReal_eq_add_one ν hx1])

private lemma hasDerivAt_mul_deriv_J {ν y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => t * deriv (besselJReal ν) t)
      ((ν ^ 2 - y ^ 2) / y * besselJReal ν y) y := by
  refine ((hasDerivAt_id' y).fun_mul
    (hasDerivAt_deriv_besselJReal (ν := ν) hy).differentiableAt.hasDerivAt).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hy]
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
      ((continuousOn_deriv_besselJReal_Ioi ν).mono (fun _ (hy : _ ∈ Icc δ ν) => hδ0.trans_le hy.1))
      isClosed_Icc isClosed_Iic).csInf_mem ⟨x, ⟨(lt_of_not_ge hle).le, hx.2⟩, hnonpos⟩ hbdd
    set c : ℝ := sInf S
    have hδ_pos := deriv_besselJReal_pos_of_small hδ0 le_rfl
    have hδc : δ < c := lt_of_le_of_ne hc_mem.1.1 fun heq => hδ_pos.not_ge (heq ▸ hc_mem.2)
    have hJm : MonotoneOn (besselJReal ν) (Icc δ c) := monotoneOn_of_deriv_nonneg (convex_Icc δ c)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ hy => (hδ0.trans_le hy.1).le)
      (fun _ hy =>
        (differentiableAt_besselJReal (hδ0.trans_le (interior_subset hy).1)).differentiableWithinAt)
      fun _ hy => by
        rw [interior_Icc] at hy
        exact le_of_not_gt fun hneg =>
          (csInf_le hbdd ⟨⟨hy.1.le, hy.2.le.trans hc_mem.1.2⟩, hneg.le⟩).not_gt hy.2
    have hD {y : ℝ} (hy : δ ≤ y) := hasDerivAt_mul_deriv_J (ν := ν) (hδ0.trans_le hy)
    have hJδ := (besselJReal_pos_of_Ioc_zero_one hν.le ⟨hδ0, min_le_left _ _⟩).le
    have hg_mono : MonotoneOn (fun y => y * deriv (besselJReal ν) y) (Icc δ c) :=
      monotoneOn_of_deriv_nonneg (convex_Icc δ c)
        (fun _ hy => (hD hy.1).continuousAt.continuousWithinAt)
        (fun _ hy => (hD (interior_subset hy).1).differentiableAt.differentiableWithinAt)
        fun y hy => by
          have hy' := interior_subset hy
          have hy0 : 0 < y := hδ0.trans_le hy'.1
          rw [(hD hy'.1).deriv]
          exact mul_nonneg (div_nonneg (by nlinarith [hy'.2.trans hc_mem.1.2]) hy0.le)
            (hJδ.trans (hJm ⟨le_rfl, hδc.le⟩ hy' hy'.1))
    nlinarith [hg_mono ⟨le_rfl, hδc.le⟩ ⟨hδc.le, le_rfl⟩ hδc.le, mul_pos hδ0 hδ_pos,
      show deriv (besselJReal ν) c ≤ 0 from hc_mem.2, hδ0.trans hδc]

private lemma besselJReal_pos_of_Ioc {ν x : ℝ} (hx : x ∈ Ioc 0 ν) :
    0 < besselJReal ν x := by
  have hν : 0 < ν := hx.1.trans_le hx.2
  have hmono : StrictMonoOn (besselJReal ν) (Icc 0 ν) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 ν)
      ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1)
      fun _ hy => by
        rw [interior_Icc] at hy
        exact deriv_besselJReal_pos_of_Ioc ⟨hy.1, hy.2.le⟩
  simpa [besselJReal_zero, hν.ne'] using hmono ⟨le_rfl, hν.le⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-! ### Sturm comparison and existence of the first positive zero -/

private lemma hasDerivAt_sqrt_mul_J (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJReal ν t)
      ((2 * Real.sqrt x)⁻¹ * besselJReal ν x + Real.sqrt x * deriv (besselJReal ν) x) x :=
  ((Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)).fun_mul
    (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_sqrt_mul_besselJReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun t => Real.sqrt t * besselJReal ν t))
      (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * besselJReal ν x)) x := by
  have hinv := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).fun_inv
    (by positivity : 2 * Real.sqrt x ≠ 0)
  have hg := (hinv.fun_mul (hasDerivAt_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt).fun_add
    (((Real.hasDerivAt_sqrt hx.ne').congr_deriv (one_div _)).fun_mul
      (hasDerivAt_deriv_besselJReal (ν := ν) hx).differentiableAt.hasDerivAt)
  refine (hg.congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono fun _ ht => (hasDerivAt_sqrt_mul_J ν ht).deriv)).congr_deriv ?_
  rw [deriv_deriv_besselJReal_eq ν hx]
  field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']
  rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, Real.sq_sqrt hx.le]
  ring

private lemma exists_besselJReal_zero_in_Icc (ν : ℝ) {X : ℝ} (hX : 2 * |ν| + 1 ≤ X) :
    ∃ z ∈ Icc X (X + 2 * Real.pi), besselJReal ν z = 0 := by
  have hX0 : 0 < X := by linarith [abs_nonneg ν]
  have hpi := Real.pi_pos
  let u : ℝ → ℝ := fun t => Real.sqrt t * besselJReal ν t
  let W : ℝ → ℝ := fun t =>
    deriv u t * Real.sin ((t - X) / 2) - u t * ((1 / 2 : ℝ) * Real.cos ((t - X) / 2))
  have hW (t : ℝ) (ht : X ≤ t) : HasDerivAt W
      (-((3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4) / t ^ 2 * u t * Real.sin ((t - X) / 2))) t := by
    have ht0 : 0 < t := by linarith
    have hlin := ((hasDerivAt_id' t).sub_const X).div_const 2
    refine (((hasDerivAt_deriv_sqrt_mul_besselJReal ν ht0).fun_mul hlin.sin).fun_sub
      ((hasDerivAt_sqrt_mul_J ν ht0).differentiableAt.hasDerivAt.fun_mul
        (hlin.cos.const_mul (1 / 2 : ℝ)))).congr_deriv ?_
    field_simp [ht0.ne']
    ring
  by_contra! hne
  have ⟨s, hs_ne, hsX⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 < s * u X :=
    (lt_or_gt_of_ne (mul_ne_zero (Real.sqrt_pos.mpr hX0).ne' (hne X ⟨le_rfl, by linarith⟩))).elim
      (fun h => ⟨-1, by norm_num, by linarith⟩) fun h => ⟨1, one_ne_zero, by linarith⟩
  have hsu : ∀ t ∈ Icc X (X + 2 * Real.pi), 0 < s * u t := fun t ht => by
    by_contra! ht_le
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.1
      ((continuousOn_const.mul fun _ hy =>
        (hasDerivAt_sqrt_mul_J ν (by linarith [hy.1])).continuousAt.continuousWithinAt).mono
        (Icc_subset_Icc le_rfl ht.2)) ⟨ht_le, hsX.le⟩
    exact hne z ⟨hz.1, hz.2.trans ht.2⟩ <|
      (mul_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hs_ne)).resolve_left
        (Real.sqrt_pos.mpr (by linarith [hz.1])).ne'
  have hWs (t : ℝ) (ht : X ≤ t) := (hW t ht).const_mul s
  have hant : AntitoneOn (fun t => s * W t) (Icc X (X + 2 * Real.pi)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc X (X + 2 * Real.pi))
      (fun t ht => (hWs t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hWs t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        have hn : 0 ≤ 3 / 4 * t ^ 2 - ν ^ 2 + 1 / 4 := by nlinarith [sq_abs ν, abs_nonneg ν, ht'.1]
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := (t - X) / 2)
          (by linarith [ht'.1]) (by linarith [ht'.2])
        rw [(hWs t ht'.1).deriv, mul_neg, neg_nonpos, ← mul_assoc, mul_left_comm s, mul_assoc]
        exact mul_nonneg (div_nonneg hn (sq_nonneg t)) (mul_nonneg (hsu t ht').le hsin)
  have hle := hant ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [W, sub_self, zero_div, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_sub,
    add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_pi,
    Real.cos_pi, mul_neg, sub_neg_eq_add] at hle
  linarith [hsu _ ⟨by linarith, le_rfl⟩]

/-- Every `besselJReal ν` has a positive zero. -/
theorem exists_besselJReal_zero (ν : ℝ) : ∃ x > 0, besselJReal ν x = 0 :=
  let ⟨z, hz, hz0⟩ := exists_besselJReal_zero_in_Icc ν le_rfl
  ⟨z, by linarith [hz.1, abs_nonneg ν], hz0⟩

/-! ### First positive zeros and first-zero interlacing -/

private lemma sInf_mem_Ioi_of_ne_zero_near {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    (hf_near : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, f t ≠ 0) (hf_ex : ∃ x > 0, f x = 0) :
    0 < sInf {x : ℝ | 0 < x ∧ f x = 0} ∧ f (sInf {x : ℝ | 0 < x ∧ f x = 0}) = 0 := by
  obtain ⟨δ, hδ0, hδ⟩ := hf_near
  have hS_eq : {x : ℝ | 0 < x ∧ f x = 0} = Ici δ ∩ f ⁻¹' {0} := by
    ext x
    exact ⟨fun ⟨hx0, hzx⟩ => ⟨not_lt.mp fun hlt => hδ x ⟨hx0, hlt⟩ hzx, hzx⟩,
      fun ⟨hxδ, hzx⟩ => ⟨hδ0.trans_le hxδ, hzx⟩⟩
  have hS_closed : IsClosed {x : ℝ | 0 < x ∧ f x = 0} := hS_eq ▸
    (hf_cont.mono fun _ ht => hδ0.trans_le ht).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton
  exact hS_closed.csInf_mem hf_ex ⟨0, fun _ hx => hx.1.le⟩

private lemma sInf_zero_lt_of_sign_change {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Ioi 0))
    (ha0 : 0 < a) (hab : a ≤ b) (hfa : 0 < f a) (hfb : f b < 0) :
    sInf {x : ℝ | 0 < x ∧ f x = 0} < b := by
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hab
    (hf.mono fun _ ht => ha0.trans_le ht.1) ⟨hfb.le, hfa.le⟩
  have hle : sInf {x : ℝ | 0 < x ∧ f x = 0} ≤ z :=
    csInf_le ⟨0, fun _ hy => hy.1.le⟩ ⟨ha0.trans_le hz_mem.1, hz0⟩
  exact lt_of_le_of_ne (hle.trans hz_mem.2) fun heq => by
    have : z = b := le_antisymm hz_mem.2 (heq ▸ hle)
    linarith [this ▸ hz0]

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
    1 < firstBesselZero ν ∧ besselJReal ν (firstBesselZero ν) = 0 :=
  ⟨not_le.mp fun hle => (besselJReal_pos_of_Ioc_zero_one hν ⟨firstBesselZero_pos ν, hle⟩).ne'
    (besselJReal_firstBesselZero ν), besselJReal_firstBesselZero ν⟩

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
  have hhalf : (a / 2) ^ 2 < ν + 1 := by
    linarith [(pow_le_pow_left₀ ha0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hν1.le)]
  have hJa : 0 < besselJReal ν a := lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos (by linarith) ν)
      (div_pos (by linarith) (mul_pos hν1 (Real.Gamma_pos_of_pos hν1))))
    (besselJReal_ge_sub_sq ha0 hhalf.le)
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (min_le_left x _)
    (fun _ ht => (differentiableAt_besselJReal (ha0.trans_le ht.1)).continuousAt.continuousWithinAt)
    ⟨hnonpos, hJa.le⟩
  linarith [firstBesselZero_le_of_zero (ha0.trans_le hz_mem.1) hz0, hz_mem.2, hx.2]

/-- For all `ν : ℝ`, `ν < firstBesselZero ν`. -/
theorem firstBesselZero_gt (ν : ℝ) : ν < firstBesselZero ν :=
  (le_or_gt ν 0).elim (fun hν => hν.trans_lt (firstBesselZero_pos ν)) fun _ =>
    not_le.mp fun hle => (besselJReal_pos_of_Ioc ⟨firstBesselZero_pos ν, hle⟩).ne'
      (besselJReal_firstBesselZero ν)

/-- For `-1 < ν`, `deriv (besselJReal ν) (firstBesselZero ν) < 0`. -/
theorem deriv_besselJReal_firstBesselZero_neg {ν : ℝ} (hν : -1 < ν) :
    deriv (besselJReal ν) (firstBesselZero ν) < 0 := by
  have hj0 : 0 < firstBesselZero ν := firstBesselZero_pos ν
  have hle : deriv (besselJReal ν) (firstBesselZero ν) ≤ 0 := le_of_tendsto
    (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((hasDerivAt_besselJReal (ν := ν) hj0).differentiableAt.hasDerivAt)).1 <| by
    filter_upwards [Ioo_mem_nhdsLT hj0] with t ht
    rw [slope_def_field, besselJReal_firstBesselZero ν, sub_zero]
    exact (div_neg_of_pos_of_neg (besselJReal_pos_of_Ioo_firstBesselZero hν ht) (sub_neg.2 ht.2)).le
  exact lt_of_le_of_ne hle fun heq => by
    have hW := besselJReal_sq_add_deriv_sq_pos ν hj0
    simp [besselJReal_firstBesselZero ν, heq] at hW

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
      rw [show besselJReal (-(n : ℝ)) = fun s => (-1 : ℝ) ^ (n : ℤ) * besselJReal n s from
          funext fun s => by simpa using besselJReal_neg_int (n : ℤ) s,
        deriv_const_mul _ (differentiableAt_besselJReal ht.1)]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num))
        (deriv_besselJReal_pos_of_Ioc ⟨ht.1, ht.2.le.trans (by exact_mod_cast hn)⟩).ne'
    · let h : ℝ → ℝ := fun t => ν * besselRegFactor ν t - t ^ 2 / 2 * besselRegFactor (ν + 1) t
      have h0 : h 0 ≠ 0 := by
        simp only [h, zero_pow two_ne_zero, zero_div, zero_mul, sub_zero, besselRegFactor_zero]
        exact mul_ne_zero hν.ne (inv_ne_zero (Real.Gamma_ne_zero fun m hm =>
          hneg ⟨m + 1, by push_cast; linarith⟩))
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp <|
        ((((contAt_besselReg ν).const_mul ν).sub
          (((continuousAt_id.pow 2).div_const 2).mul (contAt_besselReg (ν + 1)))).eventually_ne h0)
      refine ⟨δ, hδ0, fun t ht hdz => ?_⟩
      have hmul := mul_deriv_besselJReal_eq_add_one ν ht.1
      rw [hdz, mul_zero, besselJReal_eq_re_regularizedHGFun ht.1.le,
        besselJReal_eq_re_regularizedHGFun ht.1.le,
        Real.rpow_add (by linarith [ht.1] : 0 < t / 2), Real.rpow_one] at hmul
      exact hδ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
        ((mul_eq_zero.mp (by dsimp only [h, besselRegFactor]; linarith :
          (t / 2) ^ ν * h t = 0)).resolve_left (Real.rpow_pos_of_pos (by linarith [ht.1]) ν).ne')
  · exact ⟨1, one_pos, fun _ ht => deriv_besselJReal_zero _ ▸
      neg_ne_zero.mpr (besselJReal_pos_of_Ioc_zero_one zero_le_one ⟨ht.1, ht.2.le⟩).ne'⟩
  · exact ⟨ν, hν, fun _ ht => (deriv_besselJReal_pos_of_Ioc ⟨ht.1, ht.2.le⟩).ne'⟩

private lemma firstBesselDerivZero_mem (ν : ℝ) :
    0 < firstBesselDerivZero ν ∧ deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 := by
  obtain ⟨z₁, hz₁, hz₁0⟩ := exists_besselJReal_zero_in_Icc ν le_rfl
  obtain ⟨z₂, hz₂, hz₂0⟩ := exists_besselJReal_zero_in_Icc ν
    (show 2 * |ν| + 1 ≤ (2 * |ν| + 1) + 3 * Real.pi by linarith [Real.pi_pos])
  have hz1 : 0 < z₁ := by linarith [hz₁.1, abs_nonneg ν]
  obtain ⟨c, hc_mem, hc0⟩ := exists_deriv_eq_zero (by linarith [hz₁.2, hz₂.1, Real.pi_pos])
    (fun _ ht => (differentiableAt_besselJReal (hz1.trans_le ht.1)).continuousAt.continuousWithinAt)
    (hz₁0.trans hz₂0.symm)
  exact sInf_mem_Ioi_of_ne_zero_near (continuousOn_deriv_besselJReal_Ioi ν)
    (exists_deriv_besselJReal_ne_zero_Ioo ν) ⟨c, hz1.trans hc_mem.1, hc0⟩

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
      deriv (besselJReal ν) (firstBesselDerivZero ν) = 0 :=
  ⟨not_le.mp fun hle => (deriv_besselJReal_pos_of_Ioc ⟨firstBesselDerivZero_pos ν, hle⟩).ne'
      (deriv_besselJReal_firstBesselDerivZero ν),
    sInf_zero_lt_of_sign_change (continuousOn_deriv_besselJReal_Ioi ν) hν
      (firstBesselZero_gt ν).le (deriv_besselJReal_pos_of_Ioc ⟨hν, le_rfl⟩)
      (deriv_besselJReal_firstBesselZero_neg (by linarith)),
    deriv_besselJReal_firstBesselDerivZero ν⟩

/-- `j'_{0, 1} = j_{1, 1}` because `J_0'(x) = -J_1(x)` (excluding `x = 0` by definition of
`firstBesselDerivZero`). -/
theorem firstBesselDerivZero_zero_eq : firstBesselDerivZero 0 = firstBesselZero 1 := by
  simp [firstBesselDerivZero, firstBesselZero, deriv_besselJReal_zero]

/-- For all `ν : ℝ`, `ν < firstBesselDerivZero ν`. -/
theorem firstBesselDerivZero_gt (ν : ℝ) : ν < firstBesselDerivZero ν :=
  (le_or_gt ν 0).elim (fun hν => hν.trans_lt (firstBesselDerivZero_pos ν))
    fun hν => (firstBesselDerivZero_spec hν).1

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
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (not_le.mp hle).le
      ((continuousOn_deriv_besselJReal_Ioi ν).mono fun _ hy => hν.trans_le hy.1)
      ⟨hnonpos, (deriv_besselJReal_pos_of_Ioc ⟨hν, le_rfl⟩).le⟩
    linarith [firstBesselDerivZero_le_of_zero (hν.trans_le hz_mem.1) hz0, hz_mem.2, hx.2]

/-- For `0 < ν`, `besselJReal ν` is strictly increasing on `[0, firstBesselDerivZero ν]`. -/
theorem strictMonoOn_besselJReal_firstBesselDerivZero {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (besselJReal ν) (Icc 0 (firstBesselDerivZero ν)) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 (firstBesselDerivZero ν))
    ((continuousOn_besselJReal_Ici hν.le).mono fun _ ht => ht.1)
    fun _ hx => by
      rw [interior_Icc] at hx
      exact deriv_besselJReal_pos_of_Ioo_firstBesselDerivZero hν hx

/-- **First-zero interlacing**: `j_{ν, 1} < j_{ν + 1, 1}` for all `-1 < ν`. -/
theorem firstBesselZero_lt_succ {ν : ℝ} (hν : -1 < ν) :
    firstBesselZero ν < firstBesselZero (ν + 1) := by
  have hν1 : 0 < ν + 1 := by linarith
  obtain ⟨c, hc_mem, hc0⟩ := exists_hasDerivAt_eq_zero
    (f := fun t => t ^ (ν + 1) * besselJReal (ν + 1) t) (firstBesselZero_pos (ν + 1))
    ((Real.continuous_rpow_const hν1.le).continuousOn.mul
      ((continuousOn_besselJReal_Ici hν1.le).mono fun _ ht => ht.1))
    (by simp [Real.zero_rpow hν1.ne', besselJReal_firstBesselZero (ν + 1)])
    (fun _ ht => by simpa [add_sub_cancel_right] using hasDerivAt_rpow_mul_besselJReal (ν + 1) ht.1)
  have hJc := (mul_eq_zero.mp hc0).resolve_left (Real.rpow_pos_of_pos hc_mem.1 (ν + 1)).ne'
  exact lt_of_le_of_lt (firstBesselZero_le_of_zero hc_mem.1 hJc) hc_mem.2

/-! ### Explicit rational enclosures for `j_{0, 1}`, `j_{1, 1}`, and `j'_{1, 1}` -/

private lemma besselJReal_two_pos_of_Ioc {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 2 x := by
  let u : ℝ := (x / 2) ^ 2
  have hu_lt : u < 37 / 10 :=
    (sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2] : x / 2 ≤ 383 / 200)).trans_lt (by norm_num)
  have hlo := besselJReal_ge_sum_range_even (ν := 2) hx.1.le 2
    (by dsimp only [u] at hu_lt; cast_linarith [hu_lt]) 0
  rw [show ∑ i ∈ Finset.range (2 * 2 + 2 * 0), (-1) ^ i * besselTerm 2 x i =
      1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 by
    simp only [Nat.mul_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_zero,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, besselTerm_nat, Nat.factorial]
    dsimp only [u]
    ring] at hlo
  have hpoly : 0 < 1 / 6 + (u - 4) ^ 2 / 48 - u ^ 3 / 720 := by
    linarith [pow_le_pow_left₀ (show 0 ≤ u from sq_nonneg _) hu_lt.le 3, sq_nonneg (u - 4),
      show (0 : ℝ) < 1 / 6 - (37 / 10 : ℝ) ^ 3 / 720 by norm_num]
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) 2) hpoly) hlo

private lemma besselJReal_nat_gt_of_sum_even {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : c < (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ)))) :
    c < besselJReal ν x := by
  subst hk
  exact hc.trans_le <| by
    simpa only [Nat.mul_zero, add_zero, besselTerm_nat, Real.rpow_natCast] using
      besselJReal_ge_sum_range_even hx m hm 0

private lemma besselJReal_nat_lt_of_sum_odd {ν : ℝ} (k : ℕ) (hk : ν = k) (x : ℝ)
    (hx : 0 ≤ x) (m : ℕ)
    (hm : (x / 2) ^ 2 ≤ ((2 * m : ℕ) + 1 : ℝ) * ((k : ℝ) + 1 + (2 * m : ℕ))) {c : ℝ}
    (hc : (x / 2) ^ k * ∑ i ∈ Finset.range (2 * m + 1),
      (-1) ^ i * (((x / 2) ^ 2) ^ i / ((i ! : ℝ) * ((k + i)! : ℝ))) < c) :
    besselJReal ν x < c := by
  subst hk
  exact (besselJReal_le_sum_range_odd hx m hm 0).trans_lt <| by
    simpa only [Nat.mul_zero, zero_add, besselTerm_nat, Real.rpow_natCast] using hc

private lemma besselJReal_zero_at_240_pos : 0 < besselJReal 0 (240 / 100) :=
  besselJReal_nat_gt_of_sum_even 0 (by norm_num) (240 / 100) (by norm_num) 3 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma besselJReal_zero_at_241_neg : besselJReal 0 (241 / 100) < 0 :=
  besselJReal_nat_lt_of_sum_odd 0 (by norm_num) (241 / 100) (by norm_num) 2 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma besselJReal_one_at_383_pos : 0 < besselJReal 1 (383 / 100) :=
  besselJReal_nat_gt_of_sum_even 1 (by norm_num) (383 / 100) (by norm_num) 4 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma besselJReal_one_at_384_neg : besselJReal 1 (384 / 100) < 0 :=
  besselJReal_nat_lt_of_sum_odd 1 (by norm_num) (384 / 100) (by norm_num) 3 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma besselJReal_one_pos_of_Ioc_383 {x : ℝ} (hx : x ∈ Ioc 0 (383 / 100)) :
    0 < besselJReal 1 x := by
  have hant : AntitoneOn (fun t : ℝ => t ^ (-1 : ℝ) * besselJReal 1 t) (Ioc 0 (383 / 100)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 (383 / 100))
      (fun _ ht => (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).continuousAt.continuousWithinAt)
      (fun _ ht => by
        rw [interior_Ioc] at ht
        exact (hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Ioc] at ht
        rw [(hasDerivAt_rpow_neg_mul_besselJReal 1 ht.1).deriv, show (1 : ℝ) + 1 = 2 by norm_num]
        nlinarith [Real.rpow_pos_of_pos ht.1 (-1), besselJReal_two_pos_of_Ioc ⟨ht.1, ht.2.le⟩]
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hx.1 (-1))).mp <|
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) (-1)) besselJReal_one_at_383_pos)
      (hant hx ⟨by norm_num, le_rfl⟩ hx.2)

/-- `383 / 100 < firstBesselZero 1`. -/
theorem firstBesselZero_one_gt : (383 / 100 : ℝ) < firstBesselZero 1 :=
  not_le.mp fun hle => (besselJReal_one_pos_of_Ioc_383 ⟨firstBesselZero_pos 1, hle⟩).ne'
    (besselJReal_firstBesselZero 1)

/-- `firstBesselZero 1 < 384 / 100`. -/
theorem firstBesselZero_one_lt : firstBesselZero 1 < 384 / 100 :=
  sInf_zero_lt_of_sign_change
    (fun _ ht => (differentiableAt_besselJReal ht).continuousAt.continuousWithinAt)
    (by norm_num) (by norm_num) besselJReal_one_at_383_pos besselJReal_one_at_384_neg

/-- `240 / 100 < firstBesselZero 0`. -/
theorem firstBesselZero_zero_gt : (240 / 100 : ℝ) < firstBesselZero 0 := by
  have hant : AntitoneOn (besselJReal 0) (Icc 0 (240 / 100)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (240 / 100))
      ((continuousOn_besselJReal_Ici le_rfl).mono fun _ ht => ht.1)
      (fun _ ht => by
        rw [interior_Icc] at ht
        exact (differentiableAt_besselJReal ht.1).differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        rw [deriv_besselJReal_zero]
        exact neg_nonpos.mpr (besselJReal_one_pos_of_Ioc_383 ⟨ht.1, by linarith [ht.2]⟩).le
  exact not_le.mp fun hle =>
    (lt_of_lt_of_le besselJReal_zero_at_240_pos
      (hant ⟨(firstBesselZero_pos 0).le, hle⟩ ⟨by norm_num, le_rfl⟩ hle)).ne'
      (besselJReal_firstBesselZero 0)

/-- `firstBesselZero 0 < 241 / 100`. -/
theorem firstBesselZero_zero_lt : firstBesselZero 0 < 241 / 100 :=
  sInf_zero_lt_of_sign_change
    (fun _ ht => (differentiableAt_besselJReal ht).continuousAt.continuousWithinAt)
    (by norm_num) (by norm_num) besselJReal_zero_at_240_pos besselJReal_zero_at_241_neg

private lemma deriv_besselJReal_one_at_184_pos : 0 < deriv (besselJReal 1) (184 / 100) := by
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 184 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith [besselJReal_nat_gt_of_sum_even (ν := 0) 0 (by norm_num) (184 / 100) (by norm_num) 3
      (by norm_num) (c := 316 / 1000) (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    besselJReal_nat_lt_of_sum_odd (ν := 2) 2 (by norm_num) (184 / 100) (by norm_num) 2
      (by norm_num) (c := 316 / 1000) (by norm_num [Finset.sum_range_succ, Nat.factorial])]

private lemma deriv_besselJReal_one_at_185_neg : deriv (besselJReal 1) (185 / 100) < 0 := by
  rw [(hasDerivAt_besselJReal (ν := 1) (by norm_num : (0 : ℝ) < 185 / 100)).deriv,
    show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith [besselJReal_nat_lt_of_sum_odd (ν := 0) 0 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) (c := 315 / 1000) (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    besselJReal_nat_gt_of_sum_even (ν := 2) 2 (by norm_num) (185 / 100) (by norm_num) 2
      (by norm_num) (c := 315 / 1000) (by norm_num [Finset.sum_range_succ, Nat.factorial])]

/-- `184 / 100 < firstBesselDerivZero 1`. -/
theorem firstBesselDerivZero_one_gt : (184 / 100 : ℝ) < firstBesselDerivZero 1 := by
  have hant : AntitoneOn (fun y : ℝ => y * deriv (besselJReal 1) y) (Icc 1 (184 / 100)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 1 (184 / 100))
      (continuousOn_id.mul
        ((continuousOn_deriv_besselJReal_Ioi 1).mono fun _ hy => one_pos.trans_le hy.1))
      (fun _ hy => by
        rw [interior_Icc] at hy
        exact (hasDerivAt_mul_deriv_J (one_pos.trans hy.1)).differentiableAt.differentiableWithinAt)
      fun y hy => by
        rw [interior_Icc] at hy
        have hy0 : 0 < y := one_pos.trans hy.1
        rw [(hasDerivAt_mul_deriv_J hy0).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.1]) hy0.le)
          (besselJReal_one_pos_of_Ioc_383 ⟨hy0, by linarith [hy.2]⟩).le
  by_contra! hle
  have h1 : 1 ≤ firstBesselDerivZero 1 := (firstBesselDerivZero_gt 1).le
  have hpos := (mul_pos_iff_of_pos_left (firstBesselDerivZero_pos 1)).mp <|
    lt_of_lt_of_le (mul_pos (by norm_num) deriv_besselJReal_one_at_184_pos)
      (hant ⟨h1, hle⟩ ⟨by norm_num, le_rfl⟩ hle)
  exact hpos.ne' (deriv_besselJReal_firstBesselDerivZero 1)

/-- `firstBesselDerivZero 1 < 185 / 100`. -/
theorem firstBesselDerivZero_one_lt : firstBesselDerivZero 1 < 185 / 100 :=
  sInf_zero_lt_of_sign_change (continuousOn_deriv_besselJReal_Ioi 1)
    (by norm_num) (by norm_num) deriv_besselJReal_one_at_184_pos deriv_besselJReal_one_at_185_neg

end Cslib.ForMathlib.Bessel
