/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Sign.Basic

import CslibFrontier.Foundations.Analysis.NewmanRational.AbsApprox
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cleared-Integer Newman–BRS Rational Approximation of `sgn(x)`

This module constructs cleared-integer rational approximants `(newmanIntSignNum m d,
newmanIntSignDen m d)` to `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`, following the
Newman–Beigel–Reingold–Spielman construction [Newman1964], [BeigelReingoldSpielman1995].

## Main results

* `Cslib.Analysis.Newman.abs_sign_sub_intSignRat_le`: for all `1 ≤ m` and `d : ℕ`, produces
  `NewmanIntSignSpec m d`, bundling degree bounds `≤ d`, explicit integer coefficient bounds,
  global denominator positivity, odd/even symmetry, range envelopes on `[-1, 1]` when `2 * m ≤ d`,
  and uniform `(7 / 2) * exp (-d / (2 * m))` approximation error on
  `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`.

## Implementation notes

* The multi-part output of `abs_sign_sub_intSignRat_le` is packaged as the `Prop`-valued structure
  `NewmanIntSignSpec`, eliminating nested tuple projections and `let`-bound statements.
* When `d < 2 * m`, the construction returns `(0, 1)` since `(7 / 2) * exp (-d / (2 * m)) ≥ 1`.
* When `2 * m ≤ d`, clearing denominators in `newmanSignBasePoly m d` at `r = d / m` scales both
  numerator and denominator by `r ^ (d * (d - 1) / 2)`, reducing the error bound to
  `newman_Ico_ratio_le` from `NewmanRational.AbsApprox`.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
* [R. Beigel, N. Reingold, D. Spielman, *`PP` is closed under
  intersection*][BeigelReingoldSpielman1995] (locator not verified against primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-- Cleared-integer sign node polynomial
`∏ k ∈ range d, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))` at `r = d / m`. -/
@[expose] noncomputable def newmanIntSignNodePoly (m d : ℕ) : ℤ[X] :=
  let r := d / m
  ∏ k ∈ range d, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))

/-- Odd cleared-integer numerator for `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`. -/
@[expose] noncomputable def newmanIntSignNum (m d : ℕ) : ℤ[X] :=
  if d < 2 * m then 0 else newmanIntSignNodePoly m d - (newmanIntSignNodePoly m d).comp (-X)

/-- Even cleared-integer denominator for `sgn(x)`, strictly positive on `ℝ`. -/
@[expose] noncomputable def newmanIntSignDen (m d : ℕ) : ℤ[X] :=
  if d < 2 * m then 1 else newmanIntSignNodePoly m d + (newmanIntSignNodePoly m d).comp (-X)

/-- Degree, coefficient, positivity, symmetry, range-envelope, and approximation-error guarantees
for the cleared-integer Newman–BRS sign approximant `(newmanIntSignNum m d, newmanIntSignDen m d)`.
-/
structure NewmanIntSignSpec (m d : ℕ) : Prop where
  /-- The cleared-integer numerator has degree at most `d`. -/
  natDegree_num_le : (newmanIntSignNum m d).natDegree ≤ d
  /-- The cleared-integer denominator has degree at most `d`. -/
  natDegree_den_le : (newmanIntSignDen m d).natDegree ≤ d
  /-- Explicit bound on the absolute value of every numerator coefficient. -/
  coeff_num_natAbs_le :
    ∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)
  /-- Explicit bound on the absolute value of every denominator coefficient. -/
  coeff_den_natAbs_le :
    ∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)
  /-- The real-evaluated denominator is strictly positive everywhere on `ℝ`. -/
  den_pos : ∀ x : ℝ, 0 < ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x
  /-- The real-evaluated numerator is an odd polynomial. -/
  num_odd :
    ∀ x : ℝ, ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval (-x) =
      -((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x
  /-- The real-evaluated denominator is an even polynomial. -/
  den_even :
    ∀ x : ℝ, ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval (-x) =
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x
  /-- Global positive denominator floor on `[-1, 1]` in the nontrivial regime `2 * m ≤ d`. -/
  den_floor :
    2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤
        ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x
  /-- Upper envelope on `|P(x)|` over `[-1, 1]` when `2 * m ≤ d`. -/
  abs_num_le :
    2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x| ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)
  /-- Upper envelope on `Q(x)` over `[-1, 1]` when `2 * m ≤ d`. -/
  den_le :
    2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)
  /-- Uniform `(7 / 2) * exp (-d / (2 * m))` error bound on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`. -/
  approx_error_le :
    ∀ x : ℝ, 1 / (2 : ℝ) ^ m ≤ |x| → |x| ≤ 1 →
      |(SignType.sign x : ℝ) -
        ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x /
          ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x| ≤
        (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ)))

private noncomputable def newmanSignRatio (m d : ℕ) : ℝ :=
  ((d / m - 1 : ℕ) : ℝ) / ((d / m : ℕ) : ℝ)

private noncomputable def newmanSignBasePoly (m d : ℕ) : ℝ[X] :=
  ∏ k ∈ range d, (X + C (newmanSignRatio m d ^ k))

private theorem eval_newmanSignBasePoly (m d : ℕ) (x : ℝ) :
    (newmanSignBasePoly m d).eval x = ∏ k ∈ range d, (x + newmanSignRatio m d ^ k) := by
  simp [newmanSignBasePoly, Polynomial.eval_prod]

section SignInternals

variable {m d : ℕ}

private theorem abs_sign_sub_intSignRat_le_small (hm : 1 ≤ m) (hdm : d < 2 * m) :
    NewmanIntSignSpec m d := by
  have hP : newmanIntSignNum m d = 0 := by simp only [newmanIntSignNum, hdm, ↓reduceIte]
  have hQ : newmanIntSignDen m d = 1 := by simp only [newmanIntSignDen, hdm, ↓reduceIte]
  refine ⟨by simp [hP], by simp [hQ], fun _ => by simp [hP], fun j => ?_,
    fun _ => by simp [hQ], fun _ => by simp [hP], fun _ => by simp [hQ],
    fun h => by omega, fun h => by omega, fun h => by omega, fun x hlo _ => ?_⟩
  · rw [hQ, Polynomial.coeff_one]
    split_ifs
    · exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by omega))
    · simp
  · simp only [hP, hQ, Polynomial.map_zero, Polynomial.map_one, Polynomial.eval_zero,
      Polynomial.eval_one, zero_div, sub_zero]
    have hne0 : x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hlo)
    have hsgn : |(SignType.sign x : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne hne0 with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    rw [hsgn]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hratio : -(1 : ℝ) ≤ -(d : ℝ) / (2 * (m : ℝ)) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr (by cast_linarith [hdm])
    calc (1 : ℝ) ≤ (7 / 2 : ℝ) * Real.exp (-1) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
          linarith [Real.exp_one_lt_d9]
      _ ≤ (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by gcongr

private theorem newmanIntSign_deg_coeff (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (newmanIntSignNum m d).natDegree ≤ d ∧ (newmanIntSignDen m d).natDegree ≤ d ∧
    (∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) := by
  have hdm : ¬ d < 2 * m := by omega
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  set p := newmanIntSignNodePoly m d
  have hP_def : newmanIntSignNum m d = p - p.comp (-X) := by simp [newmanIntSignNum, hdm, p]
  have hQ_def : newmanIntSignDen m d = p + p.comp (-X) := by simp [newmanIntSignDen, hdm, p]
  have hp_deg : p.natDegree ≤ d := by
    dsimp only [p]
    rw [newmanIntSignNodePoly]
    nat_degree
  have hp_coeff_nonneg : ∀ j, 0 ≤ p.coeff j :=
    coeff_nonneg_linear_prod (range d) (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
      (fun k _ => by positivity) (fun k _ => by positivity)
  have hp_eval1 : 2 * (p.eval 1).natAbs ≤ 2 ^ (d + 1) * (max r 1) ^ (d * (d - 1) / 2) := by
    have hev : p.eval 1 = ((∏ k ∈ range d, (r ^ k + (r - 1) ^ k) : ℕ) : ℤ) := by
      simp [p, newmanIntSignNodePoly, r, Polynomial.eval_prod]
    rw [hev, Int.natAbs_natCast, Nat.max_eq_left (by omega), pow_succ', mul_assoc]
    refine Nat.mul_le_mul_left 2 ?_
    calc ∏ k ∈ range d, (r ^ k + (r - 1) ^ k)
        ≤ ∏ k ∈ range d, (2 * r ^ k) :=
          Finset.prod_le_prod fun k _ => by
            have hle : (r - 1) ^ k ≤ r ^ k := Nat.pow_le_pow_left (Nat.sub_le r 1) k
            omega
      _ = 2 ^ d * r ^ (d * (d - 1) / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  exact ⟨by nat_degree [hP_def], by nat_degree [hQ_def],
    fun j => hP_def ▸ (coeff_natAbs_sub_comp_neg_X_le hp_coeff_nonneg j).trans hp_eval1,
    fun j => hQ_def ▸ (coeff_natAbs_add_comp_neg_X_le hp_coeff_nonneg j).trans hp_eval1⟩

private theorem newmanIntSign_map_eval (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (∀ x : ℝ, ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x =
      ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) *
        ((newmanSignBasePoly m d).eval x - (newmanSignBasePoly m d).eval (-x))) ∧
    (∀ x : ℝ, ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x =
      ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) *
        ((newmanSignBasePoly m d).eval x + (newmanSignBasePoly m d).eval (-x))) := by
  have hdm : ¬ d < 2 * m := by omega
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hmap_p (y : ℝ) : ((newmanIntSignNodePoly m d).map (algebraMap ℤ ℝ)).eval y =
      (r : ℝ) ^ (d * (d - 1) / 2) * (newmanSignBasePoly m d).eval y := by
    rw [newmanIntSignNodePoly, Polynomial.map_prod, Polynomial.eval_prod, eval_newmanSignBasePoly,
      ← Finset.sum_range_id d, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X]
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast, newmanSignRatio, div_pow]
    change (r : ℝ) ^ k * y + ((r - 1 : ℕ) : ℝ) ^ k =
      (r : ℝ) ^ k * (y + ((r - 1 : ℕ) : ℝ) ^ k / (r : ℝ) ^ k)
    field_simp [(pow_pos hr_pos k).ne']
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp only [newmanIntSignNum, hdm, ↓reduceIte, Polynomial.map_sub, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, hmap_p]
    ring
  · simp only [newmanIntSignDen, hdm, ↓reduceIte, Polynomial.map_add, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, hmap_p]
    ring

private theorem newmanIntSign_env (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (∀ x : ℝ, 2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x) ∧
    (∀ x : ℝ, 0 < ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x| ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m) ∧
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x ≤
        2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)) := by
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set q := newmanSignRatio m d
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : r - 1 < r))
  set p₀ := newmanSignBasePoly m d
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  have hscale_pos : (0 : ℝ) < (r : ℝ) ^ (d * (d - 1) / 2) := pow_pos hr_pos _
  have hp₀_coeff : ∀ j, 0 ≤ p₀.coeff j := by
    simpa only [p₀, newmanSignBasePoly, map_one, one_mul] using
      coeff_nonneg_linear_prod (range d) (fun _ => (1 : ℝ)) (fun k => q ^ k)
        (fun _ _ => by norm_num) (fun k _ => (pow_pos hq0 k).le)
  have hp₀_c0 : p₀.coeff 0 = q ^ (d * (d - 1) / 2) := by
    simp only [Polynomial.coeff_zero_eq_eval_zero, eval_newmanSignBasePoly, zero_add, p₀]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have hQ_floor (x : ℝ) : 2 * (((r - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x := by
    have h1 := eval_add_comp_neg_X_ge hp₀_coeff x
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      hp₀_c0] at h1
    rw [hQ_eval]
    calc 2 * ((r - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)
        = (r : ℝ) ^ (d * (d - 1) / 2) * (2 * q ^ (d * (d - 1) / 2)) := by
          change _ = (r : ℝ) ^ (d * (d - 1) / 2) *
            (2 * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (d * (d - 1) / 2))
          rw [div_pow]
          field_simp [hscale_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hscale_pos.le
  have hQ_pos (x : ℝ) : 0 < ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x :=
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by omega)) _)) (hQ_floor x)
  have hp₀_ub (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |p₀.eval x| ≤ Real.exp ((d : ℝ) / m) := by
    have hsum : ∑ k ∈ range d, q ^ k ≤ (r : ℝ) := by
      rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
        show 1 - q = 1 / (r : ℝ) from one_sub_pred_div (by omega), one_div, div_inv_eq_mul]
      nlinarith [pow_pos hq0 d]
    calc |p₀.eval x| = ∏ k ∈ range d, |x + q ^ k| := by
          rw [eval_newmanSignBasePoly, Finset.abs_prod]
      _ ≤ ∏ k ∈ range d, Real.exp (q ^ k) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => by
          linarith [abs_add_le x (q ^ k), abs_of_pos (pow_pos hq0 k),
            Real.add_one_le_exp (q ^ k), abs_le.mpr hx]
      _ ≤ Real.exp ((d : ℝ) / m) := by
        rw [← Real.exp_sum]
        exact Real.exp_le_exp.mpr
          (hsum.trans ((le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self d m)))
  refine ⟨hQ_floor, hQ_pos, fun x hx => ?_⟩
  have hpx := hp₀_ub x hx
  have hpnx := hp₀_ub (-x) ⟨by linarith [hx.right], by linarith [hx.left]⟩
  refine ⟨?_, ?_⟩
  · rw [hP_eval, abs_mul, abs_of_pos hscale_pos]
    nlinarith [abs_sub (p₀.eval x) (p₀.eval (-x))]
  · rw [hQ_eval]
    nlinarith [le_abs_self (p₀.eval x), le_abs_self (p₀.eval (-x))]

private theorem newmanIntSign_q_bounds (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    0 < newmanSignRatio m d ∧ newmanSignRatio m d < 1 ∧
    newmanSignRatio m d ^ (d - 1) ≤ 1 / (2 : ℝ) ^ m ∧
    (d : ℝ) / (2 * (m : ℝ)) ≤
      2 * newmanSignRatio m d * (1 - newmanSignRatio m d ^ (d - 1)) /
        (1 - newmanSignRatio m d) := by
  set r := d / m
  set q := newmanSignRatio m d
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : r - 1 < r))
  have hq_tail : q ^ (d - 1) ≤ 1 / (2 : ℝ) ^ m := by
    have hrm : (r - 1) * m ≤ d - 1 := by
      have h1 : r * m ≤ d := Nat.div_mul_le_self d m
      rw [Nat.sub_mul, one_mul]
      omega
    have hbern : (2 : ℝ) ≤ (q⁻¹) ^ (r - 1) := by
      have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqi : q⁻¹ = 1 + 1 / ((r - 1 : ℕ) : ℝ) := by
        rw [show q = ((r - 1 : ℕ) : ℝ) / r from rfl, inv_div, one_add_div hr1_ne,
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel]
      rw [hqi]
      have h1 := one_add_mul_le_pow
        (by linarith [show (0 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ) by positivity] :
          (-2 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ)) (r - 1)
      rw [mul_one_div_cancel hr1_ne] at h1
      linarith
    have h2m_le : (2 : ℝ) ^ m ≤ (q⁻¹) ^ (d - 1) := calc
      (2 : ℝ) ^ m ≤ ((q⁻¹) ^ (r - 1)) ^ m := pow_le_pow_left₀ (by norm_num) hbern m
      _ = (q⁻¹) ^ ((r - 1) * m) := (pow_mul _ _ _).symm
      _ ≤ (q⁻¹) ^ (d - 1) := pow_le_pow_right₀ ((one_le_inv₀ hq0).mpr hq1.le) hrm
    simpa only [one_div, inv_pow, inv_inv] using
      inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) h2m_le
  refine ⟨hq0, hq1, hq_tail, ?_⟩
  rw [two_mul_rat_geom_eq hr2 (q := q) rfl]
  have hd_lt : d < (r + 1) * m := by
    simpa [r, add_mul, one_mul] using Nat.lt_div_mul_add (a := d) (b := m) (by omega)
  have hdm_lt : (d : ℝ) / (2 * (m : ℝ)) < ((r : ℝ) + 1) / 2 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by cast_linarith [hd_lt])
  by_cases hr3 : 3 ≤ r
  · have hq_half : q ^ (d - 1) ≤ 1 / 2 := hq_tail.trans
      (one_div_le_one_div_of_le (by norm_num)
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm))
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    cast_nlinarith [hr3, hq_half, hdm_lt]
  · have hr2' : r = 2 := by omega
    rw [hr2'] at hdm_lt ⊢
    norm_num only [Nat.reduceSub, Nat.cast_one, mul_one, Nat.cast_ofNat] at hdm_lt ⊢
    by_cases hm2 : 2 ≤ m
    · have hq_qtr : q ^ (d - 1) ≤ 1 / 4 := hq_tail.trans
        (one_div_le_one_div_of_le (by norm_num)
          (by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm2))
      linarith
    · have hm1 : m = 1 := by omega
      have hd2 : d = 2 := by nlinarith
      subst hm1 hd2
      norm_num [q, newmanSignRatio]

private theorem newmanIntSign_ratio_le (hm : 1 ≤ m) (h2m : 2 * m ≤ d) {x : ℝ}
    (hx_pos : 0 < x) (hx_ge : 1 / (2 : ℝ) ^ m ≤ x) (hx_le : x ≤ 1) :
    |(newmanSignBasePoly m d).eval (-x)| / (newmanSignBasePoly m d).eval x ≤
      Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
  set p₀ := newmanSignBasePoly m d
  set q := newmanSignRatio m d
  obtain ⟨hq0, hq1, hq_tail, hgeom⟩ := newmanIntSign_q_bounds hm h2m
  have hp0_neg : p₀.eval (-x) = (1 - x) * ∏ k ∈ Ico 1 d, (q ^ k - x) := by
    rw [eval_newmanSignBasePoly, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    simp only [pow_zero, neg_add_eq_sub, q]
  have hp0_pos : p₀.eval x = (x + 1) * ∏ k ∈ Ico 1 d, (x + q ^ k) := by
    rw [eval_newmanSignBasePoly, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega),
      pow_zero]
  by_cases hxeq : x = q ^ (d - 1)
  · rw [hp0_neg, Finset.prod_eq_zero (i := d - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
      (by rw [hxeq, sub_self]), mul_zero, abs_zero, zero_div]
    exact (Real.exp_pos _).le
  · have hx_gt : q ^ (d - 1) < x := lt_of_le_of_ne (hq_tail.trans hx_ge) (Ne.symm hxeq)
    have hfac0 : |1 - x| / (x + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    calc |p₀.eval (-x)| / p₀.eval x
        = (|1 - x| / (x + 1)) *
            (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k))) := by
          rw [hp0_neg, hp0_pos, abs_mul, mul_div_mul_comm, abs_prod_sub_comm]
      _ ≤ |∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)) :=
          mul_le_of_le_one_left
            (div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ => by positivity)) hfac0
      _ ≤ Real.exp (-2 * q * (1 - q ^ (d - 1)) / (1 - q)) :=
          newman_Ico_ratio_le hq0 hq1 (by omega) hx_gt hx_le
      _ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) :=
          Real.exp_le_exp.mpr (by
            rw [show -2 * q * (1 - q ^ (d - 1)) / (1 - q) =
              -(2 * q * (1 - q ^ (d - 1)) / (1 - q)) by ring, neg_div]
            linarith)

private theorem newmanIntSign_error_pos (hm : 1 ≤ m) (h2m : 2 * m ≤ d) {x : ℝ}
    (hx_pos : 0 < x) (hx_ge : 1 / (2 : ℝ) ^ m ≤ x) (hx_le : x ≤ 1) :
    |(SignType.sign x : ℝ) -
      ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x /
        ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x| ≤
      (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set p₀ := newmanSignBasePoly m d
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  obtain ⟨_, hQ_pos, _⟩ := newmanIntSign_env hm h2m
  obtain ⟨hq0, _, _, _⟩ := newmanIntSign_q_bounds hm h2m
  have hscale_pos : (0 : ℝ) < ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) :=
    pow_pos (Nat.cast_pos.mpr (Nat.div_pos (by omega) hm)) _
  rw [sign_pos hx_pos, SignType.coe_one, hP_eval x, hQ_eval x, mul_div_mul_left _ _ hscale_pos.ne']
  have hpx_pos : 0 < p₀.eval x :=
    eval_newmanSignBasePoly m d x ▸ Finset.prod_pos fun k _ => add_pos hx_pos (pow_pos hq0 k)
  have hden_pos : 0 < p₀.eval x + p₀.eval (-x) :=
    (mul_pos_iff_of_pos_left hscale_pos).mp (hQ_eval x ▸ hQ_pos x)
  set ρ := |p₀.eval (-x)| / p₀.eval x
  have hρ_le : ρ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) :=
    newmanIntSign_ratio_le hm h2m hx_pos hx_ge hx_le
  have hρ_le_37 : ρ ≤ 3 / 7 := calc
    ρ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := hρ_le
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr
        ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr (by cast_linarith [h2m]))
    _ ≤ 3 / 7 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
  have h1 : |p₀.eval (-x)| = ρ * p₀.eval x := (div_eq_iff hpx_pos.ne').mp rfl
  have hden_ge : (1 - ρ) * p₀.eval x ≤ p₀.eval x + p₀.eval (-x) := by
    linarith [neg_abs_le (p₀.eval (-x))]
  have heq : 1 - (p₀.eval x - p₀.eval (-x)) / (p₀.eval x + p₀.eval (-x)) =
      2 * p₀.eval (-x) / (p₀.eval x + p₀.eval (-x)) := by
    field_simp [hden_pos.ne']
    ring
  rw [heq, abs_div, abs_mul, abs_two, abs_of_pos hden_pos]
  calc 2 * |p₀.eval (-x)| / (p₀.eval x + p₀.eval (-x))
      ≤ 2 * (ρ * p₀.eval x) / ((1 - ρ) * p₀.eval x) := by
        rw [h1]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hpx_pos) hden_ge
    _ = 2 * ρ / (1 - ρ) := by field_simp [hpx_pos.ne']
    _ ≤ 2 * ρ / (4 / 7) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ ≤ (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by linarith

end SignInternals

/-- Cleared-`ℤ[X]` Newman–BRS rational approximation of `sgn(x)` with `(7 / 2) * exp (-d / (2 * m))`
error, degree and coefficient bounds, strict positivity, parity, and range envelopes on `[-1, 1]`.
-/
theorem abs_sign_sub_intSignRat_le {m d : ℕ} (hm : 1 ≤ m) : NewmanIntSignSpec m d := by
  by_cases hdm : d < 2 * m
  · exact abs_sign_sub_intSignRat_le_small hm hdm
  have h2m : 2 * m ≤ d := by omega
  obtain ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den⟩ := newmanIntSign_deg_coeff hm h2m
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  obtain ⟨hQ_floor, hQ_pos, hPQ_ub⟩ := newmanIntSign_env hm h2m
  have hnum_odd (x : ℝ) : ((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval (-x) =
      -((newmanIntSignNum m d).map (algebraMap ℤ ℝ)).eval x := by
    rw [hP_eval (-x), hP_eval x, neg_neg]
    ring
  have hden_even (x : ℝ) : ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval (-x) =
      ((newmanIntSignDen m d).map (algebraMap ℤ ℝ)).eval x := by
    rw [hQ_eval (-x), hQ_eval x, neg_neg]
    ring
  refine ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den, hQ_pos, hnum_odd, hden_even,
    fun _ x _ => hQ_floor x, fun _ x hx => (hPQ_ub x hx).left,
    fun _ x hx => (hPQ_ub x hx).right, fun x hlo hhi => ?_⟩
  wlog hx_pos : 0 < x generalizing x
  · have hx_neg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx_pos)
      (abs_pos.1 (lt_of_lt_of_le (by positivity) hlo))
    have hnx := this (x := -x) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
    rw [Left.sign_neg, SignType.coe_neg, hnum_odd x, hden_even x, neg_div, neg_sub_neg,
      abs_sub_comm] at hnx
    exact hnx
  rw [abs_of_pos hx_pos] at hlo hhi
  exact newmanIntSign_error_pos hm h2m hx_pos hlo hhi

end Cslib.Analysis.Newman
