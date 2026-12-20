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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newman Rational Approximation of `|x|` and Shared Contraction Helpers

This module provides shared polynomial-parity, coefficient-envelope, and geometric-product
contraction helpers together with Newman's `[Newman1964]` real and cleared-integer rational
approximations of `|x|` on `[-1, 1]`.

## Main results

* `Cslib.Analysis.Newman.newmanAbs_props`: degree bounds, global positive denominator floor
  `2 * ξ ^ (n * (n - 1) / 2)`, nonnegativity, and evenness for Newman's real rational approximant
  `(newmanAbsNum n ξ, newmanAbsDen n ξ)`, packaged as `NewmanAbsSpec`.
* `Cslib.Analysis.Newman.abs_sub_newmanAbsRat_le`: uniform `3 * exp (-√n)` error bound on `[-1, 1]`
  for `newmanAbsRat n` whenever `4 ≤ n`.
* `Cslib.Analysis.Newman.abs_sub_newmanIntAbsRat_le`: cleared-`ℤ[X]` Newman rational approximation
  `(newmanIntAbsNum n, newmanIntAbsDen n)` with `3 * exp (-√n)` error on `[-1, 1]`, degree bounds,
  explicit coefficient bounds, and global denominator positivity, packaged as `NewmanIntAbsSpec`.

## Implementation notes

* The shared parity, nonnegativity, and `Finset.Ico`-ratio contraction lemmas
  (`coeff_nonneg_linear_prod`, `eval_add_comp_neg_X_ge`, `coeff_natAbs_add_comp_neg_X_le`,
  `coeff_natAbs_sub_comp_neg_X_le`, `abs_prod_sub_comm`, `one_sub_pred_div`, `two_mul_rat_geom_eq`,
  `newman_Ico_ratio_le`) are exported so `NewmanRational.SignApprox` reuses a single copy.
* Multi-part specifications (`NewmanAbsSpec`, `NewmanIntAbsSpec`) are packaged as `Prop`-valued
  structures so callers access individual guarantees by field name rather than tuple projections.
* For cleared-integer approximation, the node ratio `q = Nat.sqrt n / (Nat.sqrt n + 1)` clears
  denominators by scaling `newmanNodePoly n q` by `(Nat.sqrt n + 1) ^ (n * (n - 1) / 2)` without
  changing the rational quotient on `ℝ`.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-! ### 1. Shared polynomial, parity, coefficient, and geometric contraction helpers -/

private theorem sum_Ico_one (n : ℕ) : ∑ k ∈ Ico 1 n, k = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), zero_add]

private theorem eval_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (x : R) :
    (p.comp (-X)).eval x = p.eval (-x) := by
  simp [Polynomial.eval_comp]

/-- Every coefficient of a product of linear factors with nonnegative coefficients is nonnegative.
-/
theorem coeff_nonneg_linear_prod {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {ι : Type*} (s : Finset ι) (a b : ι → R)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) :
    ∀ j : ℕ, 0 ≤ (∏ k ∈ s, (C (a k) * X + C (b k))).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert k s hk ih =>
    intro j
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    rw [Finset.prod_insert hk, add_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    refine add_nonneg (mul_nonneg (ha k (mem_insert_self k s)) ?_)
      (mul_nonneg (hb k (mem_insert_self k s)) (ih' j))
    cases j with
    | zero => simp
    | succ m => simpa only [Polynomial.coeff_X_mul] using ih' m

/-- If every coefficient of `p : ℝ[X]` is nonnegative, then `p(x) + p(-x) ≥ 2 * p.coeff 0`. -/
theorem eval_add_comp_neg_X_ge {p : ℝ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (x : ℝ) :
    2 * p.coeff 0 ≤ (p + p.comp (-X)).eval x := by
  rw [Polynomial.eval_add, eval_comp_neg_X, Polynomial.eval_eq_sum_range,
    Polynomial.eval_eq_sum_range, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ range (p.natDegree + 1),
      0 ≤ p.coeff j * x ^ j + p.coeff j * (-x) ^ j := fun j _ => by
    rw [← mul_add]
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_pow]
      exact mul_nonneg (hp j) (by linarith [hj.pow_nonneg x])
    · rw [hj.neg_pow, add_neg_cancel, mul_zero]
  simpa [two_mul] using Finset.single_le_sum hterm (mem_range.mpr (Nat.succ_pos _))

private theorem eval_X_mul_sub_comp_neg_X_nonneg {p : ℝ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (x : ℝ) :
    0 ≤ (X * (p - p.comp (-X))).eval x := by
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, eval_comp_neg_X,
    Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [show x * (p.coeff j * x ^ j - p.coeff j * (-x) ^ j) =
    p.coeff j * (x * (x ^ j - (-x) ^ j)) by ring]
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_pow, sub_self, mul_zero, mul_zero]
  · rw [hj.neg_pow, sub_neg_eq_add, show x * (x ^ j + x ^ j) = 2 * x ^ (j + 1) by
      rw [pow_succ']
      ring]
    exact mul_nonneg (hp j) (mul_nonneg (by norm_num) (hj.add_one.pow_nonneg x))

private theorem coeff_natAbs_le_eval_one {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    (p.coeff j).natAbs ≤ (p.eval 1).natAbs := by
  by_cases hj : j < p.natDegree + 1
  · have hle : p.coeff j ≤ p.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]
      simpa using Finset.single_le_sum (fun i _ => hp i) (mem_range.mpr hj)
    have := hp j
    omega
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

private theorem natAbs_mul_neg_one_pow (a : ℤ) (k : ℕ) :
    (a * (-1 : ℤ) ^ k).natAbs = a.natAbs := by
  simp [Int.natAbs_mul]

/-- Each coefficient of `p + p(-X)` is bounded in absolute value by `2 * |p(1)|` when `p` has
nonnegative coefficients. -/
theorem coeff_natAbs_add_comp_neg_X_le {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    ((p + p.comp (-X)).coeff j).natAbs ≤ 2 * (p.eval 1).natAbs := by
  rw [Polynomial.coeff_add, ← neg_one_mul, ← C_1, ← C_neg, comp_C_mul_X_coeff]
  have hk := coeff_natAbs_le_eval_one hp j
  have hneg := natAbs_mul_neg_one_pow (p.coeff j) j
  exact (Int.natAbs_add_le _ _).trans (by omega)

/-- Each coefficient of `p - p(-X)` is bounded in absolute value by `2 * |p(1)|` when `p` has
nonnegative coefficients. -/
theorem coeff_natAbs_sub_comp_neg_X_le {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    ((p - p.comp (-X)).coeff j).natAbs ≤ 2 * (p.eval 1).natAbs := by
  rw [Polynomial.coeff_sub, ← neg_one_mul, ← C_1, ← C_neg, comp_C_mul_X_coeff]
  have hk := coeff_natAbs_le_eval_one hp j
  have hneg := natAbs_mul_neg_one_pow (p.coeff j) j
  exact (Int.natAbs_sub_le _ _).trans (by omega)

private theorem coeff_natAbs_X_mul_sub_comp_neg_X_le {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j)
    (j : ℕ) : ((X * (p - p.comp (-X))).coeff j).natAbs ≤ 2 * (p.eval 1).natAbs := by
  cases j with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul]
    exact coeff_natAbs_sub_comp_neg_X_le hp k

/-- Elementary inequality `(1 - t) / (1 + t) ≤ exp (-2 * t)` for `0 ≤ t`. -/
private theorem one_sub_div_one_add_le_exp_neg_two {t : ℝ} (ht0 : 0 ≤ t) :
    (1 - t) / (1 + t) ≤ Real.exp (-2 * t) := by
  let f : ℝ → ℝ := fun u => Real.exp (-2 * u) * (1 + u) - (1 - u)
  have hderiv : ∀ u : ℝ, HasDerivAt f (1 - (1 + 2 * u) * Real.exp (-2 * u)) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => Real.exp (-2 * v)) (Real.exp (-2 * u) * (-2)) u := by
      convert ((hasDerivAt_id' u).const_mul (-2 : ℝ)).exp using 1
      ring
    convert (h1.mul ((hasDerivAt_id' u).const_add 1)).sub ((hasDerivAt_id' u).const_sub 1) using 1
    ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun u => (hderiv u).differentiableAt) fun u => by
    rw [(hderiv u).deriv]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * u)) (Real.exp_pos (-2 * u)).le
    rw [← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hf0 : f 0 ≤ f t := hmono ht0
  simp only [f, mul_zero, Real.exp_zero, add_zero, sub_zero, mul_one, sub_self] at hf0
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Geometric interval partition: every `x ∈ (q ^ (N - 1), 1]` lies in `(q ^ s, q ^ (s - 1)]`
for some `s ∈ Ico 1 N`. -/
private theorem exists_Ico_pow_bracket {q x : ℝ} :
    ∀ {N : ℕ}, 2 ≤ N → q ^ (N - 1) < x → x ≤ 1 →
      ∃ s ∈ Ico 1 N, q ^ s < x ∧ x ≤ q ^ (s - 1)
  | 0, hN, _, _ | 1, hN, _, _ => by omega
  | 2, _, hx0, hx1 => ⟨1, by simp, by simpa using hx0, by simpa using hx1⟩
  | m + 3, _, hx0, hx1 => by
    by_cases hgt : q ^ (m + 1) < x
    · obtain ⟨s, hs, hs1, hs2⟩ := exists_Ico_pow_bracket (N := m + 2) (by omega) hgt hx1
      obtain ⟨hs_lo, hs_hi⟩ := mem_Ico.mp hs
      exact ⟨s, mem_Ico.mpr ⟨hs_lo, by omega⟩, hs1, hs2⟩
    · exact ⟨m + 2, mem_Ico.mpr ⟨by omega, by omega⟩, by simpa using hx0, le_of_not_gt hgt⟩

/-- Reversing the sign of every factor in a finite product preserves its absolute value. -/
theorem abs_prod_sub_comm {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∏ k ∈ s, (f k - g k)| = |∏ k ∈ s, (g k - f k)| := by
  simp only [Finset.abs_prod, abs_sub_comm]

/-- Algebraic identity `1 - (r - 1) / r = 1 / r` for `1 ≤ r`. -/
theorem one_sub_pred_div {r : ℕ} (hr : 1 ≤ r) :
    1 - ((r - 1 : ℕ) : ℝ) / (r : ℝ) = 1 / (r : ℝ) := by
  rw [Nat.cast_sub hr, Nat.cast_one]
  field_simp [(Nat.cast_pos.mpr hr).ne']
  ring

/-- Closed form for the geometric-ratio factor `2 * q * (1 - q ^ N) / (1 - q)` at
`q = (r - 1) / r`. -/
theorem two_mul_rat_geom_eq {r N : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : q = ((r - 1 : ℕ) : ℝ) / (r : ℝ)) :
    2 * q * (1 - q ^ N) / (1 - q) = 2 * ((r - 1 : ℕ) : ℝ) * (1 - q ^ N) := by
  have hq_div : q / (1 - q) = ((r - 1 : ℕ) : ℝ) := by
    rw [hq, one_sub_pred_div (by omega)]
    field_simp [(Nat.cast_pos.mpr (by omega : 0 < r)).ne']
  rw [show 2 * q * (1 - q ^ N) / (1 - q) = 2 * (q / (1 - q)) * (1 - q ^ N) by ring, hq_div]

private theorem newman_Ico_sum_geom_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s < N) :
    q * (1 - q ^ (N - 1)) / (1 - q) ≤
      (∑ k ∈ Ico 1 s, q ^ (s - k)) + ∑ k ∈ Ico s N, q ^ (k - s + 1) := by
  have hsum1 : ∑ k ∈ Ico 1 s, q ^ (s - k) = ∑ j ∈ Ico 1 s, q ^ j := by
    simpa only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] using
      Finset.sum_Ico_reflect (fun k => q ^ k) 1 (show s ≤ s + 1 by omega)
  calc q * (1 - q ^ (N - 1)) / (1 - q)
      = (q ^ 1 - q ^ N) / (1 - q) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), pow_one]
    _ = ∑ j ∈ Ico 1 N, q ^ j := (geom_sum_Ico' hq1.ne (by omega)).symm
    _ = (∑ j ∈ Ico 1 s, q ^ j) + ∑ j ∈ Ico s N, q ^ j := by
        rw [← Finset.Ico_union_Ico_eq_Ico hs1 hsN.le,
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 s N)]
    _ ≤ (∑ k ∈ Ico 1 s, q ^ (s - k)) + ∑ k ∈ Ico s N, q ^ (k - s + 1) := by
        rw [hsum1]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
        have := (mem_Ico.mp hk).1
        exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)

/-- Core geometric product contraction bound for `∏ k ∈ Ico 1 N, |x - q^k| / (x + q^k)`. -/
theorem newman_Ico_ratio_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 2 ≤ N)
    (hx0 : q ^ (N - 1) < x) (hx1 : x ≤ 1) :
    |∏ k ∈ Ico 1 N, (x - q ^ k)| / (∏ k ∈ Ico 1 N, (x + q ^ k)) ≤
      Real.exp (-2 * q * (1 - q ^ (N - 1)) / (1 - q)) := by
  have hx_pos : 0 < x := lt_trans (pow_pos hq0 _) hx0
  obtain ⟨s, hs, hqs_lt, hx_le⟩ := exists_Ico_pow_bracket hN hx0 hx1
  obtain ⟨hs1, hsN⟩ := mem_Ico.mp hs
  have hstep : ∀ {a b c : ℝ}, 0 < a → a ≤ b → c ≤ a / b →
      |a - b| / (a + b) ≤ Real.exp (-2 * c) := fun {a b c} ha hab hc => by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
      show (b - a) / (a + b) = (1 - a / b) / (1 + a / b) by
        field_simp
        ring]
    exact (one_sub_div_one_add_le_exp_neg_two (div_nonneg ha.le hb.le)).trans
      (Real.exp_le_exp.mpr (by linarith))
  rw [Finset.abs_prod, ← Finset.prod_div_distrib, ← Finset.Ico_union_Ico_eq_Ico hs1 hsN.le,
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 1 s N)]
  have hleft : ∏ k ∈ Ico 1 s, (|x - q ^ k| / (x + q ^ k)) ≤
      ∏ k ∈ Ico 1 s, Real.exp (-2 * q ^ (s - k)) := by
    refine Finset.prod_le_prod₀
      (fun _ _ => div_nonneg (abs_nonneg _) (by positivity)) fun k hk => ?_
    have hks : k < s := (mem_Ico.mp hk).2
    refine hstep hx_pos (hx_le.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega))) ?_
    rw [le_div_iff₀ (pow_pos hq0 k), ← pow_add, Nat.sub_add_cancel hks.le]
    exact hqs_lt.le
  have hright : ∏ k ∈ Ico s N, (|x - q ^ k| / (x + q ^ k)) ≤
      ∏ k ∈ Ico s N, Real.exp (-2 * q ^ (k - s + 1)) := by
    refine Finset.prod_le_prod₀
      (fun _ _ => div_nonneg (abs_nonneg _) (by positivity)) fun k hk => ?_
    have hsk : s ≤ k := (mem_Ico.mp hk).1
    rw [abs_sub_comm, add_comm]
    refine hstep (pow_pos hq0 k)
      ((pow_le_pow_of_le_one hq0.le hq1.le hsk).trans hqs_lt.le) ?_
    rw [le_div_iff₀ hx_pos]
    calc q ^ (k - s + 1) * x
        ≤ q ^ (k - s + 1) * q ^ (s - 1) := mul_le_mul_of_nonneg_left hx_le (pow_pos hq0 _).le
      _ = q ^ k := by
        rw [← pow_add]
        congr 1
        omega
  calc (∏ k ∈ Ico 1 s, (|x - q ^ k| / (x + q ^ k))) *
        (∏ k ∈ Ico s N, (|x - q ^ k| / (x + q ^ k)))
      ≤ (∏ k ∈ Ico 1 s, Real.exp (-2 * q ^ (s - k))) *
          (∏ k ∈ Ico s N, Real.exp (-2 * q ^ (k - s + 1))) :=
        mul_le_mul hleft hright
          (Finset.prod_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by positivity))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = Real.exp (-2 * ((∑ k ∈ Ico 1 s, q ^ (s - k)) + ∑ k ∈ Ico s N, q ^ (k - s + 1))) := by
        rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum,
          ← mul_add]
    _ ≤ Real.exp (-2 * q * (1 - q ^ (N - 1)) / (1 - q)) := Real.exp_le_exp.mpr <| by
        have hsum_ge := newman_Ico_sum_geom_ge hq0 hq1 hs1 hsN
        rw [show -2 * q * (1 - q ^ (N - 1)) / (1 - q) =
          -2 * (q * (1 - q ^ (N - 1)) / (1 - q)) by ring]
        linarith

/-! ### 2. Real Newman rational approximation of `|x|` -/

/-- Newman node polynomial `∏ k ∈ Ico 1 n, (X + C (ξ ^ k))`. -/
@[expose] noncomputable def newmanNodePoly (n : ℕ) (ξ : ℝ) : ℝ[X] :=
  ∏ k ∈ Ico 1 n, (X + C (ξ ^ k))

/-- Even degree-`≤ n` numerator `X * (p(X) - p(-X))` for `|x|`. -/
@[expose] noncomputable def newmanAbsNum (n : ℕ) (ξ : ℝ) : ℝ[X] :=
  X * (newmanNodePoly n ξ - (newmanNodePoly n ξ).comp (-X))

/-- Even degree-`≤ n` denominator `p(X) + p(-X)`, strictly positive on `ℝ` for `0 < ξ`. -/
@[expose] noncomputable def newmanAbsDen (n : ℕ) (ξ : ℝ) : ℝ[X] :=
  newmanNodePoly n ξ + (newmanNodePoly n ξ).comp (-X)

/-- Newman's rational approximant to `|x|` at `ξ = exp (-1 / √n)`. -/
@[expose] noncomputable def newmanAbsRat (n : ℕ) (x : ℝ) : ℝ :=
  let ξ := Real.exp (-1 / Real.sqrt n)
  (newmanAbsNum n ξ).eval x / (newmanAbsDen n ξ).eval x

private theorem eval_newmanAbsNum (n : ℕ) (ξ x : ℝ) :
    (newmanAbsNum n ξ).eval x =
      x * ((newmanNodePoly n ξ).eval x - (newmanNodePoly n ξ).eval (-x)) := by
  simp [newmanAbsNum]

private theorem eval_newmanAbsDen (n : ℕ) (ξ x : ℝ) :
    (newmanAbsDen n ξ).eval x =
      (newmanNodePoly n ξ).eval x + (newmanNodePoly n ξ).eval (-x) := by
  simp [newmanAbsDen]

private theorem nat_le_sqrt_of_sq_le {k n : ℕ} (h : k ^ 2 ≤ n) : (k : ℝ) ≤ Real.sqrt n :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast h)

/-- Structural, positivity, and parity properties of Newman's real rational approximant
`(newmanAbsNum n ξ, newmanAbsDen n ξ)` to `|x|`. -/
structure NewmanAbsSpec (n : ℕ) (ξ : ℝ) : Prop where
  /-- The numerator has degree at most `n`. -/
  natDegree_num_le : (newmanAbsNum n ξ).natDegree ≤ n
  /-- The denominator has degree at most `n`. -/
  natDegree_den_le : (newmanAbsDen n ξ).natDegree ≤ n
  /-- Global positive lower bound `2 * ξ ^ (n * (n - 1) / 2)` on the denominator. -/
  den_floor : ∀ x : ℝ, 2 * ξ ^ (n * (n - 1) / 2) ≤ (newmanAbsDen n ξ).eval x
  /-- The denominator is strictly positive everywhere on `ℝ`. -/
  den_pos : ∀ x : ℝ, 0 < (newmanAbsDen n ξ).eval x
  /-- The numerator is nonnegative everywhere on `ℝ`. -/
  num_nonneg : ∀ x : ℝ, 0 ≤ (newmanAbsNum n ξ).eval x
  /-- The numerator is an even polynomial. -/
  num_even : ∀ x : ℝ, (newmanAbsNum n ξ).eval (-x) = (newmanAbsNum n ξ).eval x
  /-- The denominator is an even polynomial. -/
  den_even : ∀ x : ℝ, (newmanAbsDen n ξ).eval (-x) = (newmanAbsDen n ξ).eval x

/-- Degree bounds, global floor `2 * ξ ^ (n * (n - 1) / 2)`, nonnegativity, and parity for
`(newmanAbsNum n ξ, newmanAbsDen n ξ)`. -/
theorem newmanAbs_props (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : NewmanAbsSpec n ξ := by
  have hp_deg : (newmanNodePoly n ξ).natDegree ≤ (Ico 1 n).card := by
    rw [newmanNodePoly]
    nat_degree
  have hcard : (Ico 1 n).card = n - 1 := Nat.card_Ico 1 n
  have hp_coeff : ∀ j, 0 ≤ (newmanNodePoly n ξ).coeff j := by
    rw [show newmanNodePoly n ξ = ∏ k ∈ Ico 1 n, (C (1 : ℝ) * X + C (ξ ^ k)) by
      simp [newmanNodePoly]]
    exact coeff_nonneg_linear_prod (Ico 1 n) (fun _ => 1) (fun k => ξ ^ k)
      (fun _ _ => by norm_num) (fun k _ => (pow_pos hξ k).le)
  have hp_c0 : (newmanNodePoly n ξ).coeff 0 = ξ ^ (n * (n - 1) / 2) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, newmanNodePoly, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [Finset.prod_pow_eq_pow_sum, sum_Ico_one]
  have hfloor : ∀ x : ℝ, 2 * ξ ^ (n * (n - 1) / 2) ≤ (newmanAbsDen n ξ).eval x := fun x =>
    hp_c0 ▸ eval_add_comp_neg_X_ge hp_coeff x
  refine ⟨?_, ?_, hfloor,
    fun x => lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hξ _)) (hfloor x),
    eval_X_mul_sub_comp_neg_X_nonneg hp_coeff, ?_, ?_⟩
  · cases n with
    | zero => simp [newmanAbsNum, newmanNodePoly]
    | succ m =>
      rw [newmanAbsNum]
      nat_degree
  · rw [newmanAbsDen]
    nat_degree
  · intro x
    simp only [newmanAbsNum, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      eval_comp_neg_X, neg_neg]
    ring
  · intro x
    simp only [newmanAbsDen, Polynomial.eval_add, eval_comp_neg_X, neg_neg]
    ring

private theorem eval_newmanNodePoly_pos_neg (n : ℕ) {q x : ℝ} (hq0 : 0 < q) (hx0 : 0 ≤ x) :
    (newmanNodePoly n q).eval x = ∏ k ∈ Ico 1 n, (x + q ^ k) ∧
    (newmanNodePoly n q).eval (-x) = ∏ k ∈ Ico 1 n, (q ^ k - x) ∧
    0 < (newmanNodePoly n q).eval x := by
  have hpx : (newmanNodePoly n q).eval x = ∏ k ∈ Ico 1 n, (x + q ^ k) := by
    simp [newmanNodePoly, Polynomial.eval_prod]
  refine ⟨hpx, ?_, hpx ▸ Finset.prod_pos fun k _ => add_pos_of_nonneg_of_pos hx0 (pow_pos hq0 k)⟩
  simp only [newmanNodePoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_congr rfl fun _ _ => by ring

private theorem sub_newmanAbs_eq {n : ℕ} {q x : ℝ}
    (hden : (newmanNodePoly n q).eval x + (newmanNodePoly n q).eval (-x) ≠ 0) :
    x - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x =
      2 * x * (newmanNodePoly n q).eval (-x) /
        ((newmanNodePoly n q).eval x + (newmanNodePoly n q).eval (-x)) := by
  rw [eval_newmanAbsNum, eval_newmanAbsDen]
  field_simp [hden]
  ring

private theorem newmanAbs_error_small {n : ℕ} {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hsmall : x ≤ q ^ (n - 1)) :
    |x - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x| ≤ q ^ (n - 1) := by
  set p := newmanNodePoly n q
  obtain ⟨hpx, hpneg, hpx_pos⟩ := eval_newmanNodePoly_pos_neg n hq0 hx0
  have hfac : ∀ k ∈ Ico 1 n, 0 ≤ q ^ k - x := fun k hk =>
    sub_nonneg.mpr (hsmall.trans (pow_le_pow_of_le_one hq0.le hq1.le
      (Nat.le_sub_one_of_lt (mem_Ico.mp hk).2)))
  have hpneg_nonneg : 0 ≤ p.eval (-x) := hpneg ▸ Finset.prod_nonneg hfac
  have hpneg_le : p.eval (-x) ≤ p.eval x :=
    hpneg ▸ hpx ▸ Finset.prod_le_prod₀ hfac fun _ _ => by linarith
  have hden_pos : 0 < p.eval x + p.eval (-x) := by linarith
  rw [sub_newmanAbs_eq hden_pos.ne', abs_of_nonneg (by positivity), div_le_iff₀ hden_pos]
  nlinarith

/-- Generic error bound for `|x - x * (p(x) - p(-x)) / (p(x) + p(-x))|` on `[-1, 1]`
when `p(X) = ∏ k ∈ Ico 1 n, (X + C (q ^ k))` and `q ∈ (0, 1)`. -/
private theorem newmanAbs_error_of_q {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hhead : q ^ (n - 1) ≤ 3 * Real.exp (-Real.sqrt n))
    (hgeom : Real.sqrt n ≤ 2 * q * (1 - q ^ (n - 1)) / (1 - q))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x|) - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x| ≤
      3 * Real.exp (-Real.sqrt n) := by
  wlog hx0 : 0 ≤ x generalizing x
  · have hprops := newmanAbs_props n hq0
    simpa only [abs_neg, hprops.num_even x, hprops.den_even x] using
      this (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  rw [abs_of_nonneg hx0]
  by_cases hsmall : x ≤ q ^ (n - 1)
  · exact (newmanAbs_error_small hq0 hq1 hx0 hsmall).trans hhead
  push Not at hsmall
  set p := newmanNodePoly n q
  obtain ⟨hpx, hpneg, hpx_pos⟩ := eval_newmanNodePoly_pos_neg n hq0 hx0
  have hratio : |p.eval (-x)| / p.eval x ≤ Real.exp (-Real.sqrt n) := by
    rw [hpneg, hpx, abs_prod_sub_comm]
    refine (newman_Ico_ratio_le hq0 hq1 (by omega) hsmall hx.2).trans (Real.exp_le_exp.mpr ?_)
    rw [show -2 * q * (1 - q ^ (n - 1)) / (1 - q) = -(2 * q * (1 - q ^ (n - 1)) / (1 - q)) by ring]
    linarith
  have he_le : Real.exp (-Real.sqrt n) ≤ 1 / 3 := by
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt n := nat_le_sqrt_of_sq_le (k := 2) (by omega)
    calc Real.exp (-Real.sqrt n) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 3 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
        linarith [Real.add_one_le_exp (2 : ℝ)]
  have habs_le : |p.eval (-x)| ≤ Real.exp (-Real.sqrt n) * p.eval x :=
    (div_le_iff₀ hpx_pos).mp hratio
  have hden_ge : (2 / 3 : ℝ) * p.eval x ≤ p.eval x + p.eval (-x) := by
    nlinarith [neg_abs_le (p.eval (-x))]
  have hden_pos : 0 < p.eval x + p.eval (-x) := by nlinarith
  have h1 : 2 * x * |p.eval (-x)| ≤ 2 * (Real.exp (-Real.sqrt n) * p.eval x) := by
    nlinarith [hx.2, abs_nonneg (p.eval (-x))]
  rw [sub_newmanAbs_eq hden_pos.ne', abs_div, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hx0, abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  nlinarith [Real.exp_pos (-Real.sqrt n)]

/-- Uniform `3 * exp (-√n)` rational approximation of `|x|` on `[-1, 1]` for all `4 ≤ n`. -/
theorem abs_sub_newmanAbsRat_le {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x|) - newmanAbsRat n x| ≤ 3 * Real.exp (-Real.sqrt n) := by
  dsimp only [newmanAbsRat]
  set s := Real.sqrt n
  have hs2 : (2 : ℝ) ≤ s := nat_le_sqrt_of_sq_le (k := 2) (by omega)
  have hs_pos : 0 < s := by linarith
  have hu_half : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
  set q := Real.exp (-1 / s)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hs_pos)
  have hqn1 : q ^ (n - 1) = Real.exp (1 / s - s) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ← Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    ring
  have hhead : q ^ (n - 1) ≤ 3 * Real.exp (-s) := by
    rw [hqn1, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (by linarith : 1 / s ≤ 1)).trans (by linarith [Real.exp_one_lt_d9]))
      (Real.exp_pos _).le
  have hgeom : s ≤ 2 * q * (1 - q ^ (n - 1)) / (1 - q) := by
    have hq_lb : (s - 1 / 2) / (s + 1 / 2) ≤ q := by
      have h1 := one_sub_div_one_add_le_exp_neg_two (t := 1 / (2 * s)) (by positivity)
      rw [show (1 - 1 / (2 * s)) / (1 + 1 / (2 * s)) = (s - 1 / 2) / (s + 1 / 2) by
        field_simp, show -2 * (1 / (2 * s)) = -1 / s by field_simp] at h1
      exact h1
    have hq_mul := (div_le_iff₀ (by linarith : 0 < s + 1 / 2)).mp hq_lb
    have htail : q ^ (n - 1) ≤ 1 / 3 := by
      have hexp : (3 : ℝ) ≤ Real.exp (3 / 2) := by
        rw [show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_le_exp (3 / 4 : ℝ)]
      rw [hqn1, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact (Real.exp_le_exp.mpr (by linarith)).trans <|
        (Real.exp_neg (3 / 2)).le.trans (inv_anti₀ (by norm_num) hexp)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact newmanAbs_error_of_q hn hq0 hq1 hhead hgeom hx

/-! ### 3. Cleared-integer Newman rational approximation of `|x|` -/

/-- Cleared-integer node polynomial
`∏ k ∈ Ico 1 n, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))`. -/
@[expose] noncomputable def newmanIntNodePoly (n r : ℕ) : ℤ[X] :=
  ∏ k ∈ Ico 1 n, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))

/-- Cleared-integer degree-`≤ n` numerator for `|x|` at `r = Nat.sqrt n + 1`. -/
@[expose] noncomputable def newmanIntAbsNum (n : ℕ) : ℤ[X] :=
  let p := newmanIntNodePoly n (Nat.sqrt n + 1)
  X * (p - p.comp (-X))

/-- Cleared-integer degree-`≤ n` denominator for `|x|` at `r = Nat.sqrt n + 1`. -/
@[expose] noncomputable def newmanIntAbsDen (n : ℕ) : ℤ[X] :=
  let p := newmanIntNodePoly n (Nat.sqrt n + 1)
  p + p.comp (-X)

/-- Degree, coefficient, denominator-positivity, and uniform `3 * exp (-√n)` approximation bounds
for the cleared-integer Newman rational approximant `(newmanIntAbsNum n, newmanIntAbsDen n)` to
`|x|`. -/
structure NewmanIntAbsSpec (n : ℕ) : Prop where
  /-- The cleared-integer numerator has degree at most `n`. -/
  natDegree_num_le : (newmanIntAbsNum n).natDegree ≤ n
  /-- The cleared-integer denominator has degree at most `n`. -/
  natDegree_den_le : (newmanIntAbsDen n).natDegree ≤ n
  /-- Explicit bound on the absolute value of every numerator coefficient. -/
  coeff_num_natAbs_le :
    ∀ j : ℕ, ((newmanIntAbsNum n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)
  /-- Explicit bound on the absolute value of every denominator coefficient. -/
  coeff_den_natAbs_le :
    ∀ j : ℕ, ((newmanIntAbsDen n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)
  /-- The real-evaluated denominator is strictly positive everywhere on `ℝ`. -/
  den_pos : ∀ x : ℝ, 0 < ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x
  /-- Uniform `3 * exp (-√n)` error bound on `[-1, 1]`. -/
  approx_error_le :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - ((newmanIntAbsNum n).map (algebraMap ℤ ℝ)).eval x /
        ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x| ≤
        3 * Real.exp (-Real.sqrt n)

private theorem newmanIntAbs_deg_coeff {n : ℕ} (hn : 4 ≤ n) :
    (newmanIntAbsNum n).natDegree ≤ n ∧ (newmanIntAbsDen n).natDegree ≤ n ∧
    (∀ j : ℕ, ((newmanIntAbsNum n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntAbsDen n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)) := by
  set r := Nat.sqrt n + 1
  set p := newmanIntNodePoly n r
  have hp_deg : p.natDegree ≤ n - 1 := by
    have hcard : p.natDegree ≤ (Ico 1 n).card := by
      dsimp only [p]
      rw [newmanIntNodePoly]
      nat_degree
    simpa only [Nat.card_Ico] using hcard
  have hp_coeff_nonneg : ∀ j, 0 ≤ p.coeff j :=
    coeff_nonneg_linear_prod (Ico 1 n) (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg r) k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg (r - 1)) k)
  have hp_eval1 : (p.eval 1).natAbs ≤ 2 ^ (n - 1) * r ^ (n * (n - 1) / 2) := by
    have hev : p.eval 1 = ((∏ k ∈ Ico 1 n, (r ^ k + (r - 1) ^ k) : ℕ) : ℤ) := by
      simp [p, newmanIntNodePoly, Polynomial.eval_prod]
    rw [hev, Int.natAbs_natCast]
    calc ∏ k ∈ Ico 1 n, (r ^ k + (r - 1) ^ k)
        ≤ ∏ k ∈ Ico 1 n, (2 * r ^ k) := Finset.prod_le_prod fun k _ => by
          have := Nat.pow_le_pow_left (show r - 1 ≤ r by omega) k
          omega
      _ = 2 ^ (n - 1) * r ^ (n * (n - 1) / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
            Finset.prod_pow_eq_pow_sum, sum_Ico_one]
  have h2eval1 : 2 * (p.eval 1).natAbs ≤ 2 ^ n * r ^ (n * (n - 1) / 2) :=
    (Nat.mul_le_mul_left 2 hp_eval1).trans_eq <| by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine ⟨?_, ?_, fun j => (coeff_natAbs_X_mul_sub_comp_neg_X_le hp_coeff_nonneg j).trans h2eval1,
    fun j => (coeff_natAbs_add_comp_neg_X_le hp_coeff_nonneg j).trans h2eval1⟩
  · change (X * (p - p.comp (-X))).natDegree ≤ n
    nat_degree
  · change (p + p.comp (-X)).natDegree ≤ n
    nat_degree

private theorem newmanIntAbs_map_eval (n : ℕ) :
    (∀ x : ℝ, ((newmanIntAbsNum n).map (algebraMap ℤ ℝ)).eval x =
      ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (n * (n - 1) / 2) *
        (newmanAbsNum n ((Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ))).eval x) ∧
    (∀ x : ℝ, ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x =
      ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (n * (n - 1) / 2) *
        (newmanAbsDen n ((Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ))).eval x) := by
  set r := Nat.sqrt n + 1
  set q : ℝ := (Nat.sqrt n : ℝ) / (r : ℝ)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hmap_p : ∀ y : ℝ, ((newmanIntNodePoly n (Nat.sqrt n + 1)).map (algebraMap ℤ ℝ)).eval y =
      (r : ℝ) ^ (n * (n - 1) / 2) * (newmanNodePoly n q).eval y := fun y => by
    have hmp : (newmanIntNodePoly n (Nat.sqrt n + 1)).map (algebraMap ℤ ℝ) =
        ∏ k ∈ Ico 1 n, (C ((r : ℝ) ^ k) * X + C ((Nat.sqrt n : ℝ) ^ k)) := by
      simp [newmanIntNodePoly, r, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X]
    rw [hmp, newmanNodePoly, Polynomial.eval_prod, Polynomial.eval_prod, ← sum_Ico_one n,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, q,
      div_pow]
    field_simp [(pow_pos hr_pos k).ne']
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp only [newmanIntAbsNum, newmanAbsNum, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_sub, eval_comp_neg_X, hmap_p]
    ring
  · simp only [newmanIntAbsDen, newmanAbsDen, Polynomial.map_add, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_add, eval_comp_neg_X, hmap_p]
    ring

private theorem newmanIntAbs_q_exp_le {n : ℕ} (hn : 4 ≤ n) :
    0 < (Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) ∧
    (Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) < 1 ∧
    ((Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ)) ^ (n - 1) ≤ Real.exp (1 - Real.sqrt n) := by
  set r := Nat.sqrt n + 1
  set q : ℝ := (Nat.sqrt n : ℝ) / (r : ℝ)
  have hsqrt_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : Nat.sqrt n < r))
  refine ⟨hq0, hq1, ?_⟩
  have hq_le_exp : q ≤ Real.exp (-(1 / (r : ℝ))) := by
    have hq_sub : q = -(1 / (r : ℝ)) + 1 := by
      dsimp only [q, r]
      push_cast
      field_simp
      ring
    exact hq_sub ▸ Real.add_one_le_exp _
  calc q ^ (n - 1)
      ≤ (Real.exp (-(1 / (r : ℝ)))) ^ (n - 1) := pow_le_pow_left₀ hq0.le hq_le_exp _
    _ = Real.exp (-(((n - 1 : ℕ) : ℝ) / (r : ℝ))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    _ ≤ Real.exp (1 - Real.sqrt n) := Real.exp_le_exp.mpr <| by
      rw [neg_le, neg_sub, le_div_iff₀ hr_pos]
      have hn1 : ((n - 1 : ℕ) : ℝ) = Real.sqrt n ^ 2 - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
        nat_le_sqrt_of_sq_le (by simpa [sq] using Nat.sqrt_le n)
      have hr_cast : (r : ℝ) = (Nat.sqrt n : ℝ) + 1 := by
        push_cast [r]
        ring
      have hs1 : (1 : ℝ) ≤ Real.sqrt n := by cast_linarith [hsqrt_ge2, hsq_le]
      rw [hn1]
      nlinarith

private theorem newmanIntAbs_q_bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < (Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) ∧
    (Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) < 1 ∧
    ((Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ)) ^ (n - 1) ≤ 3 * Real.exp (-Real.sqrt n) ∧
    Real.sqrt n ≤
      2 * ((Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ)) *
        (1 - ((Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ)) ^ (n - 1)) /
        (1 - (Nat.sqrt n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ)) := by
  set r := Nat.sqrt n + 1
  set q : ℝ := (Nat.sqrt n : ℝ) / (r : ℝ)
  have hsqrt_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨hq0, hq1, hq_exp⟩ := newmanIntAbs_q_exp_le hn
  set s := Real.sqrt n
  have hr_gt_s : s < (r : ℝ) :=
    (Real.sqrt_lt' hr_pos).mpr (by exact_mod_cast (by simpa [r, sq] using Nat.lt_succ_sqrt n))
  have hhead : q ^ (n - 1) ≤ 3 * Real.exp (-s) := by
    refine hq_exp.trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  refine ⟨hq0, hq1, hhead, ?_⟩
  rw [two_mul_rat_geom_eq (r := r) (N := n - 1) (by omega) (by simp [q, r])]
  by_cases hn4 : n = 4
  · subst hn4
    have hsq2 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
    have hs_eq : s = 2 := by
      rw [show s = Real.sqrt (2 ^ 2) by
        dsimp only [s]
        norm_num, Real.sqrt_sq (by norm_num)]
    simp only [hs_eq, q, r, hsq2]
    norm_num
  have htail : q ^ (n - 1) ≤ 1 / 4 := by
    by_cases hn9 : n < 9
    · have hsq2 : Nat.sqrt n = 2 :=
        Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr (by omega)) (Nat.sqrt_lt.mpr (by omega))
      simp only [q, r, hsq2]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 4 ≤ n - 1)).trans
        (by norm_num)
    · have hs3 : (3 : ℝ) ≤ s := nat_le_sqrt_of_sq_le (k := 3) (by omega)
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact hq_exp.trans <| (Real.exp_le_exp.mpr (by linarith)).trans <|
        (Real.exp_neg 2).le.trans (inv_anti₀ (by norm_num) hexp2)
  have hr_cast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by simp [r]
  cast_nlinarith [hr_gt_s, htail, hr_cast, show 2 ≤ r - 1 by omega]

/-- Cleared-`ℤ[X]` Newman rational approximation of `|x|` with `3 * exp (-√n)` error and explicit
degree and coefficient bounds for all `4 ≤ n`. -/
theorem abs_sub_newmanIntAbsRat_le {n : ℕ} (hn : 4 ≤ n) : NewmanIntAbsSpec n := by
  obtain ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den⟩ := newmanIntAbs_deg_coeff hn
  obtain ⟨hmap_num, hmap_den⟩ := newmanIntAbs_map_eval n
  obtain ⟨hq0, hq1, hhead, hgeom⟩ := newmanIntAbs_q_bounds hn
  have hscale_pos : (0 : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (n * (n - 1) / 2) :=
    pow_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  refine ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den,
    fun x => hmap_den x ▸ mul_pos hscale_pos ((newmanAbs_props n hq0).den_pos x),
    fun x hx => ?_⟩
  rw [hmap_num x, hmap_den x, mul_div_mul_left _ _ hscale_pos.ne']
  exact newmanAbs_error_of_q hn hq0 hq1 hhead hgeom hx

end Cslib.Analysis.Newman
