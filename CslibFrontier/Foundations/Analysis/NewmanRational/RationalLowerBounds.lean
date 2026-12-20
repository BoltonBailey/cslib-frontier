/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newman and Zolotarev–Gonchar Rational Approximation Lower Bounds

This module proves matching exponential lower bounds for degree-`≤ n` rational approximation of
`|x|` on `[-1, 1]` and `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]` via discrete geometric
root-exclusion over `ℂ` (left-half-plane Hurwitz root factorization).

## Main results

* `Cslib.Analysis.Newman.exp_neg_seven_sqrt_le_sup_abs_sub_rat`: Newman's `[Newman1964]`
  rational lower bound `(1 / 2) * exp (-7 * √n)` for `|x|` on `[-1, 1]` (sharpening the constant
  `9` to `7`).
* `Cslib.Analysis.Newman.exp_neg_eleven_le_sup_sign_sub_rat`: Zolotarev–Gonchar rational lower
  bound `exp (-11 * d / m)` for `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`, allowing poles in
  the dead zone `(-2 ^ (-m), 2 ^ (-m))` and outside `[-1, 1]`.

## Implementation notes

* Both lower bounds are driven by a single discrete Hurwitz estimate (`hurwitz_discrete_bound`)
  on a logarithmic grid `hurwitzGridPt δ h j = δ * exp (j * h)`.
* Factoring any nonzero `H : ℝ[X]` over `ℂ` shows that right-half-plane roots contribute
  `≤ 0` to `log (|H(x)| / |H(-x)|)` for `x > 0`, while each left-half-plane root `α` (with
  `α.re < 0`) excludes at most two grid indices `hurwitzBadIdx δ h (-α.re)` and contributes at
  most `72 / 10` to the Riemann-weighted sum over the remaining good indices.
* Naming the Hurwitz kernel (`hurwitzKernel`), logarithmic grid (`hurwitzGridPt`), split index
  (`hurwitzSplitIdx`), and left-half-plane root multiset (`negRealRoots`) keeps all internal
  statements free of `let`-bindings and eliminates duplicated degree/cardinality estimates.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
* A. A. Gonchar, *Zolotarev problems connected with rational functions*, *Mat. Sb.* 78 (1969)
  (locator not verified against primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-! ### 1. Discrete Hurwitz kernel and single-root Riemann-sum bounds -/

section HurwitzKernel

/-- The Hurwitz log-ratio kernel `log ((exp t + 1) / (exp t - 1))` for `t > 0`. -/
private noncomputable def hurwitzKernel (t : ℝ) : ℝ :=
  Real.log ((Real.exp t + 1) / (Real.exp t - 1))

/-- Logarithmic grid point `δ * exp (j * h)` on `[δ, 1]`. -/
private noncomputable def hurwitzGridPt (δ h : ℝ) (j : ℕ) : ℝ :=
  δ * Real.exp ((j : ℝ) * h)

/-- Index bracketing a positive root abscissa `r` on the logarithmic grid `δ * exp (j * h)`. -/
private noncomputable def hurwitzSplitIdx (δ h r : ℝ) : ℕ :=
  if r < δ then 0 else Nat.floor (Real.log (r / δ) / h)

/-- At most two grid indices excluded around the root abscissa `r`. -/
private noncomputable def hurwitzBadIdx (δ h r : ℝ) : Finset ℕ :=
  {hurwitzSplitIdx δ h r, hurwitzSplitIdx δ h r + 1}

/-- Roots of `H : ℝ[X]` in the open left half-plane `{α : ℂ | α.re < 0}`. -/
private noncomputable def negRealRoots (H : ℝ[X]) : Multiset ℂ :=
  (H.map (algebraMap ℝ ℂ)).roots.filter (fun α : ℂ => α.re < 0)

/-- Grid indices in `range M` outside the excluded neighborhood of every left-half-plane root. -/
private noncomputable def hurwitzGoodIdx (H : ℝ[X]) (δ h : ℝ) (M : ℕ) : Finset ℕ :=
  (range M) \ (negRealRoots H).toFinset.biUnion (fun α => hurwitzBadIdx δ h (-α.re))

/-- Pointwise separation and Hurwitz kernel upper bounds for a single positive abscissa `r` at
grid index `j`. -/
private structure HurwitzRootBound (δ h r : ℝ) (j : ℕ) : Prop where
  ne : hurwitzGridPt δ h j ≠ r
  le_left : j < hurwitzSplitIdx δ h r →
    Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤
      hurwitzKernel (((hurwitzSplitIdx δ h r - j : ℕ) : ℝ) * h)
  le_right : hurwitzSplitIdx δ h r + 2 ≤ j →
    Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤
      hurwitzKernel (((j - hurwitzSplitIdx δ h r - 1 : ℕ) : ℝ) * h)

private theorem card_negRealRoots_le (H : ℝ[X]) : (negRealRoots H).card ≤ H.natDegree :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans <|
    (Polynomial.card_roots' _).trans_eq
      (Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective H)

private theorem log_factorial_ge (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * Real.log K - (K : ℝ) + 1 ≤ ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / m)
    rw [Real.log_div (by positivity) hm_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
    have h1 : (m : ℝ) * (((m : ℝ) + 1) / m - 1) = 1 := by
      field_simp
      ring
    push_cast at ih ⊢
    linarith

private theorem hurwitzKernel_nonneg {h : ℝ} (hh0 : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ hurwitzKernel ((k : ℝ) * h) := by
  have hexp : 1 < Real.exp ((k : ℝ) * h) :=
    Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr hk) hh0)
  exact Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))

private theorem hurwitz_single_side_small_le {h : ℝ} (hh0 : 0 < h) {K : ℕ} (hK1 : 1 ≤ K)
    (hKh_le : (K : ℝ) * h ≤ 1) :
    h * ∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h) ≤ 2 * Real.log 2 + 1 := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  -- Pointwise bound `hurwitzKernel (k * h) ≤ log 4 - log h - log k` for `k * h ≤ 1`.
  have hterm1 : ∀ k ∈ Icc 1 K,
      hurwitzKernel ((k : ℝ) * h) ≤ Real.log 4 - Real.log h - Real.log (k : ℝ) := fun k hk => by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
    have ht_pos : 0 < (k : ℝ) * h := mul_pos hk_pos hh0
    have ht_le1 : (k : ℝ) * h ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hk).2) hh0.le).trans hKh_le
    have hden_ge : (k : ℝ) * h ≤ Real.exp ((k : ℝ) * h) - 1 := by
      linarith [Real.add_one_le_exp ((k : ℝ) * h)]
    have hfrac : (Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1) ≤
        4 / ((k : ℝ) * h) :=
      div_le_div₀ (by norm_num) (by linarith [Real.exp_le_exp.mpr ht_le1, Real.exp_one_lt_d9])
        ht_pos hden_ge
    calc hurwitzKernel ((k : ℝ) * h)
        ≤ Real.log (4 / ((k : ℝ) * h)) :=
          Real.log_le_log (div_pos (by positivity) (by linarith)) hfrac
      _ = Real.log 4 - Real.log h - Real.log (k : ℝ) := by
          rw [Real.log_div (by norm_num) ht_pos.ne', Real.log_mul hk_pos.ne' hh0.ne']
          ring
  -- Sum over `1 ≤ k ≤ K` and cancel `K * log K` against `log (K!)` via `log_factorial_ge`.
  have hsum1 : ∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h) ≤
      (K : ℝ) * (2 * Real.log 2 - Real.log h) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
    calc ∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h)
        ≤ ∑ k ∈ Icc 1 K, (Real.log 4 - Real.log h - Real.log (k : ℝ)) := Finset.sum_le_sum hterm1
      _ = (K : ℝ) * (2 * Real.log 2 - Real.log h) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, hlog4]
          ring
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hu_pos : 0 < (K : ℝ) * h := mul_pos hK_pos hh0
  have hulog : -((K : ℝ) * h * (Real.log K + Real.log h)) + (K : ℝ) * h ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
    rw [one_div, Real.log_inv, Real.log_mul hK_pos.ne' hh0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
    have hrhs : (K : ℝ) * h * (((K : ℝ) * h)⁻¹ - 1) = 1 - (K : ℝ) * h := by field_simp
    linarith
  have hfac := log_factorial_ge K hK1
  have hlog2 := Real.log_two_gt_d9
  nlinarith

private theorem hurwitz_tail_term_le {t : ℝ} (ht : 1 < t) :
    hurwitzKernel t ≤ (54 / 17 : ℝ) * Real.exp (-t) := by
  have hexp_gt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr (by linarith)
  have hlog_le : hurwitzKernel t ≤ 2 / (Real.exp t - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < Real.exp t + 1) (by linarith : 0 < Real.exp t - 1))
    have h2 : (Real.exp t + 1) / (Real.exp t - 1) - 1 = 2 / (Real.exp t - 1) := by
      field_simp [sub_ne_zero.mpr hexp_gt1.ne']
      ring
    rwa [h2] at h1
  have hden_ge : (17 / 27 : ℝ) * Real.exp t ≤ Real.exp t - 1 := by
    linarith [Real.exp_le_exp.mpr ht.le, Real.exp_one_gt_d9]
  calc hurwitzKernel t
      ≤ 2 / (Real.exp t - 1) := hlog_le
    _ ≤ 2 / ((17 / 27 : ℝ) * Real.exp t) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    _ = (54 / 17 : ℝ) * Real.exp (-t) := by
        rw [Real.exp_neg]
        field_simp
        ring

private theorem hurwitz_single_side_tail_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) {K M : ℕ}
    (hK1h_gt : 1 < ((K : ℝ) + 1) * h) :
    h * ∑ k ∈ Ico (K + 1) (M + 1), hurwitzKernel ((k : ℝ) * h) ≤ 6 / 5 := by
  set r := Real.exp (-h)
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - r := by linarith
  have hsum_le : ∑ k ∈ Ico (K + 1) (M + 1), hurwitzKernel ((k : ℝ) * h) ≤
      (54 / 17 : ℝ) * ∑ k ∈ Ico (K + 1) (M + 1), r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkK : K + 1 ≤ k := (mem_Ico.mp hk).1
    have hkt : 1 < (k : ℝ) * h :=
      hK1h_gt.trans_le (mul_le_mul_of_nonneg_right (by cast_linarith [hkK]) hh0.le)
    refine (hurwitz_tail_term_le hkt).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 2
    ring
  have hgeom : ∑ k ∈ Ico (K + 1) (M + 1), r ^ k ≤ r ^ (K + 1) / (1 - r) := by
    rcases le_or_gt (K + 1) (M + 1) with hKM | hKM
    · rw [geom_sum_Ico' hr_lt1.ne hKM]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_pos (Real.exp_pos (-h)) (M + 1)]) hden_pos.le
    · rw [Finset.Ico_eq_empty_of_le hKM.le, Finset.sum_empty]
      exact div_nonneg (pow_nonneg (Real.exp_pos _).le _) hden_pos.le
  have hdiv_h : h / (1 - r) ≤ 101 / 100 := by
    have h1 : h / (1 - r) ≤ 1 + h := by
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    linarith
  have heK1 : r ^ (K + 1) ≤ 10 / 27 := calc
    r ^ (K + 1) = Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by cast_linarith [hK1h_gt])
    _ ≤ 10 / 27 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
  have hprod : (54 / 17 : ℝ) * (h / (1 - r)) * r ^ (K + 1) ≤ 6 / 5 := by
    have h2 := mul_le_mul (by linarith : (54 / 17 : ℝ) * (h / (1 - r)) ≤ (54 / 17) * (101 / 100))
      heK1 (pow_nonneg (Real.exp_pos _).le _) (by norm_num)
    linarith
  have hmain := mul_le_mul_of_nonneg_left
    (hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by norm_num))) hh0.le
  have hre : h * ((54 / 17 : ℝ) * (r ^ (K + 1) / (1 - r))) =
      (54 / 17 : ℝ) * (h / (1 - r)) * r ^ (K + 1) := by ring
  linarith

private theorem hurwitz_single_side_sum_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (M : ℕ) :
    h * ∑ k ∈ Icc 1 M, hurwitzKernel ((k : ℝ) * h) ≤ 36 / 10 := by
  set K := Nat.floor (1 / h)
  have hK1 : 1 ≤ K := Nat.le_floor ((le_div_iff₀ hh0).mpr (by cast_linarith [hh1]))
  have hKh_le : (K : ℝ) * h ≤ 1 := (le_div_iff₀ hh0).mp (Nat.floor_le (by positivity))
  have hK1h_gt : 1 < ((K : ℝ) + 1) * h := (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (1 / h))
  have hsub : Icc 1 M ⊆ Icc 1 K ∪ Ico (K + 1) (M + 1) := fun k hk => by
    simp only [mem_union, mem_Icc, mem_Ico] at hk ⊢
    omega
  have hdisj : Disjoint (Icc 1 K) (Ico (K + 1) (M + 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [mem_Icc, mem_Ico] at h1 h2
    omega
  have hsum : ∑ k ∈ Icc 1 M, hurwitzKernel ((k : ℝ) * h) ≤
      (∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h)) +
        ∑ k ∈ Ico (K + 1) (M + 1), hurwitzKernel ((k : ℝ) * h) := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hurwitzKernel_nonneg hh0 ?_
    simp only [mem_union, mem_Icc, mem_Ico] at hk
    omega
  have h1 := hurwitz_single_side_small_le hh0 hK1 hKh_le
  have h2 := hurwitz_single_side_tail_le (M := M) hh0 hh1 hK1h_gt
  have hmul := mul_le_mul_of_nonneg_left hsum hh0.le
  linarith [Real.log_two_lt_d9]

private theorem log_add_div_abs_sub_le_of_ratio {a b v : ℝ} (hb : 0 < b) (hv1 : 1 < v)
    (hba : b < a) (hratio : v ≤ a / b) :
    Real.log ((a + b) / |a - b|) ≤ Real.log ((v + 1) / (v - 1)) := by
  have heq : (a + b) / |a - b| = (a / b + 1) / (a / b - 1) := by
    rw [abs_of_pos (sub_pos.mpr hba)]
    field_simp
  rw [heq]
  have hu1 : 1 < a / b := hv1.trans_le hratio
  exact Real.log_le_log (div_pos (by linarith) (by linarith))
    ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))

private theorem hurwitz_single_root_ptwise {δ h r : ℝ} (hδ : 0 < δ) (hh0 : 0 < h) (hr : 0 < r)
    {j : ℕ} (hj_not : j ∉ hurwitzBadIdx δ h r) : HurwitzRootBound δ h r j := by
  set j₀ := hurwitzSplitIdx δ h r
  set x := hurwitzGridPt δ h j
  have hx_pos : 0 < x := mul_pos hδ (Real.exp_pos _)
  have hgrid_add : ∀ a b : ℕ, hurwitzGridPt δ h (a + b) =
      Real.exp ((a : ℝ) * h) * hurwitzGridPt δ h b := fun a b => by
    simp only [hurwitzGridPt, Nat.cast_add, add_mul, Real.exp_add]
    ring
  have hnot : j ≠ j₀ ∧ j ≠ j₀ + 1 := by
    simpa only [hurwitzBadIdx, mem_insert, mem_singleton, not_or] using hj_not
  have hr_lt_next : r < hurwitzGridPt δ h (j₀ + 1) := by
    dsimp only [j₀, hurwitzSplitIdx, hurwitzGridPt]
    split_ifs with hrd
    · have : (1 : ℝ) < Real.exp (((0 + 1 : ℕ) : ℝ) * h) :=
        Real.one_lt_exp_iff.mpr (by simpa using hh0)
      nlinarith
    · rw [← div_lt_iff₀' hδ, ← Real.log_lt_iff_lt_exp (div_pos hr hδ)]
      push_cast
      exact (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)
  rcases (by omega : j < j₀ ∨ j₀ + 2 ≤ j) with hlt | hge
  · have hj0_le : hurwitzGridPt δ h j₀ ≤ r := by
      dsimp only [j₀, hurwitzSplitIdx, hurwitzGridPt] at hlt ⊢
      split_ifs at hlt ⊢ with hrd
      · omega
      · rw [← le_div_iff₀' hδ, ← Real.le_log_iff_exp_le (div_pos hr hδ)]
        exact (le_div_iff₀ hh0).mp (Nat.floor_le (div_nonneg
          (Real.log_nonneg ((one_le_div hδ).mpr (not_lt.mp hrd))) hh0.le))
    have hexp1 : 1 < Real.exp (((j₀ - j : ℕ) : ℝ) * h) :=
      Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hh0)
    have hmul : Real.exp (((j₀ - j : ℕ) : ℝ) * h) * x = hurwitzGridPt δ h j₀ := by
      rw [← hgrid_add (j₀ - j) j, Nat.sub_add_cancel hlt.le]
    have hxj_lt : x < r := by nlinarith
    refine ⟨hxj_lt.ne, fun _ => ?_, fun h => by omega⟩
    rw [add_comm x r, abs_sub_comm x r]
    exact log_add_div_abs_sub_le_of_ratio hx_pos hexp1 hxj_lt
      ((le_div_iff₀ hx_pos).mpr (by linarith))
  · have hexp1 : 1 < Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) :=
      Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hh0)
    have hmul : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) * hurwitzGridPt δ h (j₀ + 1) = x := by
      rw [← hgrid_add (j - j₀ - 1) (j₀ + 1), show j - j₀ - 1 + (j₀ + 1) = j by omega]
    have hr_lt : r < x := by nlinarith [mul_pos hδ (Real.exp_pos (((j₀ + 1 : ℕ) : ℝ) * h))]
    refine ⟨hr_lt.ne', fun h => by omega, fun _ => ?_⟩
    exact log_add_div_abs_sub_le_of_ratio hr hexp1 hr_lt
      ((le_div_iff₀ hr).mpr (by nlinarith [Real.exp_pos (((j - j₀ - 1 : ℕ) : ℝ) * h)]))

private theorem hurwitz_sum_le_of_inj_bound {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    {T : Finset ℕ} {f : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℕ}
    (hpt : ∀ j ∈ T, f j ≤ hurwitzKernel ((φ j : ℝ) * h))
    (hinj : Set.InjOn φ T) (himg : ∀ j ∈ T, φ j ∈ Icc 1 B) :
    h * ∑ j ∈ T, f j ≤ 36 / 10 := by
  have hle : ∑ j ∈ T, f j ≤ ∑ k ∈ Icc 1 B, hurwitzKernel ((k : ℝ) * h) := calc
    ∑ j ∈ T, f j ≤ ∑ j ∈ T, hurwitzKernel ((φ j : ℝ) * h) := Finset.sum_le_sum hpt
    _ = ∑ k ∈ T.image φ, hurwitzKernel ((k : ℝ) * h) :=
      (Finset.sum_image (f := fun k : ℕ => hurwitzKernel ((k : ℝ) * h)) hinj).symm
    _ ≤ ∑ k ∈ Icc 1 B, hurwitzKernel ((k : ℝ) * h) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr himg)
        fun k hk _ => hurwitzKernel_nonneg hh0 (mem_Icc.mp hk).1
  exact (mul_le_mul_of_nonneg_left hle hh0.le).trans (hurwitz_single_side_sum_le hh0 hh1 B)

private theorem hurwitz_single_root_sum_le {δ h r : ℝ} (hδ : 0 < δ) (hh0 : 0 < h)
    (hh1 : h ≤ 1 / 100) (hr : 0 < r) {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ (range M) \ hurwitzBadIdx δ h r) :
    (∀ j ∈ S, hurwitzGridPt δ h j ≠ r) ∧
    h * ∑ j ∈ S, Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤ 72 / 10 := by
  set j₀ := hurwitzSplitIdx δ h r
  have hpt : ∀ j ∈ S, HurwitzRootBound δ h r j := fun j hj =>
    hurwitz_single_root_ptwise hδ hh0 hr (Finset.mem_sdiff.mp (hS hj)).2
  refine ⟨fun j hj => (hpt j hj).ne, ?_⟩
  set S_L := S.filter (· < j₀)
  set S_R := S.filter (fun j => j₀ + 2 ≤ j)
  have hS_eq : S = S_L ∪ S_R := by
    ext j
    simp only [S_L, S_R, mem_union, mem_filter]
    refine ⟨fun hj => ?_, fun h => h.elim And.left And.left⟩
    have hnot := (Finset.mem_sdiff.mp (hS hj)).2
    simp only [hurwitzBadIdx, mem_insert, mem_singleton, not_or] at hnot
    by_cases hlt : j < j₀
    · exact Or.inl ⟨hj, hlt⟩
    · exact Or.inr ⟨hj, by omega⟩
  have hS_disj : Disjoint S_L S_R := Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [S_L, S_R, mem_filter] at h1 h2
    omega
  have hL := hurwitz_sum_le_of_inj_bound hh0 hh1 (B := max M j₀)
    (fun j hj => (hpt j (mem_filter.mp hj).1).le_left (mem_filter.mp hj).2)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      simp only [Finset.mem_coe, mem_filter] at hj₁ hj₂
      omega)
    (fun j hj => by
      simp only [mem_filter, mem_Icc] at hj ⊢
      omega)
  have hR := hurwitz_sum_le_of_inj_bound hh0 hh1 (B := M)
    (fun j hj => (hpt j (mem_filter.mp hj).1).le_right (mem_filter.mp hj).2)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      simp only [Finset.mem_coe, mem_filter] at hj₁ hj₂
      omega)
    (fun j hj => by
      have hjM := mem_range.mp (Finset.mem_sdiff.mp (hS (mem_filter.mp hj).1)).1
      simp only [mem_filter, mem_Icc] at hj ⊢
      omega)
  rw [hS_eq, Finset.sum_union hS_disj, mul_add]
  linarith

end HurwitzKernel

/-! ### 2. Complex factorization and master discrete Hurwitz bound -/

section HurwitzMaster

private theorem hurwitz_single_complex_root_le {x : ℝ} (hx : 0 < x) {α : ℂ}
    (hp1 : 0 < ‖(x : ℂ) - α‖) (hp2 : 0 < ‖((-x : ℝ) : ℂ) - α‖)
    (hAvoid : α.re < 0 → x ≠ -α.re) :
    Real.log (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖) ≤
      if α.re < 0 then Real.log ((x + (-α.re)) / |x - (-α.re)|) else 0 := by
  have hsq1 : ‖(x : ℂ) - α‖ ^ 2 = (x - α.re) ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  have hsq2 : ‖((-x : ℝ) : ℂ) - α‖ ^ 2 = (x + α.re) ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  split_ifs with hre
  · have habs : 0 < |x - (-α.re)| := abs_pos.mpr (sub_ne_zero.mpr (hAvoid hre))
    have hratio_sq : (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖) ^ 2 ≤
        ((x + (-α.re)) / |x - (-α.re)|) ^ 2 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_pos hp2) (sq_pos_of_pos habs),
        sq_abs, hsq1, hsq2]
      have h4 : 0 ≤ 4 * x * (-α.re) * α.im ^ 2 :=
        mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (sq_nonneg α.im)
      nlinarith
    have hnonneg : 0 ≤ (x + (-α.re)) / |x - (-α.re)| := div_nonneg (by linarith) habs.le
    exact Real.log_le_log (div_pos hp1 hp2) (by nlinarith)
  · exact Real.log_nonpos (div_nonneg hp1.le hp2.le)
      ((div_le_one hp2).mpr (by nlinarith [not_lt.mp hre]))

private theorem hurwitz_complex_factor_bound {H : ℝ[X]} (hH : H ≠ 0) {x : ℝ} (hx : 0 < x)
    (hHx : H.eval x ≠ 0)
    (hAvoid : ∀ α ∈ (H.map (algebraMap ℝ ℂ)).roots, α.re < 0 → x ≠ -α.re) :
    H.eval (-x) ≠ 0 ∧
    Real.log (|H.eval x| / |H.eval (-x)|) ≤
      ((negRealRoots H).map fun α => Real.log ((x + (-α.re)) / |x - (-α.re)|)).sum := by
  classical
  set Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  have hHc_ne : Hc ≠ 0 := Polynomial.map_ne_zero hH
  have hnorm_eval : ∀ u : ℝ, |H.eval u| = ‖Hc.eval (u : ℂ)‖ := fun u => by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact congrArg norm (Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := H) (x := u)).symm
  have hHneg_ne : H.eval (-x) ≠ 0 := fun h0 => by
    have hmem : ((-x : ℝ) : ℂ) ∈ Hc.roots := (Polynomial.mem_roots hHc_ne).mpr <| by
      rw [Polynomial.IsRoot, ← norm_eq_zero, ← hnorm_eval, h0, abs_zero]
    exact hAvoid _ hmem (by simpa using hx) (by simp)
  refine ⟨hHneg_ne, ?_⟩
  have hlead_pos : 0 < ‖Hc.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hHc_ne)
  have heval_norm : ∀ u : ℝ, |H.eval u| =
      ‖Hc.leadingCoeff‖ * (Hc.roots.map fun α => ‖(u : ℂ) - α‖).prod := fun u => by
    rw [hnorm_eval u, (IsAlgClosed.splits Hc).eval_eq_prod_roots (u : ℂ), norm_mul,
      Multiset.norm_prod, Multiset.map_map]
    rfl
  have hpos_pos : ∀ α ∈ Hc.roots, 0 < ‖(x : ℂ) - α‖ := fun α hα =>
    norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq => hHx <| abs_eq_zero.mp <| by
      rw [hnorm_eval, heq, (Polynomial.mem_roots hHc_ne).mp hα, norm_zero]
  have hpos_neg : ∀ α ∈ Hc.roots, 0 < ‖((-x : ℝ) : ℂ) - α‖ := fun α hα =>
    norm_pos_iff.mpr <| sub_ne_zero.mpr fun heq => by
      have hre : -x = α.re := by simpa using congrArg Complex.re heq
      by_cases h : α.re < 0
      · exact hAvoid α hα h (by linarith)
      · linarith
  have hpos_prod : ∀ {s : Multiset ℂ} {f : ℂ → ℝ}, (∀ α ∈ s, 0 < f α) → 0 < (s.map f).prod :=
    fun {_ _} hf => Multiset.prod_pos fun _ hy => by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
      exact hf α hα
  rw [heval_norm x, heval_norm (-x), mul_div_mul_left _ _ hlead_pos.ne']
  have hprod_bound : ∀ s : Multiset ℂ,
      (∀ α ∈ s, 0 < ‖(x : ℂ) - α‖ ∧ 0 < ‖((-x : ℝ) : ℂ) - α‖ ∧ (α.re < 0 → x ≠ -α.re)) →
      Real.log ((s.map fun α => ‖(x : ℂ) - α‖).prod / (s.map fun α => ‖((-x : ℝ) : ℂ) - α‖).prod) ≤
        ((s.filter fun α : ℂ => α.re < 0).map
          fun α => Real.log ((x + (-α.re)) / |x - (-α.re)|)).sum := fun s => by
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp
    | cons α s ih =>
      intro hs
      obtain ⟨ha1, ha2, ha3⟩ := hs α (Multiset.mem_cons_self α s)
      have hs' := fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
      have hα := hurwitz_single_complex_root_le hx ha1 ha2 ha3
      have ih' := ih hs'
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        mul_div_mul_comm, Real.log_mul (div_pos ha1 ha2).ne'
          (div_pos (hpos_prod fun β hβ => (hs' β hβ).1)
            (hpos_prod fun β hβ => (hs' β hβ).2.1)).ne', Multiset.filter_cons]
      split_ifs at hα ⊢
      · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
          Multiset.sum_singleton]
        linarith
      · simp only [zero_add]
        linarith
  exact hprod_bound Hc.roots fun α hα => ⟨hpos_pos α hα, hpos_neg α hα, hAvoid α hα⟩

private theorem hurwitz_good_sum_le {H : ℝ[X]} (hH : H ≠ 0) {δ h : ℝ} (hδ0 : 0 < δ)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) {M : ℕ} {f : ℝ → ℝ}
    (hx_mem : ∀ j ∈ range M, hurwitzGridPt δ h j ∈ Set.Icc δ 1)
    (hH_pos : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0)
    (hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x|) :
    h * ∑ j ∈ hurwitzGoodIdx H δ h M, f (hurwitzGridPt δ h j) ≤
      (H.natDegree : ℝ) * (72 / 10) := by
  classical
  set S_good := hurwitzGoodIdx H δ h M
  have hsub_root : ∀ α ∈ negRealRoots H, S_good ⊆ (range M) \ hurwitzBadIdx δ h (-α.re) :=
    fun α hα k hk => by
      simp only [S_good, hurwitzGoodIdx, Finset.mem_sdiff, Finset.mem_biUnion,
        Multiset.mem_toFinset] at hk ⊢
      exact ⟨hk.1, fun hmem => hk.2 ⟨α, hα, hmem⟩⟩
  -- Bound `f (x j)` pointwise by summing root contributions over `negRealRoots H`.
  have hpt : ∀ j ∈ S_good,
      f (hurwitzGridPt δ h j) ≤
        ((negRealRoots H).map fun α =>
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum := by
    intro j hj
    set x := hurwitzGridPt δ h j
    have hj_Icc := hx_mem j (Finset.mem_sdiff.mp hj).1
    have hHx : H.eval x ≠ 0 := hH_pos x hj_Icc
    have hAvoid_j : ∀ α ∈ (H.map (algebraMap ℝ ℂ)).roots, α.re < 0 → x ≠ -α.re := fun α hα hre =>
      (hurwitz_single_root_sum_le hδ0 hh0 hh1 (by linarith)
        (hsub_root α (Multiset.mem_filter.mpr ⟨hα, hre⟩))).1 j hj
    have hx_pos : 0 < x := mul_pos hδ0 (Real.exp_pos _)
    have hfac := hurwitz_complex_factor_bound hH hx_pos hHx hAvoid_j
    have hlog_f : f x ≤ Real.log (|H.eval x| / |H.eval (-x)|) := by
      rw [Real.le_log_iff_exp_le (div_pos (abs_pos.mpr hHx) (abs_pos.mpr hfac.1)),
        le_div_iff₀ (abs_pos.mpr hfac.1)]
      have hmul := mul_le_mul_of_nonneg_left (hH_rat x hj_Icc) (Real.exp_pos (f x)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hlog_f.trans hfac.2
  -- Swap the `S_good` and `negRealRoots H` sums directly by multiset induction.
  have hms_le : ∀ s : Multiset ℂ, (∀ α ∈ s, α ∈ negRealRoots H) →
      h * ∑ j ∈ S_good, (s.map fun α =>
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum ≤
        (s.card : ℝ) * (72 / 10) := fun s => by
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp
    | cons α s ih =>
      intro hs
      have hα_neg := hs α (Multiset.mem_cons_self α s)
      have hre : α.re < 0 := (Multiset.mem_filter.mp hα_neg).2
      have hroot := (hurwitz_single_root_sum_le hδ0 hh0 hh1 (by linarith)
        (hsub_root α hα_neg)).2
      have ih' := ih (fun β hβ => hs β (Multiset.mem_cons_of_mem hβ))
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, mul_add,
        Multiset.card_cons]
      cast_linarith [hroot, ih']
  calc h * ∑ j ∈ S_good, f (hurwitzGridPt δ h j)
      ≤ h * ∑ j ∈ S_good, ((negRealRoots H).map fun α =>
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hh0.le
    _ ≤ ((negRealRoots H).card : ℝ) * (72 / 10) := hms_le (negRealRoots H) (fun _ h => h)
    _ ≤ (H.natDegree : ℝ) * (72 / 10) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_negRealRoots_le H) (by norm_num)

/-- Master discrete Hurwitz bound: if `H ≠ 0` satisfies `|H(-x)| ≤ exp (-f x) * |H(x)|` on `[δ, 1]`
with `0 ≤ f x ≤ C_f`, then `h * ∑ j ∈ range M, f (δ * exp (j * h))` is bounded by
`2 * H.natDegree * h * C_f + (72 / 10) * H.natDegree` for `h = log (1 / δ) / M ≤ 1 / 100`. -/
private theorem hurwitz_discrete_bound {H : ℝ[X]} (hH : H ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ} {C_f : ℝ}
    (hf_nonneg : ∀ x ∈ Set.Icc δ 1, 0 ≤ f x)
    (hf_ub : ∀ x ∈ Set.Icc δ 1, f x ≤ C_f)
    (hH_pos : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0)
    (hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x|)
    (hh1 : Real.log (1 / δ) / (M : ℝ) ≤ 1 / 100) :
    (Real.log (1 / δ) / (M : ℝ)) *
        ∑ j ∈ range M, f (hurwitzGridPt δ (Real.log (1 / δ) / (M : ℝ)) j) ≤
      2 * (H.natDegree : ℝ) * (Real.log (1 / δ) / (M : ℝ)) * C_f +
        (H.natDegree : ℝ) * (72 / 10) := by
  classical
  set h := Real.log (1 / δ) / (M : ℝ)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hh0 : 0 < h := div_pos hlog_pos hM_pos
  have hC_nonneg : 0 ≤ C_f := (hf_nonneg δ ⟨le_rfl, hδ1.le⟩).trans (hf_ub δ ⟨le_rfl, hδ1.le⟩)
  have hx_mem : ∀ j ∈ range M, hurwitzGridPt δ h j ∈ Set.Icc δ 1 := fun j hj => by
    refine ⟨le_mul_of_one_le_right hδ0.le (Real.one_le_exp (by positivity)), ?_⟩
    have h1 : (j : ℝ) * h ≤ Real.log (1 / δ) := by
      dsimp only [h]
      rw [mul_div_assoc', div_le_iff₀ hM_pos]
      cast_nlinarith [mem_range.mp hj, hlog_pos]
    calc δ * Real.exp ((j : ℝ) * h)
        ≤ δ * Real.exp (Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hδ0.le
      _ = 1 := by rw [Real.exp_log (one_div_pos.mpr hδ0), mul_one_div_cancel hδ0.ne']
  set S_bad : Finset ℕ := (negRealRoots H).toFinset.biUnion (fun α => hurwitzBadIdx δ h (-α.re))
  have hS_bad_card : S_bad.card ≤ 2 * H.natDegree := calc
    S_bad.card
        ≤ ∑ α ∈ (negRealRoots H).toFinset, (hurwitzBadIdx δ h (-α.re)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _α ∈ (negRealRoots H).toFinset, 2 :=
        Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
    _ ≤ 2 * H.natDegree := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left 2 ((Multiset.toFinset_card_le _).trans (card_negRealRoots_le H))
  have hsplit : ∑ j ∈ range M, f (hurwitzGridPt δ h j) =
      (∑ j ∈ hurwitzGoodIdx H δ h M, f (hurwitzGridPt δ h j)) +
        ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j) := by
    dsimp only [hurwitzGoodIdx, S_bad]
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hbad_sum : h * ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j) ≤
      2 * (H.natDegree : ℝ) * h * C_f := by
    have hcard : ((range M) ∩ S_bad).card ≤ 2 * H.natDegree :=
      (Finset.card_le_card Finset.inter_subset_right).trans hS_bad_card
    have hsum_bad : ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j) ≤
        (2 * (H.natDegree : ℝ)) * C_f := calc
      ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j)
          ≤ ∑ _j ∈ (range M) ∩ S_bad, C_f :=
            Finset.sum_le_sum fun j hj => hf_ub _ (hx_mem j (Finset.mem_inter.mp hj).1)
      _ ≤ (2 * (H.natDegree : ℝ)) * C_f := by
            rw [Finset.sum_const, nsmul_eq_mul]
            cast_nlinarith [hcard, hC_nonneg]
    nlinarith
  have hgood_sum := hurwitz_good_sum_le hH hδ0 hh0 hh1 hx_mem hH_pos hH_rat
  rw [hsplit, mul_add]
  linarith

end HurwitzMaster

/-! ### 3. Newman (`|x|`) and Zolotarev–Gonchar (`sgn(x)`) rational lower bounds -/

section RationalLowerBounds

private theorem div_le_inv_hundred_of_ceil_le {L : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hle : Nat.ceil (100 * L) ≤ M) :
    L / (M : ℝ) ≤ 1 / 100 := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM) (by norm_num)]
  cast_linarith [Nat.le_ceil (100 * L), hle]

private theorem eval_mul_eval_neg_pos_of_ne_zero {q : ℝ[X]}
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < q.eval x * q.eval (-x) := by
  wlog hx0 : 0 ≤ x generalizing x
  · simpa only [neg_neg, mul_comm] using
      this (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hsub : Set.Icc (-x) x ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by linarith [hx.2]) hx.2
  have hcont := q.continuous.continuousOn.mono hsub
  by_contra hle
  push Not at hle
  rcases lt_or_gt_of_ne (hq0 (-x) (hsub ⟨le_rfl, by linarith⟩)) with h1 | h1
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by linarith : -x ≤ x) hcont ⟨h1.le, by nlinarith⟩
    exact hq0 c (hsub hc) hc0
  · obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc' (by linarith : -x ≤ x) hcont ⟨by nlinarith, h1.le⟩
    exact hq0 c (hsub hc) hc0

/-- Symmetrized Hurwitz test polynomial for a rational approximant `p / q` to `|x|`. -/
private noncomputable def newmanSymmPoly (p q : ℝ[X]) : ℝ[X] :=
  (p * q.comp (-X) + p.comp (-X) * q) + X * (C (2 : ℝ) * (q * q.comp (-X)))

private theorem newman_symm_poly_props {n : ℕ} {p q : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0)
    (hε_pos : 0 < ε) (hδ1 : 2 * ε < 1)
    (hall : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x|) - p.eval x / q.eval x| < ε) :
    newmanSymmPoly p q ≠ 0 ∧ (newmanSymmPoly p q).natDegree ≤ 2 * n + 1 ∧
      ∀ x ∈ Set.Icc (2 * ε) 1, 0 < (newmanSymmPoly p q).eval x ∧
        |(newmanSymmPoly p q).eval (-x)| ≤ (2 * ε / x) * |(newmanSymmPoly p q).eval x| := by
  have hH_deg : (newmanSymmPoly p q).natDegree ≤ 2 * n + 1 := by
    rw [newmanSymmPoly]
    nat_degree
  have hH_props : ∀ x ∈ Set.Icc (2 * ε) 1,
      0 < (newmanSymmPoly p q).eval x ∧
        |(newmanSymmPoly p q).eval (-x)| ≤ (2 * ε / x) * |(newmanSymmPoly p q).eval x| :=
    fun x hx => by
      have hx_pos : 0 < x := by linarith [hx.1]
      have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hnx_Icc : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      set B := 2 * (q.eval x * q.eval (-x))
      set r := (p.eval x / q.eval x + p.eval (-x) / q.eval (-x)) / 2
      have hB_pos : 0 < B := by linarith [eval_mul_eval_neg_pos_of_ne_zero hq0 hx_Icc]
      have h1 : |x - p.eval x / q.eval x| < ε := by simpa [abs_of_pos hx_pos] using hall x hx_Icc
      have h2 : |x - p.eval (-x) / q.eval (-x)| < ε := by
        simpa [abs_neg, abs_of_pos hx_pos] using hall (-x) hnx_Icc
      have herr : |x - r| < ε := by
        rw [abs_lt] at h1 h2 ⊢
        dsimp only [r]
        constructor <;> linarith
      have hHx_eq : (newmanSymmPoly p q).eval x = B * (r + x) := by
        simp only [newmanSymmPoly, B, r, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
        field_simp [hq0 x hx_Icc, hq0 (-x) hnx_Icc]
      have hHnx_eq : (newmanSymmPoly p q).eval (-x) = B * (r - x) := by
        simp only [newmanSymmPoly, B, r, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
        field_simp [hq0 x hx_Icc, hq0 (-x) hnx_Icc]
        ring
      have hlower : x < r + x := by linarith [(abs_lt.mp herr).2, hx.1]
      have hHx_pos : 0 < (newmanSymmPoly p q).eval x := hHx_eq ▸ mul_pos hB_pos (by linarith)
      refine ⟨hHx_pos, ?_⟩
      rw [abs_of_pos hHx_pos, hHnx_eq, abs_mul, abs_of_pos hB_pos, abs_sub_comm, hHx_eq,
        div_mul_eq_mul_div, le_div_iff₀ hx_pos]
      nlinarith [herr.le, mul_pos hB_pos hx_pos, show ε * x ≤ 2 * ε * (r + x) by nlinarith]
  have hH_ne : newmanSymmPoly p q ≠ 0 := fun h0 => by
    have := (hH_props 1 ⟨hδ1.le, le_rfl⟩).1
    simp [h0] at this
  exact ⟨hH_ne, hH_deg, hH_props⟩

private theorem exp_neg_seven_deg_zero {p q : ℝ[X]}
    (hp : p.natDegree ≤ 0) (hq : q.natDegree ≤ 0) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt ((0 : ℕ) : ℝ)) ≤
        |(|x|) - p.eval x / q.eval x| := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)]
  simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, Polynomial.eval_C]
  by_cases hc : p.coeff 0 / q.coeff 0 ≤ 1 / 2
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by
      rw [abs_one]
      exact (by linarith : (1 / 2 : ℝ) ≤ 1 - p.coeff 0 / q.coeff 0).trans (le_abs_self _)⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, by
      rw [abs_zero]
      exact (by linarith : (1 / 2 : ℝ) ≤ -(0 - p.coeff 0 / q.coeff 0)).trans (neg_le_abs _)⟩

/-- Newman's `[Newman1964]` rational approximation lower bound `(1 / 2) * exp (-7 * √n)` on `|x|`
(sharpening the constant `9` to `7`, proved via Hurwitz root factorization). -/
theorem exp_neg_seven_sqrt_le_sup_abs_sub_rat {n : ℕ} (p q : ℝ[X])
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt n) ≤ |(|x|) - p.eval x / q.eval x| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact exp_neg_seven_deg_zero hp hq
  by_contra hall
  push Not at hall
  set δ := Real.exp (-7 * Real.sqrt n)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set H := newmanSymmPoly p q
  have hδ_half : 2 * ((1 / 2 : ℝ) * δ) = δ := by ring
  obtain ⟨hH_ne, hH_deg, hH_props⟩ :=
    newman_symm_poly_props hp hq hq0 (by positivity) (hδ_half.symm ▸ hδ1) hall
  rw [hδ_half] at hH_props
  set L := Real.log (1 / δ)
  have hL_eq : L = 7 * Real.sqrt n := by
    dsimp only [L, δ]
    rw [one_div, ← Real.exp_neg, Real.log_exp]
    ring
  set M := Nat.ceil (100 * L) + 4 * (2 * n + 1) * Nat.ceil (L ^ 2) + 100
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  have hh1 : L / (M : ℝ) ≤ 1 / 100 := div_le_inv_hundred_of_ceil_le hM_ge1 (by omega)
  let f : ℝ → ℝ := fun x => Real.log (x / δ)
  have hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x| := fun x hx => by
    have hexp : Real.exp (-f x) = δ / x := by
      dsimp only [f]
      rw [Real.exp_neg, Real.exp_log (div_pos (lt_of_lt_of_le hδ0 hx.1) hδ0), inv_div]
    exact hexp ▸ (hH_props x hx).2
  have hmain := hurwitz_discrete_bound hH_ne hδ0 hδ1 hM_ge1
    (fun x hx => Real.log_nonneg ((one_le_div hδ0).mpr hx.1))
    (fun x hx => Real.log_le_log (div_pos (lt_of_lt_of_le hδ0 hx.1) hδ0)
      (div_le_div_of_nonneg_right hx.2 hδ0.le))
    (fun x hx => (hH_props x hx).1.ne') hH_rat hh1
  set h := L / (M : ℝ)
  have hLHS : h * ∑ j ∈ range M, f (hurwitzGridPt δ h j) = (L ^ 2 / 2) * (1 - 1 / (M : ℝ)) := by
    have hf_val : ∀ j ∈ range M, f (hurwitzGridPt δ h j) = (j : ℝ) * h := fun j _ => by
      simp only [f, hurwitzGridPt, mul_div_cancel_left₀ _ hδ0.ne', Real.log_exp]
    have hsum : (∑ j ∈ range M, (j : ℝ)) * 2 = (M : ℝ) * ((M : ℝ) - 1) := by
      rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, Finset.sum_range_id_mul_two,
        Nat.cast_mul, Nat.cast_sub hM_ge1, Nat.cast_one]
    rw [Finset.sum_congr rfl hf_val, ← Finset.sum_mul,
      show ∑ j ∈ range M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 by linarith]
    dsimp only [h]
    field_simp
  change h * ∑ j ∈ range M, f (hurwitzGridPt δ h j) ≤
    2 * (H.natDegree : ℝ) * h * L + (H.natDegree : ℝ) * (72 / 10) at hmain
  rw [hLHS] at hmain
  have hL2 : L ^ 2 = 49 * (n : ℝ) := by
    rw [hL_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
  have hM_ge_quad : 4 * (2 * (n : ℝ) + 1) * L ^ 2 ≤ (M : ℝ) := by
    cast_nlinarith [Nat.le_ceil (L ^ 2), show 4 * (2 * n + 1) * Nat.ceil (L ^ 2) ≤ M by omega]
  have hrem1 : (L ^ 2 / 2) * (1 / (M : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hM_pos]
    cast_nlinarith [hM_ge_quad, hn]
  have hrem2 : 2 * (H.natDegree : ℝ) * h * L ≤ 1 / 2 := by
    rw [show 2 * (H.natDegree : ℝ) * h * L = 2 * (H.natDegree : ℝ) * L ^ 2 / (M : ℝ) by
      dsimp only [h]
      ring, div_le_iff₀ hM_pos]
    cast_nlinarith [hM_ge_quad, hH_deg]
  cast_nlinarith [hmain, hL2, hrem1, hrem2, hH_deg, hn]

private theorem exp_neg_eleven_deg_zero {m : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ 0) (hq : q.natDegree ≤ 0) :
    ∃ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) ∧
      Real.exp (-11 * ((0 : ℕ) : ℝ) / (m : ℝ)) ≤ |(SignType.sign x : ℝ) - p.eval x / q.eval x| := by
  have h1_mem : 1 / (2 : ℝ) ^ m ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1 :=
    ⟨((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))).trans_eq abs_one.symm,
      abs_one.le⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, Polynomial.eval_C]
  by_cases hc : 0 ≤ p.coeff 0 / q.coeff 0
  · refine ⟨-1, by simpa only [abs_neg] using h1_mem, ?_⟩
    rw [sign_neg (by norm_num : (-1 : ℝ) < 0), SignType.coe_neg_one]
    exact (by linarith : (1 : ℝ) ≤ -(-1 - p.coeff 0 / q.coeff 0)).trans (neg_le_abs _)
  · refine ⟨1, h1_mem, ?_⟩
    rw [sign_pos one_pos, SignType.coe_one]
    exact (by linarith : (1 : ℝ) ≤ 1 - p.coeff 0 / q.coeff 0).trans (le_abs_self _)

/-- Zolotarev–Gonchar symmetrized test polynomial `(q + p) * (q - p)(-X)`. -/
private noncomputable def zolotarevPoly (p q : ℝ[X]) : ℝ[X] :=
  (q + p) * (q - p).comp (-X)

/-- If `|1 - a / b| < ε` with `b ≠ 0`, then `|b - a| < ε * |b|` and `(2 - ε) * |b| < |b + a|`. -/
private theorem abs_sub_and_add_of_div_approx {a b ε : ℝ} (hb : b ≠ 0) (h : |1 - a / b| < ε) :
    |b - a| < ε * |b| ∧ (2 - ε) * |b| < |b + a| := by
  have h1 : b - a = (1 - a / b) * b := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hb]
  have h2 : b + a = (1 + a / b) * b := by rw [add_mul, one_mul, div_mul_cancel₀ _ hb]
  rw [h1, h2, abs_mul, abs_mul]
  exact ⟨mul_lt_mul_of_pos_right h (abs_pos.mpr hb),
    mul_lt_mul_of_pos_right (by linarith [(abs_lt.mp h).2, le_abs_self (1 + a / b)])
      (abs_pos.mpr hb)⟩

private theorem zolotarev_poly_props {d : ℕ} {δ ε : ℝ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε_lt1 : ε < 1)
    (hq0 : ∀ x : ℝ, (δ ≤ |x| ∧ |x| ≤ 1) → q.eval x ≠ 0)
    (hall : ∀ x : ℝ, (δ ≤ |x| ∧ |x| ≤ 1) → |(SignType.sign x : ℝ) - p.eval x / q.eval x| < ε) :
    zolotarevPoly p q ≠ 0 ∧ (zolotarevPoly p q).natDegree ≤ 2 * d ∧
      ∀ x ∈ Set.Icc δ 1, (zolotarevPoly p q).eval x ≠ 0 ∧
        |(zolotarevPoly p q).eval (-x)| ≤ ε ^ 2 * |(zolotarevPoly p q).eval x| := by
  have hH_deg : (zolotarevPoly p q).natDegree ≤ 2 * d := by
    rw [zolotarevPoly]
    nat_degree
  have hH_props : ∀ x ∈ Set.Icc δ 1,
      (zolotarevPoly p q).eval x ≠ 0 ∧
        |(zolotarevPoly p q).eval (-x)| ≤ ε ^ 2 * |(zolotarevPoly p q).eval x| :=
    fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le hδ0 hx.1
      have hx_dom : δ ≤ |x| ∧ |x| ≤ 1 := (abs_of_pos hx_pos).symm ▸ hx
      have hnx_dom : δ ≤ |-x| ∧ |-x| ≤ 1 := by rwa [abs_neg]
      have hqx := hq0 x hx_dom
      have hqnx := hq0 (-x) hnx_dom
      have hqx_pos : 0 < |q.eval x| := abs_pos.mpr hqx
      have hqnx_pos : 0 < |q.eval (-x)| := abs_pos.mpr hqnx
      have herr_pos : |1 - p.eval x / q.eval x| < ε := by
        simpa [sign_pos hx_pos, SignType.coe_one] using hall x hx_dom
      have herr_neg : |1 - (-p.eval (-x)) / q.eval (-x)| < ε := by
        have h := hall (-x) hnx_dom
        rw [sign_neg (neg_lt_zero.mpr hx_pos), SignType.coe_neg_one] at h
        rwa [show 1 - (-p.eval (-x)) / q.eval (-x) = -(-1 - p.eval (-x) / q.eval (-x)) by ring,
          abs_neg]
      obtain ⟨hqp_sub, hqp_add⟩ := abs_sub_and_add_of_div_approx hqx herr_pos
      obtain ⟨hqpn_add, hqpn_sub⟩ := abs_sub_and_add_of_div_approx hqnx herr_neg
      simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hqpn_add hqpn_sub
      have hHx_lb : (2 - ε) ^ 2 * (|q.eval x| * |q.eval (-x)|) < |(zolotarevPoly p q).eval x| := by
        rw [show |(zolotarevPoly p q).eval x| =
          |q.eval x + p.eval x| * |q.eval (-x) - p.eval (-x)| by simp [zolotarevPoly, abs_mul]]
        linarith [mul_lt_mul'' hqp_add hqpn_sub (mul_nonneg (by linarith) hqx_pos.le)
          (mul_nonneg (by linarith) hqnx_pos.le)]
      have hHnx_ub : |(zolotarevPoly p q).eval (-x)| < ε ^ 2 * (|q.eval x| * |q.eval (-x)|) := by
        rw [show |(zolotarevPoly p q).eval (-x)| =
          |q.eval (-x) + p.eval (-x)| * |q.eval x - p.eval x| by simp [zolotarevPoly, abs_mul]]
        linarith [mul_lt_mul'' hqpn_add hqp_sub (abs_nonneg _) (abs_nonneg _)]
      refine ⟨abs_pos.mp (lt_of_le_of_lt (by positivity) hHx_lb), ?_⟩
      have hqq_le : |q.eval x| * |q.eval (-x)| ≤ |(zolotarevPoly p q).eval x| := by
        nlinarith [mul_pos hqx_pos hqnx_pos, show (1 : ℝ) < (2 - ε) ^ 2 by nlinarith]
      nlinarith [sq_nonneg ε]
  have hH_ne : zolotarevPoly p q ≠ 0 := fun h0 => by
    have := (hH_props 1 ⟨hδ1.le, le_rfl⟩).1
    simp [h0] at this
  exact ⟨hH_ne, hH_deg, hH_props⟩

/-- Zolotarev–Gonchar rational lower bound `exp (-11 * d / m)` on `sgn(x)` over
`[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`, allowing poles in the dead zone `(-2 ^ (-m), 2 ^ (-m))` and
outside `[-1, 1]` while requiring `q.eval x ≠ 0` on the two-interval domain. -/
theorem exp_neg_eleven_le_sup_sign_sub_rat {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (p q : ℝ[X])
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hq0 : ∀ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) → q.eval x ≠ 0) :
    ∃ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) ∧
      Real.exp (-11 * (d : ℝ) / (m : ℝ)) ≤ |(SignType.sign x : ℝ) - p.eval x / q.eval x| := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact exp_neg_eleven_deg_zero hp hq
  by_contra hall
  push Not at hall
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set ε := Real.exp (-11 * (d : ℝ) / (m : ℝ))
  have hε_lt1 : ε < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by cast_linarith [hd1]) hm_pos)
  set δ : ℝ := 1 / (2 : ℝ) ^ m
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  set H := zolotarevPoly p q
  obtain ⟨hH_ne, hH_deg, hH_props⟩ := zolotarev_poly_props hp hq hδ0 hδ1 hε_lt1 hq0 hall
  set L := Real.log (1 / δ)
  have hL_eq : L = (m : ℝ) * Real.log 2 := by
    dsimp only [L, δ]
    rw [one_div_one_div, Real.log_pow]
  have hL_pos : 0 < L := hL_eq ▸ mul_pos hm_pos (by linarith [Real.log_two_gt_d9])
  set C_f := 22 * (d : ℝ) / (m : ℝ)
  have hC_pos : 0 < C_f := by positivity
  set M := Nat.ceil (100 * L) + Nat.ceil (10 * (2 * d : ℝ) * L * C_f) + 100
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  have hh1 : L / (M : ℝ) ≤ 1 / 100 := div_le_inv_hundred_of_ceil_le hM_ge1 (by omega)
  have hrat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-C_f) * |H.eval x| := fun x hx => by
    have hexp : Real.exp (-C_f) = ε ^ 2 := by
      dsimp only [C_f, ε]
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    exact hexp ▸ (hH_props x hx).2
  have hmain := hurwitz_discrete_bound hH_ne hδ0 hδ1 hM_ge1 (f := fun _ => C_f)
    (fun _ _ => hC_pos.le) (fun _ _ => le_rfl) (fun x hx => (hH_props x hx).1) hrat hh1
  have hLHS : (L / (M : ℝ)) * ∑ _j ∈ range M, C_f = 22 * Real.log 2 * (d : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL_eq]
    dsimp only [C_f]
    field_simp
  change (L / (M : ℝ)) * ∑ _j ∈ range M, C_f ≤
    2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f + (H.natDegree : ℝ) * (72 / 10) at hmain
  rw [hLHS] at hmain
  have hrem : 2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f ≤ 1 / 5 := by
    rw [show 2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f =
      2 * (H.natDegree : ℝ) * L * C_f / (M : ℝ) by ring, div_le_iff₀ hM_pos]
    cast_nlinarith [Nat.le_ceil (10 * (2 * (d : ℝ)) * L * C_f),
      show Nat.ceil (10 * (2 * (d : ℝ)) * L * C_f) ≤ M by omega, hH_deg]
  have hlog2 := Real.log_two_gt_d9
  cast_nlinarith [hmain, hrem, hH_deg, hd1, hlog2]

end RationalLowerBounds

end Cslib.Analysis.Newman
