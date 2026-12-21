/-
Copyright (c) 2026 Davide Paglieri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coppersmith–Rivlin and generalized interior Ehlich–Zeller bounds

This module develops classical `ℝ[X]` approximation bounds for univariate real polynomials bounded
at the integer grid `{0, …, n}`:

1. **Coppersmith–Rivlin global bound**
   (`Cslib.ForMathlib.Polynomial.abs_eval_le_exp_coppersmith_rivlin`)
   [CoppersmithRivlin1992]: combining shifted consecutive-integer Lagrange interpolation (for
   `d < 60 * q`) with interpolation at the explicit quadratic integer nodes `j` (`j < q`) and
   `⌊j² / q⌋` (`j ≥ q`) yields `|p(x)| ≤ exp (120 * q) * B` on `[0, n]` whenever `d ≤ n` and
   `d ^ 2 ≤ q * n`.
2. **Generalized interior Ehlich–Zeller bound**
   (`Cslib.ForMathlib.Polynomial.abs_eval_le_eight_thirds_of_interior`)
   [EhlichZeller1964], [CoppersmithRivlin1992]: Ehlich–Zeller (for `8 * d ^ 2 ≤ 5 * n`) and
   Fejér-power damping (using `Polynomial.fejerKernel` and `Polynomial.fejerCosPoly` from
   `CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel`) combined with the
   Coppersmith–Rivlin global bound (for `5 * n < 8 * d ^ 2`) yield `|p(x₀)| ≤ (8 / 3) * B` on
   `[k / 2, n - k / 2]` whenever `1_000_000 * d ^ 2 ≤ n * k`.
3. **Interior derivative-degree bound**
   (`Cslib.ForMathlib.Polynomial.mul_mul_sq_le_of_deriv_at_interior`)
   [Paturi1992]: combining `Cslib.ForMathlib.Polynomial.abs_eval_le_eight_thirds_of_interior` with
   Bernstein's
   inequality on `[k / 2, n - k / 2]` (`Polynomial.sqrt_mul_abs_eval_derivative_le_Icc`) and the
   Nisan–Szegedy lemma (`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`) yields
   `n * k * δ ^ 2 ≤ 6_000_000 * B ^ 2 * d ^ 2` whenever `|p'(ξ)| ≥ δ` at an interior point
   `ξ ∈ [k - 1, n - k + 1]`.

## Main results

* `Cslib.ForMathlib.Polynomial.abs_eval_le_exp_coppersmith_rivlin`: Coppersmith–Rivlin global bound
  on `[0, n]`.
* `Cslib.ForMathlib.Polynomial.abs_eval_le_eight_thirds_of_interior`: generalized interior
  Ehlich–Zeller bound on
  `[k / 2, n - k / 2]`.
* `Cslib.ForMathlib.Polynomial.mul_mul_sq_le_of_deriv_at_interior`: interior derivative-degree
  inequality.

## References

* [D. Coppersmith, T. J. Rivlin, *The growth of polynomials bounded at equally spaced
  points*][CoppersmithRivlin1992]
* [H. Ehlich, K. Zeller, *Schwankung von Polynomen zwischen Gitterpunkten*][EhlichZeller1964]
* [R. Paturi, *On the degree of polynomials that approximate symmetric Boolean
  functions*][Paturi1992]
-/

public section

namespace Cslib.ForMathlib.Polynomial

open scoped BigOperators
open Finset _root_.Polynomial _root_.Real

/-! ### Section 1: Interior Maximum Bound via Interval Bernstein -/

private theorem abs_eval_deriv_le_half_max {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {a M ξ : ℝ} (ha : 0 ≤ a) (hda : 4 * (d : ℝ) ^ 2 ≤ a * ((N : ℝ) - a))
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), |p.eval x| ≤ M)
    (hξ : ξ ∈ Set.Icc a ((N : ℝ) - a)) :
    |p.derivative.eval ξ| ≤ M / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp), derivative_C, eval_zero, abs_zero]
    linarith [abs_nonneg (p.eval 0), hM 0 ⟨le_rfl, Nat.cast_nonneg N⟩]
  · have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp hM
      ⟨ha.trans hξ.1, hξ.2.trans (by linarith)⟩
    rw [sub_zero] at hbern
    have hsqrt : 2 * (d : ℝ) ≤ Real.sqrt (ξ * ((N : ℝ) - ξ)) :=
      (Real.le_sqrt (by positivity)
        (mul_nonneg (ha.trans hξ.1) (sub_nonneg.2 (hξ.2.trans (by linarith))))).mpr
        (by nlinarith only [hda, mul_nonneg (sub_nonneg.2 hξ.1) (sub_nonneg.2 hξ.2)])
    nlinarith only [mul_le_mul_of_nonneg_right hsqrt (abs_nonneg (p.derivative.eval ξ)), hbern,
      show (0 : ℝ) < d by exact_mod_cast hdpos]

/-- If the maximum of `|p|` on `[0, N]` is attained at an interior point
`x₀ ∈ [a + 1/2, N - a - 1/2]` with `4 * d^2 ≤ a * (N - a)`, then Bernstein's inequality forces
`|p(x₀)| ≤ (4 / 3) * B`. -/
private theorem abs_eval_le_four_thirds_mul_of_interior_max {d N : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {B : ℝ} (hB : ∀ j ≤ N, |p.eval (j : ℝ)| ≤ B)
    {a x₀ : ℝ} (ha : 0 ≤ a) (hda : 4 * (d : ℝ) ^ 2 ≤ a * ((N : ℝ) - a))
    (hx₀ : x₀ ∈ Set.Icc (a + 1 / 2) ((N : ℝ) - (a + 1 / 2)))
    (hmax : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), |p.eval x| ≤ |p.eval x₀|) :
    |p.eval x₀| ≤ (4 / 3 : ℝ) * B := by
  set j : ℕ := ⌊x₀ + 1 / 2⌋₊
  have hj_le : (j : ℝ) ≤ x₀ + 1 / 2 := Nat.floor_le (by linarith [hx₀.1])
  have hx_lt : x₀ + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ N := by exact_mod_cast hj_le.trans (by linarith [hx₀.2] : x₀ + 1 / 2 ≤ N)
  have hmvt := (convex_Icc a ((N : ℝ) - a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => p.eval y) (x := (j : ℝ)) (y := x₀)
    (fun y _ => (p.hasDerivAt y).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact abs_eval_deriv_le_half_max hp ha hda hmax hy)
    ⟨by linarith [hx_lt, hx₀.1], by linarith [hj_le, hx₀.2]⟩
    ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  simp only [Real.norm_eq_abs] at hmvt
  have hdiff : |x₀ - (j : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have htri : |p.eval x₀| ≤ |p.eval (j : ℝ)| + |p.eval x₀ - p.eval (j : ℝ)| := by
    simpa only [add_sub_cancel] using abs_add_le (p.eval (j : ℝ)) (p.eval x₀ - p.eval (j : ℝ))
  nlinarith only [hmvt, hdiff, htri, hB j hjN, abs_nonneg (p.eval x₀)]

/-! ### Section 2: Coppersmith–Rivlin Global Bound via Quadratic Integer Nodes -/

/-- The explicit Coppersmith–Rivlin quadratic integer node sequence:
`crNode q j = j` for `j < q` and `⌊j^2 / q⌋` for `j ≥ q`. -/
private def crNode (q j : ℕ) : ℕ :=
  if j < q then j else j * j / q

private theorem crNode_strictMono {q : ℕ} (hq : 1 ≤ q) : StrictMono (crNode q) := by
  intro i j hij
  unfold crNode
  split_ifs with hi hj hj
  · exact hij
  · exact hi.trans_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith))
  · omega
  · have hdiv : (i * i + q) / q ≤ j * j / q := Nat.div_le_div_right (by nlinarith)
    rw [Nat.add_div_right _ (by omega)] at hdiv
    omega

private theorem crNode_le_n {q d n j : ℕ} (hq : 1 ≤ q) (hdn : d ≤ n) (hd2 : d ^ 2 ≤ q * n)
    (hj : j ≤ d) : crNode q j ≤ n := by
  unfold crNode
  split_ifs
  · exact hj.trans hdn
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    nlinarith

private theorem abs_sub_le_abs_crNode_sub {q i j : ℕ} (hq : 1 ≤ q) :
    |(i : ℝ) - (j : ℝ)| ≤ |(crNode q i : ℝ) - (crNode q j : ℝ)| := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [abs_sub_comm] using this (le_of_not_ge hij)
  have hsub : j + crNode q i ≤ i + crNode q j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have := crNode_strictMono hq (show m < m + 1 by omega)
      omega
  rw [abs_sub_comm (i : ℝ), abs_sub_comm (crNode q i : ℝ),
    abs_of_nonneg (by cast_linarith only [hij]),
    abs_of_nonneg (by cast_linarith only [(crNode_strictMono hq).monotone hij])]
  cast_linarith only [hsub]

private theorem crNode_sq_div_bounds {q j : ℕ} (hq : 1 ≤ q) (hj : q ≤ j) :
    (j : ℝ) ^ 2 / (q : ℝ) - 1 < (crNode q j : ℝ) ∧ (crNode q j : ℝ) ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [crNode, ite_eq_right_iff.mpr (fun h => by omega), sub_lt_iff_lt_add, div_lt_iff₀ hqpos,
    le_div_iff₀ hqpos, sq]
  exact ⟨by exact_mod_cast (by linarith [Nat.lt_mul_div_succ (j * j) (by omega : 0 < q)] :
      j * j < (j * j / q + 1) * q),
    by exact_mod_cast Nat.div_mul_le_self (j * j) q⟩

private theorem crNode_le_mul_sq {q c j : ℕ} (hq : 1 ≤ q) (hc : 1 ≤ c) (hj : j ≤ c * q) :
    (crNode q j : ℝ) ≤ (c : ℝ) ^ 2 * (q : ℝ) := by
  by_cases hlt : j < q
  · rw [crNode, ite_eq_left_iff.mpr (fun h => by omega)]
    exact_mod_cast (by nlinarith only [hlt, one_le_pow₀ hc (n := 2)] : j ≤ c ^ 2 * q)
  · refine (crNode_sq_div_bounds hq (Nat.le_of_not_lt hlt)).2.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < q))]
    cast_nlinarith only [hj]

private theorem cr_case1_head_comb {m r : ℕ} (hrm : r < m) :
    (4 * (m : ℝ)) ^ (m - 1) / ((r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) ≤
      Real.exp (4 * (m : ℝ)) := by
  set k : ℕ := m - 1
  have hch : (k.factorial : ℝ) ≤ (2 : ℝ) ^ k * ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (r.factorial * (k - r).factorial) (Nat.choose_le_two_pow k r)
    exact_mod_cast (by nlinarith only [h1, h2] :
      k.factorial ≤ 2 ^ k * (r.factorial * (k - r).factorial))
  have h8 : (8 : ℝ) ^ k ≤ Real.exp (3 * (m : ℝ)) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul,
      show 3 * (m : ℝ) = (3 : ℕ) * (m : ℝ) by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) ((Real.two_pow_le_exp k).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.sub_le m 1))) 3
  have hm : (m : ℝ) ^ k ≤ Real.exp (m : ℝ) * (k.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) k)
  rw [div_le_iff₀ (by positivity), mul_pow]
  have hmul := mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hch (by positivity)))
    (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k)
  refine (hmul.trans_eq ?_).trans
    ((mul_le_mul_of_nonneg_right h8 (by positivity :
      (0 : ℝ) ≤ Real.exp (m : ℝ) * ((r.factorial : ℝ) * ((k - r).factorial : ℝ)))).trans_eq ?_)
  · rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
    ring
  · rw [← mul_assoc, ← Real.exp_add]
    ring_nf

private theorem cr_case1_head {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : r < 2 * q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∏ j ∈ (range (4 * q)).erase r, |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)|
      ≤ Real.exp (16 * (q : ℝ)) := by
  have hrm : r < 4 * q := by omega
  rw [prod_div_distrib]
  refine (div_le_div₀ (by positivity) ?_ (by positivity) ?_).trans
    ((cr_case1_head_comb hrm).trans_eq ?_)
  · refine (Finset.prod_le_prod₀ (g := fun _ => 4 * ((4 * q : ℕ) : ℝ))
      (fun _ _ => abs_nonneg _) fun j hj => ?_).trans_eq ?_
    · have hsj := crNode_le_mul_sq hq (by norm_num : 1 ≤ 4)
        (le_of_lt (mem_range.mp (mem_of_mem_erase hj)))
      exact abs_le.mpr ⟨by cast_linarith only [hx0, hsj],
        by cast_linarith only [hq, hx1, Nat.cast_nonneg (α := ℝ) (crNode q j)]⟩
    · rw [prod_const, card_erase_of_mem (mem_range.mpr hrm), card_range]
  · rw [← prod_abs_sub_range_eq_factorial hrm]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_sub_le_abs_crNode_sub hq)
  · push_cast
    ring_nf

private theorem cr_case1_tail_factor {q r j : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : r < 2 * q)
    (hj : 4 * q ≤ j) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (8 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hjpos : (0 : ℝ) < j := by cast_linarith only [hq, hj]
  have hsr : (crNode q r : ℝ) ≤ 4 * (q : ℝ) :=
    (crNode_le_mul_sq hq (by norm_num : 1 ≤ 2) hr.le).trans_eq (by norm_num)
  have hsj_lo := (crNode_sq_div_bounds hq (by omega : q ≤ j)).1
  have hdiv : 16 * (q : ℝ) ≤ (j : ℝ) ^ 2 / (q : ℝ) :=
    (le_div_iff₀ hqpos).mpr (by cast_nlinarith only [hj])
  have hgap : (j : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q j : ℝ) - (crNode q r : ℝ) := by
    cast_linarith only [hq, hsj_lo, hsr, hdiv,
      show (j : ℝ) ^ 2 / (2 * (q : ℝ)) = (j : ℝ) ^ 2 / (q : ℝ) / 2 by ring]
  have hgap_pos : 0 < (crNode q j : ℝ) - (crNode q r : ℝ) := lt_of_lt_of_le (by positivity) hgap
  have hnum : |x - (crNode q j : ℝ)| ≤ (crNode q j : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by cast_linarith only [hq, hx1, hsj_lo, hdiv])]
    linarith only [hx0]
  rw [abs_sub_comm (crNode q r : ℝ), abs_of_pos hgap_pos]
  have hrat : (crNode q j : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) =
      1 + (crNode q r : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) := by
    field_simp [hgap_pos.ne']
    ring
  have hfrac : (crNode q r : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) ≤
      8 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 :=
    (div_le_div₀ (by positivity) hsr (by positivity) hgap).trans_eq (by
      field_simp [hqpos.ne']
      ring)
  linarith [div_le_div_of_nonneg_right hnum hgap_pos.le,
    Real.add_one_le_exp (8 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2)]

private theorem cr_case1_tail {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q)
    (hr : r < 2 * q) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∏ j ∈ Ico (4 * q) (d + 1),
        |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (3 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    fun j hj => cr_case1_tail_factor hq hr (mem_Ico.mp hj).1 hx0 hx1).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [show ∑ j ∈ Ico (4 * q) (d + 1), 8 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 =
      8 * (q : ℝ) ^ 2 * ∑ j ∈ Ico (4 * q) (d + 1), (1 : ℝ) / (j : ℝ) ^ 2 by sum_ring]
  have hinv := (sum_Ico_inv_sq_le (a := 4 * q) (b := d + 1) (by omega)).trans
    (one_div_le_one_div_of_le (by positivity)
      (by cast_linarith only [hq] : 3 * (q : ℝ) ≤ ((4 * q : ℕ) : ℝ) - 1))
  refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans ?_
  rw [show 8 * (q : ℝ) ^ 2 * (1 / (3 * (q : ℝ))) = (8 / 3 : ℝ) * (q : ℝ) by
    field_simp [hqpos.ne']]
  linarith

private theorem cr_case1_term {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 4 * q ≤ d)
    (hr : r < 2 * q) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (19 * (q : ℝ)) := by
  have hsplit : (range (d + 1)).erase r = (range (4 * q)).erase r ∪ Ico (4 * q) (d + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint ((range (4 * q)).erase r) (Ico (4 * q) (d + 1)) :=
    disjoint_left.mpr fun _ h1 h2 => by
      simp only [mem_erase, mem_range, mem_Ico] at h1 h2
      omega
  rw [Lagrange.eval_basis, abs_prod, hsplit, prod_union hdisj,
    prod_congr rfl (fun _ _ => abs_div _ _), prod_congr rfl (fun _ _ => abs_div _ _)]
  refine (mul_le_mul (cr_case1_head hq hr hx0 hx1) (cr_case1_tail (d := d) hq hr hx0 hx1)
    (prod_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

private theorem cr_case1_sum {q d : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 4 * q ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ r ∈ range (2 * q),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (21 * (q : ℝ)) := by
  have h2 : ((2 * q : ℕ) : ℝ) ≤ Real.exp (2 * (q : ℝ)) := by
    push_cast
    linarith [Real.add_one_le_exp (2 * (q : ℝ))]
  refine ((sum_le_sum fun r hr => cr_case1_term hq hdq (mem_range.mp hr) hx0 hx1).trans
    (c := Real.exp (2 * (q : ℝ)) * Real.exp (19 * (q : ℝ))) ?_).trans_eq ?_
  · rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · rw [← Real.exp_add]
    ring_nf

private theorem sq_sub_sq_ne_zero {r j : ℕ} (hne : j ≠ r) : (r : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 :=
  fun h0 => hne (by
    exact_mod_cast
      ((sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (sub_eq_zero.mp h0)).symm)

private theorem prod_sq_div_abs_sq_sub_le_two {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 := by
  have hnum : (r : ℝ) ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 = (d.factorial : ℝ) ^ 2 := by
    rw [mul_prod_erase (Ico 1 (d + 1)) (fun j => (j : ℝ) ^ 2) (mem_Ico.mpr ⟨hr1, by omega⟩),
      prod_pow, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hden := prod_abs_sq_sub_Ico_eq_factorial hr1 hrd
  have hfac_le : (d.factorial : ℝ) ^ 2 ≤ ((d - r).factorial : ℝ) * ((d + r).factorial : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.factorial_sq_le_sub_mul_add hrd
  have hr2pos : (0 : ℝ) < (r : ℝ) ^ 2 := by cast_nlinarith only [hr1]
  have hden_pos : (0 : ℝ) < ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| :=
    prod_pos fun _ hj => abs_pos.mpr (sq_sub_sq_ne_zero (ne_of_mem_erase hj))
  rw [prod_div_distrib, div_le_iff₀ hden_pos]
  nlinarith only [hnum, hden, hfac_le, hr2pos]

private theorem sum_inv_abs_sq_sub_le_two {d r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ (Ico 1 (d + 1)).erase r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hle := sum_le_sum_of_subset_of_nonneg
    (f := fun j : ℕ => (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|)
    (show (Ico 1 (d + 1)).erase r ⊆ Ico 1 r ∪ Ico (r + 1) (d + 1) from fun _ hj => by
      simp only [mem_erase, mem_Ico, mem_union] at hj ⊢
      omega) fun _ _ _ => by positivity
  rw [sum_union (disjoint_left.mpr fun _ h1 h2 => by
    simp only [mem_Ico] at h1 h2
    omega)] at hle
  have hs1 : ∑ j ∈ Ico 1 r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 := by
    refine (sum_le_sum fun j hj => one_div_le_one_div_of_le hrpos ?_).trans ?_
    · have ⟨hj1, hjr⟩ := mem_Ico.mp hj
      rw [abs_of_nonneg (by cast_nlinarith only [hjr])]
      cast_nlinarith only [hj1, hjr]
    · rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, div_le_one hrpos]
      exact_mod_cast Nat.sub_le r 1
  have hs2 : ∑ j ∈ Ico (r + 1) (d + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine (sum_le_sum (g := fun k : ℕ =>
      (1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) fun k _ => ?_).trans ?_
    · change (1 : ℝ) / |(r : ℝ) ^ 2 - ((r + 1 + k : ℕ) : ℝ) ^ 2| ≤
        1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)
      have hdiff : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((r + 1 + k : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2 := by
        push_cast
        nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [hdiff, show (0 : ℝ) ≤ k by positivity]),
        show (1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by
          push_cast
          field_simp
          ring]
      exact one_div_le_one_div_of_le (by positivity) hdiff
    · rw [Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))]
      simp only [Nat.cast_zero, zero_add, div_one]
      linarith [show (0 : ℝ) ≤ 1 / ((↑(d + 1 - (r + 1)) : ℝ) + 1) by positivity]
  linarith only [hle, hs1, hs2]

private theorem cr_case2_round_factor {q r j : ℕ} (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hj : q ≤ j) (hne : j ≠ r) :
    (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsq_ge : 3 * (q : ℝ) ≤ |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_nonneg (by cast_nlinarith only [hlt])]
      cast_nlinarith only [hr, hj, hlt]
    · rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith only [hgt])]
      cast_nlinarith only [hr, hgt]
  set D : ℝ := |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)
  have hD3 : 3 ≤ D := (le_div_iff₀ hqpos).mpr (by linarith only [hsq_ge])
  have hdiff : D - 1 ≤ |(crNode q r : ℝ) - (crNode q j : ℝ)| := by
    have ⟨hr1, hr2⟩ := crNode_sq_div_bounds hq (by omega : q ≤ r)
    have ⟨hj1, hj2⟩ := crNode_sq_div_bounds hq hj
    have htri := abs_sub_abs_le_abs_sub (((r : ℝ) ^ 2 - (j : ℝ) ^ 2) / (q : ℝ))
      ((crNode q r : ℝ) - (crNode q j : ℝ))
    rw [abs_div, abs_of_pos hqpos] at htri
    have herr : |((r : ℝ) ^ 2 - (j : ℝ) ^ 2) / (q : ℝ) -
        ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤ 1 := by
      rw [sub_div, abs_le]
      exact ⟨by linarith only [hr2, hj1], by linarith only [hr1, hj2]⟩
    linarith only [herr, htri]
  have h1 : D / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤ D / (D - 1) :=
    div_le_div_of_nonneg_left (by linarith only [hD3]) (by linarith only [hD3]) hdiff
  have h2 : D / (D - 1) ≤ 1 + 2 / D := by
    rw [div_le_iff₀ (by linarith only [hD3]), one_add_div (by linarith only [hD3]),
      div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hD3])]
    nlinarith only [hD3]
  rw [show 2 / D = 2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| by
    dsimp only [D]
    field_simp [hqpos.ne']] at h2
  linarith only [h1, h2, Real.add_one_le_exp (2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|)]

private theorem cr_case2_round_prod {q d r : ℕ} (hq : 1 ≤ q) (hr : 2 * q ≤ r) :
    ∏ j ∈ (Ico q (d + 1)).erase r,
        (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (4 * (q : ℝ)) := by
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
    cr_case2_round_factor hq hr (mem_Ico.mp (mem_of_mem_erase hj)).1 (ne_of_mem_erase hj)).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ j ∈ (Ico q (d + 1)).erase r, 2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤
      2 * (q : ℝ) * ∑ j ∈ (Ico 1 (d + 1)).erase r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (fun _ hj => by
      simp only [mem_erase, mem_Ico] at hj ⊢
      omega) fun _ _ _ => by positivity).trans_eq (sum_congr rfl fun _ _ => by ring)
  nlinarith only [hsum, sum_inv_abs_sq_sub_le_two (d := d) (r := r) (by omega),
    Nat.cast_nonneg (α := ℝ) q]

private theorem cr_case2_factor_zero {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(x - (crNode q 0 : ℝ)) / ((crNode q r : ℝ) - (crNode q 0 : ℝ))| ≤
      2 * (q : ℝ) / (r : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hrpos : (0 : ℝ) < r := by cast_linarith only [hq, hr]
  have hr4 : 4 * (q : ℝ) ≤ (r : ℝ) ^ 2 / (q : ℝ) :=
    (le_div_iff₀ hqpos).mpr (by cast_nlinarith only [hr])
  have hsr_ge : (r : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q r : ℝ) := by
    cast_linarith only [hq, (crNode_sq_div_bounds hq (by omega : q ≤ r)).1, hr4,
      show (r : ℝ) ^ 2 / (2 * (q : ℝ)) = (r : ℝ) ^ 2 / (q : ℝ) / 2 by ring]
  rw [crNode, ite_eq_left_iff.mpr (fun h => by omega), Nat.cast_zero, sub_zero, sub_zero,
    abs_div, abs_of_nonneg hx0, abs_of_pos (lt_of_lt_of_le (by positivity) hsr_ge)]
  refine (div_le_div₀ (by positivity) hx1 (by positivity) hsr_ge).trans_eq ?_
  field_simp [hqpos.ne']

private theorem cr_case2_head_prod {q : ℕ} (hq : 1 ≤ q) :
    ∏ j ∈ Ico 1 q, (4 / 3 * ((q : ℝ) / (j : ℝ))) ≤ Real.exp (2 * (q : ℝ)) := by
  rw [prod_mul_distrib, prod_const, Nat.card_Ico, prod_div_distrib, prod_const, Nat.card_Ico,
    ← Nat.cast_prod, show q = (q - 1) + 1 by omega, Finset.prod_Ico_id_eq_factorial,
    show (q - 1) + 1 = q by omega]
  have h43 : (4 / 3 : ℝ) ^ (q - 1) ≤ Real.exp (q : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (4 / 3 : ℝ) ≤ Real.exp 1) (q - 1)).trans ?_
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast Nat.sub_le q 1)
  refine (mul_le_mul h43 (Real.pow_div_factorial_le_exp (q : ℝ) (by positivity) (q - 1))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

private theorem cr_case2_prod_mid {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∏ j ∈ Ico 1 q, |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤
      (∏ j ∈ Ico 1 q, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) * Real.exp (2 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hrpos : (0 : ℝ) < r := by cast_linarith only [hq, hr]
  have hsr_lo := (crNode_sq_div_bounds hq (by omega : q ≤ r)).1
  have hr4 : 4 * (q : ℝ) ≤ (r : ℝ) ^ 2 / (q : ℝ) :=
    (le_div_iff₀ hqpos).mpr (by cast_nlinarith only [hr])
  have hpt : ∏ j ∈ Ico 1 q, |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤
      ∏ j ∈ Ico 1 q, ((j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) * (4 / 3 * ((q : ℝ) / (j : ℝ))) :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => by
      have ⟨hj1, hjq⟩ := mem_Ico.mp hj
      have hsj : (crNode q j : ℝ) = j := by rw [crNode, ite_eq_left_iff.mpr (fun h => by omega)]
      have hgap : (3 / 4 : ℝ) * ((r : ℝ) ^ 2 / (q : ℝ)) ≤ (crNode q r : ℝ) - (crNode q j : ℝ) := by
        rw [hsj]
        cast_linarith only [hsr_lo, hr4, show j + 1 ≤ q by omega]
      have hnum : |x - (crNode q j : ℝ)| ≤ (j : ℝ) := by
        rw [hsj, abs_sub_comm, abs_of_nonneg (by cast_linarith only [hx1, hj1])]
        linarith only [hx0]
      have hpos : 0 < (r : ℝ) ^ 2 - (j : ℝ) ^ 2 := by cast_nlinarith only [hr, hjq]
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hgap), abs_of_pos hpos]
      refine (div_le_div₀ (by positivity) hnum (by positivity) hgap).trans ?_
      rw [show (j : ℝ) / ((3 / 4 : ℝ) * ((r : ℝ) ^ 2 / (q : ℝ))) =
          ((j : ℝ) ^ 2 / (r : ℝ) ^ 2) * (4 / 3 * ((q : ℝ) / (j : ℝ))) by
        field_simp [hqpos.ne', show (j : ℝ) ≠ 0 by cast_linarith only [hj1]]]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hpos
        (by nlinarith only [sq_nonneg (j : ℝ)])) (by positivity)
  rw [prod_mul_distrib] at hpt
  exact hpt.trans (mul_le_mul_of_nonneg_left (cr_case2_head_prod hq)
    (prod_nonneg fun _ _ => by positivity))

private theorem cr_case2_prod_tail {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∏ j ∈ (Ico q (d + 1)).erase r,
        |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤
      (∏ j ∈ (Ico q (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
        Real.exp (4 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpt : ∏ j ∈ (Ico q (d + 1)).erase r,
      |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤
      ∏ j ∈ (Ico q (d + 1)).erase r,
        ((j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
          ((|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)|) :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => by
      have hjq : q ≤ j := (mem_Ico.mp (mem_of_mem_erase hj)).1
      have hsj1 : 1 ≤ crNode q j := by
        have := crNode_strictMono hq (show 0 < j by omega)
        rw [crNode, ite_eq_left_iff.mpr (fun h => by omega)] at this
        omega
      have hnum : |x - (crNode q j : ℝ)| ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (by cast_linarith only [hx1, hsj1])]
        linarith only [hx0, (crNode_sq_div_bounds hq hjq).2]
      rw [abs_div, show (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| *
          ((|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)|) =
          ((j : ℝ) ^ 2 / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)| by
        field_simp [abs_ne_zero.mpr (sq_sub_sq_ne_zero (ne_of_mem_erase hj)), hqpos.ne']]
      exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
  rw [prod_mul_distrib] at hpt
  exact hpt.trans (mul_le_mul_of_nonneg_left (cr_case2_round_prod hq hr)
    (prod_nonneg fun _ _ => by positivity))

private theorem cr_case2_mid_tail_prod {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hrd : r ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∏ j ∈ Ico 1 q, |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))|) *
      (∏ j ∈ (Ico q (d + 1)).erase r,
        |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))|) ≤
      2 * Real.exp (6 * (q : ℝ)) := by
  have hd2 : Disjoint (Ico 1 q) ((Ico q (d + 1)).erase r) :=
    disjoint_left.mpr fun _ h1 h2 => by
      simp only [mem_Ico, mem_erase] at h1 h2
      omega
  have hmerge : (∏ j ∈ Ico 1 q, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
      (∏ j ∈ (Ico q (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤ 2 := by
    rw [← prod_union hd2, show Ico 1 q ∪ (Ico q (d + 1)).erase r = (Ico 1 (d + 1)).erase r by
      ext j
      simp only [mem_union, mem_Ico, mem_erase]
      omega]
    exact prod_sq_div_abs_sq_sub_le_two (by omega) hrd
  have hmid := mul_le_mul (cr_case2_prod_mid hq hr hx0 hx1)
    (cr_case2_prod_tail (d := d) hq hr hx0 hx1)
    (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine hmid.trans ((le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right hmerge
      (by positivity : (0 : ℝ) ≤ Real.exp (2 * (q : ℝ)) * Real.exp (4 * (q : ℝ)))).trans_eq ?_))
  rw [← Real.exp_add]
  ring_nf

private theorem cr_case2_term {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 2 * q ≤ r) (hrd : r ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (4 * (q : ℝ) / (r : ℝ) ^ 2) * Real.exp (6 * (q : ℝ)) := by
  have hsplit : (range (d + 1)).erase r = {0} ∪ (Ico 1 q ∪ (Ico q (d + 1)).erase r) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_singleton, mem_Ico]
    omega
  have hd2 : Disjoint (Ico 1 q) ((Ico q (d + 1)).erase r) :=
    disjoint_left.mpr fun _ h1 h2 => by
      simp only [mem_Ico, mem_erase] at h1 h2
      omega
  have hd1 : Disjoint ({0} : Finset ℕ) (Ico 1 q ∪ (Ico q (d + 1)).erase r) :=
    disjoint_left.mpr fun _ h1 h2 => by
      simp only [mem_singleton, mem_union, mem_Ico, mem_erase] at h1 h2
      omega
  rw [Lagrange.eval_basis, abs_prod, hsplit, prod_union hd1, prod_union hd2, prod_singleton]
  refine (mul_le_mul (cr_case2_factor_zero hq hr hx0 hx1)
    (cr_case2_mid_tail_prod hq hr hrd hx0 hx1)
    (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => abs_nonneg _))
    (by positivity)).trans_eq ?_
  ring

private theorem cr_case2_sum {q d : ℕ} {x : ℝ} (hq : 1 ≤ q) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ r ∈ Ico (2 * q) (d + 1),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (8 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hle : ∑ r ∈ Ico (2 * q) (d + 1),
      |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (4 * (q : ℝ) * Real.exp (6 * (q : ℝ))) *
        ∑ r ∈ Ico (2 * q) (d + 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun r hr => by
      have h1 := cr_case2_term hq (mem_Ico.mp hr).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hr).2) hx0 hx1
      linarith only [h1, show 4 * (q : ℝ) * Real.exp (6 * (q : ℝ)) * ((1 : ℝ) / (r : ℝ) ^ 2) =
        4 * (q : ℝ) / (r : ℝ) ^ 2 * Real.exp (6 * (q : ℝ)) by ring]
  have hinv := (sum_Ico_inv_sq_le (a := 2 * q) (b := d + 1) (by omega)).trans
    (one_div_le_one_div_of_le hqpos
      (by cast_linarith only [hq] : (q : ℝ) ≤ ((2 * q : ℕ) : ℝ) - 1))
  have h4 : (4 : ℝ) ≤ Real.exp (2 * (q : ℝ)) := by
    have h := Real.two_pow_le_exp 2
    norm_num at h
    exact h.trans (Real.exp_le_exp.mpr (by cast_linarith only [hq]))
  have hprod := hle.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
  rw [show 4 * (q : ℝ) * Real.exp (6 * (q : ℝ)) * (1 / (q : ℝ)) =
      4 * Real.exp (6 * (q : ℝ)) by field_simp [hqpos.ne']] at hprod
  refine hprod.trans ((mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  ring_nf

private theorem cr_lebesgue_sum_le {q d : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 4 * q ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ r ∈ range (d + 1),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (60 * (q : ℝ)) := by
  rw [← sum_range_add_sum_Ico _ (by omega : 2 * q ≤ d + 1)]
  have h1 := cr_case1_sum hq hdq hx0 hx1
  have h2 := (cr_case2_sum (d := d) hq hx0 hx1).trans
    (Real.exp_le_exp.mpr (by cast_linarith only [hq] : 8 * (q : ℝ) ≤ 21 * (q : ℝ)))
  have h3 : 2 * Real.exp (21 * (q : ℝ)) ≤ Real.exp (60 * (q : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp (39 * (q : ℝ)) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by cast_linarith only [hq]))
    refine (mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  linarith only [h1, h2, h3]

private theorem abs_eval_le_of_lagrange_sum {d : ℕ} {v : ℕ → ℝ} {p : ℝ[X]} {B C x : ℝ}
    (hp : p.natDegree ≤ d) (hinj : Set.InjOn v (range (d + 1) : Set ℕ))
    (hB : ∀ r ∈ range (d + 1), |p.eval (v r)| ≤ B)
    (hsum : ∑ r ∈ range (d + 1), |(Lagrange.basis (range (d + 1)) v r).eval x| ≤ C) :
    |p.eval x| ≤ C * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_range.mpr (Nat.succ_pos d)))
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj (by nat_degree) x]
  refine ((abs_sum_le_sum_abs _ _).trans ?_).trans (mul_le_mul_of_nonneg_right hsum hB0)
  rw [sum_mul]
  exact sum_le_sum fun r hr => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB r hr) (abs_nonneg _)

private theorem coppersmith_rivlin_Icc_small {q d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hq : 1 ≤ q) (hdq : 60 * q ≤ d) (hd2 : d ^ 2 ≤ q * n) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 5 * (q : ℝ) + 1 / 2) :
    |p.eval x| ≤ Real.exp (120 * (q : ℝ)) * B := by
  have hn_ge : 3600 * q ≤ n := by nlinarith only [hq, hdq, hd2]
  have hn_d : 60 * d ≤ n := by nlinarith only [hq, hdq, hd2]
  set k : ℕ := ⌊x⌋₊
  have hk5 : k ≤ 5 * q := Nat.lt_succ_iff.mp (by
    exact_mod_cast ((Nat.floor_le hx0).trans hx1).trans_lt
      (by cast_linarith only [hq] : 5 * (q : ℝ) + 1 / 2 < ((5 * q + 1 : ℕ) : ℝ)))
  have hnk : n ≤ 2 * (n - k) := by omega
  set pS : ℝ[X] := p.comp (C (k : ℝ) + X)
  have hres := abs_eval_le_of_lagrange_sum (p := pS) (x := x - (k : ℝ))
    (by nat_degree : pS.natDegree ≤ d) (v := fun j => (crNode (2 * q) j : ℝ))
    (fun _ _ _ _ hij =>
      (crNode_strictMono (by omega : 1 ≤ 2 * q)).injective (Nat.cast_injective hij))
    (fun r hr => by
      rw [eval_comp, eval_add, eval_C, eval_X, ← Nat.cast_add]
      have hcr := crNode_le_n (q := 2 * q) (n := n - k) (by omega) (by omega)
        (by nlinarith only [hd2, hnk]) (Nat.lt_succ_iff.mp (mem_range.mp hr))
      exact hB (k + crNode (2 * q) r) (by omega))
    (cr_lebesgue_sum_le (q := 2 * q) (by omega) (by omega)
      (sub_nonneg.mpr (Nat.floor_le hx0)) (by linarith [Nat.lt_floor_add_one x]))
  have h120 : 60 * ((2 * q : ℕ) : ℝ) = 120 * (q : ℝ) := by
    push_cast
    ring
  simpa only [pS, eval_comp, eval_add, eval_C, eval_X, add_sub_cancel, h120] using hres

private theorem abs_eval_le_exp_of_le_nat {d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hd : 1 ≤ d) (hdn : d ≤ n) {B : ℝ} (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    |p.eval x| ≤ Real.exp (2 * (d : ℝ)) * B := by
  set s : ℕ := min ⌊x⌋₊ (n - d)
  have hy0 : 0 ≤ x - (s : ℝ) :=
    sub_nonneg.mpr <| (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx.1)
  have hyd : x - (s : ℝ) ≤ (d : ℝ) := by
    rcases le_total ⌊x⌋₊ (n - d) with hle | hge
    · rw [show s = ⌊x⌋₊ from min_eq_left hle]
      cast_linarith only [hd, Nat.lt_floor_add_one x]
    · rw [show s = n - d from min_eq_right hge, Nat.cast_sub hdn]
      linarith only [hx.2]
  have hterm : ∀ r ∈ range (d + 1),
      |(Lagrange.basis (range (d + 1)) (fun j : ℕ => (s : ℝ) + (j : ℝ)) r).eval x| ≤
        (d.choose r : ℝ) * Real.exp (d : ℝ) := fun r hr => by
    have hrm : r < d + 1 := mem_range.mp hr
    rw [Lagrange.eval_basis, abs_prod, prod_congr rfl fun _ _ => by
        rw [add_sub_add_left_eq_sub, ← sub_sub, abs_div],
      prod_div_distrib, prod_abs_sub_range_eq_factorial hrm, Nat.add_sub_cancel]
    have hnum : ∏ j ∈ (range (d + 1)).erase r, |(x - (s : ℝ)) - (j : ℝ)| ≤ (d : ℝ) ^ d := by
      refine (Finset.prod_le_prod₀ (g := fun _ => (d : ℝ))
        (fun _ _ => abs_nonneg _) fun j hj => ?_).trans_eq ?_
      · have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hj))
        exact abs_le.mpr ⟨by cast_linarith only [hy0, hjd], by cast_linarith only [hyd]⟩
      · rw [prod_const, card_erase_of_mem hr, card_range, Nat.add_sub_cancel]
    have hch : (d.choose r : ℝ) * ((r.factorial : ℝ) * ((d - r).factorial : ℝ)) =
        (d.factorial : ℝ) := by
      exact_mod_cast (mul_assoc _ _ _).symm.trans
        (Nat.choose_mul_factorial_mul_factorial (show r ≤ d by omega))
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity), mul_comm (d.choose r : ℝ), mul_assoc, hch,
      ← div_le_iff₀ (by positivity)]
    exact Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
  refine abs_eval_le_of_lagrange_sum hp
    (fun _ _ _ _ hij => Nat.cast_injective (add_left_cancel hij))
    (fun r hr => by
      have := min_le_right ⌊x⌋₊ (n - d)
      have := mem_range.mp hr
      rw [← Nat.cast_add]
      exact hB (s + r) (by omega)) ?_
  refine ((sum_le_sum hterm).trans_eq
    (c := (2 : ℝ) ^ d * Real.exp (d : ℝ)) ?_).trans
    ((mul_le_mul_of_nonneg_right (Real.two_pow_le_exp d) (Real.exp_pos _).le).trans_eq ?_)
  · rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  · rw [← Real.exp_add]
    ring_nf

/-- **Coppersmith–Rivlin global bound on `[0, n]`** [CoppersmithRivlin1992]: if `p` has degree at
most `d` with `d ≤ n` and `d ^ 2 ≤ q * n`, and `|p(j)| ≤ B` for all integers `j ≤ n`, then
`|p(x)| ≤ exp (120 * q) * B` for every `x ∈ [0, n]`. -/
theorem abs_eval_le_exp_coppersmith_rivlin {q d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hdn : d ≤ n) (hd2 : d ^ 2 ≤ q * n) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    |p.eval x| ≤ Real.exp (120 * (q : ℝ)) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le n))
  rcases Nat.eq_zero_or_pos d with rfl | (hd : 1 ≤ d)
  · have hpC := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    have h0 := hB 0 (Nat.zero_le n)
    rw [hpC, eval_C] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_left hB0 (Real.one_le_exp (by positivity)))
  have hq : 1 ≤ q := by nlinarith only [hd, hd2]
  by_cases hdq : 60 * q ≤ d
  · obtain ⟨x₀, hx₀, hmax⟩ := exists_max_abs_eval_Icc p (Nat.cast_nonneg n)
    refine (hmax x hx).trans ?_
    by_cases hlo : x₀ ≤ 5 * (q : ℝ) + 1 / 2
    · exact coppersmith_rivlin_Icc_small hp hq hdq hd2 hB hx₀.1 hlo
    by_cases hhi : (n : ℝ) - (5 * (q : ℝ) + 1 / 2) ≤ x₀
    · set pRev : ℝ[X] := p.comp (C (n : ℝ) - X)
      have hres := coppersmith_rivlin_Icc_small (by nat_degree : pRev.natDegree ≤ d) hq hdq hd2
        (fun j hj => by
          rw [eval_comp, eval_sub, eval_C, eval_X, ← Nat.cast_sub hj]
          exact hB (n - j) (Nat.sub_le n j))
        (x := (n : ℝ) - x₀) (by linarith [hx₀.2]) (by linarith)
      simpa only [pRev, eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel] using hres
    · have hn_ge : 3600 * q ≤ n := by nlinarith only [hq, hdq, hd2]
      have hmid := abs_eval_le_four_thirds_mul_of_interior_max hp hB (a := 5 * (q : ℝ))
        (by positivity) (by cast_nlinarith only [hq, hd2, hn_ge])
        ⟨le_of_not_ge hlo, le_of_not_ge hhi⟩ hmax
      have hexp : (4 / 3 : ℝ) ≤ Real.exp (120 * (q : ℝ)) :=
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (4 / 3 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (by cast_linarith only [hq]))
      exact hmid.trans (mul_le_mul_of_nonneg_right hexp hB0)
  · exact (abs_eval_le_exp_of_le_nat hp hd hdn hB hx).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by cast_linarith only [show d ≤ 60 * q by omega])) hB0)

/-! ### Section 3: Generalized Interior Ehlich–Zeller and Derivative-Degree Bounds -/

/-- Odd Fejér-sine polynomial `B_{r, θ₀}(x)` satisfying
`B_{r, θ₀}(cos θ) * sin θ = (fejerKernel r (θ - θ₀) - fejerKernel r (θ + θ₀)) / 2`. -/
private noncomputable def fejerSinPoly (r : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  C (2 / (r : ℝ)) * ∑ m ∈ Ico 1 r,
    C ((1 - (m : ℝ) / (r : ℝ)) * Real.sin ((m : ℝ) * θ₀)) * Chebyshev.U ℝ ((m : ℤ) - 1)

/-- Evaluation of `fejerSinPoly r θ₀` at `cos θ` multiplied by `sin θ`. -/
private theorem eval_fejerSinPoly_cos_mul_sin (r : ℕ) (θ₀ θ : ℝ) :
    (fejerSinPoly r θ₀).eval (Real.cos θ) * Real.sin θ =
      (fejerKernel r (θ - θ₀) - fejerKernel r (θ + θ₀)) / 2 := by
  rw [fejerKernel_eq, fejerKernel_eq]
  simp only [fejerSinPoly, eval_mul, eval_C]
  rw [← coe_evalRingHom, map_sum]
  have hU (m : ℕ) : (Chebyshev.U ℝ ((m : ℤ) - 1)).eval (Real.cos θ) * Real.sin θ =
      Real.sin ((m : ℝ) * θ) := by
    have h := Chebyshev.U_real_cos θ ((m : ℤ) - 1)
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel] at h
    exact h
  sum_ring [coe_evalRingHom, eval_mul, eval_C, mul_assoc, hU,
    mul_sub, mul_add, Real.cos_sub, Real.cos_add]

private theorem natDegree_fejerSinPoly_le {r : ℕ} (hr : 2 ≤ r) (θ₀ : ℝ) :
    (fejerSinPoly r θ₀).natDegree + 1 ≤ r - 1 := by
  have hle : (fejerSinPoly r θ₀).natDegree ≤ r - 2 := by
    unfold fejerSinPoly
    nat_degree
    rw [Chebyshev.natDegree_U, sub_add_cancel, Int.natAbs_natCast]
    have := mem_Ico.mp ‹_›
    omega
  omega

/-- Recursive Chebyshev polynomial pair `(P_p, Q_p)` realizing the `p`-th power of the Fejér
kernel: `P_p(cos θ) = (K_r(θ - θ₀)^p + K_r(θ + θ₀)^p) / 2` and
`Q_p(cos θ) * sin θ = (K_r(θ - θ₀)^p - K_r(θ + θ₀)^p) / 2`. -/
private noncomputable def fejerPowPair (r : ℕ) (θ₀ : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | p + 1 =>
    let prev := fejerPowPair r θ₀ p
    let A := fejerCosPoly r θ₀
    let B := fejerSinPoly r θ₀
    (prev.fst * A + (1 - X ^ 2) * prev.snd * B, prev.fst * B + prev.snd * A)

/-- The `p`-th power Fejér damping polynomial `P_p(x) = (fejerPowPair r θ₀ p).fst`. -/
private noncomputable def fejerPowPoly (r p : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  (fejerPowPair r θ₀ p).fst

private theorem eval_fejerPowPair_cos (r : ℕ) (θ₀ θ : ℝ) (p : ℕ) :
    (fejerPowPair r θ₀ p).fst.eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) ^ p + fejerKernel r (θ + θ₀) ^ p) / 2 ∧
    (fejerPowPair r θ₀ p).snd.eval (Real.cos θ) * Real.sin θ =
      (fejerKernel r (θ - θ₀) ^ p - fejerKernel r (θ + θ₀) ^ p) / 2 := by
  induction p with
  | zero =>
    simp only [fejerPowPair, eval_one, eval_zero, zero_mul, pow_zero]
    constructor <;> norm_num
  | succ k ih =>
    simp only [fejerPowPair, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    constructor
    · linear_combination (fejerCosPoly r θ₀).eval (Real.cos θ) * ih.1 +
        (fejerKernel r (θ - θ₀) ^ k + fejerKernel r (θ + θ₀) ^ k) / 2 *
          eval_fejerCosPoly_cos r θ₀ θ +
        (fejerSinPoly r θ₀).eval (Real.cos θ) * Real.sin θ * ih.2 +
        (fejerKernel r (θ - θ₀) ^ k - fejerKernel r (θ + θ₀) ^ k) / 2 *
          eval_fejerSinPoly_cos_mul_sin r θ₀ θ -
        (fejerPowPair r θ₀ k).snd.eval (Real.cos θ) * (fejerSinPoly r θ₀).eval (Real.cos θ) *
          Real.sin_sq_add_cos_sq θ
    · linear_combination (fejerSinPoly r θ₀).eval (Real.cos θ) * Real.sin θ * ih.1 +
        (fejerKernel r (θ - θ₀) ^ k + fejerKernel r (θ + θ₀) ^ k) / 2 *
          eval_fejerSinPoly_cos_mul_sin r θ₀ θ +
        (fejerCosPoly r θ₀).eval (Real.cos θ) * ih.2 +
        (fejerKernel r (θ - θ₀) ^ k - fejerKernel r (θ + θ₀) ^ k) / 2 *
          eval_fejerCosPoly_cos r θ₀ θ

private theorem eval_fejerPowPoly_cos (r p : ℕ) (θ₀ θ : ℝ) :
    (fejerPowPoly r p θ₀).eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) ^ p + fejerKernel r (θ + θ₀) ^ p) / 2 :=
  (eval_fejerPowPair_cos r θ₀ θ p).1

private theorem natDegree_fejerPowPair_le {r : ℕ} (hr : 2 ≤ r) (θ₀ : ℝ) (p : ℕ) :
    (fejerPowPair r θ₀ p).fst.natDegree ≤ p * (r - 1) ∧
    ((fejerPowPair r θ₀ p).snd = 0 ∨ (fejerPowPair r θ₀ p).snd.natDegree + 1 ≤ p * (r - 1)) := by
  have hA := natDegree_fejerCosPoly_le r θ₀
  have hB := natDegree_fejerSinPoly_le hr θ₀
  induction p with
  | zero => simp only [fejerPowPair, natDegree_one, Nat.zero_mul, le_refl, true_or, and_self]
  | succ k ih =>
    have hsm : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := Nat.add_one_mul k (r - 1)
    simp only [fejerPowPair]
    rcases ih with ⟨ih1, h0 | hle⟩
    · simp only [h0, mul_zero, zero_mul, add_zero]
      exact ⟨by nat_degree, Or.inr (Nat.add_one_le_iff.mpr (by nat_degree))⟩
    · exact ⟨by nat_degree, Or.inr (Nat.add_one_le_iff.mpr (by nat_degree))⟩

private theorem eval_fejerPowPoly_mem_Icc {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (fejerPowPoly r p θ₀).eval t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← Real.cos_arccos ht.1 ht.2, eval_fejerPowPoly_cos]
  exact ⟨by linarith [pow_nonneg (fejerKernel_nonneg hr (Real.arccos t - θ₀)) p,
      pow_nonneg (fejerKernel_nonneg hr (Real.arccos t + θ₀)) p],
    by linarith [pow_le_one₀ (n := p) (fejerKernel_nonneg hr (Real.arccos t - θ₀))
        (fejerKernel_le_one hr _),
      pow_le_one₀ (n := p) (fejerKernel_nonneg hr (Real.arccos t + θ₀))
        (fejerKernel_le_one hr _)]⟩

private theorem one_sub_cos_ge_half_of_left {θ θ₀ α : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hu : 1 - Real.cos θ ≤ α / 32) (hu₀ : α ≤ 1 - Real.cos θ₀) :
    α / 2 ≤ 1 - Real.cos (θ - θ₀) ∧ α / 2 ≤ 1 - Real.cos (θ + θ₀) := by
  have hs1 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hs2 : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀.1 hθ₀.2
  have hsq1 : Real.sin θ ^ 2 ≤ 2 * (1 - Real.cos θ) := by
    nlinarith only [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  have hsq2 : Real.sin θ₀ ^ 2 ≤ 2 * (1 - Real.cos θ₀) := by
    nlinarith only [Real.sin_sq_add_cos_sq θ₀, Real.cos_le_one θ₀]
  have hprod : Real.sin θ * Real.sin θ₀ ≤ (3 / 8 : ℝ) * (1 - Real.cos θ₀) := by
    have hsq := mul_le_mul hsq1 hsq2 (sq_nonneg _) (by linarith [Real.cos_le_one θ])
    nlinarith only [hsq, hu, hu₀, hs1, hs2, Real.cos_le_one θ, Real.cos_le_one θ₀]
  have hsub : α / 2 ≤ 1 - Real.cos (θ - θ₀) := by
    rw [Real.cos_sub]
    nlinarith only [hu, hu₀, hprod, Real.cos_le_one θ, Real.neg_one_le_cos θ₀]
  exact ⟨hsub, by linarith only [hsub, mul_nonneg hs1 hs2, Real.cos_sub θ θ₀, Real.cos_add θ θ₀]⟩

private noncomputable def affineUnit (n : ℕ) : ℝ[X] :=
  C (1 : ℝ) - C (2 / (n : ℝ)) * X

private theorem eval_affineUnit (n : ℕ) (y : ℝ) :
    (affineUnit n).eval y = 1 - 2 * y / (n : ℝ) := by
  simp only [affineUnit, eval_sub, eval_mul, eval_C, eval_X]
  ring

private theorem affine_mem_Icc_neg_one_one {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) : 1 - 2 * x / (n : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨by linarith [(div_le_iff₀ hnpos).mpr (by linarith [hx.2] : 2 * x ≤ 2 * (n : ℝ))],
    by linarith [div_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ 2 * x) hnpos.le]⟩

private theorem fejer_boundary_cos_floor {n k : ℕ} {x₀ x : ℝ}
    (hn : 0 < n)
    (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ))
    (hbdy : x ≤ (k : ℝ) / 64 ∨ (n : ℝ) - (k : ℝ) / 64 ≤ x) :
    let θ₀ := Real.arccos (1 - 2 * x₀ / (n : ℝ))
    let θ := Real.arccos (1 - 2 * x / (n : ℝ))
    (k : ℝ) / (2 * (n : ℝ)) ≤ 1 - Real.cos (θ - θ₀) ∧
      (k : ℝ) / (2 * (n : ℝ)) ≤ 1 - Real.cos (θ + θ₀) := by
  have hnpos : (0 : ℝ) < n := by positivity
  wlog hleft : x ≤ (k : ℝ) / 64 generalizing x x₀
  · have hright : (n : ℝ) - (k : ℝ) / 64 ≤ x := hbdy.resolve_left hleft
    have hrev (y : ℝ) : 1 - 2 * ((n : ℝ) - y) / (n : ℝ) = -(1 - 2 * y / (n : ℝ)) := by
      field_simp [hnpos.ne']
      ring
    have h := this (x₀ := (n : ℝ) - x₀) (x := (n : ℝ) - x)
      ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (Or.inl (by linarith)) (by linarith)
    dsimp only at h ⊢
    rw [hrev, hrev, Real.arccos_neg, Real.arccos_neg] at h
    simpa only [show ∀ a b : ℝ, Real.pi - a - (Real.pi - b) = -(a - b) from fun _ _ => by ring,
      show ∀ a b : ℝ, Real.pi - a + (Real.pi - b) = -(a + b) + 2 * Real.pi from fun _ _ => by ring,
      Real.cos_add_two_pi, Real.cos_neg] using h
  intro θ₀ θ
  have ht₀ := affine_mem_Icc_neg_one_one hn (x := x₀)
    ⟨by linarith [hx₀.1, Nat.cast_nonneg (α := ℝ) k],
      by linarith [hx₀.2, Nat.cast_nonneg (α := ℝ) k]⟩
  have ht := affine_mem_Icc_neg_one_one hn hx
  have hu : 1 - Real.cos θ ≤ ((k : ℝ) / (n : ℝ)) / 32 := by
    rw [Real.cos_arccos ht.1 ht.2, sub_sub_cancel, div_div, div_le_div_iff₀ hnpos (by positivity)]
    nlinarith only [hleft, hnpos]
  have hu₀ : (k : ℝ) / (n : ℝ) ≤ 1 - Real.cos θ₀ := by
    rw [Real.cos_arccos ht₀.1 ht₀.2, sub_sub_cancel]
    exact div_le_div_of_nonneg_right (by linarith [hx₀.1]) hnpos.le
  simpa only [div_div, mul_comm (n : ℝ) 2] using
    one_sub_cos_ge_half_of_left ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hu hu₀

private theorem fejerPowPoly_boundary_le {n k r p : ℕ} {x₀ x : ℝ}
    (hk : 1 ≤ k) (hn : 0 < n) (hr : 1 ≤ r)
    (hr_lb : 100 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ))
    (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ))
    (hbdy : x ≤ (k : ℝ) / 64 ∨ (n : ℝ) - (k : ℝ) / 64 ≤ x) :
    (fejerPowPoly r p (Real.arccos (1 - 2 * x₀ / (n : ℝ)))).eval (1 - 2 * x / (n : ℝ)) ≤
      (1 / 25 : ℝ) ^ p := by
  have ht := affine_mem_Icc_neg_one_one hn hx
  have hfloor := fejer_boundary_cos_floor hn hx₀ hx hbdy
  have hK_le : ∀ {s : ℝ}, (k : ℝ) / (2 * (n : ℝ)) ≤ 1 - Real.cos s →
      fejerKernel r s ≤ 1 / 25 := fun {s} hs => by
    have h1m : 0 < 1 - Real.cos s :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast (by omega : 0 < k)) (by positivity)) hs
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    refine (fejerKernel_le_div hr h1m).trans ?_
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hrpos) h1m) (by norm_num)]
    have h50 : (50 : ℝ) ≤ (r : ℝ) ^ 2 * ((k : ℝ) / (2 * (n : ℝ))) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [hr_lb]
    nlinarith only [hs, h50, sq_nonneg (r : ℝ)]
  rw [← Real.cos_arccos ht.1 ht.2, eval_fejerPowPoly_cos]
  linarith [pow_le_pow_left₀ (fejerKernel_nonneg hr _) (hK_le hfloor.1) p,
    pow_le_pow_left₀ (fejerKernel_nonneg hr _) (hK_le hfloor.2) p]

private theorem exp_mul_inv_25_pow_le_one {q p : ℕ} (h : 40 * q ≤ p) :
    Real.exp (120 * (q : ℝ)) * (1 / 25 : ℝ) ^ p ≤ 1 := by
  have he3 : Real.exp 3 ≤ 25 := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hle : Real.exp (120 * (q : ℝ)) ≤ (25 : ℝ) ^ p :=
    (Real.exp_le_exp.mpr
      (by cast_linarith only [h] : 120 * (q : ℝ) ≤ (p : ℕ) * (3 : ℝ))).trans <| by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 3).le he3 p
  simpa only [← mul_pow, mul_one_div_cancel (by norm_num : (25 : ℝ) ≠ 0), one_pow] using
    mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (1 / 25 : ℝ) ^ p)

private theorem interior_ez_rq_bounds {n k d : ℕ}
    (hkn : k ≤ n) (hd2_lo : 5 * n < 8 * d ^ 2)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let q : ℕ := (d ^ 2 + n - 1) / n
    let pPow : ℕ := d / r
    2 ≤ r ∧ (r : ℝ) ≤ 11 * Real.sqrt ((n : ℝ) / (k : ℝ)) ∧
    100 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ) ∧ pPow * (r - 1) ≤ d ∧
    d ≤ n ∧ d ^ 2 ≤ q * n ∧ 625_001 ≤ k := by
  intro r q pPow
  have hd_pos : 0 < d := by nlinarith only [hd2_lo]
  have hn_pos : 0 < n := by nlinarith only [hd_pos, hd2_hi]
  have hk_ge : 625_001 ≤ k := by nlinarith only [hd2_lo, hd2_hi, hn_pos]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr
      (by simpa only [one_pow, one_le_div hkpos] using (Nat.cast_le (α := ℝ)).mpr hkn)
  have hr_ge : 10 * Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_sq : 100 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ) := by
    have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr_ge 2) hkpos.le
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ hkpos.ne'] at hsq
    linarith only [hsq]
  refine ⟨by exact_mod_cast (by linarith only [hsqrt_ge1, hr_ge] : (2 : ℝ) ≤ (r : ℝ)),
    by linarith only [hsqrt_ge1,
      Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * Real.sqrt ((n : ℝ) / (k : ℝ)) by positivity)],
    hr_sq, (Nat.mul_le_mul_left pPow (Nat.sub_le r 1)).trans (Nat.div_mul_le_self d r),
    by nlinarith only [hkn, hd2_hi], ?_, hk_ge⟩
  dsimp only [q]
  have := Nat.div_add_mod (d ^ 2 + n - 1) n
  have := Nat.mod_lt (d ^ 2 + n - 1) hn_pos
  have := mul_comm ((d ^ 2 + n - 1) / n) n
  omega

private theorem interior_ez_forty_q_le {n k d : ℕ}
    (hkn : k ≤ n) (hd2_lo : 5 * n < 8 * d ^ 2)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let q : ℕ := (d ^ 2 + n - 1) / n
    40 * q ≤ d / r := by
  intro r q
  obtain ⟨hr2, hr_ub, _, _, _, _, hk_ge⟩ := interior_ez_rq_bounds hkn hd2_lo hd2_hi
  have hn_pos : 0 < n := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnat : 193_600 * q ^ 2 * n ≤ d ^ 2 * k := by
    by_cases hnd : n ≤ d ^ 2
    · have hqn : q * n ≤ 2 * d ^ 2 := by
        have := Nat.div_mul_le_self (d ^ 2 + n - 1) n
        dsimp only [q]
        omega
      nlinarith only [Nat.mul_le_mul hqn hqn, hd2_hi, hn_pos]
    · have hq1 : q ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      nlinarith only [show q ^ 2 ≤ 1 by nlinarith only [hq1], hd2_lo, hk_ge]
  set S : ℝ := Real.sqrt ((n : ℝ) / (k : ℝ))
  have hSsq : S ^ 2 * (k : ℝ) = (n : ℝ) := by
    rw [show S ^ 2 = (n : ℝ) / (k : ℝ) from Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ hkpos.ne']
  have h440 : 440 * (q : ℝ) * S ≤ (d : ℝ) := by
    have hmul : (440 * (q : ℝ) * S) ^ 2 * (k : ℝ) = 193_600 * (q : ℝ) ^ 2 * (n : ℝ) := by
      rw [mul_pow, mul_pow, mul_assoc, hSsq]
      ring
    have hsq : (440 * (q : ℝ) * S) ^ 2 ≤ (d : ℝ) ^ 2 := by cast_nlinarith only [hmul, hnat, hkpos]
    nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) d,
      show 0 ≤ S by positivity]
  have h40 : (40 * q : ℝ) * (r : ℝ) ≤ (d : ℝ) :=
    by nlinarith only [h440, show (r : ℝ) ≤ 11 * S from hr_ub, Nat.cast_nonneg (α := ℝ) q]
  exact (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hr2)).mpr
    (by exact_mod_cast h40)

private theorem fejer_damped_deg_and_bound {n d r pPow : ℕ} {p : ℝ[X]} {B θ₀ : ℝ}
    (hn : 0 < n) (hp : p.natDegree ≤ d) (hr : 2 ≤ r) (hp_deg : pPow * (r - 1) ≤ d)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) :
    let P : ℝ[X] := (fejerPowPoly r pPow θ₀).comp (affineUnit n)
    (p * P).natDegree ≤ 2 * d ∧ ∀ j ≤ n, |(p * P).eval (j : ℝ)| ≤ B := by
  intro P
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le n))
  refine ⟨natDegree_mul_le.trans ?_, fun j hj => ?_⟩
  · have haff : (affineUnit n).natDegree ≤ 1 := by
      unfold affineUnit
      nat_degree
    have hP : P.natDegree ≤ pPow * (r - 1) * 1 :=
      natDegree_comp_le.trans (Nat.mul_le_mul (natDegree_fejerPowPair_le hr θ₀ pPow).1 haff)
    omega
  · have ht := eval_fejerPowPoly_mem_Icc (Nat.le_of_succ_le hr) pPow θ₀
      (affine_mem_Icc_neg_one_one hn ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩)
    rw [eval_mul, eval_comp, eval_affineUnit, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul (hB j hj) ht.2 ht.1 hB0).trans (by linarith)

private theorem abs_eval_fejer_damped_max_le {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hkn : k ≤ n)
    (hd2_lo : 5 * n < 8 * d ^ 2) (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    {x₀ xStar : ℝ} (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2))
    (hxStar : xStar ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let P : ℝ[X] := (fejerPowPoly r (d / r) (Real.arccos (1 - 2 * x₀ / (n : ℝ)))).comp
      (affineUnit n)
    (∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), |(p * P).eval x| ≤ |(p * P).eval xStar|) →
    |(p * P).eval xStar| ≤ (4 / 3 : ℝ) * B := by
  intro r P hmax
  obtain ⟨hr2, _, hr_sq, hp_deg, hdn, hqd2, hk_ge⟩ := interior_ez_rq_bounds hkn hd2_lo hd2_hi
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le n))
  obtain ⟨hQ_deg, hQ_B⟩ := fejer_damped_deg_and_bound hn hp hr2 hp_deg hB
  set a : ℝ := 32 * (d : ℝ) ^ 2 / (n : ℝ)
  have ha_le : a + 1 / 2 ≤ (k : ℝ) / 64 := by
    have ha128 : a ≤ (k : ℝ) / 128 :=
      (div_le_div_iff₀ hnpos (by norm_num)).mpr (by cast_nlinarith only [hd2_hi])
    cast_linarith only [hk_ge, ha128]
  by_cases hint : xStar ∈ Set.Icc (a + 1 / 2) ((n : ℝ) - (a + 1 / 2))
  · have hda : 4 * ((2 * d : ℕ) : ℝ) ^ 2 ≤ a * ((n : ℝ) - a) := by
      have hmul : a * ((n : ℝ) / 2) = 16 * (d : ℝ) ^ 2 := by
        dsimp only [a]
        field_simp [hnpos.ne']
        ring
      cast_nlinarith only [ha_le, hkn, hmul, show (0 : ℝ) ≤ a by positivity]
    exact abs_eval_le_four_thirds_mul_of_interior_max hQ_deg hQ_B (by positivity) hda hint hmax
  · have hbdy : xStar ≤ (k : ℝ) / 64 ∨ (n : ℝ) - (k : ℝ) / 64 ≤ xStar := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hint
      exact hint.elim (fun h1 => Or.inl (by linarith only [h1, ha_le]))
        (fun h2 => Or.inr (by linarith only [h2, ha_le]))
    have ht := eval_fejerPowPoly_mem_Icc (Nat.le_of_succ_le hr2) (d / r)
      (Real.arccos (1 - 2 * x₀ / (n : ℝ))) (affine_mem_Icc_neg_one_one hn hxStar)
    rw [eval_mul, eval_comp, eval_affineUnit, abs_mul, abs_of_nonneg ht.1]
    have hprod := mul_le_mul (abs_eval_le_exp_coppersmith_rivlin hp hdn hqd2 hB hxStar)
      (fejerPowPoly_boundary_le (p := d / r) (by omega) hn (Nat.le_of_succ_le hr2) hr_sq hx₀ hxStar
        hbdy)
      ht.1 (by positivity)
    have hcancel := mul_le_mul_of_nonneg_right
      (exp_mul_inv_25_pow_le_one (interior_ez_forty_q_le hkn hd2_lo hd2_hi)) hB0
    nlinarith only [hprod, hcancel, hB0]

/-- **Generalized interior Ehlich–Zeller boundedness** [EhlichZeller1964], [CoppersmithRivlin1992]:
if `p` has degree at most `d`, `1_000_000 * d ^ 2 ≤ n * k`, and `|p(j)| ≤ B` on `{0, …, n}`, then
`|p(x₀)| ≤ (8 / 3) * B` for every `x₀ ∈ [k / 2, n - k / 2]`. -/
theorem abs_eval_le_eight_thirds_of_interior {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2)) :
    |p.eval x₀| ≤ (8 / 3 : ℝ) * B := by
  have hkn : k ≤ n := Nat.cast_le.mp (by linarith only [hx₀.1, hx₀.2] : (k : ℝ) ≤ n)
  rcases Nat.eq_zero_or_pos k with rfl | (hk1 : 1 ≤ k)
  · have hpC := eq_C_of_natDegree_eq_zero
      (Nat.le_zero.mp ((by nlinarith only [hd2_hi] : d = 0) ▸ hp))
    have h0 := hB 0 (Nat.zero_le n)
    rw [hpC, eval_C] at h0 ⊢
    linarith only [h0, abs_nonneg (p.coeff 0)]
  have hn : 0 < n := by omega
  have hx₀Icc : x₀ ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
    ⟨by linarith [hx₀.1, Nat.cast_nonneg (α := ℝ) k],
      by linarith [hx₀.2, Nat.cast_nonneg (α := ℝ) k]⟩
  by_cases hd2_lo : 8 * d ^ 2 ≤ 5 * n
  · cast_nlinarith only [sub_mul_abs_eval_le_of_forall_nat hp hn hB hx₀Icc, hd2_lo, hn,
      abs_nonneg (p.eval x₀)]
  · push Not at hd2_lo
    obtain ⟨hr2, _⟩ := interior_ez_rq_bounds hkn hd2_lo hd2_hi
    set r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    set θ₀ : ℝ := Real.arccos (1 - 2 * x₀ / (n : ℝ))
    set P : ℝ[X] := (fejerPowPoly r (d / r) θ₀).comp (affineUnit n)
    obtain ⟨xStar, hxStar, hmax⟩ := exists_max_abs_eval_Icc (p * P) (Nat.cast_nonneg n)
    have hQ_x₀ := (hmax x₀ hx₀Icc).trans
      (abs_eval_fejer_damped_max_le hp hkn hd2_lo hd2_hi hB hx₀ hxStar hmax)
    have ht₀ := affine_mem_Icc_neg_one_one hn hx₀Icc
    have hP_x₀ : (1 / 2 : ℝ) ≤ (fejerPowPoly r (d / r) θ₀).eval (1 - 2 * x₀ / (n : ℝ)) := by
      rw [← Real.cos_arccos ht₀.1 ht₀.2, eval_fejerPowPoly_cos, sub_self,
        fejerKernel_zero (Nat.le_of_succ_le hr2), one_pow]
      linarith [pow_nonneg (fejerKernel_nonneg (Nat.le_of_succ_le hr2)
        (Real.arccos (1 - 2 * x₀ / (n : ℝ)) + θ₀)) (d / r)]
    rw [eval_mul, eval_comp, eval_affineUnit, abs_mul,
      abs_of_nonneg (eval_fejerPowPoly_mem_Icc (Nat.le_of_succ_le hr2) (d / r) θ₀ ht₀).1] at hQ_x₀
    nlinarith only [hQ_x₀, hP_x₀, abs_nonneg (p.eval x₀)]

private theorem mul_mul_sq_le_of_deriv_large_k {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 2_000_000 ≤ k)
    {B δ ξ : ℝ} (hδ0 : 0 < δ) (hδB : δ ≤ B)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    (hξ : ξ ∈ Set.Icc ((k : ℝ) - 1) ((n : ℝ) - (k : ℝ) + 1))
    (hderiv : δ ≤ |p.derivative.eval ξ|) :
    (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 6_000_000 * B ^ 2 * (d : ℝ) ^ 2 := by
  by_cases hdeg_hi : 1_000_000 * d ^ 2 ≤ n * k
  · have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp
      (fun x hx => abs_eval_le_eight_thirds_of_interior hp hdeg_hi hB hx)
      (x := ξ) ⟨by cast_linarith only [hk, hξ.1], by cast_linarith only [hk, hξ.2]⟩
    have hprod : (n : ℝ) * (k : ℝ) / 32 ≤
        (ξ - (k : ℝ) / 2) * (((n : ℝ) - (k : ℝ) / 2) - ξ) := by
      rcases le_total (ξ - (k : ℝ) / 2) ((n : ℝ) / 8) with hle | hge
      · nlinarith only [show (k : ℝ) / 4 ≤ ξ - (k : ℝ) / 2 by cast_linarith only [hk, hξ.1],
          show (n : ℝ) / 4 ≤ (n : ℝ) - (k : ℝ) / 2 - ξ by cast_linarith only [hk, hξ.1, hξ.2, hle],
          Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      · nlinarith only [
          show (k : ℝ) / 4 ≤ (n : ℝ) - (k : ℝ) / 2 - ξ by cast_linarith only [hk, hξ.2],
          hge, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    have hsq := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul (Real.sqrt_le_sqrt hprod) hderiv hδ0.le (Real.sqrt_nonneg _)).trans hbern) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq, sq_nonneg ((d : ℝ) * B)]
  · cast_nlinarith only [Nat.lt_of_not_le hdeg_hi, show δ ^ 2 ≤ B ^ 2 by nlinarith only [hδ0, hδB],
      sq_nonneg δ, sq_nonneg (d : ℝ)]

/-- **Univariate Paturi interior derivative-degree inequality** [Paturi1992]: if `p` has degree at
most `d`, `|p(j)| ≤ B` on `{0, …, n}`, and `|p'(ξ)| ≥ δ` at some `ξ ∈ [k - 1, n - k + 1]` with
`0 ≤ δ ≤ B`, then `n * k * δ ^ 2 ≤ 6_000_000 * B ^ 2 * d ^ 2`. -/
theorem mul_mul_sq_le_of_deriv_at_interior {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d)
    {B δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hδB : δ ≤ B)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    (hξ : ξ ∈ Set.Icc ((k : ℝ) - 1) ((n : ℝ) - (k : ℝ) + 1))
    (hderiv : δ ≤ |p.derivative.eval ξ|) :
    (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 6_000_000 * B ^ 2 * (d : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  rcases Nat.eq_zero_or_pos k with rfl | (hk : 1 ≤ k)
  · simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  rcases hδ0.eq_or_lt with rfl | hδpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  by_cases hk_small : k < 2_000_000
  · have hmk := mul_le_sq_mul_of_le_abs_eval_derivative hp hn (fun j hj => abs_le.mp (hB j hj))
      ⟨by cast_linarith only [hk, hξ.1], by cast_linarith only [hk, hξ.2]⟩ hδ0 hderiv
    have h1 : δ * (n : ℝ) ≤ 3 * B * (d : ℝ) ^ 2 := by nlinarith only [hmk, hδB, sq_nonneg (d : ℝ)]
    have h2 : (k : ℝ) * δ ≤ 2_000_000 * B := by
      cast_nlinarith only [show k ≤ 2_000_000 by omega, hδ0, hδB]
    linarith only [mul_le_mul h2 h1 (by positivity) (by linarith only [hδ0, hδB])]
  · exact mul_mul_sq_le_of_deriv_large_k hp (Nat.le_of_not_lt hk_small) hδpos hδB hB hξ hderiv

end Cslib.ForMathlib.Polynomial
