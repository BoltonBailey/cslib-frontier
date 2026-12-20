/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Foundations.Combinatorics.Partition.Basis
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Combinatorics.Partition.AndrewsInequalities
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SumIntegralComparisons

/-!
# An upper bound for basis partitions

Let `B(n)` be the number of basis partitions of `n`. This file proves, for `0 < t ≤ 1`,
`B(n) ≤ e^(nt + ψ̄/t) (β + √(6π / (5t)))` with `ψ̄ = 4843/5000` and `β = 1707/707`.

The generating function of `B` is `∑_r q^(r²) ∏_{k ≤ r} (1 + q^k) / (1 - q^k)`, so at `q = e^(-t)`
the number `B(n) e^(-nt)` is at most `∑_r T_r` with
`T_r = e^(-t r²) ∏_{k ≤ r} (1 + e^(-tk)) / (1 - e^(-tk))`; only finite partial sums of the
generating function are used. Then:

* `log T_r ≤ ψ(rt) / t` with `ψ(v) = -v² + v log 2 - v log v + v + v³/36`, by the mean value
  theorem and `log ((1 + e^(-v)) / (1 - e^(-v))) ≤ log 2 - log v + v² / 12`;
* `ψ(v) ≤ ψ̄ - (5/6)(v - 61/100)²` on `[0, 2]`, so the terms with `rt < 1` are bounded by a
  Gaussian, whose sum over the integers is at most `1 + √(6π / (5t))`;
* for `rt ≥ 1` the ratio `T_{r+1} / T_r` is at most `293/1000`, so the tail is a geometric series.

## Main results

* `Cslib.ForMathlib.Nat.Partition.card_basisPartitions_le`: the bound for `B(n)`.
-/

public section

open Finset Real

namespace Cslib.ForMathlib.Nat.Partition

namespace Andrews

/-! ### Partial sums of the generating function -/

private theorem sum_conv_le {a b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i) (L : ℕ) :
    ∑ m ∈ range (L + 1), ∑ j ∈ range (m + 1), a j * b (m - j) ≤
      (∑ j ∈ range (L + 1), a j) * ∑ i ∈ range (L + 1), b i := by
  rw [sum_comm' (t' := range (L + 1)) (s' := fun j => Ico j (L + 1))
    (fun m j => by simp only [mem_range, mem_Ico]; omega), sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum, sum_Ico_eq_sum_range]
  refine mul_le_mul_of_nonneg_left ?_ (ha j)
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun i _ _ => hb i)

/-- `∑_{j ≤ L} c(j) xʲ ≤ (1 + y) / (1 - y)` for `y = x^(d+1)`, where `c(0) = 1`, `c(j) = 2` for
`d + 1 ∣ j > 0` and `c(j) = 0` otherwise. -/
private theorem sum_factor_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (d L : ℕ) :
    ∑ j ∈ range (L + 1), (if j = 0 then 1 else if (d + 1) ∣ j then 2 else 0 : ℝ) * x ^ j ≤
      (1 + x ^ (d + 1)) / (1 - x ^ (d + 1)) := by
  set y := x ^ (d + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hsub : (range (L + 1)).filter (fun j => j ≠ 0 ∧ (d + 1) ∣ j) ⊆
      (range (L + 1)).image (fun i => (d + 1) * (i + 1)) := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    obtain ⟨hjL, hj0, q, rfl⟩ := hj
    have hq : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hj0)
    refine mem_image.mpr ⟨q - 1, mem_range.mpr ?_, by rw [Nat.sub_add_cancel hq]⟩
    have : q ≤ (d + 1) * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  have hgeom : ∑ i ∈ range (L + 1), y ^ (i + 1) ≤ y / (1 - y) := by
    have h := geom_sum_mul y (L + 1)
    have h2 : ∑ i ∈ range (L + 1), y ^ (i + 1) = y * ∑ i ∈ range (L + 1), y ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [le_div_iff₀ (by linarith), h2]
    have : 0 ≤ y ^ (L + 1) := by positivity
    nlinarith [mul_nonneg hy0 this]
  have hsplit : ∑ j ∈ range (L + 1), (if j = 0 then 1 else if (d + 1) ∣ j then 2 else 0 : ℝ) * x ^ j
      = 1 + 2 * ∑ j ∈ (range (L + 1)).filter (fun j => j ≠ 0 ∧ (d + 1) ∣ j), x ^ j := by
    have h1 : ∑ j ∈ range (L + 1), (if j = 0 then (1 : ℝ) else 0) = 1 := by simp
    rw [mul_sum, sum_filter]
    calc _ = ∑ j ∈ range (L + 1), ((if j = 0 then (1 : ℝ) else 0) +
          if j ≠ 0 ∧ (d + 1) ∣ j then 2 * x ^ j else 0) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases h0 : j = 0
          · simp [h0]
          · by_cases hd : (d + 1) ∣ j <;> simp [h0, hd]
      _ = _ := by rw [sum_add_distrib, h1]
  rw [hsplit]
  calc 1 + 2 * ∑ j ∈ (range (L + 1)).filter (fun j => j ≠ 0 ∧ (d + 1) ∣ j), x ^ j
      ≤ 1 + 2 * ∑ j ∈ (range (L + 1)).image (fun i => (d + 1) * (i + 1)), x ^ j := by
        gcongr
    _ = 1 + 2 * ∑ i ∈ range (L + 1), y ^ (i + 1) := by
        rw [sum_image (fun a _ b _ h => by
          have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h; omega)]
        simp only [y, ← pow_mul]
    _ ≤ 1 + 2 * (y / (1 - y)) := by gcongr
    _ = (1 + y) / (1 - y) := by field_simp; ring

/-- Partial sums of `∏_{k ≤ d} (1 + q^k) / (1 - q^k)` at `q = x`. -/
private theorem sum_gapCount_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (d L : ℕ) :
    ∑ m ∈ range (L + 1), (gapCount d m : ℝ) * x ^ m ≤
      ∏ k ∈ range d, (1 + x ^ (k + 1)) / (1 - x ^ (k + 1)) := by
  induction d generalizing L with
  | zero =>
    rw [sum_range_succ']
    simp [gapCount]
  | succ d ih =>
    set c : ℕ → ℝ := fun j => if j = 0 then 1 else if (d + 1) ∣ j then 2 else 0 with hc
    have hc0 : ∀ j, 0 ≤ c j * x ^ j := fun j => by
      simp only [hc]
      split_ifs <;> positivity
    have hrec : ∀ m, (gapCount (d + 1) m : ℝ) * x ^ m =
        ∑ j ∈ range (m + 1), (c j * x ^ j) * ((gapCount d (m - j) : ℝ) * x ^ (m - j)) := by
      intro m
      rw [gapCount, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hx : x ^ m = x ^ j * x ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
      rw [hx]
      simp only [hc]
      split_ifs with h1 h2
      · subst h1
        simp
      · push_cast
        ring
      · simp
    rw [sum_congr rfl fun m _ => hrec m]
    calc _ ≤ (∑ j ∈ range (L + 1), c j * x ^ j) *
          ∑ i ∈ range (L + 1), (gapCount d i : ℝ) * x ^ i :=
          sum_conv_le hc0 (fun i => by positivity) L
      _ ≤ ((1 + x ^ (d + 1)) / (1 - x ^ (d + 1))) *
          ∏ k ∈ range d, (1 + x ^ (k + 1)) / (1 - x ^ (k + 1)) := by
          refine mul_le_mul (sum_factor_le hx0 hx1 d L) (ih L)
            (sum_nonneg fun i _ => by positivity) ?_
          have : 0 ≤ 1 - x ^ (d + 1) := by
            have := pow_lt_one₀ hx0 hx1 (n := d + 1) (by omega)
            linarith
          positivity
      _ = _ := by rw [prod_range_succ, mul_comm]

/-- `B(n) xⁿ ≤ ∑_{r ≤ n} x^(r²) ∏_{k ≤ r} (1 + x^k) / (1 - x^k)` for `0 ≤ x < 1`. -/
private theorem basisCount_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (basisCount n : ℝ) * x ^ n ≤
      ∑ r ∈ range (n + 1), x ^ (r * r) * ∏ k ∈ range r, (1 + x ^ (k + 1)) / (1 - x ^ (k + 1)) := by
  rw [basisCount, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun r _ => ?_
  have hprod : 0 ≤ ∏ k ∈ range r, (1 + x ^ (k + 1)) / (1 - x ^ (k + 1)) := by
    refine prod_nonneg fun k _ => ?_
    have := pow_lt_one₀ hx0 hx1 (n := k + 1) (by omega)
    have : 0 ≤ 1 - x ^ (k + 1) := by linarith
    positivity
  split_ifs with h
  · have h1 := sum_gapCount_mul_pow_le hx0 hx1 r (n - r * r)
    have h2 : (gapCount r (n - r * r) : ℝ) * x ^ (n - r * r) ≤
        ∑ m ∈ range (n - r * r + 1), (gapCount r m : ℝ) * x ^ m :=
      single_le_sum (f := fun m => (gapCount r m : ℝ) * x ^ m) (fun _ _ => by positivity)
        (self_mem_range_succ _)
    have hx : x ^ n = x ^ (r * r) * x ^ (n - r * r) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
    rw [hx, show (gapCount r (n - r * r) : ℝ) * (x ^ (r * r) * x ^ (n - r * r)) =
      x ^ (r * r) * ((gapCount r (n - r * r) : ℝ) * x ^ (n - r * r)) by ring]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
  · simp only [Nat.cast_zero, zero_mul]
    positivity

/-! ### The product `∏ (1 + e^(-tk)) / (1 - e^(-tk))` -/

/-- `(1 + e^(-v)) / (1 - e^(-v))`, a factor of the generating function at `q = e^(-t)`. -/
private noncomputable def gfun (v : ℝ) : ℝ := (1 + exp (-v)) / (1 - exp (-v))

private theorem gfun_pos {v : ℝ} (hv : 0 < v) : 0 < gfun v := by
  have h1 : exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 0 < exp (-v) := exp_pos _
  exact _root_.div_pos (by linarith) (by linarith)

private theorem gfun_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : gfun v ≤ gfun u := by
  have h1 : exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : exp (-v) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
  have h3 : 0 < exp (-v) := exp_pos _
  rw [gfun, gfun, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `F(v) = v log 2 - v log v + v + v³/36`, whose derivative bounds `log (gfun v)`. -/
private noncomputable def Fb (v : ℝ) : ℝ := v * Real.log 2 + negMulLog v + v + v ^ 3 / 36

private theorem hasDerivAt_Fb {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt Fb (Real.log 2 - Real.log v + v ^ 2 / 12) v := by
  have h := ((((hasDerivAt_id' v).mul_const (Real.log 2)).add (hasDerivAt_negMulLog hv)).add
    (hasDerivAt_id' v)).add ((hasDerivAt_pow 3 v).div_const 36)
  change HasDerivAt (fun x => x * Real.log 2 + negMulLog x + x + x ^ 3 / 36) _ v
  convert h using 1
  rw [show (3 : ℕ) - 1 = 2 from rfl]
  push_cast
  ring

private theorem continuous_Fb : Continuous Fb := by
  unfold Fb
  fun_prop

/-- One step of the comparison of `∑ log (gfun (t k))` with `∫ F'`, by the mean value theorem. -/
private theorem gfun_le_exp {t : ℝ} (ht : 0 < t) (k : ℕ) :
    gfun (t * (k + 1)) ≤ exp ((Fb (t * (k + 1)) - Fb (t * k)) / t) := by
  have hk : 0 ≤ t * k := mul_nonneg ht.le k.cast_nonneg
  have hab : t * k < t * (k + 1) := by nlinarith
  obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope (f := Fb)
    (f' := fun v => Real.log 2 - Real.log v + v ^ 2 / 12) (hab := hab)
    (hfc := continuous_Fb.continuousOn)
    (hff' := fun x hx => hasDerivAt_Fb (lt_of_le_of_lt hk hx.1).ne')
  have hξ0 : 0 < ξ := lt_of_le_of_lt hk hξ.1
  rw [show t * (k + 1) - t * k = t by ring] at hd
  have key : Real.log (gfun (t * (k + 1))) ≤ Real.log 2 - Real.log ξ + ξ ^ 2 / 12 :=
    (Real.log_le_log (gfun_pos (by linarith)) (gfun_anti hξ0 hξ.2.le)).trans (log_coth_le hξ0)
  rw [← exp_log (gfun_pos (by linarith))]
  exact exp_le_exp.mpr (key.trans_eq hd)

private theorem prod_gfun_le {t : ℝ} (ht : 0 < t) (r : ℕ) :
    ∏ k ∈ range r, gfun (t * (k + 1)) ≤ exp (Fb (t * r) / t) := by
  induction r with
  | zero => simp [Fb]
  | succ r ih =>
    rw [prod_range_succ]
    calc _ ≤ exp (Fb (t * r) / t) * exp ((Fb (t * (r + 1)) - Fb (t * r)) / t) :=
          mul_le_mul ih (gfun_le_exp ht r) (gfun_pos (mul_pos ht (by positivity))).le
            (exp_pos _).le
      _ = exp (Fb (t * ↑(r + 1)) / t) := by real_log

/-! ### The bound on `[0, 2]` -/

private theorem log_div_le : Real.log (1250 / 381) ≤ 11881 / 10000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11881 / 10000) 13)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The tangent line of `v log v` at `v₀ = 381/625`. -/
private theorem negMulLog_le {v : ℝ} (hv : 0 ≤ v) :
    negMulLog v ≤ -v * Real.log (381 / 625) - v + 381 / 625 := by
  rcases hv.eq_or_lt with rfl | hv
  · norm_num
  · have h := Real.one_sub_inv_le_log_of_pos (x := v / (381 / 625)) (by positivity)
    rw [Real.log_div hv.ne' (by norm_num), inv_div] at h
    have e : v * (381 / 625 / v) = 381 / 625 := by field_simp
    rw [negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left h hv.le]

/-- `ψ(v) = -v² + F(v) ≤ ψ̄ - (5/6)(v - 61/100)²` on `[0, 2]`. -/
private theorem Fb_le {v : ℝ} (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    -v ^ 2 + Fb v ≤ 4843 / 5000 - 5 / 6 * (v - 61 / 100) ^ 2 := by
  have h1 := negMulLog_le hv0
  have h2 : Real.log 2 - Real.log (381 / 625) ≤ 11881 / 10000 := by real_log [log_div_le]
  rw [Fb]
  nlinarith [mul_le_mul_of_nonneg_left h2 hv0,
    mul_nonneg (sq_nonneg (v - 6062 / 10000)) (sub_nonneg.2 hv2), sq_nonneg (v - 6062 / 10000)]

/-- `T_r = e^(-t r²) ∏_{k < r} gfun (t (k + 1))`, the `r`-th term of the generating function. -/
private noncomputable def T (t : ℝ) (r : ℕ) : ℝ :=
  exp (-(t * r ^ 2)) * ∏ k ∈ range r, gfun (t * (k + 1))

private theorem T_nonneg {t : ℝ} (ht : 0 < t) (r : ℕ) : 0 ≤ T t r :=
  mul_nonneg (exp_pos _).le
    (prod_nonneg fun _ _ => (gfun_pos (mul_pos ht (by positivity))).le)

private theorem T_le {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : t * r ≤ 2) :
    T t r ≤ exp (4843 / 5000 / t) * exp (-(5 * t / 6) * (r - 61 / 100 / t) ^ 2) := by
  have key := Fb_le (mul_nonneg ht.le r.cast_nonneg) hr
  have hprod := prod_gfun_le ht r
  have hpos : 0 < ∏ k ∈ range r, gfun (t * (k + 1)) :=
    prod_pos fun _ _ => gfun_pos (mul_pos ht (by positivity))
  real_log [T, hprod]

/-! ### The tail -/

private theorem exp_neg_two_mul_gfun_one_le : exp (-2) * gfun 1 ≤ 293 / 1000 := by
  have hE : (27182818283 / 10000000000 : ℝ) < exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this
    linarith
  have ha : 0 < exp (-1) := exp_pos _
  have hprod : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  have ha1 : exp (-1) ≤ 10000000000 / 27182818283 := by
    nlinarith [mul_lt_mul_of_pos_left hE ha]
  have h2 : exp (-2) = exp (-1) ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [gfun, h2, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sq_nonneg (exp (-1))),
    mul_nonneg (sub_nonneg.2 ha1) ha.le]

private theorem T_succ_le {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 1 ≤ t * r) :
    T t (r + 1) ≤ 293 / 1000 * T t r := by
  have h1 : exp (-(t * (2 * r + 1))) ≤ exp (-2) := exp_le_exp.mpr (by nlinarith)
  have h2 : gfun (t * (r + 1)) ≤ gfun 1 := gfun_anti one_pos (by nlinarith)
  have h3 : 0 < gfun (t * (r + 1)) := gfun_pos (mul_pos ht (by positivity))
  have hT : T t (r + 1) = T t r * (exp (-(t * (2 * r + 1))) * gfun (t * (r + 1))) := by
    simp only [T, prod_range_succ, Nat.cast_add, Nat.cast_one]
    rw [show -(t * ((r : ℝ) + 1) ^ 2) = -(t * r ^ 2) + -(t * (2 * r + 1)) by ring, exp_add]
    ring
  rw [hT, mul_comm (293 / 1000 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (T_nonneg ht r)
  calc _ ≤ exp (-2) * gfun 1 := mul_le_mul h1 h2 h3.le (exp_pos _).le
    _ ≤ 293 / 1000 := exp_neg_two_mul_gfun_one_le

/-! ### Sums of a Gaussian over the integers -/

private theorem gauss_le_of_le {b c x y : ℝ} (hb : 0 < b) (hxy : x ≤ y) (hyc : y ≤ c) :
    exp (-b * (x - c) ^ 2) ≤ exp (-b * (y - c) ^ 2) :=
  exp_le_exp.mpr (by
    nlinarith [mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 hxy) (by linarith : 0 ≤ 2 * c - x - y))])

private theorem gauss_le_of_ge {b c x y : ℝ} (hb : 0 < b) (hxy : x ≤ y) (hcx : c ≤ x) :
    exp (-b * (y - c) ^ 2) ≤ exp (-b * (x - c) ^ 2) :=
  exp_le_exp.mpr (by
    nlinarith [mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 hxy) (by linarith : 0 ≤ x + y - 2 * c))])

/-- The two terms next to the peak: the smaller is at most the integral between them, the
larger at most `1`. -/
private theorem gauss_mid_le {b c : ℝ} (hb : 0 < b) (j : ℕ) :
    exp (-b * (j - c) ^ 2) + exp (-b * (j + 1 - c) ^ 2) ≤
      1 + ∫ x in (j : ℝ)..j + 1, exp (-b * (x - c) ^ 2) := by
  set g : ℝ → ℝ := fun x => exp (-b * (x - c) ^ 2) with hg
  have hle : ∀ x, g x ≤ 1 := fun x =>
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg (x - c))])
  have hmin : ∀ x ∈ Set.Icc (j : ℝ) (j + 1), min (g j) (g (j + 1)) ≤ g x := by
    intro x hx
    rcases le_total x c with hxc | hxc
    · exact (min_le_left _ _).trans (gauss_le_of_le hb hx.1 hxc)
    · exact (min_le_right _ _).trans (gauss_le_of_ge hb hx.2 hxc)
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
    (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous g).intervalIntegrable _ _) hmin
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hint
  linarith [min_add_max (g j) (g (j + 1)), max_le (hle j) (hle (j + 1))]

/-- `∑_{r < L} e^(-b (r - c)²) ≤ 1 + √(π / b)` for `b > 0` and `c ≥ 0`. -/
private theorem sum_gauss_le {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (L : ℕ) :
    ∑ r ∈ range L, exp (-b * ((r : ℝ) - c) ^ 2) ≤ 1 + √(π / b) := by
  set g : ℝ → ℝ := fun x => exp (-b * (x - c) ^ 2) with hg
  have gc : Continuous g := by fun_prop
  set j := ⌊c⌋₊
  have hj : (j : ℝ) ≤ c := Nat.floor_le hc
  have hj' : c < j + 1 := Nat.lt_floor_add_one c
  have h1 : ∑ i ∈ range j, g i ≤ ∫ x in (0 : ℝ)..j, g x := by
    have := MonotoneOn.sum_le_integral (x₀ := 0) (a := j) (f := g)
      fun x _ y hy hxy => gauss_le_of_le hb hxy (by linarith [hy.2])
    simpa only [zero_add] using this
  have h2 : g j + g (j + 1) ≤ 1 + ∫ x in (j : ℝ)..j + 1, g x := gauss_mid_le hb j
  have h3 : ∑ i ∈ range L, g (j + 2 + i) ≤ ∫ x in (j + 1 : ℝ)..j + 1 + L, g x := by
    have := AntitoneOn.sum_le_integral (x₀ := j + 1) (a := L) (f := g)
      fun x hx y _ hxy => gauss_le_of_ge hb hxy (by linarith [hx.1])
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
    push_cast
    ring_nf
  have hJ : (∫ x in (0 : ℝ)..j, g x) + (∫ x in (j : ℝ)..j + 1, g x) +
      ∫ x in (j + 1 : ℝ)..j + 1 + L, g x = ∫ x in (0 : ℝ)..j + 1 + L, g x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable _ _)
      (gc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (gc.intervalIntegrable _ _) (gc.intervalIntegrable _ _)]
  have hW : ∫ x in (0 : ℝ)..j + 1 + L, g x ≤ √(π / b) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine (MeasureTheory.setIntegral_le_integral
      ((integrable_exp_neg_mul_sq hb).comp_sub_right c)
      (Filter.Eventually.of_forall fun x => (exp_pos _).le)).trans_eq ?_
    exact (MeasureTheory.integral_sub_right_eq_self (fun x => exp (-b * x ^ 2)) c).trans
      (integral_gaussian b)
  calc ∑ r ∈ range L, g r ≤ ∑ r ∈ range (j + 2 + L), g r :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun _ _ _ => (exp_pos _).le
    _ = ∑ i ∈ range j, g i + (g j + g (j + 1)) + ∑ i ∈ range L, g (j + 2 + i) := by
        rw [sum_range_add, show j + 2 = j + 1 + 1 by omega, sum_range_succ, sum_range_succ]
        push_cast
        ring_nf
    _ ≤ 1 + √(π / b) := by linarith

/-! ### Assembly -/

private theorem sum_T_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (N : ℕ) :
    ∑ r ∈ range N, T t r ≤ exp (4843 / 5000 / t) * (1707 / 707 + √(6 * π / (5 * t))) := by
  set R := ⌈1 / t⌉₊
  have hR1 : 1 ≤ t * R := by
    calc (1 : ℝ) = t * (1 / t) := by field_simp
      _ ≤ t * R := mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht0.le
  have hR2 : t * R ≤ 2 := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (show 0 ≤ 1 / t by positivity)) ht0
    have e : t * (1 / t + 1) = 1 + t := by field_simp
    linarith
  set E := exp (4843 / 5000 / t)
  have hlow : ∑ r ∈ range R, T t r ≤ E * (1 + √(6 * π / (5 * t))) := by
    calc ∑ r ∈ range R, T t r ≤ ∑ r ∈ range R, E * exp (-(5 * t / 6) * (r - 61 / 100 / t) ^ 2) :=
          sum_le_sum fun r hr => T_le ht0 (by
            have : (r : ℝ) ≤ R := by exact_mod_cast (mem_range.mp hr).le
            nlinarith)
      _ ≤ E * (1 + √(π / (5 * t / 6))) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_gauss_le (by linarith) (div_nonneg (by norm_num) ht0.le) R) (exp_pos _).le
      _ = _ := by
          congr 3
          field_simp
  have hhigh : ∀ i, T t (R + i) ≤ (293 / 1000) ^ i * E := by
    intro i
    induction i with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      refine (T_le ht0 hR2).trans (mul_le_of_le_one_right (exp_pos _).le ?_)
      exact Real.exp_le_one_iff.mpr (by
        nlinarith [mul_nonneg (by linarith : 0 ≤ 5 * t / 6) (sq_nonneg ((R : ℝ) - 61 / 100 / t))])
    | succ i ih =>
      calc T t (R + (i + 1)) ≤ 293 / 1000 * T t (R + i) :=
            T_succ_le (r := R + i) ht0 (by push_cast; nlinarith [mul_nonneg ht0.le i.cast_nonneg])
        _ ≤ _ := by
            rw [pow_succ]
            nlinarith [ih]
  have hgeom : ∑ i ∈ range N, (293 / 1000 : ℝ) ^ i ≤ 1000 / 707 := by
    have h := geom_sum_mul (293 / 1000 : ℝ) N
    have : 0 ≤ (293 / 1000 : ℝ) ^ N := by positivity
    nlinarith
  calc ∑ r ∈ range N, T t r ≤ ∑ r ∈ range (R + N), T t r :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun r _ _ => T_nonneg ht0 r
    _ = ∑ r ∈ range R, T t r + ∑ i ∈ range N, T t (R + i) := sum_range_add _ _ _
    _ ≤ E * (1 + √(6 * π / (5 * t))) + (∑ i ∈ range N, (293 / 1000 : ℝ) ^ i) * E := by
        rw [sum_mul]
        exact _root_.add_le_add hlow (sum_le_sum fun i _ => hhigh i)
    _ ≤ E * (1 + √(6 * π / (5 * t))) + 1000 / 707 * E :=
        _root_.add_le_add le_rfl (mul_le_mul_of_nonneg_right hgeom (exp_pos _).le)
    _ = _ := by ring

private theorem exp_neg_pow (t : ℝ) (m : ℕ) : exp (-t) ^ m = exp (-(t * m)) := by real_log

/-- `B(n) ≤ e^(nt + ψ̄/t) (β + √(6π / (5t)))` for `0 < t ≤ 1`. -/
private theorem basisCount_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    (basisCount n : ℝ) ≤
      exp (n * t + 4843 / 5000 / t) * (1707 / 707 + √(6 * π / (5 * t))) := by
  have h := basisCount_mul_pow_le (exp_pos (-t)).le (Real.exp_lt_one_iff.mpr (by linarith)) n
  have hT : ∑ r ∈ range (n + 1), exp (-t) ^ (r * r) * ∏ k ∈ range r,
      (1 + exp (-t) ^ (k + 1)) / (1 - exp (-t) ^ (k + 1)) = ∑ r ∈ range (n + 1), T t r := by
    refine sum_congr rfl fun r _ => ?_
    rw [T, exp_neg_pow, Nat.cast_mul, ← sq]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [gfun, exp_neg_pow]
    push_cast
    rfl
  rw [hT] at h
  have hE : exp (-t) ^ n * exp (n * t) = 1 := by real_log
  calc (basisCount n : ℝ) = basisCount n * exp (-t) ^ n * exp (n * t) := by
        rw [mul_assoc, hE, mul_one]
    _ ≤ (∑ r ∈ range (n + 1), T t r) * exp (n * t) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ ≤ exp (4843 / 5000 / t) * (1707 / 707 + √(6 * π / (5 * t))) * exp (n * t) :=
        mul_le_mul_of_nonneg_right (sum_T_le ht0 ht1 _) (exp_pos _).le
    _ = _ := by real_log

end Andrews

/-- The number of basis partitions of `n` is at most `e^(nt + ψ̄/t) (β + √(6π / (5t)))` for
`0 < t ≤ 1`, with `ψ̄ = 4843/5000` and `β = 1707/707`. -/
theorem card_basisPartitions_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    (#(basisPartitions n) : ℝ) ≤
      exp (n * t + 4843 / 5000 / t) * (1707 / 707 + √(6 * π / (5 * t))) := by
  rw [card_basisPartitions]
  exact Andrews.basisCount_le ht0 ht1 n

end Cslib.ForMathlib.Nat.Partition
