/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Internal.BadCases
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogbSqrt

/-!
# Expected Excess-Size Shrinkage Bound (Lemma 7.2)

Internal expected excess-size induction for Håstad's `p²` De Morgan formula shrinkage proof
[Hastad1998, Lemma 7.2, author's PDF p. 9], covering the small-`q` induction, the large-`q`
induction, and the unified bound `E2_le_general` for `0 < p ≤ 1 / 5`.

## Main results

- `Cslib.Circuits.Formula.Hastad.Internal.qParam_le_five_halves`: `qParam p ≤ (5 / 2) * p` for
  `0 ≤ p ≤ 1 / 5`.
- `Cslib.Circuits.Formula.Hastad.Internal.E2_le_general`: general expected excess-size upper bound
  for constant-free De Morgan formulas when `0 < p ≤ 1 / 5`.

## References

- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Formula.Hastad.Internal

open Cslib.Circuits.Formula.Hastad
open Cslib.ForMathlib.Real (one_le_logb_two logb_two_mul sqrt_le_mul_sqrt)

variable {n : ℕ}

/-- The `x^(3/2) = x * √x` factor appearing throughout Lemma 7.2. -/
private noncomputable abbrev pow32 (x : ℝ) : ℝ := x * Real.sqrt x

private theorem pow32_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : pow32 a ≤ pow32 b :=
  mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) (ha.trans hab)

private theorem pow32_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) : pow32 x = (Real.sqrt x) ^ 3 := by
  rw [pow_succ, Real.sq_sqrt hx]

private theorem pow32_le_of_le_mul {a M : ℝ} (c d : ℝ) (hM : 0 ≤ M) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c ≤ d ^ 2) (h : a ≤ c * M) :
    pow32 a ≤ (c * d) * pow32 M := by
  have hs : Real.sqrt a ≤ d * Real.sqrt M := sqrt_le_mul_sqrt hd (h.trans (by nlinarith))
  calc pow32 a ≤ (c * M) * (d * Real.sqrt M) :=
        mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)
    _ = (c * d) * pow32 M := by ring

private theorem sixty_cube_diff_ge {u v : ℝ} (hv1 : 1 ≤ v) (huv : u ^ 2 + 1 ≤ v ^ 2) :
    41 + 2 * u ≤ 60 * (v ^ 3 - u ^ 3) := by
  rcases le_or_gt u 0 with hu | hu
  · nlinarith [hv1, sq_nonneg u, mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg u)]
  · have h1 : (v + u) * (25 + u) ≤ 30 * (v ^ 2 + v * u + u ^ 2) := by nlinarith [hu, hv1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (v - u) by nlinarith [hu, hv1, huv])
    nlinarith [huv, hu, h2]

private theorem E2_and_le_log_three_halves {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize) (hq1 : hastadThresh p ψ₁.leafSize ≤ 1)
    (ih1 : E2 p ψ₁ ≤ 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * pow32 (Real.logb 2 ψ₁.leafSize))
    (ih2 : E2 p ψ₂ ≤ 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * pow32 (Real.logb 2 ψ₂.leafSize)) :
    E2 p (ψ₁.and ψ₂) ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      pow32 (Real.logb 2 (ψ₁.and ψ₂).leafSize) := by
  have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
  have hL_eq : ((ψ₁.and ψ₂).leafSize : ℝ) = (ψ₁.leafSize : ℝ) + (ψ₂.leafSize : ℝ) := by
    simp [DMFormula.leafSize]
  have hL1_pos : (0 : ℝ) < ψ₁.leafSize := Nat.cast_pos.mpr hψ₁.one_le_leafSize
  have hL2_pos : (0 : ℝ) < ψ₂.leafSize := Nat.cast_pos.mpr hψ₂.one_le_leafSize
  have hL_ge2 : (2 : ℝ) ≤ (ψ₁.and ψ₂).leafSize :=
    Nat.ofNat_le_cast.mpr (Nat.add_le_add hψ₁.one_le_leafSize hψ₂.one_le_leafSize)
  set u := Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ))
  set v := Real.sqrt (Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ))
  have hlog1_0 := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hψ₁.one_le_leafSize)
  have hlog_ge1 := one_le_logb_two hL_ge2
  have hv1 : 1 ≤ v := by simpa [v] using Real.sqrt_le_sqrt hlog_ge1
  have huv : u ^ 2 + 1 ≤ v ^ 2 := by
    rw [Real.sq_sqrt hlog1_0, Real.sq_sqrt (by linarith)]
    have := logb_two_mul hL1_pos.ne'
    linarith [Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 2 * (ψ₁.leafSize : ℝ) ≤ (ψ₁.and ψ₂).leafSize by
        linarith [Nat.cast_le (α := ℝ).mpr h12])]
  have hL1_term : 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * pow32 (Real.logb 2 ψ₁.leafSize) +
      41 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) + 2 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * u ≤
      60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * pow32 (Real.logb 2 (ψ₁.and ψ₂).leafSize) := by
    have hcube := sixty_cube_diff_ge hv1 huv
    rw [pow32_eq_sqrt_cube hlog1_0, pow32_eq_sqrt_cube (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ (qParam p) ^ 2 * ψ₁.leafSize)]
  have hL2_term : 60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * pow32 (Real.logb 2 ψ₂.leafSize) ≤
      60 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) * pow32 (Real.logb 2 (ψ₁.and ψ₂).leafSize) :=
    mul_le_mul_of_nonneg_left
      (pow32_mono (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hψ₂.one_le_leafSize))
        (Real.logb_le_logb_of_le one_lt_two hL2_pos (by linarith)))
      (by positivity)
  nth_rw 1 [hL_eq]
  linarith [hcomb, ih1, ih2, hL1_term, hL2_term]

private theorem E2_le_small_q {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst) (hq : hastadThresh p φ.leafSize ≤ 1) :
    E2 p φ ≤ 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * pow32 (Real.logb 2 φ.leafSize) := by
  revert hq
  refine dmFormula_noConst_ind_ordered
    (P := fun ψ => hastadThresh p ψ.leafSize ≤ 1 →
      E2 p ψ ≤ 60 * (qParam p) ^ 2 * (ψ.leafSize : ℝ) * pow32 (Real.logb 2 ψ.leafSize))
    ?_ ?_ ?_ ?_ hφ
  · intro ψ h hq
    simpa [E2_dual, DMFormula.leafSize_dual] using h (by simpa [DMFormula.leafSize_dual] using hq)
  · intro ψ₁ ψ₂ h hq
    have hcomm : (ψ₂.and ψ₁).leafSize = (ψ₁.and ψ₂).leafSize := Nat.add_comm _ _
    rw [E2_and_comm, ← hcomm]
    exact h (by rwa [hcomm])
  · intro i neg _
    rw [E2_lit]
    simp [DMFormula.leafSize]
  · intro ψ₁ ψ₂ hψ₁ hψ₂ h12 ih hq
    have hq1 := hastadThresh_mono hp0.le hp1 hψ₁.one_le_leafSize (by simp [DMFormula.leafSize]) hq
    have hq2 := hastadThresh_mono hp0.le hp1 hψ₂.one_le_leafSize (by simp [DMFormula.leafSize]) hq
    exact E2_and_le_log_three_halves hp0 hp1 hψ₁ hψ₂ h12 hq1
      (ih ψ₁ hψ₁ (Nat.lt_add_of_pos_right hψ₂.one_le_leafSize) hq1)
      (ih ψ₂ hψ₂ (Nat.lt_add_of_pos_left hψ₁.one_le_leafSize) hq2)

private theorem pow32_le_three_mul {a M : ℝ} (hM : 0 ≤ M) (h : a ≤ 2 * M) :
    pow32 a ≤ 3 * pow32 M := by
  simpa [show (2 : ℝ) * (3 / 2) = 3 by norm_num] using
    pow32_le_of_le_mul 2 (3 / 2) hM (by norm_num) (by norm_num) (by norm_num) h

private theorem one_le_logb_inv_qParam {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5) :
    1 ≤ Real.logb 2 (1 / qParam p) := by
  refine one_le_logb_two ?_
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  rw [le_div_iff₀ hq_pos, qParam, mul_div_assoc', div_le_iff₀ (by linarith)]
  linarith

private theorem logb_two_le_two_mul_logb_inv_q {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {K : ℕ} (hK : 1 ≤ K) (hKq : hastadThresh p K ≤ 1) :
    Real.logb 2 (K : ℝ) ≤ 2 * Real.logb 2 (1 / qParam p) := by
  have hq_pos : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hM1 := one_le_logb_inv_qParam hp0 hp15
  rcases eq_or_lt_of_le hK with rfl | hKgt1
  · simp only [Nat.cast_one, Real.logb_one]
    linarith
  · have hlog1 := one_le_logb_two (Nat.ofNat_le_cast.mpr hKgt1)
    have hK_pos : (0 : ℝ) < K := by positivity
    have hsq : (hastadThresh p K) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * qParam p)
        (Real.sqrt_nonneg ((K : ℝ) * Real.logb 2 (K : ℝ))), hKq]
    rw [hastadThresh, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK_pos.le (by linarith))] at hsq
    have hK_le : (K : ℝ) ≤ (1 / qParam p) ^ 2 := by
      rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos hq_pos)]
      nlinarith [sq_nonneg (qParam p), hlog1, hsq]
    calc Real.logb 2 (K : ℝ)
        ≤ Real.logb 2 ((1 / qParam p) ^ 2) := Real.logb_le_logb_of_le one_lt_two hK_pos hK_le
      _ = 2 * Real.logb 2 (1 / qParam p) := by
          rw [Real.logb_pow]
          norm_num

private theorem E2_and_le_large_q_both_small {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hψ₂ : ψ₂.NoConst)
    (h12 : ψ₁.leafSize ≤ ψ₂.leafSize)
    (hq' : 1 < hastadThresh p (ψ₁.and ψ₂).leafSize) (hq2 : hastadThresh p ψ₂.leafSize ≤ 1) :
    E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      pow32 (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  let M := Real.logb 2 (1 / qParam p)
  have hM1 : 1 ≤ M := one_le_logb_inv_qParam hp0 hp15
  have hsM1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have hq1 := hastadThresh_mono hp0.le hp1 hψ₁.one_le_leafSize h12 hq2
  have hE_sum := E2_and_le_log_three_halves hp0 hp1 hψ₁ hψ₂ h12 hq1
    (E2_le_small_q hp0 hp1 hψ₁ hq1) (E2_le_small_q hp0 hp1 hψ₂ hq2)
  have hL_ge1 : (1 : ℝ) ≤ ((ψ₁.and ψ₂).leafSize : ℝ) :=
    Nat.one_le_cast.mpr (le_trans hψ₁.one_le_leafSize (Nat.le_add_right _ _))
  have hlog_sum_le : Real.logb 2 ((ψ₁.and ψ₂).leafSize : ℝ) ≤ 4 * M := by
    have hlog2 := logb_two_le_two_mul_logb_inv_q hp0 hp15 hψ₂.one_le_leafSize hq2
    have h2L2 : ((ψ₁.and ψ₂).leafSize : ℝ) ≤ 2 * (ψ₂.leafSize : ℝ) := by
      rw [DMFormula.leafSize_and, Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ).mpr h12]
    have := logb_two_mul (Nat.cast_pos.mpr hψ₂.one_le_leafSize).ne'
    linarith [Real.logb_le_logb_of_le one_lt_two (by linarith) h2L2]
  have h2_bound : (2 : ℝ) ≤ 32 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * pow32 M := by
    have hsq : 1 < (hastadThresh p (ψ₁.and ψ₂).leafSize) ^ 2 := by nlinarith
    rw [hastadThresh, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two hL_ge1))] at hsq
    have h16 : 1 < 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M := by
      have hm := mul_le_mul_of_nonneg_left hlog_sum_le
        (by positivity : 0 ≤ 4 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ))
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsM1 (by linarith :
      0 ≤ 16 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) * M)]
  have h60_bound := mul_le_mul_of_nonneg_left
    (pow32_le_of_le_mul 4 2 (by linarith) (by norm_num) (by norm_num) (by norm_num) hlog_sum_le)
    (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ))
  linarith [hE_sum, h60_bound, h2_bound]

private theorem E2_and_le_large_q_one_small {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {ψ₁ ψ₂ : DMFormula n} (hψ₁ : ψ₁.NoConst) (hq1 : hastadThresh p ψ₁.leafSize ≤ 1)
    (ih2 : E2 p ψ₂ ≤ 600 * (qParam p) ^ 2 * (ψ₂.leafSize : ℝ) *
      pow32 (Real.logb 2 (1 / qParam p)) - 2) :
    E2 p (ψ₁.and ψ₂) ≤ 600 * (qParam p) ^ 2 * ((ψ₁.and ψ₂).leafSize : ℝ) *
      pow32 (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  let M := Real.logb 2 (1 / qParam p)
  have hM1 : 1 ≤ M := one_le_logb_inv_qParam hp0 hp15
  have hsM1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have h1_bound := E2_le_small_q hp0 hp1 hψ₁ hq1
  have hcomb := E2_and_le_small_q_left hp0 hp1 (φ₂ := ψ₂) hψ₁ hq1
  have hlog1 := logb_two_le_two_mul_logb_inv_q hp0 hp15 hψ₁.one_le_leafSize hq1
  have hsqrt1 : Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt M :=
    sqrt_le_mul_sqrt (by norm_num) (by nlinarith)
  have hqL1_nn : 0 ≤ (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) := by positivity
  have h60_le := mul_le_mul_of_nonneg_left (pow32_le_three_mul (by linarith) hlog1)
    (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (ψ₁.leafSize : ℝ))
  have h41_le := mul_le_mul_of_nonneg_left (show 1 ≤ pow32 M by nlinarith [hM1, hsM1]) hqL1_nn
  have h2_mul := mul_le_mul_of_nonneg_left
    (show Real.sqrt (Real.logb 2 (ψ₁.leafSize : ℝ)) ≤ (3 / 2 : ℝ) * pow32 M by
      nlinarith [hsqrt1, hM1, Real.sqrt_nonneg M]) hqL1_nn
  rw [DMFormula.leafSize_and, Nat.cast_add]
  linarith [hcomb, h1_bound, ih2, h60_le, h41_le, h2_mul,
    show 0 ≤ (qParam p) ^ 2 * (ψ₁.leafSize : ℝ) * pow32 M by positivity]

private theorem E2_le_large_q {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst) (hq : 1 < hastadThresh p φ.leafSize) :
    E2 p φ ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * pow32 (Real.logb 2 (1 / qParam p)) - 2 := by
  have hp1 : p < 1 := by linarith
  revert hq
  refine dmFormula_noConst_ind_ordered
    (P := fun ψ => 1 < hastadThresh p ψ.leafSize →
      E2 p ψ ≤ 600 * (qParam p) ^ 2 * (ψ.leafSize : ℝ) * pow32 (Real.logb 2 (1 / qParam p)) - 2)
    ?_ ?_ ?_ ?_ hφ
  · intro ψ h hq
    simpa [E2_dual, DMFormula.leafSize_dual] using h (by simpa [DMFormula.leafSize_dual] using hq)
  · intro ψ₁ ψ₂ h hq
    have hcomm : (ψ₂.and ψ₁).leafSize = (ψ₁.and ψ₂).leafSize := Nat.add_comm _ _
    rw [E2_and_comm, ← hcomm]
    exact h (by rwa [hcomm])
  · intro i neg hq
    exfalso
    simp [hastadThresh, DMFormula.leafSize] at hq
    linarith
  · intro ψ₁ ψ₂ hψ₁ hψ₂ h12 ih hq'
    by_cases hq2 : hastadThresh p ψ₂.leafSize ≤ 1
    · exact E2_and_le_large_q_both_small hp0 hp15 hψ₁ hψ₂ h12 hq' hq2
    · have ih2 := ih ψ₂ hψ₂ (Nat.lt_add_of_pos_left hψ₁.one_le_leafSize) (not_le.mp hq2)
      by_cases hq1 : hastadThresh p ψ₁.leafSize ≤ 1
      · exact E2_and_le_large_q_one_small hp0 hp15 hψ₁ hq1 ih2
      · have ih1 := ih ψ₁ hψ₁ (Nat.lt_add_of_pos_right hψ₂.one_le_leafSize) (not_le.mp hq1)
        have htriv := E2_and_le_add_two hp0.le hp1.le ψ₁ ψ₂
        rw [DMFormula.leafSize_and, Nat.cast_add]
        linarith

private theorem E2_le_of_le_one_fifth {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst) :
    E2 p φ ≤ 600 * (qParam p) ^ 2 * (φ.leafSize : ℝ) * pow32 (Real.logb 2 (1 / qParam p)) := by
  have hp1 : p < 1 := by linarith
  have hM1 := one_le_logb_inv_qParam hp0 hp15
  by_cases hq : hastadThresh p φ.leafSize ≤ 1
  · have hm := mul_le_mul_of_nonneg_left
      (pow32_le_three_mul (by linarith) (logb_two_le_two_mul_logb_inv_q hp0 hp15
        hφ.one_le_leafSize hq)) (by positivity : 0 ≤ 60 * (qParam p) ^ 2 * (φ.leafSize : ℝ))
    linarith [E2_le_small_q hp0 hp1 hφ hq,
      show 0 ≤ (qParam p) ^ 2 * (φ.leafSize : ℝ) * pow32 (Real.logb 2 (1 / qParam p)) by positivity]
  · exact le_trans (E2_le_large_q hp0 hp15 hφ (not_le.mp hq)) (by linarith)

/-- For `0 ≤ p ≤ 1 / 5`, `qParam p ≤ (5 / 2) * p`. -/
theorem qParam_le_five_halves {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1 / 5) :
    qParam p ≤ (5 / 2 : ℝ) * p := by
  unfold qParam
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- General expected excess-size bound for constant-free De Morgan formulas when `0 < p ≤ 1 / 5`. -/
theorem E2_le_general {p : ℝ} (hp0 : 0 < p) (hp15 : p ≤ 1 / 5)
    {φ : DMFormula n} (hφ : φ.NoConst) {L : ℕ} (hφL : φ.leafSize ≤ L) :
    let M := Real.logb 2 (max 2 (min (1 / p) (L : ℝ)))
    E2 p φ ≤ 12000 * p ^ 2 * (L : ℝ) * M * Real.sqrt M := by
  intro M
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < qParam p := div_pos (by linarith) (by linarith)
  have hq := qParam_le_five_halves hp0.le hp15
  have hφr : (φ.leafSize : ℝ) ≤ L := Nat.cast_le.mpr hφL
  have hφpos : (0 : ℝ) < φ.leafSize := Nat.cast_pos.mpr hφ.one_le_leafSize
  have hM : 1 ≤ M := one_le_logb_two (le_max_left 2 _)
  suffices h : ∃ a ≤ 2 * M, E2 p φ ≤ 600 * qParam p ^ 2 * (φ.leafSize : ℝ) * pow32 a by
    obtain ⟨a, ha, he⟩ := h
    have ha3 := pow32_le_three_mul (by linarith) ha
    calc E2 p φ
        ≤ 600 * qParam p ^ 2 * (φ.leafSize : ℝ) * (3 * pow32 M) :=
          he.trans (mul_le_mul_of_nonneg_left ha3 (by positivity))
      _ ≤ 600 * ((5 / 2 : ℝ) * p) ^ 2 * (L : ℝ) * (3 * pow32 M) := by gcongr
      _ ≤ 12000 * p ^ 2 * (L : ℝ) * M * Real.sqrt M := by
          nlinarith [show 0 ≤ p ^ 2 * (L : ℝ) * M * Real.sqrt M by positivity]
  by_cases hL : (L : ℝ) ≤ 1 / p
  · have hlog : Real.logb 2 (φ.leafSize : ℝ) ≤ M :=
      Real.logb_le_logb_of_le one_lt_two hφpos
        (hφr.trans (by simpa only [min_eq_right hL] using (le_max_right (2 : ℝ) (L : ℝ))))
    by_cases hsmall : hastadThresh p φ.leafSize ≤ 1
    · refine ⟨Real.logb 2 (φ.leafSize : ℝ), by linarith,
        (E2_le_small_q hp0 hp1 hφ hsmall).trans ?_⟩
      have hlog_nn := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hφ.one_le_leafSize)
      nlinarith [show 0 ≤ qParam p ^ 2 * (φ.leafSize : ℝ) * pow32 (Real.logb 2 φ.leafSize) by
        positivity]
    · have hlogSelf : Real.logb 2 (φ.leafSize : ℝ) ≤ (φ.leafSize : ℝ) := by
        rw [Real.logb_le_iff_le_rpow one_lt_two hφpos, Real.rpow_natCast]
        exact_mod_cast Nat.lt_two_pow_self.le
      have hsqrt : Real.sqrt ((φ.leafSize : ℝ) * Real.logb 2 (φ.leafSize : ℝ)) ≤ φ.leafSize :=
        (Real.sqrt_le_sqrt (by gcongr)).trans_eq (Real.sqrt_mul_self (Nat.cast_nonneg _))
      have hqLarge : 1 / qParam p ≤ 2 * (φ.leafSize : ℝ) := by
        rw [div_le_iff₀ hq0]
        have := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * qParam p)
        linarith [not_le.mp hsmall]
      have hlogq : Real.logb 2 (1 / qParam p) ≤ 2 * M := by
        have := logb_two_mul hφpos.ne'
        linarith [Real.logb_le_logb_of_le one_lt_two (by positivity) hqLarge]
      exact ⟨_, hlogq, (E2_le_large_q hp0 hp15 hφ (not_le.mp hsmall)).trans
        (sub_le_self _ (by norm_num))⟩
  · have hmax : max 2 (min (1 / p) (L : ℝ)) = 1 / p := by
      rw [min_eq_left (le_of_not_ge hL), max_eq_right ((le_div_iff₀ hp0).mpr (by linarith))]
    have hpleq : p ≤ qParam p := by
      rw [qParam, le_div_iff₀ (by linarith)]
      nlinarith
    have hlogq : Real.logb 2 (1 / qParam p) ≤ M := by
      rw [show M = Real.logb 2 (1 / p) by simp only [M, hmax]]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (one_div_le_one_div_of_le hp0 hpleq)
    exact ⟨Real.logb 2 (1 / qParam p), by linarith, E2_le_of_le_one_fifth hp0 hp15 hφ⟩

end Cslib.Circuits.Formula.Hastad.Internal
