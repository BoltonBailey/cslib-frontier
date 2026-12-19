/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogbSqrt
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Logarithmic Combining Lemmas for PIR Total-Communication Lower Bounds

This internal support module provides elementary logarithmic bounds and exact numerical constant
checks used when combining the quantum-reduction, Horvitz–Thompson, and pairwise-correlation
lower bounds into the unconditional `5.25 log₂ n`, `5.5 log₂ n`, and `6 log₂ n` total
communication lower bounds (`TwoServer.lean`).

## Main results

* `Cslib.Crypto.Protocols.PIR.logb_of_pow_two_gt`:
  converts a multiplicative bound `n ^ p * γ ^ q / (K * (log₂ n) ^ m) < 2 ^ c` directly into
  `p log₂ n - m log₂(log₂ n) - D - q' log₂(1 / γ) < c`.
* `Cslib.Crypto.Protocols.PIR.twoServer_subcaseA_general_algebra`,
  `Cslib.Crypto.Protocols.PIR.twoServer_subcaseA_separable_algebra`,
  `Cslib.Crypto.Protocols.PIR.twoServer_subcaseB_general_algebra`,
  `Cslib.Crypto.Protocols.PIR.twoServer_subcaseB_separable_algebra`,
  `Cslib.Crypto.Protocols.PIR.twoServer_subcaseB_oneBit_algebra`:
  exact algebraic combination steps for the main regime of the 2-server communication lower bounds.
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.ForMathlib.Real (one_le_logb_two)

section LogHelpers

private theorem logb_two_le_half_add {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ x / 2 + 9 / 100 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  let c : ℝ := 2 / Real.log 2
  have hc : 0 < c := by positivity
  have hx_step : Real.log (x / c) ≤ x / c - 1 := Real.log_le_sub_one_of_pos (div_pos hx hc)
  have hx_split : Real.log x = Real.log c + Real.log (x / c) := by
    rw [Real.log_div hx.ne' hc.ne']; ring
  have hc_step : Real.log (c / Real.exp 1) ≤ c / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hc (Real.exp_pos 1))
  have hc_split : Real.log c = 1 + Real.log (c / Real.exp 1) := by
    rw [Real.log_div hc.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hc_le : Real.log c ≤ c / Real.exp 1 := by linarith
  have hlog_x : Real.log x ≤ x / c + (c / Real.exp 1 - 1) := by linarith
  have hxc : x / c / Real.log 2 = x / 2 := by
    dsimp only [c]; field_simp [hlog2_pos.ne']
  have hnum_lt : c / Real.exp 1 - 1 < 2 / (0.6931471803 * 2.7182818283) - 1 := by
    have hc_lt : c < 2 / 0.6931471803 := div_lt_div_of_pos_left zero_lt_two (by norm_num) hlog2_gt
    have hmul : c / Real.exp 1 < (2 / 0.6931471803) / 2.7182818283 := by
      calc c / Real.exp 1 < (2 / 0.6931471803) / Real.exp 1 :=
            div_lt_div_of_pos_right hc_lt (Real.exp_pos 1)
        _ < (2 / 0.6931471803) / 2.7182818283 :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) hexp1_gt
    linarith [show (2 / 0.6931471803 : ℝ) / 2.7182818283 =
      2 / (0.6931471803 * 2.7182818283) from by ring]
  have hnum_nn : 0 < 2 / (0.6931471803 * 2.7182818283 : ℝ) - 1 := by norm_num
  have hgap : (c / Real.exp 1 - 1) / Real.log 2 ≤ 9 / 100 := by
    have h1 : (c / Real.exp 1 - 1) / Real.log 2 <
        (2 / (0.6931471803 * 2.7182818283 : ℝ) - 1) / 0.6931471803 :=
      (div_lt_div_of_pos_right hnum_lt hlog2_pos).trans
        (div_lt_div_of_pos_left hnum_nn (by norm_num) hlog2_gt)
    linarith [show (2 / (0.6931471803 * 2.7182818283 : ℝ) - 1) / 0.6931471803 < 9 / 100 by
      norm_num]
  calc Real.logb 2 x = Real.log x / Real.log 2 := rfl
    _ ≤ (x / c + (c / Real.exp 1 - 1)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_x hlog2_pos.le
    _ = x / 2 + (c / Real.exp 1 - 1) / Real.log 2 := by rw [add_div, hxc]
    _ ≤ x / 2 + 9 / 100 := by linarith

theorem logb_of_pow_two_gt {c p m q q' : ℕ} {K n γ D : ℝ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hK : 0 < K) (hq : q ≤ q')
    (hgt : n ^ p * γ ^ q / (K * Real.logb 2 n ^ m) < (2 : ℝ) ^ c)
    (hK_le : Real.logb 2 K ≤ D) :
    (p : ℝ) * Real.logb 2 n - (m : ℝ) * Real.logb 2 (Real.logb 2 n) -
        D - (q' : ℝ) * Real.logb 2 (1 / γ) < (c : ℝ) := by
  have hn_pos : 0 < n := by linarith
  have hL_pos : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (one_le_logb_two hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pow : γ ^ q' ≤ γ ^ q := pow_le_pow_of_le_one hγ_pos.le hγ_le hq
  rw [Real.logb] at hK_le
  have hK' : Real.log K ≤ D * Real.log 2 := (div_le_iff₀ hlog2).1 hK_le
  have hlt : (p : ℝ) * Real.log n - (m : ℝ) * Real.log (Real.logb 2 n) -
      D * Real.log 2 - (q' : ℝ) * Real.log (1 / γ) < (c : ℝ) * Real.log 2 := by
    real_log [hgt, hγ_pow]
  have hdiv := (div_lt_iff₀ hlog2).2 hlt
  simp only [Real.logb] at hdiv ⊢
  linarith [show ((p : ℝ) * Real.log n - (m : ℝ) * Real.log (Real.log n / Real.log 2) -
      D * Real.log 2 - (q' : ℝ) * Real.log (1 / γ)) / Real.log 2 =
      (p : ℝ) * (Real.log n / Real.log 2) -
        (m : ℝ) * (Real.log (Real.log n / Real.log 2) / Real.log 2) -
        D - (q' : ℝ) * (Real.log (1 / γ) / Real.log 2) by field_simp [hlog2.ne']]

end LogHelpers

section Constants

private theorem logb_pow_two_lt_of_pow_lt {K B : ℝ} (k m : ℕ) (hK : 0 < K) (hk : 1 ≤ k)
    (hlt : K ^ k < (2 : ℝ) ^ m) (hB : (m : ℝ) / (k : ℝ) ≤ B) :
    Real.logb 2 K ≤ B := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (k : ℝ) * Real.log K < (m : ℝ) * Real.log 2 := by real_log [hlt]
  rw [Real.logb, div_le_iff₀ hlog2]
  nlinarith [(div_le_iff₀ hk_pos).1 hB]

private theorem logb_mul_log_two_pow_le (M : ℝ) (k B : ℕ) (hM : 0 < M)
    (hlt : M * (0.6931471808 : ℝ) ^ k < (2 : ℝ) ^ B) :
    Real.logb 2 (M * Real.log 2 ^ k) ≤ (B : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine logb_pow_two_lt_of_pow_lt 1 B (by positivity) (le_refl 1) ?_ (by simp)
  rw [pow_one]
  have h1 : Real.log 2 ^ k ≤ (0.6931471808 : ℝ) ^ k :=
    pow_le_pow_left₀ hlog2_pos.le Real.log_two_lt_d9.le k
  exact (mul_le_mul_of_nonneg_left h1 hM.le).trans_lt hlt

private theorem const_subcaseA_general_le :
    Real.logb 2 ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * 2) * (14 * Real.log 2) ^ 2 *
      (2 ^ 34 * 18)) ≤ 105 + 6 / 7 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : (4608 * Real.log 2 ^ 2 * 18) ^ (2 * 2) * (14 * Real.log 2) ^ 2 * (2 ^ 34 * 18) =
      2 ^ 105 * ((3 : ℝ) ^ 18 * 7 ^ 2 * Real.log 2 ^ 10 / 2 ^ 28) := by ring
  rw [hsum, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow (b := 2) (x := (2 : ℝ)) 105, Real.logb_self_eq_one one_lt_two, mul_one]
  have hlt : Real.logb 2 ((3 : ℝ) ^ 18 * 7 ^ 2 * Real.log 2 ^ 10 / 2 ^ 28) ≤ 6 / 7 := by
    refine logb_pow_two_lt_of_pow_lt 7 6 (by positivity) (by omega) ?_ (by norm_num)
    have hpow10 : Real.log 2 ^ 10 ≤ (0.6931471808 : ℝ) ^ 10 :=
      pow_le_pow_left₀ hlog2_pos.le Real.log_two_lt_d9.le 10
    have h1 : (3 : ℝ) ^ 18 * 7 ^ 2 * Real.log 2 ^ 10 / 2 ^ 28 < 1811 / 1000 := by
      have ha : (3 : ℝ) ^ 18 * 7 ^ 2 * Real.log 2 ^ 10 ≤
          (3 : ℝ) ^ 18 * 7 ^ 2 * (0.6931471808 : ℝ) ^ 10 := by gcongr
      have hb : (3 : ℝ) ^ 18 * 7 ^ 2 * (0.6931471808 : ℝ) ^ 10 / 2 ^ 28 < 1811 / 1000 := by
        norm_num
      linarith [show (3 : ℝ) ^ 18 * 7 ^ 2 * Real.log 2 ^ 10 / 2 ^ 28 ≤
        (3 : ℝ) ^ 18 * 7 ^ 2 * (0.6931471808 : ℝ) ^ 10 / 2 ^ 28 from by gcongr]
    exact (pow_lt_pow_left₀ h1 (by positivity) (by decide : 7 ≠ 0)).trans (by norm_num)
  linarith

private theorem const_subcaseA_separable_le :
    Real.logb 2 ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * 1) * (14 * Real.log 2) ^ 1 *
      (2 ^ 34 * 18)) ≤ 72 + 1 / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : (4608 * Real.log 2 ^ 2 * 18) ^ (2 * 1) * (14 * Real.log 2) ^ 1 * (2 ^ 34 * 18) =
      (3 : ℝ) ^ 10 * 7 * Real.log 2 ^ 5 * 2 ^ 56 := by ring
  rw [hsum]
  refine logb_pow_two_lt_of_pow_lt 2 145 (by positivity) (by omega) ?_ (by norm_num)
  have hpow5 : Real.log 2 ^ 5 ≤ (0.6931471808 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hlog2_pos.le Real.log_two_lt_d9.le 5
  have hbase : (3 : ℝ) ^ 10 * 7 * Real.log 2 ^ 5 * 2 ^ 56 ≤
      (3 : ℝ) ^ 10 * 7 * (0.6931471808 : ℝ) ^ 5 * 2 ^ 56 := by gcongr
  exact (pow_le_pow_left₀ (by positivity) hbase 2).trans_lt (by norm_num)

end Constants

section SubcaseCombinators

private theorem ht_bound_of_prod_lt {n γ : ℝ} {t a₁ a₂ : ℕ}
    (hn_pos : 0 < n) (hγ_pos : 0 < γ) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t)
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2) :
    n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * 18 * Real.logb 2 n ^ 2) < (2 : ℝ) ^ t := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha₁_pos : 0 < (a₁ : ℝ) := by exact_mod_cast ha₁
  have ha₂_pos : 0 < (a₂ : ℝ) := by exact_mod_cast ha₂
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hB2
  have hle : (a₁ : ℝ) * (a₂ : ℝ) ≤ 18 * Real.logb 2 n ^ 2 := hprod.le
  nlinarith [sq_pos_of_pos hlog2_pos]

private theorem twoServer_sub_prod_lt {n γ : ℝ} {t₁ t₂ a₁ a₂ : ℕ}
    (hn_pos : 0 < n) (hγ_pos : 0 < γ) (hL_pos : 0 < Real.logb 2 n) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2) :
    n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
        Real.logb 2 n ^ 5) <
      (2 : ℝ) ^ a₂ * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ t₂) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb2_1' := ht_bound_of_prod_lt hn_pos hγ_pos ha₁ ha₂ hB2_1 hprod
  have hb2_2' := ht_bound_of_prod_lt hn_pos hγ_pos ha₁ ha₂ hB2_2 hprod
  have hsub := mul_lt_mul'' hB1 (mul_lt_mul'' hb2_1' hb2_2' (by positivity) (by positivity))
    (by positivity) (by positivity)
  have heq_sub :
      n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) *
        (n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * 18 * Real.logb 2 n ^ 2) *
          (n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * 18 * Real.logb 2 n ^ 2))) =
      n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
        Real.logb 2 n ^ 5) := by
    field_simp [hlog2_pos.ne', hL_pos.ne']
  rwa [heq_sub] at hsub

private theorem twoServer_subcaseA_param {n γ : ℝ} {t₁ t₂ a₁ a₂ r q' : ℕ} {D : ℝ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n * γ ^ 10 / 2 ^ 34 < (a₁ : ℝ) * (a₂ : ℝ) * (2 : ℝ) ^ (r * a₁))
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2)
    (hq' : 14 * r + 10 ≤ q')
    (hD : Real.logb 2 ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * r) * (14 * Real.log 2) ^ r *
      (2 ^ 34 * 18)) ≤ D) :
    (5 * r + 1 : ℕ) * Real.logb 2 n - (5 * r + 2 : ℕ) * Real.logb 2 (Real.logb 2 n) -
        D - (q' : ℝ) * Real.logb 2 (1 / γ) < ((r * (t₁ + t₂ + a₁ + a₂) : ℕ) : ℝ) := by
  have hn_pos : 0 < n := by linarith
  have hL_pos : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (one_le_logb_two hn)
  have hb3' : n * γ ^ 10 / (2 ^ 34 * 18 * Real.logb 2 n ^ 2) < (2 : ℝ) ^ (r * a₁) := by
    have h1 : n * γ ^ 10 / 2 ^ 34 < 18 * Real.logb 2 n ^ 2 * (2 : ℝ) ^ (r * a₁) :=
      hB3.trans (mul_lt_mul_of_pos_right hprod (by positivity))
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsub := twoServer_sub_prod_lt hn_pos hγ_pos hL_pos ha₁ ha₂ hB1 hB2_1 hB2_2 hprod
  have hpow := pow_le_pow_left₀ (by positivity) hsub.le r
  have hall :
      n ^ (5 * r + 1) * γ ^ (14 * r + 10) /
          (((4608 * Real.log 2 ^ 2 * 18) ^ (2 * r) * (14 * Real.log 2) ^ r * (2 ^ 34 * 18)) *
            Real.logb 2 n ^ (5 * r + 2)) <
        (2 : ℝ) ^ (r * (t₁ + t₂ + a₁ + a₂)) := by
    have hmul :
        (n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
            Real.logb 2 n ^ 5)) ^ r * (n * γ ^ 10 / (2 ^ 34 * 18 * Real.logb 2 n ^ 2)) <
          ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ t₂)) ^ r * (2 : ℝ) ^ (r * a₁) :=
      calc _ ≤ ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ t₂)) ^ r *
              (n * γ ^ 10 / (2 ^ 34 * 18 * Real.logb 2 n ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ < _ := mul_lt_mul_of_pos_left hb3' (by positivity)
    have hL : (n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
          Real.logb 2 n ^ 5)) ^ r * (n * γ ^ 10 / (2 ^ 34 * 18 * Real.logb 2 n ^ 2)) =
        n ^ (5 * r + 1) * γ ^ (14 * r + 10) /
          (((4608 * Real.log 2 ^ 2 * 18) ^ (2 * r) * (14 * Real.log 2) ^ r * (2 ^ 34 * 18)) *
            Real.logb 2 n ^ (5 * r + 2)) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, div_mul_div_comm]
      simp only [← pow_mul]
      congr 1
      · calc (n ^ (5 * r) * γ ^ (14 * r)) * (n * γ ^ 10)
            = (n ^ (5 * r) * n) * (γ ^ (14 * r) * γ ^ 10) := by ring
          _ = n ^ (5 * r + 1) * γ ^ (14 * r + 10) := by rw [← pow_succ, ← pow_add]
      · calc ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * r) * (14 * Real.log 2) ^ r *
              Real.logb 2 n ^ (5 * r)) * ((2 ^ 34 * 18) * Real.logb 2 n ^ 2)
            = ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * r) * (14 * Real.log 2) ^ r *
                (2 ^ 34 * 18)) * (Real.logb 2 n ^ (5 * r) * Real.logb 2 n ^ 2) := by ring
          _ = ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * r) * (14 * Real.log 2) ^ r *
                (2 ^ 34 * 18)) * Real.logb 2 n ^ (5 * r + 2) := by rw [← pow_add]
    have hR : ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ t₂)) ^ r * (2 : ℝ) ^ (r * a₁) =
        (2 : ℝ) ^ (r * (t₁ + t₂ + a₁ + a₂)) := by
      simp only [← pow_add, ← pow_mul]; congr 1; ring
    rwa [hL, hR] at hmul
  exact logb_of_pow_two_gt hn hγ_pos hγ_le (by positivity) hq' hall hD

private theorem twoServer_subcaseB_param {n γ : ℝ} {t₁ t₂ a₁ a₂ s k r q' : ℕ} {D : ℝ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n ^ 3 * γ ^ 18 / 2 ^ 57 < (2 : ℝ) ^ t₁ * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 *
      (2 : ℝ) ^ (2 * s * a₁))
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2)
    (hq' : 14 * k + 26 ≤ q')
    (hr_eq : t₁ + 2 * s * a₁ + a₂ + t₂ + k * (a₂ + t₁ + t₂) = r * (t₁ + t₂ + a₁ + a₂))
    (hD : Real.logb 2 ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * k + 1) *
      (14 * Real.log 2) ^ (k + 1)) ≤ D) :
    (5 * k + 6 : ℕ) * Real.logb 2 n - (5 * k + 7 : ℕ) * Real.logb 2 (Real.logb 2 n) -
        D - (q' : ℝ) * Real.logb 2 (1 / γ) < ((r * (t₁ + t₂ + a₁ + a₂) : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : 0 < n := by linarith
  have hL_pos : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (one_le_logb_two hn)
  have hb2_2' := ht_bound_of_prod_lt hn_pos hγ_pos ha₁ ha₂ hB2_2 hprod
  have hb3' : n ^ 3 * γ ^ 18 / (2 ^ 57 * 18 ^ 2 * Real.logb 2 n ^ 4) <
      (2 : ℝ) ^ (t₁ + 2 * s * a₁) := by
    have hsq : ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 < (18 * Real.logb 2 n ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hprod (by positivity) two_ne_zero
    have h1 : n ^ 3 * γ ^ 18 / 2 ^ 57 < (18 * Real.logb 2 n ^ 2) ^ 2 *
        ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ (2 * s * a₁)) := by
      refine hB3.trans_le ?_
      calc (2 : ℝ) ^ t₁ * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s * a₁)
          = ((a₁ : ℝ) * (a₂ : ℝ)) ^ 2 * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ (2 * s * a₁)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq.le (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    calc n ^ 3 * γ ^ 18 < 2 ^ 57 * ((18 * Real.logb 2 n ^ 2) ^ 2 *
          ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ (2 * s * a₁))) := by linarith
      _ = (2 : ℝ) ^ (t₁ + 2 * s * a₁) * (2 ^ 57 * 18 ^ 2 * Real.logb 2 n ^ 4) := by
          rw [pow_add]; ring
  have hsub := twoServer_sub_prod_lt hn_pos hγ_pos hL_pos ha₁ ha₂ hB1 hB2_1 hB2_2 hprod
  have hadd := mul_lt_mul'' hb3' (mul_lt_mul'' hB1 hb2_2' (by positivity) (by positivity))
    (by positivity) (by positivity)
  have heq_add :
      n ^ 3 * γ ^ 18 / (2 ^ 57 * 18 ^ 2 * Real.logb 2 n ^ 4) *
        (n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) *
          (n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * 18 * Real.logb 2 n ^ 2))) =
      n ^ 6 * γ ^ 26 / ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) * (14 * Real.log 2) *
        Real.logb 2 n ^ 7) := by
    field_simp [hlog2_pos.ne', hL_pos.ne']
  rw [heq_add] at hadd
  have hpow := pow_le_pow_left₀ (by positivity) hsub.le k
  have hmul :
      (n ^ 6 * γ ^ 26 / ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) *
          (14 * Real.log 2) * Real.logb 2 n ^ 7)) *
        (n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
          Real.logb 2 n ^ 5)) ^ k <
      ((2 : ℝ) ^ (t₁ + 2 * s * a₁) * ((2 : ℝ) ^ a₂ * (2 : ℝ) ^ t₂)) *
        ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ t₂)) ^ k :=
    calc _ < ((2 : ℝ) ^ (t₁ + 2 * s * a₁) * ((2 : ℝ) ^ a₂ * (2 : ℝ) ^ t₂)) *
            (n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
              Real.logb 2 n ^ 5)) ^ k :=
          mul_lt_mul_of_pos_right hadd (pow_pos (by positivity) k)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hall :
      n ^ (5 * k + 6) * γ ^ (14 * k + 26) /
          (((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * k + 1) *
            (14 * Real.log 2) ^ (k + 1)) * Real.logb 2 n ^ (5 * k + 7)) <
        (2 : ℝ) ^ (r * (t₁ + t₂ + a₁ + a₂)) := by
    have hL :
        (n ^ 6 * γ ^ 26 / ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) *
            (14 * Real.log 2) * Real.logb 2 n ^ 7)) *
          (n ^ 5 * γ ^ 14 / ((4608 * Real.log 2 ^ 2 * 18) ^ 2 * (14 * Real.log 2) *
            Real.logb 2 n ^ 5)) ^ k =
        n ^ (5 * k + 6) * γ ^ (14 * k + 26) /
          (((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * k + 1) *
            (14 * Real.log 2) ^ (k + 1)) * Real.logb 2 n ^ (5 * k + 7)) := by
      have hnum : (n ^ 6 * γ ^ 26) * ((n ^ 5) ^ k * (γ ^ 14) ^ k) =
          n ^ (5 * k + 6) * γ ^ (14 * k + 26) := by
        calc (n ^ 6 * γ ^ 26) * ((n ^ 5) ^ k * (γ ^ 14) ^ k)
            = (n ^ (5 * k) * n ^ 6) * (γ ^ (14 * k) * γ ^ 26) := by
              rw [← pow_mul, ← pow_mul]; ring
          _ = n ^ (5 * k + 6) * γ ^ (14 * k + 26) := by rw [← pow_add, ← pow_add]
      have hden : ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) * (14 * Real.log 2) *
            Real.logb 2 n ^ 7) *
          (((4608 * Real.log 2 ^ 2 * 18) ^ 2) ^ k * (14 * Real.log 2) ^ k *
            (Real.logb 2 n ^ 5) ^ k) =
          ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * k + 1) *
            (14 * Real.log 2) ^ (k + 1)) * Real.logb 2 n ^ (5 * k + 7) := by
        rw [← pow_mul _ 2 k, ← pow_mul _ 5 k]
        calc ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) * (14 * Real.log 2) *
              Real.logb 2 n ^ 7) *
            ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * k) * (14 * Real.log 2) ^ k *
              Real.logb 2 n ^ (5 * k))
            = ((2 ^ 57 * 18 ^ 2) *
                ((4608 * Real.log 2 ^ 2 * 18) ^ (2 * k) * (4608 * Real.log 2 ^ 2 * 18)) *
                ((14 * Real.log 2) ^ k * (14 * Real.log 2))) *
              (Real.logb 2 n ^ (5 * k) * Real.logb 2 n ^ 7) := by ring
          _ = ((2 ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * k + 1) *
                (14 * Real.log 2) ^ (k + 1)) * Real.logb 2 n ^ (5 * k + 7) := by
              rw [← pow_succ (4608 * Real.log 2 ^ 2 * 18), ← pow_succ (14 * Real.log 2),
                ← pow_add]
      rw [div_pow, mul_pow, mul_pow, mul_pow, div_mul_div_comm, hnum, hden]
    have hR : ((2 : ℝ) ^ (t₁ + 2 * s * a₁) * ((2 : ℝ) ^ a₂ * (2 : ℝ) ^ t₂)) *
        ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ t₂)) ^ k =
        (2 : ℝ) ^ (r * (t₁ + t₂ + a₁ + a₂)) := by
      rw [← pow_add (2 : ℝ) a₂ t₂, ← pow_add (2 : ℝ) (t₁ + 2 * s * a₁),
        ← pow_add (2 : ℝ) t₁ t₂, ← pow_add (2 : ℝ) a₂ (t₁ + t₂),
        ← pow_mul (2 : ℝ) (a₂ + (t₁ + t₂)) k, ← pow_add (2 : ℝ)]
      congr 1
      calc t₁ + 2 * s * a₁ + (a₂ + t₂) + (a₂ + (t₁ + t₂)) * k
          = t₁ + 2 * s * a₁ + a₂ + t₂ + k * (a₂ + t₁ + t₂) := by ring
        _ = r * (t₁ + t₂ + a₁ + a₂) := hr_eq
    rwa [hL, hR] at hmul
  exact logb_of_pow_two_gt hn hγ_pos hγ_le (by positivity) hq' hall hD

theorem twoServer_subcaseA_general_algebra {n γ : ℝ} {t₁ t₂ a₁ a₂ : ℕ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n * γ ^ 10 / 2 ^ 34 < (a₁ : ℝ) * (a₂ : ℝ) * (2 : ℝ) ^ (2 * a₁))
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2) :
    (21 / 4 : ℝ) * Real.logb 2 n - (11 / 2 : ℝ) * Real.logb 2 (Real.logb 2 n) -
        53 - 19 * Real.logb 2 (1 / γ) < (t₁ + t₂ + a₁ + a₂ : ℕ) := by
  have h2C := twoServer_subcaseA_param (r := 2) (q' := 38) hn hγ_pos hγ_le ha₁ ha₂
    hB1 hB2_1 hB2_2 hB3 hprod (le_refl 38) const_subcaseA_general_le
  have hgap := logb_two_le_half_add (lt_of_lt_of_le zero_lt_one (one_le_logb_two hn))
  push_cast at *
  linarith

theorem twoServer_subcaseA_separable_algebra {n γ : ℝ} {t₁ t₂ a₁ a₂ : ℕ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n * γ ^ 10 / 2 ^ 34 < (a₁ : ℝ) * (a₂ : ℝ) * (2 : ℝ) ^ a₁)
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2) :
    (11 / 2 : ℝ) * Real.logb 2 n - 6 * Real.logb 2 (Real.logb 2 n) -
        73 - 24 * Real.logb 2 (1 / γ) < (t₁ + t₂ + a₁ + a₂ : ℕ) := by
  have hC := twoServer_subcaseA_param (r := 1) (q' := 24) hn hγ_pos hγ_le ha₁ ha₂
    hB1 hB2_1 hB2_2 (by simpa only [one_mul] using hB3) hprod (le_refl 24)
    const_subcaseA_separable_le
  have hgap := logb_two_le_half_add (lt_of_lt_of_le zero_lt_one (one_le_logb_two hn))
  push_cast at *
  linarith

theorem twoServer_subcaseB_general_algebra {n γ : ℝ} {t₁ t₂ a₁ a₂ : ℕ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n ^ 3 * γ ^ 18 / 2 ^ 57 < (2 : ℝ) ^ t₁ * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 *
      (2 : ℝ) ^ (4 * a₁))
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2) :
    (21 / 4 : ℝ) * Real.logb 2 n - (11 / 2 : ℝ) * Real.logb 2 (Real.logb 2 n) -
        53 - 19 * Real.logb 2 (1 / γ) < (t₁ + t₂ + a₁ + a₂ : ℕ) := by
  have h4C := twoServer_subcaseB_param (s := 2) (k := 3) (r := 4) (q' := 76) (D := 212)
    hn hγ_pos hγ_le ha₁ ha₂ hB1 hB2_1 hB2_2
    (by simpa only [show 2 * 2 * a₁ = 4 * a₁ from by omega] using hB3) hprod (by omega)
    (by omega) (by
      rw [show ((2 : ℝ) ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * 3 + 1) *
          (14 * Real.log 2) ^ (3 + 1) =
          (2 ^ 57 * 18 ^ 2 * 82944 ^ 7 * 14 ^ 4) * Real.log 2 ^ 18 from by ring]
      exact logb_mul_log_two_pow_le _ 18 212 (by positivity) (by norm_num))
  push_cast at h4C ⊢; linarith

theorem twoServer_subcaseB_separable_algebra {n γ : ℝ} {t₁ t₂ a₁ a₂ : ℕ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_1 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₁)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (a₁ : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n ^ 3 * γ ^ 18 / 2 ^ 57 < (2 : ℝ) ^ t₁ * (a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 *
      (2 : ℝ) ^ (2 * a₁))
    (hprod : (a₁ : ℝ) * (a₂ : ℝ) < 18 * Real.logb 2 n ^ 2) :
    (11 / 2 : ℝ) * Real.logb 2 n - 6 * Real.logb 2 (Real.logb 2 n) -
        73 - 24 * Real.logb 2 (1 / γ) < (t₁ + t₂ + a₁ + a₂ : ℕ) := by
  have h2C := twoServer_subcaseB_param (s := 1) (k := 1) (r := 2) (q' := 48) (D := 146)
    hn hγ_pos hγ_le ha₁ ha₂ hB1 hB2_1 hB2_2
    (by simpa only [mul_one] using hB3) hprod (by omega) (by omega) (by
      rw [show ((2 : ℝ) ^ 57 * 18 ^ 2) * (4608 * Real.log 2 ^ 2 * 18) ^ (2 * 1 + 1) *
          (14 * Real.log 2) ^ (1 + 1) =
          (2 ^ 57 * 18 ^ 2 * 82944 ^ 3 * 14 ^ 2) * Real.log 2 ^ 8 from by ring]
      exact logb_mul_log_two_pow_le _ 8 146 (by positivity) (by norm_num))
  push_cast at h2C ⊢; linarith

theorem twoServer_subcaseB_oneBit_algebra {n γ : ℝ} {t₁ t₂ a₂ : ℕ}
    (hn : 2 ≤ n) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (ha₂ : 1 ≤ a₂)
    (hB1 : n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) < (2 : ℝ) ^ a₂)
    (hB2_2 : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * (1 : ℝ) * (a₂ : ℝ)) < (2 : ℝ) ^ t₂)
    (hB3 : n ^ 3 * γ ^ 18 / 2 ^ 57 < (2 : ℝ) ^ t₁ * (1 : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 *
      (2 : ℝ) ^ (4 * 1))
    (ha₂_lt : (a₂ : ℝ) < 6 * Real.logb 2 n) :
    6 * Real.logb 2 n - 4 * Real.logb 2 (Real.logb 2 n) -
        83 - 26 * Real.logb 2 (1 / γ) < (t₁ + t₂ + 1 + a₂ : ℕ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : 0 < n := by linarith
  have hL_pos : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (one_le_logb_two hn)
  have ha₂_pos : 0 < (a₂ : ℝ) := by exact_mod_cast ha₂
  have hb2' : n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * 6 * Real.logb 2 n) < (2 : ℝ) ^ t₂ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      have h : (a₂ : ℝ) ≤ 6 * Real.logb 2 n := ha₂_lt.le; nlinarith)) hB2_2
  have hb3' : n ^ 3 * γ ^ 18 / (2 ^ 57 * 6 ^ 2 * Real.logb 2 n ^ 2) < (2 : ℝ) ^ (t₁ + 4) := by
    have hsq : (a₂ : ℝ) ^ 2 < (6 * Real.logb 2 n) ^ 2 :=
      pow_lt_pow_left₀ ha₂_lt (by positivity) two_ne_zero
    have h1 : n ^ 3 * γ ^ 18 / 2 ^ 57 < (6 * Real.logb 2 n) ^ 2 *
        ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ 4) := by
      refine hB3.trans_le ?_
      calc (2 : ℝ) ^ t₁ * (1 : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 * (2 : ℝ) ^ (4 * 1)
          = (a₂ : ℝ) ^ 2 * ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq.le (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    calc n ^ 3 * γ ^ 18 < 2 ^ 57 * ((6 * Real.logb 2 n) ^ 2 *
          ((2 : ℝ) ^ t₁ * (2 : ℝ) ^ 4)) := by linarith
      _ = (2 : ℝ) ^ (t₁ + 4) * (2 ^ 57 * 6 ^ 2 * Real.logb 2 n ^ 2) := by rw [pow_add]; ring
  have hmul_c :
      n ^ 6 * γ ^ 26 / ((2 ^ 57 * 6 ^ 3 * (4608 * Real.log 2 ^ 2) * (14 * Real.log 2)) *
          Real.logb 2 n ^ 4) < (2 : ℝ) ^ (t₁ + t₂ + 1 + a₂ + 3) := by
    have h1 := mul_lt_mul'' hb3' (mul_lt_mul'' hB1 hb2' (by positivity) (by positivity))
      (by positivity) (by positivity)
    have heqL :
        n ^ 3 * γ ^ 18 / (2 ^ 57 * 6 ^ 2 * Real.logb 2 n ^ 2) *
          (n * γ ^ 2 / (14 * Real.log 2 * Real.logb 2 n) *
            (n ^ 2 * γ ^ 6 / (4608 * Real.log 2 ^ 2 * 6 * Real.logb 2 n))) =
        n ^ 6 * γ ^ 26 / ((2 ^ 57 * 6 ^ 3 * (4608 * Real.log 2 ^ 2) * (14 * Real.log 2)) *
          Real.logb 2 n ^ 4) := by
      field_simp [hlog2_pos.ne', hL_pos.ne']
    have heqR : (2 : ℝ) ^ (t₁ + 4) * ((2 : ℝ) ^ a₂ * (2 : ℝ) ^ t₂) =
        (2 : ℝ) ^ (t₁ + t₂ + 1 + a₂ + 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [heqL, heqR] at h1
    exact h1
  have hD : Real.logb 2 (2 ^ 57 * 6 ^ 3 * (4608 * Real.log 2 ^ 2) * (14 * Real.log 2)) ≤
      (80 : ℕ) := by
    have hrew : (2 ^ 57 * 6 ^ 3 : ℝ) * (4608 * Real.log 2 ^ 2) * (14 * Real.log 2) =
        (2 ^ 57 * 6 ^ 3 * 4608 * 14) * Real.log 2 ^ 3 := by ring
    rw [hrew]
    exact logb_mul_log_two_pow_le (2 ^ 57 * 6 ^ 3 * 4608 * 14) 3 80
      (by positivity) (by norm_num)
  have hC3 := logb_of_pow_two_gt (c := t₁ + t₂ + 1 + a₂ + 3) (p := 6) (m := 4)
    (q := 26) (q' := 26) hn hγ_pos hγ_le (by positivity) (le_refl 26) hmul_c hD
  push_cast at *
  linarith

end SubcaseCombinators

end Cslib.Crypto.Protocols.PIR
