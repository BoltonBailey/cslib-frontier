/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantitative bounds on the PPSZ forcing probability

This module proves explicit non-asymptotic bounds on the PPSZ limit constant `mu k / (k - 1)` and
the depth-`d` forcing integral `qbar k d` of
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK`:

* `qbar_two`: exact closed form `qbar 2 h = h / (h + 1)` for `k = 2` [PaturiSaksZane2000].
* `pi_sq_div_six_mul_le_mu_div`: `π ^ 2 / (6 k) ≤ mu k / (k - 1)` for `k ≥ 2`, by termwise
  comparison of `mu_div_eq_tsum` with `∑_{j ≥ 1} 1 / j ^ 2 = π ^ 2 / 6` [Paturi, Pudlák, Saks,
  and Zane, Section 5, proof of Theorem 6 (p. 363)][PaturiPudlakSaksZane2005].
* `mu_div_sub_qbar_le_eps`: `mu k / (k - 1) - qbar k d ≤ 3 / ((d - 1) (k - 2) + 2)` for `k ≥ 3`
  and `d ≥ 1`, the exact quantitative rate `ε_k^(d)` of
  [Paturi, Pudlák, Saks, and Zane, Section 3, Lemma 8 (p. 351)][PaturiPudlakSaksZane2005], proved
  via the intermediate bound `3 / (d (k - 1))` by splitting `∫₀¹ (R k - Q k d)` at the critical
  threshold `r_c = (k - 2) / (k - 1)` with exponential decay `exp (-(d (k - 1) / 2) (r_c - r))` on
  `[0, r_c)` and Bernoulli decay `((k - 1) (1 - r)) ^ d` on `[r_c, 1]`.

## Main results

* `Cslib.Complexity.PPSZ.qbar_two`: exact `k = 2` forcing integral `qbar 2 h = h / (h + 1)`.
* `Cslib.Complexity.PPSZ.pi_sq_div_six_mul_le_mu_div`: `π ^ 2 / (6 k) ≤ mu k / (k - 1)` for `k ≥ 2`.
* `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps`:
  `mu k / (k - 1) - qbar k d ≤ 3 / ((d - 1) (k - 2) + 2)` for `k ≥ 3`, `d ≥ 1` (PPSZ Lemma 8).

## References

* [R. Paturi, P. Pudlák, M. E. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential Lower Bounds for Depth 3 Boolean
  Circuits*][PaturiSaksZane2000]
-/

public section

namespace Cslib.Complexity.PPSZ

open Finset Filter MeasureTheory Set

variable {k d : ℕ}

/-- **Asymptotic lower bound on `μ_k / (k - 1)`**
[Paturi, Pudlák, Saks, and Zane, Section 5, proof of Theorem 6 (p. 363)][PaturiPudlakSaksZane2005]:
`π ^ 2 / (6 k) ≤ mu k / (k - 1)` for all `k ≥ 2`. -/
theorem pi_sq_div_six_mul_le_mu_div (hk : 2 ≤ k) :
    Real.pi ^ 2 / (6 * k) ≤ mu k / ((k : ℝ) - 1) := by
  rw [mu_div_eq_tsum hk]
  have hk1 : (0 : ℝ) < k - 1 := by cast_linarith
  have hscaled : HasSum (fun j : ℕ => (1 : ℝ) / (k * ((j : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / (6 * k)) := by
    simpa [← div_eq_inv_mul, div_div, mul_comm (k : ℝ)] using
      ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (k : ℝ)⁻¹
  rw [← hscaled.tsum_eq]
  exact hscaled.summable.tsum_le_tsum (fun j => one_div_le_one_div_of_le (by positivity)
    (by cast_nlinarith)) (((summable_mu hk).div_const ((k : ℝ) - 1)).congr fun j => by
      field_simp [hk1.ne'])

/-- Elementary sum-of-powers inequality `m ^ 2 * a ^ (m - 1) ≤ (∑ j < m, a ^ j) ^ 2` for `a ≥ 0`. -/
private theorem sq_mul_pow_le_geom_sum_sq (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (m : ℝ) ^ 2 * a ^ (m - 1) ≤ (∑ j ∈ range m, a ^ j) ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun j => √a ^ j) (fun j => √a ^ (m - 1 - j))
  rw [sum_congr rfl fun j hj => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.mp hj))],
    sum_const, card_range, nsmul_eq_mul] at hcs
  simpa only [mul_pow, pow_right_comm _ _ 2, Real.sq_sqrt ha,
    sum_range_reflect (fun j => a ^ j) m, ← sq] using hcs

/-- For `a ∈ [0, 1]` and `m ≥ 1`, `∑ j < m, (1 - a ^ j) ≤ (m - 1) (1 - a) ∑ j < m, a ^ j`. -/
private theorem sum_one_sub_pow_le (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ j ∈ range m, (1 - a ^ j) ≤ ((m - 1 : ℕ) : ℝ) * (1 - a) * ∑ j ∈ range m, a ^ j := by
  rw [← add_sum_erase _ _ (mem_range.mpr hm), pow_zero, sub_self, zero_add]
  refine (sum_le_card_nsmul _ _ ((1 - a) * ∑ i ∈ range m, a ^ i) fun j hj => ?_).trans_eq ?_
  · rw [← geom_sum_mul_neg a j, mul_comm]
    have : 0 ≤ 1 - a := by linarith
    gcongr
    exact (mem_range.mp (mem_of_mem_erase hj)).le
  · simp [card_erase_of_mem (mem_range.mpr hm), mul_assoc]

/-- Pointwise convergence bound on `[r_c, 1]`: `1 - Q k d r ≤ ((k - 1) (1 - r)) ^ d`. -/
private theorem one_sub_Q_le (hk : 3 ≤ k) {r : ℝ}
    (hr0 : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ r) (hr1 : r ≤ 1) :
    ∀ d : ℕ, 1 - Q k d r ≤ (((k : ℝ) - 1) * (1 - r)) ^ d
  | 0 => by simp
  | d + 1 => by
    have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (div_nonneg (by cast_linarith) (by cast_linarith)) hr0, hr1⟩
    have hq := Q_mem_Icc (k := k) (d := d) hr_mem
    have hbern := one_add_mul_le_pow (a := (r + (1 - r) * Q k d r) - 1)
      (by nlinarith [hr_mem.1, hr_mem.2, hq.1, hq.2]) (k - 1)
    rw [add_sub_cancel, ← Q_succ, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hbern
    rw [pow_succ']
    have : 0 ≤ ((k : ℝ) - 1) * (1 - r) := mul_nonneg (by cast_linarith) (sub_nonneg.mpr hr1)
    nlinarith [one_sub_Q_le hk hr0 hr1 d]

/-- Pointwise convergence bound on `[0, r_c)`:
`R k r - Q k d r ≤ exp (-(d (k - 1) / 2) (r_c - r))`. -/
private theorem R_sub_Q_le_exp (hk : 3 ≤ k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < ((k : ℝ) - 2) / ((k : ℝ) - 1)) (d : ℕ) :
    R k r - Q k d r ≤
      Real.exp (-((d : ℝ) * ((k : ℝ) - 1) / 2 * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hmcast : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
    ⟨hr0, hr.le.trans ((div_le_one (by cast_linarith)).mpr (by cast_linarith))⟩
  have hR_lt : R k r < 1 := R_lt_one hk hr0 hr
  set a : ℝ := r + (1 - r) * R k r
  have ha_pow : a ^ m = R k r := R_eq hr_mem
  have ha0 : 0 ≤ a := (add_one_sub_mul_mem_Icc hr_mem (R_mem_Icc hr_mem)).1
  have ha1 : a < 1 := by_contra fun h => hR_lt.not_ge (ha_pow ▸ one_le_pow₀ (le_of_not_gt h))
  set A : ℝ := ∑ j ∈ range m, a ^ j
  have hA_pos : 0 < A := sum_pos' (fun _ _ => by positivity) ⟨0, mem_range.mpr hm1, by simp⟩
  have h1rA : (1 - r) * A = 1 := mul_left_cancel₀ (sub_ne_zero.mpr ha1.ne') <| by
    linear_combination (1 - r) * geom_sum_mul_neg a m - (1 - r) * ha_pow
  set lam : ℝ := m * a ^ (m - 1) * (1 - r)
  have hlam0 : 0 ≤ lam := mul_nonneg (by positivity) (sub_nonneg.mpr hr_mem.2)
  have hRQ (t : ℕ) : R k r - Q k t r ≤ lam ^ t := by
    induction t with
    | zero => simp [hR_lt.le]
    | succ t ih =>
      rw [Q_succ, pow_succ']
      set b : ℝ := r + (1 - r) * Q k t r
      have hb0 : 0 ≤ b := (add_one_sub_mul_mem_Icc hr_mem (Q_mem_Icc hr_mem)).1
      have hba : b ≤ a := by nlinarith [hr_mem.2, Q_le_R (k := k) hr_mem t]
      have hsum : ∑ j ∈ range m, a ^ j * b ^ (m - 1 - j) ≤ m * a ^ (m - 1) := by
        refine (sum_le_card_nsmul _ _ (a ^ (m - 1)) fun j hj => ?_).trans_eq (by simp)
        rw [show a ^ (m - 1) = a ^ j * a ^ (m - 1 - j) by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.mp hj))]]
        gcongr
      have hdiff : (a - b) * (m * a ^ (m - 1)) = lam * (R k r - Q k t r) := by
        dsimp only [a, b, lam]
        ring
      nlinarith [geom_sum₂_mul a b m, ha_pow]
  have hlam_sq : lam ^ 2 ≤ a ^ (m - 1) := by
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hA_pos)
    have hlamA : lam * A = m * a ^ (m - 1) := by linear_combination m * a ^ (m - 1) * h1rA
    rw [← mul_pow, hlamA, mul_pow, sq (a ^ (m - 1)), ← mul_assoc, mul_comm (a ^ (m - 1))]
    have := sq_mul_pow_le_geom_sum_sq m ha0
    gcongr
  have hrc : (m : ℝ) * (1 - r) - 1 ≤ ((m - 1 : ℕ) : ℝ) * (1 - a) := by
    have h1 := sum_one_sub_pow_le m hm1 ha0 ha1.le
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    refine le_of_mul_le_mul_right ?_ hA_pos
    nlinarith
  refine (hRQ d).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [pow_right_comm lam d 2, show Real.exp _ ^ 2 = Real.exp (-((m : ℝ) * (1 - r) - 1)) ^ d by
    simp only [← Real.exp_natCast_mul, hmcast]
    congr 1
    field_simp [show (k : ℝ) - 1 ≠ 0 by cast_linarith]
    ring]
  gcongr
  exact hlam_sq.trans <| (show a = 1 - (1 - a) by ring) ▸
    Real.one_sub_pow_le_exp (by linarith) hrc

/-- **Sharper quantitative rate for `qbar k d` (`k ≥ 3`)** (original constant `3 / (d (k - 1))`,
strengthening [Paturi, Pudlák, Saks, and Zane, Lemma 8 (p. 351)][PaturiPudlakSaksZane2005]):
for all `k ≥ 3` and `d ≥ 1`, `mu k / (k - 1) - qbar k d ≤ 3 / (d (k - 1))`. -/
private theorem mu_div_sub_qbar_le_three_div_mul (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 3 / (d * ((k : ℝ) - 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  set rc : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have hrc0 : 0 ≤ rc := div_nonneg (by cast_linarith) hm_pos.le
  have hrc1 : rc ≤ 1 := (div_le_one hm_pos).mpr (by cast_linarith)
  have hint_R := (continuousOn_R hk).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_Q := (continuous_Q k d).intervalIntegrable (μ := volume) 0 1
  have hrc_mem : rc ∈ Set.uIcc (0 : ℝ) 1 :=
    (Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ ⟨hrc0, hrc1⟩
  have hint_0rc := (hint_R.sub hint_Q).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hrc_mem)
  have hint_rc1 := (hint_R.sub hint_Q).mono_set (Set.uIcc_subset_uIcc hrc_mem Set.right_mem_uIcc)
  rw [← integral_R (by omega), qbar, ← intervalIntegral.integral_sub hint_R hint_Q,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0rc hint_rc1,
    show (3 : ℝ) / (d * ((k : ℝ) - 1)) = 2 / (d * ((k : ℝ) - 1)) + 1 / (d * ((k : ℝ) - 1)) by ring]
  gcongr
  · set c : ℝ := d * ((k : ℝ) - 1) / 2
    have hc_pos : 0 < c := by positivity
    refine (intervalIntegral.integral_mono_ae_restrict (g := fun r => Real.exp (c * r - c * rc))
      hrc0 hint_0rc (Continuous.intervalIntegrable (by fun_prop) 0 rc) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ rc} = 0)),
        ae_restrict_mem measurableSet_Icc] with r hrne hrI
      simpa only [show c * r - c * rc = -(c * (rc - r)) by ring] using
        R_sub_Q_le_exp hk hrI.1 (lt_of_le_of_ne hrI.2 hrne) d
    · rw [intervalIntegral.integral_comp_mul_sub (f := Real.exp) hc_pos.ne', integral_exp]
      simp only [sub_self, Real.exp_zero, smul_eq_mul]
      nlinarith [inv_pos.mpr hc_pos, Real.exp_pos (c * 0 - c * rc),
        inv_div (d * ((k : ℝ) - 1)) 2]
  · refine (intervalIntegral.integral_mono_on (g := fun r => (((k : ℝ) - 1) * (1 - r)) ^ d)
      hrc1 hint_rc1 (Continuous.intervalIntegrable (by fun_prop) rc 1) fun r hr =>
        (congrArg (· - Q k d r) (R_eq_one hk hr.1 hr.2)).trans_le
          (one_sub_Q_le hk hr.1 hr.2 d)).trans ?_
    simp_rw [mul_pow, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ d) 1, integral_pow]
    have h1rc : 1 - rc = ((k : ℝ) - 1)⁻¹ := by
      dsimp only [rc]
      field_simp [hm_pos.ne']
      ring
    rw [sub_self, zero_pow (Nat.succ_ne_zero d), sub_zero, h1rc, pow_succ', inv_pow]
    have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    field_simp
    nlinarith

/-- **PPSZ forcing-rate bound (Lemma 8)**
[Paturi, Pudlák, Saks, and Zane, Section 3, Lemma 8 (p. 351) and Section 1 (p. 343)]
[PaturiPudlakSaksZane2005]: for all `k ≥ 3` and `d ≥ 1`,
`mu k / (k - 1) - qbar k d ≤ ε_k^(d)` where `ε_k^(d) = 3 / ((d - 1) (k - 2) + 2)`. -/
theorem mu_div_sub_qbar_le_eps (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2) := by
  refine (mu_div_sub_qbar_le_three_div_mul hk hd).trans ?_
  gcongr
  · cast_nlinarith
  · cast_nlinarith

/-- At `k = 2`, the PPSZ depth recursion has closed form `Q 2 d r = 1 - (1 - r) ^ d`. -/
private theorem Q_two : ∀ d r, Q 2 d r = 1 - (1 - r) ^ d
  | 0, _ => by simp
  | d + 1, r => by
    rw [Q_succ, Q_two d r]
    ring

/-- **Closed-form `k = 2` PPSZ forcing integral** [PaturiSaksZane2000]:
`qbar 2 h = h / (h + 1)` for every `h : ℕ`. -/
theorem qbar_two (h : ℕ) : qbar 2 h = (h : ℝ) / ((h : ℝ) + 1) := by
  rw [qbar, intervalIntegral.integral_congr fun r _ => Q_two h r,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ h) 1, integral_pow]
  simp only [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero h)]
  field_simp
  ring

end Cslib.Complexity.PPSZ
