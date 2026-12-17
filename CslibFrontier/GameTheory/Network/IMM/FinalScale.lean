/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpOneSubInvPow
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Final sample scale for IMM

`final_exponents` uses the scale in [TangShiXiao2015], equations (5)–(6). First split
the error so that the two tails attain their nominal exponents at `α = 1 - 1/e`.
For finite `k`, the greedy coefficient exceeds `α` by at least `1 / (2 e k)`.
The log ratio bound turns this gap into an extra `log 2` in the upper-tail exponent
when failure is possible. This leaves room for the probe error in the union bound
without changing the confidence parameter.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Real ForMathlib.Real

/-- Final sample scale divided by the number of vertices. -/
@[expose] noncomputable def finalScale (A B ε : ℝ) : ℝ :=
  2 * ((1 - exp (-1)) * sqrt A + sqrt ((1 - exp (-1)) * B)) ^ 2 / ε ^ 2

private theorem split_error {A B ε α : ℝ} (hA : 0 < A) (hB : 0 < B)
    (he : 0 < ε) (he' : ε < α) :
    let P := α * sqrt A + sqrt (α * B)
    let T := 2 * P ^ 2 / ε ^ 2
    let r := α - ε
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ A = T * (η ^ 2 / 2) ∧
      r < α * (1 - η) ∧ T * (α * (1 - η) - r) ^ 2 = 2 * α * B := by
  intro P T r
  have hα := he.trans he'
  have hP : 0 < P := by unfold P; positivity
  let η := ε * sqrt A / P
  have hη : 0 < η := by unfold η; positivity
  have hg : α * (1 - η) - r = ε * sqrt (α * B) / P := by
    unfold η r
    field_simp
    unfold P
    ring
  refine ⟨η, hη, ?_, ?_, sub_pos.mp (hg.symm ▸ by positivity), ?_⟩
  · apply (div_lt_one hP).mpr
    exact (mul_lt_mul_of_pos_right he' (sqrt_pos.mpr hA)).trans
      (lt_add_of_pos_right _ (by positivity))
  · unfold T η
    rw [div_pow, mul_pow, sq_sqrt hA.le]
    field_simp
  · unfold T
    rw [hg, div_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ α * B)]
    field_simp

-- A fixed numerical margin in the upper-tail exponent, uniform in the influence ratio.
private theorem log_margin {r : ℝ} (hr : 0 < r) (hr' : r < 1 - exp (-1)) :
    let α := 1 - exp (-1)
    2 * exp 1 * α * log 2 * (α - r) ≤ log (1 / r) * (α + r) := by
  intro α
  have ha : 0 < α := hr.trans hr'
  have ha1 : α ≤ 1 := sub_le_self _ (exp_pos _).le
  have hlog : 4 / 9 ≤ log (1 / α) := by
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 1 + α)]
    refine le_trans ?_ (two_mul_sub_le_mul_log_div ha ha1)
    unfold α
    linarith only [exp_neg_one_gt_d9]
  have hnum : 2 * exp 1 * α * log 2 ≤ 2 + log (1 / α) := by
    calc
      _ = 2 * (exp 1 - 1) * log 2 := by unfold α; rw [exp_neg]; field_simp
      _ ≤ 2 * (11 / 4 - 1) * 0.694 := by
        have hx : 0 ≤ exp 1 - 1 := by linarith [exp_one_gt_two]
        gcongr
        · linarith only [exp_one_lt_d9]
        · linarith only [log_two_lt_d9]
      _ ≤ _ := by linarith only [hlog]
  have hrα : 0 ≤ α - r := sub_nonneg.mpr hr'.le
  calc
    _ ≤ (2 + log (1 / α)) * (α - r) := mul_le_mul_of_nonneg_right hnum hrα
    _ ≤ (log (α / r) + log (1 / α)) * (α + r) := by
      linarith only [two_mul_sub_le_mul_log_div hr hr'.le, mul_nonneg hr.le
        (show 0 ≤ log (1 / α) by linarith only [hlog])]
    _ = _ := by rw [log_div ha.ne' hr.ne', log_div one_ne_zero ha.ne',
                  log_div one_ne_zero hr.ne']; ring

private theorem budget_slack {r B : ℝ} {k : ℕ} (hk : 0 < k)
    (hr : 0 < r) (hr' : r < 1 - exp (-1)) (hL : (k : ℝ) * log (1 / r) ≤ B) :
    let α := 1 - exp (-1)
    let αk := 1 - (1 - 1 / (k : ℝ)) ^ k
    0 < αk - α ∧ log 2 * α * (α - r) ≤ (αk - α) * B * (α + r) := by
  intro α αk
  have ha : 0 < α := hr.trans hr'
  have hrα : 0 < α - r := sub_pos.mpr hr'
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hs : 1 ≤ 2 * exp 1 * k * (αk - α) := by
    have h := one_sub_one_div_pow_le_exp_neg_one_mul hk
    simp only [αk, α, exp_neg] at h ⊢
    field_simp at h ⊢
    linarith only [h]
  have hd := pos_of_mul_pos_right (zero_lt_one.trans_le hs) (by positivity)
  refine ⟨hd, ?_⟩
  calc
    _ ≤ 2 * exp 1 * k * (αk - α) * (log 2 * α * (α - r)) :=
      le_mul_of_one_le_left (by positivity) hs
    _ = (αk - α) * k * (2 * exp 1 * α * log 2 * (α - r)) := by ring
    _ ≤ (αk - α) * k * (log (1 / r) * (α + r)) :=
      mul_le_mul_of_nonneg_left (log_margin hr hr') (by positivity)
    _ = (αk - α) * (k * log (1 / r)) * (α + r) := by ring
    _ ≤ _ := by gcongr

-- The extra finite-budget coverage strictly improves the upper-tail exponent.
private theorem upper_exponent {B T α αk y Y r : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hr : 0 < r) (hry : r < y) (hya : y ≤ α) (hd : 0 < αk - α)
    (hB' : T * (y - r) ^ 2 = 2 * α * B) (hY : Y = αk * y / α)
    (hslack : log 2 * α * (α - r) ≤ (αk - α) * B * (α + r)) :
    r < Y ∧ B + log 2 ≤ T * ((Y - r) ^ 2 / (2 * Y)) := by
  have hy := hr.trans hry
  have ha := hy.trans_le hya
  have hyg := sub_pos.mpr hry
  have hag := sub_pos.mpr (hry.trans_le hya)
  have hdiff : Y - y = (αk - α) * y / α := by rw [hY]; field_simp
  have hdiff' : 0 < Y - y := by rw [hdiff]; positivity
  have hyY := sub_pos.mp hdiff'
  have hY' := hy.trans hyY
  have hbase : B ≤ T * ((y - r) ^ 2 / (2 * y)) := by
    rw [← mul_div_assoc, hB', le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hya hB.le]
  refine ⟨hry.trans hyY, ?_⟩
  apply (add_le_add_left hbase _).trans
  rw [add_comm, ← le_sub_iff_add_le]
  calc
    _ ≤ (αk - α) * B * (1 + r / α) / (α - r) := by
      rw [le_div_iff₀ hag, ← mul_le_mul_iff_right₀ ha]
      field_simp
      linarith only [hslack]
    _ ≤ (αk - α) * B * (1 + r / y) / (y - r) := by gcongr
    _ = T * ((Y - y) * (1 - r ^ 2 / y ^ 2) / 2) := by
      rw [hdiff, show B = T * (y - r) ^ 2 / (2 * α) by rw [hB']; field_simp]
      field_simp
      ring
    _ ≤ T * ((Y - y) * (1 - r ^ 2 / (y * Y)) / 2) := by rw [sq y]; gcongr
    _ = _ := by field_simp; ring

/-- Simultaneous exponents at the final sample scale. The finite greedy coefficient
provides an extra factor of two in the probability bound for each bad candidate. -/
theorem final_exponents {A B ε : ℝ} {k : ℕ} (hk : 0 < k) (hA : 0 < A)
    (he : 0 < ε) (he' : ε < 1 - exp (-1))
    (hL : (k : ℝ) * log (1 / (1 - exp (-1) - ε)) ≤ B) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ A ≤ finalScale A B ε * (η ^ 2 / 2) ∧
      (let Y := (1 - (1 - 1 / (k : ℝ)) ^ k) * (1 - η)
       let r := 1 - exp (-1) - ε
       r < Y ∧ B + log 2 ≤ finalScale A B ε * ((Y - r) ^ 2 / (2 * Y))) := by
  have ha := he.trans he'
  have hB : 0 < B := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hk)
    (log_pos ((one_lt_div (sub_pos.mpr he')).mpr (by linarith [exp_pos (-1)])))) hL
  obtain ⟨η, hη, hη', hA', hry, hB'⟩ := split_error hA hB he he'
  obtain ⟨hd, hslack⟩ := budget_slack hk (sub_pos.mpr he') (sub_lt_self _ he) hL
  refine ⟨η, hη, hη', hA'.le, ?_⟩
  have hT : 0 < finalScale A B ε := by unfold finalScale; positivity
  refine upper_exponent hB hT (sub_pos.mpr he') hry ?_ hd hB' ?_ hslack
  · exact mul_le_of_le_one_right ha.le (sub_le_self _ hη.le)
  · field_simp

end Cslib.GameTheory.Network.IMM
