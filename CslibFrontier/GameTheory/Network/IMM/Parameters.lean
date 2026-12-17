/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Algorithm
public import CslibFrontier.GameTheory.Network.IMM.Probe
public import CslibFrontier.GameTheory.Network.IMM.FinalScale
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# IMM sample sizes

`schedule` uses [TangShiXiao2015], equations (5), (6) and (9), and Algorithm 3, line 1.
`schedule_size` bounds the two scales and the number of candidate slots per vertex.
The confidence exponent is ℓ log(2n), equal to ℓ(1 + log 2 / log n) log n for n ≥ 2.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Real

/-- Doubling and final sample scales for the original reuse of the RR sets. -/
@[expose] noncomputable def schedule (n k : ℕ) (ε ℓ : ℝ) : Schedule :=
  let L : ℝ := n.choose k
  let a := ℓ * log (2 * n)
  let d := sqrt 2 * ε
  { d
    pilot := probeScale (log (L * logb 2 n) + a) d
    target := finalScale (log 2 + a) (log (2 * L) + a) ε }

/-- The relative slack used for testing depends only on the accuracy. -/
theorem schedule_slack (n k : ℕ) (ℓ : ℝ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    0 < (schedule n k ε ℓ).d ∧ (schedule n k ε ℓ).d ≤ 2 := by
  change 0 < sqrt 2 * ε ∧ sqrt 2 * ε ≤ 2
  exact ⟨by positivity, (mul_le_of_le_one_right (sqrt_nonneg _) he').trans
    (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)⟩

private theorem finalScale_le {A B ε X : ℝ} (hX : 0 ≤ X)
    (hA : A ≤ 2 * X) (hB : B ≤ 2 * X) :
    finalScale A B ε ≤ 64 * (X / ε ^ 2) := by
  let α := 1 - exp (-1)
  have ha : 0 ≤ α := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have ha' : α ≤ 1 := sub_le_self _ (exp_pos _).le
  have h : α * sqrt A + sqrt (α * B) ≤ 2 * sqrt (2 * X) := by
    rw [two_mul (sqrt _)]
    refine add_le_add ((mul_le_of_le_one_left (sqrt_nonneg _) ha').trans (sqrt_le_sqrt hA))
      (sqrt_le_sqrt ?_)
    exact (mul_le_mul_of_nonneg_left hB ha).trans (mul_le_of_le_one_left (by positivity) ha')
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * X)] at hsq
  unfold finalScale
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hsq, hX]

/-- Both per-vertex scales and the candidate slots of all possible probes plus
the final selection fit the factor `(k + ℓ) log n / ε²` up to absolute constants. -/
theorem schedule_size {n k : ℕ} {ε ℓ : ℝ} (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ) :
    let K := ((k : ℝ) + ℓ) * log n / ε ^ 2
    let P := schedule n k ε ℓ
    1 ≤ 2 * K ∧ ((rounds n : ℝ) + 1) * k ≤ 2 * K ∧ P.pilot ≤ 64 * K ∧ P.target ≤ 64 * K := by
  intro K P
  let X := ((k : ℝ) + ℓ) * log n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2 : 1 / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hl2n := log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hlog : 0 < log n := by linarith
  have hh : logb 2 n ≤ 2 * log n := by
    rw [logb, div_le_iff₀ (log_pos (by norm_num))]
    nlinarith only [hl2, hlog]
  have hX : 0 < X := by unfold X; positivity
  have hK : X ≤ K := le_div_self hX.le (by positivity) (pow_le_one₀ he.le he')
  have hnk : log n ≤ k * log n := le_mul_of_one_le_left hlog.le hk'
  have hnl := mul_nonneg hl hlog.le
  have hsplit : X = k * log n + ℓ * log n := add_mul _ _ _
  have hc : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hL : log (n.choose k : ℝ) ≤ k * log n := by
    rw [← log_pow]
    exact log_le_log hc (by exact_mod_cast Nat.choose_le_pow n k)
  have ha : ℓ * log (2 * n) ≤ 2 * (ℓ * log n) := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith only [mul_le_mul_of_nonneg_left hl2n hl]
  refine ⟨by linarith only [hK, hsplit, hnl, hl2, hl2n, hnk], ?_, ?_, ?_⟩
  · have hr : (rounds n : ℝ) + 1 ≤ 2 * log n := by
      have hj : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
        (by simpa using hn)
      rw [rounds, Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
      exact (show (Nat.log 2 n : ℝ) ≤ logb 2 n by simpa using natLog_le_logb n 2).trans hh
    linarith only [hK, hsplit, hnl, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg k)]
  · have hh0 : 0 < logb 2 n := logb_pos (by norm_num) (by linarith)
    have hA : log ((n.choose k : ℝ) * logb 2 n) + ℓ * log (2 * n) ≤ 3 * X := by
      rw [log_mul hc.ne' hh0.ne']
      linarith only [hL, hnk, ha, hsplit, hnl, (log_le_self hh0.le).trans hh]
    have hd : sqrt 2 * ε ≤ 2 := (schedule_slack n k ℓ he he').2
    change probeScale _ (sqrt 2 * ε) ≤ 64 * (X / ε ^ 2)
    rw [probeScale, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hh' := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 + 2 * (sqrt 2 * ε) / 3)
    have hd' := mul_le_mul_of_nonneg_right hd hX.le
    field_simp
    linarith only [hh', hd', hX]
  · apply finalScale_le hX.le
    · linarith only [ha, hsplit, hnk, hl2n, hlog]
    · rw [log_mul (by norm_num) hc.ne']
      linarith only [hL, ha, hsplit, hnk, hl2n]

end Cslib.GameTheory.Network.IMM
