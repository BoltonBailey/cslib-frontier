/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Nat.Choose.Lower
import CslibFrontier.Probability.BennettStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential threshold for IMM's sampling loop

`probe_lower` bounds the number of competitors and the last threshold for small graphs.
`probe_exponent` uses the exact Bernoulli normalizer to cover the extra factor `4 / log₂ n`
in the error budget without increasing the paper's probe sizes.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Real

/-- Sampling scale per vertex in the lower bound probes. -/
@[expose] noncomputable def probeScale (A d : ℝ) : ℝ :=
  (2 + 2 * d / 3) * A / d ^ 2

/-- When the sampling loop has at least one test and the seed budget is not full,
the number of competitors times the binary logarithm is at least eight. For
graphs with fewer than sixteen vertices the final test has a larger threshold. -/
theorem probe_lower {n k : ℕ} {h : ℝ} (hk : 0 < k) (hkn : k < n)
    (hh : h = logb 2 n) (hj : 0 < Nat.log 2 n - 1) :
    2 ≤ h ∧ log 8 ≤ log ((n.choose k : ℝ) * h) ∧
      (h < 3 → 1 / 2 ≤ 1 / (2 : ℝ) ^ (Nat.log 2 n - 1)) ∧
      (h < 4 → 1 / 4 ≤ 1 / (2 : ℝ) ^ (Nat.log 2 n - 1)) := by
  have hlog : (Nat.log 2 n : ℝ) ≤ h := by
    rw [hh]
    simpa using natLog_le_logb n 2
  have h2 : 2 ≤ Nat.log 2 n := by omega
  have h4 : 4 ≤ n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mp h2
  have hchoose := ForMathlib.Nat.le_choose_of_pos_of_lt hk hkn
  have hh2 : 2 ≤ h := le_trans (by exact_mod_cast h2) hlog
  refine ⟨hh2, log_le_log (by norm_num) ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have h4' : (4 : ℝ) ≤ n.choose k := by exact_mod_cast h4.trans hchoose
    nlinarith only [h4', hh2]
  · have h3' : Nat.log 2 n < 3 := by exact_mod_cast hlog.trans_lt h3
    rw [show Nat.log 2 n - 1 = 1 by omega, pow_one]
  · have h4' : Nat.log 2 n < 4 := by exact_mod_cast hlog.trans_lt h4
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show Nat.log 2 n - 1 ≤ 2 by omega)).trans (by norm_num))

private theorem log_four_div_le {A h u : ℝ} (hh : 2 ≤ h) (hu : 0 < u) (hA : 0 ≤ A)
    (hsmall : h < 3 → 1 / 2 ≤ u ∧ log 8 ≤ A)
    (hmid : h < 4 → 1 / 4 ≤ u ∧ log 8 ≤ A) :
    log (4 / h) ≤ A * (u / (1 + u)) := by
  have hpos : 0 < h := by linarith
  rcases lt_or_ge h 3 with h3 | h3
  · obtain ⟨hhalf, h8⟩ := hsmall h3
    have hlog := log_le_log (by positivity : 0 < 4 / h)
      (show 4 / h ≤ 2 from (div_le_iff₀ hpos).mpr (by linarith))
    have he := log_pow (2 : ℝ) 3
    norm_num at he
    refine le_trans (b := A * (1 / 3)) (by linarith) ?_
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by linarith)) hA
  rcases lt_or_ge h 4 with h4 | h4
  · obtain ⟨hquarter, h8⟩ := hmid h4
    have hlog := log_le_log (by positivity : 0 < 4 / h)
      (show 4 / h ≤ 4 / 3 from (div_le_iff₀ hpos).mpr (by linarith))
    have he := log_le_log (by positivity) (show (4 / 3 : ℝ) ^ 5 ≤ 8 by norm_num)
    rw [log_pow] at he
    refine le_trans (b := A * (1 / 5)) (by linarith) ?_
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by linarith)) hA
  exact (log_nonpos (by positivity) ((div_le_one hpos).mpr h4)).trans (by positivity)

private theorem probe_rate {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    d ^ 2 / (2 + 2 * d / 3) + u * d ^ 2 / (2 * (1 + u * d)) ≤
      log (1 + d) * (1 + d) - log (1 + u * d) / u := by
  have hkl := InformationTheory.sq_div_two_mul_le_klFun_one_add hd.le
  rw [InformationTheory.klFun, show 2 * (1 + d / 3) = 2 + 2 * d / 3 by ring] at hkl
  have hlog : log (1 + u * d) / u ≤ d - u * d ^ 2 / (2 * (1 + u * d)) := by
    have hsinh := self_le_sinh_iff.mpr (log_nonneg (le_add_of_nonneg_right (mul_pos hu hd).le))
    rw [sinh_eq, exp_neg, exp_log (by positivity)] at hsinh
    refine (div_le_div_of_nonneg_right hsinh hu.le).trans_eq ?_
    field_simp
    ring
  linarith only [hkl, hlog]

private theorem probe_scale_mul_rate {A u d : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 3) (hA : 0 ≤ A) :
    A + A * (u / (1 + u)) ≤
      probeScale A d * (d ^ 2 / (2 + 2 * d / 3) + u * d ^ 2 / (2 * (1 + u * d))) := by
  rcases hA.eq_or_lt with hA | hA
  · simp [← hA, probeScale]
  rw [mul_add]
  unfold probeScale
  apply add_le_add
  · field_simp
    exact le_rfl
  · field_simp
    nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hd'),
      mul_nonneg (sub_nonneg.mpr hu') hd.le]

/-- At a successful test whose estimate exceeds the optimum, the exponential
process exceeds the same threshold, independently of the number of prior tests. -/
theorem probe_exponent {A d u t c h : ℝ} (hh : 2 ≤ h) (hu : 0 < u)
    (hd : 0 < d) (hd' : d ≤ 3) (hA : 0 ≤ A)
    (hsmall : h < 3 → 1 / 2 ≤ u ∧ log 8 ≤ A)
    (hmid : h < 4 → 1 / 4 ≤ u ∧ log 8 ≤ A)
    (hc : (1 + d) * max (t * u) (probeScale A d) ≤ c) :
    A + log (4 / h) ≤ log (1 + d) * c - t * log (1 + u * d) := by
  let m := max (t * u) (probeScale A d)
  have hm : t * u ≤ m := le_max_left _ _
  have hb : 0 ≤ probeScale A d := by unfold probeScale; positivity
  have hm0 : 0 ≤ m := hb.trans (le_max_right _ _)
  -- Only the lower bound on the rate needs a parameter at most one.
  let v := min u 1
  have hv : 0 < v := lt_min hu zero_lt_one
  have hrate : v * d ^ 2 / (2 * (1 + v * d)) ≤ u * d ^ 2 / (2 * (1 + u * d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (min_le_left u 1) (sq_nonneg d)]
  calc
    A + log (4 / h) ≤ A + A * (v / (1 + v)) :=
      add_le_add_right (log_four_div_le hh hv hA
        (fun H => ⟨le_min (hsmall H).1 (by norm_num), (hsmall H).2⟩)
        (fun H => ⟨le_min (hmid H).1 (by norm_num), (hmid H).2⟩)) _
    _ ≤ _ := probe_scale_mul_rate hv (min_le_right _ _) hd hd' hA
    _ ≤ m * (log (1 + d) * (1 + d) - log (1 + u * d) / u) :=
      mul_le_mul (le_max_right _ _) ((add_le_add_right hrate _).trans (probe_rate hu hd))
        (by positivity) hm0
    _ = log (1 + d) * ((1 + d) * m) - m / u * log (1 + u * d) := by ring
    _ ≤ log (1 + d) * c - t * log (1 + u * d) := by
      exact sub_le_sub (mul_le_mul_of_nonneg_left hc (log_nonneg (le_add_of_nonneg_right hd.le)))
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ hu).mpr hm)
          (log_nonneg (le_add_of_nonneg_right (mul_pos hu hd).le)))

end Cslib.GameTheory.Network.IMM
