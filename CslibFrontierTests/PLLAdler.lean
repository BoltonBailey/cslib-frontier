/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

import CslibFrontier.Foundations.Analysis.ODE.Adler

/-!
# The first-order PLL (Adler's equation) at rational parameters

Instances of `CslibFrontier/Foundations/Analysis/ODE/Adler.lean` for the loop gain `K = 3/2` in
the three regimes of the frequency offset `Δω`:

* `Δω = 3/4` (`|Δω| < K`, lock): `Δω / K = 1/2`, so the stable equilibria are `π/6 + 2πk`, the
  unstable ones `5π/6 + 2πk`, and the rate is `√(K² - Δω²) = √(27/16) = 3√3/4`. The solution
  from `φ 0 = 0` locks to `π/6` exponentially at that rate; the equilibrium `5π/6` is not
  Lyapunov stable, and the solution started there converges but does not lock.
* `Δω = 3/2` (`|Δω| = K`): every solution converges to an equilibrium, yet none locks. The
  solution from `0` converges to `π/2`, which is not Lyapunov stable.
* `Δω = 2` (`|Δω| > K`): `|φ̇| ≥ 1/2`, `φ t ≥ φ 0 + t/2` and `φ → ∞`.

Each block also checks that its solution exists (`Cslib.ForMathlib.Adler.exists_solution`), so the
statements are not vacuous.
-/

namespace CslibFrontierTests.PLLAdler

open Real Filter Topology Cslib.ForMathlib.Adler

/-- `arcsin (1/2) = π/6`. -/
private theorem arcsin_half : arcsin ((3 / 4 : ℝ) / (3 / 2)) = π / 6 := by
  rw [show (3 / 4 : ℝ) / (3 / 2) = 1 / 2 by norm_num]
  exact arcsin_eq_of_sin_eq sin_pi_div_six ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- `√((3/2)² - (3/4)²) = 3√3/4`. -/
private theorem rate_eq : √((3 / 2 : ℝ) ^ 2 - (3 / 4) ^ 2) = 3 * √3 / 4 := by
  rw [show (3 / 2 : ℝ) ^ 2 - (3 / 4) ^ 2 = (3 / 4) ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-! ### Lock: `K = 3/2`, `Δω = 3/4` -/

/-- The equilibria are `π/6 + 2πk` and `5π/6 + 2πk`. -/
example (y : ℝ) : field (3 / 2) (3 / 4) y = 0 ↔
    ∃ k : ℤ, y = π / 6 + k * (2 * π) ∨ y = 5 * π / 6 + k * (2 * π) := by
  rw [field_eq_zero_iff (by norm_num) (by norm_num [abs_of_pos]), arcsin_half]
  refine exists_congr fun k => or_congr Iff.rfl ?_
  constructor <;> intro h <;> linarith

/-- The solution from `φ 0 = 0` exists, locks to `π/6`, and does so at the rate `3√3/4`. -/
example : ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 4)) ∧
    Locks (3 / 2) (3 / 4) φ ∧ Tendsto φ atTop (𝓝 (π / 6)) ∧
    ∃ C, ∀ t ≥ 0, |φ t - π / 6| ≤ C * exp (-(3 * √3 / 4 * t)) := by
  obtain ⟨φ, h0, hφ⟩ := exists_solution (3 / 2) (3 / 4) 0
  have hK : (0 : ℝ) < 3 / 2 := by norm_num
  have h : |(3 / 4 : ℝ)| < 3 / 2 := by norm_num [abs_of_pos]
  have hlim := tendsto_of_mem_Ioo hK h.le hφ 0 (by
    rw [h0, arcsin_half]; push_cast; constructor <;> linarith [pi_pos])
  have hexp :=
    (isExponentiallyStableAt h 0).exists_le_of_tendsto (hφ.isIntegralCurveOn _) hlim
  simp only [Int.cast_zero, zero_mul, add_zero, arcsin_half, rate_eq] at hlim hexp
  obtain ⟨C, hC⟩ := hexp
  refine ⟨φ, h0, hφ, ⟨π / 6, ?_, hlim⟩, hlim, C, fun t ht => ?_⟩
  · simpa [arcsin_half] using isLyapunovStableAt h 0
  · simpa only [Real.dist_eq] using hC t ht

/-- `5π/6` is not Lyapunov stable, and the solution resting there does not lock. -/
example : ¬ IsLyapunovStableAt (field (3 / 2) (3 / 4)) (5 * π / 6) ∧
    ∃ φ : ℝ → ℝ, φ 0 = 5 * π / 6 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 4)) ∧
      ¬ Locks (3 / 2) (3 / 4) φ := by
  have hK : (0 : ℝ) < 3 / 2 := by norm_num
  have h : |(3 / 4 : ℝ)| < 3 / 2 := by norm_num [abs_of_pos]
  have hu : π - arcsin ((3 / 4 : ℝ) / (3 / 2)) + ((0 : ℤ) : ℝ) * (2 * π) = 5 * π / 6 := by
    rw [arcsin_half]; push_cast; ring
  obtain ⟨φ, h0, hφ⟩ := exists_solution (3 / 2) (3 / 4) (5 * π / 6)
  refine ⟨?_, φ, h0, hφ, fun hl => (locks_iff h hφ).1 hl 0 (by rw [h0, hu])⟩
  rw [← hu]
  exact not_isLyapunovStableAt hK h.le 0

/-! ### The boundary: `K = Δω = 3/2` -/

/-- Every solution converges to an equilibrium but none locks; from `0` the limit is `π/2`. -/
example : (∀ φ : ℝ → ℝ, IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 2)) →
      (∃ e, field (3 / 2) (3 / 2) e = 0 ∧ Tendsto φ atTop (𝓝 e)) ∧ ¬ Locks (3 / 2) (3 / 2) φ) ∧
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) (3 / 2)) ∧
      Tendsto φ atTop (𝓝 (π / 2)) ∧ ¬ IsLyapunovStableAt (field (3 / 2) (3 / 2)) (π / 2) := by
  have hK : (0 : ℝ) < 3 / 2 := by norm_num
  have h : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos hK
  have ha : arcsin ((3 / 2 : ℝ) / (3 / 2)) = π / 2 := by rw [div_self hK.ne', arcsin_one]
  refine ⟨fun φ hφ => ⟨tendsto_equilibrium hK h.le hφ, not_locks_of_abs_eq hK h hφ⟩, ?_⟩
  obtain ⟨φ, h0, hφ⟩ := exists_solution (3 / 2) (3 / 2) 0
  have hlim := tendsto_of_mem_Ioo hK h.le hφ 0 (by
    rw [h0, ha]; push_cast; constructor <;> linarith [pi_pos])
  simp only [ha, Int.cast_zero, zero_mul, add_zero] at hlim
  refine ⟨φ, h0, hφ, hlim, not_isLyapunovStableAt_of_abs_eq hK h ?_⟩
  exact (field_eq_zero_iff hK h.le _).2 ⟨0, Or.inl (by simp)⟩

/-! ### Cycle slipping: `K = 3/2`, `Δω = 2` -/

/-- A solution exists; for every solution `|φ̇| ≥ 1/2`, `φ t ≥ φ 0 + t/2` for `t ≥ 0`, and
`φ → ∞`; no solution locks. -/
example : (∃ φ : ℝ → ℝ, φ 0 = 0 ∧ IsIntegralCurve φ (fun _ => field (3 / 2) 2)) ∧
    ∀ φ : ℝ → ℝ, IsIntegralCurve φ (fun _ => field (3 / 2) 2) →
      (∀ t, 1 / 2 ≤ |deriv φ t|) ∧ (∀ t ≥ 0, φ 0 + t / 2 ≤ φ t) ∧ Tendsto φ atTop atTop ∧
        ¬ Locks (3 / 2) 2 φ := by
  have hK : (0 : ℝ) ≤ 3 / 2 := by norm_num
  refine ⟨exists_solution _ _ _, fun φ hφ => ⟨fun t => ?_, fun t ht => ?_,
    tendsto_atTop hK (by norm_num) hφ, not_locks_of_lt_abs hK (by norm_num [abs_of_pos]) hφ⟩⟩
  · have := abs_deriv_ge hK hφ t
    norm_num [abs_of_pos] at this
    linarith
  · have := add_mul_le hK hφ ht
    linarith

end CslibFrontierTests.PLLAdler
