/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-ball Borel–Carathéodory estimates

This module adapts the closed-ball Borel–Carathéodory estimates from
`AlexKontorovich/PrimeNumberTheoremAnd` (commit `471f10c8164d59ed782680c5cd5d884e632e43c9`,
module `BorelCaratheodory`) to `Mathlib`'s `Complex.borelCaratheodory_zero`.

## Main results

* `Cslib.ForMathlib.Complex.borelCaratheodory_zero_closedBall`: closed-ball Borel–Carathéodory
  bound on `‖f z‖` for functions with `f 0 = 0` and `(f w).re ≤ M` on `Metric.ball 0 R`.
* `Cslib.ForMathlib.Complex.borelCaratheodory_closedBall`: closed-ball Borel–Carathéodory bound
  without assuming `f 0 = 0`.
-/

public section

namespace Cslib.ForMathlib.Complex

open Metric

/-- Closed-ball Borel–Carathéodory estimate for functions vanishing at `0`. -/
theorem borelCaratheodory_zero_closedBall {f : ℂ → ℂ} {M r R : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hr : 0 ≤ r) (hlt : r < R) (hf0 : f 0 = 0)
    (hf_re : ∀ w ∈ ball (0 : ℂ) R, (f w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := hr.trans_lt hlt
  have hM0 : 0 ≤ M := by simpa [hf0] using hf_re 0 (mem_ball_self hR)
  have hz_ball : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz.trans_lt hlt)
  have hmono : ‖z‖ / (R - ‖z‖) ≤ r / (R - r) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hz.trans_lt hlt)) (sub_pos.mpr hlt)]
    nlinarith [hz, norm_nonneg z]
  have hcont : Continuous fun ε : ℝ => 2 * (M + ε) * r / (R - r) := by fun_prop
  have htend : Filter.Tendsto (fun ε : ℝ => 2 * (M + ε) * r / (R - r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (2 * M * r / (R - r))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hMε : 0 < M + ε := add_pos_of_nonneg_of_pos hM0 hε
  have hbc := Complex.borelCaratheodory_zero hMε hf
    (fun w hw => (hf_re w hw).trans (by linarith)) hR hz_ball hf0
  calc ‖f z‖
      ≤ 2 * (M + ε) * ‖z‖ / (R - ‖z‖) := hbc
    _ = 2 * (M + ε) * (‖z‖ / (R - ‖z‖)) := by ring
    _ ≤ 2 * (M + ε) * (r / (R - r)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 * (M + ε) * r / (R - r) := by ring

/-- Closed-ball Borel–Carathéodory estimate without normalization at the origin. -/
theorem borelCaratheodory_closedBall {f : ℂ → ℂ} {M r R : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hr : 0 ≤ r) (hlt : r < R)
    (hf_re : ∀ w ∈ ball (0 : ℂ) R, (f w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) + ‖f 0‖ * (R + r) / (R - r) := by
  have hdiff : ‖f z - f 0‖ ≤ 2 * (M + ‖f 0‖) * r / (R - r) := by
    refine borelCaratheodory_zero_closedBall (hf.sub_const (f 0)) hr hlt (sub_self _)
      (fun w hw => ?_) hz
    have hre0 : -(f 0).re ≤ ‖f 0‖ :=
      (neg_le_abs (f 0).re).trans (Complex.abs_re_le_norm (f 0))
    linarith [hf_re w hw, show (f w - f 0).re = (f w).re - (f 0).re from rfl]
  have hRsub : R - r ≠ 0 := (sub_pos.mpr hlt).ne'
  calc ‖f z‖
      ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add (f z) (f 0)
    _ ≤ 2 * (M + ‖f 0‖) * r / (R - r) + ‖f 0‖ := by gcongr
    _ = 2 * M * r / (R - r) + ‖f 0‖ * (R + r) / (R - r) := by
        field_simp [hRsub]
        ring

private example : ‖(1 : ℂ)‖ ≤ 2 * (2 : ℝ) * 1 / (2 - 1) :=
  borelCaratheodory_zero_closedBall (f := id) (M := 2) (r := 1) (R := 2)
    differentiable_id.differentiableOn (by norm_num) (by norm_num) rfl
    (fun w hw => (Complex.re_le_norm w).trans (mem_ball_zero_iff.1 hw).le)
    (by simp)

private example : ‖(-1 + (1 : ℂ) / 4)‖ ≤
    2 * (-1 / 2 : ℝ) * (1 / 4) / (1 / 2 - 1 / 4) +
      ‖(-1 : ℂ)‖ * (1 / 2 + 1 / 4) / (1 / 2 - 1 / 4) := by
  simpa using borelCaratheodory_closedBall (f := fun w : ℂ => -1 + w) (M := -1 / 2)
    (r := 1 / 4) (R := 1 / 2)
    (differentiable_id.const_add _).differentiableOn (by norm_num) (by norm_num)
    (fun w hw => by
      have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
      have hw' : ‖w‖ < 1 / 2 := mem_ball_zero_iff.1 hw
      norm_num at hw' ⊢
      linarith)
    (z := (1 / 4 : ℂ)) (by norm_num)

end Cslib.ForMathlib.Complex
