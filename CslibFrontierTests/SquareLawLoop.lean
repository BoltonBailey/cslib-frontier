/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.ODE.Linearization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for the first-exit-time theorem: a first-order loop around a square-law device

A node of unit capacitance with a unit conductance to ground, fed by the current
`3/2 + u(t)`, is loaded by a square-law device with cutoff, `g(v) = (max v 0)² / 2` (a
level-1 MOSFET in saturation with `k = 1`, `V_T = 0`):

`v̇ = -v + 3/2 + u(t) - g(v)`.

The operating point is `v₀ = 1` (`g(1) = 1/2`, `g'(1) = 1`), and the linearization there is
`v̇_lin = -2 v_lin + 2 + u(t)`. The remainder `r(v) = v - 1/2 - g(v)` is `-(v - 1)² / 2` above
the cutoff, so `M = 1` on the range `|v - 1| ≤ 1/2`, which stays above the cutoff `v = 0`: the
region boundary is a range constraint, not a smoothness assumption.

* `sys_peakGainLE`: the linear part `ẏ = -2 y + w` has peak-to-peak gain `1/2`, proved with the
  fencing theorem for `e^{2t} y`.
* `squareLaw_follows_linear`: for every continuous input with `|u| ≤ 1/2` and the loop started
  at the operating point, `|v - v_lin| ≤ 1/50` and `|v - 1| ≤ 27/100` for all `t ≥ 0`. The linear
  trajectory stays within `ρ₀ = 1/4` by the same gain, and the rational conditions
  `G (M/2)(ρ₀ + δ₀)² ≤ δ₀` at `δ₀ = 1/50` and the strict one at `δ₁ = 1/10`, with
  `ρ₀ + δ₁ ≤ 1/2`, are checked by `norm_num`. The small root of
  `δ = (1/4)(1/4 + δ)²` is `(7 - 4√3)/4 ≈ 0.0179`.
-/

open Set Matrix

set_option linter.privateModule false

namespace CslibFrontierTests.SquareLawLoop

/-- The square-law device with cutoff, `g(v) = (max v 0)² / 2`. -/
noncomputable def g (v : ℝ) : ℝ := max v 0 ^ 2 / 2

/-- The remainder of the loop's right side about its linearization at `v₀ = 1`. -/
noncomputable def r (v : ℝ) : ℝ := v - 1 / 2 - g v

/-- The linear part: `A = -2`, the disturbance channel `B = 1`, the controlling variable
`C = 1`. -/
def sys : LTISystem (Fin 1) (Fin 1) (Fin 1) := ⟨!![-2], !![1], !![1], !![0]⟩

theorem continuous_r : Continuous r := by
  unfold r g
  fun_prop

/-- The sup norm on `Fin 1 → ℝ` is the absolute value of the one coordinate. -/
theorem norm_fin_one (y : Fin 1 → ℝ) : ‖y‖ = |y 0| := by
  simpa using ((IsometryEquiv.funUnique (Fin 1) ℝ).dist_eq y 0).symm

/-- The output matrix is the identity: the controlling variable is the state. -/
theorem sys_C_mulVec (y : Fin 1 → ℝ) : sys.C *ᵥ y = y := funext fun i => by
  fin_cases i
  simp [sys, mulVec, dotProduct]

/-- **The gain of the linear part.** Every zero-state response of `ẏ = -2 y + w` with
`|w| ≤ W` on `[0, T]` has `|y T| ≤ W / 2`. -/
theorem sys_peakGainLE : Cslib.ForMathlib.LTISystem.PeakGainLE sys (1 / 2) := by
  intro T hT w e W hw he he0 hW
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 ⟨le_rfl, hT⟩)
  have hde : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun s => e s 0) (-2 * e s 0 + w s 0) (Icc 0 T) s := fun s hs => by
    have := hasDerivWithinAt_pi.1 (he s hs) 0
    simpa [sys, mulVec, dotProduct] using this
  have hz := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => Real.exp (2 * s) * e s 0) (f' := fun s => Real.exp (2 * s) * w s 0)
    (B := fun s => W * (Real.exp (2 * s) - 1) / 2) (B' := fun s => W * Real.exp (2 * s))
    (fun s hs => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      |>.continuousWithinAt).mul (hde s hs).continuousWithinAt)
    (fun s hs => by
      have h := ((((hasDerivAt_id s).const_mul 2).exp).hasDerivWithinAt.mul (hde s
        (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
      exact HasDerivWithinAt.congr_deriv (f := fun s => Real.exp (2 * s) * e s 0) h
        (by simp only [id]; ring))
    (by simp [he0])
    (fun s => HasDerivAt.congr_deriv (f := fun s => W * (Real.exp (2 * s) - 1) / 2)
      ((((hasDerivAt_id s).const_mul 2).exp.sub_const 1).const_mul W |>.div_const 2)
      (by simp only [id]; ring))
    (fun s hs => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm W]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (w s) 0).trans (hW s
        (Ico_subset_Icc_self hs))) (Real.exp_pos _).le)
    ⟨hT, le_rfl⟩
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at hz
  rw [sys_C_mulVec, norm_fin_one]
  have hexp : 0 < Real.exp (2 * T) := Real.exp_pos _
  have h1 : 1 ≤ Real.exp (2 * T) := Real.one_le_exp (by linarith)
  -- `|e T| e^{2T} ≤ W (e^{2T} - 1) / 2 ≤ W e^{2T} / 2`.
  have : Real.exp (2 * T) * |e T 0| ≤ Real.exp (2 * T) * (1 / 2 * W) := by nlinarith
  exact le_of_mul_le_mul_left this hexp

/-- **The loop follows its linearization.** For every input continuous on `[0, ∞)` with
`|u| ≤ 1/2`, the solution of `v̇ = -v + 3/2 + u - g(v)` and the solution of the linearization
`v̇_lin = -2 v_lin + 2 + u`, both from the operating point `1`, satisfy `|v t - v_lin t| ≤ 1/50`
and `|v t - 1| ≤ 27/100` for all `t ≥ 0`; in particular the device stays above its cutoff. -/
theorem squareLaw_follows_linear {u v vl : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hU : ∀ t, 0 ≤ t → |u t| ≤ 1 / 2)
    (hv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (-v t + 3 / 2 + u t - g (v t)) (Ici 0) t)
    (hvl : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt vl (-2 * vl t + 2 + u t) (Ici 0) t)
    (hv0 : v 0 = 1) (hvl0 : vl 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    |v t - vl t| ≤ 1 / 50 ∧ |v t - 1| ≤ 27 / 100 := by
  have hlin : ∀ t, 0 ≤ t →
      ‖sys.C *ᵥ (fun s _ => vl s) t - (fun _ : Fin 1 => (1 : ℝ))‖ ≤ 1 / 4 := fun t ht => by
    have h := sys_peakGainLE t ht (fun s _ => u s) (fun s _ => vl s - 1) (1 / 2)
      (continuousOn_pi.2 fun _ => hu.mono Icc_subset_Ici_self)
      (fun s hs => by
        have h := (hasDerivWithinAt_pi.2 fun (_ : Fin 1) => (hvl s hs.1).sub_const 1).mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
        convert h using 1
        funext i
        simp [sys, dotProduct]
        ring)
      (funext fun _ => by simp [hvl0])
      (fun s hs => by rw [pi_norm_const, Real.norm_eq_abs]; exact hU s hs.1)
    rw [norm_fin_one] at h ⊢
    simpa [sys, mulVec, dotProduct] using h.trans (by norm_num)
  have h := Cslib.ForMathlib.LTISystem.firstExit_quadratic (S := sys) (x := fun s _ => v s)
    (xl := fun s _ => vl s) (f := fun s _ => 2 + u s) (d := fun _ _ => 0)
    (R := fun y _ => r (y 0)) (v₀ := fun _ => 1) (U := 0) (M := 1) (ρ := 1 / 2)
    (δ₀ := 1 / 50) (δ₁ := 1 / 10) sys_peakGainLE
    (fun s hs => by
      convert hasDerivWithinAt_pi.2 fun (_ : Fin 1) => hv s hs using 1
      funext i
      simp [sys, mulVec, dotProduct, r]
      ring)
    (fun s hs => by
      convert hasDerivWithinAt_pi.2 fun (_ : Fin 1) => hvl s hs using 1
      funext i
      simp [sys, dotProduct]
      ring)
    (by simp [hv0, hvl0]) hlin continuousOn_const (fun _ _ => by simp)
    (continuous_pi fun _ => continuous_r.comp (continuous_apply 0)).continuousOn
    (by norm_num)
    (fun y hy => by
      rw [norm_fin_one] at hy
      rw [pi_norm_const, Real.norm_eq_abs, norm_fin_one]
      simp only [Pi.sub_apply] at hy ⊢
      have h0 : 0 ≤ y 0 := by linarith [(abs_le.1 hy).1]
      rw [r, g, max_eq_left h0, sq_abs]
      rw [show y 0 - 1 / 2 - y 0 ^ 2 / 2 = -((y 0 - 1) ^ 2 / 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      ring_nf
      exact le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  simp only [norm_fin_one, sys_C_mulVec, Pi.sub_apply] at h
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

end CslibFrontierTests.SquareLawLoop
