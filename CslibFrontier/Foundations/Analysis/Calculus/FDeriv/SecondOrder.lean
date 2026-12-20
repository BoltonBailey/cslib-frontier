/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Second-order expansion of a twice differentiable real function

If `K : E → ℝ` is differentiable near `w₀` with derivative `K'`, and `K'` is differentiable at `w₀`
with derivative `H`, then
`K w = K w₀ + K' w₀ (w - w₀) + H (w - w₀) (w - w₀) / 2 + o(‖w - w₀‖ ^ 2)`
(`Cslib.ForMathlib.isLittleO_sub_sub_half_apply_of_hasFDerivAt`). This is the second-order Taylor
expansion with a Peano remainder, on any real normed space. The proof applies the mean value
estimate `Convex.isLittleO_pow_succ` to `K` minus its quadratic Taylor polynomial, whose derivative
is small because `H` is symmetric (`second_derivative_symmetric_of_eventually_of_real`).

## Main results

* `Cslib.ForMathlib.isLittleO_sub_sub_half_apply_of_hasFDerivAt`: the second-order Taylor expansion
  with a Peano remainder.
-/

public section

open Filter Topology Asymptotics Metric

namespace Cslib.ForMathlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-order Taylor expansion with a Peano remainder.** If `K` is differentiable near `w₀`
with derivative `K'`, and `K'` is differentiable at `w₀` with derivative `H`, then `K w` differs
from `K w₀ + K' w₀ (w - w₀) + H (w - w₀) (w - w₀) / 2` by `o(‖w - w₀‖ ^ 2)` as `w → w₀`. -/
theorem isLittleO_sub_sub_half_apply_of_hasFDerivAt {K : E → ℝ} {K' : E → E →L[ℝ] ℝ}
    {H : E →L[ℝ] E →L[ℝ] ℝ} {w₀ : E}
    (hK : ∀ᶠ w in 𝓝 w₀, HasFDerivAt K (K' w) w) (hK' : HasFDerivAt K' H w₀) :
    (fun w => K w - K w₀ - K' w₀ (w - w₀) - H (w - w₀) (w - w₀) / 2) =o[𝓝 w₀]
      fun w => ‖w - w₀‖ ^ 2 := by
  have hsymm : ∀ v w, H v w = H w v := second_derivative_symmetric_of_eventually_of_real hK hK'
  obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1 hK
  -- `K` minus its quadratic Taylor polynomial, and its derivative
  set g : E → ℝ := fun w => K w - K' w₀ (w - w₀) - H (w - w₀) (w - w₀) * 2⁻¹ with hg_def
  set g' : E → E →L[ℝ] ℝ := fun w => K' w - K' w₀ - H (w - w₀) with hg'_def
  have hsub (w : E) : HasFDerivAt (fun x => x - w₀) (ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).sub_const w₀
  have hg (w : E) (hw : w ∈ ball w₀ ε) : HasFDerivWithinAt g (g' w) (ball w₀ ε) w := by
    have h1 : HasFDerivAt K (K' w) w := hε hw
    have h2 : HasFDerivAt (fun x => K' w₀ (x - w₀)) (K' w₀) w := by
      have := (K' w₀).hasFDerivAt.comp w (hsub w)
      rwa [ContinuousLinearMap.comp_id] at this
    have h3 := H.hasFDerivAt_of_bilinear (hsub w) (hsub w)
    refine ((h1.sub h2).sub (h3.mul_const (2⁻¹ : ℝ))).hasFDerivWithinAt.congr_fderiv ?_
    ext v
    simp only [hg'_def, ContinuousLinearMap.precompR_apply, map_sub, sub_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_id, smul_add, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply]
    rw [hsymm v w, hsymm v w₀]
    ring
  have hg' : g' =o[𝓝[ball w₀ ε] w₀] fun x => ‖x - w₀‖ ^ 1 := by
    simp only [pow_one]
    exact (hK'.isLittleO.norm_right).mono nhdsWithin_le_nhds
  have hmain := (convex_ball w₀ ε).isLittleO_pow_succ (mem_ball_self εpos) hg hg'
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_self εpos)] at hmain
  refine hmain.congr_left fun w => ?_
  simp [hg_def]
  ring

end Cslib.ForMathlib
