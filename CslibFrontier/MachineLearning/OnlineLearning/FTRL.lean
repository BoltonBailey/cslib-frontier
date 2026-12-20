/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import CslibFrontier.MachineLearning.OnlineLearning.FTRL.Core
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Follow the regularized leader: Euclidean specialization and lazy projected OGD

This module re-exports the general constant- and time-varying FTRL theory from
`CslibFrontier.MachineLearning.OnlineLearning.FTRL.Core` and develops its Euclidean specialization
in a real inner product space [Hazan2022, §5.4.1].

For a nonempty complete convex set `K` and step size `η > 0`, with the Euclidean regularizer
`‖y - x₀‖ ^ 2 / (2 η)` and linear losses `y ↦ ⟪g t, y⟫`, a sequence `x` is an FTRL run iff each
iterate `x t` is the metric projection `Cslib.metricProjection K (x₀ - η • ∑ s < t, g s)`
(`isFTRL_euclidean_iff`). This is *lazy projected online gradient descent*, or *dual averaging*.

`lazyOGD` runs this update explicitly with subgradients `grad t (x t)` evaluated at the played
points, yielding:
* `isFTRL_lazyOGD`: `lazyOGD` is a Euclidean FTRL run on the linearized losses
  `y ↦ ⟪grad t (x t), y⟫`.
* `lazyOGD_regret_le`: regret at most `‖u - x₀‖ ^ 2 / (2 η) + η / 2 * ∑ t < T, ‖grad t (x t)‖ ^ 2`
  for every `η > 0`.
* `lazyOGD_regret_le_fixed`: with constant step size `η = D / (G √T)`, regret at most `G D √T`
  over `T ≥ 1` rounds.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGDState`: unprojected cumulative-gradient state
  of lazy projected online gradient descent.
* `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGD`: lazy projected online gradient descent
  iterates.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.isFTRL_euclidean_iff`: Euclidean FTRL with linear
  losses is lazy projection [Hazan2022, §5.4.1].
* `Cslib.MachineLearning.OnlineLearning.OCO.isFTRL_lazyOGD`: `lazyOGD` satisfies `IsFTRL`.
* `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGD_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.lazyOGD_regret_le_fixed`: regret bounds for lazy
  projected online gradient descent.

## References

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022]
* [F. Orabona, *A Modern Introduction to Online Learning*][Orabona2019]
-/

public section

open Finset Real Set
open Cslib.ForMathlib (strongConvexOn_mul_norm_sub_sq)
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {η : ℝ}
  {x₀ : E}

/-- The Euclidean FTRL objective with linear losses is, up to a constant, a scaled squared
distance to `x₀ - η ∑ s < t, g s`. -/
private theorem ftrlObjective_euclidean (hη : 0 < η) (g : ℕ → E) (t : ℕ) (y : E) :
    ftrlObjective (fun y => ‖y - x₀‖ ^ 2 / (2 * η)) (fun s y => ⟪g s, y⟫) t y =
      ‖y - (x₀ - η • ∑ s ∈ range t, g s)‖ ^ 2 / (2 * η) +
        (⟪∑ s ∈ range t, g s, x₀⟫ - η / 2 * ‖∑ s ∈ range t, g s‖ ^ 2) := by
  rw [ftrlObjective_def, ← sum_inner]
  set G := ∑ s ∈ range t, g s
  rw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_sq_real, inner_smul_right, norm_smul,
    mul_pow, norm_of_nonneg hη.le, inner_sub_left, real_inner_comm G y, real_inner_comm G x₀]
  field_simp
  ring

/-- **Euclidean FTRL is lazy projection** [Hazan2022, §5.4.1]: with the regularizer
`‖y - x₀‖ ^ 2 / (2 η)` and linear losses `y ↦ ⟪g t, y⟫`, a sequence is an FTRL run on a nonempty
complete convex `K` iff each `x t` is the metric projection of `x₀ - η ∑ s < t, g s` onto `K`. -/
theorem isFTRL_euclidean_iff (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    (hη : 0 < η) (g : ℕ → E) (x : ℕ → E) :
    IsFTRL K (fun y => ‖y - x₀‖ ^ 2 / (2 * η)) (fun t y => ⟪g t, y⟫) x ↔
      ∀ t, x t = metricProjection K (x₀ - η • ∑ s ∈ range t, g s) := by
  have key : ∀ t, ∀ z ∈ K, IsMinOn (ftrlObjective (fun y => ‖y - x₀‖ ^ 2 / (2 * η))
      (fun s y => ⟪g s, y⟫) t) K z ↔
      ∀ w ∈ K, ‖x₀ - η • ∑ s ∈ range t, g s - z‖ ≤ ‖x₀ - η • ∑ s ∈ range t, g s - w‖ := by
    intro t z _
    simp only [isMinOn_iff, ftrlObjective_euclidean hη, add_le_add_iff_right]
    refine forall₂_congr fun w _ => ?_
    rw [div_le_div_iff_of_pos_right (by positivity), norm_sub_rev z, norm_sub_rev w,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine ⟨fun h t => ((metricProjection_eq_iff_forall_norm_le hc hK (h.mem t)).mpr
    ((key t (x t) (h.mem t)).mp (h.isMinOn t))).symm, fun h => ?_⟩
  have hmem (t) : x t ∈ K := h t ▸ metricProjection_mem hne hc hK _
  exact ⟨hmem, fun t => (key t (x t) (hmem t)).mpr
    ((metricProjection_eq_iff_forall_norm_le hc hK (hmem t)).mp (h t).symm)⟩

/-- The unprojected state of lazy projected online gradient descent: `y 0 = x₀` and
`y (t + 1) = y t - η • grad t (Π_K (y t))`. -/
noncomputable def lazyOGDState (K : Set E) (η : ℝ) (grad : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 =>
    lazyOGDState K η grad x₀ t - η • grad t (metricProjection K (lazyOGDState K η grad x₀ t))

/-- **Lazy projected online gradient descent** [Hazan2022, §5.4.1]: play the metric projection
onto `K` of the unprojected state, which accumulates the gradients revealed at the played points.
-/
noncomputable def lazyOGD (K : Set E) (η : ℝ) (grad : ℕ → E → E) (x₀ : E) (t : ℕ) : E :=
  metricProjection K (lazyOGDState K η grad x₀ t)

variable {grad : ℕ → E → E}

@[simp] theorem lazyOGDState_zero : lazyOGDState K η grad x₀ 0 = x₀ := by
  rw [lazyOGDState]

theorem lazyOGDState_succ (t : ℕ) :
    lazyOGDState K η grad x₀ (t + 1) =
      lazyOGDState K η grad x₀ t - η • grad t (lazyOGD K η grad x₀ t) := by
  rw [lazyOGDState, lazyOGD]

theorem lazyOGD_def (t : ℕ) :
    lazyOGD K η grad x₀ t = metricProjection K (lazyOGDState K η grad x₀ t) := by
  rw [lazyOGD]

/-- The unprojected state is `x₀` minus `η` times the sum of the gradients revealed so far. -/
theorem lazyOGDState_eq (t : ℕ) :
    lazyOGDState K η grad x₀ t = x₀ - η • ∑ s ∈ range t, grad s (lazyOGD K η grad x₀ s) := by
  induction t with
  | zero => rw [lazyOGDState_zero, range_zero, sum_empty, smul_zero, sub_zero]
  | succ t ih => rw [lazyOGDState_succ, ih, sum_range_succ, smul_add, sub_sub]

/-- Lazy projected online gradient descent is FTRL with the Euclidean regularizer
`‖y - x₀‖ ^ 2 / (2 η)` on the linear losses `y ↦ ⟪grad t (x t), y⟫` given by the gradients at the
played points. -/
theorem isFTRL_lazyOGD (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (hη : 0 < η) :
    IsFTRL K (fun y => ‖y - x₀‖ ^ 2 / (2 * η))
      (fun t y => ⟪grad t (lazyOGD K η grad x₀ t), y⟫) (lazyOGD K η grad x₀) :=
  (isFTRL_euclidean_iff hne hc hK hη _ _).mpr fun t => by rw [lazyOGD_def, lazyOGDState_eq]

theorem lazyOGD_mem (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (t : ℕ) :
    lazyOGD K η grad x₀ t ∈ K :=
  metricProjection_mem hne hc hK _

/-- **Regret of lazy projected online gradient descent.** If the gradients satisfy the subgradient
inequality `f t x + ⟪grad t x, y - x⟫ ≤ f t y` on `K`, then for every `η > 0` the regret against
every `u ∈ K` is at most `‖u - x₀‖ ^ 2 / (2 η) + η / 2 * ∑ t < T, ‖grad t (x t)‖ ^ 2`. This is the
Euclidean case of `IsFTRL.regret_le` (strong convexity `1 / η`, `L t = ‖grad t (x t)‖`). -/
theorem lazyOGD_regret_le {f : ℕ → E → ℝ} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (hη : 0 < η)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    (T : ℕ) :
    ∑ t ∈ range T, (f t (lazyOGD K η grad x₀ t) - f t u) ≤
      ‖u - x₀‖ ^ 2 / (2 * η) +
        η / 2 * ∑ t ∈ range T, ‖grad t (lazyOGD K η grad x₀ t)‖ ^ 2 := by
  set x := lazyOGD K η grad x₀
  have hψ : StrongConvexOn K η⁻¹ fun y => ‖y - x₀‖ ^ 2 / (2 * η) := by
    simpa only [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      strongConvexOn_mul_norm_sub_sq hK η⁻¹ x₀
  have hb := (isFTRL_lazyOGD (grad := grad) (x₀ := x₀) hne hc hK hη).regret_le hψ
    (inv_pos.mpr hη) (fun _ => (innerₛₗ ℝ _).convexOn hK) (L := fun t => ‖grad t (x t)‖)
    (fun t y _ => (inner_sub_right (𝕜 := ℝ) (grad t (x t)) (x t) y).symm ▸ real_inner_le_norm _ _)
    hu T
  refine (sum_le_sum fun t _ => ?_).trans (hb.trans ?_)
  · have := hsub t (x t) (lazyOGD_mem hne hc hK t) u hu
    rw [inner_sub_right] at this
    linarith
  · have h0 : 0 ≤ ‖x 0 - x₀‖ ^ 2 / (2 * η) := by positivity
    have e : ∑ t ∈ range T, ‖grad t (x t)‖ ^ 2 / (2 * η⁻¹) =
        η / 2 * ∑ t ∈ range T, ‖grad t (x t)‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by field_simp
    linarith

/-- **Tuned lazy projected online gradient descent**: if the gradients satisfy the subgradient
inequality `f t x + ⟪grad t x, y - x⟫ ≤ f t y` and have norm at most `G` on `K`, `‖u - x₀‖ ≤ D`
and `D, G > 0`, the constant step size `η = D / (G √T)` gives regret at most `G D √T` over
`T ≥ 1` rounds (compare the `2 G D √T` of [Hazan2022, §5.4.1], and `ogd_regret_le_fixed` for
the agile variant). -/
theorem lazyOGD_regret_le_fixed {f : ℕ → E → ℝ} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) {D G : ℝ} (hD0 : 0 < D) (hG0 : 0 < G) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    (hD : ‖u - x₀‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (f t (lazyOGD K (D / (G * √(T : ℝ))) grad x₀ t) - f t u) ≤
      G * D * √(T : ℝ) := by
  have hc0 : 0 < D / (G * √(T : ℝ)) :=
    div_pos hD0 (mul_pos hG0 (sqrt_pos.mpr (Nat.cast_pos.mpr hT)))
  refine (lazyOGD_regret_le (x₀ := x₀) hne hc hK hc0 hsub hu T).trans ?_
  exact Finset.fixed_step_sq_sum_le hD0 hG0 hT (by simpa using hD)
    (fun t _ => by simpa using hG t _ (lazyOGD_mem hne hc hK t))

end Euclidean

end Cslib.MachineLearning.OnlineLearning.OCO
