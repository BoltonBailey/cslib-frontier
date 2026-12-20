/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Optimization.FirstOrder.NesterovAGD
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked tests for first-order smooth convex optimization

External-`module` tests exercising positive, negative, and boundary behavior of
`CslibFrontier.Algorithms.Optimization.FirstOrder.SmoothConvex` and
`CslibFrontier.Algorithms.Optimization.FirstOrder.NesterovAGD`:

* calculus descent bridge (`isLSmoothOn_univ_of_hasGradientAt_lipschitzWith`) and strong convexity
  bridge (`StrongConvexOn.add_inner_add_le_of_hasGradientAt`) on `x ↦ x ^ 2`;
* convex-domain descent bridge (`isLSmoothOn_of_hasGradientWithinAt_lipschitzOnWith`) on
  `x ↦ x ^ 3 / 6` over `[0, 1]` (not globally smooth on `ℝ`);
* anisotropic 2D Euclidean quadratic `f(x₀, x₁) = (1 / 2) x₀² + 2 x₁²` (`μ = 1, L = 4, κ = 4,
  √κ = 2, β = 1 / 3`) comparing vanilla gradient descent (`(3 / 4)^T`), Nesterov AGD
  (`8 ‖x₀‖² / (T + 1)²`), polynomial-weight AGD (exact rational iterates), and strongly convex
  Nesterov AGD (`(1 / 2)^T` and 2-step `(1 / 3)^T`);
* negative and boundary checks: failure of `IsLSmoothOn` when `L` is too small, step-size
  overshoot `η = 2 > 2 / L` causing gradient descent to increase `f`, condition-number obstruction
  `μ ≤ L`, and `T = 0` boundaries.
-/

-- External test file uses file-local `private` helpers for concrete test witnesses.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Optimization.FirstOrder

open Set
open scoped RealInnerProductSpace
open Cslib.Algorithms.Optimization.FirstOrder

/-! ### 1D calculus bridges: global `x ↦ x ^ 2` and bounded-domain `x ↦ x ^ 3 / 6` -/

private theorem hasGradientAt_sq (x : ℝ) : HasGradientAt (fun t : ℝ => t ^ 2) (2 * x) x :=
  (by
    convert hasDerivAt_pow 2 x using 1
    norm_num : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x).hasGradientAt

private theorem lipschitzWith_two_mul : LipschitzWith 2 (fun x : ℝ => 2 * x) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, ← mul_sub, abs_mul, abs_of_pos two_pos]

/-- Global calculus descent lemma + `StrongConvexOn` bridge on `x ↦ x ^ 2` (`μ = L = 2`). -/
example :
    IsLSmoothOn Set.univ 2 (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * x) ∧
      (∀ x y : ℝ, x ^ 2 + ⟪2 * x, y - x⟫ + 2 / 2 * ‖y - x‖ ^ 2 ≤ y ^ 2) := by
  refine ⟨?_, ?_⟩
  · simpa only [NNReal.coe_ofNat] using
      isLSmoothOn_univ_of_hasGradientAt_lipschitzWith hasGradientAt_sq lipschitzWith_two_mul
  · intro x y
    have hsc : StrongConvexOn Set.univ 2 (fun t : ℝ => t ^ 2) := by
      have h := strongConvexOn_mul_norm_sq (F := ℝ) convex_univ 1
      simpa only [one_mul, mul_one, Real.norm_eq_abs, sq_abs] using h
    exact hsc.add_inner_add_le_of_hasGradientAt (mem_univ x) (mem_univ y) (hasGradientAt_sq x)

/-- Domain-restricted descent lemma on `x ↦ x ^ 3 / 6` over `[0, 1]` (smooth with `L = 1` on
`[0, 1]`, even though its second derivative `x` is unbounded on `ℝ`). -/
example :
    IsLSmoothOn (Icc (0 : ℝ) 1) 1 (fun x : ℝ => x ^ 3 / 6) (fun x : ℝ => x ^ 2 / 2) := by
  have hgrad : ∀ x ∈ Icc (0 : ℝ) 1,
      HasGradientWithinAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) (Icc (0 : ℝ) 1) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
      have h1 := (hasDerivAt_pow 3 x).mul_const (1 / 6 : ℝ)
      convert h1 using 1
      · funext t
        ring
      · ring
    exact hasGradientWithinAt_iff_hasFDerivWithinAt.mpr
      hd.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hlip : LipschitzOnWith 1 (fun x : ℝ => x ^ 2 / 2) (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hfac : a ^ 2 / 2 - b ^ 2 / 2 = ((a + b) / 2) * (a - b) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith [ha.1, hb.1])]
    nlinarith [ha.2, hb.2, abs_nonneg (a - b)]
  simpa only [NNReal.coe_one] using
    isLSmoothOn_of_hasGradientWithinAt_lipschitzOnWith (convex_Icc 0 1) hgrad hlip

/-! ### Anisotropic 2D Euclidean quadratic (`μ = 1, L = 4, κ = 4, √κ = 2, β = 1 / 3`) -/

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def quad2 (x : Vec2) : ℝ :=
  (1 / 2 : ℝ) * x 0 ^ 2 + 2 * x 1 ^ 2

private noncomputable def quad2Grad (x : Vec2) : Vec2 :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private noncomputable def quad2Start : Vec2 :=
  WithLp.toLp 2 ![2, 1]

private theorem quad2_inner_grad (x d : Vec2) :
    ⟪quad2Grad x, d⟫ = x 0 * d 0 + 4 * x 1 * d 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp only [quad2Grad, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem quad2_smooth : IsLSmoothOn Set.univ 4 quad2 quad2Grad := by
  intro x _ y _
  have hinner := quad2_inner_grad x (y - x)
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp only [PiLp.sub_apply] at hinner
  rw [hinner, hnorm]
  dsimp only [quad2]
  nlinarith [sq_nonneg (y 0 - x 0)]

private theorem quad2_strongConvex :
    ∀ x y : Vec2, quad2 x + ⟪quad2Grad x, y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 ≤ quad2 y := by
  intro x y
  have hinner := quad2_inner_grad x (y - x)
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp only [PiLp.sub_apply] at hinner
  rw [hinner, hnorm]
  dsimp only [quad2]
  nlinarith [sq_nonneg (y 1 - x 1)]

private theorem quad2_convex :
    ∀ x y : Vec2, quad2 x + ⟪quad2Grad x, y - x⟫ ≤ quad2 y := fun x y => by
  have h := quad2_strongConvex x y
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
  linarith

private theorem quad2_start_norm_sq : ‖quad2Start - 0‖ ^ 2 = 5 := by
  rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [quad2Start, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem quad2_start_val : quad2 quad2Start = 4 := by
  simp only [quad2, quad2Start, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem quad2_zero_val : quad2 0 = 0 := by
  simp [quad2]

private theorem quad2Grad_zero : quad2Grad 0 = 0 := by
  ext i
  fin_cases i <;> simp [quad2Grad]

/-- On `quad2` (`μ = 1, L = 4`), vanilla GD with `η = 1 / 4` satisfies both `O(1 / T)` (`10 / T`)
and `(3 / 4) ^ T * 4`, while Nesterov AGD satisfies `40 / (T + 1) ^ 2`, polynomial-weight AGD
satisfies `40 / (T * (T + 3))`, and strongly convex Nesterov AGD achieves `(1 / 2) ^ T * (13 / 2)`
and 2-step `(1 / 3) ^ T * (13 / 2)`. -/
example (T : ℕ) (hT : 0 < T) :
    quad2 (gdIterate quad2Grad (1 / 4) quad2Start T) ≤ 10 / (T : ℝ) ∧
      quad2 (gdIterate quad2Grad (1 / 4) quad2Start T) ≤ (3 / 4 : ℝ) ^ T * 4 ∧
      quad2 (nesterovAGD quad2Grad 4 quad2Start T) ≤ 40 / ((T : ℝ) + 1) ^ 2 ∧
      quad2 (nesterovPolyAGD quad2Grad 4 quad2Start T) ≤ 40 / ((T : ℝ) * ((T : ℝ) + 3)) ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 quad2Start T) ≤ (1 / 2 : ℝ) ^ T * (13 / 2) ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 quad2Start (2 * T)) ≤ (1 / 3 : ℝ) ^ T * (13 / 2) := by
  have hgd1 := gdIterate_convergence_inv_le (L := 4) (by norm_num) quad2_smooth quad2_convex
    quad2Start 0 hT
  have hgd2 := gdIterate_strongConvex_linear_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
    quad2_smooth quad2_strongConvex quad2Start 0 T
  have hnag := nesterovAGD_convergence_le (L := 4) (by norm_num) quad2_smooth quad2_convex
    quad2Start 0 hT
  have hpoly := nesterovPolyAGD_convergence_le (L := 4) (by norm_num) quad2_smooth quad2_convex
    quad2Start 0 hT
  have hsc1 := nesterovSCAGD_linear_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
    quad2_smooth quad2_strongConvex quad2Start 0 T
  have hsc2 := nesterovSCAGD_two_step_kappa_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
    quad2_smooth quad2_strongConvex quad2Start 0 T
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_four : Real.sqrt (4 / 1 : ℝ) = 2 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [quad2_zero_val, quad2_start_norm_sq, sub_zero] at hgd1 hnag hpoly
  rw [quad2_zero_val, quad2_start_val, sub_zero] at hgd2
  rw [quad2_zero_val, quad2_start_val, quad2_start_norm_sq, sub_zero, hsqrt_quarter] at hsc1
  rw [quad2_zero_val, quad2_start_val, quad2_start_norm_sq, sub_zero, hsqrt_four] at hsc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hgd1.trans_eq ?_
    ring
  · refine hgd2.trans_eq ?_
    ring
  · refine hnag.trans_eq ?_
    ring
  · refine hpoly.trans_eq ?_
    ring
  · refine hsc1.trans_eq ?_
    ring
  · refine hsc2.trans_eq ?_
    ring

/-- Exact `β = 1 / 3` momentum check for strongly convex Nesterov AGD on `quad2` (`μ = 1, L = 4`),
plus stationary-point bound `((4 + 1) / 2) * (1 / 2) ^ k * 5 = (25 / 2) * (1 / 2) ^ k`. -/
example (k : ℕ) :
    nesterovSCAGDQuery quad2Grad 1 4 quad2Start (k + 1) =
        nesterovSCAGD quad2Grad 1 4 quad2Start (k + 1) +
          (1 / 3 : ℝ) •
            (nesterovSCAGD quad2Grad 1 4 quad2Start (k + 1) -
              nesterovSCAGD quad2Grad 1 4 quad2Start k) ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 quad2Start k) ≤ (25 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hmom := (nesterovSCAGD_momentum_eq quad2Grad (μ := 1) (L := 4)
    (by norm_num) (by norm_num) quad2Start k).2
  have hdist := nesterovSCAGD_linear_rate_of_grad_eq_zero (μ := 1) (L := 4)
    (by norm_num) (by norm_num) quad2_smooth quad2_strongConvex quad2Start quad2Grad_zero k
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_four : Real.sqrt (4 / 1 : ℝ) = 2 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_four] at hmom
  rw [quad2_zero_val, quad2_start_norm_sq, sub_zero, hsqrt_quarter] at hdist
  refine ⟨?_, ?_⟩
  · convert hmom using 2
    norm_num
  · linarith

/-- Exact rational evaluation of `nesterovPolyAGD` after `T = 1` step on `quad2`:
starting from `(2, 1)` with `L = 4`, step `0` has `y₀ = (2, 1)`, `∇f(y₀) = (2, 4)`, so
`x₁ = (2, 1) - (1 / 4) • (2, 4) = (3 / 2, 0)` with `f(x₁) = 9 / 8 < 4 = f(x₀)`. -/
example :
    nesterovPolyAGD quad2Grad 4 quad2Start 1 = WithLp.toLp 2 ![3 / 2, 0] ∧
      quad2 (nesterovPolyAGD quad2Grad 4 quad2Start 1) = 9 / 8 := by
  have hx1 : nesterovPolyAGD quad2Grad 4 quad2Start 1 = WithLp.toLp 2 ![3 / 2, 0] := by
    ext i
    simp only [nesterovPolyAGD, agdState_succ, agdStep_x, agdCoupling, agdWeightSum_zero,
      agdWeightSum_succ, agdState_zero_x, agdState_zero_z, nesterovPolyWeight]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, quad2Start, quad2Grad, Matrix.cons_val_zero]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, quad2Start, quad2Grad, Matrix.cons_val_one]
      norm_num
  refine ⟨hx1, ?_⟩
  rw [hx1]
  simp only [quad2, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### Negative and boundary witnesses -/

/-- `f(x) = 2 * x ^ 2` fails `IsLSmoothOn Set.univ 1 f (fun x => 4 * x)` (its true smoothness
constant is `4`). -/
example : ¬ IsLSmoothOn Set.univ 1 (fun x : ℝ => 2 * x ^ 2) (fun x : ℝ => 4 * x) := by
  intro h
  have h01 := h 0 (mem_univ 0) 1 (mem_univ 1)
  norm_num at h01

/-- Step-size overshoot boundary: for `f(x) = x ^ 2` (`L = 2`), step size `η = 2 > 2 / L` increases
the objective (`f (x₁) = 9 > 1 = f (x₀)`), showing the `L * η ≤ 2` guard in `gdIterate_step_le`
is necessary. -/
example :
    (gdIterate (fun x : ℝ => 2 * x) 2 (1 : ℝ) 1) ^ 2 = 9 ∧
      (1 : ℝ) ^ 2 < (gdIterate (fun x : ℝ => 2 * x) 2 (1 : ℝ) 1) ^ 2 := by
  have h1 : gdIterate (fun x : ℝ => 2 * x) 2 (1 : ℝ) 1 = -3 := by
    simp only [gdIterate_succ, gdIterate_zero, smul_eq_mul]
    norm_num
  rw [h1]
  norm_num

/-- Condition-number obstruction: no function on `ℝ` can be simultaneously `4`-strongly convex
and `1`-smooth (`mu_le_L_of_strongConvex_isLSmooth`). -/
example (f grad : ℝ → ℝ)
    (hsc : ∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + 4 / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsm : IsLSmoothOn Set.univ 1 f grad) : False := by
  have hle := mu_le_L_of_strongConvex_isLSmooth (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_ne_one (hsc 0 1) hsm
  norm_num at hle

/-- Co-coercivity, `L = 0` Lipschitz-gradient converse (`norm_grad_sub_le` on the non-constant
affine function `x ↦ 3 * x + 1`), PL inequality, and comparator-unrestricted
`nesterovSCAGD_exp_rate` concrete checks. -/
example :
    1 / 4 * ‖quad2Grad quad2Start - quad2Grad 0‖ ^ 2 ≤
        ⟪quad2Grad quad2Start - quad2Grad 0, quad2Start - 0⟫ ∧
      quad2 quad2Start - quad2 0 ≤ 1 / (2 * 1) * ‖quad2Grad quad2Start‖ ^ 2 ∧
      ‖(3 : ℝ) - 3‖ ≤ (0 : ℝ) * ‖(1 : ℝ) - 0‖ ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 0 1) - quad2 quad2Start ≤
        Real.exp (-Real.sqrt (1 / 4 : ℝ) * 1) *
          (quad2 0 - quad2 quad2Start + 1 / 2 * ‖(0 : Vec2) - quad2Start‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact quad2_smooth.cocoercive_inner_le (by norm_num) quad2_convex quad2Start 0
  · exact pl_ineq_of_strongConvex (by norm_num) (quad2_strongConvex quad2Start 0)
  · exact IsLSmoothOn.norm_grad_sub_le (L := 0) (f := fun x : ℝ => 3 * x + 1)
      (grad := fun _ => (3 : ℝ))
      (fun x _ y _ => by
        simp only [RCLike.inner_apply, conj_trivial]
        linarith)
      (fun a b => by
        simp only [RCLike.inner_apply, conj_trivial]
        linarith) 1 0
  · simpa only [Nat.cast_one] using
      nesterovSCAGD_exp_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
        quad2_smooth quad2_strongConvex 0 quad2Start 1

end CslibFrontierTests.Algorithms.Optimization.FirstOrder
