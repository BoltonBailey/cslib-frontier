/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.MachineLearning.OnlineLearning.EntropicFTRL
import CslibFrontier.MachineLearning.OnlineLearning.FTRL
import CslibFrontier.MachineLearning.OnlineLearning.OnlineNewtonStep
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.privateModule false

/-!
# Checked tests for time-varying FTRL, entropic FTRL (Hedge), and Online Newton Step

Ordinary-import client checks (no `import all`, no `native_decide`) exercising:

1. **Time-varying FTRL & local-norm stability (`FTRL`)**: existence on `[-1, 1]`, anytime
   `2 √T` regret with `η t = 1 / √(t + 1)`, local-norm stability with a time-varying scaled norm,
   and a negative check showing a constant sequence fails `IsTimeVaryingFTRL`.
2. **Entropic FTRL & Hedge recovery (`EntropicFTRL`)**: concrete `negEntropy` values on `Fin 2`,
   non-membership check for `simplex (Fin 2)`, exact `isFTRL_hedge_iff` equivalence at `n = 2`,
   round-0 uniform weights, `hedge_regret_le_sqrt_two` / `hedge_regret_le_sqrt_two_expert`
   (`√(2 T ln 2)`), and anytime `entropicFTRL_regret_le_anytime` (`2 √(T ln 2)`).
3. **Online Newton Step & exp-concavity (`OnlineNewtonStep`)**: `IsExpConcaveOn` witness for
   squared loss `(x - c) ^ 2` on `[-1, 1]` and `‖x - c‖ ^ 2` on the closed unit ball in
   `EuclideanSpace ℝ (Fin 2)`, negative exp-concavity check for `-x ^ 2`, anisotropic diagonal
   Mahalanobis projection check, and a full non-vacuous instantiation of `ons_regret_le_log`
   (`5 (1 / α + G D) d log (T + 1)`) on `EuclideanSpace ℝ (Fin 2)` with squared losses.
-/

namespace CslibFrontierTests.OnlineConvexOptimization

open Finset Matrix Real Set Cslib.MachineLearning.OnlineLearning.OCO
open Cslib.MachineLearning.OnlineLearning.Experts
open Cslib.ForMathlib (StrongConvexOnWrt strongConvexOn_iff_wrt_norm strongConvexOn_mul_norm_sub_sq)
open scoped RealInnerProductSpace

/-! ### 1. Time-varying FTRL and local-norm stability -/

private abbrev I : Set ℝ := Icc (-1) 1

private theorem strongConvexOnWrt_half_sq :
    StrongConvexOnWrt I norm 1 (fun y : ℝ => y ^ 2 / 2) := by
  have h : StrongConvexOn I 1 (fun y : ℝ => y ^ 2 / 2) := by
    convert strongConvexOn_mul_norm_sub_sq (convex_Icc (-1 : ℝ) 1) 1 (0 : ℝ) using 1
    funext y
    rw [sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  exact strongConvexOn_iff_wrt_norm.mp h

/-- Anytime `O(√T)` time-varying FTRL witness on `[-1, 1]` with `R y = y ^ 2 / 2` and losses
`y ↦ y`: existence and regret at most `2 √T` for every `T : ℕ` against every `u ∈ [-1, 1]`. -/
example :
    ∃ x : ℕ → ℝ,
      IsTimeVaryingFTRL I (fun t y => y ^ 2 / 2 / ((1 * √1 / 1) / √((t : ℝ) + 1)))
        (fun _ y => y) x ∧
      ∀ T : ℕ, ∀ u ∈ I, ∑ t ∈ range T, (x t - u) ≤ 2 * 1 * 1 * √((T : ℝ) / 1) := by
  obtain ⟨x, hx⟩ := exists_isTimeVaryingFTRL (K := I)
    (ψ := fun t y => y ^ 2 / 2 / ((1 * √1 / 1) / √((t : ℝ) + 1)))
    (ℓ := fun _ y => y) isCompact_Icc ⟨0, by norm_num⟩
    (fun _ => by fun_prop) (fun _ => by fun_prop)
  refine ⟨x, hx, fun T u hu => ?_⟩
  exact hx.regret_le_sqrt_anytime_optimal one_pos one_pos one_pos strongConvexOnWrt_half_sq
    (fun y hy z _ => by nlinarith [hy.1, hy.2, sq_nonneg z])
    (fun _ _ => convexOn_id (convex_Icc (-1) 1))
    (fun t _ y _ => by simp only [one_mul]; exact le_norm_self _) hu

/-- Negative check: staying at `0` is not a time-varying FTRL run for `ψ t y = (t + 1) * y ^ 2 / 2`
and linear losses `ℓ t y = y`. -/
example :
    ¬ IsTimeVaryingFTRL I (fun t y => ((t : ℝ) + 1) * (y ^ 2 / 2)) (fun _ y => y)
      (fun _ => 0) := fun h => by
  have h1 := h.objective_le 1 (u := -1 / 2) (by norm_num)
  simp only [timeVaryingFtrlObjective_def, range_one, sum_singleton] at h1
  norm_num at h1

/-- Local-norm stability witness with a time-varying scaled local norm `N t v = √(t + 1) * |v|`:
`ψ t y = (t + 1) * y ^ 2 / 2` is `1`-strongly convex w.r.t. `N t` and nondecreasing on `[-1, 1]`. -/
example (T : ℕ) :
    ∃ x : ℕ → ℝ, ∀ u ∈ I,
      ∑ t ∈ range T, (x t - u) ≤
        ((T : ℝ) + 1) * (u ^ 2 / 2) - ((0 : ℕ) + 1 : ℝ) * (x 0 ^ 2 / 2) +
          ∑ t ∈ range T, (1 / √((t : ℝ) + 1)) ^ 2 / (2 * 1) := by
  set ψ : ℕ → ℝ → ℝ := fun t y => ((t : ℝ) + 1) * (y ^ 2 / 2)
  set N : ℕ → ℝ → ℝ := fun t v => √((t : ℝ) + 1) * |v|
  obtain ⟨x, hx⟩ := exists_isTimeVaryingFTRL (K := I) (ψ := ψ) (ℓ := fun _ y => y)
    isCompact_Icc ⟨0, by norm_num⟩ (fun _ => by fun_prop) (fun _ => by fun_prop)
  have hsc (t : ℕ) : StrongConvexOnWrt I (N t) 1 (ψ t) := by
    have hbase := strongConvexOnWrt_half_sq.smul (c := (t : ℝ) + 1) (by positivity)
    refine ⟨hbase.1, fun a ha b hb p q hp hq hpq => ?_⟩
    have h := hbase.2 ha hb hp hq hpq
    have hN : N t (a - b) ^ 2 = ((t : ℝ) + 1) * ‖a - b‖ ^ 2 := by
      simp only [N, mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1), Real.norm_eq_abs]
    rw [hN]
    simpa only [ψ] using h.trans_eq (by ring)
  refine ⟨x, fun u hu => ?_⟩
  exact hx.regret_le_of_strongConvexOnWrt (N := N) (μ := fun _ => 1)
    (L := fun t => 1 / √((t : ℝ) + 1))
    (fun t _ y _ => by
      dsimp only [ψ]
      push_cast
      nlinarith [sq_nonneg y])
    (fun t _ => hsc t) (fun _ _ => one_pos)
    (fun _ _ => convexOn_id (convex_Icc (-1) 1))
    (fun t _ y _ => by
      have hpos : 0 < √((t : ℝ) + 1) := sqrt_pos.mpr (by positivity)
      simp only [N]
      rw [one_div, inv_mul_cancel_left₀ hpos.ne']
      exact le_abs_self _)
    hu

/-! ### 2. Entropic FTRL and Hedge recovery on `Fin 2` -/

/-- `negEntropy` vanishes on a vertex of `simplex (Fin 2)`. -/
example : negEntropy (Pi.single (0 : Fin 2) (1 : ℝ)) = 0 := by
  simp [negEntropy_def, Fin.sum_univ_two]

/-- `negEntropy` of the uniform distribution on `Fin 2` equals `-Real.log 2`. -/
example : negEntropy (fun _ : Fin 2 => (1 / 2 : ℝ)) = -Real.log 2 := by
  simp only [negEntropy_def, Fin.sum_univ_two, one_div, Real.log_inv]
  ring

/-- Negative check: the all-ones vector is not in `simplex (Fin 2)`. -/
example : (fun _ : Fin 2 => (1 : ℝ)) ∉ simplex (Fin 2) := fun h => by
  have hsum := h.2
  simp only [Fin.sum_univ_two] at hsum
  norm_num at hsum

/-- Concrete round-0 check: entropic FTRL on `Fin 2` starts at the uniform distribution `(1/2, 1/2)`
for any learning-rate schedule `η` and agrees uniquely with Hedge for constant `η`. -/
example (η : ℕ → ℝ) (loss : ℕ → Fin 2 → ℝ) (i : Fin 2) :
    entropicFTRLProb η loss 0 i = 1 / 2 := by
  simp [entropicFTRLProb_def]

example (loss : ℕ → Fin 2 → ℝ) (i : Fin 2) :
    prob (hedgeFactor 1) loss 0 i = 1 / 2 := by
  simp [prob, potential, weight]

example (loss : ℕ → Fin 2 → ℝ) :
    IsFTRL (simplex (Fin 2)) (fun p => negEntropy p / 1)
      (fun t p => ∑ i, p i * loss t i) (prob (hedgeFactor 1) loss) :=
  (isFTRL_hedge_iff one_pos loss _).mpr rfl

/-- Exact `√(2 T ln 2)` Hedge regret bound on `Fin 2` against every expert (no `T ≥ ln 2` side
condition required). -/
example (loss : ℕ → Fin 2 → ℝ) {T : ℕ} (hT : 0 < T) (hloss : ∀ t < T, ∀ i, |loss t i| ≤ 1)
    (j : Fin 2) :
    ∑ t ∈ range T,
        ∑ i, prob (hedgeFactor √(2 * Real.log 2 / T)) loss t i * loss t i ≤
      ∑ t ∈ range T, loss t j + √(2 * (T : ℝ) * Real.log 2) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    hedge_regret_le_sqrt_two_expert (ι := Fin 2) (by decide) hT hloss j

/-- Anytime `2 √(T ln 2)` entropic FTRL regret bound on `Fin 2`. -/
example (loss : ℕ → Fin 2 → ℝ) (T : ℕ) (hloss : ∀ t < T, ∀ i, |loss t i| ≤ 1)
    {u : Fin 2 → ℝ} (hu : u ∈ simplex (Fin 2)) :
    ∑ t ∈ range T,
        (∑ i, entropicFTRLProb (fun t => √(Real.log 2 / ((t : ℝ) + 1))) loss t i * loss t i -
          ∑ i, u i * loss t i) ≤
      2 * √((T : ℝ) * Real.log 2) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    entropicFTRL_regret_le_anytime (ι := Fin 2) (by decide) hloss hu

/-! ### 3. Exp-concavity, Mahalanobis projection, and Online Newton Step -/

/-- Squared loss `(x - c) ^ 2` is `1 / (2 * B ^ 2)`-exp-concave on `[c - B, c + B] ⊆ ℝ`. -/
example (c : ℝ) : IsExpConcaveOn (Icc (c - 1) (c + 1)) (1 / 2) (fun x : ℝ => (x - c) ^ 2) := by
  have h := isExpConcaveOn_sq_norm_sub (K := Icc (c - 1) (c + 1)) (convex_Icc _ _) c one_pos
    (fun x hx => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
  simpa only [one_pow, mul_one, Real.norm_eq_abs, sq_abs] using h

/-- Negative check: `x ^ 2` is convex on `[0, 2]` yet not `1`-exp-concave (since `exp (-1) < 1/2`,
exercising the curvature threshold `α ≤ 1 / (2 B ^ 2)`). -/
example : ¬ IsExpConcaveOn (Set.Icc (0 : ℝ) 2) 1 (fun x : ℝ => x ^ 2) := fun h => by
  have hconc := h.2.2 (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, neg_mul, one_mul] at hconc
  norm_num at hconc
  have hlt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_lt_exp one_ne_zero]
  linarith [Real.exp_pos (-4)]

/-- Anisotropic diagonal Mahalanobis projection check on `EuclideanSpace ℝ (Fin 2)`: with
`A = diagonal ![1, 4]` and the closed unit ball, `mahalanobisProj` lands in the ball, uniquely
minimizes `mahalanobisSq A (z - y)`, satisfies the generalized Pythagorean inequality, and
satisfies the adaptive OMD optimality condition `isAdaptiveOMDStep_mahalanobisProj`. -/
example (y u g : EuclideanSpace ℝ (Fin 2))
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let p := mahalanobisProj (Metric.closedBall 0 1) A y
    p ∈ Metric.closedBall 0 1 ∧
      IsMinOn (fun z => mahalanobisSq A (z - y)) (Metric.closedBall 0 1) p ∧
      mahalanobisSq A (p - u) ≤ mahalanobisSq A (y - u) ∧
      IsAdaptiveOMDStep (Metric.closedBall 0 1) (fun z => (1 : ℝ) • A.toEuclideanLin z) g u
        (mahalanobisProj (Metric.closedBall 0 1) A (u - (1 / (1 : ℝ)) • A⁻¹.toEuclideanLin g)) := by
  intro A p
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcl : IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.isClosed_closedBall
  have hcvx : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    convex_closedBall 0 1
  exact ⟨mahalanobisProj_mem hne hcl hcvx hA y,
    mahalanobisProj_isMinOn hne hcl hcvx hA y,
    mahalanobisProj_pythagorean hcl hcvx hA y hu,
    isAdaptiveOMDStep_mahalanobisProj hne hcl hcvx hA one_pos g u⟩

/-- Non-vacuous instantiation of `ons_regret_le_log`: squared losses `f t x = ‖x - c t‖ ^ 2` with
`‖c t‖ ≤ 1` on the closed unit ball `K = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` (`D = 2`,
`G = 4`, `α = 1 / 8`), giving logarithmic regret at most
`5 * (8 + 8) * 2 * Real.log (T + 1) = 160 * Real.log (T + 1)` for every `T : ℕ`. -/
example (c : ℕ → EuclideanSpace ℝ (Fin 2)) (hc : ∀ t, ‖c t‖ ≤ 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (T : ℕ) :
    let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x => ‖x - c t‖ ^ 2
    let grad : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x => (2 : ℝ) • (x - c t)
    let β := (1 / 2 : ℝ) * min (1 / (4 * 4 * 2)) (1 / 8)
    let ε := 1 / (β ^ 2 * 2 ^ 2)
    ∑ t ∈ range T, (f t (ons K grad β ε 0 t) - f t u) ≤
      5 * (1 / (1 / 8 : ℝ) + 4 * 2) * (2 : ℝ) * Real.log ((T : ℝ) + 1) := by
  intro K f grad β ε
  have hcl : IsClosed K := Metric.isClosed_closedBall
  have hcvx : Convex ℝ K := convex_closedBall 0 1
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 := fun x hx y hy => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  have hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ 4 := fun t x hx => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [grad]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hxc : ‖x - c t‖ ≤ 2 := (norm_sub_le x (c t)).trans (by linarith [hc t])
    linarith
  have hEC : ∀ t, IsExpConcaveOn K (1 / 8) (f t) := fun t => by
    have h := isExpConcaveOn_sq_norm_sub hcvx (c t) (B := 2) two_pos fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact (norm_sub_le x (c t)).trans (by linarith [hc t])
    simpa only [show (1 : ℝ) / (2 * 2 ^ 2) = 1 / 8 by norm_num] using h
  have hgrad : ∀ t, ∀ x ∈ K, HasGradientWithinAt (f t) (grad t x) K x := fun t x _ => by
    have hfd_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y - c t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const (c t)
    have hfd_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • (x - c t)))
        (x - c t) := by
      have h := (hasStrictFDerivAt_norm_sq (x - c t)).hasFDerivAt
      convert h using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
        smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have hcomp := hfd_sq.comp x hfd_sub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hasGradientWithinAt_iff_hasFDerivWithinAt.mpr hcomp.hasFDerivWithinAt
  exact ons_regret_le_log hcl two_pos (by norm_num)
    hD hG hEC hgrad (Metric.mem_closedBall_self zero_le_one) hu T

end CslibFrontierTests.OnlineConvexOptimization
