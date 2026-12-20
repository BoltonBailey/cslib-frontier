/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online gradient descent

In *online convex optimization* [Zinkevich2003, Hazan2022] a learner repeatedly plays a point
`x t` of a convex set `K` in a real inner product space, after which an adversary reveals a convex
loss `f t : E → ℝ`. The regret against a comparator `u ∈ K` after `T` rounds is
`∑ t < T, (f t (x t) - f t u)`. *Online gradient descent* (`ogd`) [Hazan2022, Algorithm 8] (the
*greedy projection* algorithm of [Zinkevich2003, Algorithm 1]) steps against a subgradient and
projects back onto `K`:

  `x 0 = x₀`, `x (t + 1) = Π_K (x t - η t • grad t (x t))`.

Rounds are indexed from `0`, so the step size `η t` here is the source's `η_{t+1}`. The
subgradient oracle `grad : ℕ → E → E` is an arbitrary function of the round and the query point,
and the losses `f t` are arbitrary. Since OGD is deterministic, an adversary that adapts to the
learner's past points selects nothing it could not have fixed in advance, so these bounds cover
adaptive adversaries. Every bound holds for each comparator `u ∈ K`; taking the maximum over
`u` gives the regret `Regret_T` of [Hazan2022, §3.1].

The projection is any map `proj` satisfying the Pythagorean inequality
`‖proj y - z‖ ≤ ‖y - z‖` for `z ∈ K` and landing in `K` (`IsPythagoreanProjection`). The metric
projection onto a nonempty complete convex set is one
(`isPythagoreanProjection_metricProjection`, [Hazan2022, Theorem 2.1]). Every Pythagorean
projection step satisfies the Euclidean Bregman descent inequality (`projected_step_bregman_le`),
so all static, horizon-independent, and strongly convex logarithmic regret bounds below are
derived from the master adaptive OMD telescoping theorems in
`CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent`. The losses enter through
the subgradient inequality `f t x + ⟪grad t x, y - x⟫ ≤ f t y` for `x y ∈ K`, the definition of
convexity with subgradients in [Hazan2022, §2.1]. For differentiable convex losses with
gradients it follows from `ConvexOn.add_inner_le_of_hasGradientAt`. The strongly convex form
`f t x + ⟪grad t x, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ f t y` follows likewise from
`StrongConvexOn.add_inner_add_le_of_hasGradientAt` (or the `HasGradientWithinAt` variants,
which allow boundary points). `D` bounds the diameter of `K` and `G` the subgradient norms on
`K`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.IsPythagoreanProjection`: maps into `K` satisfying
  the Pythagorean inequality.
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd`: the iterates of online gradient descent.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.projected_step_bregman_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ogd_step_bregman_le`: Euclidean Bregman descent
  bridges for Pythagorean projection and `ogd` steps (including zero-weight skip rounds).
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd_sum_inner_le`: for nonincreasing positive step
  sizes, `∑ t ≤ T, ⟪grad t (x t), x t - u⟫ ≤ D ^ 2 / (2 η T) + ∑ t ≤ T, η t ‖grad t (x t)‖ ^ 2 / 2`.
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd_sum_inner_le_of_const`: for a constant step size
  `c`, the same with `‖x₀ - u‖ ^ 2 / (2 c)` in place of `D ^ 2 / (2 η T)`.
* `Cslib.MachineLearning.OnlineLearning.OCO.norm_ogd_sub_le`: `‖x t - x₀‖ ≤ G * ∑ s < t, η s`.
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd_regret_le_three_halves`: with step sizes
  `D / (G √(t + 1))`, regret at most `3 / 2 * G * D * √T` [Hazan2022, Theorem 3.1].
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd_regret_le_zinkevich`: with step sizes
  `1 / √(t + 1)`, regret at most `D ^ 2 √T / 2 + (√T - 1 / 2) G ^ 2` [Zinkevich2003, Theorem 1].
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd_regret_le_fixed`: with the constant step size
  `D / (G √T)` for a known horizon `T`, regret at most `G * D * √T`.
  `Cslib.MachineLearning.OnlineLearning.OCO.ogd_regret_le_fixed_of_norm_sub_le` needs only
  `‖x₀ - u‖ ≤ B` instead of a diameter bound, and gives `G * B * √T` with step size `B / (G √T)`.
* `Cslib.MachineLearning.OnlineLearning.OCO.ogd_regret_le_log`: for `α`-strongly convex losses
  and step sizes `1 / (α (t + 1))`, regret at most `G ^ 2 / (2 α) * (1 + log T)`
  [Hazan2022, Theorem 3.3].
* `Cslib.MachineLearning.OnlineLearning.OCO.norm_sub_le_of_strongConvex`: the strongly convex
  hypotheses force `diam K ≤ 2 G / α`.

## References

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022]
* [M. Zinkevich, *Online Convex Programming and Generalized Infinitesimal Gradient
  Ascent*][Zinkevich2003]
-/

public section

open Finset Real
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `proj` maps into `K` and satisfies the Pythagorean inequality `‖proj y - z‖ ≤ ‖y - z‖` for
every `z ∈ K`, the only properties of the projection used by online gradient descent. -/
structure IsPythagoreanProjection (K : Set E) (proj : E → E) : Prop where
  mem : ∀ y, proj y ∈ K
  norm_sub_le : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖

/-- The metric projection onto a nonempty complete convex set satisfies the Pythagorean inequality
[Hazan2022, Theorem 2.1]. -/
theorem isPythagoreanProjection_metricProjection {K : Set E} (hne : K.Nonempty)
    (hc : IsComplete K) (hK : Convex ℝ K) : IsPythagoreanProjection K (metricProjection K) :=
  ⟨metricProjection_mem hne hc hK, fun y _ hz => norm_metricProjection_sub_le hc hK y hz⟩

omit [InnerProductSpace ℝ E] in
/-- Unconstrained gradient descent: the identity is a Pythagorean projection onto the whole
space. Since `Set.univ` has no finite diameter (unless `E` is trivial), and the strongly convex
hypotheses force a finite diameter (`norm_sub_le_of_strongConvex`), the bounds that apply to it
nontrivially are those that use only `‖x₀ - u‖`: `ogd_two_mul_inner_le`,
`ogd_sum_inner_le_of_const` and `ogd_regret_le_fixed_of_norm_sub_le`. -/
theorem isPythagoreanProjection_id : IsPythagoreanProjection (Set.univ : Set E) id :=
  ⟨fun _ => Set.mem_univ _, fun _ _ _ => le_rfl⟩

/-- The iterates of online gradient descent [Hazan2022, Algorithm 8] with projection `proj`, step
sizes `η`, subgradient oracle `grad` and starting point `x₀`:
`x (t + 1) = proj (x t - η t • grad t (x t))`. -/
noncomputable def ogd (proj : E → E) (η : ℕ → ℝ) (grad : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => proj (ogd proj η grad x₀ t - η t • grad t (ogd proj η grad x₀ t))

variable {K : Set E} {proj : E → E} {η : ℕ → ℝ} {grad : ℕ → E → E} {x₀ : E}

@[simp] theorem ogd_zero : ogd proj η grad x₀ 0 = x₀ := by rfl

theorem ogd_succ (t : ℕ) :
    ogd proj η grad x₀ (t + 1) =
      proj (ogd proj η grad x₀ t - η t • grad t (ogd proj η grad x₀ t)) := by rfl

theorem ogd_mem (hP : IsPythagoreanProjection K proj) (hx₀ : x₀ ∈ K) (t : ℕ) :
    ogd proj η grad x₀ t ∈ K :=
  match t with
  | 0 => hx₀
  | _ + 1 => hP.mem _

/-- Each step of online gradient descent moves at most `η t * G` when the subgradients on `K` have
norm at most `G`, so `‖x t - x₀‖ ≤ G * ∑ s < t, η s`. -/
theorem norm_ogd_sub_le (hP : IsPythagoreanProjection K proj) (hx₀ : x₀ ∈ K) {G : ℝ}
    (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G) (hη : ∀ t, 0 ≤ η t) (t : ℕ) :
    ‖ogd proj η grad x₀ t - x₀‖ ≤ G * ∑ s ∈ range t, η s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ogd_succ, sum_range_succ, mul_add]
    set x := ogd proj η grad x₀ t
    have h1 := norm_sub_le_norm_sub_add_norm_sub (proj (x - η t • grad t x)) x x₀
    have h2 := hP.norm_sub_le (x - η t • grad t x) x (ogd_mem hP hx₀ t)
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη t)] at h2
    linarith [mul_le_mul_of_nonneg_right (hG t x (ogd_mem hP hx₀ t)) (hη t)]

/-- A Pythagorean projection step `x' = proj (x - (1 / w) • g)` (`w ≥ 0`, with `g = 0` when
`w = 0`) satisfies the Euclidean Bregman descent inequality for the scaled generator
`ψ z = w * (‖z‖ ^ 2 / 2)`. -/
theorem projected_step_bregman_le (hP : IsPythagoreanProjection K proj)
    {x g u : E} (hu : u ∈ K) {w : ℝ} (hw : 0 ≤ w) (h0 : w = 0 → g = 0) :
    ⟪g, x - u⟫ ≤
      bregmanDiv (fun z => w * (‖z‖ ^ 2 / 2)) (fun z => w • z) u x -
        bregmanDiv (fun z => w * (‖z‖ ^ 2 / 2)) (fun z => w • z) u
          (proj (x - (1 / w) • g)) +
        (1 / 2) * (‖g‖ ^ 2 / w) := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp [h0 rfl, bregmanDiv]
  · have hproj := pow_le_pow_left₀ (norm_nonneg _) (hP.norm_sub_le (x - (1 / w) • g) u hu) 2
    rw [sub_right_comm, norm_sub_sq_real (x - u), norm_smul, real_inner_smul_right, real_inner_comm,
      Real.norm_of_nonneg (div_nonneg zero_le_one hw_pos.le)] at hproj
    have hmul := mul_le_mul_of_nonneg_left hproj (div_nonneg hw_pos.le zero_le_two)
    simp only [bregmanDiv_smul_sq_norm_half, norm_sub_rev u]
    have hsimp : w / 2 * (‖x - u‖ ^ 2 - 2 * (1 / w * ⟪g, x - u⟫) + (1 / w * ‖g‖) ^ 2) =
        w * (‖x - u‖ ^ 2 / 2) - ⟪g, x - u⟫ + (1 / 2) * (‖g‖ ^ 2 / w) := by
      field_simp [hw_pos.ne']
    linarith

/-- One projected gradient step decreases the squared distance to a feasible comparator,
up to the inner-product loss and the squared step length. -/
theorem projected_step_two_mul_inner_le (hP : IsPythagoreanProjection K proj)
    {x g u : E} (hu : u ∈ K) {c : ℝ} (hc : 0 < c) :
    2 * ⟪g, x - u⟫ ≤ (‖x - u‖ ^ 2 - ‖proj (x - c • g) - u‖ ^ 2) / c + c * ‖g‖ ^ 2 := by
  have h := projected_step_bregman_le hP (x := x) (g := g) hu
    (w := 1 / c) (by positivity) (fun h0 => absurd h0 (by positivity))
  simp only [one_div_one_div, bregmanDiv_smul_sq_norm_half, norm_sub_rev u] at h
  linarith [show 2 * (1 / c * (‖x - u‖ ^ 2 / 2) - 1 / c * (‖proj (x - c • g) - u‖ ^ 2 / 2) +
    (1 / 2) * (‖g‖ ^ 2 / (1 / c))) =
    (‖x - u‖ ^ 2 - ‖proj (x - c • g) - u‖ ^ 2) / c + c * ‖g‖ ^ 2 by field_simp]

/-- One step of `ogd` satisfies the scaled Euclidean Bregman descent inequality for
`ψ z = (1 / η t) * (‖z‖ ^ 2 / 2)`. -/
theorem ogd_step_bregman_le (hP : IsPythagoreanProjection K proj) {u : E} (hu : u ∈ K) (t : ℕ)
    (hη : 0 < η t) :
    ⟪grad t (ogd proj η grad x₀ t), ogd proj η grad x₀ t - u⟫ ≤
      bregmanDiv (fun z => (1 / η t) * (‖z‖ ^ 2 / 2)) (fun z => (1 / η t) • z) u
          (ogd proj η grad x₀ t) -
        bregmanDiv (fun z => (1 / η t) * (‖z‖ ^ 2 / 2)) (fun z => (1 / η t) • z) u
          (ogd proj η grad x₀ (t + 1)) +
        η t * ‖grad t (ogd proj η grad x₀ t)‖ ^ 2 / 2 := by
  have hst := projected_step_bregman_le hP (x := ogd proj η grad x₀ t)
    (g := grad t (ogd proj η grad x₀ t)) hu (w := 1 / η t) (by positivity)
    (fun h0 => absurd h0 (by positivity))
  rw [one_div_one_div, ← ogd_succ (proj := proj) (η := η) (grad := grad) (x₀ := x₀) t] at hst
  exact hst.trans_eq (by field_simp)

/-- One step of online gradient descent against a comparator `u ∈ K`:
`2 ⟪g, x t - u⟫ ≤ (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / η t + η t ‖g‖ ^ 2` with
`g = grad t (x t)` [Hazan2022, proof of Theorem 3.1]. -/
theorem ogd_two_mul_inner_le (hP : IsPythagoreanProjection K proj) {u : E} (hu : u ∈ K) (t : ℕ)
    (hη : 0 < η t) :
    2 * ⟪grad t (ogd proj η grad x₀ t), ogd proj η grad x₀ t - u⟫ ≤
      (‖ogd proj η grad x₀ t - u‖ ^ 2 - ‖ogd proj η grad x₀ (t + 1) - u‖ ^ 2) / η t +
        η t * ‖grad t (ogd proj η grad x₀ t)‖ ^ 2 := by
  rw [ogd_succ]
  exact projected_step_two_mul_inner_le hP hu hη

/-- The generic bound for online gradient descent with positive nonincreasing step sizes on a set
of diameter at most `D`: against every `u ∈ K`,
`∑ t ≤ T, ⟪grad t (x t), x t - u⟫ ≤ D ^ 2 / (2 η T) + (∑ t ≤ T, η t ‖grad t (x t)‖ ^ 2) / 2`
[Hazan2022, proof of Theorem 3.1]. -/
theorem ogd_sum_inner_le (hP : IsPythagoreanProjection K proj) (hx₀ : x₀ ∈ K) {D : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hη : ∀ t, 0 < η t) (hanti : Antitone η)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range (T + 1), ⟪grad t (ogd proj η grad x₀ t), ogd proj η grad x₀ t - u⟫ ≤
      D ^ 2 / (2 * η T) +
        (∑ t ∈ range (T + 1), η t * ‖grad t (ogd proj η grad x₀ t)‖ ^ 2) / 2 := by
  refine (bregman_scaled_dynamic_sum_inner_le
    (ψ₀ := fun z : E => ‖z‖ ^ 2 / 2) (gradψ₀ := id) (w := fun t => 1 / η t)
    (g := fun t => grad t (ogd proj η grad x₀ t)) (x := ogd proj η grad x₀) (u := fun _ => u)
    (stab := fun t => η t * ‖grad t (ogd proj η grad x₀ t)‖ ^ 2 / 2) (drift := fun _ => 0)
    (D := D ^ 2 / 2) T (div_nonneg zero_le_one (hη 0).le)
    (fun t _ => one_div_le_one_div_of_le (hη (t + 1)) (hanti (Nat.le_succ t)))
    (bregmanDiv_sq_norm_half u (ogd proj η grad x₀ (T + 1)) ▸
      div_nonneg (sq_nonneg _) zero_le_two)
    (fun t _ => bregmanDiv_sq_norm_half u (ogd proj η grad x₀ t) ▸ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hD u hu _ (ogd_mem hP hx₀ t)) 2) zero_le_two)
    (fun _ _ => by rw [sub_self, mul_zero])
    (fun t _ => ogd_step_bregman_le (x₀ := x₀) (grad := grad) hP hu t (hη t))).trans_eq
    (by sum_ring)

/-- Online gradient descent with a constant step size `c > 0`: against every `u ∈ K`,
`∑ t < T, ⟪grad t (x t), x t - u⟫ ≤ ‖x₀ - u‖ ^ 2 / (2 c) + c (∑ t < T, ‖grad t (x t)‖ ^ 2) / 2`.
Only the distance from the starting point to the comparator enters, not the diameter of `K`. -/
theorem ogd_sum_inner_le_of_const (hP : IsPythagoreanProjection K proj) {c : ℝ} (hc : 0 < c)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, ⟪grad t (ogd proj (fun _ => c) grad x₀ t), ogd proj (fun _ => c) grad x₀ t - u⟫ ≤
      ‖x₀ - u‖ ^ 2 / (2 * c) +
        c * (∑ t ∈ range T, ‖grad t (ogd proj (fun _ => c) grad x₀ t)‖ ^ 2) / 2 := by
  have hsum := sum_le_sum fun t (_ : t ∈ range T) =>
    ogd_step_bregman_le (η := fun _ => c) (x₀ := x₀) (grad := grad) hP hu t hc
  simp only [bregmanDiv_smul_sq_norm_half, sum_add_distrib, ← sum_div, ← mul_sum] at hsum
  rw [sum_range_sub' (fun t => 1 / c * (‖u - ogd proj (fun _ => c) grad x₀ t‖ ^ 2 / 2)),
    ogd_zero, norm_sub_rev u x₀] at hsum
  linarith [show 0 ≤ 1 / c * (‖u - ogd proj (fun _ => c) grad x₀ T‖ ^ 2 / 2) by positivity,
    show 1 / c * (‖x₀ - u‖ ^ 2 / 2) = ‖x₀ - u‖ ^ 2 / (2 * c) by ring]

/-- Online gradient descent with step sizes `c / √(t + 1)`: the linearized regret over `T + 1`
rounds is at most `D ^ 2 / (2 c) √(T + 1) + c G ^ 2 (√(T + 1) - 1 / 2)`. -/
theorem ogd_sum_inner_le_sqrt (hP : IsPythagoreanProjection K proj) (hx₀ : x₀ ∈ K)
    {D G c : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hc : 0 < c) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range (T + 1), ⟪grad t (ogd proj (fun t => c / √((t : ℝ) + 1)) grad x₀ t),
        ogd proj (fun t => c / √((t : ℝ) + 1)) grad x₀ t - u⟫ ≤
      D ^ 2 / (2 * c) * √((T : ℝ) + 1) + c * G ^ 2 * (√((T : ℝ) + 1) - 1 / 2) := by
  have h := ogd_sum_inner_le (grad := grad) hP hx₀ hD (η := fun t => c / √((t : ℝ) + 1))
    (fun t => by positivity) (fun _ _ hab => by
      dsimp only
      gcongr) hu T
  have h2 : ∑ t ∈ range (T + 1), c / √((t : ℝ) + 1) *
      ‖grad t (ogd proj (fun t => c / √((t : ℝ) + 1)) grad x₀ t)‖ ^ 2 ≤
      c * G ^ 2 * ∑ t ∈ range (T + 1), 1 / √((t : ℝ) + 1) :=
    (sum_le_sum fun t _ => (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hG t _ (ogd_mem hP hx₀ t)) 2)
      (by positivity)).trans_eq (by ring)).trans_eq (mul_sum ..).symm
  rw [show D ^ 2 / (2 * (c / √((T : ℝ) + 1))) = D ^ 2 / (2 * c) * √((T : ℝ) + 1) by field_simp]
    at h
  nlinarith [sum_range_one_div_sqrt_succ_le T, mul_nonneg hc.le (sq_nonneg G)]

/-- **Regret of online gradient descent** [Hazan2022, Theorem 3.1]: for losses satisfying the
subgradient inequality with subgradients of norm at most `G` on a set of diameter at most `D`, the
step sizes `D / (G √(t + 1))` give regret at most `3 / 2 * G * D * √T` against every `u ∈ K`. -/
theorem ogd_regret_le_three_halves {f : ℕ → E → ℝ} (hP : IsPythagoreanProjection K proj)
    (hx₀ : x₀ ∈ K) {D G : ℝ} (hD0 : 0 < D) (hG0 : 0 < G) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    (T : ℕ) :
    ∑ t ∈ range T, (f t (ogd proj (fun t => D / (G * √((t : ℝ) + 1))) grad x₀ t) - f t u) ≤
      3 / 2 * G * D * √(T : ℝ) := by
  simp_rw [← div_div]
  refine (sum_sub_le_sum_inner (fun t _ => hsub t) (fun t _ => ogd_mem hP hx₀ t) hu).trans ?_
  rcases T with _ | T
  · simp
  · cast_linarith [(ogd_sum_inner_le_sqrt (grad := grad) hP hx₀ hD hG (div_pos hD0 hG0) hu T)
      |>.trans_eq (show _ = 3 / 2 * G * D * √((T : ℝ) + 1) - G * D / 2 by
        field_simp
        ring), mul_pos hG0 hD0]

/-- **Zinkevich's regret bound** [Zinkevich2003, Theorem 1]: with step sizes `1 / √(t + 1)`, the
regret after `T ≥ 1` rounds is at most `D ^ 2 √T / 2 + (√T - 1 / 2) G ^ 2`. -/
theorem ogd_regret_le_zinkevich {f : ℕ → E → ℝ} (hP : IsPythagoreanProjection K proj)
    (hx₀ : x₀ ∈ K) {D G : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (f t (ogd proj (fun t => 1 / √((t : ℝ) + 1)) grad x₀ t) - f t u) ≤
      D ^ 2 * √(T : ℝ) / 2 + (√(T : ℝ) - 1 / 2) * G ^ 2 := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  refine (sum_sub_le_sum_inner (fun t _ => hsub t) (fun t _ => ogd_mem hP hx₀ t) hu).trans ?_
  cast_linarith [ogd_sum_inner_le_sqrt (grad := grad) hP hx₀ hD hG one_pos hu T]

/-- **Fixed step size, from the distance to the comparator**: for a known horizon `T ≥ 1` and a
comparator `u ∈ K` with `‖x₀ - u‖ ≤ B`, the constant step size `B / (G √T)` gives regret at most
`G * B * √T` against `u`. No bound on the diameter of `K` is needed, so `K` may be the whole space;
this is the regret bound behind [ShalevShwartzBenDavid2014, Theorem 14.8]. -/
theorem ogd_regret_le_fixed_of_norm_sub_le {f : ℕ → E → ℝ} (hP : IsPythagoreanProjection K proj)
    (hx₀ : x₀ ∈ K) {B G : ℝ} (hB0 : 0 < B) (hG0 : 0 < G) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    (hx₀u : ‖x₀ - u‖ ≤ B) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (f t (ogd proj (fun _ => B / (G * √(T : ℝ))) grad x₀ t) - f t u) ≤
      G * B * √(T : ℝ) := by
  refine (sum_sub_le_sum_inner (fun t _ => hsub t) (fun t _ => ogd_mem hP hx₀ t) hu).trans ?_
  linarith [ogd_sum_inner_le_of_const (grad := grad) (x₀ := x₀) hP
      (div_pos hB0 (mul_pos hG0 (sqrt_pos.mpr (Nat.cast_pos.mpr hT)))) hu T,
    Finset.fixed_step_sq_sum_le (d := ‖x₀ - u‖)
      (g := fun t => ‖grad t (ogd proj (fun _ => B / (G * √(T : ℝ))) grad x₀ t)‖) hB0 hG0 hT
      (by simpa using hx₀u) (fun t _ => by simpa using hG t _ (ogd_mem hP hx₀ t))]

/-- **Fixed step size**: for a known horizon `T ≥ 1`, the constant step size `D / (G √T)` gives
regret at most `G * D * √T`. -/
theorem ogd_regret_le_fixed {f : ℕ → E → ℝ} (hP : IsPythagoreanProjection K proj)
    (hx₀ : x₀ ∈ K) {D G : ℝ} (hD0 : 0 < D) (hG0 : 0 < G) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y) {u : E} (hu : u ∈ K)
    {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (f t (ogd proj (fun _ => D / (G * √(T : ℝ))) grad x₀ t) - f t u) ≤
      G * D * √(T : ℝ) :=
  ogd_regret_le_fixed_of_norm_sub_le hP hx₀ hD0 hG0 hG hsub hu (hD x₀ hx₀ u hu) hT

/-- The strongly convex hypotheses bound the diameter: if `f` satisfies
`f x + ⟪g x, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ f y` on `K` with `α > 0` and `‖g x‖ ≤ G` on `K`,
then `‖x - y‖ ≤ 2 G / α` for `x y ∈ K`. -/
theorem norm_sub_le_of_strongConvex {f : E → ℝ} {g : E → E} {G α : ℝ} (hα : 0 < α)
    (hG : ∀ x ∈ K, ‖g x‖ ≤ G)
    (hsc : ∀ x ∈ K, ∀ y ∈ K, f x + ⟪g x, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ f y)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : ‖x - y‖ ≤ 2 * G / α := by
  have h1 := hsc x hx y hy
  have h2 := hsc y hy x hx
  have hlow (z : E) (hz : z ∈ K) (w : E) : -(G * ‖w‖) ≤ ⟪g z, w⟫ :=
    (neg_le_neg (mul_le_mul_of_nonneg_right (hG z hz) (norm_nonneg w))).trans
      (abs_le.mp (abs_real_inner_le_norm (g z) w)).1
  have hsq : α * ‖x - y‖ ^ 2 ≤ 2 * G * ‖x - y‖ := by
    linarith [norm_sub_rev y x ▸ h1, norm_sub_rev y x ▸ hlow x hx (y - x), hlow y hy (x - y)]
  rw [le_div_iff₀ hα]
  nlinarith [norm_nonneg (x - y), (norm_nonneg (g x)).trans (hG x hx)]

/-- **Logarithmic regret for strongly convex losses** [Hazan2022, Theorem 3.3]: if every loss
satisfies `f t x + ⟪grad t x, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ f t y` on `K` with `α > 0` and the
subgradients have norm at most `G` on `K`, the step sizes `1 / (α (t + 1))` give regret at most
`G ^ 2 / (2 α) * (1 + log T)` against every `u ∈ K`. No separate diameter hypothesis is assumed
(these hypotheses already force `‖x - y‖ ≤ 2 G / α` on `K`, `norm_sub_le_of_strongConvex`). -/
theorem ogd_regret_le_log {f : ℕ → E → ℝ} (hP : IsPythagoreanProjection K proj) (hx₀ : x₀ ∈ K)
    {G α : ℝ} (hα : 0 < α) (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsc : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ + α / 2 * ‖y - x‖ ^ 2 ≤ f t y)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (ogd proj (fun t => 1 / (α * ((t : ℝ) + 1))) grad x₀ t) - f t u) ≤
      G ^ 2 / (2 * α) * (1 + log T) := by
  set w : ℕ → ℝ := fun t => α * ((t : ℝ) + 1)
  set x := ogd proj (fun t => 1 / w t) grad x₀
  have hw_pos (t : ℕ) : 0 < w t := by positivity
  have hbase := bregman_static_curv_regret_le
    (ψ := fun t z => w t * (‖z‖ ^ 2 / 2)) (gradψ := fun t z => w t • z)
    (μ := fun _ v y => α / 2 * ‖v - y‖ ^ 2) (f := f) (g := fun t => grad t (x t))
    (x := x) (stab := fun t => (1 / 2) * (‖grad t (x t)‖ ^ 2 / w t)) (u := u) (init := 0)
    T le_rfl (fun _ => bregmanDiv_smul_sq_norm_half (w (T - 1)) u (x T) ▸ by positivity)
    (fun t _ => sub_le_inner_sub_of_add_inner_add_le (hsc t (x t) (ogd_mem hP hx₀ t) u hu))
    (fun t _ => projected_step_bregman_le hP (x := x t) (g := grad t (x t)) hu
      (hw_pos t).le (fun h0 => absurd h0 (hw_pos t).ne'))
    (fun _ => by
      simp only [bregmanDiv_smul_sq_norm_half, w, Nat.cast_zero]
      linarith)
    (fun t _ => by
      simp only [bregmanDiv_smul_sq_norm_half, w, Nat.cast_add, Nat.cast_one]
      linarith)
  have hstab : ∑ t ∈ range T, (1 / 2) * (‖grad t (x t)‖ ^ 2 / w t) ≤
      G ^ 2 / (2 * α) * ∑ t ∈ range T, 1 / ((t : ℝ) + 1) :=
    (sum_le_sum fun t _ => (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hG t (x t) (ogd_mem hP hx₀ t)) 2) (hw_pos t).le)
      (by norm_num)).trans_eq (by
        dsimp only [w]
        field_simp)).trans_eq (mul_sum ..).symm
  have hH : ∑ t ∈ range T, 1 / ((t : ℝ) + 1) ≤ 1 + log T := match T with
    | 0 => by simp
    | m + 1 => by simpa [harmonic] using harmonic_le_one_add_log (m + 1)
  linarith [mul_le_mul_of_nonneg_left hH (show 0 ≤ G ^ 2 / (2 * α) by positivity)]

end Cslib.MachineLearning.OnlineLearning.OCO
