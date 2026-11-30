/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.DynamicRegret
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Adaptive online gradient descent (AdaGrad)

Self-tuning, data-dependent online gradient descent [Hazan2022, Orabona2019]: instead of tuning a
step size using an a priori gradient norm bound `G` and horizon `T`, *AdaGrad* accumulates the
squared gradient norms seen so far and scales the step size inversely by their square root. All
regret bounds below are derived from the adaptive local-norm OMD framework in
`CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent`.

* **Scalar `AdaGrad-Norm`** (`adaGradNorm`) on any real inner product space `E` with a Pythagorean
  projection `proj` onto `K`: tracks `S (t + 1) = ε + ∑ s ≤ t, ‖grad s (x s)‖ ^ 2` and steps with
  `η t = γ / √(S (t + 1))`. With optimal scale `γ = D / √2`, its regret over `T` rounds is at most
  `√2 * D * √(ε + ∑ t < T, ‖grad t (x t)‖ ^ 2) - (D / √2) * √ε` (with `ε = 0` permitted via Lean's
  `0 / 0 = 0` convention when an initial prefix of subgradients vanishes). In the worst case
  `‖g t‖ ≤ G` with `ε = 0`, this gives `√2 * G * D * √T`, tightening `3 / 2 * G * D * √T` without
  knowing `G` or `T`.
* **General diagonal `AdaGrad`** (`adaGradDiag_regret_le`, `adaGradDiag_regret_le_optimal`) on any
  `ℓ∞`-bounded (or coordinate-bounded) subset `K ⊆ EuclideanSpace ℝ ι` via adaptive OMD with
  time-varying diagonal mirror map
  `ψ_t(z) = (1 / (2 * γ)) * ∑ i, √(ε + ∑ k ≤ t, (g_k i) ^ 2) * (z i) ^ 2`
  (with existence of each step on any nonempty complete convex `K` when weights are positive via
  `exists_isAdaptiveOMDStep_diag`).
* **Coordinate-wise diagonal `AdaGrad` on a box** (`adaGradBox`) on an axis-aligned box
  `∏ i, [l i, r i] ⊆ (ι → ℝ)`: runs per-coordinate clamping `clampProj (l i) (r i)` with an
  independent adaptive step size `γ / √(ε + ∑ s ≤ t, (grad s (x s) i) ^ 2)` on each coordinate
  `i : ι`. Because clamping satisfies the diagonal `IsAdaptiveOMDStep` optimality condition,
  `adaGradBox_regret_le` follows directly from `adaGradDiag_regret_le`, yielding
  `∑ i, ((r i - l i) ^ 2 / (2 * γ) + γ) * √(ε + ∑ t < T, (grad t (x t) i) ^ 2) - γ * card ι * √ε`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.AdaGradState`: named state `(point, sqGradSum)` of
  scalar `AdaGrad-Norm`.
* `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNorm`,
  `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNormSqSum`: iterates and accumulated squared
  gradient norm of scalar `AdaGrad-Norm`.
* `Cslib.MachineLearning.OnlineLearning.OCO.clampProj`: 1D projection onto `[a, b]`.
* `Cslib.MachineLearning.OnlineLearning.OCO.adaGradBox`: coordinate-wise diagonal `AdaGrad` on an
  axis-aligned box `∏ i, [l i, r i]`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.sum_div_sqrt_cumsum_le`: elementary telescoping
  bound `∑ t < T, a t / √(ε + ∑ s ≤ t, a s) ≤ 2 * (√(ε + ∑ t < T, a t) - √ε)`.
* `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNorm_dynamic_regret_le`: data-dependent dynamic
  regret bound against any comparator sequence `u : ℕ → E` in `K`.
* `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNorm_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNorm_regret_le_optimal`: static `AdaGrad-Norm`
  regret bounds (`√2 * D * √(ε + ∑ ‖g t‖ ^ 2)`).
* `Cslib.MachineLearning.OnlineLearning.OCO.exists_isAdaptiveOMDStep_diag`,
  `Cslib.MachineLearning.OnlineLearning.OCO.adaGradDiag_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.adaGradDiag_regret_le_optimal`: general diagonal
  `AdaGrad` regret bounds on arbitrary `ℓ∞`-bounded convex domains via adaptive OMD.
* `Cslib.MachineLearning.OnlineLearning.OCO.adaGradBox_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.OCO.adaGradBox_regret_le_optimal`: diagonal `AdaGrad`
  regret bounds on a finite-dimensional box, derived from `adaGradDiag_regret_le`.

## References

Exact section, theorem, and page locators below are unverified against primary PDFs (pending an
outside-fleet source check).

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022] (locator unverified)
* [F. Orabona, *A Modern Introduction to Online Learning*][Orabona2019] (locator unverified)
-/

public section

open Finset Real
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.OnlineLearning.OCO

/-- **Telescoping square-root lemma** for adaptive gradient methods: for any nonnegative sequence
`a : ℕ → ℝ` and `ε ≥ 0`,
`∑ t ∈ range T, a t / √(ε + ∑ s ∈ range (t + 1), a s) ≤ 2 * (√(ε + ∑ t ∈ range T, a t) - √ε)`.
Works even at `ε = 0` when an initial prefix of `a` vanishes (using `0 / 0 = 0`). -/
theorem sum_div_sqrt_cumsum_le {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) :
    ∑ t ∈ range T, a t / √(ε + ∑ s ∈ range (t + 1), a s) ≤
      2 * (√(ε + ∑ t ∈ range T, a t) - √ε) := by
  let S (t : ℕ) := ε + ∑ s ∈ range t, a s
  calc
    _ ≤ ∑ t ∈ range T, 2 * (√(S (t + 1)) - √(S t)) := by
      refine sum_le_sum fun t _ => ?_
      have hS₀ : 0 ≤ S t := add_nonneg hε (sum_nonneg fun s _ => ha s)
      have hS₁ : S (t + 1) = S t + a t := by simp only [S, sum_range_succ, add_assoc]
      have hSn : 0 ≤ S (t + 1) := hS₁.symm ▸ add_nonneg hS₀ (ha t)
      change a t / √(S (t + 1)) ≤ _
      rcases hSn.eq_or_lt with h0 | hpos
      · obtain ⟨ha0, hS0⟩ : a t = 0 ∧ S t = 0 := ⟨by linarith [ha t], by linarith [ha t]⟩
        simp [ha0, hS0, ← h0]
      · rw [div_le_iff₀ (sqrt_pos.mpr hpos)]
        nlinarith [sq_sqrt hpos.le, sq_sqrt hS₀, sq_nonneg (√(S (t + 1)) - √(S t))]
    _ = _ := by rw [← mul_sum, sum_range_sub (fun t => √(S t)) T]; simp [S]

section AdaGradNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Named state of scalar `AdaGrad-Norm`: current iterate and accumulated squared gradient norm. -/
structure AdaGradState (E : Type*) where
  /-- Current decision point in `E`. -/
  point : E
  /-- Accumulated sum `ε + ∑ s < t, ‖grad s (point s)‖ ^ 2`. -/
  sqGradSum : ℝ

/-- Full causal state sequence of scalar `AdaGrad-Norm` starting at `(x₀, ε)` with scale `γ`. -/
noncomputable def adaGradNormState (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) :
    ℕ → AdaGradState E
  | 0 => ⟨x₀, ε⟩
  | t + 1 =>
    let st := adaGradNormState proj grad γ ε x₀ t
    let g := grad t st.point
    let s' := st.sqGradSum + ‖g‖ ^ 2
    ⟨proj (st.point - (γ / √s') • g), s'⟩

/-- Decision point sequence of scalar `AdaGrad-Norm`. -/
noncomputable def adaGradNorm (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) (t : ℕ) : E :=
  (adaGradNormState proj grad γ ε x₀ t).point

/-- Accumulated squared gradient norm `ε + ∑ s < t, ‖grad s (x s)‖ ^ 2` of scalar
`AdaGrad-Norm`. -/
noncomputable def adaGradNormSqSum (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E)
    (t : ℕ) : ℝ :=
  (adaGradNormState proj grad γ ε x₀ t).sqGradSum

@[simp] theorem adaGradNorm_zero (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) :
    adaGradNorm proj grad γ ε x₀ 0 = x₀ := by rfl

@[simp] theorem adaGradNormSqSum_zero (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) :
    adaGradNormSqSum proj grad γ ε x₀ 0 = ε := by rfl

theorem adaGradNormSqSum_succ (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) (t : ℕ) :
    adaGradNormSqSum proj grad γ ε x₀ (t + 1) =
      adaGradNormSqSum proj grad γ ε x₀ t +
        ‖grad t (adaGradNorm proj grad γ ε x₀ t)‖ ^ 2 := by rfl

theorem adaGradNorm_succ (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) (t : ℕ) :
    adaGradNorm proj grad γ ε x₀ (t + 1) =
      proj (adaGradNorm proj grad γ ε x₀ t -
        (γ / √(adaGradNormSqSum proj grad γ ε x₀ (t + 1))) •
          grad t (adaGradNorm proj grad γ ε x₀ t)) := by rfl

theorem adaGradNormSqSum_eq (proj : E → E) (grad : ℕ → E → E) (γ ε : ℝ) (x₀ : E) (t : ℕ) :
    adaGradNormSqSum proj grad γ ε x₀ t =
      ε + ∑ s ∈ range t, ‖grad s (adaGradNorm proj grad γ ε x₀ s)‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [adaGradNormSqSum_succ, ih, sum_range_succ]; ring

theorem adaGradNorm_mem {K : Set E} {proj : E → E} (hP : IsPythagoreanProjection K proj)
    {x₀ : E} (hx₀ : x₀ ∈ K) (grad : ℕ → E → E) (γ ε : ℝ) (t : ℕ) :
    adaGradNorm proj grad γ ε x₀ t ∈ K :=
  match t with
  | 0 => hx₀
  | _ + 1 => hP.mem _

/-- Linearized dynamic regret bound for scalar `AdaGrad-Norm` against any sequence of comparators
`u : ℕ → E` in `K`. -/
theorem adaGradNorm_dynamic_sum_inner_le {K : Set E} {proj : E → E}
    (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K) {D γ ε : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {grad : ℕ → E → E} {u : ℕ → E} (hu : ∀ t, u t ∈ K) (T : ℕ) :
    ∑ t ∈ range T, ⟪grad t (adaGradNorm proj grad γ ε x₀ t),
        adaGradNorm proj grad γ ε x₀ t - u t⟫ ≤
      (D ^ 2 / (2 * γ) + D / γ * pathLength u T + γ) *
        √(ε + ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad γ ε x₀ t)‖ ^ 2) - γ * √ε := by
  set x := adaGradNorm proj grad γ ε x₀
  set S := adaGradNormSqSum proj grad γ ε x₀
  have hd (t s : ℕ) : ‖x t - u s‖ ≤ D := hD _ (adaGradNorm_mem hP hx₀ grad γ ε t) _ (hu s)
  have hD0 := (norm_nonneg _).trans (hd 0 0)
  cases T with
  | zero =>
    simp only [range_zero, sum_empty, pathLength_zero, mul_zero, add_zero, add_mul,
      add_sub_cancel_right]
    positivity
  | succ T =>
    let w (t : ℕ) := √(S (t + 1)) / γ
    have hw (t : ℕ) : 0 ≤ w t := div_nonneg (sqrt_nonneg _) hγ.le
    have hw_mono : Monotone w := monotone_nat_of_le_succ fun t =>
      div_le_div_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) hγ.le
    have hSn (t : ℕ) : 0 ≤ S t := (add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (adaGradNormSqSum_eq proj grad γ ε x₀ t).symm
    have hbase := bregman_scaled_dynamic_sum_inner_le
      (ψ₀ := fun z : E => ‖z‖ ^ 2 / 2) (gradψ₀ := id) (w := w)
      (g := fun t => grad t (x t)) (x := x) (u := u)
      (stab := fun t => (γ / 2) * (‖grad t (x t)‖ ^ 2 / √(S (t + 1))))
      (drift := fun t => w t * (D * ‖u (t + 1) - u t‖))
      (D := D ^ 2 / 2) T
      (hw 0)
      (fun t _ => hw_mono (Nat.le_succ t))
      (by rw [bregmanDiv_sq_norm_half]; positivity)
      (fun t _ => by
        rw [bregmanDiv_sq_norm_half, norm_sub_rev]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hd t t) 2) zero_le_two)
      (fun t _ => by
        simp only [bregmanDiv_sq_norm_half, norm_sub_rev _ (x (t + 1)), ← sub_div]
        have hsq := norm_sub_sq_sub_le (hd (t + 1) t) (hd (t + 1) (t + 1))
        have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq zero_le_two) (hw t)
        refine hmul.trans_eq ?_
        ring)
      (fun t _ => by
        have h0 : w t = 0 → grad t (x t) = 0 := fun hw0 => by
          have hrt : √(S (t + 1)) = 0 := (div_eq_zero_iff.mp hw0).resolve_right hγ.ne'
          have hS1 : S (t + 1) = 0 :=
            (sqrt_eq_zero (add_nonneg (hSn t) (sq_nonneg _))).mp hrt
          have hsq0 : ‖grad t (x t)‖ ^ 2 = 0 := by
            linarith [hSn t, sq_nonneg ‖grad t (x t)‖, adaGradNormSqSum_succ proj grad γ ε x₀ t]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hst := projected_step_bregman_le hP (x := x t) (g := grad t (x t)) (hu t) (hw t) h0
        refine hst.trans_eq ?_
        have hinv : 1 / w t = γ / √(S (t + 1)) := one_div_div √(S (t + 1)) γ
        have hstab : (1 / 2 : ℝ) * (‖grad t (x t)‖ ^ 2 / w t) =
            (γ / 2) * (‖grad t (x t)‖ ^ 2 / √(S (t + 1))) := by
          dsimp only [w]
          rw [div_div_eq_mul_div]
          ring
        rw [hinv, hstab, show proj (x t - (γ / √(S (t + 1))) • grad t (x t)) = x (t + 1) from rfl]
        rfl)
    have hpath : ∑ t ∈ range T, w t * (D * ‖u (t + 1) - u t‖) ≤
        w T * (D * pathLength u (T + 1)) := by
      simp only [pathLength, Nat.add_sub_cancel, mul_sum]
      exact sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_right (hw_mono (mem_range.mp ht).le) (mul_nonneg hD0 (norm_nonneg _))
    have heq (t : ℕ) : ε + ∑ s ∈ range t, ‖grad s (x s)‖ ^ 2 = S t :=
      (adaGradNormSqSum_eq _ _ _ _ _ t).symm
    have hcs : ∑ t ∈ range (T + 1), (γ / 2) * (‖grad t (x t)‖ ^ 2 / √(S (t + 1))) ≤
        γ * (√(S (T + 1)) - √ε) := by
      rw [← mul_sum]
      have hsum := sum_div_sqrt_cumsum_le (fun t => sq_nonneg ‖grad t (x t)‖) hε (T + 1)
      simp only [heq] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hγ.le zero_le_two)
      linarith
    rw [heq]
    have hcomb : w T * (D ^ 2 / 2) + w T * (D * pathLength u (T + 1)) +
        γ * (√(S (T + 1)) - √ε) =
        (D ^ 2 / (2 * γ) + D / γ * pathLength u (T + 1) + γ) * √(S (T + 1)) - γ * √ε := by
      dsimp only [w]
      ring
    linarith

/-- **Dynamic regret of `AdaGrad-Norm`**: without knowing a gradient bound `G` or horizon `T`,
scalar `AdaGrad-Norm` incurs data-dependent regret against any sequence `u` in `K`. -/
theorem adaGradNorm_dynamic_regret_le {K : Set E} {proj : E → E} {f : ℕ → E → ℝ}
    {grad : ℕ → E → E} (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K)
    {D γ ε : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y)
    {u : ℕ → E} (hu : ∀ t, u t ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (adaGradNorm proj grad γ ε x₀ t) - f t (u t)) ≤
      (D ^ 2 / (2 * γ) + D / γ * pathLength u T + γ) *
        √(ε + ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad γ ε x₀ t)‖ ^ 2) - γ * √ε :=
  (sum_sub_le_sum_inner_dynamic hsub (adaGradNorm_mem hP hx₀ grad γ ε) hu T).trans
    (adaGradNorm_dynamic_sum_inner_le hP hx₀ hD hγ hε hu T)

/-- **Static regret of `AdaGrad-Norm`** [Orabona2019]: for any scale `γ > 0` and offset
`ε ≥ 0`, regret against every comparator `u ∈ K` is at most
`(D ^ 2 / (2 * γ) + γ) * √(ε + ∑ t < T, ‖grad t (x t)‖ ^ 2) - γ * √ε`. -/
theorem adaGradNorm_regret_le {K : Set E} {proj : E → E} {f : ℕ → E → ℝ} {grad : ℕ → E → E}
    (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K) {D γ ε : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (adaGradNorm proj grad γ ε x₀ t) - f t u) ≤
      (D ^ 2 / (2 * γ) + γ) *
        √(ε + ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad γ ε x₀ t)‖ ^ 2) - γ * √ε := by
  simpa only [pathLength_const, mul_zero, add_zero] using
    adaGradNorm_dynamic_regret_le (f := f) hP hx₀ hD hγ hε hsub (fun _ => hu) T

/-- **Optimally scaled `AdaGrad-Norm`**: choosing `γ = D / √2` minimizes `D ^ 2 / (2 * γ) + γ` to
`√2 * D`, giving data-dependent regret at most
`√2 * D * √(ε + ∑ t < T, ‖grad t (x t)‖ ^ 2) - (D / √2) * √ε` without prior knowledge of `G` or
`T`. -/
theorem adaGradNorm_regret_le_optimal {K : Set E} {proj : E → E} {f : ℕ → E → ℝ}
    {grad : ℕ → E → E} (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K)
    {D ε : ℝ} (hD0 : 0 < D) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hε : 0 ≤ ε)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (adaGradNorm proj grad (D / √2) ε x₀ t) - f t u) ≤
      √2 * D * √(ε + ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad (D / √2) ε x₀ t)‖ ^ 2) -
        D / √2 * √ε := by
  have heq : D ^ 2 / (2 * (D / √2)) + D / √2 = √2 * D := by
    field_simp; nlinarith [mul_self_sqrt zero_le_two]
  simpa only [heq] using adaGradNorm_regret_le (f := f) (grad := grad) hP hx₀ hD
    (div_pos hD0 (sqrt_pos.mpr two_pos)) hε hsub hu T

/-- Worst-case `O(G * D * √T)` bound for `AdaGrad-Norm`: when `‖grad t x‖ ≤ G` on `K` and
`ε = 0`, `AdaGrad-Norm` with `γ = D / √2` guarantees regret at most `√2 * G * D * √T`. -/
theorem adaGradNorm_regret_le_sqrt {K : Set E} {proj : E → E} {f : ℕ → E → ℝ} {grad : ℕ → E → E}
    (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K) {D G : ℝ}
    (hD0 : 0 < D) (hG0 : 0 ≤ G) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hG : ∀ t, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (adaGradNorm proj grad (D / √2) 0 x₀ t) - f t u) ≤
      √2 * G * D * √(T : ℝ) := by
  have h := adaGradNorm_regret_le_optimal (f := f) (grad := grad) hP hx₀ hD0 hD le_rfl hsub hu T
  simp only [zero_add, sqrt_zero, mul_zero, sub_zero] at h
  have hsum : ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad (D / √2) 0 x₀ t)‖ ^ 2 ≤
      (T : ℝ) * G ^ 2 := by
    calc ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad (D / √2) 0 x₀ t)‖ ^ 2
        ≤ ∑ _ ∈ range T, G ^ 2 := sum_le_sum fun t _ =>
          pow_le_pow_left₀ (norm_nonneg _)
            (hG t _ (adaGradNorm_mem hP hx₀ grad (D / √2) 0 t)) 2
      _ = (T : ℝ) * G ^ 2 := by simp [sum_const, card_range, nsmul_eq_mul]
  have hsqrt : √(∑ t ∈ range T, ‖grad t (adaGradNorm proj grad (D / √2) 0 x₀ t)‖ ^ 2) ≤
      G * √(T : ℝ) := by
    calc √(∑ t ∈ range T, ‖grad t (adaGradNorm proj grad (D / √2) 0 x₀ t)‖ ^ 2)
        ≤ √((T : ℝ) * G ^ 2) := sqrt_le_sqrt hsum
      _ = √(T : ℝ) * √(G ^ 2) := sqrt_mul (Nat.cast_nonneg T) _
      _ = G * √(T : ℝ) := by rw [sqrt_sq hG0]; ring
  calc ∑ t ∈ range T, (f t (adaGradNorm proj grad (D / √2) 0 x₀ t) - f t u)
      ≤ √2 * D * √(∑ t ∈ range T, ‖grad t (adaGradNorm proj grad (D / √2) 0 x₀ t)‖ ^ 2) := h
    _ ≤ √2 * D * (G * √(T : ℝ)) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = √2 * G * D * √(T : ℝ) := by ring

end AdaGradNorm

section DiagonalAdaGrad

private theorem euclideanSpace_inner_eq {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) : ⟪a, b⟫ = ∑ i : ι, a i * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine sum_congr rfl fun i _ => mul_comm _ _

private theorem bregmanDiv_diagQuad {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a b : EuclideanSpace ℝ ι) :
    bregmanDiv (fun z : EuclideanSpace ℝ ι => (1 / 2) * ∑ i : ι, w i * (z i) ^ 2)
      (fun z => WithLp.toLp 2 fun i => w i * z i) a b =
      (1 / 2) * ∑ i : ι, w i * (a i - b i) ^ 2 := by
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z => WithLp.toLp 2 fun i => √(w i) * z i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }
  have hnorm (z : EuclideanSpace ℝ ι) : ‖L z‖ ^ 2 / 2 = (1 / 2) * ∑ i : ι, w i * (z i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : ι, ‖(L z) i‖ ^ 2 = ∑ i : ι, w i * (z i) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
        mul_pow, sq_sqrt (hw i)]
    rw [hsum]
    ring
  have hHL (x y : EuclideanSpace ℝ ι) :
      ⟪(WithLp.toLp 2 fun i => w i * x i), y⟫ = ⟪L x, L y⟫ := by
    rw [euclideanSpace_inner_eq, euclideanSpace_inner_eq]
    refine sum_congr rfl fun i _ => ?_
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hsq : √(w i) * √(w i) = w i := mul_self_sqrt (hw i)
    linear_combination (x i * y i) * hsq.symm
  have hbase := bregmanDiv_sq_norm_comp_half L (fun z => WithLp.toLp 2 fun i => w i * z i) hHL a b
  simp only [hnorm] at hbase
  simpa only [PiLp.sub_apply] using hbase

/-- On any nonempty complete convex set `K ⊆ EuclideanSpace ℝ ι`, an adaptive diagonal OMD step
exists for every strictly positive coordinate weight vector `w : ι → ℝ`. -/
theorem exists_isAdaptiveOMDStep_diag {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ ι)} (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (g x : EuclideanSpace ℝ ι) :
    ∃ x', IsAdaptiveOMDStep K (fun z => WithLp.toLp 2 fun i => w i * z i) g x x' := by
  let L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => WithLp.toLp 2 fun i => √(w i) * z i
        invFun := fun z => WithLp.toLp 2 fun i => z i / √(w i)
        map_add' := fun a b => by ext i; simp [mul_add]
        map_smul' := fun c a => by ext i; simp; ring
        left_inv := fun z => by
          ext i
          simp [mul_div_cancel_left₀ _ (sqrt_pos.mpr (hw i)).ne']
        right_inv := fun z => by
          ext i
          simp [mul_div_cancel₀ _ (sqrt_pos.mpr (hw i)).ne'] }
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => x i - g i / w i
  refine ⟨L.symm (metricProjection (L '' K) (L y)),
    isAdaptiveOMDStep_conjMetricProjection hne hc hK L
      (fun z => WithLp.toLp 2 fun i => w i * z i) ?_ ?_⟩
  · intro a b
    rw [euclideanSpace_inner_eq, euclideanSpace_inner_eq]
    refine sum_congr rfl fun i _ => ?_
    have hsq : √(w i) * √(w i) = w i := mul_self_sqrt (hw i).le
    change w i * a i * b i = (√(w i) * a i) * (√(w i) * b i)
    linear_combination (a i * b i) * hsq.symm
  · ext i
    simp only [y, PiLp.sub_apply]
    have hwi : w i ≠ 0 := (hw i).ne'
    field_simp

/-- **General diagonal `AdaGrad` regret on an arbitrary coordinate-bounded convex set**
[Hazan2022, Orabona2019] (locators unverified): for any `K ⊆ EuclideanSpace ℝ ι` whose
coordinate widths satisfy `|a i - b i| ≤ D i` on `K`, any `γ > 0`, `ε ≥ 0`, and any iterate
sequence `x` satisfying the diagonal adaptive OMD step with weights
`√(ε + ∑ k ≤ t, (grad k (x k) i) ^ 2) / γ`, the regret against every `u ∈ K` is at most
`∑ i, ((D i) ^ 2 / (2 * γ) + γ) * √(ε + ∑ t < T, (grad t (x t) i) ^ 2) - γ * card ι * √ε`.

Unlike `adaGradBox_regret_le`, `K` need not be an axis-aligned box. -/
theorem adaGradDiag_regret_le {ι : Type*} [Fintype ι] {K : Set (EuclideanSpace ℝ ι)}
    {D : ι → ℝ} (hD : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D i)
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {grad : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι}
    (hx₀ : x 0 ∈ K) (hu : u ∈ K) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (T : ℕ)
    (hstep : ∀ t < T, IsAdaptiveOMDStep K
      (fun z => WithLp.toLp 2 fun i =>
        (√(ε + ∑ k ∈ range (t + 1), (grad k (x k) i) ^ 2) / γ) * z i)
      (grad t (x t)) (x t) (x (t + 1)))
    (hsub : ∀ t < T, ∀ a ∈ K, ∀ b ∈ K, f t a + ⟪grad t a, b - a⟫ ≤ f t b) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      ∑ i : ι, ((D i) ^ 2 / (2 * γ) + γ) *
          √(ε + ∑ t ∈ range T, (grad t (x t) i) ^ 2) -
        γ * (Fintype.card ι : ℝ) * √ε := by
  cases T with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    have heq : ∑ i : ι, ((D i) ^ 2 / (2 * γ) + γ) * √ε - γ * (Fintype.card ι : ℝ) * √ε =
        ∑ i : ι, (D i) ^ 2 / (2 * γ) * √ε := by
      simp only [add_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [heq]
    exact sum_nonneg fun i _ => by positivity
  | succ m =>
    have hx_mem : ∀ t ≤ m + 1, x t ∈ K := fun | 0, _ => hx₀ | t + 1, ht => (hstep t (by omega)).1
    let s : ℕ → ι → ℝ := fun t i => ε + ∑ k ∈ range t, (grad k (x k) i) ^ 2
    let w : ℕ → ι → ℝ := fun t i => √(s (t + 1) i) / γ
    have hs_nn (t : ℕ) (i : ι) : 0 ≤ s t i := add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _)
    have hw_nn (t : ℕ) (i : ι) : 0 ≤ w t i := div_nonneg (sqrt_nonneg _) hγ.le
    let ψ : ℕ → EuclideanSpace ℝ ι → ℝ :=
      fun t z => (1 / 2) * ∑ i : ι, w t i * (z i) ^ 2
    let gradψ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun t z => WithLp.toLp 2 fun i => w t i * z i
    let primal : ℕ → EuclideanSpace ℝ ι → ℝ :=
      fun t v => √(∑ i : ι, w t i * (v i) ^ 2)
    let dual : ℕ → EuclideanSpace ℝ ι → ℝ :=
      fun t a => √(∑ i : ι, (a i) ^ 2 / w t i)
    have hB (t : ℕ) (a b : EuclideanSpace ℝ ι) :
        bregmanDiv (ψ t) (gradψ t) a b = (1 / 2) * ∑ i : ι, w t i * (a i - b i) ^ 2 :=
      bregmanDiv_diagQuad (hw_nn t) a b
    have hpair : ∀ t < m + 1,
        ⟪grad t (x t), x t - x (t + 1)⟫ ≤ dual t (grad t (x t)) * primal t (x t - x (t + 1)) := by
      intro t _
      set g := grad t (x t)
      set v := x t - x (t + 1)
      let p : ι → ℝ := fun i => g i / √(w t i)
      let q : ι → ℝ := fun i => √(w t i) * v i
      have hpq (i : ι) : g i * v i = p i * q i := by
        rcases (hw_nn t i).eq_or_lt with h0 | hpos
        · have hrt : √(s (t + 1) i) = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right hγ.ne'
          have hs1 : s (t + 1) i = 0 := (sqrt_eq_zero (hs_nn (t + 1) i)).mp hrt
          have hsq0 : (g i) ^ 2 = 0 := by
            have hs_succ : s (t + 1) i = s t i + (g i) ^ 2 := by
              simp only [s, sum_range_succ, add_assoc]; rfl
            linarith [hs_nn t i, sq_nonneg (g i)]
          have hg0 : g i = 0 := sq_eq_zero_iff.mp hsq0
          simp [p, hg0]
        · dsimp only [p, q]
          have hrt : √(w t i) ≠ 0 := (sqrt_pos.mpr hpos).ne'
          field_simp
      have hp2 : ∑ i : ι, (p i) ^ 2 = ∑ i : ι, (g i) ^ 2 / w t i := by
        refine sum_congr rfl fun i _ => ?_
        simp only [p, div_pow, sq_sqrt (hw_nn t i)]
      have hq2 : ∑ i : ι, (q i) ^ 2 = ∑ i : ι, w t i * (v i) ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        simp only [q, mul_pow, sq_sqrt (hw_nn t i)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) p q
      rw [hp2, hq2] at hcs
      have hsum_eq : ⟪g, v⟫ = ∑ i : ι, p i * q i := by
        rw [euclideanSpace_inner_eq]
        exact sum_congr rfl fun i _ => hpq i
      rw [hsum_eq]
      calc ∑ i : ι, p i * q i
          ≤ |∑ i : ι, p i * q i| := le_abs_self _
        _ = √((∑ i : ι, p i * q i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √((∑ i : ι, (g i) ^ 2 / w t i) * ∑ i : ι, w t i * (v i) ^ 2) := sqrt_le_sqrt hcs
        _ = dual t g * primal t v :=
            Real.sqrt_mul (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw_nn t i)) _
    have hbase := omd_adaptive_regret_le (K := K) (ψ := ψ) (gradψ := gradψ) (primal := primal)
      (dual := dual) (μ := fun _ _ _ => 0) (f := f) (g := fun t => grad t (x t)) (x := x)
      (u := fun _ => u) (m + 1) (fun _ _ => hu)
      (fun h => absurd h (Nat.succ_ne_zero m))
      (fun _ => by
        rw [hB]
        exact mul_nonneg (by norm_num)
          (sum_nonneg fun i _ => mul_nonneg (hw_nn _ i) (sq_nonneg _)))
      hpair
      (fun t _ => by
        rw [hB, sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hw_nn t i) (sq_nonneg _))]
        refine le_of_eq (congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun i _ => ?_))
        simp only [PiLp.sub_apply]
        ring)
      hstep
      (fun t hlt => by
        have hs := hsub t hlt (x t) (hx_mem t hlt.le) u hu
        rw [← neg_sub (x t) u, inner_neg_right] at hs
        linarith)
    simp only [Nat.add_sub_cancel, sum_const_zero, sub_zero, hB] at hbase
    have hpot :
        (1 / 2) * ∑ i : ι, w 0 i * (u i - x 0 i) ^ 2 +
          ∑ t ∈ range m,
            ((1 / 2) * ∑ i : ι, w (t + 1) i * (u i - x (t + 1) i) ^ 2 -
              (1 / 2) * ∑ i : ι, w t i * (u i - x (t + 1) i) ^ 2) ≤
          ∑ i : ι, (D i) ^ 2 / (2 * γ) * √(s (m + 1) i) := by
      have h0 : (1 / 2) * ∑ i : ι, w 0 i * (u i - x 0 i) ^ 2 ≤
          ∑ i : ι, (1 / 2) * (w 0 i * (D i) ^ 2) := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hsq : (u i - x 0 i) ^ 2 ≤ (D i) ^ 2 := by
          rw [← sq_abs (u i - x 0 i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD u hu (x 0) hx₀ i) 2
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (hw_nn 0 i)) (by norm_num)
      have hmid :
          ∑ t ∈ range m,
            ((1 / 2) * ∑ i : ι, w (t + 1) i * (u i - x (t + 1) i) ^ 2 -
              (1 / 2) * ∑ i : ι, w t i * (u i - x (t + 1) i) ^ 2) ≤
            ∑ i : ι, (1 / 2) * ((w m i - w 0 i) * (D i) ^ 2) := by
        calc ∑ t ∈ range m,
              ((1 / 2) * ∑ i : ι, w (t + 1) i * (u i - x (t + 1) i) ^ 2 -
                (1 / 2) * ∑ i : ι, w t i * (u i - x (t + 1) i) ^ 2)
            = ∑ t ∈ range m,
                ∑ i : ι, (1 / 2) * ((w (t + 1) i - w t i) * (u i - x (t + 1) i) ^ 2) := by
              refine sum_congr rfl fun t _ => ?_
              rw [← mul_sub, ← sum_sub_distrib, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              ring
          _ ≤ ∑ t ∈ range m, ∑ i : ι, (1 / 2) * ((w (t + 1) i - w t i) * (D i) ^ 2) := by
              refine sum_le_sum fun t ht => sum_le_sum fun i _ => ?_
              have hmono : w t i ≤ w (t + 1) i :=
                div_le_div_of_nonneg_right
                  (sqrt_le_sqrt (by
                    simp only [s, sum_range_succ, ← add_assoc]
                    exact le_add_of_nonneg_right (sq_nonneg _)))
                  hγ.le
              have hsq : (u i - x (t + 1) i) ^ 2 ≤ (D i) ^ 2 := by
                rw [← sq_abs (u i - x (t + 1) i)]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (hD u hu (x (t + 1)) (hx_mem (t + 1) (Nat.succ_le_iff.mpr (by
                    have := mem_range.mp ht; omega))) i) 2
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hmono)) (by norm_num)
          _ = ∑ i : ι, (1 / 2) * ((w m i - w 0 i) * (D i) ^ 2) := by
              rw [sum_comm]
              refine sum_congr rfl fun i _ => ?_
              rw [← mul_sum, ← sum_mul, sum_range_sub (fun t => w t i) m]
      have hcomb : ∑ i : ι, (1 / 2) * (w 0 i * (D i) ^ 2) +
          ∑ i : ι, (1 / 2) * ((w m i - w 0 i) * (D i) ^ 2) =
          ∑ i : ι, (D i) ^ 2 / (2 * γ) * √(s (m + 1) i) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [w]
        ring
      linarith
    have hdual : (1 / 2) * ∑ t ∈ range (m + 1), (dual t (grad t (x t))) ^ 2 ≤
        ∑ i : ι, γ * (√(s (m + 1) i) - √ε) := by
      have hsq_eq : (1 / 2) * ∑ t ∈ range (m + 1), (dual t (grad t (x t))) ^ 2 =
          ∑ i : ι, (γ / 2) * ∑ t ∈ range (m + 1), (grad t (x t) i) ^ 2 / √(s (t + 1) i) := by
        have hterm (t : ℕ) : (dual t (grad t (x t))) ^ 2 =
            ∑ i : ι, γ * ((grad t (x t) i) ^ 2 / √(s (t + 1) i)) := by
          rw [sq_sqrt (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw_nn t i))]
          refine sum_congr rfl fun i _ => ?_
          dsimp only [w]
          rw [div_div_eq_mul_div]
          ring
        simp only [hterm]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, ← mul_assoc]
        ring
      rw [hsq_eq]
      refine sum_le_sum fun i _ => ?_
      have hcs := sum_div_sqrt_cumsum_le (a := fun t => (grad t (x t) i) ^ 2)
        (fun _ => sq_nonneg _) hε (m + 1)
      have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg hγ.le zero_le_two)
      simpa only [s] using hmul.trans_eq (by ring)
    have hrhs : ∑ i : ι, (D i) ^ 2 / (2 * γ) * √(s (m + 1) i) +
        ∑ i : ι, γ * (√(s (m + 1) i) - √ε) =
        ∑ i : ι, ((D i) ^ 2 / (2 * γ) + γ) * √(s (m + 1) i) - γ * (Fintype.card ι : ℝ) * √ε := by
      rw [← sum_add_distrib]
      have h1 : ∑ i : ι, ((D i) ^ 2 / (2 * γ) * √(s (m + 1) i) + γ * (√(s (m + 1) i) - √ε)) =
          ∑ i : ι, (((D i) ^ 2 / (2 * γ) + γ) * √(s (m + 1) i) - γ * √ε) :=
        sum_congr rfl fun i _ => by ring
      rw [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      ring
    linarith

/-- **Optimally scaled general diagonal `AdaGrad` on an `ℓ∞`-bounded convex domain**: whenever
`|a i - b i| ≤ D` for all `a, b ∈ K` and `i : ι` with `D > 0`, choosing `γ = D / √2` gives
`√2 * D * ∑ i, √(ε + ∑ t < T, (grad t (x t) i) ^ 2) - D / √2 * card ι * √ε`. -/
theorem adaGradDiag_regret_le_optimal {ι : Type*} [Fintype ι] {K : Set (EuclideanSpace ℝ ι)}
    {D ε : ℝ} (hD0 : 0 < D) (hD : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hε : 0 ≤ ε)
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {grad : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι}
    (hx₀ : x 0 ∈ K) (hu : u ∈ K) (T : ℕ)
    (hstep : ∀ t < T, IsAdaptiveOMDStep K
      (fun z => WithLp.toLp 2 fun i =>
        (√(ε + ∑ k ∈ range (t + 1), (grad k (x k) i) ^ 2) / (D / √2)) * z i)
      (grad t (x t)) (x t) (x (t + 1)))
    (hsub : ∀ t < T, ∀ a ∈ K, ∀ b ∈ K, f t a + ⟪grad t a, b - a⟫ ≤ f t b) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      √2 * D * ∑ i : ι, √(ε + ∑ t ∈ range T, (grad t (x t) i) ^ 2) -
        D / √2 * (Fintype.card ι : ℝ) * √ε := by
  have heq : D ^ 2 / (2 * (D / √2)) + D / √2 = √2 * D := by
    field_simp; nlinarith [mul_self_sqrt zero_le_two]
  have h := adaGradDiag_regret_le (D := fun _ => D) hD hx₀ hu
    (div_pos hD0 (sqrt_pos.mpr two_pos)) hε T hstep hsub
  simpa only [heq, ← mul_sum] using h

/-- One-dimensional projection clamping a real number into `[a, b]`. -/
@[expose] def clampProj (a b z : ℝ) : ℝ := min (max z a) b

/-- `clampProj a b` is a Pythagorean projection onto `Set.Icc a b` whenever `a ≤ b`. -/
theorem isPythagoreanProjection_clampProj {a b : ℝ} (hab : a ≤ b) :
    IsPythagoreanProjection (Set.Icc a b) (clampProj a b) where
  mem _ := ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
  norm_sub_le y z := fun ⟨hza, hzb⟩ => by
    have hmin := abs_min_sub_min_le_max (max y a) b (max z a) b
    rw [sub_self b, abs_zero, max_eq_left (abs_nonneg (max y a - max z a))] at hmin
    simpa only [Real.norm_eq_abs, clampProj, max_eq_left hza, min_eq_left hzb] using
      hmin.trans (abs_max_sub_max_le_abs y z a)

private theorem clampProj_opt {a b y z : ℝ} (hab : a ≤ b) (hz : z ∈ Set.Icc a b) :
    0 ≤ (clampProj a b y - y) * (z - clampProj a b y) := by
  dsimp only [clampProj]
  rcases le_total y a with hya | hay
  · rw [max_eq_right hya, min_eq_left hab]
    exact mul_nonneg (by linarith) (by linarith [hz.1])
  · rw [max_eq_left hay]
    rcases le_total y b with hyb | hby
    · rw [min_eq_left hyb, sub_self, zero_mul]
    · rw [min_eq_right hby]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hz.2])

/-- State of coordinate-wise diagonal `AdaGrad` on an axis-aligned box over `ι`. -/
structure AdaGradBoxState (ι : Type*) where
  /-- Current iterate `ι → ℝ`. -/
  point : ι → ℝ
  /-- Per-coordinate accumulated sum `ε + ∑ s < t, (grad s (point s) i) ^ 2`. -/
  sqGradSum : ι → ℝ

/-- Axis-aligned box `∏ i, [l i, r i]`. -/
abbrev Box {ι : Type*} (l r : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, l i ≤ x i ∧ x i ≤ r i}

/-- Full causal state sequence of diagonal `AdaGrad` on the box `Box l r` with scale `γ` and
offset `ε` [Hazan2022]. -/
noncomputable def adaGradBoxState {ι : Type*} (l r : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (x₀ : ι → ℝ) : ℕ → AdaGradBoxState ι
  | 0 => ⟨x₀, fun _ => ε⟩
  | t + 1 =>
    let st := adaGradBoxState l r grad γ ε x₀ t
    let g := grad t st.point
    let s' := fun i => st.sqGradSum i + (g i) ^ 2
    ⟨fun i => clampProj (l i) (r i) (st.point i - (γ / √(s' i)) * g i), s'⟩

/-- Iterate sequence of coordinate-wise diagonal `AdaGrad` on `Box l r`. -/
noncomputable def adaGradBox {ι : Type*} (l r : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (adaGradBoxState l r grad γ ε x₀ t).point

theorem adaGradBox_mem {ι : Type*} {l r : ι → ℝ} (hlr : ∀ i, l i ≤ r i)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Box l r) (t : ℕ) :
    adaGradBox l r grad γ ε x₀ t ∈ Box l r :=
  match t with
  | 0 => hx₀
  | _ + 1 => fun i => (isPythagoreanProjection_clampProj (hlr i)).mem _

private theorem adaGradBoxSqSum_eq {ι : Type*} (l r : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (x₀ : ι → ℝ) (i : ι) (t : ℕ) :
    (adaGradBoxState l r grad γ ε x₀ t).sqGradSum i =
      ε + ∑ s ∈ range t, (grad s (adaGradBox l r grad γ ε x₀ s) i) ^ 2 := by
  induction t with
  | zero => simp [adaGradBoxState]
  | succ t ih =>
    change (adaGradBoxState l r grad γ ε x₀ t).sqGradSum i +
        (grad t (adaGradBox l r grad γ ε x₀ t) i) ^ 2 = _
    rw [ih, sum_range_succ, add_assoc]

/-- **Diagonal `AdaGrad` regret on an axis-aligned box** [Hazan2022]: each coordinate runs an
independent adaptive step size `γ / √(ε + ∑ s ≤ t, (grad s (x s) i) ^ 2)`. With no prior bound
on the gradient norms, the regret decomposes per coordinate as
`∑ i, ((r i - l i) ^ 2 / (2 * γ) + γ) * √(ε + ∑ t < T, (grad t (x t) i) ^ 2) - γ * card ι * √ε`.
-/
theorem adaGradBox_regret_le {ι : Type*} [Fintype ι] {l r : ι → ℝ} (hlr : ∀ i, l i ≤ r i)
    {f : ℕ → (ι → ℝ) → ℝ} {grad : ℕ → (ι → ℝ) → (ι → ℝ)} {x₀ u : ι → ℝ}
    (hx₀ : x₀ ∈ Box l r) (hu : u ∈ Box l r) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hsub : ∀ t, ∀ x ∈ Box l r, ∀ y ∈ Box l r,
      f t x + ∑ i : ι, grad t x i * (y i - x i) ≤ f t y)
    (T : ℕ) :
    ∑ t ∈ range T, (f t (adaGradBox l r grad γ ε x₀ t) - f t u) ≤
      ∑ i : ι, ((r i - l i) ^ 2 / (2 * γ) + γ) *
          √(ε + ∑ t ∈ range T, (grad t (adaGradBox l r grad γ ε x₀ t) i) ^ 2) -
        γ * (Fintype.card ι : ℝ) * √ε := by
  let K : Set (EuclideanSpace ℝ ι) := {z | z.ofLp ∈ Box l r}
  let x : ℕ → EuclideanSpace ℝ ι := fun t => WithLp.toLp 2 (adaGradBox l r grad γ ε x₀ t)
  have hbase := adaGradDiag_regret_le (K := K) (D := fun i => r i - l i)
    (fun a ha b hb i => abs_le.mpr ⟨by linarith [(ha i).1, (hb i).2],
      by linarith [(ha i).2, (hb i).1]⟩)
    (f := fun t z => f t z.ofLp) (grad := fun t z => WithLp.toLp 2 (grad t z.ofLp))
    (x := x) (u := WithLp.toLp 2 u) hx₀ hu hγ hε (T := T)
    (fun t _ => by
      refine ⟨adaGradBox_mem hlr grad γ ε hx₀ (t + 1), fun v hv => ?_⟩
      rw [euclideanSpace_inner_eq]
      refine sum_nonneg fun i _ => ?_
      set s_i := ε + ∑ k ∈ range (t + 1), (grad k (adaGradBox l r grad γ ε x₀ k) i) ^ 2
      set g_i := grad t (adaGradBox l r grad γ ε x₀ t) i
      have hs_nn : 0 ≤ s_i := add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _)
      have hs_eq : (adaGradBoxState l r grad γ ε x₀ (t + 1)).sqGradSum i = s_i :=
        adaGradBoxSqSum_eq l r grad γ ε x₀ i (t + 1)
      have hx_succ : adaGradBox l r grad γ ε x₀ (t + 1) i =
          clampProj (l i) (r i) (adaGradBox l r grad γ ε x₀ t i - (γ / √s_i) * g_i) := by
        change clampProj (l i) (r i) (adaGradBox l r grad γ ε x₀ t i -
          (γ / √((adaGradBoxState l r grad γ ε x₀ (t + 1)).sqGradSum i)) * g_i) = _
        rw [hs_eq]
      change 0 ≤ (g_i + ((√s_i / γ) * adaGradBox l r grad γ ε x₀ (t + 1) i -
          (√s_i / γ) * adaGradBox l r grad γ ε x₀ t i)) *
        (v i - adaGradBox l r grad γ ε x₀ (t + 1) i)
      rcases hs_nn.eq_or_lt with hzero | hpos
      · have hs_prev : 0 ≤ ε + ∑ k ∈ range t, (grad k (adaGradBox l r grad γ ε x₀ k) i) ^ 2 :=
          add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _)
        have hsq0 : g_i ^ 2 = 0 := by
          have hs_split : s_i =
              (ε + ∑ k ∈ range t, (grad k (adaGradBox l r grad γ ε x₀ k) i) ^ 2) + g_i ^ 2 := by
            simp only [s_i, sum_range_succ, add_assoc]; rfl
          linarith [sq_nonneg g_i]
        simp [sq_eq_zero_iff.mp hsq0, ← hzero]
      · have hrt : 0 < √s_i := sqrt_pos.mpr hpos
        have hw_pos : 0 < √s_i / γ := div_pos hrt hγ
        have hrewrite :
            g_i + ((√s_i / γ) * adaGradBox l r grad γ ε x₀ (t + 1) i -
              (√s_i / γ) * adaGradBox l r grad γ ε x₀ t i) =
            (√s_i / γ) * (adaGradBox l r grad γ ε x₀ (t + 1) i -
              (adaGradBox l r grad γ ε x₀ t i - (γ / √s_i) * g_i)) := by
          field_simp
          ring
        rw [hrewrite, mul_assoc, hx_succ]
        exact mul_nonneg hw_pos.le (clampProj_opt (hlr i) (hv i)))
    (fun t _ a ha b hb => by
      rw [euclideanSpace_inner_eq]
      exact hsub t a.ofLp ha b.ofLp hb)
  simpa only [x] using hbase

/-- **Optimally scaled diagonal `AdaGrad` on an `ℓ∞`-bounded box**: when `r i - l i ≤ D` for
every coordinate `i : ι` with `D > 0`, choosing `γ = D / √2` gives
`√2 * D * ∑ i, √(ε + ∑ t < T, (grad t (x t) i) ^ 2) - D / √2 * card ι * √ε`. -/
theorem adaGradBox_regret_le_optimal {ι : Type*} [Fintype ι] {l r : ι → ℝ} (hlr : ∀ i, l i ≤ r i)
    {D ε : ℝ} (hD0 : 0 < D) (hwidth : ∀ i, r i - l i ≤ D) (hε : 0 ≤ ε)
    {f : ℕ → (ι → ℝ) → ℝ} {grad : ℕ → (ι → ℝ) → (ι → ℝ)} {x₀ u : ι → ℝ}
    (hx₀ : x₀ ∈ Box l r) (hu : u ∈ Box l r)
    (hsub : ∀ t, ∀ x ∈ Box l r, ∀ y ∈ Box l r,
      f t x + ∑ i : ι, grad t x i * (y i - x i) ≤ f t y)
    (T : ℕ) :
    ∑ t ∈ range T, (f t (adaGradBox l r grad (D / √2) ε x₀ t) - f t u) ≤
      √2 * D * ∑ i : ι, √(ε + ∑ t ∈ range T,
          (grad t (adaGradBox l r grad (D / √2) ε x₀ t) i) ^ 2) -
        D / √2 * (Fintype.card ι : ℝ) * √ε := by
  have h := adaGradBox_regret_le hlr (f := f) (grad := grad) hx₀ hu
    (div_pos hD0 (sqrt_pos.mpr two_pos)) hε hsub T
  have hterm (i : ι) : (r i - l i) ^ 2 / (2 * (D / √2)) + D / √2 ≤ √2 * D := by
    have hsq : (r i - l i) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hlr i)) (hwidth i) 2
    calc (r i - l i) ^ 2 / (2 * (D / √2)) + D / √2
        ≤ D ^ 2 / (2 * (D / √2)) + D / √2 := by gcongr
      _ = √2 * D := by field_simp; nlinarith [mul_self_sqrt zero_le_two]
  calc ∑ t ∈ range T, (f t (adaGradBox l r grad (D / √2) ε x₀ t) - f t u)
      ≤ ∑ i : ι, ((r i - l i) ^ 2 / (2 * (D / √2)) + D / √2) *
            √(ε + ∑ t ∈ range T, (grad t (adaGradBox l r grad (D / √2) ε x₀ t) i) ^ 2) -
          D / √2 * (Fintype.card ι : ℝ) * √ε := h
    _ ≤ ∑ i : ι, (√2 * D) *
            √(ε + ∑ t ∈ range T, (grad t (adaGradBox l r grad (D / √2) ε x₀ t) i) ^ 2) -
          D / √2 * (Fintype.card ι : ℝ) * √ε := by
        gcongr with i
        exact hterm i
    _ = √2 * D * ∑ i : ι, √(ε + ∑ t ∈ range T,
            (grad t (adaGradBox l r grad (D / √2) ε x₀ t) i) ^ 2) -
          D / √2 * (Fintype.card ι : ℝ) * √ε := by rw [← mul_sum]

end DiagonalAdaGrad

end Cslib.MachineLearning.OnlineLearning.OCO
