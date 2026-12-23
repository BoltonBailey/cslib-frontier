/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.DynamicRegret
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

* `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNorm_dynamic_regret_le_weighted`,
  `Cslib.MachineLearning.OnlineLearning.OCO.adaGradNorm_dynamic_regret_le`: data-dependent dynamic
  regret bounds against any comparator sequence `u : ℕ → E` in `K`, pricing each move at the
  inverse step size `√(adaGradNormSqSum ... (t + 1)) / γ` of that round (or bounding by
  `pathLength u T` at the terminal scale).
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

private theorem eq_zero_of_add_sq_eq_zero {s a : ℝ} (hs : 0 ≤ s) (h0 : s + a ^ 2 = 0) : a = 0 :=
  sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg_left hs (sq_nonneg a)).mp h0).2

private theorem eq_zero_of_cumsum_sq_eq_zero {ε : ℝ} {a : ℕ → ℝ} {t : ℕ}
    (hε : 0 ≤ ε) (h0 : ε + ∑ k ∈ range (t + 1), (a k) ^ 2 = 0) : a t = 0 :=
  eq_zero_of_add_sq_eq_zero (add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _))
    (by simpa only [sum_range_succ, add_assoc] using h0)

private theorem eq_zero_of_sqrt_cumsum_sq_div_eq_zero {ε γ : ℝ} {a : ℕ → ℝ} {t : ℕ}
    (hε : 0 ≤ ε) (hγ : γ ≠ 0)
    (h0 : √(ε + ∑ k ∈ range (t + 1), (a k) ^ 2) / γ = 0) : a t = 0 :=
  eq_zero_of_cumsum_sq_eq_zero hε <|
    (sqrt_eq_zero (add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _))).mp
      ((div_eq_zero_iff.mp h0).resolve_right hγ)

private theorem optimal_scale_eq {D : ℝ} (hD0 : 0 < D) :
    D ^ 2 / (2 * (D / √2)) + D / √2 = √2 * D := by
  field_simp
  nlinarith [mul_self_sqrt zero_le_two]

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
  | succ t ih => rw [adaGradNormSqSum_succ, ih, sum_range_succ, add_assoc]

theorem adaGradNorm_mem {K : Set E} {proj : E → E} (hP : IsPythagoreanProjection K proj)
    {x₀ : E} (hx₀ : x₀ ∈ K) (grad : ℕ → E → E) (γ ε : ℝ) (t : ℕ) :
    adaGradNorm proj grad γ ε x₀ t ∈ K :=
  match t with
  | 0 => hx₀
  | _ + 1 => hP.mem _

/-- Linearized dynamic regret for scalar `AdaGrad-Norm` with each comparator move priced at the
inverse step size `√(adaGradNormSqSum ... (t + 1)) / γ` of the corresponding update. No movement
after the last round is charged. -/
theorem adaGradNorm_dynamic_sum_inner_le_weighted {K : Set E} {proj : E → E}
    (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K) {D γ ε : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {grad : ℕ → E → E} {u : ℕ → E} (T : ℕ) (hu : ∀ t < T, u t ∈ K) :
    ∑ t ∈ range T, ⟪grad t (adaGradNorm proj grad γ ε x₀ t),
        adaGradNorm proj grad γ ε x₀ t - u t⟫ ≤
      (D ^ 2 / (2 * γ) + γ) * √(adaGradNormSqSum proj grad γ ε x₀ T) +
        D / γ * ∑ t ∈ range (T - 1),
          √(adaGradNormSqSum proj grad γ ε x₀ (t + 1)) * ‖u (t + 1) - u t‖ -
        γ * √ε := by
  set x := adaGradNorm proj grad γ ε x₀
  set S := adaGradNormSqSum proj grad γ ε x₀
  cases T with
  | zero =>
    simp only [S, range_zero, sum_empty, adaGradNormSqSum_zero, Nat.zero_sub, mul_zero, add_zero,
      add_mul, add_sub_cancel_right]
    positivity
  | succ T =>
    have hd (t s : ℕ) (hs : s < T + 1) : ‖x t - u s‖ ≤ D :=
      hD _ (adaGradNorm_mem hP hx₀ grad γ ε t) _ (hu s hs)
    let w (t : ℕ) := √(S (t + 1)) / γ
    have hbase := bregman_scaled_dynamic_sum_inner_le
      (ψ₀ := fun z : E => ‖z‖ ^ 2 / 2) (gradψ₀ := id) (w := w)
      (g := fun t => grad t (x t)) (x := x) (u := u)
      (stab := fun t => (γ / 2) * (‖grad t (x t)‖ ^ 2 / √(S (t + 1))))
      (drift := fun t => D / γ * (√(S (t + 1)) * ‖u (t + 1) - u t‖))
      (D := D ^ 2 / 2) T (div_nonneg (sqrt_nonneg _) hγ.le)
      (fun t _ =>
        div_le_div_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) hγ.le)
      (bregmanDiv_sq_norm_half (u T) (x (T + 1)) ▸ div_nonneg (sq_nonneg _) zero_le_two)
      (fun t ht => (bregmanDiv_sq_norm_half (u t) (x t) ▸ norm_sub_rev (u t) (x t) ▸
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hd t t (Nat.lt_succ_of_le ht)) 2) zero_le_two))
      (fun t ht => (mul_le_mul_of_nonneg_left (by
          simp only [bregmanDiv_sq_norm_half, norm_sub_rev _ (x (t + 1)), ← sub_div]
          exact div_le_div_of_nonneg_right (norm_sub_sq_sub_le
            (hd (t + 1) t (Nat.lt_succ_of_lt ht)) (hd (t + 1) (t + 1) (Nat.succ_lt_succ ht)))
            zero_le_two) (div_nonneg (sqrt_nonneg _) hγ.le)).trans_eq (by ring))
      (fun t ht => (projected_step_bregman_le hP (x := x t) (g := grad t (x t)) (w := w t)
          (hu t (Nat.lt_succ_of_le ht)) (div_nonneg (sqrt_nonneg _) hγ.le) fun hw0 =>
            norm_eq_zero.mp <| eq_zero_of_sqrt_cumsum_sq_div_eq_zero (a := fun s => ‖grad s (x s)‖)
              hε hγ.ne' (by simpa only [w, S, adaGradNormSqSum_eq] using hw0)).trans_eq <| by
        simp only [w, x, S, id_eq, div_div_eq_mul_div, one_mul, ← adaGradNorm_succ]
        ring)
    have hsum : ∑ t ∈ range (T + 1), ‖grad t (x t)‖ ^ 2 / √(S (t + 1)) ≤
        2 * (√(S (T + 1)) - √ε) := by
      simpa only [x, S, ← adaGradNormSqSum_eq] using
        sum_div_sqrt_cumsum_le (fun t => sq_nonneg ‖grad t (x t)‖) hε (T + 1)
    rw [← mul_sum, ← mul_sum] at hbase
    rw [Nat.add_sub_cancel]
    linarith [mul_le_mul_of_nonneg_left hsum (div_nonneg hγ.le zero_le_two),
      show w T * (D ^ 2 / 2) + γ / 2 * (2 * (√(S (T + 1)) - √ε)) =
        (D ^ 2 / (2 * γ) + γ) * √(S (T + 1)) - γ * √ε by
          dsimp only [w]
          ring]

/-- **Weighted dynamic regret of `AdaGrad-Norm`**: without knowing a gradient bound `G` or horizon
`T`, scalar `AdaGrad-Norm` charges each comparator move `‖u (t + 1) - u t‖` at the inverse step
size `√(adaGradNormSqSum ... (t + 1)) / γ` at round `t` rather than at the terminal scale. -/
theorem adaGradNorm_dynamic_regret_le_weighted {K : Set E} {proj : E → E} {f : ℕ → E → ℝ}
    {grad : ℕ → E → E} (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K)
    {D γ ε : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {u : ℕ → E} (T : ℕ)
    (hsub : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, f t x + ⟪grad t x, y - x⟫ ≤ f t y)
    (hu : ∀ t < T, u t ∈ K) :
    ∑ t ∈ range T, (f t (adaGradNorm proj grad γ ε x₀ t) - f t (u t)) ≤
      (D ^ 2 / (2 * γ) + γ) * √(adaGradNormSqSum proj grad γ ε x₀ T) +
        D / γ * ∑ t ∈ range (T - 1),
          √(adaGradNormSqSum proj grad γ ε x₀ (t + 1)) * ‖u (t + 1) - u t‖ -
        γ * √ε :=
  (sum_le_sum fun t ht => by
      simpa only [sub_zero] using sub_le_inner_sub_of_add_inner_add_le (c := 0)
        (by simpa only [add_zero] using
          hsub t (mem_range.mp ht) _ (adaGradNorm_mem hP hx₀ grad γ ε t) _ (hu t (mem_range.mp ht)))
    ).trans (adaGradNorm_dynamic_sum_inner_le_weighted hP hx₀ hD hγ hε T hu)

private theorem adaGradNorm_weighted_bound_le {proj : E → E} {grad : ℕ → E → E}
    {D γ ε : ℝ} (hD0 : 0 ≤ D) (hγ : 0 < γ) (x₀ : E) (u : ℕ → E) (T : ℕ) :
    (D ^ 2 / (2 * γ) + γ) * √(adaGradNormSqSum proj grad γ ε x₀ T) +
        D / γ * ∑ t ∈ range (T - 1),
          √(adaGradNormSqSum proj grad γ ε x₀ (t + 1)) * ‖u (t + 1) - u t‖ - γ * √ε ≤
      (D ^ 2 / (2 * γ) + D / γ * pathLength u T + γ) *
        √(ε + ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad γ ε x₀ t)‖ ^ 2) - γ * √ε := by
  let S := adaGradNormSqSum proj grad γ ε x₀
  have hpath : ∑ t ∈ range (T - 1), √(S (t + 1)) * ‖u (t + 1) - u t‖ ≤
      √(S T) * pathLength u T :=
    (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt ((monotone_nat_of_le_succ fun k => le_add_of_nonneg_right (sq_nonneg _) :
        Monotone S) (Nat.succ_le_of_lt (Nat.lt_of_lt_pred (mem_range.mp ht)))))
      (norm_nonneg _)).trans_eq (mul_sum _ _ _).symm
  rw [← adaGradNormSqSum_eq proj grad γ ε x₀ T]
  linarith [mul_le_mul_of_nonneg_left hpath (div_nonneg hD0 hγ.le)]

/-- Linearized dynamic regret bound for scalar `AdaGrad-Norm` against any sequence of comparators
`u : ℕ → E` in `K`. -/
theorem adaGradNorm_dynamic_sum_inner_le {K : Set E} {proj : E → E}
    (hP : IsPythagoreanProjection K proj) {x₀ : E} (hx₀ : x₀ ∈ K) {D γ ε : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {grad : ℕ → E → E} {u : ℕ → E} (hu : ∀ t, u t ∈ K) (T : ℕ) :
    ∑ t ∈ range T, ⟪grad t (adaGradNorm proj grad γ ε x₀ t),
        adaGradNorm proj grad γ ε x₀ t - u t⟫ ≤
      (D ^ 2 / (2 * γ) + D / γ * pathLength u T + γ) *
        √(ε + ∑ t ∈ range T, ‖grad t (adaGradNorm proj grad γ ε x₀ t)‖ ^ 2) - γ * √ε :=
  (adaGradNorm_dynamic_sum_inner_le_weighted hP hx₀ hD hγ hε T fun t _ => hu t).trans
    (adaGradNorm_weighted_bound_le ((norm_nonneg _).trans (hD x₀ hx₀ x₀ hx₀)) hγ x₀ u T)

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
  (adaGradNorm_dynamic_regret_le_weighted hP hx₀ hD hγ hε T (fun t _ => hsub t)
      fun t _ => hu t).trans
    (adaGradNorm_weighted_bound_le ((norm_nonneg _).trans (hD x₀ hx₀ x₀ hx₀)) hγ x₀ u T)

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
  simpa only [optimal_scale_eq hD0] using adaGradNorm_regret_le (f := f) (grad := grad) hP hx₀ hD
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
      (T : ℝ) * G ^ 2 :=
    (sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _)
      (hG t _ (adaGradNorm_mem hP hx₀ grad (D / √2) 0 t)) 2).trans_eq (by simp)
  exact h.trans <| (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hsum) (by positivity)).trans_eq <| by
    rw [sqrt_mul (Nat.cast_nonneg T), sqrt_sq hG0]
    ring

end AdaGradNorm

section DiagonalAdaGrad

private theorem euclideanSpace_inner_eq {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) : ⟪a, b⟫ = ∑ i : ι, a i * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine sum_congr rfl fun i _ => mul_comm _ _

private theorem inner_diagWeight {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a b : EuclideanSpace ℝ ι) :
    ⟪(WithLp.toLp 2 fun i => w i * a i), b⟫ =
      ⟪WithLp.toLp 2 fun i => √(w i) * a i, WithLp.toLp 2 fun i => √(w i) * b i⟫ := by
  rw [euclideanSpace_inner_eq, euclideanSpace_inner_eq]
  refine sum_congr rfl fun i _ => ?_
  linear_combination (a i * b i) * (mul_self_sqrt (hw i)).symm

private theorem bregmanDiv_diagQuad {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (a b : EuclideanSpace ℝ ι) :
    bregmanDiv (fun z : EuclideanSpace ℝ ι => (1 / 2) * ∑ i : ι, w i * (z i) ^ 2)
      (fun z => WithLp.toLp 2 fun i => w i * z i) a b =
      (1 / 2) * ∑ i : ι, w i * (a i - b i) ^ 2 := by
  rw [bregmanDiv, euclideanSpace_inner_eq]
  sum_ring [WithLp.ofLp_toLp, PiLp.sub_apply]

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
        map_add' := fun _ _ => PiLp.ext fun i => mul_add _ _ _
        map_smul' := fun _ _ => PiLp.ext fun i => (mul_left_comm _ _ _).symm
        left_inv := fun z => PiLp.ext fun i =>
          mul_div_cancel_left₀ (z i) (sqrt_pos.mpr (hw i)).ne'
        right_inv := fun z => PiLp.ext fun i =>
          mul_div_cancel₀ (z i) (sqrt_pos.mpr (hw i)).ne' }
  refine ⟨L.symm (metricProjection (L '' K) (L (WithLp.toLp 2 fun i => x i - g i / w i))),
    isAdaptiveOMDStep_conjMetricProjection hne hc hK L
      (fun z => WithLp.toLp 2 fun i => w i * z i) (inner_diagWeight fun i => (hw i).le) ?_⟩
  ext i
  simp only [PiLp.sub_apply]
  field_simp [(hw i).ne']

/-- Dual-primal Cauchy–Schwarz inequality for diagonal nonnegative weights `w`, handling zero
weights when the corresponding dual coordinate vanishes. -/
private theorem diag_inner_le_dual_mul_primal {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (g v : EuclideanSpace ℝ ι) (h0 : ∀ i, w i = 0 → g i = 0) :
    ⟪g, v⟫ ≤ √(∑ i : ι, (g i) ^ 2 / w i) * √(∑ i : ι, w i * (v i) ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i))]
  refine Real.le_sqrt_of_sq_le ?_
  rw [euclideanSpace_inner_eq, sum_congr rfl (g := fun i => (g i / √(w i)) * (√(w i) * v i))
    fun i _ => (hw i).eq_or_lt.elim (fun hw0 => by simp [h0 i hw0.symm]) fun hpos => by
      have hrt : √(w i) ≠ 0 := (sqrt_pos.mpr hpos).ne'
      field_simp]
  exact (Finset.sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq <| by
    congr 1 <;> exact sum_congr rfl fun i _ => by simp only [div_pow, mul_pow, sq_sqrt (hw i)]

/-- Telescoping diagonal quadratic potential bound for nondecreasing nonnegative coordinate weights
`w t i` and coordinate-bounded errors `(u i - x t i) ^ 2 ≤ (D i) ^ 2`. -/
private theorem diag_quad_telescope_le {ι : Type*} [Fintype ι] {w : ℕ → ι → ℝ}
    {u : EuclideanSpace ℝ ι} {x : ℕ → EuclideanSpace ℝ ι} {D : ι → ℝ} {m : ℕ}
    (hw0 : ∀ i, 0 ≤ w 0 i) (hmono : ∀ t < m, ∀ i, w t i ≤ w (t + 1) i)
    (hsq : ∀ t ≤ m, ∀ i, (u i - x t i) ^ 2 ≤ (D i) ^ 2) :
    (1 / 2) * ∑ i : ι, w 0 i * (u i - x 0 i) ^ 2 +
      ∑ t ∈ range m,
        ((1 / 2) * ∑ i : ι, w (t + 1) i * (u i - x (t + 1) i) ^ 2 -
          (1 / 2) * ∑ i : ι, w t i * (u i - x (t + 1) i) ^ 2) ≤
      (1 / 2) * ∑ i : ι, w m i * (D i) ^ 2 := by
  calc _ = (1 / 2) * ∑ i : ι, (w 0 i * (u i - x 0 i) ^ 2 +
        ∑ t ∈ range m, (w (t + 1) i - w t i) * (u i - x (t + 1) i) ^ 2) := by sum_ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      (add_le_add (mul_le_mul_of_nonneg_left (hsq 0 (Nat.zero_le _) i) (hw0 i))
        (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (hsq (t + 1) (mem_range.mp ht) i)
          (sub_nonneg.mpr (hmono t (mem_range.mp ht) i)))).trans_eq
        (by
          rw [← sum_mul, sum_range_sub (fun t => w t i) m]
          ring)) (by norm_num)

/-- Monotone diagonal-quadratic OMD regret bound over `m + 1` rounds. -/
private theorem omd_diagQuad_regret_le {ι : Type*} [Fintype ι] {K : Set (EuclideanSpace ℝ ι)}
    {D : ι → ℝ} (hD : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D i)
    {w : ℕ → ι → ℝ} {m : ℕ} (hw0 : ∀ i, 0 ≤ w 0 i)
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {grad : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : ℕ → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι}
    (hx₀ : x 0 ∈ K) (hu : u ∈ K)
    (hmono : ∀ t < m, ∀ i, w t i ≤ w (t + 1) i)
    (hzero : ∀ t < m + 1, ∀ i, w t i = 0 → grad t (x t) i = 0)
    (hstep : ∀ t < m + 1, IsAdaptiveOMDStep K
      (fun z => WithLp.toLp 2 fun i => w t i * z i) (grad t (x t)) (x t) (x (t + 1)))
    (hsub : ∀ t < m + 1, ∀ a ∈ K, ∀ b ∈ K, f t a + ⟪grad t a, b - a⟫ ≤ f t b) :
    ∑ t ∈ range (m + 1), (f t (x t) - f t u) ≤
      (1 / 2) * ∑ i : ι, w m i * (D i) ^ 2 +
        (1 / 2) * ∑ t ∈ range (m + 1), ∑ i : ι, (grad t (x t) i) ^ 2 / w t i := by
  have hw : ∀ t < m + 1, ∀ i, 0 ≤ w t i := fun t ht i => by
    induction t with
    | zero => exact hw0 i
    | succ k ih => exact (ih (by omega)).trans (hmono k (by omega) i)
  have hx_mem : ∀ t ≤ m + 1, x t ∈ K := fun | 0, _ => hx₀ | t + 1, ht => (hstep t (by omega)).1
  have hbase := omd_adaptive_regret_le (K := K)
    (ψ := fun t z => (1 / 2) * ∑ i : ι, w t i * (z i) ^ 2)
    (gradψ := fun t z => WithLp.toLp 2 fun i => w t i * z i)
    (primal := fun t v => √(∑ i : ι, w t i * (v i) ^ 2))
    (dual := fun t a => √(∑ i : ι, (a i) ^ 2 / w t i))
    (μ := fun _ _ _ => 0) (f := f) (g := fun t => grad t (x t)) (x := x)
    (u := fun _ => u) (m + 1) (fun _ _ => hu) (fun h => absurd h (Nat.succ_ne_zero m))
    (fun _ => bregmanDiv_diagQuad (w m) u (x (m + 1)) ▸ mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => mul_nonneg (hw m (Nat.lt_succ_self m) i) (sq_nonneg _)))
    (fun t ht => diag_inner_le_dual_mul_primal (hw t ht) _ _ (hzero t ht))
    (fun t ht => by
      simp only [bregmanDiv_diagQuad, sq_sqrt (sum_nonneg fun i _ =>
        mul_nonneg (hw t ht i) (sq_nonneg _)), PiLp.sub_apply, sub_sq_comm]
      exact le_rfl)
    hstep (fun t hlt => by
      simpa only [sub_zero] using sub_le_inner_sub_of_add_inner_add_le (c := 0)
        (by simpa only [add_zero] using hsub t hlt (x t) (hx_mem t hlt.le) u hu))
  simp only [Nat.add_sub_cancel, sum_const_zero, sub_zero, bregmanDiv_diagQuad] at hbase
  rw [sum_congr rfl fun t ht =>
    sq_sqrt (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw t (mem_range.mp ht) i))] at hbase
  linarith [diag_quad_telescope_le hw0 hmono (x := x) (u := u) (D := D)
    fun t ht i => (sq_abs (u i - x t i)) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hD u hu (x t) (hx_mem t (by omega)) i) 2]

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
    simp only [range_zero, sum_empty, add_zero, add_mul, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    linarith [sum_nonneg fun i (_ : i ∈ univ) => show 0 ≤ (D i) ^ 2 / (2 * γ) * √ε by positivity]
  | succ m =>
    let w (t : ℕ) (i : ι) := √(ε + ∑ k ∈ range (t + 1), (grad k (x k) i) ^ 2) / γ
    have hbase := omd_diagQuad_regret_le hD (w := w) (m := m)
      (fun _ => div_nonneg (sqrt_nonneg _) hγ.le) hx₀ hu
      (fun t _ i => div_le_div_of_nonneg_right (sqrt_le_sqrt (by
        rw [sum_range_succ (n := t + 1), ← add_assoc]
        exact le_add_of_nonneg_right (sq_nonneg _))) hγ.le)
      (fun _ _ _ hw0 => eq_zero_of_sqrt_cumsum_sq_div_eq_zero hε hγ.ne' hw0) hstep hsub
    have hstab : (1 / 2) * ∑ t ∈ range (m + 1), ∑ i : ι, (grad t (x t) i) ^ 2 / w t i ≤
        ∑ i : ι, γ * (√(ε + ∑ t ∈ range (m + 1), (grad t (x t) i) ^ 2) - √ε) := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [show (1 / 2 : ℝ) * ∑ t ∈ range (m + 1), (grad t (x t) i) ^ 2 / w t i =
          (γ / 2) * ∑ t ∈ range (m + 1), (grad t (x t) i) ^ 2 /
            √(ε + ∑ k ∈ range (t + 1), (grad k (x k) i) ^ 2) by sum_ring [w, div_div_eq_mul_div]]
      linarith [mul_le_mul_of_nonneg_left (sum_div_sqrt_cumsum_le
        (a := fun t => (grad t (x t) i) ^ 2) (fun _ => sq_nonneg _) hε (m + 1))
        (div_nonneg hγ.le zero_le_two)]
    refine (hbase.trans (add_le_add le_rfl hstab)).trans_eq ?_
    sum_ring [w, mul_sub]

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
  simpa only [optimal_scale_eq hD0, ← mul_sum] using
    adaGradDiag_regret_le (D := fun _ => D) hD hx₀ hu
      (div_pos hD0 (sqrt_pos.mpr two_pos)) hε T hstep hsub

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

private theorem clampProj_adagrad_opt {a b x g z γ s : ℝ} (hab : a ≤ b)
    (hz : z ∈ Set.Icc a b) (hγ : 0 < γ) (hs : 0 ≤ s) (h0 : s = 0 → g = 0) :
    0 ≤ (g + (√s / γ * clampProj a b (x - (γ / √s) * g) - √s / γ * x)) *
      (z - clampProj a b (x - (γ / √s) * g)) := by
  rcases hs.eq_or_lt with rfl | hpos
  · simp [h0 rfl]
  · set y := x - (γ / √s) * g
    rw [show g + (√s / γ * clampProj a b y - √s / γ * x) = √s / γ * (clampProj a b y - y) by
      simp only [y]
      field_simp [(sqrt_pos.mpr hpos).ne']
      ring, mul_assoc]
    refine mul_nonneg (div_nonneg (sqrt_nonneg s) hγ.le) ?_
    rcases le_total y a with hya | hay
    · simpa only [clampProj, max_eq_right hya, min_eq_left hab] using
        mul_nonneg (sub_nonneg.mpr hya) (sub_nonneg.mpr hz.1)
    · rcases le_total y b with hyb | hby
      · simp [clampProj, max_eq_left hay, min_eq_left hyb]
      · simpa only [clampProj, max_eq_left hay, min_eq_right hby] using
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hby) (sub_nonpos.mpr hz.2)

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

@[simp] theorem adaGradBox_zero {ι : Type*} (l r : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (x₀ : ι → ℝ) :
    adaGradBox l r grad γ ε x₀ 0 = x₀ := by rfl

theorem adaGradBox_succ {ι : Type*} (l r : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (x₀ : ι → ℝ) (t : ℕ) :
    adaGradBox l r grad γ ε x₀ (t + 1) =
      fun i => clampProj (l i) (r i) (adaGradBox l r grad γ ε x₀ t i -
        (γ / √((adaGradBoxState l r grad γ ε x₀ (t + 1)).sqGradSum i)) *
          grad t (adaGradBox l r grad γ ε x₀ t) i) := by rfl

theorem adaGradBox_mem {ι : Type*} {l r : ι → ℝ} (hlr : ∀ i, l i ≤ r i)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Box l r) (t : ℕ) :
    adaGradBox l r grad γ ε x₀ t ∈ Box l r :=
  match t with
  | 0 => hx₀
  | _ + 1 => fun i => (isPythagoreanProjection_clampProj (hlr i)).mem _

theorem adaGradBoxSqSum_eq {ι : Type*} (l r : ι → ℝ)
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
  simpa only [] using adaGradDiag_regret_le (K := {z : EuclideanSpace ℝ ι | z.ofLp ∈ Box l r})
    (D := fun i => r i - l i)
    (fun a ha b hb i => abs_le.mpr ⟨by linarith [(ha i).1, (hb i).2],
      by linarith [(ha i).2, (hb i).1]⟩)
    (f := fun t z => f t z.ofLp) (grad := fun t z => WithLp.toLp 2 (grad t z.ofLp))
    (x := fun t => WithLp.toLp 2 (adaGradBox l r grad γ ε x₀ t)) (u := WithLp.toLp 2 u)
    hx₀ hu hγ hε (T := T)
    (fun t _ => ⟨adaGradBox_mem hlr grad γ ε hx₀ (t + 1), fun v hv => by
      rw [euclideanSpace_inner_eq]
      refine sum_nonneg fun i _ => ?_
      simpa only [adaGradBox_succ, adaGradBoxSqSum_eq, PiLp.add_apply, PiLp.sub_apply,
          WithLp.ofLp_toLp] using
        clampProj_adagrad_opt (hlr i) (hv i) hγ
          (x := adaGradBox l r grad γ ε x₀ t i) (g := grad t (adaGradBox l r grad γ ε x₀ t) i)
          (s := ε + ∑ k ∈ range (t + 1), (grad k (adaGradBox l r grad γ ε x₀ k) i) ^ 2)
          (add_nonneg hε (sum_nonneg fun _ _ => sq_nonneg _))
          (eq_zero_of_cumsum_sq_eq_zero (a := fun k => grad k (adaGradBox l r grad γ ε x₀ k) i)
            hε)⟩)
    (fun t _ a ha b hb => by
      rw [euclideanSpace_inner_eq]
      exact hsub t a.ofLp ha b.ofLp hb)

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
  refine (adaGradBox_regret_le hlr (f := f) (grad := grad) hx₀ hu
    (div_pos hD0 (sqrt_pos.mpr two_pos)) hε hsub T).trans ?_
  rw [← optimal_scale_eq hD0, mul_sum]
  gcongr with i
  · exact sub_nonneg.mpr (hlr i)
  · exact hwidth i

end DiagonalAdaGrad

/-- Concrete regime witness: on `K = [0, 1]` (`D = 1`, `γ = 1`, `ε = 0`, `T = 2`) with gradients
`(1, 100)` and a single unit comparator move `0 → 1` before the spike, the weighted dynamic regret
bound charges `1` (not `√10001`) for the move, strictly improving the terminal-scale `pathLength`
bound. -/
private example :
    let grad : ℕ → ℝ → ℝ := fun t _ => if t = 0 then 1 else 100
    let f : ℕ → ℝ → ℝ := fun t x => grad t x * x
    let u : ℕ → ℝ := fun t => if t = 0 then 0 else 1
    ∑ t ∈ range 2, (f t (adaGradNorm (clampProj 0 1) grad 1 0 0 t) - f t (u t)) ≤
      (3 / 2) * √10001 + 1 ∧
    (3 / 2) * √10001 + 1 <
      (1 ^ 2 / (2 * 1) + 1 / 1 * pathLength u 2 + 1) *
        √(0 + ∑ t ∈ range 2, ‖grad t (adaGradNorm (clampProj 0 1) grad 1 0 0 t)‖ ^ 2) -
        1 * √0 := by
  intro grad f u
  have hS1 : adaGradNormSqSum (clampProj 0 1) grad 1 0 0 1 = 1 := by
    simp [adaGradNormSqSum_succ, grad]
  have hS2 : adaGradNormSqSum (clampProj 0 1) grad 1 0 0 2 = 10001 := by
    simp only [adaGradNormSqSum_succ, adaGradNormSqSum_zero, grad, one_ne_zero, ↓reduceIte,
      Real.norm_eq_abs]
    norm_num
  refine ⟨(adaGradNorm_dynamic_regret_le_weighted (K := Set.Icc (0 : ℝ) 1)
      (isPythagoreanProjection_clampProj zero_le_one) (x₀ := 0) (by norm_num) (D := 1)
      (fun _ hx _ hy => abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
      one_pos le_rfl (f := f) (grad := grad) (u := u) 2
      (fun _ _ _ _ _ _ => le_of_eq (by
        simp only [RCLike.inner_apply, conj_trivial]
        ring))
      (fun t _ => by
        dsimp only [u]
        split_ifs <;> norm_num)).trans_eq (by
      simp only [Nat.reduceSub, sum_range_one, hS1, hS2, u, ↓reduceIte, sub_zero, Real.norm_eq_abs]
      norm_num), by
    rw [← adaGradNormSqSum_eq, hS2, show pathLength u 2 = 1 by simp [pathLength, u], sqrt_zero]
    nlinarith [(lt_sqrt zero_le_one).mpr (by norm_num : (1 : ℝ) ^ 2 < 10001)]⟩

end Cslib.MachineLearning.OnlineLearning.OCO
