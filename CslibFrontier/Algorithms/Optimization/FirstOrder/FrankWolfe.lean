/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.FirstOrder.SmoothConvex
public import Mathlib.Analysis.Convex.Hull
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General smooth Frank–Wolfe (conditional gradient) optimization

Provides an original supporting formalization of the projection-free **Frank–Wolfe** (conditional
gradient) algorithm over arbitrary convex domains `K` in a real inner product space `E`, motivated
by [FrankWolfe1956] and [Jaggi2013] as background literature context rather than claiming
edition-verified theorem or constant matching:

* **Linear Minimization Oracles (LMO)** (`IsApproxLMO`, `IsExactLMO`,
  `exists_isExactLMO_of_isCompact`): exact and additive `δ`-approximate linear minimization over
  `K`, with guaranteed existence of an exact LMO whenever `K` is nonempty and compact.
* **Curvature constant `C_f`** (`HasCurvatureBound`) and smoothness bridge
  (`hasCurvatureBound_of_isLSmoothOn_diam`): any `L`-smooth function (`IsLSmoothOn K L f grad`) on
  a convex set `K` of Euclidean diameter `D` has curvature at most `L * D ^ 2`.
* **Primal `O(C / T)` and `O(L D² / T)` convergence** (`fw_step_gap_le`, `fw_convergence_le`,
  `fw_convergence_le_exact`, `fw_convergence_le_of_isLSmoothOn`): with the standard harmonic step
  size `γ_k = 2 / (k + 2)` and additive LMO accuracy `(1 / 2) * δ * γ_k * C`, every iterate
  `T ≥ 1` satisfies `f (x T) - f u ≤ 2 * C * (1 + δ) / (T + 2)` (and `≤ 2 * L * D ^ 2 / (T + 2)`
  for exact LMO on an `L`-smooth objective over diameter `D`).
* **Observable duality-gap `O(C / T)` convergence** (`fwDualityGap`, `sub_le_fwDualityGap_add`,
  `exists_fwDualityGap_le`): over `T ≥ 2` steps with an exact LMO, some iterate `t < T` attains
  observable duality gap `⟪grad (x t), x t - lmo (x t)⟫ ≤ 10 * C / (T + 2)` (with constant `10`
  via second-half averaging).
* **Iterate sparsity** (`fwIterate_mem`, `fwIterate_mem_convexHull`): every iterate `T ≥ 1` under
  `γ_0 = 1` lies in the convex hull of the at most `T` atoms returned by the LMO in rounds
  `0, …, T - 1`.

## Main definitions

* `Cslib.Algorithms.Optimization.FirstOrder.IsApproxLMO`,
  `Cslib.Algorithms.Optimization.FirstOrder.IsExactLMO`: additive-error and exact linear
  minimization oracles on `K`.
* `Cslib.Algorithms.Optimization.FirstOrder.HasCurvatureBound`: Frank–Wolfe curvature constant
  bound on `K` using Mathlib's `AffineMap.lineMap`.
* `Cslib.Algorithms.Optimization.FirstOrder.fwHarmonicStep`,
  `Cslib.Algorithms.Optimization.FirstOrder.fwIterate`,
  `Cslib.Algorithms.Optimization.FirstOrder.fwDualityGap`: standard `2 / (k + 2)` schedule,
  conditional-gradient iterate sequence via `AffineMap.lineMap`, and observable duality gap.

## Main results

* `Cslib.Algorithms.Optimization.FirstOrder.exists_isExactLMO_of_isCompact`: compact convex sets
  always admit an exact LMO.
* `Cslib.Algorithms.Optimization.FirstOrder.hasCurvatureBound_of_isLSmoothOn_diam`:
  `L`-smoothness on diameter `D` implies curvature bound `L * D ^ 2`.
* `Cslib.Algorithms.Optimization.FirstOrder.fwIterate_mem`,
  `Cslib.Algorithms.Optimization.FirstOrder.fwIterate_mem_convexHull`: feasibility and `T`-atom
  sparsity.
* `Cslib.Algorithms.Optimization.FirstOrder.fw_step_gap_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.fw_convergence_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.fw_convergence_le_exact`,
  `Cslib.Algorithms.Optimization.FirstOrder.fw_convergence_le_of_isLSmoothOn`: primal `O(C / T)`
  and `O(L D² / T)` convergence.
* `Cslib.Algorithms.Optimization.FirstOrder.sub_le_fwDualityGap_add`,
  `Cslib.Algorithms.Optimization.FirstOrder.exists_fwDualityGap_le`: duality-gap optimality
  certificate and `O(C / T)` gap convergence.

## References

Cited as background literature context only (this module is an original supporting formalization
rather than an edition-verified transcription of specific paper statements):

* [M. Frank, P. Wolfe, *An Algorithm for Quadratic Programming*][FrankWolfe1956]
* [M. Jaggi, *Revisiting Frank–Wolfe: Projection-Free Sparse Convex Optimization*][Jaggi2013]
-/

public section

open Finset Set
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Optimization.FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Linear minimization oracles and curvature bounds -/

/-- `s` is a **`δ`-approximate linear minimization oracle (LMO)** output for `g` over `K`:
`s ∈ K` and `⟪g, s⟫ ≤ ⟪g, v⟫ + δ` for all `v ∈ K`. -/
@[expose] def IsApproxLMO (K : Set E) (g : E) (δ : ℝ) (s : E) : Prop :=
  s ∈ K ∧ ∀ v ∈ K, ⟪g, s⟫ ≤ ⟪g, v⟫ + δ

/-- `s` is an **exact linear minimization oracle (LMO)** output for `g` over `K`:
`s ∈ K` and `⟪g, s⟫ ≤ ⟪g, v⟫` for all `v ∈ K`. -/
@[expose] def IsExactLMO (K : Set E) (g : E) (s : E) : Prop :=
  s ∈ K ∧ ∀ v ∈ K, ⟪g, s⟫ ≤ ⟪g, v⟫

/-- Exact LMO coincides with `0`-approximate LMO. -/
theorem isApproxLMO_zero_iff {K : Set E} {g s : E} :
    IsApproxLMO K g 0 s ↔ IsExactLMO K g s := by
  simp [IsApproxLMO, IsExactLMO]

/-- An exact LMO output is `δ`-approximate for any `0 ≤ δ`. -/
theorem IsExactLMO.toApprox {K : Set E} {g s : E} {δ : ℝ}
    (h : IsExactLMO K g s) (hδ : 0 ≤ δ) : IsApproxLMO K g δ s :=
  ⟨h.1, fun v hv => (h.2 v hv).trans (le_add_of_nonneg_right hδ)⟩

/-- Every nonempty compact set `K` in a real inner product space admits an exact linear
minimization oracle output for every gradient vector `g : E`. -/
theorem exists_isExactLMO_of_isCompact {K : Set E} (hne : K.Nonempty) (hcmp : IsCompact K)
    (g : E) : ∃ s : E, IsExactLMO K g s := by
  have hcont : ContinuousOn (fun v : E => ⟪g, v⟫) K :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨s, hsK, hmin⟩ := hcmp.exists_isMinOn hne hcont
  exact ⟨s, hsK, fun v hv => hmin hv⟩

/-- **Frank–Wolfe curvature constant bound**:
`f (AffineMap.lineMap x s γ) ≤ f x + γ * ⟪grad x, s - x⟫ + γ ^ 2 / 2 * C` for all `x, s ∈ K` and
`γ ∈ [0, 1]`. -/
@[expose] def HasCurvatureBound (K : Set E) (f : E → ℝ) (grad : E → E) (C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ s ∈ K, ∀ γ ∈ Icc (0 : ℝ) 1,
    f (AffineMap.lineMap x s γ) ≤ f x + γ * ⟪grad x, s - x⟫ + γ ^ 2 / 2 * C

/-- Any curvature bound on a nonempty set `K` is nonnegative (obtained by taking `s = x` and
`γ = 1`). -/
theorem HasCurvatureBound.nonneg {K : Set E} {f : E → ℝ} {grad : E → E} {C : ℝ}
    (hC : HasCurvatureBound K f grad C) {x₀ : E} (hx₀ : x₀ ∈ K) : 0 ≤ C := by
  have h := hC x₀ hx₀ x₀ hx₀ 1 ⟨zero_le_one, le_rfl⟩
  simp only [AffineMap.lineMap_apply_one, sub_self, inner_zero_right, mul_zero, add_zero,
    one_pow] at h
  linarith

/-- Increasing the curvature bound preserves `HasCurvatureBound`. -/
theorem HasCurvatureBound.mono {K : Set E} {f : E → ℝ} {grad : E → E} {C C' : ℝ}
    (h : HasCurvatureBound K f grad C) (hCC' : C ≤ C') : HasCurvatureBound K f grad C' := by
  intro x hx s hs γ hγ
  have hstep := h x hx s hs γ hγ
  have hsq : 0 ≤ γ ^ 2 / 2 := by positivity
  nlinarith

/-- **Smoothness-to-curvature bridge**: an `L`-smooth function (`0 ≤ L`) on a convex set `K` of
Euclidean diameter at most `D` satisfies `HasCurvatureBound K f grad (L * D ^ 2)`. -/
theorem hasCurvatureBound_of_isLSmoothOn_diam {K : Set E} {L D : ℝ} {f : E → ℝ} {grad : E → E}
    (hK : Convex ℝ K) (hL : 0 ≤ L) (hf : IsLSmoothOn K L f grad)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) :
    HasCurvatureBound K f grad (L * D ^ 2) := by
  intro x hx s hs γ hγ
  have hy : AffineMap.lineMap x s γ ∈ K :=
    hK.segment_subset hx hs (lineMap_mem_segment ℝ x s hγ)
  have hsm := hf x hx (AffineMap.lineMap x s γ) hy
  have hdiff : AffineMap.lineMap x s γ - x = γ • (s - x) := by
    rw [AffineMap.lineMap_apply_module']
    abel
  rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.1, mul_pow] at hsm
  have hdiam : ‖s - x‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hD s hs x hx) 2
  have hmul : L / 2 * (γ ^ 2 * ‖s - x‖ ^ 2) ≤ γ ^ 2 / 2 * (L * D ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hdiam (show 0 ≤ L / 2 * γ ^ 2 by positivity)
    linarith
  linarith

/-! ### Conditional-gradient iterates, sparsity, and duality gap -/

/-- Standard harmonic Frank–Wolfe step-size schedule `γ_k = 2 / (k + 2)`. -/
@[expose] noncomputable def fwHarmonicStep (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/-- `fwHarmonicStep 0 = 1`. -/
@[simp, scoped grind =]
theorem fwHarmonicStep_zero : fwHarmonicStep 0 = 1 := by
  simp [fwHarmonicStep]

/-- `fwHarmonicStep k ∈ [0, 1]` for every `k : ℕ`. -/
theorem fwHarmonicStep_mem_Icc (k : ℕ) : fwHarmonicStep k ∈ Icc (0 : ℝ) 1 := by
  dsimp only [fwHarmonicStep]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) k]

scoped grind_pattern fwHarmonicStep_mem_Icc => fwHarmonicStep k

/-- **Frank–Wolfe iterate sequence** driven by a linear minimization oracle `lmo : E → E`, step
sizes `γ : ℕ → ℝ`, and starting point `x₀`:
`x 0 = x₀`, `x (k + 1) = AffineMap.lineMap (x k) (lmo (x k)) (γ k)`. -/
@[expose] def fwIterate (lmo : E → E) (γ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => AffineMap.lineMap (fwIterate lmo γ x₀ k) (lmo (fwIterate lmo γ x₀ k)) (γ k)

/-- Initial Frank–Wolfe iterate. -/
@[simp, scoped grind =]
theorem fwIterate_zero (lmo : E → E) (γ : ℕ → ℝ) (x₀ : E) : fwIterate lmo γ x₀ 0 = x₀ := rfl

/-- Recurrence for `fwIterate`. -/
@[simp, scoped grind =]
theorem fwIterate_succ (lmo : E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    fwIterate lmo γ x₀ (k + 1) =
      AffineMap.lineMap (fwIterate lmo γ x₀ k) (lmo (fwIterate lmo γ x₀ k)) (γ k) := rfl

/-- Feasibility invariance of `fwIterate` on a convex set `K`: it suffices that for every step
`j < k`, whenever `x j ∈ K`, the LMO returns a point in `K` and `γ j ∈ [0, 1]`. -/
theorem fwIterate_mem {K : Set E} (hK : Convex ℝ K) {lmo : E → E} {γ : ℕ → ℝ} {x₀ : E}
    {k : ℕ} (hx₀ : x₀ ∈ K)
    (hlmo : ∀ j < k, fwIterate lmo γ x₀ j ∈ K → lmo (fwIterate lmo γ x₀ j) ∈ K)
    (hγ : ∀ j < k, γ j ∈ Icc (0 : ℝ) 1) :
    fwIterate lmo γ x₀ k ∈ K := by
  induction k with
  | zero => exact hx₀
  | succ m ih =>
    have hm : fwIterate lmo γ x₀ m ∈ K :=
      ih (fun j hj => hlmo j (Nat.lt_succ_of_lt hj)) (fun j hj => hγ j (Nat.lt_succ_of_lt hj))
    rw [fwIterate_succ]
    exact hK.segment_subset hm (hlmo m (Nat.lt_succ_self m) hm)
      (lineMap_mem_segment ℝ _ _ (hγ m (Nat.lt_succ_self m)))

/-- **Iterate sparsity**: when `γ 0 = 1` and `γ k ∈ [0, 1]` for all `k < T`, the `T`-th iterate
(`T ≥ 1`) lies in the convex hull of the at most `T` oracle atoms `{lmo (x j) | j < T}`. -/
theorem fwIterate_mem_convexHull {lmo : E → E} {γ : ℕ → ℝ} (x₀ : E)
    {T : ℕ} (hT : 0 < T) (hγ0 : γ 0 = 1) (hγ : ∀ k < T, γ k ∈ Icc (0 : ℝ) 1) :
    fwIterate lmo γ x₀ T ∈
      convexHull ℝ ((fun j => lmo (fwIterate lmo γ x₀ j)) '' {j : ℕ | j < T}) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  induction m with
  | zero =>
    rw [fwIterate_succ, hγ0, AffineMap.lineMap_apply_one]
    exact subset_convexHull ℝ _ ⟨0, Nat.zero_lt_one, rfl⟩
  | succ n ih =>
    have hprev : fwIterate lmo γ x₀ (n + 1) ∈
        convexHull ℝ ((fun j => lmo (fwIterate lmo γ x₀ j)) '' {j : ℕ | j < n + 2}) :=
      convexHull_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt hj)
        (ih (Nat.succ_pos n) fun k hk => hγ k (Nat.lt_succ_of_lt hk))
    have hnew : lmo (fwIterate lmo γ x₀ (n + 1)) ∈
        convexHull ℝ ((fun j => lmo (fwIterate lmo γ x₀ j)) '' {j : ℕ | j < n + 2}) :=
      subset_convexHull ℝ _ ⟨n + 1, Nat.lt_succ_self (n + 1), rfl⟩
    rw [fwIterate_succ]
    exact (convex_convexHull ℝ _).segment_subset hprev hnew
      (lineMap_mem_segment ℝ _ _ (hγ (n + 1) (Nat.lt_succ_self (n + 1))))

/-- **Observable Frank–Wolfe duality gap**: `g_FW(x, s) = ⟪grad x, x - s⟫`. -/
@[expose] noncomputable def fwDualityGap (grad : E → E) (x s : E) : ℝ :=
  ⟪grad x, x - s⟫

/-- **Optimality certificate via the Frank–Wolfe duality gap**: given the subgradient inequality
`f x + ⟪grad x, u - x⟫ ≤ f u` at `(x, u)` with `u ∈ K` and a `δ`-approximate LMO output `s`,
`f x - f u ≤ fwDualityGap grad x s + δ`. -/
theorem sub_le_fwDualityGap_add {K : Set E} {f : E → ℝ} {grad : E → E} {x s u : E} {δ : ℝ}
    (hu : u ∈ K) (hconv : f x + ⟪grad x, u - x⟫ ≤ f u)
    (hlmo : IsApproxLMO K (grad x) δ s) :
    f x - f u ≤ fwDualityGap grad x s + δ := by
  have hmin := hlmo.2 u hu
  have h1 : ⟪grad x, u - x⟫ = ⟪grad x, u⟫ - ⟪grad x, x⟫ := inner_sub_right _ _ _
  have h2 : fwDualityGap grad x s = ⟪grad x, x⟫ - ⟪grad x, s⟫ := inner_sub_right _ _ _
  linarith

/-- Nonnegativity of the exact-LMO duality gap at any feasible point `x ∈ K`. -/
theorem fwDualityGap_nonneg {K : Set E} {grad : E → E} {x s : E}
    (hx : x ∈ K) (hlmo : IsExactLMO K (grad x) s) : 0 ≤ fwDualityGap grad x s := by
  have hmin := hlmo.2 x hx
  rw [fwDualityGap, inner_sub_right]
  linarith

/-! ### Primal `O(C / T)` and `O(L D² / T)` convergence -/

/-- **One-step Frank–Wolfe primal progress**:
for curvature bound `C`, subgradient inequality `f x + ⟪grad x, u - x⟫ ≤ f u`, `γ ∈ [0, 1]`,
and an LMO output with additive error at most `(1 / 2) * δ * γ * C`,
`f (AffineMap.lineMap x s γ) - f u ≤ (1 - γ) * (f x - f u) + γ ^ 2 / 2 * C * (1 + δ)`. -/
theorem fw_step_gap_le {K : Set E} {f : E → ℝ} {grad : E → E} {C δ γ : ℝ} {x s u : E}
    (hx : x ∈ K) (hu : u ∈ K) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hC : HasCurvatureBound K f grad C)
    (hconv : f x + ⟪grad x, u - x⟫ ≤ f u)
    (hlmo : IsApproxLMO K (grad x) (1 / 2 * δ * γ * C) s) :
    f (AffineMap.lineMap x s γ) - f u ≤
      (1 - γ) * (f x - f u) + γ ^ 2 / 2 * C * (1 + δ) := by
  have hcurv := hC x hx s hlmo.1 γ hγ
  have hgap := sub_le_fwDualityGap_add hu hconv hlmo
  have hdir : ⟪grad x, s - x⟫ = -fwDualityGap grad x s := by
    rw [fwDualityGap, ← inner_neg_right, neg_sub]
  have hmul : γ * ⟪grad x, s - x⟫ ≤ γ * (f u - f x + 1 / 2 * δ * γ * C) := by
    rw [hdir]
    exact mul_le_mul_of_nonneg_left (by linarith) hγ.1
  linarith

/-- **General Frank–Wolfe `O(C / T)` primal convergence**:
with curvature bound `C`, additive LMO tolerance `δ` (scaled as `(1 / 2) * δ * γ_k * C`) on the
finite prefix `k < T`, and harmonic step sizes `γ_k = 2 / (k + 2)`, for every `u ∈ K` and `T ≥ 1`,
`f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * C * (1 + δ) / (T + 2)`. -/
theorem fw_convergence_le {K : Set E} {f : E → ℝ} {grad : E → E} {lmo : E → E} {C δ : ℝ}
    (hK : Convex ℝ K) (hC : HasCurvatureBound K f grad C)
    (hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hu : u ∈ K) {T : ℕ} (hT : 0 < T)
    (hlmo : ∀ k < T, IsApproxLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
      (1 / 2 * δ * fwHarmonicStep k * C) (lmo (fwIterate lmo fwHarmonicStep x₀ k))) :
    f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * C * (1 + δ) / ((T : ℝ) + 2) := by
  have hC0 : 0 ≤ C := hC.nonneg hx₀
  have hδC : 0 ≤ δ * C := by
    have h0 := (hlmo 0 hT).2 _ (hlmo 0 hT).1
    rw [fwHarmonicStep_zero] at h0
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  induction m with
  | zero =>
    have hstep := fw_step_gap_le hx₀ hu (fwHarmonicStep_mem_Icc 0) hC (hconv x₀ hx₀ u hu)
      (hlmo 0 Nat.zero_lt_one)
    rw [fwHarmonicStep_zero] at hstep
    rw [fwIterate_succ]
    have hnn : 0 ≤ C * (1 + δ) := by linarith
    norm_num at hstep ⊢
    linarith
  | succ n ih =>
    have hlmo_prev : ∀ k < n + 1, IsApproxLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
        (1 / 2 * δ * fwHarmonicStep k * C) (lmo (fwIterate lmo fwHarmonicStep x₀ k)) :=
      fun k hk => hlmo k (Nat.lt_succ_of_lt hk)
    have hih := ih (Nat.succ_pos n) hlmo_prev
    have hx_n1 : fwIterate lmo fwHarmonicStep x₀ (n + 1) ∈ K :=
      fwIterate_mem hK hx₀ (fun j hj _ => (hlmo_prev j hj).1) (fun j _ => fwHarmonicStep_mem_Icc j)
    have hγ := fwHarmonicStep_mem_Icc (n + 1)
    have hstep := fw_step_gap_le hx_n1 hu hγ hC (hconv _ hx_n1 u hu)
      (hlmo (n + 1) (Nat.lt_succ_self (n + 1)))
    rw [fwIterate_succ]
    have hmul := mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hγ.2)
    have hcomb := hstep.trans (add_le_add hmul le_rfl)
    refine hcomb.trans ?_
    set C' := C * (1 + δ)
    have hC' : 0 ≤ C' := by dsimp only [C']; linarith
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [fwHarmonicStep]
    push_cast
    have hd1 : (0 : ℝ) < (n : ℝ) + 1 + 2 := by linarith
    have hd2 : (0 : ℝ) < (n : ℝ) + 1 + 1 + 2 := by linarith
    have halg : (1 - 2 / ((n : ℝ) + 1 + 2)) * (2 * C' / ((n : ℝ) + 1 + 2)) +
        (2 / ((n : ℝ) + 1 + 2)) ^ 2 / 2 * C' =
        2 * C' * ((n : ℝ) + 2) / ((n : ℝ) + 3) ^ 2 := by
      field_simp
      ring
    rw [show 2 * C * (1 + δ) = 2 * C' by ring,
      show (2 / ((n : ℝ) + 1 + 2)) ^ 2 / 2 * C * (1 + δ) =
        (2 / ((n : ℝ) + 1 + 2)) ^ 2 / 2 * C' by ring, halg]
    rw [div_le_div_iff₀ (by positivity) hd2]
    nlinarith

/-- **Exact-LMO specialization of Frank–Wolfe primal convergence**:
`f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * C / (T + 2)` for all `T ≥ 1`, requiring an
exact LMO only on the consumed prefix `k < T`. -/
theorem fw_convergence_le_exact {K : Set E} {f : E → ℝ} {grad : E → E} {lmo : E → E} {C : ℝ}
    (hK : Convex ℝ K) (hC : HasCurvatureBound K f grad C)
    (hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hu : u ∈ K) {T : ℕ} (hT : 0 < T)
    (hlmo : ∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
      (lmo (fwIterate lmo fwHarmonicStep x₀ k))) :
    f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * C / ((T : ℝ) + 2) := by
  have h := fw_convergence_le (δ := 0) hK hC hconv hx₀ hu hT
    fun k hk => by
      have hkx := (hlmo k hk).toApprox le_rfl
      simpa only [mul_zero, zero_mul] using hkx
  simpa only [add_zero, mul_one] using h

/-- **`O(L D² / T)` convergence of smooth Frank–Wolfe over arbitrary convex domains**:
for an `L`-smooth convex objective (`0 ≤ L`) on a convex set `K` of Euclidean diameter at most `D`,
exact-LMO Frank–Wolfe on `k < T` satisfies
`f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / (T + 2)` for all `T ≥ 1`. -/
theorem fw_convergence_le_of_isLSmoothOn {K : Set E} {f : E → ℝ} {grad : E → E} {lmo : E → E}
    {L D : ℝ} (hK : Convex ℝ K) (hL : 0 ≤ L) (hf : IsLSmoothOn K L f grad)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x₀ u : E} (hx₀ : x₀ ∈ K) (hu : u ∈ K) {T : ℕ} (hT : 0 < T)
    (hlmo : ∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
      (lmo (fwIterate lmo fwHarmonicStep x₀ k))) :
    f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2) := by
  have h := fw_convergence_le_exact hK
    (hasCurvatureBound_of_isLSmoothOn_diam hK hL hf hD) hconv hx₀ hu hT hlmo
  simpa only [mul_assoc] using h

/-! ### `O(C / T)` observable duality-gap convergence -/

/-- **Second-half weighted duality-gap sum bound**: for any `m : ℕ` and exact LMO on the consumed
prefix `k < 2 * m`, summing `γ_k * g_k` over `k ∈ [m, 2 m)` yields at most `4 * C / (m + 2)`. -/
theorem sum_Ico_fwHarmonicStep_mul_gap_le {K : Set E} {f : E → ℝ} {grad : E → E}
    {lmo : E → E} {C : ℝ} (hK : Convex ℝ K) (hC : HasCurvatureBound K f grad C)
    (hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x₀ : E} (hx₀ : x₀ ∈ K) (m : ℕ)
    (hlmo : ∀ k < 2 * m, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
      (lmo (fwIterate lmo fwHarmonicStep x₀ k))) :
    ∑ k ∈ Ico m (2 * m),
      fwHarmonicStep k *
        fwDualityGap grad (fwIterate lmo fwHarmonicStep x₀ k)
          (lmo (fwIterate lmo fwHarmonicStep x₀ k)) ≤
      4 * C / ((m : ℝ) + 2) := by
  have hC0 : 0 ≤ C := hC.nonneg hx₀
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, Ico_self, sum_empty, Nat.cast_zero, zero_add]
    positivity
  set x := fwIterate lmo fwHarmonicStep x₀
  have hx_mem : ∀ k ≤ 2 * m, x k ∈ K := fun k hk =>
    fwIterate_mem hK hx₀ (fun r hr _ => (hlmo r (lt_of_lt_of_le hr hk)).1)
      (fun r _ => fwHarmonicStep_mem_Icc r)
  have hper : ∀ k ∈ Finset.Ico m (2 * m),
      fwHarmonicStep k * fwDualityGap grad (x k) (lmo (x k)) ≤
        (f (x k) - f (x (k + 1))) + 2 * C / ((m : ℝ) + 2) ^ 2 := by
    intro k hk
    have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
    have hklt : k < 2 * m := (Finset.mem_Ico.mp hk).2
    have hcurv := hC (x k) (hx_mem k hklt.le) (lmo (x k)) (hlmo k hklt).1 (fwHarmonicStep k)
      (fwHarmonicStep_mem_Icc k)
    have hdir : ⟪grad (x k), lmo (x k) - x k⟫ = -fwDualityGap grad (x k) (lmo (x k)) := by
      rw [fwDualityGap, ← inner_neg_right, neg_sub]
    have hγ_le : fwHarmonicStep k ≤ 2 / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) (by cast_linarith)
    have hsq : fwHarmonicStep k ^ 2 / 2 * C ≤ 2 * C / ((m : ℝ) + 2) ^ 2 := by
      have h1 : fwHarmonicStep k ^ 2 ≤ (2 / ((m : ℝ) + 2)) ^ 2 :=
        pow_le_pow_left₀ (fwHarmonicStep_mem_Icc k).1 hγ_le 2
      have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 zero_le_two) hC0
      refine h2.trans_eq ?_
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    change f (x (k + 1)) ≤ f (x k) + fwHarmonicStep k * ⟪grad (x k), lmo (x k) - x k⟫ +
      fwHarmonicStep k ^ 2 / 2 * C at hcurv
    rw [hdir] at hcurv
    linarith
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, sum_const, Nat.card_Ico,
    show 2 * m - m = m by omega, nsmul_eq_mul] at hsum
  have htel : ∑ k ∈ Finset.Ico m (2 * m), (f (x k) - f (x (k + 1))) =
      f (x m) - f (x (2 * m)) := by
    rw [Finset.sum_Ico_eq_sub _ (show m ≤ 2 * m by omega),
      sum_range_sub' (fun k => f (x k)) (2 * m), sum_range_sub' (fun k => f (x k)) m]
    ring
  rw [htel] at hsum
  have hm_bd : f (x m) - f (x (2 * m)) ≤ 2 * C / ((m : ℝ) + 2) :=
    fw_convergence_le_exact hK hC hconv hx₀ (hx_mem (2 * m) le_rfl) hm
      fun k hk => hlmo k (by omega)
  have hcurv_bd : (m : ℝ) * (2 * C / ((m : ℝ) + 2) ^ 2) ≤ 2 * C / ((m : ℝ) + 2) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h24 : 2 * C / ((m : ℝ) + 2) + 2 * C / ((m : ℝ) + 2) = 4 * C / ((m : ℝ) + 2) := by ring
  linarith

/-- **`O(C / T)` convergence of the observable Frank–Wolfe duality gap**:
for curvature bound `C`, exact LMO on the consumed prefix `k < T`, convex `f` on `K`, and `T ≥ 2`,
there exists an iterate `t < T` with
`fwDualityGap grad (x t) (lmo (x t)) ≤ 10 * C / (T + 2)`. -/
theorem exists_fwDualityGap_le {K : Set E} {f : E → ℝ} {grad : E → E} {lmo : E → E} {C : ℝ}
    (hK : Convex ℝ K) (hC : HasCurvatureBound K f grad C)
    (hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x₀ : E} (hx₀ : x₀ ∈ K) {T : ℕ} (hT : 2 ≤ T)
    (hlmo : ∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
      (lmo (fwIterate lmo fwHarmonicStep x₀ k))) :
    ∃ t < T,
      fwDualityGap grad (fwIterate lmo fwHarmonicStep x₀ t)
        (lmo (fwIterate lmo fwHarmonicStep x₀ t)) ≤
      10 * C / ((T : ℝ) + 2) := by
  have hC0 : 0 ≤ C := hC.nonneg hx₀
  set x := fwIterate lmo fwHarmonicStep x₀
  set m := T / 2
  have hm : 0 < m := by omega
  have h2m_le : 2 * m ≤ T := by omega
  have hT_le : T ≤ 2 * m + 1 := by omega
  have hsum := sum_Ico_fwHarmonicStep_mul_gap_le hK hC hconv hx₀ m
    fun k hk => hlmo k (lt_of_lt_of_le hk h2m_le)
  have hne : (Finset.Ico m (2 * m)).Nonempty := nonempty_Ico.mpr (by omega)
  obtain ⟨t, ht_mem, ht_min⟩ :=
    exists_min_image (Finset.Ico m (2 * m)) (fun k => fwDualityGap grad (x k) (lmo (x k))) hne
  have htT : t < T := lt_of_lt_of_le (Finset.mem_Ico.mp ht_mem).2 h2m_le
  refine ⟨t, htT, ?_⟩
  set g_min := fwDualityGap grad (x t) (lmo (x t))
  have hlow_sum : g_min * ∑ k ∈ Finset.Ico m (2 * m), fwHarmonicStep k ≤
      ∑ k ∈ Finset.Ico m (2 * m), fwHarmonicStep k * fwDualityGap grad (x k) (lmo (x k)) := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mul_comm g_min]
    exact mul_le_mul_of_nonneg_left (ht_min k hk) (fwHarmonicStep_mem_Icc k).1
  have hwt_lb : 2 * (m : ℝ) / (2 * (m : ℝ) + 1) ≤
      ∑ k ∈ Finset.Ico m (2 * m), fwHarmonicStep k := by
    have hpt : ∀ k ∈ Finset.Ico m (2 * m), 2 / (2 * (m : ℝ) + 1) ≤ fwHarmonicStep k := by
      intro k hk
      have hklt : k < 2 * m := (Finset.mem_Ico.mp hk).2
      refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
      have hk1 : k + 2 ≤ 2 * m + 1 := by omega
      exact_mod_cast hk1
    have hcard : ∑ _k ∈ Finset.Ico m (2 * m), (2 / (2 * (m : ℝ) + 1)) =
        2 * (m : ℝ) / (2 * (m : ℝ) + 1) := by
      rw [sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul]
      ring
    exact hcard ▸ sum_le_sum hpt
  have hg_nn : 0 ≤ g_min :=
    fwDualityGap_nonneg
      (fwIterate_mem hK hx₀ (fun r hr _ => (hlmo r (lt_trans hr htT)).1)
        (fun r _ => fwHarmonicStep_mem_Icc r))
      (hlmo t htT)
  have hprod : g_min * (2 * (m : ℝ) / (2 * (m : ℝ) + 1)) ≤ 4 * C / ((m : ℝ) + 2) :=
    (mul_le_mul_of_nonneg_left hwt_lb hg_nn).trans (hlow_sum.trans hsum)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT_real : (T : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hT_le
  have hstep1 : g_min ≤ 2 * C * (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 2)) := by
    have hden_pos : 0 < 2 * (m : ℝ) / (2 * (m : ℝ) + 1) := by positivity
    rw [← le_div_iff₀ hden_pos] at hprod
    refine hprod.trans_eq ?_
    field_simp
    ring
  refine hstep1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 2 * (2 * (m : ℝ) + 1) * ((T : ℝ) + 2) ≤ 10 * ((m : ℝ) * ((m : ℝ) + 2)) := by
    nlinarith
  nlinarith

end Cslib.Algorithms.Optimization.FirstOrder
