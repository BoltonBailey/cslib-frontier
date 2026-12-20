/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.FirstOrder.SmoothConvex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-coupling and Lyapunov accelerated gradient descent

Provides an original supporting formalization of accelerated gradient descent (AGD) on a real inner
product space `E` via linear coupling and Lyapunov potentials, covering both smooth convex
objectives (`O(L ‖x₀ - u‖² / (T + 1)²)`) and `μ`-strongly convex `L`-smooth objectives (linear
rate `(1 - √(μ / L)) ^ T`, with momentum `β = (√κ - 1) / (√κ + 1)`). Motivated by Nesterov's
accelerated gradient framework ([Nesterov1983]; [Nesterov2004]) as background literature context,
without claiming edition-verified theorem or constant matching.

## Structure

* **General linear-coupling / estimate-sequence engine (`AGDState`, `agdState`, `agdPotential`)**:
  For any positive step-weight sequence `a : ℕ → ℝ` with cumulative weights
  `A k = ∑ j ∈ Finset.range k, a j` satisfying `a k ^ 2 ≤ A (k + 1)`, the 3-sequence update
  `y_k = (A_k / A_{k+1}) • x_k + (a_k / A_{k+1}) • z_k`,
  `x_{k+1} = y_k - (1 / L) • grad y_k`, `z_{k+1} = z_k - (a_k / L) • grad y_k`
  monotonically decreases the Lyapunov potential
  `Φ_k = A_k * (f x_k - f u) + (L / 2) * ‖z_k - u‖ ^ 2` (`agdPotential_step_le`), yielding
  `f x_T - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * A_T)` for every comparator `u : E` (`agdState_sub_le`).
* **Quadratic-recurrence scalar sequence (`nesterovLambda`, `nesterovAGD`)**:
  With `λ_0 = 0`, `λ_{k+1} = (1 + √(1 + 4 λ_k²)) / 2` and `a_k = λ_{k+1}`, we have
  `A_k = λ_k² ≥ (k + 1)² / 4` (`k ≥ 1`), giving the exact 2-sequence momentum recurrence
  `y_{k+1} = x_{k+1} + ((λ_{k+1} - 1) / λ_{k+2}) • (x_{k+1} - x_k)` (`nesterovAGD_momentum_eq`) and
  `f (nesterovAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / (T + 1) ^ 2`
  (`nesterovAGD_convergence_le`).
* **Polynomial-weight variant (`nesterovPolyWeight`, `nesterovPolyAGD`)**:
  With rational weights `a_k = (k + 2) / 2`, `A_k = k * (k + 3) / 4`, giving
  `f (nesterovPolyAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / (T * (T + 3))`
  (`nesterovPolyAGD_convergence_le`).
* **Strongly convex constant-momentum scheme (`nesterovSCAGD`)**:
  For `μ`-strongly convex `L`-smooth `f` (`0 < μ ≤ L`, condition number `κ = L / μ`), the constant
  momentum scheme with `β = (√κ - 1) / (√κ + 1)` (`nesterovSCAGD_momentum_eq`) contracts
  `Ψ_k = (f x_k - f u) + (μ / 2) * ‖z_k - u‖ ^ 2` by `1 - √(μ / L) = 1 - 1 / √κ` per step
  (`scAGDPotential_step_le`), giving
  `f (nesterovSCAGD grad μ L x₀ T) - f u ≤ (1 - √(μ / L)) ^ T * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2)`
  (`nesterovSCAGD_linear_rate`), its exponential form `exp (-√(μ / L) * T)`
  (`nesterovSCAGD_exp_rate`), and—since `(1 - 1 / √κ) ^ 2 ≤ (√κ - 1) / (√κ + 1)`—the
  `((√κ - 1) / (√κ + 1)) ^ T` contraction across every `2 * T` steps
  (`nesterovSCAGD_two_step_kappa_rate`).

## Main definitions

* `Cslib.Algorithms.Optimization.FirstOrder.AGDState`: primary/dual iterate pair `(x, z)`.
* `Cslib.Algorithms.Optimization.FirstOrder.agdWeightSum`,
  `Cslib.Algorithms.Optimization.FirstOrder.agdCoupling`,
  `Cslib.Algorithms.Optimization.FirstOrder.agdStep`,
  `Cslib.Algorithms.Optimization.FirstOrder.agdState`,
  `Cslib.Algorithms.Optimization.FirstOrder.agdPotential`: general smooth convex AGD engine.
* `Cslib.Algorithms.Optimization.FirstOrder.nesterovLambda`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovAGD`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovPolyWeight`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovPolyAGD`: quadratic-recurrence and
  polynomial-weight accelerated gradient sequences.
* `Cslib.Algorithms.Optimization.FirstOrder.scAGDCoupling`,
  `Cslib.Algorithms.Optimization.FirstOrder.scAGDStep`,
  `Cslib.Algorithms.Optimization.FirstOrder.scAGDState`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovSCAGD`,
  `Cslib.Algorithms.Optimization.FirstOrder.scAGDPotential`: constant-momentum accelerated
  gradient scheme for strongly convex smooth objectives.

## Main results

* `Cslib.Algorithms.Optimization.FirstOrder.agdPotential_step_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.agdState_sub_le`: general potential monotonicity and
  `L ‖x₀ - u‖² / (2 A_T)` convergence.
* `Cslib.Algorithms.Optimization.FirstOrder.nesterovAGD_momentum_eq`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovAGD_convergence_le`: exact 2-sequence momentum
  equivalence and `O(L ‖x₀ - u‖² / (T + 1)²)` rate.
* `Cslib.Algorithms.Optimization.FirstOrder.nesterovPolyAGD_convergence_le`: rational-weight
  `2 L ‖x₀ - u‖² / (T (T + 3))` rate.
* `Cslib.Algorithms.Optimization.FirstOrder.nesterovSCAGD_momentum_eq`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovSCAGD_linear_rate`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovSCAGD_exp_rate`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovSCAGD_linear_rate_of_grad_eq_zero`,
  `Cslib.Algorithms.Optimization.FirstOrder.nesterovSCAGD_two_step_kappa_rate`: strongly convex
  accelerated linear convergence.

## References

Cited as background literature context only (this module is an original supporting formalization
rather than an edition-verified transcription of specific paper or textbook statements):

* [Y. Nesterov, *A Method for Solving a Convex Programming Problem with Convergence Rate
  `O(1/k²)`*][Nesterov1983]
* [Y. Nesterov, *Introductory Lectures on Convex Optimization*][Nesterov2004]
-/

public section

open Finset Set
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Optimization.FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Iterate state and general estimate-sequence AGD engine -/

/-- Primary and estimate-sequence (dual) iterate pair `(x, z)` for Nesterov's accelerated gradient
methods. -/
@[ext]
structure AGDState (E : Type*) where
  /-- Primary descent iterate `x_k`. -/
  x : E
  /-- Dual / estimate-sequence iterate `z_k`. -/
  z : E

/-- Cumulative step weight `A_k = ∑ j ∈ range k, a j` for a step-weight sequence `a : ℕ → ℝ`. -/
@[expose] def agdWeightSum (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, a j

/-- Base case `A_0 = 0`. -/
@[simp, scoped grind =]
theorem agdWeightSum_zero (a : ℕ → ℝ) : agdWeightSum a 0 = 0 := by
  simp [agdWeightSum]

/-- Recurrence `A_{k+1} = A_k + a_k`. -/
@[simp, scoped grind =]
theorem agdWeightSum_succ (a : ℕ → ℝ) (k : ℕ) :
    agdWeightSum a (k + 1) = agdWeightSum a k + a k := by
  simp [agdWeightSum, sum_range_succ]

/-- Cumulative weights are nonnegative when step weights are nonnegative. -/
theorem agdWeightSum_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ℕ) : 0 ≤ agdWeightSum a k :=
  sum_nonneg fun j _ => ha j

scoped grind_pattern agdWeightSum_nonneg => agdWeightSum a k

/-- Cumulative weights are strictly positive for `k > 0` when step weights are positive. -/
theorem agdWeightSum_pos {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {k : ℕ} (hk : 0 < k) :
    0 < agdWeightSum a k :=
  sum_pos (fun j _ => ha j) (nonempty_range_iff.mpr hk.ne')

scoped grind_pattern agdWeightSum_pos => agdWeightSum a k

/-- Extrapolated query point `y_k = (A_k / A_{k+1}) • x_k + (a_k / A_{k+1}) • z_k`. -/
@[expose] noncomputable def agdCoupling (a : ℕ → ℝ) (s : AGDState E) (k : ℕ) : E :=
  (agdWeightSum a k / agdWeightSum a (k + 1)) • s.x +
    (a k / agdWeightSum a (k + 1)) • s.z

/-- One step of general smooth convex AGD with gradient map `grad`, smoothness `L`, and step
weights `a`. -/
@[expose] noncomputable def agdStep (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (k : ℕ)
    (s : AGDState E) : AGDState E where
  x := agdCoupling a s k - (1 / L) • grad (agdCoupling a s k)
  z := s.z - (a k / L) • grad (agdCoupling a s k)

/-- Projection equation for `(agdStep grad L a k s).x`. -/
@[simp, scoped grind =]
theorem agdStep_x (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : AGDState E) :
    (agdStep grad L a k s).x = agdCoupling a s k - (1 / L) • grad (agdCoupling a s k) := rfl

/-- Projection equation for `(agdStep grad L a k s).z`. -/
@[simp, scoped grind =]
theorem agdStep_z (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : AGDState E) :
    (agdStep grad L a k s).z = s.z - (a k / L) • grad (agdCoupling a s k) := rfl

/-- Sequence of `AGDState` iterates starting from `(x₀, x₀)`. -/
@[expose] noncomputable def agdState (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (x₀ : E) :
    ℕ → AGDState E
  | 0 => ⟨x₀, x₀⟩
  | k + 1 => agdStep grad L a k (agdState grad L a x₀ k)

/-- Initial primary iterate of `agdState`. -/
@[simp, scoped grind =]
theorem agdState_zero_x (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (x₀ : E) :
    (agdState grad L a x₀ 0).x = x₀ := rfl

/-- Initial dual iterate of `agdState`. -/
@[simp, scoped grind =]
theorem agdState_zero_z (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (x₀ : E) :
    (agdState grad L a x₀ 0).z = x₀ := rfl

/-- Step recurrence for `agdState`. -/
@[simp, scoped grind =]
theorem agdState_succ (grad : E → E) (L : ℝ) (a : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    agdState grad L a x₀ (k + 1) = agdStep grad L a k (agdState grad L a x₀ k) := rfl

/-- Lyapunov potential `Φ_k = A_k * (f x_k - f u) + (L / 2) * ‖z_k - u‖ ^ 2` for smooth convex
AGD. -/
@[expose] noncomputable def agdPotential (f : E → ℝ) (L : ℝ) (a : ℕ → ℝ) (u : E)
    (s : AGDState E) (k : ℕ) : ℝ :=
  agdWeightSum a k * (f s.x - f u) + L / 2 * ‖s.z - u‖ ^ 2

/-- Algebraic coupling identity: `a_k • (z - u) = A_k • (y - x) + a_k • (y - u)` for
`y = agdCoupling a s k`. -/
private theorem agdCoupling_linear_identity {a : ℕ → ℝ} {k : ℕ}
    (hA1 : agdWeightSum a (k + 1) ≠ 0) (s : AGDState E) (u : E) :
    a k • (s.z - u) =
      agdWeightSum a k • (agdCoupling a s k - s.x) + a k • (agdCoupling a s k - u) := by
  set Ak := agdWeightSum a k
  set Ak1 := agdWeightSum a (k + 1)
  have hsum : Ak + a k = Ak1 := (agdWeightSum_succ a k).symm
  have hscale : Ak1 • agdCoupling a s k = Ak • s.x + a k • s.z := by
    simp only [agdCoupling, smul_add, smul_smul, show agdWeightSum a k = Ak from rfl,
      show agdWeightSum a (k + 1) = Ak1 from rfl, mul_div_cancel₀ _ hA1]
  have hy : Ak • (agdCoupling a s k - s.x) = a k • (s.z - agdCoupling a s k) := by
    have h1 : Ak • agdCoupling a s k + a k • agdCoupling a s k = Ak • s.x + a k • s.z := by
      rw [← add_smul, hsum, hscale]
    simp only [smul_sub]
    rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
  rw [hy, ← smul_add]
  congr 1
  abel

/-- **Single-step Lyapunov monotonicity for general smooth convex AGD**: if `f` is convex and
`L`-smooth (`0 < L`) and `a_k ^ 2 ≤ A_{k+1}` with `0 < a_k`, `0 ≤ A_k`, then
`Φ_{k+1} ≤ Φ_k`. -/
theorem agdPotential_step_le {L : ℝ} {f : E → ℝ} {grad : E → E} {a : ℕ → ℝ} {k : ℕ}
    (hL : 0 < L) (hAk : 0 ≤ agdWeightSum a k) (hak : 0 < a k)
    (hsq : a k ^ 2 ≤ agdWeightSum a (k + 1))
    (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ x y : E, f x + ⟪grad x, y - x⟫ ≤ f y)
    (u : E) (s : AGDState E) :
    agdPotential f L a u (agdStep grad L a k s) (k + 1) ≤ agdPotential f L a u s k := by
  set y := agdCoupling a s k
  set g := grad y
  set Ak := agdWeightSum a k
  set Ak1 := agdWeightSum a (k + 1)
  have hAk1_pos : 0 < Ak1 := by
    rw [show Ak1 = Ak + a k from agdWeightSum_succ a k]
    linarith
  -- Step 1: expand `(L / 2) * ‖z' - u‖ ^ 2`.
  have hz_diff : s.z - (a k / L) • g - u = (s.z - u) - (a k / L) • g := by abel
  have hz_norm : L / 2 * ‖(agdStep grad L a k s).z - u‖ ^ 2 - L / 2 * ‖s.z - u‖ ^ 2 =
      -(a k * ⟪g, s.z - u⟫) + a k ^ 2 / (2 * L) * ‖g‖ ^ 2 := by
    rw [agdStep_z, hz_diff, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (div_nonneg hak.le hL.le), real_inner_smul_right,
      real_inner_comm (s.z - u) g]
    field_simp
    ring
  -- Step 2: couple `a_k * ⟪g, z - u⟫` with convexity at `y` against `s.x` and `u`.
  have hlin : a k * ⟪g, s.z - u⟫ = Ak * ⟪g, y - s.x⟫ + a k * ⟪g, y - u⟫ := by
    have hid := agdCoupling_linear_identity hAk1_pos.ne' s u
    have h1 := congrArg (fun v => ⟪g, v⟫) hid
    simpa only [inner_add_right, real_inner_smul_right] using h1
  have hcx : f y - f s.x ≤ ⟪g, y - s.x⟫ := by
    have h := hconv y s.x
    rw [← neg_sub y s.x, inner_neg_right] at h
    linarith
  have hcu : f y - f u ≤ ⟪g, y - u⟫ := by
    have h := hconv y u
    rw [← neg_sub y u, inner_neg_right] at h
    linarith
  have hcomb : Ak1 * (f y - f u) - Ak * (f s.x - f u) ≤ a k * ⟪g, s.z - u⟫ := by
    have h1 := mul_le_mul_of_nonneg_left hcx hAk
    have h2 := mul_le_mul_of_nonneg_left hcu hak.le
    have hsum : Ak + a k = Ak1 := (agdWeightSum_succ a k).symm
    rw [← hsum]
    linarith
  -- Step 3: `1 / L` gradient descent step from `y` to `x'`.
  have hdesc := mul_le_mul_of_nonneg_left
    (hf.descent_step_inv_le hL (mem_univ y) (mem_univ _)) hAk1_pos.le
  have hquad : a k ^ 2 / (2 * L) * ‖g‖ ^ 2 ≤ Ak1 * (1 / (2 * L) * ‖g‖ ^ 2) := by
    have hden : 0 ≤ ‖g‖ ^ 2 / (2 * L) := div_nonneg (sq_nonneg ‖g‖) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hsq hden
    linarith [show a k ^ 2 / (2 * L) * ‖g‖ ^ 2 = a k ^ 2 * (‖g‖ ^ 2 / (2 * L)) by ring,
      show Ak1 * (1 / (2 * L) * ‖g‖ ^ 2) = Ak1 * (‖g‖ ^ 2 / (2 * L)) by ring]
  simp only [agdPotential, agdStep_x] at hz_norm ⊢
  linarith

/-- **Master convergence theorem for general smooth convex AGD**: for any positive weight sequence
`a` with `a k ^ 2 ≤ A (k + 1)` and any `T > 0`,
`f (agdState grad L a x₀ T).x - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * agdWeightSum a T)`. -/
theorem agdState_sub_le {L : ℝ} {f : E → ℝ} {grad : E → E} {a : ℕ → ℝ}
    (hL : 0 < L) (ha : ∀ k, 0 < a k) (hsq : ∀ k, a k ^ 2 ≤ agdWeightSum a (k + 1))
    (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ x y : E, f x + ⟪grad x, y - x⟫ ≤ f y)
    (x₀ u : E) {T : ℕ} (hT : 0 < T) :
    f (agdState grad L a x₀ T).x - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * agdWeightSum a T) := by
  have hpot : ∀ k : ℕ, agdPotential f L a u (agdState grad L a x₀ k) k ≤
      agdPotential f L a u (agdState grad L a x₀ 0) 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      exact (agdPotential_step_le hL (agdWeightSum_nonneg (fun j => (ha j).le) m) (ha m) (hsq m)
        hf hconv u _).trans ih
  have hT_pot := hpot T
  simp only [agdPotential, agdWeightSum_zero, zero_mul, zero_add, agdState_zero_z] at hT_pot
  have hAT : 0 < agdWeightSum a T := agdWeightSum_pos ha hT
  have hznn : 0 ≤ L / 2 * ‖(agdState grad L a x₀ T).z - u‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Quadratic-recurrence `λ_k` sequence -/

/-- Quadratic-recurrence scalar sequence `λ_0 = 0`, `λ_{k+1} = (1 + √(1 + 4 λ_k²)) / 2`. -/
@[expose] noncomputable def nesterovLambda : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + Real.sqrt (1 + 4 * nesterovLambda k ^ 2)) / 2

/-- Base value `λ_0 = 0`. -/
@[simp, scoped grind =]
theorem nesterovLambda_zero : nesterovLambda 0 = 0 := rfl

/-- Step recurrence `λ_{k+1} = (1 + √(1 + 4 λ_k²)) / 2`. -/
theorem nesterovLambda_succ (k : ℕ) :
    nesterovLambda (k + 1) = (1 + Real.sqrt (1 + 4 * nesterovLambda k ^ 2)) / 2 := rfl

/-- Exact value `λ_1 = 1`. -/
@[simp, scoped grind =]
theorem nesterovLambda_one : nesterovLambda 1 = 1 := by
  simp only [nesterovLambda_succ, nesterovLambda_zero]
  norm_num

/-- Fundamental quadratic identity `λ_{k+1} ^ 2 - λ_k ^ 2 = λ_{k+1}`. -/
theorem nesterovLambda_succ_sq (k : ℕ) :
    nesterovLambda (k + 1) ^ 2 - nesterovLambda k ^ 2 = nesterovLambda (k + 1) := by
  have hnn : 0 ≤ 1 + 4 * nesterovLambda k ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + 4 * nesterovLambda k ^ 2) ^ 2 = 1 + 4 * nesterovLambda k ^ 2 :=
    Real.sq_sqrt hnn
  rw [nesterovLambda_succ]
  nlinarith

/-- For every `k ≥ 1`, `1 ≤ λ_k` (in particular `0 < λ_k`). -/
theorem one_le_nesterovLambda {k : ℕ} (hk : 0 < k) : 1 ≤ nesterovLambda k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [nesterovLambda_succ]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * nesterovLambda m ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (nesterovLambda m)])
  linarith

/-- Positivity `0 < λ_k` for `k > 0`. -/
theorem nesterovLambda_pos {k : ℕ} (hk : 0 < k) : 0 < nesterovLambda k :=
  lt_of_lt_of_le one_pos (one_le_nesterovLambda hk)

scoped grind_pattern nesterovLambda_pos => nesterovLambda k

/-- Linear lower bound `(k + 1) / 2 ≤ λ_k` for all `k ≥ 1`. -/
theorem half_succ_le_nesterovLambda {k : ℕ} (hk : 0 < k) :
    ((k : ℝ) + 1) / 2 ≤ nesterovLambda k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero =>
    rw [nesterovLambda_one]
    norm_num
  | succ n ih =>
    have hih := ih (Nat.succ_pos n)
    rw [nesterovLambda_succ]
    have hsq : ((n + 1 : ℕ) : ℝ) + 1 ≤ Real.sqrt (1 + 4 * nesterovLambda (n + 1) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hmul : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * nesterovLambda (n + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    cast_linarith

/-- The cumulative weights for `a_j = λ_{j+1}` telescope exactly to `λ_k ^ 2`. -/
@[simp, scoped grind =]
theorem agdWeightSum_nesterovLambda (k : ℕ) :
    agdWeightSum (fun j => nesterovLambda (j + 1)) k = nesterovLambda k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [agdWeightSum_succ, ih]
    linarith [nesterovLambda_succ_sq m]

/-- **Accelerated Gradient Descent**: the primary iterate sequence `x_k` generated with
`a_j = λ_{j+1}`. -/
@[expose] noncomputable def nesterovAGD (grad : E → E) (L : ℝ) (x₀ : E) (k : ℕ) : E :=
  (agdState grad L (fun j => nesterovLambda (j + 1)) x₀ k).x

/-- Initial iterate of `nesterovAGD`. -/
@[simp, scoped grind =]
theorem nesterovAGD_zero (grad : E → E) (L : ℝ) (x₀ : E) : nesterovAGD grad L x₀ 0 = x₀ := rfl

/-- Extrapolated query point `y_k` of `nesterovAGD`. -/
@[expose] noncomputable def nesterovAGDQuery (grad : E → E) (L : ℝ) (x₀ : E) (k : ℕ) : E :=
  agdCoupling (fun j => nesterovLambda (j + 1))
    (agdState grad L (fun j => nesterovLambda (j + 1)) x₀ k) k

/-- Initial query point `y_0 = x₀`. -/
@[simp, scoped grind =]
theorem nesterovAGDQuery_zero (grad : E → E) (L : ℝ) (x₀ : E) :
    nesterovAGDQuery grad L x₀ 0 = x₀ := by
  simp [nesterovAGDQuery, agdCoupling]

/-- **Exact 2-sequence momentum equivalence**: `x_{k+1} = y_k - (1 / L) • grad y_k` and
`y_{k+1} = x_{k+1} + ((λ_{k+1} - 1) / λ_{k+2}) • (x_{k+1} - x_k)`. -/
theorem nesterovAGD_momentum_eq (grad : E → E) (L : ℝ) (x₀ : E) (k : ℕ) :
    nesterovAGD grad L x₀ (k + 1) =
        nesterovAGDQuery grad L x₀ k - (1 / L) • grad (nesterovAGDQuery grad L x₀ k) ∧
      nesterovAGDQuery grad L x₀ (k + 1) =
        nesterovAGD grad L x₀ (k + 1) +
          ((nesterovLambda (k + 1) - 1) / nesterovLambda (k + 2)) •
            (nesterovAGD grad L x₀ (k + 1) - nesterovAGD grad L x₀ k) := by
  refine ⟨rfl, ?_⟩
  set s := agdState grad L (fun j => nesterovLambda (j + 1)) x₀ k
  set y := nesterovAGDQuery grad L x₀ k
  set x' := nesterovAGD grad L x₀ (k + 1)
  set l1 := nesterovLambda (k + 1)
  set l2 := nesterovLambda (k + 2)
  have hl1 : l1 ≠ 0 := (nesterovLambda_pos (Nat.succ_pos k)).ne'
  have hl2 : l2 ≠ 0 := (nesterovLambda_pos (Nat.succ_pos (k + 1))).ne'
  have hsq1 : nesterovLambda k ^ 2 = l1 * (l1 - 1) := by
    linarith [nesterovLambda_succ_sq k]
  have hsq2 : l1 ^ 2 = l2 * (l2 - 1) := by
    linarith [nesterovLambda_succ_sq (k + 1)]
  have hz : s.z = l1 • y - (l1 - 1) • s.x := by
    have hy_def : y = (nesterovLambda k ^ 2 / l1 ^ 2) • s.x + (l1 / l1 ^ 2) • s.z := by
      simp only [y, nesterovAGDQuery, agdCoupling, agdWeightSum_nesterovLambda, s, l1]
    have hmul : l1 • y = (l1 - 1) • s.x + s.z := by
      rw [hy_def, smul_add, smul_smul, smul_smul, hsq1]
      have hc1 : l1 * (l1 * (l1 - 1) / l1 ^ 2) = l1 - 1 := by field_simp
      have hc2 : l1 * (l1 / l1 ^ 2) = 1 := by field_simp
      rw [hc1, hc2, one_smul]
    rw [hmul]
    abel
  have hz' : (agdState grad L (fun j => nesterovLambda (j + 1)) x₀ (k + 1)).z =
      l1 • x' - (l1 - 1) • s.x := by
    change s.z - (l1 / L) • grad y = l1 • (y - (1 / L) • grad y) - (l1 - 1) • s.x
    rw [hz, smul_sub, smul_smul]
    have hdiv : l1 * (1 / L) = l1 / L := mul_one_div l1 L
    rw [hdiv]
    abel
  have hy' : nesterovAGDQuery grad L x₀ (k + 1) =
      (l1 ^ 2 / l2 ^ 2) • x' + (l2 / l2 ^ 2) • (l1 • x' - (l1 - 1) • s.x) := by
    simp only [nesterovAGDQuery, agdCoupling, agdWeightSum_nesterovLambda, hz', l1, l2, x',
      nesterovAGD]
  rw [hy', smul_sub, smul_smul, smul_smul, ← add_sub_assoc, ← add_smul, smul_sub]
  have ha : l1 ^ 2 / l2 ^ 2 + l2 / l2 ^ 2 * l1 = 1 + (l1 - 1) / l2 := by
    rw [hsq2]
    field_simp
    ring
  have hb : l2 / l2 ^ 2 * (l1 - 1) = (l1 - 1) / l2 := by
    field_simp
  rw [ha, hb, add_smul, one_smul]
  change x' + ((l1 - 1) / l2) • x' - ((l1 - 1) / l2) • s.x =
    x' + (((l1 - 1) / l2) • x' - ((l1 - 1) / l2) • s.x)
  abel

/-- **`O(L ‖x₀ - u‖² / (T + 1)²)` Accelerated Gradient Convergence**: for any convex `L`-smooth
function (`0 < L`), starting point `x₀`, comparator `u`, and `T ≥ 1`,
`f (nesterovAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / (T + 1) ^ 2`. -/
theorem nesterovAGD_convergence_le {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ x y : E, f x + ⟪grad x, y - x⟫ ≤ f y)
    (x₀ u : E) {T : ℕ} (hT : 0 < T) :
    f (nesterovAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2 := by
  have hbase := agdState_sub_le (a := fun j => nesterovLambda (j + 1)) hL
    (fun k => nesterovLambda_pos (Nat.succ_pos k))
    (fun k => by rw [agdWeightSum_nesterovLambda])
    hf hconv x₀ u hT
  rw [agdWeightSum_nesterovLambda] at hbase
  have hlam : ((T : ℝ) + 1) / 2 ≤ nesterovLambda T := half_succ_le_nesterovLambda hT
  have hsq : (((T : ℝ) + 1) / 2) ^ 2 ≤ nesterovLambda T ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlam 2
  have hden : 2 * (((T : ℝ) + 1) / 2) ^ 2 ≤ 2 * nesterovLambda T ^ 2 := by linarith
  refine hbase.trans ?_
  have hstep : L * ‖x₀ - u‖ ^ 2 / (2 * nesterovLambda T ^ 2) ≤
      L * ‖x₀ - u‖ ^ 2 / (2 * (((T : ℝ) + 1) / 2) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  refine hstep.trans_eq ?_
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  field_simp

/-! ### Rational polynomial-weight variant `a_k = (k + 2) / 2` -/

/-- Rational polynomial AGD step weight `a_k = (k + 2) / 2`. -/
@[expose] noncomputable def nesterovPolyWeight (k : ℕ) : ℝ := ((k : ℝ) + 2) / 2

/-- Closed-form cumulative weight `A_k = k * (k + 3) / 4` for `nesterovPolyWeight`. -/
@[simp, scoped grind =]
theorem agdWeightSum_nesterovPolyWeight (k : ℕ) :
    agdWeightSum nesterovPolyWeight k = (k : ℝ) * ((k : ℝ) + 3) / 4 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [agdWeightSum_succ, ih, nesterovPolyWeight]
    push_cast
    ring

/-- Polynomial-weight accelerated gradient descent iterates using `a_k = (k + 2) / 2`. -/
@[expose] noncomputable def nesterovPolyAGD (grad : E → E) (L : ℝ) (x₀ : E) (k : ℕ) : E :=
  (agdState grad L nesterovPolyWeight x₀ k).x

/-- Initial iterate of `nesterovPolyAGD`. -/
@[simp, scoped grind =]
theorem nesterovPolyAGD_zero (grad : E → E) (L : ℝ) (x₀ : E) :
    nesterovPolyAGD grad L x₀ 0 = x₀ := rfl

/-- **`O(L ‖x₀ - u‖² / (T (T + 3)))` convergence of polynomial-weight AGD**: for `0 < L` and
`0 < T`, `f (nesterovPolyAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / (T * (T + 3))`. -/
theorem nesterovPolyAGD_convergence_le {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hL : 0 < L) (hf : IsLSmoothOn Set.univ L f grad)
    (hconv : ∀ x y : E, f x + ⟪grad x, y - x⟫ ≤ f y)
    (x₀ u : E) {T : ℕ} (hT : 0 < T) :
    f (nesterovPolyAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) * ((T : ℝ) + 3)) := by
  have hbase := agdState_sub_le (a := nesterovPolyWeight) hL
    (fun k => by
      dsimp only [nesterovPolyWeight]
      positivity)
    (fun k => by
      rw [agdWeightSum_nesterovPolyWeight, nesterovPolyWeight]
      cast_nlinarith [Nat.cast_nonneg (α := ℝ) k])
    hf hconv x₀ u hT
  rw [agdWeightSum_nesterovPolyWeight] at hbase
  refine hbase.trans_eq ?_
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  field_simp
  ring

/-! ### Strongly convex constant-momentum accelerated gradient scheme -/

/-- Extrapolated query point `y = (1 / (1 + α)) • s.x + (α / (1 + α)) • s.z` for strongly convex
accelerated gradient descent with parameter `α = √(μ / L)`. -/
@[expose] noncomputable def scAGDCoupling (α : ℝ) (s : AGDState E) : E :=
  (1 / (1 + α)) • s.x + (α / (1 + α)) • s.z

/-- One step of the strongly convex constant-momentum accelerated gradient scheme for `μ`-strongly
convex `L`-smooth functions. -/
@[expose] noncomputable def scAGDStep (grad : E → E) (μ L : ℝ) (s : AGDState E) : AGDState E :=
  let α := Real.sqrt (μ / L)
  let y := scAGDCoupling α s
  ⟨y - (1 / L) • grad y, (1 - α) • s.z + α • y - (α / μ) • grad y⟩

/-- Primary component of `scAGDStep`. -/
@[simp, scoped grind =]
theorem scAGDStep_x (grad : E → E) (μ L : ℝ) (s : AGDState E) :
    (scAGDStep grad μ L s).x =
      scAGDCoupling (Real.sqrt (μ / L)) s -
        (1 / L) • grad (scAGDCoupling (Real.sqrt (μ / L)) s) := rfl

/-- Dual component of `scAGDStep`. -/
@[simp, scoped grind =]
theorem scAGDStep_z (grad : E → E) (μ L : ℝ) (s : AGDState E) :
    (scAGDStep grad μ L s).z =
      (1 - Real.sqrt (μ / L)) • s.z +
        Real.sqrt (μ / L) • scAGDCoupling (Real.sqrt (μ / L)) s -
        (Real.sqrt (μ / L) / μ) • grad (scAGDCoupling (Real.sqrt (μ / L)) s) := rfl

/-- Sequence of `AGDState` iterates for the strongly convex constant-momentum accelerated gradient
scheme. -/
@[expose] noncomputable def scAGDState (grad : E → E) (μ L : ℝ) (x₀ : E) : ℕ → AGDState E
  | 0 => ⟨x₀, x₀⟩
  | k + 1 => scAGDStep grad μ L (scAGDState grad μ L x₀ k)

/-- Initial primary component of `scAGDState`. -/
@[simp, scoped grind =]
theorem scAGDState_zero_x (grad : E → E) (μ L : ℝ) (x₀ : E) :
    (scAGDState grad μ L x₀ 0).x = x₀ := rfl

/-- Initial dual component of `scAGDState`. -/
@[simp, scoped grind =]
theorem scAGDState_zero_z (grad : E → E) (μ L : ℝ) (x₀ : E) :
    (scAGDState grad μ L x₀ 0).z = x₀ := rfl

/-- Step recurrence for `scAGDState`. -/
@[simp, scoped grind =]
theorem scAGDState_succ (grad : E → E) (μ L : ℝ) (x₀ : E) (k : ℕ) :
    scAGDState grad μ L x₀ (k + 1) = scAGDStep grad μ L (scAGDState grad μ L x₀ k) := rfl

/-- Primary iterate sequence `x_k` of the strongly convex constant-momentum accelerated gradient
scheme. -/
@[expose] noncomputable def nesterovSCAGD (grad : E → E) (μ L : ℝ) (x₀ : E) (k : ℕ) : E :=
  (scAGDState grad μ L x₀ k).x

/-- Query point sequence `y_k` of the strongly convex constant-momentum accelerated gradient
scheme. -/
@[expose] noncomputable def nesterovSCAGDQuery (grad : E → E) (μ L : ℝ) (x₀ : E) (k : ℕ) : E :=
  scAGDCoupling (Real.sqrt (μ / L)) (scAGDState grad μ L x₀ k)

/-- Initial primary iterate of `nesterovSCAGD`. -/
@[simp, scoped grind =]
theorem nesterovSCAGD_zero (grad : E → E) (μ L : ℝ) (x₀ : E) :
    nesterovSCAGD grad μ L x₀ 0 = x₀ := rfl

/-- Initial query point `y_0 = x₀`. -/
@[simp, scoped grind =]
theorem nesterovSCAGDQuery_zero (grad : E → E) (μ L : ℝ) (x₀ : E) :
    nesterovSCAGDQuery grad μ L x₀ 0 = x₀ := by
  simp only [nesterovSCAGDQuery, scAGDCoupling, scAGDState, ← add_smul]
  have hpos : 0 < 1 + Real.sqrt (μ / L) := by positivity
  have h1 : 1 / (1 + Real.sqrt (μ / L)) + Real.sqrt (μ / L) / (1 + Real.sqrt (μ / L)) = 1 := by
    field_simp
  rw [h1, one_smul]

/-- **Exact 2-sequence momentum equivalence for the strongly convex constant-momentum scheme**:
`x_{k+1} = y_k - (1 / L) • grad y_k` and
`y_{k+1} = x_{k+1} + ((√(L / μ) - 1) / (√(L / μ) + 1)) • (x_{k+1} - x_k)`. -/
theorem nesterovSCAGD_momentum_eq (grad : E → E) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (x₀ : E) (k : ℕ) :
    nesterovSCAGD grad μ L x₀ (k + 1) =
        nesterovSCAGDQuery grad μ L x₀ k - (1 / L) • grad (nesterovSCAGDQuery grad μ L x₀ k) ∧
      nesterovSCAGDQuery grad μ L x₀ (k + 1) =
        nesterovSCAGD grad μ L x₀ (k + 1) +
          ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) •
            (nesterovSCAGD grad μ L x₀ (k + 1) - nesterovSCAGD grad μ L x₀ k) := by
  refine ⟨rfl, ?_⟩
  set α := Real.sqrt (μ / L)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hα_sq : α ^ 2 = μ / L := Real.sq_sqrt (div_nonneg hμ.le hL.le)
  have h1α : 0 < 1 + α := by linarith
  set s := scAGDState grad μ L x₀ k
  set y := nesterovSCAGDQuery grad μ L x₀ k
  set x' := nesterovSCAGD grad μ L x₀ (k + 1)
  have hβ : (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1) = (1 - α) / (1 + α) := by
    have hinv : Real.sqrt (L / μ) = 1 / α := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    rw [hinv]
    field_simp
  have hαz : α • s.z = (1 + α) • y - s.x := by
    have hy_def : (1 + α) • y = s.x + α • s.z := by
      simp only [y, nesterovSCAGDQuery, scAGDCoupling, smul_add, smul_smul,
        mul_div_cancel₀ _ h1α.ne', one_smul, α, s]
    rw [hy_def]
    abel
  have hα2 : α * (α / μ) = 1 / L := by
    rw [← mul_div_assoc, ← sq, hα_sq]
    field_simp
  have hαz' : α • (scAGDState grad μ L x₀ (k + 1)).z =
      x' - (1 - α) • s.x := by
    change α • ((1 - α) • s.z + α • y - (α / μ) • grad y) =
      (y - (1 / L) • grad y) - (1 - α) • s.x
    rw [smul_sub, smul_add, smul_smul, mul_comm α (1 - α), ← smul_smul, hαz, smul_smul,
      smul_smul, hα2, smul_sub, smul_smul]
    have hc : (1 - α) * (1 + α) + α * α = 1 := by ring
    rw [← add_sub_right_comm, ← add_smul, hc, one_smul]
    abel
  have hy' : (1 + α) • nesterovSCAGDQuery grad μ L x₀ (k + 1) =
      (1 + α) • x' + (1 - α) • (x' - s.x) := by
    have h1 : (1 + α) • nesterovSCAGDQuery grad μ L x₀ (k + 1) =
        x' + α • (scAGDState grad μ L x₀ (k + 1)).z := by
      simp only [nesterovSCAGDQuery, scAGDCoupling, smul_add, smul_smul,
        mul_div_cancel₀ _ h1α.ne', one_smul, α, x', nesterovSCAGD]
    rw [h1, hαz']
    module
  rw [hβ]
  have hmul := congrArg (fun v => (1 / (1 + α)) • v) hy'
  simp only [smul_add, smul_smul] at hmul
  have hc1 : 1 / (1 + α) * (1 + α) = 1 := one_div_mul_cancel h1α.ne'
  have hc2 : 1 / (1 + α) * (1 - α) = (1 - α) / (1 + α) := by ring
  simpa only [hc1, hc2, one_smul, s, nesterovSCAGD] using hmul

/-- Lyapunov potential `Ψ(x, z) = (f x - f u) + (μ / 2) * ‖z - u‖ ^ 2` for strongly convex
accelerated gradient descent. -/
@[expose] noncomputable def scAGDPotential (f : E → ℝ) (μ : ℝ) (u : E) (s : AGDState E) : ℝ :=
  (f s.x - f u) + μ / 2 * ‖s.z - u‖ ^ 2

/-- Algebraic identity for the strongly convex coupling step:
`α • ((1 - α) • (z - u) + α • (y - u)) = (1 - α) • (y - x) + α • (y - u)`. -/
private theorem scAGDCoupling_linear_identity {α : ℝ} (h1α : 1 + α ≠ 0) (s : AGDState E) (u : E) :
    α • ((1 - α) • (s.z - u) + α • (scAGDCoupling α s - u)) =
      (1 - α) • (scAGDCoupling α s - s.x) + α • (scAGDCoupling α s - u) := by
  have hy : α • (s.z - scAGDCoupling α s) = scAGDCoupling α s - s.x := by
    have h1 : (1 + α) • scAGDCoupling α s = s.x + α • s.z := by
      simp only [scAGDCoupling, smul_add, smul_smul, mul_div_cancel₀ _ h1α, one_smul]
    have h2 : scAGDCoupling α s + α • scAGDCoupling α s = s.x + α • s.z := by
      simpa only [add_smul, one_smul] using h1
    rw [smul_sub, sub_eq_sub_iff_add_eq_add]
    calc α • s.z + s.x = s.x + α • s.z := add_comm _ _
      _ = scAGDCoupling α s + α • scAGDCoupling α s := h2.symm
  have hsplit : s.z - u = (s.z - scAGDCoupling α s) + (scAGDCoupling α s - u) := by abel
  rw [hsplit, smul_add, smul_add, smul_add, smul_smul, mul_comm α (1 - α), ← smul_smul, hy]
  module

/-- **Single-step Lyapunov contraction for strongly convex accelerated gradient descent**:
for `0 < μ ≤ L`, `L`-smooth and `μ`-strongly convex `f`,
`Ψ(scAGDStep grad μ L s) ≤ (1 - √(μ / L)) * Ψ(s)`. -/
theorem scAGDPotential_step_le {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (u : E) (s : AGDState E) :
    scAGDPotential f μ u (scAGDStep grad μ L s) ≤
      (1 - Real.sqrt (μ / L)) * scAGDPotential f μ u s := by
  have hL : 0 < L := hμ.trans_le hμL
  set α := Real.sqrt (μ / L)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hα_le : α ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL)
  have hα_sq : α ^ 2 = μ / L := Real.sq_sqrt (div_nonneg hμ.le hL.le)
  have h1α : 0 < 1 + α := by linarith
  set y := scAGDCoupling α s
  set g := grad y
  set w := (1 - α) • (s.z - u) + α • (y - u)
  -- Step 1: exact inner-product parallelogram identity for `‖w‖ ^ 2`.
  have hw_sq : ‖w‖ ^ 2 ≤ (1 - α) * ‖s.z - u‖ ^ 2 + α * ‖y - u‖ ^ 2 := by
    have hid : ‖w‖ ^ 2 + (1 - α) * α * ‖(s.z - u) - (y - u)‖ ^ 2 =
        (1 - α) * ‖s.z - u‖ ^ 2 + α * ‖y - u‖ ^ 2 := by
      rw [show w = (1 - α) • (s.z - u) + α • (y - u) from rfl, norm_add_sq_real,
        norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hα_le), Real.norm_of_nonneg hα_pos.le,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hnn : 0 ≤ (1 - α) * α * ‖(s.z - u) - (y - u)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) hα_pos.le) (sq_nonneg _)
    linarith
  -- Step 2: expand `(μ / 2) * ‖z' - u‖ ^ 2` around `w - (α / μ) • g`.
  have hz_eq : (scAGDStep grad μ L s).z - u = w - (α / μ) • g := by
    simp only [scAGDStep, α, y, g, w]
    module
  have hz_exp : μ / 2 * ‖(scAGDStep grad μ L s).z - u‖ ^ 2 =
      μ / 2 * ‖w‖ ^ 2 - α * ⟪g, w⟫ + 1 / (2 * L) * ‖g‖ ^ 2 := by
    rw [hz_eq, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (div_nonneg hα_pos.le hμ.le), mul_pow, real_inner_smul_right,
      real_inner_comm g w]
    have hcoeff : μ / 2 * ((α / μ) ^ 2 * ‖g‖ ^ 2) = 1 / (2 * L) * ‖g‖ ^ 2 := by
      rw [div_pow, hα_sq]
      field_simp
    have hcross : μ / 2 * (2 * (α / μ * ⟪g, w⟫)) = α * ⟪g, w⟫ := by
      field_simp
    linarith
  -- Step 3: relate `α * ⟪g, w⟫` to `(1 - α) * ⟪g, y - x⟫ + α * ⟪g, y - u⟫`.
  have hlin : α * ⟪g, w⟫ = (1 - α) * ⟪g, y - s.x⟫ + α * ⟪g, y - u⟫ := by
    have hid := scAGDCoupling_linear_identity h1α.ne' s u
    have h1 := congrArg (fun v => ⟪g, v⟫) hid
    simpa only [w, inner_add_right, real_inner_smul_right] using h1
  -- Step 4: convexity at `y` against `s.x` and `μ`-strong convexity at `y` against `u`.
  have hcx : f y - f s.x ≤ ⟪g, y - s.x⟫ := by
    have h := hsc y s.x
    rw [← neg_sub y s.x, inner_neg_right, norm_neg] at h
    have hnn : 0 ≤ μ / 2 * ‖y - s.x‖ ^ 2 := by positivity
    linarith
  have hcu : f y - f u + μ / 2 * ‖y - u‖ ^ 2 ≤ ⟪g, y - u⟫ := by
    have h := hsc y u
    rw [← neg_sub y u, inner_neg_right, norm_neg] at h
    linarith
  have hdesc := hf.descent_step_inv_le hL (mem_univ y) (mem_univ _)
  have hcx_m := mul_le_mul_of_nonneg_left hcx (sub_nonneg.mpr hα_le)
  have hcu_m := mul_le_mul_of_nonneg_left hcu hα_pos.le
  have hw_m := mul_le_mul_of_nonneg_left hw_sq (div_nonneg hμ.le zero_le_two)
  simp only [scAGDPotential, scAGDStep] at hz_exp ⊢
  linarith

/-- **Strongly Convex Accelerated Gradient Linear Convergence**: for `0 < μ ≤ L`, `L`-smooth and
`μ`-strongly convex `f`, starting point `x₀`, comparator `u`, and any `T : ℕ`,
`f (nesterovSCAGD grad μ L x₀ T) - f u ≤ (1 - √(μ / L)) ^ T * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2)`.
-/
theorem nesterovSCAGD_linear_rate {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ u : E) (T : ℕ) :
    f (nesterovSCAGD grad μ L x₀ T) - f u ≤
      (1 - Real.sqrt (μ / L)) ^ T * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hα_le : Real.sqrt (μ / L) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL)
  have hpot : ∀ k : ℕ, scAGDPotential f μ u (scAGDState grad μ L x₀ k) ≤
      (1 - Real.sqrt (μ / L)) ^ k * scAGDPotential f μ u (scAGDState grad μ L x₀ 0) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep := scAGDPotential_step_le hμ hμL hf hsc u (scAGDState grad μ L x₀ m)
      have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα_le)
      calc scAGDPotential f μ u (scAGDState grad μ L x₀ (m + 1))
          ≤ (1 - Real.sqrt (μ / L)) * scAGDPotential f μ u (scAGDState grad μ L x₀ m) := hstep
        _ ≤ (1 - Real.sqrt (μ / L)) * ((1 - Real.sqrt (μ / L)) ^ m *
              scAGDPotential f μ u (scAGDState grad μ L x₀ 0)) := hmul
        _ = (1 - Real.sqrt (μ / L)) ^ (m + 1) *
              scAGDPotential f μ u (scAGDState grad μ L x₀ 0) := by
            rw [pow_succ']
            ring
  have hT := hpot T
  simp only [scAGDPotential, scAGDState] at hT
  have hznn : 0 ≤ μ / 2 * ‖(scAGDState grad μ L x₀ T).z - u‖ ^ 2 := by positivity
  rw [nesterovSCAGD]
  linarith

/-- Lifting a contraction upper bound `(1 - √(μ / L)) ^ k ≤ c ≤ 1` to arbitrary comparators `u`
without assuming `f u ≤ f x₀`, using `f (x_k) ≤ f x₀` (from `nesterovSCAGD_linear_rate` at
`u = x₀`) when `f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2 < 0`. -/
private theorem nesterovSCAGD_le_of_pow_le {μ L c : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ u : E) (k : ℕ) (hpow : (1 - Real.sqrt (μ / L)) ^ k ≤ c) (hc1 : c ≤ 1) :
    f (nesterovSCAGD grad μ L x₀ k) - f u ≤ c * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2) := by
  set I := f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2
  rcases le_total 0 I with hI | hI
  · exact (nesterovSCAGD_linear_rate hμ hμL hf hsc x₀ u k).trans
      (mul_le_mul_of_nonneg_right hpow hI)
  · have hdec := nesterovSCAGD_linear_rate hμ hμL hf hsc x₀ x₀ k
    simp only [sub_self, norm_zero, sq, mul_zero, add_zero] at hdec
    have hnn : 0 ≤ μ / 2 * ‖x₀ - u‖ ^ 2 := by positivity
    have hle : f (nesterovSCAGD grad μ L x₀ k) - f u ≤ I := by
      dsimp only [I]
      linarith
    nlinarith

/-- **Exponential convergence form** of strongly convex Nesterov AGD: for every comparator `u`,
`f (nesterovSCAGD grad μ L x₀ T) - f u ≤ exp (-√(μ / L) * T) * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2)`.
-/
theorem nesterovSCAGD_exp_rate {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ u : E) (T : ℕ) :
    f (nesterovSCAGD grad μ L x₀ T) - f u ≤
      Real.exp (-Real.sqrt (μ / L) * (T : ℝ)) * (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hα_le : Real.sqrt (μ / L) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL)
  have hexp : 1 - Real.sqrt (μ / L) ≤ Real.exp (-Real.sqrt (μ / L)) := by
    linarith [Real.add_one_le_exp (-Real.sqrt (μ / L))]
  have hpow : (1 - Real.sqrt (μ / L)) ^ T ≤ Real.exp (-Real.sqrt (μ / L) * (T : ℝ)) := by
    calc (1 - Real.sqrt (μ / L)) ^ T
        ≤ Real.exp (-Real.sqrt (μ / L)) ^ T := pow_le_pow_left₀ (sub_nonneg.mpr hα_le) hexp T
      _ = Real.exp ((T : ℝ) * (-Real.sqrt (μ / L))) :=
            (Real.exp_natCast_mul T (-Real.sqrt (μ / L))).symm
      _ = Real.exp (-Real.sqrt (μ / L) * (T : ℝ)) := by ring_nf
  have hle1 : Real.exp (-Real.sqrt (μ / L) * (T : ℝ)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ Real.sqrt (μ / L) * (T : ℝ) := by positivity
    linarith
  exact nesterovSCAGD_le_of_pow_le hμ hμL hf hsc x₀ u T hpow hle1

/-- **Distance-only linear bound at a stationary point (`grad u = 0`)**:
`f (nesterovSCAGD grad μ L x₀ T) - f u ≤ ((L + μ) / 2) * (1 - √(μ / L)) ^ T * ‖x₀ - u‖ ^ 2`. -/
theorem nesterovSCAGD_linear_rate_of_grad_eq_zero {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ : E) {u : E} (hu : grad u = 0) (T : ℕ) :
    f (nesterovSCAGD grad μ L x₀ T) - f u ≤
      (L + μ) / 2 * (1 - Real.sqrt (μ / L)) ^ T * ‖x₀ - u‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hα_le : Real.sqrt (μ / L) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL)
  have hsm := hf u (mem_univ u) x₀ (mem_univ x₀)
  rw [hu, inner_zero_left, add_zero] at hsm
  have hinit : f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2 ≤ (L + μ) / 2 * ‖x₀ - u‖ ^ 2 := by
    linarith
  have hbase := nesterovSCAGD_linear_rate hμ hμL hf hsc x₀ u T
  have hmul := mul_le_mul_of_nonneg_left hinit (pow_nonneg (sub_nonneg.mpr hα_le) T)
  linarith

/-- Algebraic comparison `(1 - √(μ / L)) ^ 2 ≤ (√(L / μ) - 1) / (√(L / μ) + 1)` for `0 < μ ≤ L`.
-/
private theorem one_sub_sqrt_div_sq_le_kappa_ratio {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    (1 - Real.sqrt (μ / L)) ^ 2 ≤ (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1) := by
  have hL : 0 < L := hμ.trans_le hμL
  set s := Real.sqrt (L / μ)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr ((one_le_div hμ).mpr hμL)
  have hinv : Real.sqrt (μ / L) = 1 / s := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [hinv]
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hs1pos : 0 < s + 1 := by linarith
  have hlhs : (1 - 1 / s) ^ 2 = (s - 1) ^ 2 / s ^ 2 := by
    field_simp
  rw [hlhs, div_le_div_iff₀ (sq_pos_of_pos hs0) hs1pos]
  nlinarith [sub_nonneg.mpr hs1]

/-- **Two-step `((√κ - 1) / (√κ + 1)) ^ T` contraction bound** for the strongly convex
constant-momentum accelerated gradient scheme: since each step contracts by `1 - 1 / √κ`
(`nesterovSCAGD_linear_rate`) and `(1 - 1 / √κ) ^ 2 ≤ (√κ - 1) / (√κ + 1)`, every `2 * T` steps
contract by at least `((√κ - 1) / (√κ + 1)) ^ T` for every comparator `u`. -/
theorem nesterovSCAGD_two_step_kappa_rate {μ L : ℝ} {f : E → ℝ} {grad : E → E}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : IsLSmoothOn Set.univ L f grad)
    (hsc : ∀ x y : E, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x₀ u : E) (T : ℕ) :
    f (nesterovSCAGD grad μ L x₀ (2 * T)) - f u ≤
      ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ T *
        (f x₀ - f u + μ / 2 * ‖x₀ - u‖ ^ 2) := by
  have hratio := one_sub_sqrt_div_sq_le_kappa_ratio hμ hμL
  have hpow : (1 - Real.sqrt (μ / L)) ^ (2 * T) ≤
      ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ T := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hratio T
  have hs1 : 1 ≤ Real.sqrt (L / μ) := Real.one_le_sqrt.mpr ((one_le_div hμ).mpr hμL)
  have hle1 : ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ T ≤ 1 :=
    pow_le_one₀ (div_nonneg (sub_nonneg.mpr hs1) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
  exact nesterovSCAGD_le_of_pow_le hμ hμL hf hsc x₀ u (2 * T) hpow hle1

end Cslib.Algorithms.Optimization.FirstOrder
