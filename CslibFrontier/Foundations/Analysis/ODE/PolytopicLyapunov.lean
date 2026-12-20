/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `LinearLyapunov.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Matrix

/-!
# A common quadratic Lyapunov function on a matrix polytope

Fix a real matrix `P ≻ 0` and a rate `α`. The **decay inequality**

  `Aᵀ P + P A + 2 α P ⪯ 0`, written `(-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef`,

is linear in `A`, so the set of matrices that satisfy it is convex: if it holds at the vertices
`A₁, …, A_N` of a polytope, it holds on their whole convex hull
(`Cslib.ForMathlib.Matrix.posSemidef_lyapunov_of_mem_convexHull`). This is the vertex rule for a
common quadratic Lyapunov function of a polytopic linear differential inclusion
([Boyd, El Ghaoui, Feron and Balakrishnan][BoydElGhaouiFeronBalakrishnan1994], §5.1: the
quadratic stability condition (5.8), p. 62, and the decay-rate condition
`Aᵢᵀ P + P Aᵢ + 2 α P ≤ 0` of §5.1.3, (5.20), p. 67).

Along any solution of the **time-varying** system `ẋ (t) = A (t) x (t)` whose matrix satisfies
the decay inequality at every `t ≥ 0`, the energy `V = xᵀ P x` has right derivative
`xᵀ (A (t)ᵀ P + P A (t)) x ≤ -2 α V`, so `V (x t) ≤ exp (-2 α t) V (x 0)`
(`Cslib.ForMathlib.Matrix.dotProduct_mulVec_le_exp_of_posSemidef`). With `P ≻ 0` this gives a
uniform exponential bound `‖x t‖ ≤ M exp (-α t) ‖x 0‖` in the Euclidean norm, with one constant `M`
that depends only on `P` and serves every admissible matrix function `A (·)` and every solution
(`Cslib.ForMathlib.Matrix.exists_norm_le_exp_of_posDef`). So a common `P` proves **quadratic
stability**: stability under arbitrarily time-varying parameters inside the polytope, not only for
each frozen parameter value. No regularity of `t ↦ A t` is assumed. Solutions are continuous on
`[0, ∞)` with right derivatives `A (t) x (t)` at every `t ≥ 0`, which covers right-continuous
switching between matrices, where the solution has corners.

Of the cited conditions, only the sufficient direction is proved, and only for these
trajectories: the decay inequality at the vertices gives the exponential bound. The book states
the converse as well (the condition is equivalent to `dV (x) / dt ≤ -2 α V (x)` along all
trajectories of the inclusion), which is not formalized. The theorem only asserts that some `M`
exists; the proof takes `M = sqrt ((‖P‖ + 1) / m)`, for the operator norm `‖P‖` and some `m > 0`
with `m ‖y‖² ≤ yᵀ P y`, a constant that depends on `P`. It is not the condition-number constant
of the book's bound `‖x t‖ ≤ e^{-α t} κ (P) ^ (1 / 2) ‖x 0‖` on p. 66, which is not stated here.

For a frozen matrix `A` the same constant bounds the trajectories of `ẋ = A x` at the rate `α`
(`Cslib.ForMathlib.Matrix.exists_norm_le_exp_toEuclideanCLM_of_posSemidef_decay`), and with `α > 0`
it is exponentially stable in the sense of `ContinuousLinearMap.IsExponentiallyStable`
(`Cslib.ForMathlib.Matrix.isExponentiallyStable_toEuclideanCLM_of_posSemidef_decay`).

## Main results

* `Cslib.ForMathlib.Matrix.posSemidef_lyapunov_of_mem_convexHull`: the vertex rule.
* `Cslib.ForMathlib.Matrix.dotProduct_mulVec_le_exp_of_posSemidef`: energy decay for time-varying
  matrices.
* `Cslib.ForMathlib.Matrix.exists_norm_le_exp_of_posDef`: uniform exponential stability for
  time-varying matrices.
* `Cslib.ForMathlib.Matrix.exists_norm_le_exp_toEuclideanCLM_of_posSemidef_decay`,
  `Cslib.ForMathlib.Matrix.isExponentiallyStable_toEuclideanCLM_of_posSemidef_decay`: the frozen
  case.

## References

* [S. Boyd, L. El Ghaoui, E. Feron and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*][BoydElGhaouiFeronBalakrishnan1994], §5.1, (5.8) p. 62; §5.1.3, (5.20) p. 67
  and the bound with `κ (P) ^ (1 / 2)` on p. 66.
-/

public section

open Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.Matrix

variable {n : Type*} [Fintype n]

/-- **The vertex rule.** If `P` and `α` satisfy the decay inequality
`Aᵀ P + P A + 2 α P ⪯ 0` for every matrix of a set `S`, they satisfy it on the convex hull of
`S`. -/
theorem posSemidef_lyapunov_of_mem_convexHull {P : Matrix n n ℝ} {α : ℝ}
    {S : Set (Matrix n n ℝ)} (hS : ∀ A ∈ S, (-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef)
    {A : Matrix n n ℝ} (hA : A ∈ convexHull ℝ S) :
    (-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef := by
  refine convexHull_min (t := {A | (-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef})
    (fun A hA => hS A hA) ?_ hA
  intro B hB C hC a b ha hb hab
  have h : -((a • B + b • C)ᵀ * P + P * (a • B + b • C) + (2 * α) • P) =
      a • -(Bᵀ * P + P * B + (2 * α) • P) + b • -(Cᵀ * P + P * C + (2 * α) • P) := by
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    obtain rfl : b = 1 - a := by linarith
    module
  change (-((a • B + b • C)ᵀ * P + P * (a • B + b • C) + (2 * α) • P)).PosSemidef
  rw [h]
  exact (PosSemidef.smul hB ha).add (PosSemidef.smul hC hb)

omit [Fintype n] in
private theorem dotProduct_mulVec_add [Fintype n] (A P : Matrix n n ℝ) (y : n → ℝ) :
    A *ᵥ y ⬝ᵥ P *ᵥ y + y ⬝ᵥ P *ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ * P + P * A) *ᵥ y := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Aᵀ,
    vecMul_transpose]

private theorem decay_nonneg {A P : Matrix n n ℝ} {α : ℝ}
    (hA : (-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef) (y : n → ℝ) :
    y ⬝ᵥ (Aᵀ * P + P * A) *ᵥ y + 2 * α * (y ⬝ᵥ P *ᵥ y) ≤ 0 := by
  have h := hA.dotProduct_mulVec_nonneg y
  simp only [star_trivial, neg_mulVec, add_mulVec, smul_mulVec, dotProduct_neg, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at h
  rw [add_mulVec, dotProduct_add]
  linarith

/-- **Energy decay under time-varying parameters.** Let `A : ℝ → Matrix n n ℝ` satisfy the decay
inequality `A (t)ᵀ P + P A (t) + 2 α P ⪯ 0` at every `t ≥ 0`, for instance because every `A t`
lies in the convex hull of vertices that satisfy it. If `x` is continuous on `[0, ∞)` and has
right derivative `A (t) x (t)` at every `t ≥ 0`, then
`x tᵀ P x t ≤ exp (-2 α t) * x 0ᵀ P x 0` for `t ≥ 0`. The matrix function need not be continuous
or measurable, and `P` need not be symmetric. -/
theorem dotProduct_mulVec_le_exp_of_posSemidef {P : Matrix n n ℝ} {α : ℝ}
    {A : ℝ → Matrix n n ℝ} {x : ℝ → n → ℝ}
    (hA : ∀ t, 0 ≤ t → (-((A t)ᵀ * P + P * A t + (2 * α) • P)).PosSemidef)
    (hc : ContinuousOn x (Ici 0))
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (A t *ᵥ x t) (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    x t ⬝ᵥ P *ᵥ x t ≤ Real.exp (-(2 * α * t)) * (x 0 ⬝ᵥ P *ᵥ x 0) := by
  set V : ℝ → ℝ := fun τ => x τ ⬝ᵥ P *ᵥ x τ
  set W : ℝ → ℝ := fun τ => Real.exp (2 * α * τ) * V τ
  have hV : ContinuousOn V (Ici 0) :=
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).comp_continuousOn hc
  have hW : ContinuousOn W (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV).mono
      Icc_subset_Ici_self
  have hW' : ∀ τ ∈ Ico 0 t, HasDerivWithinAt W (Real.exp (2 * α * τ) *
      (2 * α * V τ + x τ ⬝ᵥ ((A τ)ᵀ * P + P * A τ) *ᵥ x τ)) (Ici τ) τ := fun τ hτ => by
    have he : HasDerivAt (fun τ : ℝ => Real.exp (2 * α * τ)) (Real.exp (2 * α * τ) * (2 * α)) τ :=
      by simpa using ((hasDerivAt_id τ).const_mul (2 * α)).exp
    have hd := hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt (P := P) (hx τ hτ.1)
    rw [dotProduct_mulVec_add] at hd
    convert he.hasDerivWithinAt.mul hd using 1
    ring
  have hle := image_le_of_deriv_right_le_deriv_boundary hW hW' (B := fun _ => W 0) le_rfl
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) (fun τ hτ =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [decay_nonneg (hA τ hτ.1) (x τ)])) ⟨ht, le_rfl⟩
  simp only [W, mul_zero, Real.exp_zero, one_mul] at hle
  calc V t = Real.exp (-(2 * α * t)) * (Real.exp (2 * α * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(2 * α * t)) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Quadratic stability: one constant for every time-varying matrix.** For `P ≻ 0` and any
rate `α` there is a constant `M`, depending only on `P`, such that for every matrix function
`A (·)` satisfying the decay inequality `A (t)ᵀ P + P A (t) + 2 α P ⪯ 0` at every `t ≥ 0`, every
solution of `ẋ = A (t) x` (continuous on `[0, ∞)`, with right derivative `A (t) x (t)` at every
`t ≥ 0`) satisfies `‖x t‖ ≤ M exp (-α t) ‖x 0‖` in the Euclidean norm. -/
theorem exists_norm_le_exp_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef) (α : ℝ) :
    ∃ M : ℝ, ∀ (A : ℝ → Matrix n n ℝ) (x : ℝ → n → ℝ),
      (∀ t, 0 ≤ t → (-((A t)ᵀ * P + P * A t + (2 * α) • P)).PosSemidef) →
      ContinuousOn x (Ici 0) → (∀ t, 0 ≤ t → HasDerivWithinAt x (A t *ᵥ x t) (Ici t) t) →
      ∀ t, 0 ≤ t → ‖WithLp.toLp 2 (x t)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (x 0)‖ := by
  classical
  have key (y : EuclideanSpace ℝ n) :
      ⟪y, toEuclideanCLM (𝕜 := ℝ) P y⟫ = y.ofLp ⬝ᵥ P *ᵥ y.ofLp := inner_toEuclideanCLM P y y
  obtain ⟨m, hm, hlow⟩ := exists_pos_mul_norm_sq_le_inner_apply
    (P := toEuclideanCLM (𝕜 := ℝ) P) fun y hy => by
      rw [key]
      exact hP.dotProduct_mulVec_pos (by simpa using hy)
  set Mu := ‖toEuclideanCLM (𝕜 := ℝ) P‖ + 1
  have hup (y : EuclideanSpace ℝ n) : ⟪y, toEuclideanCLM (𝕜 := ℝ) P y⟫ ≤ Mu * ‖y‖ ^ 2 :=
    calc ⟪y, toEuclideanCLM (𝕜 := ℝ) P y⟫ ≤ ‖y‖ * ‖toEuclideanCLM (𝕜 := ℝ) P y‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖toEuclideanCLM (𝕜 := ℝ) P‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Mu * ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  refine ⟨Real.sqrt (Mu / m), fun A x hA hc hx t ht => ?_⟩
  have hV := dotProduct_mulVec_le_exp_of_posSemidef hA hc hx ht
  have h1 := hlow (WithLp.toLp 2 (x t))
  have h2 := hup (WithLp.toLp 2 (x 0))
  rw [key] at h1 h2
  have hexp : Real.exp (-(α * t)) ^ 2 = Real.exp (-(2 * α * t)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hsq : ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
      (Real.sqrt (Mu / m) * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (x 0)‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hexp]
    calc ‖WithLp.toLp 2 (x t)‖ ^ 2 = m * ‖WithLp.toLp 2 (x t)‖ ^ 2 / m := by field_simp
      _ ≤ Real.exp (-(2 * α * t)) * (Mu * ‖WithLp.toLp 2 (x 0)‖ ^ 2) / m :=
          div_le_div_of_nonneg_right
            (h1.trans (hV.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))) hm.le
      _ = Mu / m * Real.exp (-(2 * α * t)) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The frozen case at a given rate.** If `P ≻ 0` and `Aᵀ P + P A + 2 α P ⪯ 0` for one matrix
`A`, there is a constant `M` such that every trajectory of `ẋ = A x` on `[0, ∞)` satisfies
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` in the Euclidean norm: `exists_norm_le_exp_of_posDef` for the
constant matrix function. -/
theorem exists_norm_le_exp_toEuclideanCLM_of_posSemidef_decay [DecidableEq n]
    {A P : Matrix n n ℝ} {α : ℝ} (hP : P.PosDef)
    (hA : (-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ n,
      (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ := by
  obtain ⟨M, hM⟩ := exists_norm_le_exp_of_posDef hP α
  refine ⟨M, fun x hx t ht => ?_⟩
  have hc : ContinuousOn (fun s => (x s).ofLp) (Ici 0) := fun s hs =>
    (PiLp.continuous_ofLp 2 _).continuousAt.comp_continuousWithinAt (hx s hs).continuousWithinAt
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun s => (x s).ofLp) (A *ᵥ (x s).ofLp) (Ici s) s :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : n => ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hx s hs).mono (Ici_subset_Ici.2 hs))
  simpa using hM (fun _ => A) _ (fun _ _ => hA) hc hd t ht

/-- **The frozen case.** If `P ≻ 0`, `α > 0` and `Aᵀ P + P A + 2 α P ⪯ 0`, then `ẋ = A x` is
exponentially stable in the Euclidean norm. -/
theorem isExponentiallyStable_toEuclideanCLM_of_posSemidef_decay [DecidableEq n]
    {A P : Matrix n n ℝ} {α : ℝ} (hP : P.PosDef) (hα : 0 < α)
    (hA : (-(Aᵀ * P + P * A + (2 * α) • P)).PosSemidef) :
    (toEuclideanCLM (𝕜 := ℝ) A).IsExponentiallyStable := by
  refine isExponentiallyStable_toEuclideanCLM_of_posDef hP ?_
  rw [show -(Aᵀ * P + P * A) = -(Aᵀ * P + P * A + (2 * α) • P) + (2 * α) • P by abel]
  exact PosDef.posSemidef_add hA (hP.smul (by positivity : (0 : ℝ) < 2 * α))

end Cslib.ForMathlib.Matrix
