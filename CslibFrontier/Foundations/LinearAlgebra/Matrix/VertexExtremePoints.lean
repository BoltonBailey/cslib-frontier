/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Basic feasible vertices and extreme points over `ℝ`

Equates the algebraic vertex predicate `Matrix.IsVertex` for a finite real linear inequality
system `{y : α → ℝ | A *ᵥ y ≤ b}` with the convex-geometric `Set.extremePoints ℝ`.

## Main results

* `Matrix.isVertex_iff_mem_extremePoints_real`: `Matrix.IsVertex A b x` holds iff `x` is an
  extreme point of `{y : α → ℝ | A *ᵥ y ≤ b}`.
-/

public section

open Finset

namespace Matrix

/-- For any finite inequality system `A *ᵥ x ≤ b` over `ℝ`, basic feasible vertices
(`Matrix.IsVertex A b x`) coincide with convex-geometric extreme points of `{y | A *ᵥ y ≤ b}`. -/
theorem isVertex_iff_mem_extremePoints_real {κ α : Type*} [Fintype κ] [Fintype α]
    (A : Matrix κ α ℝ) (b : κ → ℝ) (x : α → ℝ) :
    IsVertex A b x ↔ x ∈ ({y : α → ℝ | A *ᵥ y ≤ b}).extremePoints ℝ := by
  classical
  constructor
  · rw [isVertex_iff]
    rintro ⟨hx, htight⟩
    refine ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨s, t, hs, ht, hst, hxst⟩ => ?_⟩
    obtain rfl : t = 1 - s := by linarith
    refine sub_eq_zero.1 (htight (x₁ - x) fun k hk => ?_)
    have hkx : (A *ᵥ x) k = b k := mem_tightRows.1 hk
    have hmul := congrFun (congrArg (A *ᵥ ·) hxst) k
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul
    have h1_zero : s * (b k - (A *ᵥ x₁) k) = 0 := by
      linarith [mul_nonneg hs.le (sub_nonneg.2 (hx₁ k)), mul_nonneg ht.le (sub_nonneg.2 (hx₂ k))]
    rw [mulVec_sub, Pi.sub_apply, hkx,
      ← sub_eq_zero.1 ((mul_eq_zero.1 h1_zero).resolve_left hs.ne'), sub_self]
  · rintro ⟨hx, hext⟩
    refine Cslib.ForMathlib.Matrix.isVertex_of_midpoint_extreme hx fun y z hy hz hmid =>
      hext hy hz ?_
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    simpa [smul_add] using hmid

end Matrix
