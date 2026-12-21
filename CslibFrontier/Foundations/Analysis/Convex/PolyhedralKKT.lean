/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/PolyhedralKKT.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-!
# KKT multipliers on polyhedra

A polyhedron is written `{z | A z ≤ b}` for a linear map `A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)`, one
coordinate of `A z` per constraint. If a linear functional `g ⬝ᵥ ·` is nonpositive along every
direction that stays in the polyhedron for small times, then `g` is a nonnegative combination of
the constraints that are tight at `z`: some `μ ≥ 0` with complementary slackness has
`μ ⬝ᵥ A d = g ⬝ᵥ d` for all `d`. These are the Karush–Kuhn–Tucker conditions for linear
constraints, which need no constraint qualification; the proof is Farkas' lemma
(`Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff`, [Schrijver1986], Corollary 7.1d) applied to
the tight rows.

Clients state the constraint families of a concrete problem as one linear map and read the
multipliers off by testing the identity on chosen directions `d`, never on matrix entries.

## Main results

* `Cslib.ForMathlib.LinearMap.exists_kkt_of_forall_tight_le`: KKT multipliers from the linearized
  cone of the
  constraints tight at a point.
* `Cslib.ForMathlib.LinearMap.exists_kkt_of_forall_eventually_le`: KKT multipliers at a point of a
  polyhedron.
-/

public section

open Filter LinearMap Matrix Set
open scoped Topology

namespace Cslib.ForMathlib.LinearMap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **KKT multipliers from the linearized cone**: if `g ⬝ᵥ d ≤ 0` along every direction `d` with
`A d i ≤ 0` on each constraint `i` tight at `z` (`A z i = b i`), then some `μ ≥ 0` satisfies
complementary slackness `μ i * (A z i - b i) = 0` and `μ ⬝ᵥ A d = g ⬝ᵥ d` for every `d`. The point
`z` need not satisfy `A z ≤ b`. -/
theorem exists_kkt_of_forall_tight_le (A : (κ → ℝ) →ₗ[ℝ] ι → ℝ) {b : ι → ℝ} {z g : κ → ℝ}
    (h : ∀ d, (∀ i, A z i = b i → A d i ≤ 0) → g ⬝ᵥ d ≤ 0) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ (∀ i, μ i * (A z i - b i) = 0) ∧ ∀ d, μ ⬝ᵥ A d = g ⬝ᵥ d := by
  classical
  -- the rows of `A` tight at `z`, with the other rows replaced by zero
  let N : Matrix ι κ ℝ := Matrix.of fun i j => if A z i = b i then toMatrix' A i j else 0
  have hN : ∀ y i, A z i = b i → (N *ᵥ y) i = A y i := fun y i hi => by
    rw [← toMatrix'_mulVec A y]
    simp [N, hi, mulVec, dotProduct]
  -- Farkas: `g` is a nonnegative combination of the tight rows
  obtain ⟨μ, hμ0, hμ⟩ :=
      (Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff Nᵀ g).2 fun y hy => by
    have h' := h (-y) fun i hi => by simpa [vecMul_transpose, hN y i hi] using hy i
    rw [dotProduct_neg] at h'
    rw [dotProduct_comm]
    linarith
  refine ⟨fun i => if A z i = b i then μ i else 0, fun i => ?_, fun i => ?_, fun d => ?_⟩
  · dsimp only
    split_ifs
    exacts [hμ0 i, le_rfl]
  · dsimp only
    split_ifs with hi
    · rw [hi, sub_self, mul_zero]
    · rw [zero_mul]
  · rw [← toMatrix'_mulVec A d, dotProduct_mulVec, ← hμ, mulVec_transpose]
    congr 1
    ext j
    simp [N, vecMul, dotProduct, ite_mul, mul_ite]

/-- **KKT multipliers on a polyhedron**: if `z ∈ {A z ≤ b}` and `g ⬝ᵥ d ≤ 0` along every direction
`d` with `A (z + t • d) ≤ b` for all small `t ≥ 0`, then some `μ ≥ 0` satisfies complementary
slackness `μ i * (A z i - b i) = 0` and `μ ⬝ᵥ A d = g ⬝ᵥ d` for every `d`. -/
theorem exists_kkt_of_forall_eventually_le (A : (κ → ℝ) →ₗ[ℝ] ι → ℝ) {b : ι → ℝ} {z g : κ → ℝ}
    (hz : A z ≤ b) (h : ∀ d, (∀ᶠ t in 𝓝[≥] (0 : ℝ), A (z + t • d) ≤ b) → g ⬝ᵥ d ≤ 0) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ (∀ i, μ i * (A z i - b i) = 0) ∧ ∀ d, μ ⬝ᵥ A d = g ⬝ᵥ d :=
  exists_kkt_of_forall_tight_le A fun d hd => h d <| (eventually_all.2 fun i =>
    eventually_add_mul_le_nhdsGE (hz i) (hd i)).mono fun t ht => Pi.le_def.2 fun i => by
      simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht i

end Cslib.ForMathlib.LinearMap
