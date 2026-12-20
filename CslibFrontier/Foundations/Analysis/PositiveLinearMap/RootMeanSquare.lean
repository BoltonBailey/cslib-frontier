/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Root mean square bounds for a positive linear functional

Use the positive semidefinite form induced by a positive linear functional on real functions.
No normalization or strict positivity is required.

## Main results

* `Cslib.ForMathlib.PositiveLinearMap.sqrt_map_sq_add_le` gives the triangle inequality.
* `Cslib.ForMathlib.PositiveLinearMap.sqrt_map_dist_sq_le` bounds the change when both endpoints
  move.
-/

public section

namespace Cslib.ForMathlib.PositiveLinearMap

/-- **Minkowski's inequality** for a positive linear functional `Λ` on real functions:
`√Λ((f + g)²) ≤ √Λ(f²) + √Λ(g²)`. -/
theorem sqrt_map_sq_add_le {D : Type*} (Λ : (D → ℝ) →ₚ[ℝ] ℝ) (f g : D → ℝ) :
    √(Λ ((f + g) ^ 2)) ≤ √(Λ (f ^ 2)) + √(Λ (g ^ 2)) := by
  -- The form `Λ (f * g)` is positive semidefinite, even if some samples have zero weight.
  let core : PreInnerProductSpace.Core ℝ (D → ℝ) :=
    { inner := fun f g => Λ (f * g)
      conj_inner_symm := fun f g => by simp [mul_comm]
      re_inner_nonneg := fun f => Λ.map_nonneg fun x => mul_self_nonneg _
      add_left := fun f g h => by rw [add_mul, map_add]
      smul_left := fun f g r => by
        rw [smul_mul_assoc, map_smul]
        simp }
  simp only [sq]
  let : SeminormedAddCommGroup (D → ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  exact norm_add_le f g

/-- Displacing both endpoints increases root mean square distance by at most
the sum of the two root mean square displacements. -/
theorem sqrt_map_dist_sq_le {D : Type*} (Λ : (D → ℝ) →ₚ[ℝ] ℝ) {Y : D → Type*}
    [∀ q, PseudoMetricSpace (Y q)] (x y x' y' : ∀ q, Y q) :
    √(Λ fun q => dist (x q) (y q) ^ 2) ≤ √(Λ fun q => dist (x' q) (y' q) ^ 2) +
      (√(Λ fun q => dist (x q) (x' q) ^ 2) + √(Λ fun q => dist (y q) (y' q) ^ 2)) := by
  let b q := dist (x' q) (y' q)
  let c q := dist (x q) (x' q)
  let e q := dist (y q) (y' q)
  refine (Real.sqrt_le_sqrt (OrderHomClass.mono Λ ?_)).trans
    ((sqrt_map_sq_add_le Λ b (c + e)).trans
      (add_le_add_right (sqrt_map_sq_add_le Λ c e) _))
  intro q
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  simpa [b, c, e, dist_comm (y' q) (y q), add_comm, add_left_comm, add_assoc]
    using dist_triangle4 (x q) (x' q) (y' q) (y q)

end Cslib.ForMathlib.PositiveLinearMap
