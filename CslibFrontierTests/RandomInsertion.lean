/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Probability.RandomInsertion

/-! Random insertion tests: partial sums in the real line and Rademacher signs. -/

public section

namespace CslibFrontierTests.RandomInsertion

open Cslib Cslib.InsertionSpace
open scoped BigOperators

/-- Signs indexed by a bit, the same at every site. -/
noncomputable def sign {d : ℕ} (_ : Fin d) (g : Bool) : ℝ := if g then 1 else -1

-- In the real line, insertion adds: two positive signs sum to two.
example : (ofInnerProductSpace ℝ).insertionSum sign (Equiv.refl (Fin 2)) (fun _ => true) 2 = 2 := by
  simp [insertionSum, ofInnerProductSpace, sign]
  norm_num

-- Rademacher signs are centered with `ε = 0`, so random insertion has second moment `≤ 5 d`.
example (d : ℕ) :
    𝔼 π, 𝔼 ξ, dist ((ofInnerProductSpace ℝ).insertionSum (sign (d := d)) π ξ d) 0 ^ 2 ≤
      5 * d := by
  have h := expect_norm_insertionSum_sq_le (S := ofInnerProductSpace ℝ) (X := sign (d := d))
    (G := Bool) (fun i g => by cases g <;> simp [sign, ofInnerProductSpace]) le_rfl
    (fun Q => le_of_eq <| by
      rw [zero_mul]
      refine Finset.expect_eq_zero fun i _ => ?_
      simp [ofInnerProductSpace, sign, Finset.expect_eq_sum_div_card])
  rw [zero_mul, add_zero, Real.sq_sqrt (by positivity)] at h
  simpa [ofInnerProductSpace] using h

end CslibFrontierTests.RandomInsertion
