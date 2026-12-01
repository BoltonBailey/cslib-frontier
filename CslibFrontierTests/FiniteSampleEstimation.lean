/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Probability.FiniteSampleInformation.Estimation
import Mathlib.Tactic.NormNum

/-! # Checked examples for finite-sample unbiased estimation -/

set_option linter.privateModule false

noncomputable section

open Cslib.Probability.FiniteSampleInformation

/-- A statistic estimating a single outcome's squared mass. -/
def collisionAt (v : Fin 2 → Bool) : ℝ := if v 0 = false ∧ v 1 = false then 1 else 0

example (p : Bool → ℝ) : Estimation.expectation p 2 collisionAt = p false ^ 2 := by
  simp [Estimation.expectation, collisionAt, pow_two]

-- A zero-sample statistic is constant, with no probability positivity assumption.
example (p : Bool → ℝ) : Estimation.expectation p 0 (fun _ => (-3 : ℝ)) = -3 := rfl

-- The converse actually supplies a statistic with the prescribed number of tasks.
example : ∃ g : (Fin 3 → Bool) → ℝ,
    ∀ p : Convexity.StdSimplex ℝ Bool,
      Estimation.expectation p.weights 3 g = p.weights false ^ 2 - 2 * p.weights true := by
  let P : MvPolynomial Bool ℝ := MvPolynomial.X false ^ 2 -
    MvPolynomial.C 2 * MvPolynomial.X true
  obtain ⟨g, hg⟩ := Estimation.polynomial_unbiased P 3 (by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by norm_num)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by norm_num))
  refine ⟨g, fun p => ?_⟩
  simpa [P] using hg p
