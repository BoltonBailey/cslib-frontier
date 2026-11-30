/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.CAT0.Cone

/-! Tests for the pairing and Euclidean cones. -/

namespace CslibFrontierTests.CAT0Cone

open Cslib Cslib.CAT0

-- The pairing at `0` of two reals is their product.
example (x z : ℝ) : pairing 0 x z = x * z := by
  simp only [pairing, Real.dist_eq, zero_sub, abs_neg, sq_abs]
  ring

-- Cauchy–Schwarz.
example (x z : ℝ) : |pairing 0 x z| ≤ dist 0 x * dist 0 z := abs_pairing_le 0 x z

/-- The real line with multiplication as dilation is a Euclidean cone. -/
noncomputable def realCone : EuclideanCone ℝ where
  tip := 0
  dilate τ z := τ * z
  dist_dilate_sq τ _ x z := by
    simp only [pairing, Real.dist_eq, zero_sub, abs_neg, sq_abs]
    ring

-- In the product of copies, symmetrized sites are unit when the squared norms sum to `d`.
example (U : Fin 2 → ℝ) (hU : ∑ i, dist realCone.tip (U i) ^ 2 = 2) (i : Fin 2) :
    dist (realCone.pi (Fin 2)).tip (realCone.symmetrize fun h => U (i + h)) = 1 :=
  realCone.symmetrize_unit U (by simpa using hU) i

end CslibFrontierTests.CAT0Cone
