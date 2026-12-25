/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth
public import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Foundations.Geometry.PolytopeApproximation
import CslibFrontier.Foundations.Geometry.TriangleWidth

/-!
# Euclidean widths satisfying the triangle law

The segment increment and the triangle law force the Gaussian formula in every finite
dimension. In the plane this identifies the angular integral used for sunflower placements
with the Gaussian mean width used for spectral diagonals.
-/

public section

namespace Cslib.Geometry

open DiagonalRate

/-- On finite Euclidean sets the triangle and submodularity laws determine the width. -/
theorem TriangleSubmodularWidth.eq_meanWidth {k : ℕ}
    [i : DecidableEq (EuclideanSpace ℝ (Fin k))]
    (δ : TriangleSubmodularWidth (EuclideanSpace ℝ (Fin k)))
    (A : Finset (EuclideanSpace ℝ (Fin k))) : δ A = meanWidth A := by
  -- Match the Euclidean decidable equality used by the Minkowski sum lemmas.
  revert i
  let j : DecidableEq (EuclideanSpace ℝ (Fin k)) := inferInstance
  intro i δ
  have he := Subsingleton.elim i j
  subst i
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [δ.map_empty, meanWidth]
  refine eq_meanWidth_of_add_triangle δ.toFun (fun h => δ.mono_convexHull h)
    (fun h => add_triangle_of_add_segment δ.toFun (fun ha hb => δ.add_le ha hb)
      (fun ha => δ.add_segment ha) ?_ h) (δ.map_singleton 0) hA
  intro x y z
  rw [δ.apply_triangle]
  exact le_of_eq (by ring)

/-- The angular and Gaussian mean widths of a finite planar set agree. -/
theorem planarMeanWidth_eq_meanWidth [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    planarMeanWidth A = meanWidth A :=
  planarMeanWidth.toTriangleSubmodularWidth.eq_meanWidth A

end Cslib.Geometry
