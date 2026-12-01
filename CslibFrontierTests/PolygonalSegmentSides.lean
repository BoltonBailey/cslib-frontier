/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (ordinary module regression tests)

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Star
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport

/-! Opposite sides of an embedded segment give distinct local complement components. -/

public section

namespace CslibFrontierTests.PolygonalSegmentSides

open Cslib.Complexity Cslib.Complexity.Graph Set

/-- The only segment of the one-edge star. -/
abbrev edge : (PolygonalDrawing.star 1).SegmentIndex :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

example (face : Set ℂ) : ¬(PolygonalDrawing.star 1).IsSegmentSideComponent edge 0 face :=
  fun h => h.1 rfl

example :
    let D := PolygonalDrawing.star 1
    let z := (D.route edge.1).eval edge.2 (1 / 2)
    ∃ ε > 0, let N := Metric.ball z ε \ D.support
      ∃ p ∈ N, ∃ q ∈ N, connectedComponentIn N p ≠ connectedComponentIn N q := by
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨R, hR, hcomponents⟩ :=
    (PolygonalDrawing.star_isEmbedding 1).exists_segment_ball_component_eq edge ht
  obtain ⟨⟨p, hp, hpSide⟩, ⟨q, hq, hqSide⟩, hlocal⟩ := hcomponents R ⟨hR, le_rfl⟩
  refine ⟨R, hR, p, hp, q, hq, fun he => ?_⟩
  have hm := mem_connectedComponentIn hp
  rw [he, hlocal q hq] at hm
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpSide.le hqSide.le)) hm.2

end CslibFrontierTests.PolygonalSegmentSides
