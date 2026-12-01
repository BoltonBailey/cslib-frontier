/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.FromPolygonal
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rotations read from round vertex-disk contacts

A rotation has numerical genus zero exactly when it is the clockwise order of the
disk contacts of some continuous embedding. In one direction a polygonal embedding
gives continuous paths with cuts on its outgoing segments. In the other direction a
polygonal replacement has the same outgoing directions as the given disk contacts.

## Main definitions

* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.ClockwiseOrder`: agreement of
  the rotation intervals with clockwise betweenness at each vertex.

## Main results

* `Cslib.Complexity.Graph.RotationSystem.numericalGenusZero_iff_exists_continuous_diskCuts`.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

variable {G : Graph} {D : ContinuousDrawing G}

/-- The direction from a declared endpoint to its disk contact. -/
@[expose] noncomputable def direction (cuts : D.DiskCuts) (d : G.Dart) : Real.Angle :=
  (cuts.contact d - D.vertex d.vertex).arg

/-- The literal clockwise betweenness of disk contacts agrees with the rotation. -/
@[expose] def ClockwiseOrder (cuts : D.DiskCuts) (r : RotationSystem G) : Prop :=
  ∀ a b c : G.Dart, a.vertex = b.vertex → b.vertex = c.vertex →
    a ≠ b → b ≠ c → a ≠ c →
      (sbtw (cuts.direction c) (cuts.direction b) (cuts.direction a) ↔
        b ∈ r.rotationInterval a c)

/-- A positive multiple of the disk contact vector has the same direction. -/
theorem direction_eq_of_germ_eq (cuts : D.DiskCuts) {P : PolygonalDrawing G}
    (hg : ∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex))
    (d : G.Dart) : P.direction d = cuts.direction d := by
  rw [PolygonalDrawing.direction, hg, direction, Complex.real_smul,
    Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4)]

/-- A contact along a positive fraction of an outgoing segment has its direction. -/
theorem direction_eq_of_contact_eq {P : PolygonalDrawing G} (cuts : P.toContinuousDrawing.DiskCuts)
    (hc : ∀ d : G.Dart, ∃ u ∈ Set.Ioo (0 : ℝ) 1, cuts.contact d = P.vertex d.vertex + u • P.germ d)
    (d : G.Dart) : P.direction d = cuts.direction d := by
  obtain ⟨u, hu, he⟩ := hc d
  rw [direction, PolygonalDrawing.toContinuousDrawing_vertex, he, add_sub_cancel_left,
    PolygonalDrawing.direction, Complex.real_smul, Complex.arg_ofReal_mul hu.1]

/-- A polygonal embedding with the protected radial germs realizes exactly the
rotations with the clockwise order of the disk contacts. -/
theorem clockwiseOrder_iff_realizes_of_germ_eq (cuts : D.DiskCuts) {P : PolygonalDrawing G}
    (hP : P.IsEmbedding) {r : RotationSystem G}
    (hg : ∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex)) :
    cuts.ClockwiseOrder r ↔ P.Realizes r := by
  have hdir := cuts.direction_eq_of_germ_eq hg
  refine ⟨fun hclock => ⟨hP.germ_ne_zero, hP.directions_injective, ?_⟩, fun hR => ?_⟩
  · simpa only [ClockwiseOrder, hdir] using hclock
  · simpa only [ClockwiseOrder, hdir] using hR.clockwise

/-- Every set of disk cuts of a continuous embedding gives a numerical genus-zero rotation
with the same clockwise order. -/
theorem exists_rotation (cuts : D.DiskCuts) (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ r : RotationSystem G, r.NumericalGenusZero ∧ cuts.ClockwiseOrder r := by
  obtain ⟨P, hP, _, hg⟩ := cuts.exists_polygonal_embedding hD hG
  exact ⟨hP.rotation, hP.numericalGenusZero hG hP.realizes_rotation,
    (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hg).mpr hP.realizes_rotation⟩

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

namespace Cslib.Complexity.Graph.RotationSystem

/-- Numerical genus zero is equivalent to realization by the clockwise order of
round disk contacts in a continuous embedding. -/
theorem numericalGenusZero_iff_exists_continuous_diskCuts {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    r.NumericalGenusZero ↔ ∃ (D : ContinuousDrawing G) (_ : D.IsEmbedding) (cuts : D.DiskCuts),
      cuts.ClockwiseOrder r := by
  constructor
  · intro h
    obtain ⟨P, hP, hR⟩ := r.exists_polygonalDrawing hG h
    obtain ⟨cuts, hcontact, _⟩ := hP.exists_diskCuts_along_germs hG
    exact ⟨P.toContinuousDrawing, hP.toContinuousDrawing, cuts, by
      simpa only [ContinuousDrawing.DiskCuts.ClockwiseOrder,
        cuts.direction_eq_of_contact_eq hcontact] using hR.clockwise⟩
  · rintro ⟨D, hD, cuts, hclock⟩
    obtain ⟨P, hP, _, hg⟩ := cuts.exists_polygonal_embedding hD hG
    exact hP.numericalGenusZero hG ((cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hg).mp hclock)

end Cslib.Complexity.Graph.RotationSystem
