/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0.Internal.SectorMidpoint

/-!
# Berestovskii Euclidean Cone over Metric Graphs as a Complete CAT(0) Space

Given a finite simple graph `G` on `V` and a uniform positive edge length `ℓ > 0`, this module
constructs the Euclidean cone `Cslib.CAT0.MetricGraphCone G ℓ hℓ` over the continuous metric
realization of `G` ([Bridson and Haefliger, Definition I.5.6, Proposition I.5.9,
Theorem II.3.14][BridsonHaefliger1999]). Isolated vertices are included as singleton connected
components, and distinct connected components are placed at angular distance `π`, meeting at the
cone apex.

Whenever every simple cycle in `G` has combinatorial length `k` satisfying `2 * π ≤ k * ℓ`,
Berestovskii's cone theorem shows that `MetricGraphCone G ℓ hℓ` satisfies completeness and the
Bruhat–Tits CN midpoint inequality (`Cslib.CompleteCAT0Space`).

The internal construction is split across three privately-imported submodules under
`CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0.Internal`:
* `ConeSpace`: cone law-of-cosines metric, truncated component-union base space, completeness,
  and vertex ray embedding.
* `MetricTripod`: `AddCircle`-based slit-coordinate proof of the perimeter-`< 2 * π` metric tripod
  identity on high-girth uniform-weight metric graphs.
* `SectorMidpoint`: trigonometric sector midpoints and verification of the Bruhat–Tits CN
  inequality.

## Main definitions

* `Cslib.CAT0.MetricGraphCone`: the Euclidean cone over the uniform-edge-length-`ℓ` metric
  realization of a simple graph `G`.
* `Cslib.CAT0.instMetricSpaceMetricGraphCone`: metric space structure on `MetricGraphCone G ℓ hℓ`
  for `[Finite V]`.
* `Cslib.CAT0.MetricGraphCone.ofVertex`: canonical ray embedding `(v, r) ↦ [v, r]` of graph
  vertices into `MetricGraphCone G ℓ hℓ` (mapping `r ≤ 0` to the cone apex).

## Main results

* `Cslib.CAT0.MetricGraphCone.dist_ofVertex`: exact Euclidean-cone law of cosines between vertex
  ray points in `MetricGraphCone G ℓ hℓ`.
* `Cslib.CAT0.completeCAT0Space_metricGraphCone`: if every simple cycle `p` in `G` satisfies
  `2 * π ≤ p.length * ℓ`, then `MetricGraphCone G ℓ hℓ` is a `Cslib.CompleteCAT0Space`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*][BridsonHaefliger1999]
-/

namespace Cslib.CAT0

open MetricGraphConeCAT0.Internal

universe u

public section

/-- Berestovskii Euclidean cone over the uniform-edge-length-`ℓ` metric realization of a simple
graph `G` ([Bridson and Haefliger, Definition I.5.6, Proposition I.5.9,
Theorem II.3.14][BridsonHaefliger1999]; includes isolated vertices and places distinct connected
components at angular distance `π`, meeting at the cone apex; abstract carrier with full interface
given by `instMetricSpaceMetricGraphCone`, `ofVertex`, `dist_ofVertex`, and
`completeCAT0Space_metricGraphCone`). -/
noncomputable def MetricGraphCone {V : Type u} (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : Type u :=
  ConeCarrier G ℓ hℓ

/-- Metric space structure on `MetricGraphCone G ℓ hℓ`. -/
@[no_expose] noncomputable instance instMetricSpaceMetricGraphCone
    {V : Type*} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    MetricSpace (MetricGraphCone G ℓ hℓ) :=
  instMetricSpaceConeCarrier G ℓ hℓ

/-- Canonical ray point `[vertex v, r]` inside `MetricGraphCone G ℓ hℓ` (all `v : V`, including
isolated vertices; maps `r ≤ 0` to the cone apex and `0 < r` to radius `r` along ray `v`). -/
noncomputable def MetricGraphCone.ofVertex {V : Type*}
    (G : SimpleGraph V) {ℓ : ℝ} (hℓ : 0 < ℓ) (v : V) (r : ℝ) :
    MetricGraphCone G ℓ hℓ :=
  ofVertexCarrier G hℓ v r

/-- Exact Euclidean-cone law of cosines between vertex ray points in `MetricGraphCone G ℓ hℓ`. -/
theorem MetricGraphCone.dist_ofVertex {V : Type*} [Finite V]
    (G : SimpleGraph V) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (u v : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (MetricGraphCone.ofVertex G hℓ u r) (MetricGraphCone.ofVertex G hℓ v s) =
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s *
        Real.cos (if G.edist u v = ⊤ then Real.pi
          else min Real.pi (((G.edist u v).toNat : ℝ) * ℓ))) :=
  dist_ofVertexCarrier G hℓ u v hr hs

/-- Berestovskii metric-graph cone theorem: if every simple cycle in `G` has combinatorial length
`k` obeying `2 * π ≤ k * ℓ`, then `MetricGraphCone G ℓ hℓ` is a `Cslib.CompleteCAT0Space`
([Bridson and Haefliger, Theorem II.3.14][BridsonHaefliger1999]). -/
theorem completeCAT0Space_metricGraphCone {V : Type*} [Finite V]
    (G : SimpleGraph V) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ) :
    Cslib.CompleteCAT0Space (MetricGraphCone G ℓ hℓ) := by
  have hc : @CompleteSpace (ConeCarrier G ℓ hℓ)
      (instMetricSpaceConeCarrier G ℓ hℓ).toUniformSpace :=
    instCompleteSpaceConeCarrier G ℓ hℓ
  have hm : ∀ x v : ConeCarrier G ℓ hℓ, ∃ m : ConeCarrier G ℓ hℓ, IsPointAt x v (1 / 2) m :=
    exists_mid_coneCarrier G hℓ hgirth
  exact { hc with exists_mid := hm }

end

end Cslib.CAT0
