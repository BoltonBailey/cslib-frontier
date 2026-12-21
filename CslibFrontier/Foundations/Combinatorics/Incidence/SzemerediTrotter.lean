/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.CrossingNumber
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Incidences
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlanarEuler

/-!
# Straight-Line Crossing Number, Szemerédi–Trotter, Beck, Reiman, and Elekes Bounds

This umbrella module re-exports the public API for straight-line graph drawings in `ℝ²`
(`Cslib.Incidence.StraightLineDrawing`), the Crossing Number Inequality, the Szemerédi–Trotter
point–line incidence theorem, the `k`-rich lines bound, Elekes's sum–product lower bound,
field-polymorphic planar affine lines (`AffineLine2`), Beck's Two-Extremes Theorem, Elekes's
rich-lattice tightness witnesses, and the all-field Reiman `K_{2,2}` bound with its `AG(2, 47)`
real-geometry barrier, proved without topological Jordan-curve machinery
([AjtaiChvatalNewbornSzemeredi1982]; [Beck1983]; [Elekes1997]; [Leighton1983]; [Reiman1958];
[Szekely1997]; [SzemerediTrotter1983]).

## Module structure

* `SzemerediTrotter.Drawing`: `StraightLineDrawing`, `Crosses`, `crossingPairs`, `crossingCount`,
  `ofLE`, and `induce`.
* `SzemerediTrotter.PlanarEuler`: Euler straight-line planar edge bound (`e ≤ 3n - 6`) and base
  linear crossing lower bound (`e - 3n ≤ cr(D)`), built over internal geometric modules
  (`PlaneSegment`, `ComplexGeometry`, `Barycentric`, `Visibility`, `LeftTriangle`, `ConvexHull`,
  `HullAngleSum`).
* `SzemerediTrotter.CrossingNumber`: Crossing Number Inequality
  (`e ^ 3 ≤ 64 * n ^ 2 * cr(D)`) and rectilinear lower bound for `K_{m,m}`.
* `SzemerediTrotter.Incidences`: `AffineLineR2`, `AffineLine2`, `affineLineR2Equiv`,
  `incidenceCount`, `incidenceCount2`, `richLines`, Szemerédi–Trotter bounds, `k`-rich lines bound,
  Elekes's sum–product theorem, Beck's Two-Extremes Theorem, Elekes rich-lattice tightness
  witnesses, and the all-field Reiman `K_{2,2}` bound with `AG(2, 47)` separation.

## Main definitions

* `Cslib.Incidence.StraightLineDrawing`: injective vertex placement `V → ℝ × ℝ` with no vertex
  lying in any Mathlib `openSegment ℝ` edge segment.
* `Cslib.Incidence.StraightLineDrawing.Crosses`,
  `Cslib.Incidence.StraightLineDrawing.crossingPairs`,
  `Cslib.Incidence.StraightLineDrawing.crossingCount`: proper crossings between distinct edges.
* `Cslib.Incidence.AffineLineR2`, `Cslib.Incidence.AffineLineR2.Contains`,
  `Cslib.Incidence.incidenceCount`, `Cslib.Incidence.richLines`: affine lines in `ℝ²`,
  point–line incidence count, and `k`-rich line selection.
* `Cslib.Incidence.AffineLine2`, `Cslib.Incidence.AffineLine2.Contains`,
  `Cslib.Incidence.affineLineR2Equiv`, `Cslib.Incidence.incidenceCount2`,
  `Cslib.Incidence.ag2Points`, `Cslib.Incidence.ag2Lines`: field-polymorphic affine lines and
  finite affine planes `AG(2, K)`.
* `Cslib.Incidence.lineThrough`, `Cslib.Incidence.connectingLines`,
  `Cslib.Incidence.maxCollinear`: connecting lines and maximum collinearity in `ℝ²`.
* `Cslib.Incidence.elekesRectPoints`, `Cslib.Incidence.elekesRectLines`,
  `Cslib.Incidence.elekesLatticePoints`, `Cslib.Incidence.elekesLatticeLines`: Elekes rich-lattice
  tightness families in `ℝ²`.

## Main results

* `Cslib.Incidence.StraightLineDrawing.disjoint_of_crosses`: distinct crossing edges share no
  endpoints.
* `Cslib.Incidence.StraightLineDrawing.crossingCount_eq_zero_iff`: `D.crossingCount = 0` iff no
  two distinct edges cross.
* `Cslib.Incidence.StraightLineDrawing.edgeCount_le_three_mul_sub_six`: every crossing-free
  straight-line drawing on `n ≥ 3` vertices has at most `3 * n - 6` edges.
* `Cslib.Incidence.StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount`: `(e : ℤ) - 3n ≤
  cr(D)` for all `n : ℕ`.
* `Cslib.Incidence.StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount`: straight-line
  Crossing Number Inequality `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount` (`4 * n ≤ e`), plus the
  rectilinear crossing-number lower bound `Cslib.Incidence.crossingCount_completeBipartite_ge` for
  `K_{m,m}` (`8 ≤ m`).
* `Cslib.Incidence.szemerediTrotter_incidences_le` and
  `Cslib.Incidence.szemerediTrotter_incidences_le_cube`: Szemerédi–Trotter bound
  `(I : ℝ) ≤ (32 : ℝ) ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + 4 * n + m` and exact
  cube-free form `(I - m - 4 * n) ^ 3 ≤ 32 * m ^ 2 * n ^ 2`.
* `Cslib.Incidence.richLines_card_le`: `k`-rich lines bound `m_k ≤ 256 n^2 / (k-1)^3 + 8 n / (k-1)`
  for `2 ≤ k`.
* `Cslib.Incidence.elekes_sum_product_ge`: unconditional Elekes sum–product bound
  `(3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card` for every
  finite `A : Finset ℝ`.
* `Cslib.Incidence.beck_two_extremes_r2`: quantitative threshold-free Beck Two-Extremes Theorem in
  `ℝ²` ([Beck1983]).
* `Cslib.Incidence.elekesRect_incidenceCount` and `Cslib.Incidence.elekesLattice_incidenceCount_eq`:
  exact `Θ(|P|^(2/3) |L|^(2/3))` Szemerédi–Trotter tightness on rectangular and square integer
  grids ([Elekes1997]).
* `Cslib.Incidence.reiman_pointLine_all_fields`, `Cslib.Incidence.ag2_reiman_eq`, and
  `Cslib.Incidence.ag2_violates_real_szemerediTrotter_at_47`: all-field Reiman `K_{2,2}` incidence
  bound ([Reiman1958]) and exact `AG(2, 47)` finite-field separation from real Szemerédi–Trotter.

## Scope

* All graph-drawing theorems quantify over straight-line drawings (`StraightLineDrawing`) in `ℝ²`,
  proved via maximal crossing-free triangulations and Euclidean triangle angle sums; general
  topological crossing numbers `cr(G)` (arbitrary Jordan arcs), bent-wire/polyline layouts, and
  VLSI area bounds are not covered.
* The Crossing Number Inequality is proved in its straight-line restriction with constant `1 / 64`
  and threshold `4 * n ≤ e` ([AjtaiChvatalNewbornSzemeredi1982]; [Leighton1983]; [Szekely1997]).
* `crossingCount_completeBipartite_ge` gives a rectilinear (straight-line) crossing-number lower
  bound for `K_{m,m}` (`8 ≤ m`, ensuring `4 * n ≤ e`).

## References

* [M. Ajtai, V. Chvátal, M. M. Newborn, and E. Szemerédi, *Crossing-free
  subgraphs*][AjtaiChvatalNewbornSzemeredi1982].
* [J. Beck, *On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in
  combinatorial geometry*][Beck1983].
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [F. T. Leighton, *Complexity Issues in VLSI*][Leighton1983].
* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
* [L. A. Székely, *Crossing numbers and hard Erdős problems in discrete
  geometry*][Szekely1997].
* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
-/
