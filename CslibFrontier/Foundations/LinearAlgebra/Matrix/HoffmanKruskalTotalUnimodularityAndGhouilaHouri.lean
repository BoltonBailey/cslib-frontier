/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Families
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.GhouilaHouriCamion
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.HoffmanKruskal

/-!
# Total Unimodularity, Ghouila-Houri, Camion, and the Hoffman–Kruskal Theorem

Umbrella module re-exporting the zero-`Real` (`assert_not_exists Real`) and zero-`Complex`
(`assert_not_exists Complex`) theory of totally unimodular integer matrices and integral rational
polyhedra, with zero `noncomputable` public declarations (including computable `Decidable`
instances); all 7 main theorems depend only on `[propext, Classical.choice, Quot.sound]`:

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Basic`: `IsTriSign`,
  `IsTotallyUnimodular`, `IsOrderedTotallyUnimodular`, computable `Decidable` instances,
  equivalences with ordered/monotone minors and Mathlib's `Matrix.IsTotallyUnimodular`, full
  closure algebra, and involutive `±1` Gaussian/Schur pivot invariance (`tuPivot`,
  `det_cons_tuPivot`, `isTotallyUnimodular_closure_and_pivot`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.HoffmanKruskal`: standard and
  two-sided rational box polyhedra (`inRatPolyhedron`, `IsPolyhedronExtremePt`,
  `inRatBoxPolyhedron`, `IsBoxPolyhedronExtremePt`, `IsIntegralVec`) and A. J. Hoffman and
  J. B. Kruskal's (1956) / A. F. Veinott and G. B. Dantzig's (1968) integral polyhedra theorem
  (`hoffman_kruskal_integral_polyhedra_iff`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.GhouilaHouriCamion`:
  A. Ghouila-Houri's (1962) row and column equitable `{±1}`-bicoloring characterizations
  (`ghouila_houri_equitable_signing_iff`), R. E. Gomory and P. Camion's (1965) minimal non-TU
  obstruction theorem (`gomory_camion_minimal_nonTU_structure`), and P. Camion's (1965) Eulerian
  submatrix `4`-divisibility criterion (`camion_eulerian_submatrix_iff`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Families`: canonical TU
  families and sharpness witnesses (`digraphIncMatrix`, `undirEdgeList`, `undirIncMatrix`,
  `c3IncMatrix`, `canonical_tu_families_poincare_bipartite_interval_and_c3`).

## References

* H. Poincaré, *Second complément à l'Analysis Situs*, *Proc. London Math. Soc.* 32 (1900),
  277–308.
* A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, in *Linear
  Inequalities and Related Systems*, *Ann. of Math. Studies* 38, Princeton Univ. Press, 1956,
  pp. 223–246.
* A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*, *C. R. Acad. Sci.
  Paris* 254 (1962), 1192–1194.
* P. Camion, *Characterization of totally unimodular matrices*, *Proc. Amer. Math. Soc.* 16(5)
  (1965), 1068–1073.
* A. F. Veinott, Jr. and G. B. Dantzig, *Integral extreme points*, *SIAM Rev.* 10(3) (1968),
  371–372.
* [Schrijver1986], Chapter 19, Theorems 19.1–19.3.
-/

assert_not_exists Real
assert_not_exists Complex
