/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Inscribed
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Projection
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.ScoreRegularity

/-!
# Probability Lorenz Hulls, Lorenz Products, Inscribed Polygons, and Score-Regularity Descent

Umbrella module re-exporting general convex-geometric and finite-distribution foundations building
blocks for probability Lorenz polygons, coordinate-wise Lorenz products, piecewise-affine Euclidean
projections, and potential-descent grid-score regularity motivated by Steinberger and Zhang
([SteinbergerZhang2026], Sections 2, 3, 5, 8, and 9, pp. 2–7). Part of #20321, which tracks the
downstream distinguisher hull product theorems and registered main paper results built on these
foundations.

* `LorenzHull.Basic`: probability Lorenz polygons (`LorenzPolygon`), Minkowski-sum hulls,
  nonexpansive Euclidean projections, Hahn–Banach support-function containment in error boxes,
  distribution Lorenz hulls (`distLorenzPolygon`), coordinate-wise Lorenz products (`lorenzProd`,
  `lorenzProdList`), polygon factorization (Lemma 2, p. 3), and error-box stability (Lemma 7, p. 7).
* `LorenzHull.Inscribed`: shared nonzero-generator slope sorting and small inscribed Lorenz
  polygon approximation (Lemma 3, p. 4).
* `LorenzHull.GridHalfplane`: affine half-planes, region representations, and exact small-integer
  grid half-plane representation with coefficients bounded by `6 * m ^ 2` via vertex-and-Cramer
  rounding (Lemma 4, p. 5).
* `LorenzHull.Projection`: `u`-independent piecewise-affine Euclidean projection coefficients on at
  most `6 * L.gens.length` regions of at most `3` affine half-planes, together with the derived
  `RegionHalfplaneRep` superlevel-set corollary using at most `4` half-planes per region (Lemma 4,
  pp. 4–5; supported internally by `LorenzHull.PolygonGeometry`).
* `LorenzHull.ScoreRegularity`: quadratic potential-descent grid-score regularity with an explicit
  update trace of length `< m ^ 2` and `errBox (4 / m)` hull domination (Lemma 6, pp. 6–7).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Sections 2, 3, 5, 8, and 9, pp. 2–7.
-/
