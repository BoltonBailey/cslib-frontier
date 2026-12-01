/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.Christofides
public import CslibFrontier.Computability.Complexity.Problems.TSP.Approximation

/-!
# Exhaustive-matching Christofides prototype for metric `TSP` (combinatorial `3/2`-ratio step)

This module wraps the exponential-time exhaustive-matching prototype
`Cslib.Algorithms.Lean.TSP.christofidesExhaustive` on the distance-matrix representation of
`Cslib.Complexity.TSP`. It certifies only the combinatorial `3/2` ratio step (after
[Christofides1976]; [WilliamsonShmoys2011], Theorem 2.13), and is **not** the cited
polynomial-time `3/2`-approximation algorithm: the matching step enumerates all `(2k - 1)!!`
perfect matchings (`minPerfectMatching`), and both Edmonds' polynomial-time weighted matching
algorithm ([Edmonds1965]) and a machine-level polynomial-time certificate remain open in `#2869`
and `#3337`.

## Model

The cities, distances, tour lengths and the metric condition are those of
`Cslib.Complexity.TSP` and of the 2-approximation `Cslib.Complexity.TSP.approxTour`: the cities
are the row indices `0, …, D.length - 1`, `TSP.tourLength D p` is the length of the closed tour
`p`, and `TSP.IsMetric D` asks for symmetric distances satisfying the triangle inequality for all
triples of cities. Diagonal entries need not be zero.

## Main definitions

* `Cslib.Complexity.TSP.christofidesExhaustiveTour`: exhaustive-matching prototype tour of the
  cities (not the polynomial-time Christofides algorithm; `#2869`, `#3337`).

## Main results

* `christofidesExhaustiveTour_perm`: intermediate feasibility step showing the prototype tour
  visits every city exactly once.
* `two_mul_tourLength_christofidesExhaustiveTour_le_three_mul`: combinatorial `3/2`-ratio step for
  the exhaustive-matching prototype on metric matrices (not the cited polynomial-time algorithm;
  `#2869`, `#3337`).
* `two_mul_tourLength_christofidesExhaustiveTour_le_three_mul_of_mem`: corollary of the
  exhaustive-matching prototype ratio step against `x ∈ TSP` with `x.dist` metric (`#2869`,
  `#3337`).

## Limitations

The matching step of `christofidesExhaustiveTour` is `(2k - 1)!!` exhaustive search
(`minPerfectMatching`), which takes super-exponential time (e.g. on even-order star metrics where
every city has odd degree in the MST). These results certify only the combinatorial `3/2` ratio
step, not the polynomial-time algorithm of [Christofides1976] / [WilliamsonShmoys2011],
Theorem 2.13; Edmonds' weighted blossom matching ([Edmonds1965]) and a machine-level
polynomial-time certificate remain open in `#2869` and `#3337`.

## References

* [N. Christofides, *Worst-case analysis of a new heuristic for the travelling salesman
  problem*][Christofides1976]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.4.
* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
-/

public section

namespace Cslib.Complexity.TSP

open Cslib.Algorithms.Lean.TSP

/-- Exhaustive-matching prototype tour of the cities of `D` (combinatorial step after
[Christofides1976]; [WilliamsonShmoys2011], Theorem 2.13, and **not** the cited polynomial-time
algorithm): it shortcuts an Euler circuit of Kruskal's minimum spanning tree together with a
minimum-weight perfect matching computed by `(2k - 1)!!` exhaustive search (`minPerfectMatching`).
Edmonds' polynomial-time weighted matching ([Edmonds1965]) and a polynomial-time certificate remain
open in `#2869` and `#3337`. -/
@[expose] def christofidesExhaustiveTour (D : List (List ℕ)) : List ℕ :=
  (christofidesExhaustive (finDist D)).map Fin.val

/-- Intermediate feasibility step for the `(2k - 1)!!` exhaustive-matching prototype
`christofidesExhaustiveTour` (not the polynomial-time algorithm of [Christofides1976];
[WilliamsonShmoys2011], Theorem 2.13; `#2869`, `#3337`): the prototype tour visits every city
exactly once. -/
theorem christofidesExhaustiveTour_perm (D : List (List ℕ)) :
    (christofidesExhaustiveTour D).Perm (List.range D.length) := by
  rw [christofidesExhaustiveTour, ← List.map_coe_finRange_eq_range]
  exact (christofidesExhaustive_perm _).map Fin.val

/-- Prototype combinatorial `3/2`-ratio step using `(2k - 1)!!` exhaustive matching
(`minPerfectMatching`), after [Christofides1976] / [WilliamsonShmoys2011], Theorem 2.13; this is
**not** the cited polynomial-time `3/2`-approximation algorithm (Edmonds' polynomial-time weighted
matching [Edmonds1965] and a machine-level polynomial-time certificate remain open in `#2869` and
`#3337`). On a metric matrix, twice the length of `christofidesExhaustiveTour D` is at most three
times the length of any tour, in particular an optimal one. -/
theorem two_mul_tourLength_christofidesExhaustiveTour_le_three_mul {D : List (List ℕ)}
    (hD : IsMetric D) {p : List ℕ} (hp : p.Perm (List.range D.length)) :
    2 * tourLength D (christofidesExhaustiveTour D) ≤ 3 * tourLength D p := by
  obtain ⟨q, rfl, hq, hcov⟩ := exists_map_val_eq_of_perm_range hp
  rw [christofidesExhaustiveTour, tourLength_map_val, tourLength_map_val]
  exact two_mul_cycleCost_christofidesExhaustive_le_three_mul
    (fun x y => hD.symm x x.isLt y y.isLt)
    (fun x y z => hD.triangle x x.isLt y y.isLt z z.isLt) hq hcov

/-- Prototype combinatorial `3/2`-ratio step against the `TSP` decision set using `(2k - 1)!!`
exhaustive matching (`minPerfectMatching`), after [Christofides1976] / [WilliamsonShmoys2011],
Theorem 2.13; this is **not** the cited polynomial-time algorithm (`#2869`, `#3337`). If a metric
instance `x` belongs to `TSP`, twice the length of `christofidesExhaustiveTour x.dist` is at most
`3 * x.bound`. -/
theorem two_mul_tourLength_christofidesExhaustiveTour_le_three_mul_of_mem {x : TSPInstance}
    (hx : IsMetric x.dist) (h : x ∈ TSP) :
    2 * tourLength x.dist (christofidesExhaustiveTour x.dist) ≤ 3 * x.bound := by
  obtain ⟨p, hp, hb⟩ := h
  exact (two_mul_tourLength_christofidesExhaustiveTour_le_three_mul hx hp).trans
    (Nat.mul_le_mul_left 3 hb)

end Cslib.Complexity.TSP
