/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.ForestMatchingPoly
public import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.HeilmannLieb
public import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.PathTree
public import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.StrictRamanujanLifts
public import CslibFrontier.Init

/-!
# Godsil Path Trees, Heilmann–Lieb Real-Rootedness, and Strict Bipartite Ramanujan `2`-Lifts

Umbrella re-export module for C. D. Godsil's path-tree divisibility theory for matching
polynomials, Heilmann–Lieb real-rootedness and strict `|r| < 2 √(d - 1)` confinement, and
infinite connected strictly Ramanujan bipartite `2`-lift families (`3 ≤ d`):

* `PathTree`: `extendSimplePaths`, `pathTreeFinset`, `godsilPathTree`,
  `godsilPathTree_isAcyclic_and_degree_le`, `godsil_matchingPoly_mul_eq_and_dvd`.
* `ForestMatchingPoly`: `abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly`,
  `matchingPoly_eq_charpoly_of_isAcyclic`, `abs_lt_two_mul_sqrt_of_isAcyclic`.
* `HeilmannLieb`: `matchingPoly_isRealRooted_and_interlaces`.
* `StrictRamanujanLifts`: `signedAdj_charpoly_isInterlacingFamily`,
  `exists_signing_charpoly_roots_lt`, `IsStrictRamanujanBipartite`,
  `exists_strict_bipartite_ramanujan_family`.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen 11, 119–134, 1964.
* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
* C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory 5(3), 285–297, 1981.
* [C. D. Godsil and I. Gutman, *On the Theory of the Matching Polynomial*][GodsilGutman1981]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/
