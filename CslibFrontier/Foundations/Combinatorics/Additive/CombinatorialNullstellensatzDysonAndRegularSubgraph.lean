/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.AFKSharpness
public import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.AlonFurediAndPermanent
public import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.ChevalleyWarningAndAFK
public import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.Dyson
public import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.GridNullstellensatz

/-!
# Combinatorial Nullstellensatz, Alon–Füredi, Dyson Constant Term, and AFK Regular Subgraphs

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of four pillars of the
polynomial method in combinatorics across five focused submodules:

1. **`GridNullstellensatz`**: Alon's (1999) two-part Combinatorial Nullstellensatz
   (`mvPoly_grid_div_rem`, `alon_nullstellensatz_ideal_iff`) and the support-maximal Schauz–Lasoń
   exact multivariate Lagrange grid coefficient formula (`schauz_lason_grid_coeff`).
2. **`AlonFurediAndPermanent`**: Alon–Füredi's (1993) punctured-grid hyperplane cover lower bound
   and exact `iff` characterization (`alon_furedi_punctured_grid_le`,
   `exists_puncturedGridHyperplaneCover_iff`), plus Alon's (1999) Permanent Lemma
   (`alon_permanent_lemma`).
3. **`Dyson`**: Dyson's (1962) constant-term theorem via Good's (1970) polynomial recurrence
   (`good_dyson_recurrence`, `dyson_constant_term_int`, `dyson_constant_term_commRing`) and the
   Dyson–Nullstellensatz forbidden-difference grid avoidance theorem (`dyson_grid_nonvanishing`).
4. **`ChevalleyWarningAndAFK`**: Chevalley–Warning's second-zero and norm-form sharpness theorems
   (`chevalley_exists_ne_common_zero`, `chevalley_norm_form_sharp`), plus Alon–Friedland–Kalai's
   (1984) prime-power divisible and regular subgraph theorems
   (`hasRegularSubgraph_iff_subgraph`, `afk_divisible_subgraph_of_edges`,
   `afk_primePow_regular_subgraph`, `afk_odd_regular_and_plus_edge`).
5. **`AFKSharpness`**: bipartite `(2 q + 1 + C(2 q, q - 1))`-vertex and wheel `W_6` sharpness
   witnesses (`afk_sharpness_witnesses`).

## Main definitions

* `Cslib.Combinatorics.CombinatorialNullstellensatz.gridAxisPoly`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.gridVanishingIdeal`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.IsPuncturedGridHyperplaneCover`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.dysonPoly`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.dysonTargetExp`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.IsRegularEdgeSubset`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.HasRegularSubgraph`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.HasDivisibleSubgraph`

## Main results

* `Cslib.Combinatorics.CombinatorialNullstellensatz.mvPoly_grid_div_rem`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.alon_nullstellensatz_ideal_iff`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.schauz_lason_grid_coeff`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.alon_furedi_punctured_grid_le`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.exists_puncturedGridHyperplaneCover_iff`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.alon_permanent_lemma`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.good_dyson_recurrence`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.dyson_constant_term_int`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.dyson_constant_term_commRing`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.dyson_grid_nonvanishing`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.chevalley_exists_ne_common_zero`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.chevalley_norm_form_sharp`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.hasRegularSubgraph_iff_subgraph`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_divisible_subgraph_of_edges`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_primePow_regular_subgraph`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_odd_regular_and_plus_edge`,
  `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_sharpness_witnesses`
-/

assert_not_exists Real
assert_not_exists Complex
