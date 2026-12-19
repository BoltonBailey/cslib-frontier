/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.BentleyDominance.Defs
public import CslibFrontier.Algorithms.BentleyDominance.Correctness
public import CslibFrontier.Algorithms.BentleyDominance.Complexity

/-!
# Flat-Point Bentley Multidimensional Dominance Engine

Offline Bentley multidimensional red-blue dominance counting engine on flat worklists
(`List DomPoint`), compiled to native `Turing.MultiTapeTM.ComputableInOWithOutput` streaming
radix-sort and median-split passes following the dominance-reduction method of
[ImpagliazzoPaturiSchneider2013].

This umbrella module re-exports the three focused submodules:

* `BentleyDominance.Defs`: point and pass-parameter records (`DomPoint`, `DomPassParams`),
  `MultiTapeTM` encodings (`encDomPoint`, `encDomPassParams`), the pass and leaf-tally algorithms
  (`bentleyPass`, `countLeafSorted`), dominance semantics (`domScore`, `domPairMatch`,
  `domPairCount`), and the structural invariant and work potential (`BentleyInv`, `potFactor`,
  `groupPot`, `totalPot`).
* `BentleyDominance.Correctness`: per-group sorting/splitting factorization, multi-round invariant,
  exactness, and potential preservation (`bentleyPass_iterate_spec`), and exactness of
  `countLeafSorted` on grouped 1D leaf streams (`countLeafSorted_flatMap_range_eq_domPairCount`).
* `BentleyDominance.Complexity`: encoding bit-length bounds (`length_encDomPoint_le`,
  `length_encDomPassParams_le`), per-pass scale (`passScale`), and native `MultiTapeTM` time/space
  bounds (`computableInO_bentleyPass`, `computableInO_countLeafSorted`).

## Main definitions

* `Cslib.Algorithms.BentleyDominance.DomPoint`, `Cslib.Algorithms.BentleyDominance.encDomPoint`,
  `Cslib.Algorithms.BentleyDominance.DomPassParams`,
  `Cslib.Algorithms.BentleyDominance.encDomPassParams`: flat-worklist red/blue point and
  pass-parameter records with `MultiTapeTM` encodings.
* `Cslib.Algorithms.BentleyDominance.bentleyPass`: one complete radix-sort + run-length +
  median-split dominance pass on a flat worklist.
* `Cslib.Algorithms.BentleyDominance.domScore`, `Cslib.Algorithms.BentleyDominance.domPairMatch`,
  `Cslib.Algorithms.BentleyDominance.domPairCount`,
  `Cslib.Algorithms.BentleyDominance.countLeafSorted`: exact dominance pair count and 1D leaf
  tally.
* `Cslib.Algorithms.BentleyDominance.BentleyInv`, `Cslib.Algorithms.BentleyDominance.potFactor`,
  `Cslib.Algorithms.BentleyDominance.groupPot`, `Cslib.Algorithms.BentleyDominance.totalPot`,
  `Cslib.Algorithms.BentleyDominance.passScale`: structural invariant, binomial work potential
  `2 * C(k + d + 1, d + 1) - 1`, and per-pass encoding scale parameter.

## Main results

* `Cslib.Algorithms.BentleyDominance.bentleyPass_iterate_spec`: multi-round exactness of
  `domPairCount`, preservation of `BentleyInv`, and monotonicity of `totalPot`.
* `Cslib.Algorithms.BentleyDominance.countLeafSorted_flatMap_range_eq_domPairCount`: leaf-tally
  exactness on grouped leaf streams.
* `Cslib.Algorithms.BentleyDominance.computableInO_bentleyPass`,
  `Cslib.Algorithms.BentleyDominance.computableInO_countLeafSorted`: native `MultiTapeTM`
  `ComputableInOWithOutput` bounds for one dominance pass and the final leaf tally.
* `Cslib.Algorithms.BentleyDominance.domPairCount_perm`,
  `Cslib.Algorithms.BentleyDominance.domScore_reverse_map`,
  `Cslib.Algorithms.BentleyDominance.length_le_totalPot`,
  `Cslib.Algorithms.BentleyDominance.length_encDomPoint_le`,
  `Cslib.Algorithms.BentleyDominance.length_encDomPassParams_le`: permutation, forward-sum,
  worklist-length, and encoding-size interface lemmas.

## References

* [ImpagliazzoPaturiSchneider2013]: Russell Impagliazzo, Ramamohan Paturi, and Stefan Schneider,
  *A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits*, FOCS 2013, pp. 479–488.
-/
