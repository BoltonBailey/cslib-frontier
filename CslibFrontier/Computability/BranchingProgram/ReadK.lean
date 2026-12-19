/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadK.Defs
public import CslibFrontier.Computability.BranchingProgram.ReadK.Walks
public import CslibFrontier.Computability.BranchingProgram.ReadK.RectangleCover
public import CslibFrontier.Computability.BranchingProgram.ReadK.ReedSolomon
public import CslibFrontier.Computability.BranchingProgram.ReadK.QuadForm
public import CslibFrontier.Computability.BranchingProgram.ReadK.Expander

/-!
# Lower bounds for syntactic read-`k`-times branching programs

Umbrella module re-exporting the syntactic read-`k`-times branching program definitions,
Borodin–Razborov–Smolensky balanced rectangle decomposition, and unconditional exponential lower
bounds [Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993], [Jukna, Part V][Jukna2012]:

* `ReadK.Defs`: syntactic read-`k`-times predicates (`NBP.IsReadK`, `BranchingProgram.IsReadK`),
  computable `Decidable` instances, output complementation (`BranchingProgram.compl`), and
  `BranchingProgram.IsReadK.toNBP`.
* `ReadK.Walks`: DAG edges (`NBP.Edge`), syntactic walks (`NBP.Walk`), reachability variables
  (`NBP.reachVars`), greedy syntactic walk cutting (`NBP.exists_greedyCut`), and `< 4 * k ^ 2`
  cut-length and variable-frequency bounds (`NBP.greedyCut_length_and_freq`).
* `ReadK.RectangleCover`: balanced `s`-rectangles (`BalancedRectangle`), hypergraph two-coloring,
  and the Borodin–Razborov–Smolensky cover theorem
  (`NBP.exists_balancedRectangle_cover_of_isReadK`).
* `ReadK.ReedSolomon`: explicit Reed–Solomon code (`reedSolomonCode`) lower bounds
  (`reedSolomonCode_readK_nbp_lower_bound`, `reedSolomonCode_readK_bp_lower_bound`).
* `ReadK.QuadForm`: Boolean quadratic-form lower bounds via Lindsey's lemma over `𝔽₂`
  (`card_quadForm_true_ge`, `quadForm_split_three`,
  `BalancedRectangle.card_mul_two_pow_blockRank_le_of_subset_quadForm`,
  `quadForm_readK_nbp_lower_bound`, `quadForm_readK_bp_lower_bound`).
* `ReadK.Expander`: explicit computable Boolean function family (`expanderWalkQuadForm`) built
  from powered arithmetic expanders, its `blockRank` lower bound
  (`blockRank_toSimpleGraph_pow_ge`), and unconditional exponential lower bounds and
  superpolynomial separations (`expanderWalkQuadForm_readK_nbp_lower_bound`,
  `expanderWalkQuadForm_readK_bp_lower_bound`, `expanderWalkQuadForm_readK_nbp_not_poly`,
  `expanderWalkQuadForm_readK_bp_not_poly`).

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Part V][Jukna2012]
-/
