/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.TopoDAG
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.DegreeBound
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.DirectNotDAG

/-!
# Coupled ancestor-upset saturation and single-edge tournament cliff

This umbrella module re-exports the core `KtTournament` development establishing coupled
ancestor-upset saturation (`TopoDAG.phiCap`), the uniform `25%` single-edge cliff on `K_t`, the
exact degree-only extremal bound `phiDegStar`, and single-output `K_t` necessity for canonical De
Morgan programs (`Cslib.Circuits.Program Boolean.signature n g`) and circuits
(`Cslib.Circuits.Circuit Boolean.signature n m`):

* `CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.TopoDAG`: topologically ordered
  DAGs (`TopoDAG`, `emptyDAG`, `completeDAG`, `deleteEdgeDAG`, `starDAG`, `ofEdgeList`), direct
  degrees (`inNbrs`, `inDeg`, `edgeCount`), strict transitive ancestors (`anc`, `ancFinset`),
  saturation functionals (`capAt`, `phiCap`, `chainAt`, `phiChain`, `phiDeg`, `prefixSum`), exact
  capacities on `completeDAG`, the uniform `25%` single-edge cliff `phiCap_deleteEdgeDAG` with
  extremal uniqueness `eq_completeDAG_of_phiCap_gt`, and the star-trap separation on `starDAG`.
* `CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.DegreeBound`: triangular-number
  ceiling `triCeil`, exact greedy top-heavy maximum `phiDegStar` and attaining sequence
  `greedyDegSeq` (`exists_degSeq_phiDegStar`), and the sharp upper bound
  `sum_two_pow_le_phiDegStar` / `TopoDAG.phiDeg_le_phiDegStar`.
* `CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.DirectNotDAG`: monotone chains
  (`MonoChain`, `StrictMonoChain`, `canonicalChain`), direct monotone-only negation-dependency DAG
  `directNotDAG`, joint anti-monotonicity (`evalNot_anti_of_inNbrs`), transition and drop-step
  bounds (`card_dropSteps_le_inNbrs`, `one_add_trChain_le_phiCap`), and single-output `K_t`
  necessity (`directNotDAG_eq_completeDAG_of_decrease`,
  `circuit_directNotDAG_eq_completeDAG_of_decrease`).

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (Doklady)][Markov1957]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/
