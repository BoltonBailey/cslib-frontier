/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Multipede
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.MultipedeObstructions
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Resolved
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Solver
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.PolyTime
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Completeness

/-!
# Rigid Twisted Multipede Obstructions and Twin-Affine Coset Graph Isomorphism

This umbrella module re-exports the uncolored spine-anchored rigid twisted multipede theory
(after Gurevich 1997, adapting the `k`-WL pebble-bijection mechanism of
[Cai, Fürer, and Immerman, Section 6][CaiFurerImmerman1992] from base graphs to `3`-uniform
hypergraphs) together with the deterministic polynomial-time twin-affine coset Graph Isomorphism
solver on canonical `MultiTapeTM` (`Cslib.Complexity.P`) and `WordRAM` (`Basis.standard`).

## Architecture

* `TwinAffineCoset.Multipede`: `MultipedeVertex`, finite/decidable instances, `IsThreeUniform`,
  `IsLinearThreeUniform`, `multipedeGraph`, and its constructor-level adjacency `simp` API.
* `TwinAffineCoset.MultipedeObstructions`: vertex count (`card_multipedeVertex_of_isThreeUniform`),
  exact automorphism and isomorphism classification (`multipedeFlipIso`, `multipedeAutMulEquiv`,
  `subsingleton_aut_multipedeGraph_of_injective`, `nonempty_iso_multipedeGraph_iff_sub_mem_range`),
  rational doubly-stochastic fractional isomorphism (`IsFractionalIso`,
  `multipedeFractionalIsoMatrix`, [AtseriasManeva2013]), `2`-WL single-graph foot collapse and
  two-graph histogram indistinguishability (`wlColoring_two_feet_eq_of_isLinearThreeUniform`,
  `wlHistogram_two_multipedeGraph_eq`), and the `89`-vertex `STS(9)` (`AG(2, 3)`) witness
  (`sts9Matrix`, `sts9_multipede_obstruction`).
* `TwinAffineCoset.Resolved`: `1`-WL structural decomposition (`wl1Class`, `IsWL1Twin`,
  `IsWL1Gadget`, `IsTwinAffineResolved`, `TwinAffineResolvedGI`) and multipede resolution
  (`isTwinAffineResolved_multipedeGraph`).
* `TwinAffineCoset.Solver`: self-reducible `𝔽₂` witness extraction (`solveBits`), joint `1`-WL
  refinement (`WL1PairState`, `jointWL1Final`), coset extraction and candidate reconstruction
  (`twinAffineSystem`, `twinAffineCandidatePerm`, `verifyPermIdx`, `twinAffineGIDecide`), and
  unconditional soundness (`verifyPermIdx_sound`, `twinAffineGIDecide_sound`).
* `TwinAffineCoset.PolyTime`: native `MultiTapeTM` polynomial-time and `WordRAM` (`Basis.standard`)
  certificates (`computableInPolyTime_twinAffineGIDecide`, `mem_P_twinAffineGIDecide`,
  `uniformPolynomialTime_twinAffineGIDecide`, [AroraBarak09], Section 8.1.3).
* `TwinAffineCoset.Completeness`: isomorphism invariance (`isTwinAffineResolved_of_iso`),
  satisfiability and universal decoding (`satisfiable_twinAffineSystem`,
  `verifyPermIdx_twinAffineCandidatePerm`), exact completeness on `TwinAffineResolvedGI` and
  encoded multipedes (`twinAffineGIDecide_eq_true_iff_of_twinAffineResolved`,
  `encodeSimpleGraph`, `encodeSimpleGraphInducedIso`,
  `twinAffineGIDecide_multipedeInstance_eq_true_iff`), and the color-uniform attachment core
  reduction (`exists_iso_bijOn_iff_twinAffineCore`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 8.1.3
* [A. Atserias, E. Maneva, *Sherali–Adams relaxations and indistinguishability in counting
  logics*][AtseriasManeva2013]
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6
-/
