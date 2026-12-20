/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.LinePoly
public import CslibFrontier.Computability.Interactive.GKR.CoreProver.LayerTable
public import CslibFrontier.Computability.Interactive.GKR.CoreProver.Sumcheck
public import CslibFrontier.Computability.Interactive.GKR.CoreProver.Prover

/-!
# Deterministic honest prover for the core GKR rounds

Umbrella module re-exporting the deterministic core GKR honest prover development and the
division-free line-restriction polynomial (`CslibFrontier.Computability.Interactive.GKR.LinePoly`):

* `CslibFrontier.Computability.Interactive.GKR.CoreProver.LayerTable`: uniform circuit size bound
  (`LayeredCircuit.sizeBound`), bottom-up modular layer-table evaluation (`evalLayerTable`),
  value-table agreement (`tableFn_evalLayerTable`), and padded polynomial-time evaluation
  (`LayerTableQuery`, `encLayerTableQuery`, `exists_computableInPolyTime_evalLayerTable_of_padded`).
* `CslibFrontier.Computability.Interactive.GKR.CoreProver.Sumcheck`: division-free 3-coefficient
  honest GKR sumcheck round polynomial (`sumcheckRoundCoeffs`), exact algebraic agreement
  (`ofNatCoeffList_sumcheckRoundCoeffs`), and padded polynomial-time evaluation
  (`SumcheckRoundQuery`, `encSumcheckRoundQuery`,
  `exists_computableInPolyTime_sumcheckRoundCoeffs_of_padded`).
* `CslibFrontier.Computability.Interactive.GKR.CoreProver.Prover`: `Prover.ofHistoryFun`
  deterministic core honest prover (`coreHistoryReply`, `coreHistoryProver`), reply-length and
  transcript bounds (`length_coreHistoryReply_le`,
  `support_run_verifierWithLineCheck_coreHistoryProver_bounds`), exact completeness
  (`acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck`,
  `acceptProb_verifierWithLineCheck_coreHistoryProver`), and native multi-tape
  `ComputableInOWithOutput` per-message and total-interaction runtime certificates for padded-wiring
  and `IsLogSpaceUniform` families (`exists_computableInO_coreHistoryReply_of_paddedWiring`,
  `exists_polyTimeCoreProver_of_paddedWiring`,
  `exists_computableInO_coreHistoryReply_of_isLogSpaceUniform`,
  `exists_polyTimeCoreProver_of_isLogSpaceUniform`).

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/
